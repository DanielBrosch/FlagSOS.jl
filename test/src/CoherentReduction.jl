using FlagSOS, Test, LinearAlgebra, Logging

# Exercise every ordered relation, including the nonsymmetric ones.
function check_representation(P, blocks)
    basis = [Float64.(P .== s) for s in unique(P)]
    for B in blocks
        @test B' * B ≈ I
        for A in basis
            @test norm(A * B - B * (B' * A * B)) < 1e-12
        end
    end
    images = reduce(vcat, [hcat([vec(B' * A * B) for A in basis]...) for B in blocks])
    @test rank(Matrix(images)) == length(basis)
end

@testset "Column fibers and central supports" begin
    # S₃ fixing one extra point. The point fiber by itself misses the
    # nontrivial representation, while the natural fiber covers everything.
    P = [1 2 2 2; 3 4 5 5; 3 5 4 5; 3 5 5 4]
    Q = coherentReduction(P)
    @test size.(Q, 2) == [2, 1]
    @test all(B -> FlagSOS.issparse(B) && eltype(B) <: Integer, Q)
    for B in Q
        @test isdiag(B' * B)
        @test all(col -> gcd(col) == 1, eachcol(B))
    end
    @test size.(coherentReduction(P; refine=false), 2) == [2, 3]
    @test size.(coherentReduction(P; representatives=[4]), 2) == [2, 1]
    @test size.(coherentReduction(P; representatives=[4], refine=false), 2) == [3]
    for refine in (true, false)
        check_representation(P, coherentReduction(P; refine, normalize=true))
        @test_throws ArgumentError coherentReduction(P; representatives=[1], refine)
    end
    @test_throws ArgumentError coherentReduction(P; representatives=[])
    @test_throws ArgumentError coherentReduction(P; representatives=[2, 3])
    @test_throws ArgumentError coherentReduction(P; representatives=[0, 2])
    A = [1 0 0 0; 0 1 2 2; 0 2 1 2; 0 2 2 1]
    @test isposdef(Matrix(Q[1]' * A * Q[1]))
    @test only(Q[2]' * A * Q[2]) < 0

    # Two independent swaps. Neither column fiber suffices. The common
    # trivial summand contains off-diagonal data between the two orbits.
    g = [[2, 1, 3, 4], [1, 2, 4, 3]]
    Ps = FlagSOS._pair_orbits(4, g)
    @test sort(size.(coherentReduction(4, g), 2)) == [1, 1, 2]
    @test_throws ArgumentError coherentReduction(4, g; representatives=[1])
    check_representation(Ps, coherentReduction(4, g; normalize=true))

    # Regular orbit and two quotient orbits of the Klein four group.
    g = [[2,1,4,3,6,5,7,8], [3,4,1,2,5,6,8,7]]
    Pk = FlagSOS._pair_orbits(8, g)
    @test sort(size.(coherentReduction(Pk), 2)) == [1, 2, 2, 3]
    @test_throws ArgumentError coherentReduction(Pk; representatives=[5, 7])
    check_representation(Pk, coherentReduction(8, g; normalize=true))

    # Regular S₃. An order-two subgroup gives a smaller copy of the
    # standard part than the trivial point stabilizer does.
    a = [2,3,1,5,6,4]
    b = [4,6,5,1,3,2]
    Pg = FlagSOS._pair_orbits(6, [a,b])
    @test size.(coherentReduction(Pg), 2) == [1, 5]
    blocks = coherentReduction(6, [a,b]; subgroups=[[b]], normalize=true)
    @test sort(size.(blocks, 2)) == [1, 1, 2]
    check_representation(Pg, blocks)
    @test_throws ArgumentError coherentReduction(6, [a,b]; subgroups=[[a]], representatives=[])

    # The commutant of C₃ has a real two-dimensional block with a proper
    # image. Faithfulness does not require the sum of squared sizes to equal D.
    C = [1 2 3; 3 1 2; 2 3 1]
    check_representation(C, coherentReduction(C; normalize=true))
    @test size.(coherentReduction(C), 2) == [1, 2]

    # A coherent configuration that is not the orbital partition of
    # a group. In the Shrikhande graph, nonadjacent pairs can have
    # adjacent or nonadjacent common neighbours. The three relation
    # classes are still coherent. Add one singleton fiber as well.
    points = [(i,j) for i in 0:3 for j in 0:3]
    steps = [(1,0), (3,0), (0,1), (0,3), (1,1), (3,3)]
    S = [x == y ? 1 : (mod.(x .- y, 4) in steps ? 2 : 3)
         for x in points, y in points]
    function common_relation(x)
        j = only(findall(==(x), points))
        @test S[1,j] == 3
        a, b = findall(i -> S[1,i] == S[j,i] == 2, 1:16)
        return S[a,b]
    end
    @test common_relation((1,2)) == 2
    @test common_relation((2,0)) == 3
    Pextra = [S fill(4,16); fill(5,1,16) 6]
    @test size.(coherentReduction(Pextra), 2) == [2,2]
    check_representation(Pextra, coherentReduction(Pextra; normalize=true))

    @test_throws ArgumentError coherentReduction(zeros(Int, 2, 3))
    @test_throws ArgumentError coherentReduction(ones(Int, 2, 2))
    @test_throws ArgumentError coherentReduction([1 2 3; 2 1 2; 3 2 1])
    @test_throws ArgumentError coherentReduction([1 2 2; 3 1 2; 2 3 1])
    @test_throws ArgumentError coherentReduction(3, [[1,2,2]])
    @test_throws ArgumentError coherentReduction(3, [[1.0,2.0,3.0]])
    @test_throws ArgumentError coherentReduction(3, [[2,3,1]]; subgroups=[[[1,3,2]]])
    @test coherentReduction(4, Iterators.Stateful([[1,3,4,2],[1,3,2,4]])) == Q
end

quiet(f) = with_logger(NullLogger()) do
    redirect_stdout(f, devnull)
end

const IG = InducedFlag{Graph,true}
const Rat = Rational{Int}

function graph_model(coherent, level; multiplier=false, restricted=false, N=9, D=Rat)
    model = FlagModel{IG,N,D}()
    model.onlyFeasibility = true
    model.objective = -one(D) * one(IG)
    if restricted
        addForbiddenFlag!(model, IG(Bool[0 1 1; 1 0 1; 1 1 0]))
        addForbiddenFlag!(model, IG(falses(4, 4)))
    end
    if multiplier
        root = PartiallyLabeledFlag(IG(falses(1,1)), 1)
        edge = PartiallyLabeledFlag(IG(Bool[0 1; 1 0]), 1)
        addInequality_Razborov!(model, D(3) * root - D(6) * edge, level; coherent)
    else
        addRazborovBlock!(model, level; coherent)
    end
    computeSDP!(model)
    return model
end

base(model::QuadraticModule) = model.baseModel
base(model::RazborovModel) = model

# Compare the direct sparse accumulation to a dense congruence of the
# original model. Match flags explicitly so generator order is immaterial.
function compare_coefficients(original, reduced)
    a, b = base(original), base(reduced)
    @test keys(a.basis) == keys(b.basis)
    @test keys(original.sdpData) == keys(reduced.sdpData)
    sizes = FlagSOS.modelBlockSizes(reduced)
    @test any(key -> key isa Tuple, keys(sizes))
    for (mu, rows) in b.basis
        ids = [Int(findfirst(==(row), a.basis[mu])) for row in rows]
        @test isperm(ids)
        sym = b.blockSymmetry[mu]
        for (G, data) in original.sdpData
            M = get(data, mu, zeros(Int, length(ids), length(ids)))[ids, ids]
            if haskey(sym, :Q)
                for (j, B) in enumerate(sym.Q)
                    key = (mu, j)
                    @test sizes[key] == size(B, 2)
                    actual = get(reduced.sdpData[G], key, zeros(Int, sizes[key], sizes[key]))
                    expected = B' * M * B
                    if eltype(actual) <: AbstractFloat
                        @test actual ≈ expected
                    else
                        @test actual == expected
                    end
                end
            else
                @test get(reduced.sdpData[G], mu, zeros(Int, size(M))) == M
            end
        end
    end
end

@testset "Coherent flag assembly" begin
    for (level, options) in ((4, (;)), (5, (;)), (5, (; restricted=true)),
                             (4, (; N=:limit, D=Float64)), (6, (; restricted=true, multiplier=true, N=7)))
        raw = quiet(() -> graph_model(false, level; options...))
        red = quiet(() -> graph_model(true, level; options...))
        a, b = only(raw.subModels), only(red.subModels)
        compare_coefficients(a, b)
        if b isa QuadraticModule
            compare_coefficients(a.baseModel, b.baseModel)
            # Contract a dense rank-one Gram in an actual reduced multiplier.
            sizes = FlagSOS.modelBlockSizes(b)
            key = first(k for (k, n) in sizes if k isa Tuple && n > 1 &&
                        any(B -> haskey(B,k) && !iszero(B[k]), values(b.sdpData)))
            z = collect(1:sizes[key])
            Y = z * z'
            poly = FlagSOS.verifySOS(b, Dict(key => Y); io=IOBuffer())
            @test !isempty(poly.coeff)
            for (G, data) in b.sdpData
                @test get(poly.coeff, G, 0) == dot(Y, get(data, key, zero(Y)))
            end
        end
        standard = buildStandardModel(red)
        @test standard.blockSizes == FlagSOS.modelBlockSizes(red)
        @test Set(standard.vars) == Set(keys(buildJuMPModel(red).variables))
        if level == 4
            @test sort(collect(values(standard.blockSizes))) == [1, 1, 2, 3, 3]
            # Exercise the singleton format returned by roundRationalPSD.
            key = first(k for (k, n) in FlagSOS.modelBlockSizes(b) if n == 1)
            solution = Dict(key => FlagSOS.roundRationalPSD([1.0;;]))
            result = FlagSOS.verifySOS(b, solution; io=IOBuffer())
            @test_throws ArgumentError FlagSOS.verifySOS(b, Dict(key => -1); io=devnull)
            @test_throws DimensionMismatch FlagSOS.verifySOS(b, Dict(key => [1 0; 0 1]); io=devnull)
            for (G, data) in b.sdpData
                @test get(result.coeff, G, 0) == only(get(data, key, [0;;]))
            end
        elseif level == 5
            entries = sum(binomial(n+1, 2) for n in values(standard.blockSizes))
            @test entries == (isempty(options) ? 95 : 48)
        end
    end
end

@testset "Finite induced certificates" begin
    # At n=6 and with both monochromatic triangles excluded, the two
    # admissible induced triples have coefficient -1 in 15(2D-1)^2.
    m = FlagModel{IG,6,Rat}()
    m.onlyFeasibility = true
    m.objective = -1//1 * one(IG)
    addForbiddenFlag!(m, IG(Bool[0 1 1; 1 0 1; 1 1 0]))
    addForbiddenFlag!(m, IG(falses(3,3)))
    b = addRazborovBlock!(m, 3; coherent=true)
    quiet(() -> computeSDP!(m))
    key = only(keys(b.basis))
    Y = [15 -15; -15 15]
    @test FlagSOS.verifySOS(m, [Dict(key => Y)]; io=devnull).coeff == m.objective.coeff
    @test all(iszero, values(FlagSOS.verifySOS(m, [Dict()]; io=devnull).coeff))
    rounded = FlagSOS.roundRationalPSD([1.0 -1.0; -1.0 1.0])
    @test !isempty(FlagSOS.verifySOS(b, Dict(key => rounded); io=devnull).coeff)
    for bad in ([1 1; 0 1], [1 2; 2 1], [0 1; 1 0], (psd=Y, chol=[1; -1;;]))
        @test_throws ArgumentError FlagSOS.verifySOS(b, Dict(key => bad); io=devnull)
    end
    m.objective = nothing
    @test length(FlagSOS.verifySOS(m, [Dict(key => Y)]; io=devnull).coeff) == 2
end

@testset "Code blocks and canonical induced objectives" begin
    C = ConstantWeightCode{3,4}
    for (T, level) in ((C, 5), (InducedFlag{C,true}, 6))
        function code_model(coherent)
            model = FlagModel{T,6,Rat}()
            model.objective = -1//1 * T(ones(Bool, 1, 3))
            addRazborovBlock!(model, level; coherent)
            computeSDP!(model)
            return model
        end
        raw = quiet(() -> code_model(false))
        red = quiet(() -> code_model(true))
        compare_coefficients(only(raw.subModels), only(red.subModels))
        if T <: InducedFlag
            standard = buildStandardModel(red)
            @test length(standard.vars) == 6
            # Including the Pasch configuration with four triples.
            @test all(G -> get(standard.obj.coeff, G, 0) == -size(G.F.A, 1)//20, standard.vars)
            @test length(buildClusteredLowRankModel(red).constraints) == 6
            @test length(buildJuMPModel(red).variables) == 6
        end
    end
end
