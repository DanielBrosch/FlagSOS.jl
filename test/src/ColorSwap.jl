using FlagSOS, Test, LinearAlgebra, Logging
using Combinatorics: combinations

const CB = InducedFlag{EdgeColoredGraph{2,true},true}
const IG = InducedFlag{Graph,true}
const Rat = Rational{Int}

function complete_coloring(N)
    m = FlagModel{CB,N,Rat}()
    m.onlyFeasibility = true
    m.objective = -1 * one(CB)
    addForbiddenFlag!(m, CB(zeros(Int, 2, 2)))
    return m
end

quiet(f) = with_logger(NullLogger()) do
    redirect_stdout(f, devnull)
end

@testset "Colour swap requires a complete colourblind two-colouring" begin
    for T in (IG, CB, InducedFlag{EdgeColoredGraph{3,true},true})
        m = FlagModel{T,6,Rat}()
        @test_throws ArgumentError addRazborovBlock!(m, 3; antisymmetric=true)
        @test isempty(m.subModels)
    end
    b = addRazborovBlock!(complete_coloring(6), 3; coherent=true)
    @test only(values(modelBlockSizes(b))) == 1
    b = addRazborovBlock!(complete_coloring(6), 2; antisymmetric=true)
    @test only(values(modelBlockSizes(b))) == 1
end

@testset "A single difference refutes R(3,3) at level three" begin
    for (N, reserved, coherent, expected) in [(6, 0, true, -1//15),
                                             (8, 2, false, -1//15),
                                             (:limit, 0, true, -1//3)]
        m = complete_coloring(N)
        addForbiddenFlag!(m, CB(ones(Int, 3, 3) - I))
        b = addRazborovBlock!(m, 3; coherent, antisymmetric=true)
        mu = only(keys(b.basis))
        @test modelBlockSizes(b) == Dict(mu => 1, (mu, 0) => 1)
        @test collect(modelSize(b)) == [1, 1]
        quiet(() -> computeSDP!(m, reserved))
        A = only(values(b.sdpData))
        @test only(A[mu]) == 1
        @test only(A[(mu, 0)]) == expected
        if N == 6
            standard = buildStandardModel(m)
            @test only(only(values(standard.blocks[(1, (mu, 0))]))) == expected
            @test keys(buildJuMPModel(b).blocks) == keys(modelBlockSizes(b))
            cert = FlagSOS.verifySOS(b, Dict((mu, 0) => [15;;]); io=devnull)
            @test only(values(cert.coeff)) == -1
        end
    end
end

@testset "Signed products on a full population" begin
    m = complete_coloring(5)
    b = addRazborovBlock!(m, 5; coherent=true, antisymmetric=true)
    quiet(() -> computeSDP!(m))
    mu = only(filter(t -> size(t) == 1, collect(keys(b.basis))))
    rows = b.blockSymmetry[mu].antisymmetric
    @test length(rows) == 3
    @test count(k -> k isa Tuple && last(k) == 0, keys(modelBlockSizes(b))) == 1
    @test length(b.sdpData) == 18
    # At N=d we can evaluate the signed densities directly for each choice
    # of root. Both choices of which colour means "edge" give the same Gram.
    for (H, blocks) in b.sdpData, color in 1:2
        A = zeros(Rat, 3, 3)
        for root in 1:5
            v = zeros(Rat, 3)
            for S in combinations(setdiff(1:5, root), 2)
                V = [root; S]
                G = IG(BitMatrix(H.F.A[V,V] .== color))
                F = labelCanonically(PartiallyLabeledFlag(G, 1))
                v .+= [get(q.coeff, F, 0//1) for q in rows]
            end
            A .+= v * v' / (5 * binomial(4, 2)^2)
        end
        @test blocks[(mu, 0)] == A
    end
end

@testset "Self-complementary rows contribute only once" begin
    b = RazborovModel{CB,144,Rat}(complete_coloring(144))
    computeRazborovBasis!(b, 8; maxLabels=0, needsSlacks=true, coherent=true, antisymmetric=true)
    mu = only(keys(b.basis))
    @test modelBlockSizes(b) == Dict(mu => 6, (mu, 0) => 5)
end
