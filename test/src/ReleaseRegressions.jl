using FlagSOS, Test, JuMP

@testset "Induced flag defaults" begin
    T = InducedFlag{Graph}
    C = InducedFlag{Graph,true}
    L = PartiallyLabeledFlag{T}
    edge = Graph(Bool[0 1; 1 0])
    @test T(edge) isa C
    @test one(T) == one(C)
    @test generateAll(T, 3, 10) == generateAll(C, 3, [10])
    @test eltype(generateAll(L, 3, [1, 10])) === PartiallyLabeledFlag{C}
    @test L(T(edge), 1) isa PartiallyLabeledFlag{C}
    @test QuantumFlag{T,Int}(T(edge) => 1) isa QuantumFlag{C,Int}

    m = FlagModel{T}()
    m.objective = 1 * T(edge)
    @test m isa FlagModel{C,:limit,Int}
    @test m.objective == 1 * C(edge)
    @test FlagModel{T,Rational{Int}}() isa FlagModel{C,:limit,Rational{Int}}
    @test FlagModel{T,5,Rational{Int}}() isa FlagModel{C,5,Rational{Int}}
    @test FlagModel{InducedFlag{Graph,false}}() isa FlagModel{InducedFlag{Graph,false},:limit,Int}
end

@testset "Non-induced finite and limit products" begin
    DG = DirectedGraph{false}
    edge = DG(Bool[0 1; 0 0])
    rooted = PartiallyLabeledFlag(edge, 1)
    expected = labelCanonically(PartiallyLabeledFlag(DG(Bool[0 1 1; 0 0 0; 0 0 0]), 1))
    @test FlagSOS.glueFinite(:limit, rooted, rooted) == expected

    unrooted = PartiallyLabeledFlag(edge, 0)
    disjoint = labelCanonically(PartiallyLabeledFlag(DG(Bool[
        0 1 0 0
        0 0 0 0
        0 0 0 1
        0 0 0 0
    ]), 1))
    @test FlagSOS.glueFinite(:limit, rooted, unrooted) == disjoint
    @test FlagSOS.glueFinite(:limit, unrooted, rooted) == disjoint
    @test FlagSOS.glueFinite(:limit, rooted, unrooted, [1, 3]) == expected
    mixed = FlagSOS.glueFinite(5, rooted, unrooted)
    @test mixed == FlagSOS.glueFinite(5, unrooted, rooted)
    # Six of the twenty ordered pairs avoid both vertices of the rooted edge.
    @test get(mixed.coeff, disjoint, 0) == 3 // 10

    forbidden = FlagModel{DG}()
    addForbiddenFlag!(forbidden, edge)
    @test isempty(FlagSOS.glueFinite(:limit, rooted, rooted; base_model=forbidden).coeff)

    C = ConstantWeightCode{3,4}
    word = C(ones(Bool, 1, 3))
    @test glue(word, word, [1, 2, 4]; isAllowed=_ -> error("invalid code reached filter")) === nothing
    finite = FlagSOS.glueFinite(11, word, word)
    @test !isempty(finite.coeff)
    @test all(FlagSOS.isAllowed, keys(finite.coeff))
end

@testset "JuMP and clustered low-rank assembly" begin
    @test buildJuMPModel(FlagModel{Graph}()).t === nothing
    @test buildJuMPModel(FlagModel{InducedFlag{Graph}}()).t === nothing
    @test addRazborovBlock!(FlagModel{Graph}(), 2; maxBlockSize=Inf) isa RazborovModel

    T = InducedFlag{Graph,true}
    m = FlagModel{T}()
    m.objective = -(1 * T(Bool[0 1; 1 0]))
    addRazborovBlock!(m, 2)
    computeSDP!(m)
    built = buildJuMPModel(m)
    @test objective_sense(built.model) == JuMP.MOI.MIN_SENSE
    @test coefficient(objective_function(built.model), built.t) == -1

    problem = buildClusteredLowRankModel(m)
    @test !problem.maximize
    @test problem.objective.freecoeff == Dict(:t => -1)
    @test sort([c.constant for c in problem.constraints]) == [-1, 0]
    @test all(c -> c.freecoeff[:t] == 1, problem.constraints)
    @test all(c -> any(k -> k[1] === :slack, keys(c.matrixcoeff)), problem.constraints)

    m.onlyFeasibility = true
    @test buildJuMPModel(m).t === nothing
    m.onlyFeasibility = false
    m.objective = nothing
    @test buildJuMPModel(m).t === nothing
end
