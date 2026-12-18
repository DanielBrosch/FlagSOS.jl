export FlagModel,
    addLasserreBlock!,
    addForbiddenFlag!,
    addInequality!,
    addInequality_Lasserre!,
    addInequality_Razborov!,
    addEquality!,
    buildStandardModel,
    addRazborovBlock!,
    addBinomialBlock!,
    buildClusteredLowRankModel,
    add_verts,
    homogenize

using ClusteredLowRankSolver

"""
    FlagModel{T <: Flag, N, D} <: AbstractFlagModel{T, N, D}

A Flag-model with internal Flag type 'T'.

# Parameters
- `T`: Target Flag type
- `N`: Limit parameter, see `AbstractFlagModel`
- `D`: Data type of coefficients of the final optimization problem

"""
mutable struct FlagModel{T<:Flag,N,D} <: AbstractFlagModel{T,N,D}
    subModels::Vector{AbstractFlagModel{T,N,D}}
    forbiddenFlags::Set{T}
    objective::Union{QuantumFlag{T,D},Nothing}
    onlyFeasibility::Bool
    glue_cache::Dict
    FlagModel{T}() where {T<:Flag} = FlagModel{T,:limit,Int}()
    FlagModel{T,D}() where {T<:Flag,D} = FlagModel{T,:limit,D}()
    function FlagModel{T,N,D}() where {T<:Flag,D,N}
        C = _concrete_flag_type(T)
        C === T || return FlagModel{C,N,D}()
        return new{T,N,D}(AbstractFlagModel{T,N,D}[], Set{T}(), nothing, false, Dict())
    end
end

function Base.show(io::IO, m::FlagModel{T,N,D}) where {T,N,D}
    println(io, "Flag algebra model of type $T")
    if m.objective !== nothing
        println(io, "Objective: $(m.objective)")
    end
    return Base.show.(io, m.subModels)
end

function addForbiddenFlag!(m::FlagModel{T,N,D}, F::T) where {T<:Flag,N,D}
    Fl = labelCanonically(F)
    return push!(m.forbiddenFlags, Fl)
end

function addForbiddenFlag!(m::FlagModel{InducedFlag{T, U},N,D}, F::T) where {T<:Flag,N,D, U}
    # If non-induced, forbid all graphs that can be obtained by adding edges, as well.
    supGraphs = unique(labelCanonically.(collect(keys(zeta(F).coeff))))
    for G in supGraphs
        push!(m.forbiddenFlags, InducedFlag{T,U}(G))
    end
end

function computeSDP!(m::FlagModel, reservedVerts::Int)
    for (i,sm) in enumerate(m.subModels)
        @info "Computing SDP for submodel $i / $(length(m.subModels)):"
        computeSDP!(sm, reservedVerts)
    end
    _homogenize_sdp!(m)
end

# Induced densities of different orders must be lifted before their
# coefficients can be compared. This also handles submodels computed directly
# by callers, so both model builders invoke it as well as computeSDP!.
function _homogenize_sdp!(m::FlagModel{T}) where {T}
    isInducedFlag(T) || return nothing
    lvl = maximum((size(G) for sm in m.subModels for G in keys(sm.sdpData)); init=0)
    for sm in m.subModels
        all(size(G) == lvl for G in keys(sm.sdpData)) && continue
        data = Dict()
        for (G, blocks) in sm.sdpData
            lifted = size(G) == lvl ? 1 * G : add_verts(m, G, lvl)
            for (H, c) in lifted.coeff
                target = get!(data, H, Dict())
                for (mu, block) in blocks
                    contribution = c * block
                    target[mu] = haskey(target, mu) ? target[mu] + contribution : contribution
                end
            end
        end
        sm.sdpData = data
    end
    return nothing
end

function isAllowed(m::FlagModel{T,N,D}, F::T) where {T<:Flag,N,D}
    # return isAllowed(F) && !any(f -> isSubFlag(f, F), m.forbiddenFlags)
    return isAllowed(F) && !isSubFlag(m.forbiddenFlags, F)
end

function isAllowed(::Nothing, F::T) where {T<:Flag}
    # return isAllowed(F) && !any(f -> isSubFlag(f, F), m.forbiddenFlags)
    return isAllowed(F)
end

function isAllowed(m::FlagModel{T,N,D}, F::EdgeMarkedFlag{T}) where {T<:Flag,N,D}
    # return isAllowed(F) && !any(f -> isSubFlag(f, F), m.forbiddenFlags)
    return isAllowed(F) && !isSubFlag(m.forbiddenFlags, F)
end

function isAllowed(
    m::FlagModel{T,N,D}, F::EdgeMarkedFlag{PartiallyLabeledFlag{T}}
) where {T<:Flag,N,D}
    # return isAllowed(F) && !any(f -> isSubFlag(f, F), m.forbiddenFlags)
    return isAllowed(F) && !isSubFlag(m.forbiddenFlags, F)
end

function isAllowed(
    m::FlagModel{T,N,D}, F::EdgeMarkedFlag{PartiallyLabeledFlag{S}}
) where {T<:Flag,S<:Flag,N,D}
    # return isAllowed(F) && !any(f -> isSubFlag(f, F), m.forbiddenFlags)
    return isAllowed(F) && isAllowed(m, labelCanonically(F.F))
end

function isAllowed(m::FlagModel{T,N,D}, F::PartiallyLabeledFlag{T}) where {T<:Flag,N,D}
    F2 = labelCanonically(F.F)
    return isAllowed(m, F2)
end

function isAllowed(
    m::FlagModel{T,N,D}, F::PartiallyLabeledFlag{S}
) where {T<:Flag,S<:Flag,N,D}
    F2 = labelCanonically(F.F)
    return isAllowed(m, F2)
end

function _generate_model_flags(
    ::Type{PartiallyLabeledFlag{T}}, n, bounds, model::FlagModel{T};
    initial_flag=one(PartiallyLabeledFlag{T}), kwargs...,
) where {T<:InducedFlag}
    property = _GenerationForbidden(deepcopy(model.forbiddenFlags))
    return generateAll(
        PartiallyLabeledFlag{T}, n, bounds; initial_flag,
        withProperty=property, withPropertyMarked=property, kwargs...,
    )
end

"""
   addLasserreBlock!(m::FlagModel{T,N,D}) where {T<:Flag,N,D}

Adds an empty Lasserre block of internal flag type 'T' to 'm' and returns it. One should then use 'addFlag' to add generators to the block. 
"""
function addLasserreBlock!(m::FlagModel{T,N,D}) where {T<:Flag,N,D}
    lM = LasserreModel{T,N,D}(m)
    push!(m.subModels, lM)
    return lM
end

"""
   addLasserreBlock!(m::FlagModel{T,N,D}, maxEdges::Int; maxVertices = maxEdges * maxPredicateArguments(T)) where {T<:Flag,N,D}

Adds a symmetry reduced Lasserre block of internal flag type 'T' to 'm' and returns it. All flags with up to 'floor(maxEdges/2)' edges (resp. true predicates) with optionally at most 'floor(maxVertices/2)' vertices are added as generators of the block. The resulting hierarchy contains flags with at most 'maxEdges' edges and 'maxVertices' vertices.
"""
function addLasserreBlock!(
    m::FlagModel{T,N,D},
    maxEdges;
    maxVertices=if N == :limit
        maxEdges * maxPredicateArguments(T)
    else
        min(2 * N, maxEdges * maxPredicateArguments(T))
    end,
) where {T<:Flag,N,D}
    lM = LasserreModel{T,N,D}(m)
    push!(m.subModels, lM)

    # @show Int(floor(maxVertices / 2)), Int.(floor.(maxEdges / 2))
    Fs = generateAll(T, Int(floor(maxVertices / 2)), Int.(floor.(maxEdges / 2)))
    # display(Fs)
    for F in Fs
        if isAllowed(m, F)
            addFlag!(lM, F)
        end
    end

    return lM
end

"""
    addRazborovBlock!(m, lvl; maxLabels=lvl, maxBlockSize=100_000, maxGraphs=100_000, coherent=false, antisymmetric=false)

Add the flag squares of order `lvl`. With `coherent=true`, further reduce
each type by its automorphisms using [`coherentReduction`](@ref). This
preserves the cone and uses integer congruences, also for rational models.
For a split type `mu`, block keys are `(mu,i)` and the columns of
`block.blockSymmetry[mu].Q[i]` are combinations of `block.basis[mu]`.
Unsplit types keep the key `mu`. The size filter applies before reduction.

For complete two-colourings in `InducedFlag{EdgeColoredGraph{2,true},true}`,
forbid the uncoloured pair and pass `antisymmetric=true` to retain the
ordinary flag squares that change sign before squaring under colour exchange.
This adds at most one block, keyed by `(mu,0)`, on zero or one label.
`block.blockSymmetry[mu].antisymmetric` gives its signed ordinary graph rows.
The option is independent of `coherent` and defaults to `false`.
"""
function addRazborovBlock!(
    m::FlagModel{T,N,D},
    lvl::Int;
    maxLabels=lvl,
    maxBlockSize::Real=100_000,
    maxGraphs::Int=100_000,
    coherent::Bool=false,
    antisymmetric::Bool=false,
) where {T<:Flag,N,D}
    rM = RazborovModel{T,N,D}(m)
    res = computeRazborovBasis!(
        rM,
        lvl;
        maxLabels=maxLabels,
        maxBlockSize=maxBlockSize,
        maxGraphs=maxGraphs,
        needsSlacks=false,
        coherent=coherent,
        antisymmetric=antisymmetric,
    )
    if res == :limit
        return :limit
    end

    push!(m.subModels, rM)
    return rM
end

function addBinomialBlock!(m::FlagModel{T,N,D}, maxVerts, maxEdges) where {T<:Flag,N,D}
    rM = BinomialSquares{T,N,D}(maxVerts, maxEdges)
    push!(m.subModels, rM)
    return rM
end

function addInequality!(
    m::FlagModel{T,N,D}, g::QuantumFlag{U,D}, baseModel::B
) where {T<:Flag,U<:Flag,N,D,B<:AbstractFlagModel{U,N,D}}
    gl = labelCanonically(g)
    qM = QuadraticModule{T}(baseModel, gl)
    push!(m.subModels, qM)
    return qM
end

"""
    addInequality_Razborov!(m, g, lvl; coherent=false)

Multiply the inequality `g ≥ 0` by Razborov squares fitting in `lvl` vertices.
Set `coherent=true` to reduce the multiplier blocks, fixing any labels of `g`
pointwise. This option is independent of the main [`addRazborovBlock!`](@ref).
"""
function addInequality_Razborov!(
    m::FlagModel{T,N,D}, g::QuantumFlag{T,D}, lvl::Int; coherent::Bool=false,
) where {T<:Flag,N,D}
    gl = labelCanonically(g)
    k = maximum(size(G) for G in keys(gl.coeff))

    rM = RazborovModel{T,N,D}(m)
    computeRazborovBasis!(rM, lvl - k; needsSlacks=true, coherent=coherent)

    qM = QuadraticModule{T}(rM, gl)
    push!(m.subModels, qM)
    return qM
end

function addInequality_Razborov!(
    m::FlagModel{InducedFlag{T,UpToIso},N,D},
    g::QuantumFlag{InducedFlag{T,UpToIso},D},
    lvl::Int;
    coherent::Bool=false,
) where {T<:Flag,N,D,UpToIso}
    gl = labelCanonically(homogenize(m, g))

    # gl = homogenize(m, gl)
    # @assert allequal(size(G) for G in keys(gl.coeff))
    k = maximum(size(G) for G in keys(gl.coeff))

    rM = RazborovModel{InducedFlag{T,UpToIso},N,D}(m)
    computeRazborovBasis!(rM, lvl - k; needsSlacks=true, coherent=coherent)

    qM = QuadraticModule{InducedFlag{T,UpToIso}}(rM, gl)
    push!(m.subModels, qM)
    return qM
end

function addInequality_Razborov!(
    m::FlagModel{InducedFlag{T,UpToIso},N,D},
    g::QuantumFlag{PartiallyLabeledFlag{InducedFlag{T,UpToIso}},D},
    lvl::Int;
    coherent::Bool=false,
) where {T<:Flag,N,D,UpToIso}
    gl = labelCanonically(homogenize(m, g))

    types = type.(keys(gl.coeff))
    @assert allequal(types)
    t = types[1]
    # @show t
    # @assert allequal(size(G) for G in keys(gl.coeff))
    k = maximum(size(G) for G in keys(gl.coeff))

    rM = RazborovModel{PartiallyLabeledFlag{InducedFlag{T,UpToIso}},N,D}(m)
    # @show lvl - (k - size(t))
    computeRazborovBasis!(rM, lvl - (k - size(t)), t; needsSlacks=true, coherent=coherent)

    # global test = rM

    qM = QuadraticModule{
        InducedFlag{T,UpToIso},PartiallyLabeledFlag{InducedFlag{T,UpToIso}}
    }(
        rM, gl
    )
    push!(m.subModels, qM)
    return qM
end

function addInequality_Lasserre!(
    m::FlagModel{T,N,D},
    g::QuantumFlag{T,D},
    maxEdges;
    maxVertices=size(g) +
                floor((maxEdges - countEdges(g)[1]) / 2) * maxPredicateArguments(T),
) where {T<:Flag,N,D}
    gl = labelCanonically(g)

    genMaxEdges = Int(floor((maxEdges - countEdges(gl)[1]) / 2))
    genMaxVertices = Int(floor((maxVertices - size(gl)) / 2))

    lM = LasserreModel{T,N,D}(m)
    Fs = generateAll(T, genMaxVertices, genMaxEdges)

    for F in Fs
        if isAllowed(m, F)
            addFlag!(lM, F)
        end
    end

    qM = QuadraticModule{T}(lM, gl)
    push!(m.subModels, qM)
    return qM
end

function addInequality_Lasserre!(
    m::FlagModel{T,N,D},
    g::QuantumFlag{PartiallyLabeledFlag{T},D},
    maxEdges;
    maxVertices=size(g) +
                floor(Int, (maxEdges - countTotalEdges(g))) * maxPredicateArguments(T),
) where {T<:Flag,N,D}
    gl = labelCanonically(g)

    genMaxEdges = floor(Int, (maxEdges - countTotalEdges(gl)) / 2)
    genMaxVertices = floor(Int, (maxVertices - size(gl)) / 2)

    lM = LasserreModel{PartiallyLabeledFlag{T},N,D}(m)

    # @show genMaxEdges
    # @show maxVertices
    # @show genMaxVertices
    # @show size(g), size(gl)

    Fs = generateAll(
        PartiallyLabeledFlag{T},
        numLabels(gl) + genMaxVertices,
        [numLabels(gl), genMaxEdges],
    )

    # display(Fs)

    Fs = filter(x -> x.n == numLabels(gl), Fs)
    # display(Fs)

    for F in Fs
        if isAllowed(m, F)
            addFlag!(lM, F)
        end
    end

    qM = QuadraticModule{T,PartiallyLabeledFlag{T}}(lM, gl, 0)#numLabels(gl))
    push!(m.subModels, qM)
    return qM
end

function addEquality!(
    m::FlagModel{T,N,D},
    g::QuantumFlag{PartiallyLabeledFlag{T},D},
    maxEdges;
    # maxVertices=size(g) + (maxEdges - countEdges(g)[2]) * maxPredicateArguments(T),
    maxVertices=size(g) + (maxEdges - countTotalEdges(g)) * maxPredicateArguments(T),
) where {T<:Flag,N,D}
    gl = labelCanonically(g)

    # genMaxEdges = Int(floor((maxEdges - countEdges(gl)[2])))
    genMaxEdges = Int(floor((maxEdges - countTotalEdges(gl))))
    genMaxVertices = Int(floor((maxVertices - size(gl))))

    qM = EqualityModule{T,PartiallyLabeledFlag{T},N,D}(gl, 0; parent=m)

    # @show PartiallyLabeledFlag{T},
    # genMaxVertices + numLabels(gl),
    # [numLabels(gl), genMaxEdges]
    Fs = generateAll(
        PartiallyLabeledFlag{T},
        genMaxVertices + numLabels(gl),
        [numLabels(gl), genMaxEdges],
    )

    Fs = filter(x -> x.n == numLabels(gl), Fs)

    for F in Fs
        if isAllowed(m, F)
            push!(qM.basis, F)
        end
    end

    push!(m.subModels, qM)

    return qM
end

function addEquality!(
    m::FlagModel{T,N,D},
    g::QuantumFlag{T,D},
    maxEdges;
    # maxVertices=size(g) + (maxEdges - countEdges(g)[1]) * maxPredicateArguments(T),
    maxVertices=size(g) + (maxEdges - countTotalEdges(g)) * maxPredicateArguments(T),
) where {T<:Flag,N,D}
    gl = labelCanonically(g)

    # genMaxEdges = Int(floor((maxEdges - countEdges(gl)[1])))
    genMaxEdges = Int(floor((maxEdges - countTotalEdges(gl))))
    genMaxVertices = Int(floor((maxVertices - size(gl))))

    qM = EqualityModule{T,T,N,D}(gl; parent=m)

    Fs = generateAll(T, genMaxVertices, genMaxEdges)

    for F in Fs
        if isAllowed(m, F)
            push!(qM.basis, F)
        end
    end

    push!(m.subModels, qM)

    return qM
end

function add_verts(m::FlagModel, G::T, n::Int) where {T}
    vert = permute(one(T), 1:1)
    res = 1 * G
    for _ in (size(G) + 1):n
        # res = labelCanonically(*(vert, res; isAllowed=x -> isAllowed(m, x)))
        res = labelCanonically(*(vert, res; isAllowed=x -> isAllowed(m, x)))
        filter!(x -> isAllowed(m, x.first), res.coeff)
    end
    return res
end

function add_verts(m::FlagModel, G::InducedFlag{T,UpToIso}, n::Int) where {T,UpToIso}
    # Match the rooted overload: an already homogeneous density needs no lift.
    size(G) == n && return G
    # vert = permute(one(InducedFlag{T, UpToIso}), 1:1)
    # res = 1 * G
    # @info "Adding up to $n verts to $G "
    # for _ in (size(G) + 1):n
    #     # res = labelCanonically(*(vert, res; isAllowed=x -> isAllowed(m, x)))
    #     # res = labelCanonically(*(vert, res; isAllowed=x -> isAllowed(m, x)))
    #     # filter!(x -> isAllowed(m, x.first), res.coeff)
    #     @show vert, res
    #     res = glueFinite(:limit, vert, res; base_model=m)
    # end
    # Sampling with zero base labels still labels PartiallyLabeledFlag objects.
    # Forgetting that wrapper can change the canonical ordering (e.g. a Pasch
    # configuration). Match the unlabelled keys of the coefficient matrices.
    return labelCanonically(glueFinite(:limit, G, one(G); n_outer=n, base_model=m))
end

function add_verts(m::FlagModel, G::PartiallyLabeledFlag{T}, n::Int) where {T}
    # t = type(G)

    vert = PartiallyLabeledFlag{T}(permute(one(T), 1:1), 0)

    # @show vert
    res = 1 * G
    # @show res
    for _ in (size(G) + 1):n
        # @show *(vert, res; isAllowed=x -> isAllowed(m, x))
        res = labelCanonically(*(vert, res; isAllowed=x -> isAllowed(m, x)))
        # @show res
        filter!(x -> isAllowed(m, x.first), res.coeff)
    end
    return res
end

function add_verts(
    m::FlagModel, G::PartiallyLabeledFlag{InducedFlag{T,UpToIso}}, n::Int
) where {T,UpToIso}
    if size(G) == n
        return G
    end
    t = type(G)

    # vert = toInduced(
    #     PartiallyLabeledFlag{T}(permute(t.F, 1:(size(t) + 1)), size(t)), UpToIso
    # )
    # @show PartiallyLabeledFlag{T}(permute(t.F, 1:(size(t) + 1)), size(t))
    # @show G, vert
    # res = 1//1 * G
    # for _ in (size(G) + 1):n
    #     # @show *(vert, res; isAllowed=x -> isAllowed(m, x))
    #     # res = labelCanonically(*(vert, res; isAllowed=x -> isAllowed(m, x)))
    #     # filter!(x -> isAllowed(m, x.first), res.coeff)
    #     res = glueFinite(:limit, vert, res; base_model=m)
    # end

    return glueFinite(
        :limit, G, PartiallyLabeledFlag(type(G), G.n); n_outer=n, base_model=m
    )
end

function add_verts(
    m::FlagModel,
    G::PartiallyLabeledFlag{PartiallyLabeledFlag{InducedFlag{T,UpToIso}}},
    n::Int,
) where {T,UpToIso}
    inner_n = G.F.n

    G_no_inner_label = PartiallyLabeledFlag{InducedFlag{T,UpToIso}}(G.F.F, G.n)

    G_n = add_verts(m, G_no_inner_label, n)

    return sum(
        c * PartiallyLabeledFlag{PartiallyLabeledFlag{InducedFlag{T,UpToIso}}}(
            PartiallyLabeledFlag{InducedFlag{T,UpToIso}}(f.F, inner_n), f.n
        ) for (f, c) in G_n.coeff
    )
end

function add_verts(
    m::FlagModel, G::QuantumFlag{F,T}, n::Int=size(G)
) where {F<:InducedFlag,T}
    return sum(c * add_verts(m, g, n) for (g, c) in G.coeff; init=QuantumFlag{F,T}())
end

function add_verts(
    m::FlagModel, G::QuantumFlag{PartiallyLabeledFlag{F},T}, n::Int=size(G)
) where {F<:InducedFlag,T}
    return sum(
        c * add_verts(m, g, n) for (g, c) in G.coeff;
        init=QuantumFlag{PartiallyLabeledFlag{F},T}(),
    )
end

function homogenize(m::FlagModel, G::QuantumFlag{F,T}) where {F<:InducedFlag,T}
    return add_verts(m, G, size(G))
end

function homogenize(
    m::FlagModel, G::QuantumFlag{PartiallyLabeledFlag{F},T}
) where {F<:InducedFlag,T}
    return add_verts(m, G, size(G))
end

"""
    buildJuMPModel(m::FlagModel, replaceBlocks=Dict(), jumpModel=Model(), addBoundVars=false)

Build the JuMP relaxation. For optimization models, `result.t` is the lower
bound on the supplied objective. The JuMP objective minimizes `-result.t`,
preserving the sign of `objective_value` used by the original FlagSOS API.
`result.t` is `nothing` when there is no objective or in feasibility-only mode.
"""
function buildJuMPModel(
    m::FlagModel{T,N,D}, replaceBlocks=Dict(), jumpModel=Model(), addBoundVars=false
) where {T<:Flag,N,D}
    _homogenize_sdp!(m)
    variables = Dict()
    blocks = []
    constraints = []
    i = 1
    for sM in m.subModels
        jm, v, b, c = buildJuMPModel(
            sM, haskey(replaceBlocks, i) ? replaceBlocks[i] : Dict(), jumpModel
        )
        mergewith!(+, variables, v)
        push!(blocks, b)
        constraints = push!(constraints, c)
        i += 1
    end

    translate = Dict()
    if isInducedFlag(T)
        @assert allequal(size(G) for G in keys(variables))
        n = isempty(variables) ? 0 : size(first(keys(variables)))
        # flags = generateAll(
        #     T,
        #     n,
        #     [99999];
        #     withProperty=x -> isAllowed(m, x),
        #     withPropertyMarked=x -> isAllowed(m, x),
        # )
        # translate = Dict(G => add_verts(m, G, n) for G in flags)
    else
        # translate = Dict(G => 1 * G for G in keys(variables))
    end

    function get_translate(G)
        if isInducedFlag(T)
            return get!(translate, G, add_verts(m, G, n))
        else
            return get!(translate, G, 1 * G)
        end
    end

    if addBoundVars
        @warn "Adding bound variables"
        for F in keys(variables)
            fl = @variable(jumpModel, base_name = "lower$F", lower_bound = 0)
            fu = @variable(jumpModel, base_name = "upper$F", lower_bound = 0)
            variables[F] += fl - fu
            variables[one(F)] += fu
        end
    end

    t = nothing
    if m.objective !== nothing
        ∅ = labelCanonically(get_translate(one(T)))
        # @show ∅

        if !m.onlyFeasibility
            t = @variable(jumpModel, base_name = "t")
        end
        push!(constraints, Dict())
        objL = labelCanonically(m.objective)
        @assert objL == labelCanonically(objL)
        objective = labelCanonically(sum(
            (c * get_translate(G) for (G, c) in objL.coeff); init=QuantumFlag{T,D}(),
        ))

        for (G, c) in objective.coeff
            if !iszero(c) && !haskey(variables, G) && isAllowed(m, G)
                # @show G, c
                # @show labelCanonically(G)
                error(
                    "Not all Flags in the objective appear in the model! Add more generators.",
                )
                return nothing
            end
        end
        for (G, c) in variables
            if isAllowed(m, G) #&& (G != T())# || T() in keys(objective.coeff))
                # @show G
                @assert G == labelCanonically(G)
                ## TODO: For some bases, such as induced and non-induced, <= is enough here.
                # push!(constraints, c == (haskey(objective.coeff, G) ? objective.coeff[G] : 0))  
                # push!(constraints, c <= (haskey(objective.coeff, G) ? objective.coeff[G] : 0))
                # constraints[end][G] = @constraint(jumpModel, c == get(objective.coeff, G, 0) + t*get(∅.coeff, G, 0))

                # if isInducedFlag(T)
                #     # because flags sum to one
                #     constraints[end][G] = @constraint(
                #         jumpModel,
                #         c <= get(objective.coeff, G, 0) + t * get(∅.coeff, G, 0)
                #     )
                # else
                if m.onlyFeasibility
                    constraints[end][G] = @constraint(
                        jumpModel, base_name = "$G", c <= get(objective.coeff, G, 0)
                    )
                else
                    if base_nonnegative(T)
                        constraints[end][G] = @constraint(
                            jumpModel,
                            base_name = "$G",
                            c <= get(objective.coeff, G, 0) - t * get(∅.coeff, G, 0)
                        )
                    else
                        constraints[end][G] = @constraint(
                            jumpModel,
                            base_name = "$G",
                            c == get(objective.coeff, G, 0) - t * get(∅.coeff, G, 0)
                        )
                    end
                end
                # end

                # constraints[end][G] = @constraint(jumpModel, c <= get(objective.coeff, G, 0))
            end
        end
    end

    if m.objective !== nothing && !m.onlyFeasibility
        # if !(one(T) in keys(m.objective.coeff))
        #     @objective(jumpModel, Min, variables[one(T)])
        # else
        #     # @objective(jumpModel, Min, 0)
        #     @objective(jumpModel, Min, variables[one(T)] - m.objective.coeff[one(T)])
        # end
        @objective(jumpModel, Min, -t)
    end
    return (
        model=jumpModel,
        variables=variables,
        blocks=blocks,
        constraints=constraints,
        t=t,
    )
end

function roundResults(m::FlagModel, jumpModel, variables, blocks, constraints; prec=1e-5)
    ex = []

    for i in 1:length(m.subModels)
        exi = roundResults(
            m.subModels[i], jumpModel, variables, blocks[i], constraints[i]; prec=prec
        )
        push!(ex, exi)
    end

    return ex
end

function modelSize(m::FlagModel)
    return Partition(vcat([modelSize(sM).part for sM in m.subModels]...))
end

function modelBlockSizes(m::FlagModel)
    res = Dict()

    for (i, sm) in enumerate(m.subModels)
        for (mu, n) in modelBlockSizes(sm)
            res[(i, mu)] = n
        end
    end
    return res
end

function buildStandardModel(m::FlagModel{T,N,D}) where {T<:Flag,N,D}
    _homogenize_sdp!(m)
    obj = labelCanonically(m.objective)
    vars = union([collect(keys(sM.sdpData)) for sM in m.subModels]...)

    if isInducedFlag(T) && !isempty(vars)
        lvl = size(first(vars))
        obj = add_verts(m, obj, lvl)
    end

    filter!(F -> isAllowed(m, F), vars)
    blocks = Dict()
    blockSizes = Dict()
    for (i, sM) in enumerate(m.subModels)
        b = modelBlockSizes(sM)
        for mu in keys(b)
            blockSizes[(i, mu)] = b[mu] # negative = free variable
            if b[mu] >= 0
                blocks[(i, mu)] = Dict(
                    G => Symmetric(Matrix(sM.sdpData[G][mu])) for
                    G in vars if haskey(sM.sdpData, G) && haskey(sM.sdpData[G], mu)
                )
            else
                @assert b[mu] == -1 "TODO: Need to implement bigger free blocks"
                blocks[(i, mu)] = Dict(
                    G => Symmetric(Matrix([sM.sdpData[G][mu];;])) for
                    G in vars if haskey(sM.sdpData, G) && haskey(sM.sdpData[G], mu)
                )
            end
        end
    end

    return (obj=obj, vars=vars, blocks=blocks, blockSizes=blockSizes)
end

function buildClusteredLowRankModel(m::FlagModel{T,N,D}) where {T,N,D}
    obj, vars, blocks, blockSizes = buildStandardModel(m)
    o = one(T)

    varDicts = Dict(
        G => Dict{Any,Any}(
            mu => Matrix(B[G]) for (mu, B) in blocks if haskey(B, G) && blockSizes[mu] > 0
        ) for G in vars
    )

    # bound variables
    # for G in vars
    #     if G != o
    #         varDicts[G][(:lower, G)] = [1;;]
    #         varDicts[G][(:upper, G)] = [-1;;]
    #         varDicts[o][(:upper, G)] = [1;;]
    #     end
    # end

    freeVarDicts = Dict(
        G => Dict(
            mu => B[G][1, 1] for (mu, B) in blocks if haskey(B, G) && blockSizes[mu] < 0
        ) for G in vars
    )

    if isInducedFlag(T)
        lvl = maximum(size, vars; init=size(obj))
        unit = labelCanonically(1 * add_verts(m, o, lvl))
        # In a homogeneous induced basis the unit is a sum of densities, not
        # a single constant flag. Keep the bound as an explicit free variable.
        clObj = Objective(0, Dict(), Dict(:t => -1))
        clCons = Constraint[]
        for G in union(vars, keys(obj.coeff), keys(unit.coeff))
            isAllowed(m, G) || continue
            matrices = get(varDicts, G, Dict{Any,Any}())
            free = Dict{Any,Any}(get(freeVarDicts, G, Dict()))
            c = get(unit.coeff, G, 0)
            iszero(c) || (free[:t] = c)
            if base_nonnegative(T)
                matrices[(:slack, G)] = [1;;]
            end
            push!(clCons, Constraint(get(obj.coeff, G, 0), matrices, free))
        end
        return Problem(Minimize(clObj), clCons)
    end

    clObj = Objective(-get(obj.coeff, o, 0), get(varDicts, o, Dict()), get(freeVarDicts, o, Dict()))
    clCons = Constraint[]

    for G in vars
        G == o && continue
        # @show G
        # display(varDicts[G])
        # display(freeVarDicts[G])
        c = Constraint(get(obj.coeff, G, 0), varDicts[G], freeVarDicts[G])
        # @show c
        push!(clCons, c)
    end

    return Problem(Minimize(clObj), clCons)
end

function facialReduction(m::AbstractFlagModel)
    return error("TODO")
end

function verifySOS(m::FlagModel{T,N,D}, sol::Vector; io::IO=stdout) where {T,N,D}
    @assert length(sol) == length(m.subModels)

    Base.show(io, m)
    println(io)

    tmp = labelCanonically(
        sum(verifySOS(m.subModels[i], sol[i]; io=io) for i in 1:length(m.subModels))
    )

    println(io, "SOS result:")
    println(io, "$(tmp) >= 0")

    m.objective === nothing && return tmp
    if m.onlyFeasibility && T <: InducedFlag && is_up_to_iso(T)
        # The unit is a sum of all allowed induced densities. Measure the
        # coefficient excess on a common order, not against an empty flag.
        n = max(size(m.objective), size(tmp))
        target = QuantumFlag{T,Rational{BigInt}}(m.objective)
        rhs = labelCanonically(add_verts(m, target, n))
        lhs = labelCanonically(add_verts(m, tmp, n))
        excess = zero(Rational{BigInt})
        for G in union(keys(rhs.coeff), keys(lhs.coeff))
            isAllowed(m, G) || continue
            excess = max(excess, get(lhs.coeff, G, 0) - get(rhs.coeff, G, 0))
        end
        println(io, "Maximum coefficient excess over the target: $excess")
        return target + excess * one(T)
    end

    err = Rational{BigInt}(0)
    constTerm = Rational{BigInt}(0)
    for (F, c) in tmp.coeff
        if F == one(T)
            constTerm += c
        else
            d = get(m.objective.coeff, F, Rational{BigInt}(0)) - c
            # if d > 0 
            #     err += d
            # end
            if d > 0
                err += abs(d)
            end
        end
    end

    println(io, "\nSummary:")
    Base.show(io, m)

    println(io, "Constant:")
    println(io, "$(constTerm)")

    println(io, "Error:")
    println(io, "$(err)")

    if haskey(m.objective.coeff, T())
        constTerm -= m.objective.coeff[T()]
    end
    res = constTerm + err + m.objective
    println(io, "Final rigorous bound:")
    println(io, "$(res) >= 0")

    println(io, "Floating point bound (rounded appropriately):")
    first = true
    for (g, cR) in res.coeff
        c = Float64(cR, RoundUp)
        if c < 0 || (first && c > 0)
            print(io, " $c*$g")
            first = false
        else
            print(io, " + $c*$g ")
        end
    end
    println(io, " >= 0")

    return res
end
