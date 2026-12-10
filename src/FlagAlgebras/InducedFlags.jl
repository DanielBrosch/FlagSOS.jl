export InducedFlag, toInduced, toNonInduced

"""
    InducedFlag{T, UpToIso} <: Flag where {T <: Flag}

Turns a given Flag into its induced equivalent. E.g. `InducedFlag{Graph}(P2)`, where `P2 = Graph(Bool[0 0 1; 0 0 1; 1 1 0])` is the path on three vertices, describes the Flag corresponding to the induced path density. Only makes sense if there is an equivalent to "edges" in the Flag type `T`.

Constructors, flag generation, and `FlagModel` use `UpToIso=true` when the
second parameter is omitted. In type annotations, `InducedFlag{T}` still
matches either mode. Use `InducedFlag{T,true}` for a concrete container type.
"""
struct InducedFlag{T,UpToIso} <: Flag where {T<:Flag,UpToIso}
    F::T
    InducedFlag(F::T) where {T<:Flag} = InducedFlag{T,true}(F)
    InducedFlag{T}(F::T) where {T<:Flag} = InducedFlag{T,true}(F)
    InducedFlag{T,UpToIso}(F::T) where {T<:Flag,UpToIso} = new(F)
    InducedFlag{T}(opts...) where {T<:Flag} = InducedFlag{T,true}(opts...)
    InducedFlag{T,UpToIso}(opts...) where {T<:Flag,UpToIso} = new(T(opts...))
    InducedFlag{T}(::Nothing) where {T<:Flag} = nothing
    InducedFlag{T,UpToIso}(::Nothing) where {T<:Flag,UpToIso} = nothing
end

_concrete_flag_type(::Type{T}) where {T} = T
_concrete_flag_type(::Type{InducedFlag{T}}) where {T<:Flag} = InducedFlag{T,true}
_concrete_flag_type(::Type{PartiallyLabeledFlag{T}}) where {T<:Flag} =
    PartiallyLabeledFlag{_concrete_flag_type(T)}

function Base.show(io::IO, F::InducedFlag{T,UpToIso}) where {T<:Flag,UpToIso}
    return print(io, "I$(F.F)")
end

function is_up_to_iso(::T) where {T<:Flag}
    return is_up_to_iso(T)
end

function is_up_to_iso(::Type{T}) where {T<:Flag}
    return false
end

function is_up_to_iso(::Type{InducedFlag{T,true}}) where {T<:Flag}
    return true
end

is_up_to_iso(::Type{InducedFlag{T}}) where {T<:Flag} = true

function ==(A::InducedFlag{T,UpToIso}, B::InducedFlag{T,UpToIso}) where {T<:Flag,UpToIso}
    return A.F == B.F
end
function hash(A::InducedFlag{T,UpToIso}, h::UInt) where {T<:Flag,UpToIso}
    return hash(A.F, hash(:InducedFlag, h))
end

function Base.one(
    ::Type{InducedFlag{T,UpToIso}}
)::InducedFlag{T,UpToIso} where {T<:Flag,UpToIso}
    return InducedFlag{T,UpToIso}(one(T))
end

function Base.one(F::InducedFlag{T,UpToIso})::InducedFlag{T,UpToIso} where {T<:Flag,UpToIso}
    return InducedFlag{T,UpToIso}(one(F.F))
end

Base.one(::Type{InducedFlag{T}}) where {T<:Flag} = one(InducedFlag{T,true})

Base.size(F::InducedFlag)::Int = size(F.F)

function labelCanonically(
    F::InducedFlag{T,UpToIso}
)::InducedFlag{T,UpToIso} where {T<:Flag,UpToIso}
    return InducedFlag{T,UpToIso}(label(F.F; removeIsolated=false)[1])
end

function countEdges(F::InducedFlag{T,UpToIso})::Vector{Int} where {T<:Flag,UpToIso}
    return countEdges(F.F)
end

function maxPredicateArguments(::Type{InducedFlag{T,UpToIso}}) where {T<:Flag,UpToIso}
    return maxPredicateArguments(T)
end

function predicateType(::Type{InducedFlag{T,UpToIso}}) where {T<:Flag,UpToIso}
    return predicateType(T)
end

maxPredicateArguments(::Type{InducedFlag{T}}) where {T<:Flag} = maxPredicateArguments(T)
predicateType(::Type{InducedFlag{T}}) where {T<:Flag} = predicateType(T)

function subFlag(
    F::InducedFlag{T,UpToIso}, vertices::AbstractVector{Int}
)::InducedFlag{T,UpToIso} where {T<:Flag,UpToIso}
    return InducedFlag{T,UpToIso}(subFlag(F.F, vertices))
end

function up_to_iso_fact(F::T) where {T<:Flag}
    return aut(F).size // factorial(size(F))
end

"""
    glue(F::InducedFlag{T, UpToIso}, G::InducedFlag{T, UpToIso}, p::Vector{Int})

Glues together the two induced Flags `F` and `G`, after applying the permutation `p` to the vertices of `F`. `p` may be a permutation involving more than `size(F)` vertices. Since these Flags describe induced densities, the result is a linear combination of every possible combination of "unknown" edges between the added vertices from eachothers perspectives (or equivalent). If the common part is different, they are orthogonal to each other and thus return an empty Vector.
"""
function glue(
    F::InducedFlag{T,UpToIso},
    G::InducedFlag{T,UpToIso},
    p::AbstractVector{Int};
    isAllowed=(f) -> true,
    label=true,
)::QuantumFlag{InducedFlag{T,UpToIso},Rational{Int}} where {T<:Flag,UpToIso}
    n = size(F)
    m = size(G)

    # Check if the overlap is identical
    commonPartF = [i for (i, c) in enumerate(p[1:n]) if c in 1:m]
    commonPartG = [c for c in p[1:n] if c in 1:m]
    if subFlag(F, commonPartF) != subFlag(G, commonPartG)
        return QuantumFlag{InducedFlag{T,UpToIso},Rational{Int}}()
    end

    # Regular glue 
    fg = glue(F.F, G.F, p)#; isAllowed = isAllowed)

    if fg === nothing
        return QuantumFlag{InducedFlag{T,UpToIso},Rational{Int}}()
    end

    # if U == InducedFlag{T, UpToIso}

    if !(fg isa QuantumFlag)
        fg = 1 // 1 * fg
    end

    res = QuantumFlag{InducedFlag{T,UpToIso},Rational{Int}}()

    tmp = QuantumFlag{
        EdgeMarkedFlag{InducedFlag{T,UpToIso},predicateType(InducedFlag{T,UpToIso})},
        Rational{Int},
    }()

    for (FG, c) in fg.coeff

        # Determine all ways to combine the leaves of the sunflower
        pred = findUnknownPredicates(FG, [collect(1:m), p[1:n]])

        if length(pred) > 1
            @error "TODO: Multiple predicate types"
        end

        pred = pred[1]

        FGMarked = EdgeMarkedFlag{InducedFlag{T,UpToIso}}(InducedFlag{T,UpToIso}(FG), pred)
        tmp += (c // 1) * FGMarked
        # res += sum(c//1 * G for (G, c) in zeta(FGMarked; label=true, isAllowed=isAllowed).coeff)
    end

    if label
        tmp = labelCanonically(tmp)
    end
    res = zeta(tmp; label=label, isAllowed=isAllowed)
    if UpToIso

        # @show F, G, p
        k = length(commonPartF)
        @assert !label || k == 0
        # @show k
        # @assert Set(commonPartG) == Set(1:k)

        in_fact =
            1 // (
                up_to_iso_fact(PartiallyLabeledFlag(F, k)) *
                up_to_iso_fact(PartiallyLabeledFlag(G, commonPartG))
            )
        # in_fact = 1 // (up_to_iso_fact(PartiallyLabeledFlag(F, k)) * up_to_iso_fact(PartiallyLabeledFlag(G, k)))

        for f in keys(res.coeff)
            # @show f, in_fact, up_to_iso_fact(PartiallyLabeledFlag(f, k))
            res.coeff[f] *= in_fact * up_to_iso_fact(PartiallyLabeledFlag(f, k))
        end
    end

    return res
    # elseif U == T
    #     # Convert to non-induced
    #     predF = [glue(f, FG, p) for f in findUnknownPredicates(F.F, Vector{Int}[])]
    #     predG = [
    #         glue(FG, g, collect(1:size(FG))) for
    #         g in findUnknownPredicates(G.F, Vector{Int}[])
    #     ]
    #     @views pred = unique(vcat(predF, predG))

    #     res = QuantumFlag{T,Rational{Int}}(
    #         glue(Fs...) => (-1)^length(Fs) for Fs in combinations(pred)
    #     )
    #     res.coeff[FG] = 1

    #     return res
    # else
    #     error("Gluing $(InducedFlag{T, UpToIso}) with target type $U not implemented.")
    #     return missing
    # end
end

function glueFinite(
    N,
    F::InducedFlag{T,UpToIso},
    G::InducedFlag{T,UpToIso};
    # p::AbstractVector{Int}=vcat(collect((size(G)+1):(size(G)+size(F))), 1:size(G));
    labelFlags=true,
    # isAllowed=(f) -> true,
    base_model=nothing,
    n_outer=size(F) + size(G),
) where {T<:Flag,UpToIso}
    return unlabel(
        glueFinite(
            N,
            PartiallyLabeledFlag(F, 0),
            PartiallyLabeledFlag(G, 0);
            labelFlags=labelFlags,
            base_model=base_model,
            n_outer=n_outer,
        ),
    )
end

function glueFinite(
    N,
    F::PartiallyLabeledFlag{InducedFlag{T,UpToIso}},
    G::PartiallyLabeledFlag{InducedFlag{T,UpToIso}};
    # p::AbstractVector{Int}=vcat(1:(F.n), (size(G)+1):(size(G)+size(F)-F.n));
    labelFlags=true,
    base_model=nothing,
    n_outer=size(F) + size(G) - F.n,
) where {T<:Flag,UpToIso}
    @assert labelFlags

    t = type(F)
    @assert type(G) == t

    lvl = size(F) + size(G) - F.n
    # Share products of the requested sizes across multipliers, rather than
    # sampling every smaller degree and every other split of the same degree.
    factor_sizes = minmax(size(F), size(G))

    glueDict = if base_model === nothing
        sample_coefficients(
            InducedFlag{T,UpToIso},
            lvl,
            t;
            n_outer=n_outer,
            N=N,
            only_balanced=size(F) == size(G),
            factor_sizes=factor_sizes,
            base_model=base_model,
        )[3]
    else
        # @show (InducedFlag{T,UpToIso}, lvl, t, size(F) == size(G))
        # Finite products and density lifts (:limit) share the model cache.
        # Use the actual population, including any reserved-vertex adjustment.
        get!(base_model.glue_cache, (InducedFlag{T,UpToIso}, lvl, t, size(F) == size(G), n_outer, N, factor_sizes)) do
            sample_coefficients(
                InducedFlag{T,UpToIso},
                lvl,
                t;
                n_outer=n_outer,
                N=N,
                only_balanced=size(F) == size(G),
                factor_sizes=factor_sizes,
                base_model=base_model,
            )[3]
        end
    end

    return get(glueDict, (labelCanonically(F), labelCanonically(G)), 0 * F)
end

function glueFinite(
    N,
    F::PartiallyLabeledFlag{PartiallyLabeledFlag{InducedFlag{T,UpToIso}}},
    G::PartiallyLabeledFlag{PartiallyLabeledFlag{InducedFlag{T,UpToIso}}};
    # p::AbstractVector{Int}=vcat(1:(F.n), (size(G)+1):(size(G)+size(F)-F.n));
    labelFlags=true,
    base_model=nothing,
    n_outer=size(F) + size(G) - F.n
) where {T<:Flag,UpToIso}
    @assert labelFlags

    inner_n = F.F.n
    @assert inner_n == G.F.n

    F_no_inner_label = PartiallyLabeledFlag{InducedFlag{T,UpToIso}}(F.F.F, F.n)
    G_no_inner_label = PartiallyLabeledFlag{InducedFlag{T,UpToIso}}(G.F.F, G.n)

    FG = glueFinite(
        N, F_no_inner_label, G_no_inner_label; labelFlags=labelFlags, base_model=base_model, n_outer=n_outer
    )

    return sum(
        c * PartiallyLabeledFlag{PartiallyLabeledFlag{InducedFlag{T,UpToIso}}}(
            PartiallyLabeledFlag{InducedFlag{T,UpToIso}}(f.F, inner_n), f.n
        ) for (f, c) in FG.coeff
    )
end

# function glueFinite(
#     N,
#     F::PartiallyLabeledFlag{InducedFlag{T,UpToIso}},
#     G::PartiallyLabeledFlag{InducedFlag{T,UpToIso}},
#     p::AbstractVector{Int}=vcat(1:(F.n), (size(G)+1):(size(G)+size(F)-F.n));
#     labelFlags=true,
#     isAllowed=(f) -> true,
# ) where {T<:Flag,UpToIso}
#     # @show N, F, G, p
#     # @show glueFinite_internal(N, PartiallyLabeledFlag(F.F.F, F.n), PartiallyLabeledFlag(G.F.F, G.n), p; labelFlags=false, isAllowed=isAllowed)
#     # @show tmp = glueFinite_internal(
#     #         N, toNonInduced(F), toNonInduced(G), p; labelFlags=false, isAllowed=isAllowed
#     #     )
#     # @show tmp = toInduced(tmp)
#     # @show typeof(tmp)
#     # @show labelCanonically(tmp)

#     res = toInduced(
#         glueFinite(
#             N, toNonInduced(F), toNonInduced(G), p; labelFlags=false, isAllowed=isAllowed
#         ),
#         UpToIso,
#     )
#     if labelFlags
#         return labelCanonically(res)
#     end
#     return res
# end

function distinguish(
    F::InducedFlag{T,UpToIso}, v::Int, W::BitVector
)::UInt where {T<:Flag,UpToIso}
    return distinguish(F.F, v, W)
end

function isolatedVertices(F::InducedFlag{T,UpToIso})::BitVector where {T<:Flag,UpToIso}
    # return isolatedVertices(F.F)
    return BitVector((false for _ in 1:size(F)))
end

function isAllowed(F::InducedFlag{T,UpToIso}, e) where {T<:Flag,UpToIso}
    return isAllowed(F.F, e)
end

function addPredicates(
    F::InducedFlag{T,UpToIso}, preds::Vector{U}
) where {T<:Flag,U<:Predicate,UpToIso}
    tmp = addPredicates(F.F, preds)
    if tmp === nothing
        return nothing
    end
    if tmp isa Vector
        return [InducedFlag{T,UpToIso}(f) for f in tmp]
    end
    return InducedFlag{T,UpToIso}(tmp)
end

function permute(F::InducedFlag{T,UpToIso}, p::AbstractVector{Int}) where {T<:Flag,UpToIso}
    # return InducedFlag{T, UpToIso}(glue(F.F, one(T), p))
    return InducedFlag{T,UpToIso}(permute(F.F, p))
end

function findUnknownPredicates(
    F::InducedFlag{T,UpToIso}, fixed::Vector{U}, predLimits::Vector
) where {T<:Flag,U<:AbstractVector{Int},UpToIso}
    return findUnknownPredicates(F.F, fixed, predLimits)
end

function isSym(F::InducedFlag, v1::Int, v2::Int)::Bool
    return isSym(F.F, v1, v2)
end

# function generateAll(
#     ::Type{InducedFlag{F}}, maxVertices::Int, maxPredicates::Vector{Int}
# ) where {F<:Flag}
#     tmp = generateAll(F, maxVertices, maxPredicates)
#     return [InducedFlag{F}(f) for f in tmp]
# end

# Reduction to a basis of induced densities (The quotient of Razborov)
function eliminateIsolated(F::InducedFlag{T,UpToIso}) where {T<:Flag,UpToIso}
    return eliminateIsolated(1 * F)
end

function eliminateIsolated(
    Fs::QuantumFlag{InducedFlag{T,UpToIso},D}
) where {T<:Flag,D,UpToIso}
    if length(Fs.coeff) == 0
        return Fs
    end
    res = QuantumFlag{InducedFlag{T,UpToIso},D}()
    resIsolated = QuantumFlag{InducedFlag{T,UpToIso},D}()
    for (F, c) in Fs.coeff
        v = isolatedVertices(F)
        if !any(v)
            res += D(c) * F
        else
            preds = findUnknownPredicates(F, [(1:size(F))[.!v]])
            markedF = EdgeMarkedFlag{InducedFlag{T,UpToIso}}(F, preds)
            resIsolated +=
                D(c) * (
                    F - zeta(markedF; label=true) +
                    labelCanonically(subFlag(F, (1:size(F))[.!v]))
                )
        end
    end
    return res + eliminateIsolated(resIsolated)
end

# Switching between induced and non-induced
function toInduced(F::Union{T,QuantumFlag{T}}, UpToIso=true) where {T<:Flag}
    tmp = zeta(F)
    res = QuantumFlag{InducedFlag{T,UpToIso},Int}()
    for (G, c) in tmp.coeff
        fact = UpToIso ? up_to_iso_fact(G) : 1
        res += c * fact * InducedFlag{T,UpToIso}(G)
    end
    return res
end

function toNonInduced(
    F::QuantumFlag{InducedFlag{T,UpToIso}}
) where {T<:Flag,UpToIso}
    return sum(c * toNonInduced(f) for (f, c) in F.coeff)
end

function toNonInduced(
    F::InducedFlag{T,UpToIso}
) where {T<:Flag,UpToIso}
    tmp = moebius(F)
    res = QuantumFlag{T,Int}()
    fact = UpToIso ? 1 // up_to_iso_fact(F) : 1
    for (G, c) in tmp.coeff
        res += fact * c * G.F
    end
    return res
end

function isInducedFlag(T)
    return T <: InducedFlag
end

# For quotienting out linear dependencies
# E.g. adding isolated vertices results in a quantum flag equivalent to the original flag
function quotient(Fs::Vector{T}, isAllowed=(f) -> true) where {T<:Flag}
    oneVert = permute(T(), [1])
    # @show oneVert

    # @show Fs

    n = maximum(size.(Fs); init=1)

    res = QuantumFlag{T,Rational{Int}}[]
    # res = Dict()
    ek = 1 * T()
    for newVerts in 1:n
        ek = ek * oneVert
        # @error "Better to do vertex by vertex, filter by allowed every time"
        for f in Fs
            size(f) + newVerts > n && continue
            tmp = labelCanonically(ek * f - 1 // 1 * f)
            # size(f) == n && continue
            # if newVerts == 1
            #     tmp = labelCanonically(oneVert * f - 1//1 * f)
            # else
            #     tmp = labelCanonically(oneVert * (oneVert * f) - 1//1 * f)
            # end
            # @show tmp
            # if any(tmp.coeff) do (G, _)
            #     isAllowed(G) && !in(G, Fs)
            # end
            #     @info "Missing some flags to eliminate product of $f"
            #     continue
            # end
            # res[f] = tmp
            filter!(x -> isAllowed(x.first), tmp.coeff)
            # @show length(res) + 1
            # @show f
            # @show oneVert * f
            if !iszero(tmp)
                push!(res, labelCanonically(tmp))
            end
            break
        end
    end
    return res
    # n = length(Fs)
    # m = length(res)
    # A = zeros(Rational{Int}, m,n)
    # display(res)
    # for (f, g) in res 
    #     i = findfirst(x->x==f, Fs)
    #     A[i, findfirst(x->x==f, Fs)] = 1
    #     @show f
    #     @show g.coeff
    #     for (h, c) in g.coeff
    #         A[i, findfirst(x->x==h, Fs)] = -c 
    #     end
    # end
    # display(A)

    # for i = m:-1:1
    #     j = findlast(x->!iszero(x), A[i, :])
    #     A[i, :] .//= A[i, j]
    #     @show (i,j)
    #     for k = m:-1:1
    #         k == i && continue
    #         A[k, :] -= A[k, j] * A[i, :]
    #     end
    # end
    # A
end

function toInduced(
    F::Union{PartiallyLabeledFlag{T},QuantumFlag{PartiallyLabeledFlag{T}}}, UpToIso=true
) where {T<:Flag}
    tmp = zeta(F)
    res = QuantumFlag{PartiallyLabeledFlag{InducedFlag{T,UpToIso}},Int}()
    for (G, c) in tmp.coeff
        GL = PartiallyLabeledFlag{InducedFlag{T,UpToIso}}(InducedFlag{T,UpToIso}(G.F), G.n)
        fact = UpToIso ? up_to_iso_fact(GL) : 1
        res += c * fact * GL
    end
    return res
end

function toNonInduced(
    F::QuantumFlag{PartiallyLabeledFlag{InducedFlag{T,UpToIso}}}
) where {T<:Flag,UpToIso}
    return sum(c * toNonInduced(f) for (f, c) in F.coeff)
end

function toNonInduced(
    F::PartiallyLabeledFlag{InducedFlag{T,UpToIso}}
) where {T<:Flag,UpToIso}
    tmp = moebius(F)
    res = QuantumFlag{PartiallyLabeledFlag{T},Int}()
    fact = UpToIso ? 1 // up_to_iso_fact(F) : 1
    for (G, c) in tmp.coeff
        res += fact * c * PartiallyLabeledFlag(G.F.F, G.n)
    end
    return res
end

function labelCanonically(
    F::PartiallyLabeledFlag{InducedFlag{T,UpToIso}}
)::PartiallyLabeledFlag{InducedFlag{T,UpToIso}} where {T<:Flag,UpToIso}
    return label(F; removeIsolated=false)[1]
end

function sample_coefficients_old(
    ::Type{InducedFlag{T,UpToIso}},
    n::Int,
    type::InducedFlag{T,UpToIso};
    n_outer::Int=n,
    base_model=nothing,
    all_flags::Vector{PartiallyLabeledFlag{InducedFlag{T,UpToIso}}}=generateAll(
        PartiallyLabeledFlag{InducedFlag{T,UpToIso}},
        n,
        [size(type), 10000];
        initial_flag=PartiallyLabeledFlag{InducedFlag{T,UpToIso}}(type, size(type)),
        withProperty=x -> isAllowed(base_model, x),
        withPropertyMarked=x -> isAllowed(base_model, x),
    ),
    N=:limit,
    only_balanced=true,
) where {T<:Flag,UpToIso}
    @info "Sampling $T for n=$n of type $type"
    @assert UpToIso
    k = size(type)

    only_balanced && @assert iseven(n - k)
    t = only_balanced ? Int((n - k) / 2) : n

    idx_flags = only_balanced ? filter(x -> size(x) == t + k, all_flags) : all_flags
    glue_flags = N == :limit ? filter(x -> size(x) == n, all_flags) : all_flags

    res = Dict()

    for t1 in 0:(n-k)
        only_balanced && t1 != t && continue
        t2 = n - k - t1

        for G in glue_flags
            nG = size(G)
            n_free = nG - k

            ov = t1 + t2 - n_free

            @assert n_free == t1 + t2 - ov

            # Number of ways to place the two sets of free verts
            fact = if N == :limit
                1 // (binomial(n_free, t1))
            else
                1 // (
                    binomial(n_free, ov) *
                    binomial(n_free - ov, t1 - ov) *
                    binomial(n_free - t1, t2 - ov)
                )
            end

            # Probability to hit n_free many vertices
            fact2 = if N == :limit
                1 // 1
            else
                (
                    binomial(N - k, ov) *
                    binomial(N - k - ov, t1 - ov) *
                    binomial(N - k - t1, t2 - ov)
                ) // (binomial(N - k, t1) * binomial(N - k, t2))
            end
            # if ov > 0 
            #     fact2 *= 2
            # end
            for c in combinations((k+1):nG, t1)
                # @show n, t, c, vcat(1:k, c), G
                F1 = labelCanonically(subFlag(G, vcat(1:k, c)))

                # zero, unless finite FA
                other_inds = setdiff((k+1):nG, c)

                for d in combinations(c, ov)
                    # @show n, nG, t, ov, c, d, other_inds, fact2
                    F2 = labelCanonically(subFlag(G, sort!(vcat(1:k, d, other_inds))))
                    # @show F1
                    # @show F2
                    @assert size(F1) == t1 + k
                    @assert size(F2) == t2 + k
                    res[(F1, F2)] =
                        get(
                            res,
                            (F1, F2),
                            QuantumFlag{
                                PartiallyLabeledFlag{InducedFlag{T,UpToIso}},Rational{Int}
                            }(),# - glueFinite(N, F1, F2),
                        ) + fact * fact2 * G
                end
            end
        end
    end

    return idx_flags, glue_flags, res
end

# Label extension types relative to their fixed base labels. With an empty base,
# use the underlying flag, matching InducedFlag's canonical labeling convention.
function _label_sampling_type(F::InducedFlag, k::Int)
    input = iszero(k) ? F.F : PartiallyLabeledFlag(F, k)
    canonical, type_aut, _, p = label(input; removeIsolated=false)
    canonical_type = iszero(k) ? typeof(F)(canonical) : canonical.F
    return canonical_type, type_aut, convert(Vector{Int}, p)
end

# Entry ov + 1 is the sampling weight for two petals with overlap ov.
function _petal_sampling_weights(N, n_outer::Int, type_size::Int, a::Int, b::Int)
    n_free = n_outer - type_size
    if N == :limit
        return [1 // (binomial(n_free, a) * binomial(n_free - a, b))]
    end

    population_free = N - type_size
    pair_count = binomial(population_free, a) * binomial(population_free, b)
    # The ratio of pair counts for a fixed overlap equals the ratio of union counts.
    return [
        (binomial(population_free, a + b - ov) // binomial(n_free, a + b - ov)) /
        pair_count for ov in 0:min(a, b)
    ]
end

function _sample_flag_products!(
    res,
    G::FT,
    output_flag::FT,
    n::Int,
    N,
    only_balanced::Bool,
    sampling_weights,
    petal_labels,
    unlabel_factor::Rational{Int};
    factor_sizes=nothing,
) where {FT<:PartiallyLabeledFlag}
    type_size = G.n
    n_outer = size(G)
    non_type_verts = (type_size+1):n_outer
    max_petal_size = n - type_size
    half_size = div(max_petal_size, 2)
    petal_sizes = factor_sizes === nothing ?
        (only_balanced ? (half_size:half_size) : (0:max_petal_size)) :
        unique((factor_sizes[1] - type_size, factor_sizes[2] - type_size))

    # Classify each subset once, independently of its partner. Pair counting
    # below needs only these class indices and the size of the intersection.
    flags = FT[]
    flag_indices = Dict{FT,Int}()
    petals = Dict{Int,Vector{Tuple{Vector{Int},Int}}}()
    subset_indices = Dict{Vector{Int},Int}()
    for a in petal_sizes
        subsets = Tuple{Vector{Int},Int}[]
        for S in combinations(non_type_verts, a)
            raw = subFlag(G, vcat(1:type_size, S))
            F = get!(petal_labels, raw) do
                labelCanonically(raw)
            end
            index = get!(flag_indices, F) do
                push!(flags, F)
                length(flags)
            end
            push!(subsets, (S, index))
            N == :limit && (subset_indices[S] = length(subsets))
        end
        petals[a] = subsets
    end

    first_sizes = factor_sizes === nothing ?
        (only_balanced ? (half_size:half_size) : (0:half_size)) :
        ((factor_sizes[1] - type_size):(factor_sizes[1] - type_size))
    for a in first_sizes
        second_sizes = factor_sizes === nothing ?
            (only_balanced ? (a:a) : (a:(max_petal_size-a))) :
            ((factor_sizes[2] - type_size):(factor_sizes[2] - type_size))
        for b in second_sizes
            counts = Dict{NTuple{3,Int},Int}()
            for (i, (S1, f1)) in enumerate(petals[a])
                # Commutativity lets us count unordered pairs of equal sizes.
                # At the limit, enumerate only disjoint partners, not all pairs.
                partners = N == :limit ?
                    (subset_indices[S2] for S2 in combinations(setdiff(non_type_verts, S1), b)) :
                    ((a == b ? i : 1):length(petals[b]))
                for j in partners
                    a == b && j < i && continue
                    S2, f2 = petals[b][j]
                    ov = N == :limit ? 0 : count(in(S1), S2)
                    key = (min(f1, f2), max(f1, f2), ov)
                    multiplicity = a == b && i != j && f1 == f2 ? 2 : 1
                    counts[key] = get(counts, key, 0) + multiplicity
                end
            end
            weights = get!(sampling_weights, (type_size, a, b)) do
                _petal_sampling_weights(N, n_outer, type_size, a, b)
            end
            for ((f1, f2, ov), multiplicity) in counts
                coefficient = multiplicity * weights[ov+1] * unlabel_factor
                pairs = f1 == f2 ? ((f1, f2),) : ((f1, f2), (f2, f1))
                for (i, j) in pairs
                    product = get!(res, (flags[i], flags[j])) do
                        QuantumFlag{FT,Rational{Int}}()
                    end
                    product.coeff[output_flag] =
                        get(product.coeff, output_flag, 0 // 1) + coefficient
                end
            end
        end
    end
    return res
end

"""
    sample_coefficients(InducedFlag{T,UpToIso}, n, type;
                        n_outer=n, N=:limit, only_balanced=true, factor_sizes=nothing, ...)

Sample products of flags with the given fixed `type`. Return
`(idx_flags, glue_flags, coefficients)`, where `coefficients[(F, G)]` is a
quantum flag on `n_outer` vertices retaining all labels of `type`.

Balanced products have `size(F) == size(G) == (n + size(type)) / 2`.
Otherwise include all pairs with `size(F) + size(G) - size(type) <= n`.
Finite `N` includes overlaps between the free vertices of the two factors.
If `factor_sizes=(a,b)` is supplied, include only products with those factor
orders (in both orientations). These must satisfy the degree and balance
conditions above. This also restricts `idx_flags` to the requested orders.
"""
function sample_coefficients(
    ::Type{InducedFlag{T,UpToIso}},
    n::Int,
    type::InducedFlag{T,UpToIso};
    n_outer::Int=n,
    base_model=nothing,
    all_flags::Vector{PartiallyLabeledFlag{InducedFlag{T,UpToIso}}}=_generate_model_flags(
        PartiallyLabeledFlag{InducedFlag{T,UpToIso}},
        n_outer,
        [size(type), 10000], base_model;
        initial_flag=PartiallyLabeledFlag(type, size(type)),
    ),
    N=:limit,
    only_balanced=true,
    factor_sizes::Union{Nothing,Tuple{Int,Int}}=nothing,
) where {T<:Flag,UpToIso}
    @assert UpToIso
    k = size(type)
    @assert k <= n <= n_outer
    only_balanced && @assert iseven(n - k)
    if factor_sizes !== nothing
        factor_sizes = minmax(factor_sizes...)
        a, b = factor_sizes
        @assert k <= a <= b && a + b - k <= n
        only_balanced && @assert a == b == k + div(n - k, 2)
    end

    idx_flags = factor_sizes === nothing ?
        (only_balanced ? filter(F -> size(F) == k + div(n - k, 2), all_flags) : all_flags) :
        filter(F -> size(F) in factor_sizes, all_flags)
    glue_flags = filter(F -> size(F) == n_outer, all_flags)
    FT = PartiallyLabeledFlag{InducedFlag{T,UpToIso}}
    res = Dict{Tuple{FT,FT},QuantumFlag{FT,Rational{Int}}}()
    sampling_weights = Dict{NTuple{3,Int},Vector{Rational{Int}}}()
    petal_labels = Dict{FT,FT}()

    for G in glue_flags
        _sample_flag_products!(
            res, G, G, n, N, only_balanced, sampling_weights, petal_labels, 1 // 1;
            factor_sizes=factor_sizes,
        )
    end
    return idx_flags, glue_flags, res
end

"""
    sample_coefficients_downwards(InducedFlag{T,UpToIso}, n,
                                  unlabeled_type=one(InducedFlag{T,UpToIso});
                                  labeled_type=nothing, max_type_size=n, n_outer=n, N=:limit,
                                  only_balanced=true, ...)

Sample products for extension types containing the fixed base `unlabeled_type`,
then remove only the labels outside that base. Generate outer flags once for the
base and reuse them across all extension types.

Return `(idx_flags, glue_flags, coefficients)`. The first entry contains the
distinct factors appearing in the products; the second contains the outer flags
with the base labels. Keys of `coefficients` are pairs `(F, G)` of canonically
labeled factors, and values retain exactly the base labels.

If `labeled_type` is supplied, restrict to that exact extension type, preserving
its vertex labels. Otherwise canonicalize extension types while fixing the base
vertices pointwise. Balanced products have total degree `n`; unbalanced sampling
includes every pair of total degree at most `n`. Finite `N` includes overlapping
petals. `max_type_size` limits the number of labels in the extension types without
changing the product degree. `all_flags`, when supplied, must consist of flags of
the base type.
"""
function sample_coefficients_downwards(
    ::Type{InducedFlag{T,UpToIso}},
    n::Int,
    unlabeled_type::InducedFlag{T,UpToIso}=one(InducedFlag{T,UpToIso});
    labeled_type::Union{Nothing,InducedFlag{T,UpToIso}}=nothing,
    max_type_size::Int=n,
    n_outer::Int=n,
    base_model=nothing,
    all_flags::Vector{PartiallyLabeledFlag{InducedFlag{T,UpToIso}}}=_generate_model_flags(
        PartiallyLabeledFlag{InducedFlag{T,UpToIso}},
        n_outer,
        [size(unlabeled_type), 10000], base_model;
        initial_flag=PartiallyLabeledFlag(unlabeled_type, size(unlabeled_type)),
    ),
    N=:limit,
    only_balanced=true,
) where {T<:Flag,UpToIso}
    @assert UpToIso
    k = size(unlabeled_type)
    @assert k <= n <= n_outer
    @assert k <= max_type_size <= n

    target_type = nothing
    target_perm_inv = Int[]
    type_sizes = if labeled_type === nothing
        largest_type = only_balanced ? max_type_size - mod(n-max_type_size, 2) : max_type_size
        only_balanced ? (largest_type:-2:k) : (largest_type:-1:k)
    else
        s = size(labeled_type)
        @assert k <= s <= max_type_size
        @assert subFlag(labeled_type, 1:k) == unlabeled_type
        only_balanced && @assert iseven(n - s)
        target_type, _, target_perm = _label_sampling_type(labeled_type, k)
        target_perm_inv = inv_perm(target_perm)
        s:s
    end

    FT = PartiallyLabeledFlag{InducedFlag{T,UpToIso}}
    glue_flags = filter(F -> size(F) == n_outer, all_flags)
    res = Dict{Tuple{FT,FT},QuantumFlag{FT,Rational{Int}}}()
    sampling_weights = Dict{NTuple{3,Int},Vector{Rational{Int}}}()
    petal_labels = Dict{FT,FT}()

    for G in glue_flags
        covered_flags = Set{FT}()
        base_aut_size = aut(G).size

        for type_size in type_sizes
            non_type_verts = (type_size+1):n_outer
            for extra_type_pos in combinations((k+1):n_outer, type_size - k)
                type_pos = vcat(1:k, extra_type_pos)
                extension_type, type_aut, type_perm =
                    _label_sampling_type(subFlag(G.F, type_pos), k)
                target_type !== nothing && extension_type != target_type && continue

                vertex_order = vcat(type_pos[inv_perm(type_perm)], setdiff(1:n_outer, type_pos))
                G_base = permute(G.F, inv_perm(vertex_order))

                for type_p in type_aut
                    # Map a canonical extension back to the requested labels, if any.
                    p = target_type === nothing ? type_p : target_perm_inv[type_p]
                    G_flag, flag_aut, _, _ = label(PartiallyLabeledFlag(
                        permute(G_base, vcat(p, non_type_verts)), type_size,
                    ); removeIsolated=false)
                    G_flag in covered_flags && continue
                    push!(covered_flags, G_flag)

                    # Orbit-stabilizer gives the partial downward factor. The
                    # automorphism group of the underlying unlabeled flag cancels
                    # from unlabel_fact(G_flag) / unlabel_fact(G).
                    unlabel_factor = (factorial(n_outer-type_size) // factorial(n_outer-k)) *
                                     (base_aut_size // order(flag_aut))
                    _sample_flag_products!(
                        res, G_flag, G, n, N, only_balanced, sampling_weights, petal_labels, unlabel_factor
                    )
                end
            end
        end
    end

    idx_flags = unique!(FT[F for pair in keys(res) for F in pair])
    return idx_flags, glue_flags, res
end

function to_bernard(F::InducedFlag)
    return to_bernard(F.F)
end
