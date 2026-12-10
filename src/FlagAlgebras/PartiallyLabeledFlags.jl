export PartiallyLabeledFlag, type, unlabel

"""
    PartiallyLabeledFlag{T} <: Flag where {T<:Flag}

A Flag `F` where the first `n` vertices are labeled. May have isolated vertices in the labeled part. Labeling such a Flag canonically cannot swap vertices in the labeled part, meaning the Flags 2-1-o and 1-2-o are different. If swaps there should be allowed, use a `ColoredFlag{T}` instead.
"""
struct PartiallyLabeledFlag{T} <: Flag where {T<:Flag}
    F::T
    n::Int
    function PartiallyLabeledFlag{T}(F::T, n::Int) where {T<:Flag}
        C = _concrete_flag_type(T)
        if C !== T
            F isa C || throw(ArgumentError("Flag $F does not have the default type $C"))
            return PartiallyLabeledFlag{C}(F, n)
        end
        @assert size(F) >= n "More labeled vertices than vertices in the Flag."
        if F isa PartiallyLabeledFlag
            @assert F.n <= n "Double labeled flags need to increase labels!"
        end
        return new(F, n)
    end
    PartiallyLabeledFlag(F::T, n::Int) where {T<:Flag} = PartiallyLabeledFlag{T}(F, n)
    function PartiallyLabeledFlag{T}(opts::Vararg; n::Int=0) where {T<:Flag}
        PartiallyLabeledFlag{T}(T(opts...), n)
    end
    PartiallyLabeledFlag(F::T; n::Int=0) where {T<:Flag} = PartiallyLabeledFlag{T}(F, n)
    PartiallyLabeledFlag{T}(F::T; n::Int=0) where {T<:Flag} = PartiallyLabeledFlag{T}(F, n)

    function PartiallyLabeledFlag{T}(
        F::T, labeled_inds::AbstractVector{Int}
    ) where {T<:Flag}
        n = length(labeled_inds)
        p = zeros(Int, size(F))
        n_labeled = 0
        n_unlabeled = 0
        for i in 1:size(F)
            if i in labeled_inds
                n_labeled += 1
                p[i] = n_labeled
            else
                n_unlabeled += 1
                p[i] = n + n_unlabeled
            end
        end
        pF = permute(F, p)
        return PartiallyLabeledFlag{T}(pF, n)
    end

    function PartiallyLabeledFlag(F::T, labeled_inds::AbstractVector{Int}) where {T<:Flag}
        return PartiallyLabeledFlag{T}(F, labeled_inds)
    end
end

function free_verts(F::T) where {T<:Flag}
    return size(F)
end

function free_verts(F::QuantumFlag{T,D}) where {T<:Flag,D}
    return maximum(free_verts(f) for f in keys(F.coeff))
end

function free_verts(F::PartiallyLabeledFlag{T}) where {T<:Flag}
    return size(F) - F.n
end

function unlabel_fact(F::PartiallyLabeledFlag)
    return (factorial(free_verts(F)) // factorial(free_verts(F.F))) *
           (aut(F.F).size // aut(F).size)
end

function unlabel(F::PartiallyLabeledFlag{T}) where {T<:Flag}
    if is_up_to_iso(T)
        return unlabel_fact(F) * F.F
    else
        return F.F
    end
end

# function unlabel(F::QuantumFlag{PartiallyLabeledFlag{InducedFlag{T,true}},D}) where {T<:Flag,D}
#     return sum(c * unlabel(f) for (f, c) in F.coeff)
# end

function unlabel(F::QuantumFlag{PartiallyLabeledFlag{T},D}) where {T,D}
    return sum(c * unlabel(f) for (f, c) in F.coeff; init=0 * one(T))
end

function type(F::PartiallyLabeledFlag)
    return subFlag(F.F, 1:(F.n))
end

function Base.show(io::IO, T::PartiallyLabeledFlag)
    return print(io, "Flag($(T.F), $(T.n))")
end

function numLabels(F::PartiallyLabeledFlag)
    return F.n
end

function numLabels(F::QuantumFlag{PartiallyLabeledFlag{T},D}) where {D,T<:Flag}
    length(F.coeff) == 0 && return 0

    return maximum(numLabels(k) for k in keys(F.coeff))
end

struct LabelPredicate <: Predicate
    i::Int
end

function predicateType(::Type{PartiallyLabeledFlag{T}}) where {T<:Flag}
    return Union{LabelPredicate,predicateType(T)}
end

function permute(
    F::PartiallyLabeledFlag{T}, p::AbstractVector{Int}
)::PartiallyLabeledFlag{T} where {T<:Flag}
    F.n > 0 && @assert 1:(F.n) == p[1:(F.n)]

    tmp = permute(F.F, p)

    return PartiallyLabeledFlag{T}(tmp, F.n)
end

function permute(pred::LabelPredicate, p::AbstractVector{Int})
    return LabelPredicate(p[pred.i])
end

function ==(A::PartiallyLabeledFlag{T}, B::PartiallyLabeledFlag{T}) where {T<:Flag}
    return A.F == B.F && A.n == B.n
end

function hash(A::PartiallyLabeledFlag{T}, h::UInt) where {T<:Flag}
    return hash(A.F, hash(A.n, hash(:PartiallyLabeledFlag, h)))
end

function Base.one(F::PartiallyLabeledFlag{T})::PartiallyLabeledFlag{T} where {T<:Flag}
    return PartiallyLabeledFlag{T}(one(F.F), 0)
end

Base.size(F::PartiallyLabeledFlag)::Int = size(F.F)

function Base.:*(
    F::PartiallyLabeledFlag{T}, G::PartiallyLabeledFlag{T}; isAllowed=(f) -> true
) where {T<:Flag}
    if F.n > G.n
        return *(G, F; isAllowed=isAllowed)
    end
    n = size(F)
    m = size(G)

    # @show F, G, vcat(1:(F.n), (m+1):(m+n-F.n))
    return glue(F, G, vcat(1:(F.n), (m + 1):(m + n - F.n)); isAllowed=isAllowed)
end

function subFlag(
    F::PartiallyLabeledFlag{T}, vertices::AbstractVector{Int}
)::PartiallyLabeledFlag{T} where {T<:Flag}
    # sort to make sure labeled vertices are at the front
    if !issorted(vertices)
        sort!(vertices)
        error()
        @warn("Subflag vertices of a partially labeled Flag have been sorted!")
    end
    subF = subFlag(F.F, vertices)

    newLabeledNodes = length(intersect(1:(F.n), vertices))

    return PartiallyLabeledFlag{T}(subF, newLabeledNodes)
end

function isInducedFlag(::Type{PartiallyLabeledFlag{T}}) where {T}
    return isInducedFlag(T)
end

"""
    glue(F::PartiallyLabeledFlag{T}, G::PartiallyLabeledFlag{T}, p::Vector{Int})

Glues together the two partially labeled Flags `F` and `G`, after applying the permutation `p` to the vertices of `F`. `p` may be a permutation involving more than `size(F)` vertices, but should send the labeled part of `F` to the labeled part of `G`, without permuting indices there.
"""
function glue(
    F::PartiallyLabeledFlag{T},
    G::PartiallyLabeledFlag{T},
    p::AbstractVector{Int};
    isAllowed=(f) -> true,
) where {T<:Flag}
    F.n > 0 &&
        @assert 1:(F.n) == p[1:(F.n)] "Labeled vertices should be glued to labeled vertices without being permuted."

    FG = nothing
    try
        if isInducedFlag(T)
            @assert F.n == G.n
            FG = glue(F.F, G.F, p; label=false)
        else
            FG = glue(F.F, G.F, p)
        end
        # FG = glue(F.F, G.F, p; label=false)
    catch
        # @show F, G, p, F.F, G.F
        error()
    end
    FG === nothing && return nothing

    if FG isa QuantumFlag
        return QuantumFlag{PartiallyLabeledFlag{T},typeof(FG).parameters[2]}(
            PartiallyLabeledFlag{T}(f, max(F.n, G.n)) => d for (f, d) in FG.coeff
        )
    end
    return PartiallyLabeledFlag{T}(FG, max(F.n, G.n))
end

function glueFinite(
    N,
    F::PartiallyLabeledFlag{T},
    G::PartiallyLabeledFlag{T};
    labelFlags=true,
    base_model=nothing,
) where {T<:Flag}
    # Match the shared labels only. The first flag must not have extra labels
    # that the default permutation would identify with unlabeled vertices of G.
    if F.n > G.n
        return glueFinite(N, G, F; labelFlags=labelFlags, base_model=base_model)
    end
    p = vcat(1:F.n, (size(G) + 1):(size(G) + size(F) - F.n))
    return glueFinite(N, F, G, p; labelFlags=labelFlags, base_model=base_model)
end

function glueFinite(
    N,
    F::PartiallyLabeledFlag{T},
    G::PartiallyLabeledFlag{T},
    p::AbstractVector{Int};
    labelFlags=true,
    base_model=nothing,
) where {T<:Flag}
    return glueFinite_internal(N, F, G, p; labelFlags=labelFlags, base_model=base_model)
end

function is_up_to_iso(::Type{PartiallyLabeledFlag{T}}) where {T<:Flag}
    return is_up_to_iso(T)
end

function up_to_iso_fact(F::PartiallyLabeledFlag{T}) where {T<:Flag}
    return aut(F).size // factorial(size(F) - F.n)
end

function vertexColor(F::PartiallyLabeledFlag{T}, v::Int) where {T<:Flag}
    if v <= F.n
        return v
    else
        return F.n + 1
    end
end

function isSym(F::PartiallyLabeledFlag, v1::Int, v2::Int)::Bool
    return vertexColor(F, v1) == vertexColor(F, v2) && isSym(F.F, v1, v2)
end

"""
    isolatedVertices(F::PartiallyLabeledFlag)::BitVector

Returns the isolated, and un-labeled vertices of `F`.
"""
function isolatedVertices(F::PartiallyLabeledFlag)::BitVector
    isoV = isolatedVertices(F.F)
    isoV[1:(F.n)] .= false
    return isoV
end

function distinguish(F::PartiallyLabeledFlag{T}, v::Int, W::BitVector)::UInt where {T<:Flag}
    return distinguish(F.F, v, W)
end

function distinguish(P::LabelPredicate, v::Int, W::BitVector)::UInt
    return hash(P.i == v + 2 * W[P.i])
end

function one(::Type{PartiallyLabeledFlag{T}}) where {T<:Flag}
    return PartiallyLabeledFlag{T}(one(T), 0)
end

function findUnknownPredicates(
    F::PartiallyLabeledFlag{T}, fixed::Vector{U}, predLimits::Vector
) where {T<:Flag,U<:AbstractVector{Int}}
    return vcat([[]], findUnknownPredicates(F.F, fixed, predLimits[2:end]))
end

function findUnknownGenerationPredicates(
    F::PartiallyLabeledFlag{T}, fixed::Vector{U}, predLimits::Vector
) where {T<:Flag,U<:AbstractVector{Int}}
    if length(predLimits) > 0 && predLimits[1] <= F.n
        return LabelPredicate[]
    end
    return [
        LabelPredicate[
            LabelPredicate(i) for i in (F.n + 1):size(F) if !(i in vcat(fixed...))
        ],
    ]
end

function countEdges(F::PartiallyLabeledFlag{T})::Vector where {T<:Flag}
    cP = countEdges(F.F)
    # return [F.n, cP]
    return [[F.n], cP...]
end

function countTotalEdges(F::PartiallyLabeledFlag{T})::Int where {T<:Flag}
    return countTotalEdges(F.F)
end

function hasAtMostEdges(F::PartiallyLabeledFlag{T}, m::Vector) where {T<:Flag}
    return F.n <= m[1] && hasAtMostEdges(F.F, m[2:end])
end

function addPredicates(F::PartiallyLabeledFlag{T}, preds::Vector{U}) where {T<:Flag,U}
    labelPreds = filter(x -> x isa LabelPredicate, preds)
    otherPreds = filter(x -> !(x isa LabelPredicate), preds)

    F2s = length(otherPreds) > 0 ? addPredicates(F.F, otherPreds) : F.F
    F2s === nothing && return nothing

    if !(F2s isa Vector)
        F2s = [F2s]
    end
    res = PartiallyLabeledFlag{T}[]
    for F2 in F2s
        if length(labelPreds) == 0
            push!(res, PartiallyLabeledFlag{T}(F2, F.n))
            continue
            # return PartiallyLabeledFlag{T}(F2, F.n)
        end

        newLabels = setdiff!([p.i for p in labelPreds], 1:(F.n))

        pGoal = vcat(1:(F.n), newLabels, setdiff((F.n + 1):size(F), newLabels))
        p = zeros(Int, size(F))
        for i in 1:size(F)
            p[pGoal[i]] = i
        end
        F3 = permute(F2, p)
        push!(res, PartiallyLabeledFlag{T}(F3, F.n + length(newLabels)))
        # return PartiallyLabeledFlag{T}(F3, F.n + length(newLabels))

        # if U == LabelPredicate
        #     F2 = length(preds) > 0 ? addPredicates(F.F, preds) : F.F
        #     F2 === nothing && return nothing
        #     newLabels = setdiff!([p.i for p in p], 1:(F.n))

        #     pGoal = vcat(1:(F.n), newLabels, setdiff((F.n + 1):size(F), newLabels))
        #     p = zeros(Int, size(F))
        #     for i in 1:size(F)
        #         p[pGoal[i]] = i
        #     end
        #     F3 = permute(F2, p)
        #     return PartiallyLabeledFlag{T}(F3, F.n + length(newLabels))
        # else
        #     if length(preds) > 0
        #         F2 = addPredicates(F.F, p, preds)
        #     else
        #         # @show U 
        #         # @show length(p)
        #         # @show p
        #         F2 = addPredicates(F.F, p)
        #     end
        #     F2 === nothing && return nothing

        #     return PartiallyLabeledFlag{T}(F2, F.n)
        # end
    end
    return res
end

# function addPredicates(F::PartiallyLabeledFlag{T}, p::Vector{U}, preds::Vararg{Vector{U}}) where {T<:Flag, U<:Predicate}
#     F2 = addPredicates(F.F, p, preds)
#     F2 === nothing && return nothing

#     return PartiallyLabeledFlag{T}(F2, F.n)
# end

function isVariableVertex(F::PartiallyLabeledFlag{T}, v::Int) where {T<:Flag}
    return v > F.n
end

function maxPredicateArguments(::Type{PartiallyLabeledFlag{T}}) where {T<:Flag}
    return maxPredicateArguments(T)
end

function QuantumFlag{T}(F::QuantumFlag{PartiallyLabeledFlag{T},D}) where {T<:Flag,D}
    # res = QuantumFlag{T,D}()
    # for (f, c) in F.coeff
    #     f2 = f.F
    #     res.coeff[f2] = get(res.coeff, f2, 0) + c
    # end
    # return res
    return unlabel(F)
end

function isAllowed(F::PartiallyLabeledFlag{T}, p) where {T}
    if p isa LabelPredicate
        return true
    else
        return isAllowed(F.F, p)
    end
end

function to_bernard(F::PartiallyLabeledFlag)
    res = "$(size(F)) $(F.n) "
    res *= to_bernard(F.F)
    return res
end