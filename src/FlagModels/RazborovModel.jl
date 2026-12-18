export RazborovModel, computeRazborovBasis!

using SparseArrays, SDPSymmetryReduction

import SymbolicWedderburn as SW
import AbstractPermutations as AP
import PermutationGroups as PG

struct OnInts <: SW.ByPermutations
    translate::Dict{PG.Perm{UInt16},PG.Perm{UInt16}}
end

function SW.action(action::OnInts, p::AP.AbstractPermutation, fs::Vector{Int})
    return [c^action.translate[p] for c in fs]
end

include("../utils/RegularRepresentation.jl")
include("../utils/CoherentReduction.jl")
include("ColorSwap.jl")

"""
    RazborovModel{T<:Flag, N, D} <: AbstractFlagModel{T, N, D}

A (not fully symmetry reduced) Razborov-style model. If T is an InducedFlag, the hierarchy is the same as the one implemented in Flagmatic. If T is not induced, then a Moebius-transform is applied only on the labeled vertices. The resulting hierarchy is then a basis-transformation of the usual hierarchy, and returns the same bounds, but expressed in non-induced flags.
"""
mutable struct RazborovModel{T<:Flag,N,D} <: AbstractFlagModel{T,N,D}
    basis::Dict{T,Vector{PartiallyLabeledFlag{T}}}
    blockSymmetry::Dict
    sdpData::Dict{T,Dict{Union{T,String,Tuple{T,Int}},SparseMatrixCSC{D,Int}}}
    parentModel
    quotient
    lvl::Int

    function RazborovModel{T,N,D}(parent=nothing) where {T<:Flag,N,D}
        return new(
            Dict{T,Vector{PartiallyLabeledFlag{T}}}(),
            Dict(),
            Dict{T,Dict{T,SparseMatrixCSC{D,Int}}}(),
            parent,
            Dict(),
            0,
        )
    end

    function RazborovModel{T}(parent=nothing) where {T<:Flag}
        return new{T,:limit,Int}(
            Dict{T,Vector{PartiallyLabeledFlag{T}}}(),
            Dict(),
            Dict{T,Dict{T,SparseMatrixCSC{Int,Int}}}(),
            parent,
            Dict(),
            0,
        )
    end
end

function Base.show(io::IO, m::RazborovModel{T,N,D}) where {T,N,D}
    return println(
        io,
        "Flagmatic style blocks with $(length(m.basis)) types and $(sum(length.(values(m.basis)))) flags",
    )
end

function isAllowed(m::RazborovModel{T,N,D}, F::T) where {T<:Flag,N,D}
    if m.parentModel !== nothing
        return isAllowed(m.parentModel, F)
    end
    return isAllowed(F)
end

function modelSize(m::RazborovModel)
    # return Partition([m.blockSymmetry[b].n for b in keys(m.basis)])
    # return Partition(vcat([length(b) for b in values(m.basis)], [1 for _ in m.quotient]))

    tmp = Int[]
    for (mu, b) in m.basis
        if haskey(m.blockSymmetry[mu], :Q)
            tmp = vcat(tmp, [size(Q, 2) for Q in m.blockSymmetry[mu].Q])
        else
            tmp = vcat(tmp, length(b))
        end
        sym = m.blockSymmetry[mu]
        haskey(sym, :antisymmetric) && push!(tmp, length(sym.antisymmetric))
    end
    tmp = vcat(tmp, [1 for _ in m.quotient])
    return Partition(tmp)
end

function modelBlockSizes(m::RazborovModel)
    # res = Dict{Any,Int}(F => length(b) for (F, b) in m.basis)

    res = Dict{Any,Int}()
    for (mu, b) in m.basis
        if haskey(m.blockSymmetry[mu], :Q)
            for i in eachindex(m.blockSymmetry[mu].Q)
                res[(mu, i)] = size(m.blockSymmetry[mu].Q[i], 2)
            end
        else
            res[mu] = length(b)
        end
        sym = m.blockSymmetry[mu]
        haskey(sym, :antisymmetric) && (res[(mu, 0)] = length(sym.antisymmetric))
    end

    for (i, F) in enumerate(m.quotient)
        res["Q$i"] = -1
    end
    return res
end

# needsSlacks = multiply with fully labeled flags. Only needed for quadratic modules?
function computeUnreducedRazborovBasis(
    M::RazborovModel{T,N,D},
    n,
    maxLabels=n,
    base_type=one(T);
    maxGraphs::Int=typemax(Int),
    needsSlacks=false,
) where {T<:Flag,N,D}
    razborovBasis = ThreadSafeDict()

    # @info "Generating flags up to isomorphism..."
    # flags = generateAll(T, maxLabels, [99999]; withInducedProperty = x->isAllowed(M.parentModel, x))
    flags = if T <: PartiallyLabeledFlag
        _generate_model_flags(
            T,
            n,
            [size(base_type), 10000], M.parentModel;
            initial_flag=T(base_type, size(base_type)),
        )
    else
        flags = generateAll(
            T,
            maxLabels,
            [99999];
            withProperty=x -> isAllowed(M.parentModel, x),
            withPropertyMarked=x -> isAllowed(M.parentModel, x),
            limit=maxGraphs,
        )
    end
    if flags == :limit
        @info "Limit reached, stopping generation"
        return :limit
    end
    # @info "Splitting $(length(flags)) flags..."

    flags = filter(f -> isAllowed(M, f), flags)

    maxLabelsSlacks = needsSlacks ? maxLabels : maxLabels - 2

    Threads.@threads for Ftmp in flags
        for m in maxLabelsSlacks:-2:size(Ftmp)
            # for m in maxLabels:-2:size(Ftmp)
            if T <: InducedFlag && size(Ftmp) != m
                continue
            end
            # @show m
            k = Int((n - m) / 2)
            if m > 0
                F = permute(Ftmp, 1:m) # add isolated vertices in labeled part
            else
                F = Ftmp
            end
            FBlock = label(F; removeIsolated=false)[1]
            @assert size(FBlock) == m
            # @assert FBlock == label(FBlock; removeIsolated=false)[1]
            FExtended = permute(FBlock, 1:(m + k)) # add isolated vertices in unlabeled part

            preds = vcat(findUnknownPredicates(FExtended, [1:m])...)

            FMarked = EdgeMarkedFlag{PartiallyLabeledFlag{T}}(
                PartiallyLabeledFlag{T}(FExtended, m), preds
            )
            razborovBasis[FBlock] = collect(
                keys(moebius(FMarked; isAllowed=x -> isAllowed(M.parentModel, x)).coeff)
            )
            # razborovBasis[FBlock] = collect(keys(moebius(FMarked; isAllowed= x -> isAllowed(M.parentModel, x.F)).coeff))
            filter!(x -> isAllowed(M.parentModel, x.F), razborovBasis[FBlock])
            if length(razborovBasis[FBlock]) == 0
                delete!(razborovBasis, FBlock)
            end
        end
    end
    return razborovBasis
end

function computeRazborovBasis!(
    M::RazborovModel{T,N,D},
    n::Int,
    base_type=one(T);
    maxLabels::Int=n,
    maxBlockSize::Real=100_000,
    maxGraphs::Int=100_000,
    needsSlacks=false,
    coherent::Bool=false,
    antisymmetric::Bool=false,
) where {T<:Flag,N,D}
    antisymmetric && _check_color_swap(T, M.parentModel)
    M.lvl = n
    razborovBasis = computeUnreducedRazborovBasis(
        M, n, maxLabels, base_type; maxGraphs=maxGraphs, needsSlacks=needsSlacks
    )
    if razborovBasis == :limit
        return :limit
    end
    reducedBasis = Dict(mu => unique(labelCanonically.(B)) for (mu, B) in razborovBasis)
    if maxBlockSize < Inf
        filter!(x -> length(x[2]) < maxBlockSize, reducedBasis)
    end

    # display(reducedBasis)

    # @info "basis reduced"
    # @info "determining symmetries"
    total_mu = length(reducedBasis)
    for (muc, (mu, B)) in enumerate(reducedBasis)
        if length(B) == 1
            M.blockSymmetry[mu] = (pattern=[1;;], gen=Any[[1]], n=1)
            continue
        end

        if length(B) > 20_000
            @warn "Too large for numerical symmetry reduction!"
            return :limit
        end

        # @info "determining symmetry pattern for $mu of size $(length(B)) ($muc/$total_mu)"

        muAut = aut(mu)
        # @show muAut

        index = Dict(b => i for (i, b) in enumerate(B))
        newGen = Vector{Int}[]
        for p in muAut.gen
            gen = zeros(Int, length(B))
            for (i, b) in enumerate(B)
                @assert length(p) == b.n
                pb = labelCanonically(
                    PartiallyLabeledFlag{T}(
                        permute(b.F, vcat(p, (length(p) + 1):size(b))), b.n
                    ),
                )
                gen[i] = index[pb]
            end
            push!(newGen, gen)
        end

        # @show muAut
        # @show length(newGen)

        P = _pair_orbits(length(B), newGen; symmetric=true)
        if coherent
            full = _pair_orbits(length(B), newGen)
            sym = (pattern=P, gen=newGen, n=length(B), fullPattern=full)
            if length(unique(diag(full))) < length(B)
                Q = _coherent_reduction(full)
                sym = merge(sym, (Q=Q,))
            end
            M.blockSymmetry[mu] = sym
            continue
        end

        if false#true # block-diagonalize symbolically using SymbolicWedderburng
            if muAut.size > 1
                translate = Dict{PG.Perm{UInt16},PG.Perm{UInt16}}()
                # @show muAut
                # @show newGen
                # @show B

                G_type = generateGroup(AbstractAlgebra.Perm.(muAut.gen), muAut.size)
                # G_flag = generateGroup(AbstractAlgebra.Perm.(newGen), muAut.size)

                # @show G_type, G_flag

                # translate = Dict{PG.Perm{UInt16},PG.Perm{UInt16}}(
                #     # PG.Perm(p.d) => PG.Perm(q.d) for (p, q) in zip(G_type, G_flag)
                # )

                for p in G_type
                    gen = zeros(Int, length(B))
                    for (i, b) in enumerate(B)
                        # @assert length(p) == b.n
                        pb = labelCanonically(
                            PartiallyLabeledFlag{T}(
                                permute(b.F, vcat(p.d, (length(p.d) + 1):size(b))), b.n
                            ),
                        )
                        # @show pb
                        # display.(B)
                        gen[i] = findfirst(x -> x == pb, B)
                    end
                    translate[PG.Perm(p.d)] = PG.Perm(gen)#^(-1)
                end

                total = length(B)
                action = OnInts(translate)
                G = PG.PermGroup(collect(keys(translate))...)
                # @show type, G
                # display(translate)

                # reductions_complex[type] = SW.symmetry_adapted_basis(G, action, [[i] for i in 1:total])
                # @info "Starting SymbolicWedderburn"
                sym_basis = SW.symmetry_adapted_basis(
                    Float64, G, action, [[i] for i in 1:total]
                )

                Q = [b.basis' for b in sym_basis]
                # println("$(length(B)) => $([size(q,2) for q in Q])")

                M.blockSymmetry[mu] = (
                    pattern=P, gen=newGen, Q=Q, n=maximum(P), fullPattern=P
                )
            else
                M.blockSymmetry[mu] = (pattern=P, gen=newGen)
            end

        elseif false#true # block-diagonalize numerically using SDPSymmetryReduction
            # @show P
            # @show SDPSymmetryReduction.Partition{Int}(P)

            # @info "Running SDPSymmetryReduction"

            part = SDPSymmetryReduction.Partition{Int}(P)

            if aut(mu).size == 1
                Q = [Matrix{Float64}(I, size(P))]
            else
                Q = SDPSymmetryReduction.diagonalize(Float64, part)
            end
            # basisImage = SDPSymmetryReduction.basis_image_thr(Q, part)
            # symmetrizedRepr = Dict()
            # for i in 1:SDPSymmetryReduction.dim(part)
            #     c = findfirst(x -> x == i, P)
            #     j = P[c[2], c[1]]

            #     ind = min(i, j)

            #     if !haskey(symmetrizedRepr, ind)
            #         symmetrizedRepr[ind] = basisImage[i]
            #     else
            #         symmetrizedRepr[ind] += basisImage[i]
            #     end
            # end

            M.blockSymmetry[mu] = (
                pattern=P, gen=newGen, Q=Q, n=SDPSymmetryReduction.dim(part), fullPattern=P
            )

        elseif true # The product pattern already identifies transposes.
            M.blockSymmetry[mu] = (pattern=P, gen=newGen, n=size(P, 1), fullPattern=P)
        else # regular representation makes things better
            # reg, factors = regularRepresentation(P)
            # @info "Computing regular representation for block $mu"
            reg = regularRepresentation(P)
            # @show factors
            # @info "Symmetrizing regular representation for block $mu"
            symmetrizedReg = Dict()
            # for (i, B) in reg
            #     @show i
            #     display(B)
            # end
            for i in 1:maximum(P)
                c = findfirst(x -> x == i, P)
                j = P[c[2], c[1]]

                ind = min(i, j)

                if !haskey(symmetrizedReg, ind)
                    # symmetrizedReg[ind] = (1 / factors[i]) * reg[i]
                    symmetrizedReg[ind] = reg[i]
                else
                    # symmetrizedReg[ind] += (1 / factors[i]) * reg[i]
                    symmetrizedReg[ind] += reg[i]
                end
            end
            # for (i, B) in symmetrizedReg
            #     @show i
            #     display(B)
            # end

            M.blockSymmetry[mu] = (
                pattern=P, gen=newGen, reg=symmetrizedReg, n=maximum(P), fullPattern=P
            )
        end
        # M.blockSymmetry[mu] = (pattern=P, gen=newGen)
    end
    # @info "Block symmetries found"

    # @info "Computing regular representation, if advantageous"

    if antisymmetric
        for (mu, B) in reducedBasis
            size(mu) <= 1 || continue
            rows = _color_differences(B)
            isempty(rows) && continue
            M.blockSymmetry[mu] = merge(M.blockSymmetry[mu], (antisymmetric=rows,))
        end
    end
    M.basis = reducedBasis
    return reducedBasis#, blockSizes
end

# Sampling removes the extension labels, so a simultaneous permutation of those
# labels in both factors does not change the result. Match the sampler's type
# convention and flatten any nested label wrapper before looking up products.
function _canonical_sampling_basis(basis, base_type)
    _, _, p = _label_sampling_type(type(first(basis)), size(base_type))
    flags = [
        labelCanonically(PartiallyLabeledFlag(
            permute(F.F, vcat(p, (F.n+1):size(F))), F.n,
        )) for F in basis
    ]
    return (base_type=base_type, flags=flags)
end

_razborov_sampling_basis(basis) = nothing

function _razborov_sampling_basis(
    basis::Vector{PartiallyLabeledFlag{InducedFlag{T,true}}}
) where {T}
    isempty(basis) && return nothing
    return _canonical_sampling_basis(basis, one(InducedFlag{T,true}))
end

function _razborov_sampling_basis(
    basis::Vector{PartiallyLabeledFlag{PartiallyLabeledFlag{InducedFlag{T,true}}}}
) where {T}
    isempty(basis) && return nothing
    base_type = type(first(basis).F)
    flat_basis = [PartiallyLabeledFlag(F.F.F, F.n) for F in basis]
    return _canonical_sampling_basis(flat_basis, base_type)
end

# Each sampled outer flag occurs in many products. Convert its downward image
# once; in particular, avoid repeating canonical labeling and unlabel factors.
function _convert_sampling_product(product::QuantumFlag, ::Type{T}, output_cache) where {T}
    result = QuantumFlag{T,Rational{Int}}()
    for (F, c) in product.coeff
        image = get!(output_cache, F) do
            labelCanonically(QuantumFlag{T}(1 // 1 * F))
        end
        for (G, d) in image.coeff
            result.coeff[G] = get(result.coeff, G, 0 // 1) + c * d
        end
    end
    filter!(p -> !iszero(p.second), result.coeff)
    return result
end

"""
    computeSDP!(m::RazborovModel, reservedVerts; use_downwards=true)

Compute SDP coefficients. Induced flags up to isomorphism share a downwards
sampling pass across extension types, including bases with retained labels.
Set `use_downwards=false` to use fixed-type sampling for comparison.
"""
function computeSDP!(
    m::RazborovModel{T,N,D}, reservedVerts::Int; use_downwards=true
) where {T,N,D}
    sdpData = Dict()
    # m.sdpData = Dict()
    sampling_cache = m.parentModel isa FlagModel ? m.parentModel.glue_cache : Dict()
    population = N == :limit ? N : N - reservedVerts
    sampling_bases = Dict()
    max_type_sizes = Dict()
    sampling_outputs = Dict{PartiallyLabeledFlag,QuantumFlag{T,Rational{Int}}}()
    allowed_flags = Dict{T,Bool}()
    if use_downwards
        for (mu, B) in m.basis
            sampled = _razborov_sampling_basis(B)
            sampled === nothing && continue
            sampling_bases[mu] = sampled
            base = sampled.base_type
            max_type_sizes[base] = max(get(max_type_sizes, base, 0), maximum(F.n for F in B))
        end
    end

    for (muc, (mu, B)) in enumerate(m.basis)
        sampling_basis = get(sampling_bases, mu, nothing)
        basis_factors = isInducedFlag(T) && is_up_to_iso(T) ? up_to_iso_fact.(B) : nothing
        # print("Computing block $muc  / $(length(m.basis))         ")
        # @show muc, maximum(m.blockSymmetry[mu].pattern), length(B), mu

        # mu == Hypergraph{3,5}(zeros(Bool, 0,6))

        if size(m.blockSymmetry[mu].pattern, 1) != length(B)
            @info "Basis elements were deleted, ignoring block symmetry"
            n = length(B)
            M = zeros(Int, n, n)
            ind = 1
            for i in 1:n
                for j in i:n
                    M[i, j] = ind
                    M[j, i] = ind
                    ind += 1
                end
            end
            P = (pattern=M, n=n, fullPattern=M)
            m.blockSymmetry[mu] = P
        else
            P = m.blockSymmetry[mu]
        end

        maxP = maximum(P.pattern)
        images = haskey(P, :Q) ? _congruence_images(P.pattern, P.Q, D) : nothing
        representatives = Vector{CartesianIndex{2}}(undef, maxP)
        for pos in reverse(CartesianIndices(P.pattern))
            representatives[P.pattern[pos]] = pos
        end
        for s in 1:maxP
            print("Computing block $muc  / $(length(m.basis)) ... $s / $maxP      \r")
            c = representatives[s]
            if P.pattern[c[2], c[1]] < s
                continue
            end
            i = c[1]
            j = c[2]
            a = B[i]
            b = B[j]

            if !isInducedFlag(T) # Apply Moebius transform on labels
                n1 = size(a)
                n2 = size(b)
                k = a.n

                newSize = k + (n1 - k) + (n2 - k)
                p = collect(1:newSize)
                p[(k + 1):n1] = (n2 + 1):newSize

                T1 = a.F
                p1 = p[1:size(a.F)]
                p1 = vcat(p1, setdiff(1:newSize, p1))

                T2 = b.F
                p2 = 1:size(b.F)

                p2Inv = [findfirst(x -> x == i, p2) for i in 1:n2]
                p2Inv = vcat(p2Inv, setdiff(1:newSize, p2Inv))
                p1Fin = p2Inv[p1]
                p1Fin = vcat(p1Fin, setdiff(1:newSize, p1Fin))

                @views sort!(p1Fin[(n1 + 1):end])

                p1Fin = Int.(p1Fin)
                if N == :limit
                    t = one(D) * glueFinite(N, T1, T2, p1Fin; labelFlags=false)
                else
                    t =
                        one(D) *
                        glueFinite(N - reservedVerts, T1, T2, p1Fin; labelFlags=false)
                end
                overlappingVerts = Int.(intersect(1:size(T2), p1Fin[1:size(T1)]))
                overlapGraph = subFlag(T2, overlappingVerts)

                missingPreds = findUnknownPredicates(overlapGraph, Vector{Int}[])
                markers = [permute(p, overlappingVerts) for p in vcat(missingPreds...)]
                tMarked = labelCanonically(
                    sum(
                        c * EdgeMarkedFlag{T}(F, markers) for (F, c) in t.coeff;
                        init=QuantumFlag{EdgeMarkedFlag{T,predicateType(T)},D}(),
                    ),
                )

                t = moebius(tMarked; label=true)
                # t = labelCanonically(t)

            else
                if sampling_basis === nothing
                    t = glueFinite(
                        population, a, b; labelFlags=true, base_model=m.parentModel
                    )
                    t = labelCanonically(unlabel(t))
                else
                    base_type = sampling_basis.base_type
                    degree = size(a) + size(b) - a.n
                    balanced = size(a) == size(b)
                    max_type_size = min(degree, max_type_sizes[base_type])
                    cache_key = (
                        :sample_coefficients_downwards, typeof(base_type), degree,
                        base_type, population, balanced, max_type_size,
                    )
                    products = get!(sampling_cache, cache_key) do
                        sample_coefficients_downwards(
                            typeof(base_type), degree, base_type;
                            N=population, only_balanced=balanced, base_model=m.parentModel,
                            max_type_size=max_type_size,
                        )[3]
                    end
                    pair = (sampling_basis.flags[i], sampling_basis.flags[j])
                    product = get(products, pair, nothing)
                    t = product === nothing ? QuantumFlag{T,Rational{Int}}() :
                        _convert_sampling_product(product, T, sampling_outputs)
                end
                if is_up_to_iso(T)
                    t = (basis_factors[i] * basis_factors[j]) * t
                end
                # @show t
                # t = labelCanonically(t)
                # @show t
            end

            for (F, d) in t.coeff
                allowed = get!(allowed_flags, F) do
                    isAllowed(m.parentModel, F)
                end
                allowed || continue
                if !haskey(sdpData, F)
                    sdpData[F] = Dict()
                end
                if images !== nothing
                    for (k, u, v, value) in images[s]
                        key = (mu, k)
                        block = get!(sdpData[F], key) do
                            n = size(P.Q[k], 2)
                            spzeros(D, n, n)
                        end
                        block[u, v] += d * value
                        u == v || (block[v, u] = block[u, v])
                    end
                else
                    if !haskey(sdpData[F], mu)
                        sdpData[F][mu] = spzeros(D, P.n, P.n)
                    end
                    if haskey(P, :reg)
                        sdpData[F][mu] .+= d * P.reg[s]
                    else
                        sdpData[F][mu][P.pattern .== s] .= d
                    end
                end
            end
        end
    end

    for mu in keys(m.basis)
        sym = m.blockSymmetry[mu]
        if haskey(sym, :antisymmetric)
            _color_difference_products!(sdpData, mu, sym.antisymmetric, population, D)
        end
    end
    m.sdpData = sdpData

    if isInducedFlag(T)# <: InducedFlag
        # Eliminate linear dependencies 
        # @info "Eliminating linear dependencies"

        # Fs::Vector{T} = sort(collect(keys(m.sdpData)); by=size)
        # n = maximum(size.(keys(m.sdpData)))
        # # union!(Fs, generateAll(T, n, [99999]))
        # union!(
        #     Fs,
        #     generateAll(
        #         T,
        #         n,
        #         [99999];
        #         withProperty=x -> isAllowed(m.parentModel, x),
        #         withPropertyMarked=x -> isAllowed(m.parentModel, x),
        #     ),
        # )

        # expandedFs = T[]
        # for F in Fs
        #     for m in size(F):n
        #         push!(expandedFs, labelCanonically(permute(F, 1:m)))
        #     end
        # end

        # reduction = quotient(expandedFs, x -> isAllowed(m.parentModel, x))
        # reduction = []#quotient(Fs, x -> isAllowed(m.parentModel, x))

        # display(reduction)

        # m.quotient = reduction

        # for (i, F) in enumerate(m.quotient)
        #     for (G, c) in F.coeff
        #         if !haskey(m.sdpData, G)
        #             m.sdpData[G] = Dict()
        #         end
        #         m.sdpData[G]["Q$i"] = D[c;;]
        #     end
        # end

        # for i in size(reduction, 1):-1:1
        #     j = findlast(x -> !iszero(x), reduction[i, :])
        #     @assert reduction[i, j] == 1
        #     F = Fs[j]
        #     quotient = sum(-reduction[i, k] * Fs[k] for k in 1:(j - 1) if reduction[i,k] != 0)
        #     m.quotient[F] = quotient
        #     @show F 
        #     @show quotient
        #     # quotient = labelCanonically(eliminateIsolated(F))
        #     # FNoIsolated = labelCanonically(subFlag(F, (1:size(F))[.!v]))

        #     # @assert quotient.coeff[FNoIsolated] == 1

        #     for (G, c) in quotient.coeff
        #         if !haskey(m.sdpData, G)
        #             m.sdpData[G] = Dict()
        #         end
        #         for (mu, b) in m.sdpData[F]
        #             if !haskey(m.sdpData[G], mu)
        #                 m.sdpData[G][mu] = zeros(
        #                     Rational{Int}, length(m.basis[mu]), length(m.basis[mu])
        #                 )
        #             end
        #             m.sdpData[G][mu] += c * b
        #         end
        #     end
        #     @info "deleting $F"
        #     delete!(m.sdpData, F)
        # end

        # total = length(m.sdpData)
        # i = 1
        # for (F, B) in m.sdpData
        #     @show i, total
        #     @show F
        #     i += 1
        #     if isAllowed(m, F)
        #         v = isolatedVertices(F)
        #         if !any(v)
        #             continue
        #         end

        #         quotient = labelCanonically(eliminateIsolated(F))
        #         FNoIsolated = labelCanonically(subFlag(F, (1:size(F))[.!v]))

        #         @assert quotient.coeff[FNoIsolated] == 1

        #         for (G, c) in quotient.coeff
        #             if !haskey(m.sdpData, G)
        #                 m.sdpData[G] = Dict()
        #             end
        #             for (mu, b) in m.sdpData[F]
        #                 if !haskey(m.sdpData[G], mu)
        #                     m.sdpData[G][mu] = zeros(
        #                         Rational{Int}, length(m.basis[mu]), length(m.basis[mu])
        #                     )
        #                 end
        #                 m.sdpData[G][mu] += c * b
        #             end
        #         end
        #     end
        #     delete!(m.sdpData, F)
        # end
    end

    println()
    @info "Razborov computation done"

    return m.sdpData
end

function buildJuMPModel(m::RazborovModel, replaceBlocks=Dict(), jumpModel=Model())
    # @show m
    # @show modelSize(m)
    b = modelBlockSizes(m)
    Y = Dict()
    constraints = Dict()

    for (mu, n) in b
        if n > 0
            # P = m.blockSymmetry[mu].pattern
            # name = "y[$mu]"
            # # t = maximum(P)
            # t = m.blockSymmetry[mu].n
            # if haskey(m.blockSymmetry[mu], :reg)
            #     reg = m.blockSymmetry[mu].reg
            #     y = @variable(jumpModel, [keys(reg)], base_name = name)
            #     AT = typeof(1 * y[1])

            #     # Y[mu] = zeros(AT, t, t)
            #     # for s in keys(reg)
            #     #     Y[mu] .+= reg[s]*y[s]
            #     # end
            #     Y[mu] = sum(reg[s] * y[s] for s in keys(reg))
            #     if size(P, 1) > 1
            #         constraints[name] = @constraint(jumpModel, Y[mu] in PSDCone())
            #     else
            #         constraints[name] = @constraint(jumpModel, Y[mu] .>= 0)
            #     end
            # else
            # numVars = maximum(P)
            # y = @variable(jumpModel, [1:numVars], base_name = name)
            # AT = typeof(1 * y[1])

            # Y[mu] = zeros(AT, t, t)
            # # Y[mu] = zeros(AT, size(P))
            # for s in 1:numVars
            #     Y[mu][P .== s] .+= y[s]
            # end

            # Y[mu] = sum((P .== s) * y[s] for s in 1:numVars)
            # # Y[mu] = @variable(jumpModel, [1:size(P,1),1:size(P,1)], PSD)
            # if size(P, 1) > 1
            #     constraints[name] = @constraint(jumpModel, Y[mu] in PSDCone())
            # else
            #     constraints[name] = @constraint(jumpModel, Y[mu] .>= 0)
            # end

            Y[mu] = get(replaceBlocks, mu) do
                name = "Y$mu"
                if n > 1
                    v = @variable(jumpModel, [1:n, 1:n], Symmetric, base_name = name)
                    constraints[name] = @constraint(jumpModel, v in PSDCone())
                    return v
                else
                    v = @variable(jumpModel, [1:1, 1:1], Symmetric, base_name = name)
                    constraints[name] = @constraint(jumpModel, v .>= 0)
                    return v
                end
                # end
            end
        else
            y = @variable(jumpModel, [1:1, 1:1], base_name = mu)
            Y[mu] = y
            # i = parse(Int,mu[2:end])
            # for (G, c) in m.quotient[i].coeff
            #     graphCoefficients[G] = get(graphCoefficients, G, 0 * c * y) + c * y
            # end
        end
    end

    graphCoefficients = Dict()

    for G in keys(m.sdpData)
        AT = typeof(sum(collect(values(Y))[1]))
        eG = AT()
        for mu in keys(b)
            if haskey(m.sdpData[G], mu)
                for (i, j, c) in Iterators.zip(findnz(m.sdpData[G][mu])...)
                    i > j && continue
                    fact = (i == j ? 1 : 2)
                    add_to_expression!(eG, fact * c, Y[mu][i, j])
                end
            end
        end
        graphCoefficients[G] = eG
    end

    return (model=jumpModel, variables=graphCoefficients, blocks=Y, constraints=constraints)
end

function computeUnreducedRazborovBasis(
    M::RazborovModel{BinaryTreeFlag,N,D}, n, maxLabels=n
) where {N,D}
    razborovBasis = Dict()

    # @info "Generating flags up to isomorphism..."
    # flags = generateAll(BinaryTreeFlag, maxLabels, [99999])
    # @info "Splitting $(length(flags)) flags..."

    # filter!(f -> isAllowed(M, f), flags)

    # for Ftmp in flags
    #     for m in maxLabels:-2:size(Ftmp)
    #         k = Int((n - m) / 2)
    #         F = permute(Ftmp, 1:m) # add isolated vertices in labeled part
    #         FBlock = label(F; removeIsolated=false)[1]
    #         @assert FBlock == label(FBlock; removeIsolated=false)[1]
    #         FExtended = permute(FBlock, 1:(m + k)) # add isolated vertices in unlabeled part

    #         preds = vcat(findUnknownPredicates(FExtended, [1:m])...)

    #         FMarked = EdgeMarkedFlag{PartiallyLabeledFlag{T}}(
    #             PartiallyLabeledFlag{T}(FExtended, m), preds
    #         )
    #         razborovBasis[FBlock] = collect(keys(moebius(FMarked).coeff))
    #     end
    # end
    # razborovBasis

    razborovBasis = Dict()
    trees = generateAll(BinaryTree, n, [1]; upToIso=true)
    for T in trees
        m = size(T) # = n + (n-k)/2
        # @show k = 3*n-2*m

        # k + 2(m-k) <= n
        # 2m - k <= n 
        # 2m - n <= k
        # @show T 
        # @show max((2*m-n),0):m
        # @show n

        # if m % 2 != n % 2
        #     continue 
        # end

        for k in n:-2:max((2 * m - n), 0)
            # @show k

            # Only maximum number of unlabeled leaves
            if n != k + 2 * (m - k)
                continue
            end

            for c in combinations(1:m, k)
                # @show c
                tLabeled = subFlag(T, c)

                tCanLabeled, tCanLabelPerm = labelPerm(tLabeled)
                tCanLabeled = BinaryTreeFlag(tCanLabeled)

                auts = aut(tCanLabeled)
                fullGroup = generateGroup(perm.(auts.gen), auts.size)

                if auts.size == 1
                    fullGroup = [AbstractAlgebra.perm(1:k)]
                end

                if true#k == 0
                    # @show auts
                    # @show fullGroup
                end

                for p in fullGroup
                    # if !haskey(razborovBasis, (tCanLabeled, k))
                    #     razborovBasis[(tCanLabeled, k)] = Set([])
                    # end
                    if !haskey(razborovBasis, tCanLabeled)
                        razborovBasis[tCanLabeled] = Set([])
                    end

                    # @show tCanLabelPerm
                    tCanLabelPermInv = [
                        findfirst(x -> x == i, tCanLabelPerm) for
                        i in 1:length(tCanLabelPerm)
                    ]

                    q = collect(1:m)
                    q[c] .= 1:k
                    q[setdiff(1:m, c)] .= (k + 1):m
                    # @show k
                    q[c] .= p.d[tCanLabelPermInv[1:k]]

                    # @error "DO NOT INVERT? ADD CHECK"

                    # @show subFlag(T, c)
                    # @show tCanLabeled
                    # @assert subFlag(T, q[c]) == tCanLabeled

                    push!(
                        razborovBasis[tCanLabeled],
                        # razborovBasis[(tCanLabeled, k)],
                        PartiallyLabeledFlag{BinaryTreeFlag}(BinaryTreeFlag(T, q), k),
                    )

                    # @assert PartiallyLabeledFlag{BinaryTreeFlag}(BinaryTreeFlag(T, q), k) == labelCanonically(PartiallyLabeledFlag{BinaryTreeFlag}(BinaryTreeFlag(T, q), k)) "A = $(PartiallyLabeledFlag{BinaryTreeFlag}(BinaryTreeFlag(T, q), k)), B = $(labelCanonically(PartiallyLabeledFlag{BinaryTreeFlag}(BinaryTreeFlag(T, q), k)) )"

                    # if (tCanLabeled, k) == Test 
                    #     @show  T 
                    #     @show k 
                    #     @show c 
                    #     @show tCanLabeled
                    #     @show p
                    #     @show PartiallyLabeledFlag{BinaryTreeFlag}( BinaryTreeFlag(T, q), k)
                    # end
                end
            end
        end
    end
    # @show keys(razborovBasis)
    return razborovBasis
end

function roundResults(
    m::RazborovModel{T,N,D}, jumpModel, variables, blocks, constraints; prec=1e-5
) where {T,N,D}
    ex = Dict()

    den = round(BigInt, 1 / prec)
    function roundDen(x)
        return round(BigInt, den * x)//den
    end

    for (mu, b) in blocks
        if mu isa String
            # @show mu, b
            # ex[mu] = rationalize(BigInt, value(b); tol=prec)#; digits = digits)
            ex[mu] = roundDen(value(b))
        else
            ex[mu] = roundRationalPSD(value(b); baseType=BigInt, prec=prec)
        end
    end

    return ex
end

# Display the same rows that entered the coefficient calculation, including
# the fixed-order scaling for densities indexed up to isomorphism.
function _razborov_rows(m::RazborovModel{T}, key) where {T}
    mu = key isa Tuple ? first(key) : key
    if key isa Tuple && last(key) == 0
        return m.blockSymmetry[mu].antisymmetric
    end
    rows = m.basis[mu]
    if isInducedFlag(T) && is_up_to_iso(T)
        rows = [up_to_iso_fact(F) * F for F in rows]
    end
    key isa Tuple || return rows
    k = last(key)
    Q = m.blockSymmetry[mu].Q[k]
    return [
        sum(nonzeros(Q)[p] * rows[rowvals(Q)[p]] for p in nzrange(Q, j))
        for j in axes(Q, 2)
    ]
end

function _razborov_psd(entry)
    psd = hasproperty(entry, :psd) ? entry.psd : entry
    return psd isa Number ? [psd;;] : psd
end

# A certificate can supply a rational Gram matrix directly, also for a
# singular block. A zero Schur pivot is allowed only with a zero column.
function _razborov_ispsd(A)
    issymmetric(A) && all(isfinite, A) || return false
    M = Matrix{Rational{BigInt}}(A)
    for k in axes(M, 1)
        p = M[k,k]
        p < 0 && return false
        tail = (k+1):size(M, 1)
        v = view(M, tail, k)
        if iszero(p)
            iszero(v) || return false
        else
            for j in tail, i in j:size(M,1)
                M[i,j] -= M[i,k] * M[j,k] / p
            end
        end
    end
    return true
end

function _check_razborov_grams(m, sol)
    sizes = modelBlockSizes(m)
    for (key, entry) in sol
        haskey(sizes, key) || throw(ArgumentError("unknown block $key"))
        key isa String && continue  # free quotient variable
        A = _razborov_psd(entry)
        n = sizes[key]
        size(A) == (n, n) || throw(DimensionMismatch("expected a $n by $n Gram for $key"))
        if hasproperty(entry, :chol)
            C = Rational{BigInt}.(entry.chol)
            all(isfinite, C) && C * C' == A ||
                throw(ArgumentError("Gram factor does not match block $key"))
        else
            _razborov_ispsd(A) || throw(ArgumentError("indefinite Gram in block $key"))
        end
    end
    return nothing
end

function _razborov_gram_sum(::Type{T}, data, sol) where {T<:Flag}
    Q = Rational{BigInt}
    gram = Dict(key => Q.(_razborov_psd(Y)) for (key,Y) in sol if !(key isa String))
    result = QuantumFlag{T,Q}()
    for (G, blocks) in data
        c = zero(Q)
        for (key, A) in blocks
            haskey(gram, key) || continue
            c += dot(gram[key], A)
        end
        iszero(c) || (result.coeff[G] = c)
    end
    return result
end

function verifySOS(m::RazborovModel{T,N,D}, sol::Dict; io::IO=stdout) where {T,N,D}
    _check_razborov_grams(m, sol)
    if io !== nothing
        println(io, "Flagmatic model")

        for mu in keys(sol)
            if mu isa String
                continue
            end

            println(io, "\nBlock of type $mu with flags:")
            rows = _razborov_rows(m, mu)
            println.(io, rows)

            println(io, "PSD matrix:")
            psd = _razborov_psd(sol[mu])
            show(io, "text/plain", psd)
            println(io)
            if hasproperty(sol[mu], :chol)
                println(io, "With Cholesky factorization:")
                show(io, "text/plain", sol[mu].chol)
                println(io)
            end

            println(io, "Nonzero flag products:")
            n = length(rows)
            for i in 1:n
                for j in i:n
                    if !iszero(psd[i, j])
                        tmp = sum(m.sdpData) do (G, B)
                            if haskey(B, mu)
                                return Rational{BigInt}(B[mu][i, j]) * G
                            else
                                return BigInt(0)//1 * G
                            end
                        end
                        weight = (i == j ? 1 : 2) * Rational{BigInt}(psd[i,j])
                        print(
                            io,
                            "Product at $((i,j)) is $weight ⋅ ($(rows[i])) ⋅ ($(rows[j])) ",
                        )
                        println(io, "=$(weight*tmp)")
                    end
                end
            end
            println(io, "Block $mu total:")
            println(
                io,
                "$(sum(m.sdpData) do (G, B)
             if haskey(B, mu)
                 return dot(B[mu], psd) * G
             else
                 return BigInt(0) // 1 * G
             end
         end)>=0",
            )
        end

        if length(m.quotient) > 0
            println(io, "Quotient:")
            for (i, c) in enumerate(m.quotient)
                if haskey(sol, "Q$i") && !iszero(sol["Q$i"])
                    print(io, "$(sol["Q$i"]) ⋅ ($c) ")
                    println(io, "=$(Rational{BigInt}(sol["Q$i"])*c)= 0")
                end
            end
            println(io, "Quotient sum:")
            println(
                io,
                "$(sum(enumerate(m.quotient)) do (i, F)
        Rational{BigInt}(get(sol, "Q$i", 0 // 1)) * F
    end)=0",
            )
        end
    end

    res = _razborov_gram_sum(T, m.sdpData, sol)

    res += sum(enumerate(m.quotient); init=0//1 * one(T)) do (i, F)
        Rational{BigInt}(get(sol, "Q$i", 0//1)) * F
    end

    if io !== nothing
        println(io, "\nRazborov model result:")
        println(io, "$(res)>= 0")
        println(io)
    end

    return res
end
