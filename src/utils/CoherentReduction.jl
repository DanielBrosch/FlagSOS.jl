export coherentReduction

# Orbits of ORDERED pairs. The symmetric pattern used for multiplying flags
# merges an orbital with its transpose and need not be an algebra.
function _pair_orbits(n::Int, generators; symmetric=false)
    P = zeros(Int, n, n)
    queue = CartesianIndex{2}[]
    r = 0
    for c in CartesianIndices(P)
        iszero(P[c]) || continue
        r += 1
        P[c] = r
        symmetric && (P[c[2], c[1]] = r)
        push!(queue, c)
        while !isempty(queue)
            i, j = Tuple(pop!(queue))
            for p in generators
                a, b = p[i], p[j]
                iszero(P[a, b]) || continue
                P[a, b] = r
                symmetric && (P[b, a] = r)
                push!(queue, CartesianIndex(a, b))
            end
        end
    end
    return P
end

# Check arbitrary input exactly. Internally generated orbitals are coherent
# by construction and do not require this cubic check.
function _check_coherent(P)
    Base.require_one_based_indexing(P)
    n = size(P, 1)
    n > 0 && n == size(P, 2) ||
        throw(ArgumentError("expected a nonempty square relation matrix"))
    reps = Dict{eltype(P),Tuple{Int,Int}}()
    counts = Dict{Tuple{eltype(P),eltype(P)},Int}()
    for j in 1:n, i in 1:n
        a, b = get!(reps, P[i,j], (i,j))
        (i,j) == (a,b) && continue
        (i == j) == (a == b) || throw(ArgumentError("diagonal is not a union of relations"))
        P[j,i] == P[b,a] || throw(ArgumentError("transpose does not preserve the partition"))
        empty!(counts)
        for k in 1:n
            x, y = (P[i,k], P[k,j]), (P[a,k], P[k,b])
            counts[x] = get(counts, x, 0) + 1
            counts[y] = get(counts, y, 0) - 1
        end
        all(iszero, values(counts)) || throw(ArgumentError(
            "intersection numbers are not constant on relation $(P[i,j])",
        ))
    end
    return nothing
end

# Order cells by their first point, independently of the relation names.
function _fiber_cells(labels)
    indices = Dict{eltype(labels),Int}()
    cells = Vector{Int}[]
    for (i, label) in enumerate(labels)
        k = get!(indices, label) do
            push!(cells, Int[])
            length(cells)
        end
        push!(cells[k], i)
    end
    return cells
end

function _cell_matrix(labels)
    cells = _fiber_cells(labels)
    return sparse(reduce(vcat, cells), [j for (j, c) in enumerate(cells) for _ in c],
                  ones(Int, length(labels)), length(labels), length(cells))
end

# Keep orthogonal primitive integer vectors. The PSD congruences require no
# square roots, and deciding whether a component is zero uses no tolerance.
function _primitive!(v)
    g = foldl(gcd, v; init=big(0))
    g > 1 && (v .= div.(v, g))
    return v
end

function _extend_orthogonal!(basis, v)
    for u in basis
        c = dot(u, v)
        if !iszero(c)
            v .= dot(u, u) .* v .- c .* u
            all(iszero, v) && return
            _primitive!(v)
        end
    end
    any(!iszero, v) && push!(basis, _primitive!(v))
    return
end

# A source consists of the indicator cells of one test space and the
# partitions spanning its central support. For a fiber these are the columns
# P[:,y] for y in the fiber. For subgroup fixed spaces, close one partition
# under the ambient group generators instead of enumerating all translates.
function _support_projector(rows, source, Irow, Jrow)
    m = length(rows)
    first_cells = _fiber_cells(view(source.labels, rows, 1))
    length(first_cells) == 1 && return Jrow
    length(first_cells) == m && return Irow
    basis = Vector{BigInt}[]
    for column in eachcol(source.labels)
        for cell in _fiber_cells(view(column, rows))
            v = zeros(BigInt, m)
            v[cell] .= 1
            _extend_orthogonal!(basis, v)
            length(basis) == m && return Irow
        end
    end
    if !isempty(source.generators)
        indices = Dict(x => k for (k,x) in enumerate(rows))
        for p in source.generators
            # Repeated passes below use all the generators on new vectors.
            all(x -> haskey(indices, p[x]), rows) || error("generator mixes fibers")
        end
        perms = [[indices[p[x]] for x in rows] for p in source.generators]
        k = 1
        while k <= length(basis)
            for p in perms
                _extend_orthogonal!(basis, basis[k][p])
                length(basis) == m && return Irow
            end
            k += 1
        end
    end
    return sum((u * u') .// dot(u, u) for u in basis)
end

# All central projectors commute with the diagonal fiber idempotents. Work
# within one row fiber at a time. The span of the fiber indicators (the
# invariant space for a group) has already been separated off.
function _joint_supports(rows, sources)
    m = length(rows)
    Irow = Matrix{Rational{BigInt}}(I, m, m)
    Jrow = fill(big(1)//m, m, m)
    parts = [(falses(length(sources)), Irow - Jrow)]
    for (i, source) in enumerate(sources)
        K = _support_projector(rows, source, Irow, Jrow)
        K === Jrow && continue
        for j in eachindex(parts)
            signature, U = parts[j]
            A = K === Irow ? U : K * U
            iszero(A) && continue
            if A != U
                push!(parts, (copy(signature), U - A))
                parts[j] = (signature, A)
            end
            signature[i] = true
        end
    end
    any(p -> !any(first(p)), parts) &&
        throw(ArgumentError("the selected spaces do not give a faithful representation"))
    return parts
end

# The central projector U preserves the test space. Its images of the
# cell indicators span the intersection, also for non-Schurian algebras.
function _projected_cells(U, labels)
    basis = Vector{BigInt}[]
    for cell in _fiber_cells(labels)
        v = vec(sum(view(U, :, cell); dims=2))
        d = foldl(lcm, denominator.(v); init=big(1))
        _extend_orthogonal!(basis, BigInt.(v .* d))
    end
    return basis
end

function _fiber_sources(P, fibers, representatives)
    representatives === nothing && (representatives = first.(fibers))
    seen = Set{eltype(P)}()
    sources = NamedTuple[]
    for x in representatives
        x isa Integer && x in axes(P,1) || throw(ArgumentError("invalid point index $x"))
        P[x,x] in seen && throw(ArgumentError("choose at most one point per fiber"))
        push!(seen, P[x,x])
        orbit = findall(==(P[x,x]), diag(P))
        # Put x first so the first column determines the test space.
        y = findfirst(==(x), orbit)
        orbit[1], orbit[y] = orbit[y], orbit[1]
        push!(sources, (labels=P[:,orbit], generators=Vector{Int}[]))
    end
    return sources
end

function _coherent_reduction(P; representatives=nothing, refine=true, normalize=false,
                             extra=())
    n = size(P,1)
    fibers = _fiber_cells(diag(P))
    sources = _fiber_sources(P, fibers, representatives)
    append!(sources, extra)
    isempty(sources) && throw(ArgumentError("select at least one test space"))
    blocks = SparseMatrixCSC{BigInt,Int}[]
    if refine
        push!(blocks, _cell_matrix(diag(P)))
    else
        append!(blocks, [_cell_matrix(view(s.labels, :, 1)) for s in sources])
    end

    # Group row pieces with the SAME central signature before choosing a
    # source. Choosing independently on each row would lose off-diagonal data.
    pieces = Dict{BitVector,Vector{Tuple{Vector{Int},Matrix{Rational{BigInt}}}}}()
    if refine || representatives !== nothing
        for rows in fibers
            length(rows) == 1 && continue
            for (sig, U) in _joint_supports(rows, sources)
                refine && push!(get!(valtype(pieces), pieces, sig), (rows, U))
            end
        end
    end
    for sig in sort!(collect(keys(pieces)))
        best = nothing
        for i in findall(sig)
            row, col, val = Int[], Int[], BigInt[]
            k = 0
            for (rows, U) in pieces[sig]
                labels = view(sources[i].labels, rows, 1)
                for v in _projected_cells(U, labels)
                    k += 1
                    for a in eachindex(v)
                        iszero(v[a]) && continue
                        push!(row, rows[a])
                        push!(col, k)
                        push!(val, v[a])
                    end
                end
            end
            if best === nothing || k < size(best,2)
                best = sparse(row, col, val, n, k)
            end
        end
        # A nonzero central summand cannot vanish on a covering test space.
        @assert size(best,2) > 0
        push!(blocks, best)
    end
    return normalize ? _normalize_columns.(blocks) : blocks
end

function _normalize_columns(Q)
    B = similar(Q, Float64)
    for j in axes(Q, 2)
        p = nzrange(Q, j)
        column = view(nonzeros(Q), p)
        # Clear the integer scale before converting to Float64.
        scale = sqrt(BigFloat(dot(column, column)))
        nonzeros(B)[p] .= Float64.(column ./ scale)
    end
    return B
end

"""
    coherentReduction(P; representatives=nothing, refine=true, normalize=false)
    coherentReduction(n, generators; subgroups=(), kwargs...)

Return sparse matrices `Q` for a faithful reduction of the real coherent
algebra with **ordered** relation matrix `P`. For any symmetric matrix `A`
constant on these relations, `A` is positive semidefinite exactly when
every `B' * A * B` with `B in Q` is positive semidefinite.

By default use one point per diagonal fiber. `representatives` may select
a subset by point indices, provided it still covers the representation.
With `refine=false` keep the indicator columns of each partition `P[:,x]`.
Otherwise separate the fiber indicators, split the remaining spaces by
their common central supports and keep a smallest restriction on each part.
The blocks need not be irreducible. The default columns are orthogonal,
primitive integers (for exact congruences). With `normalize=true`, normalize
them in `Float64` to obtain a transpose-preserving matrix representation.

The second form builds the commutant of permutations of `1:n`, given as
vectors of images. Each entry of `subgroups` is a list of generators of
a subgroup whose fixed space is an additional candidate. An empty list
of generators denotes the trivial group.

# Example
```julia
P = [1 2 2 2; 3 4 5 5; 3 5 4 5; 3 5 5 4]
Q = coherentReduction(P)
@assert size.(Q, 2) == [2, 1]
```

See also [`addRazborovBlock!`](@ref).
"""
function coherentReduction(P::AbstractMatrix{<:Integer}; representatives=nothing,
                           refine::Bool=true, normalize::Bool=false)
    _check_coherent(P)
    return _coherent_reduction(P; representatives, refine, normalize)
end

function coherentReduction(n::Int, generators; subgroups=(), representatives=nothing,
                           refine::Bool=true, normalize::Bool=false)
    n > 0 || throw(ArgumentError("expected a positive degree"))
    function permutation(p)
        p isa AbstractVector{<:Integer} && length(p) == n && isperm(p) ||
            throw(ArgumentError("generators must be permutations of 1:$n"))
        return collect(Int, p)
    end
    # Materialize single-pass iterators once. Pair orbits and the central
    # support calculation both visit the generators repeatedly.
    gens = [permutation(p) for p in generators]
    P = _pair_orbits(n, gens)
    extra = NamedTuple[]
    for subgroup in subgroups
        fixed_gens = [permutation(p) for p in subgroup]
        # Commuting with the algebra suffices, even if a permutation lies
        # only in the 2-closure of the group.
        all(p -> P[p,p] == P, fixed_gens) || throw(ArgumentError(
            "fixed-space generators must preserve the ordered relations",
        ))
        labels = diag(_pair_orbits(n, fixed_gens))
        push!(extra, (labels=reshape(labels, n, 1), generators=gens))
    end
    return _coherent_reduction(P; representatives, refine, normalize, extra)
end

# Compute the upper triangles Q' * (pattern .== s) * Q once per type.
# Do not materialize a full matrix for every orbital or every outer flag.
function _congruence_images(pattern, blocks, ::Type{D}) where {D}
    images = [Tuple{Int,Int,Int,D}[] for _ in 1:maximum(pattern)]
    for (k, Q) in enumerate(blocks)
        rows, values = rowvals(Q), nonzeros(Q)
        coeffs = Dict{Int,eltype(Q)}()
        for v in axes(Q, 2), u in 1:v
            empty!(coeffs)
            for j in nzrange(Q, v), i in nzrange(Q, u)
                s = pattern[rows[i], rows[j]]
                coeffs[s] = get(coeffs, s, zero(eltype(Q))) + values[i] * values[j]
            end
            for (s, c) in coeffs
                iszero(c) || push!(images[s], (k, u, v, c))
            end
        end
    end
    return images
end
