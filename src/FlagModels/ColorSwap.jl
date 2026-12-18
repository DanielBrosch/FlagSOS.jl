# Completing the colourblind squares for two colours. Any labelled pair
# pins the palette. With zero or one label, colourblind rows give the sums
# of complementary ordinary rows, leaving their differences to be tested.
function _check_color_swap(T, parent)
    T === InducedFlag{EdgeColoredGraph{2,true},true} ||
        throw(ArgumentError("antisymmetric=true requires induced colourblind two-colour flags up to isomorphism"))
    isAllowed(parent, T(zeros(Int, 2, 2))) &&
        throw(ArgumentError("forbid the uncoloured pair before using antisymmetric=true"))
end

# Give each colourblind graph one orientation. In particular, choose the
# orientation of an entire host before sampling either factor of a product.
function _color_orientation(F, k, color)
    G = InducedFlag{Graph,true}(BitMatrix(F.F.A .== color))
    return PartiallyLabeledFlag(G, k)
end

function _color_differences(B)
    FT = PartiallyLabeledFlag{InducedFlag{Graph,true}}
    rows = QuantumFlag{FT,Rational{Int}}[]
    for F in B
        a = labelCanonically(_color_orientation(F.F, F.n, 1))
        b = labelCanonically(_color_orientation(F.F, F.n, 2))
        a == b && continue
        # The two orientations have the same pointwise stabilizer.
        c = up_to_iso_fact(a)
        push!(rows, c * a - c * b)
    end
    return rows
end

function _color_difference_products!(data, mu, rows, population, ::Type{D}) where {D}
    isempty(data) && return
    # Each product is invariant under reversing the whole host. Reuse the
    # existing host catalogue once, with only the required small root size.
    # The sampler includes the finite overlap terms and forgets all labels.
    hosts = Dict(_color_orientation(H, 0, 1) => H for H in keys(data))
    _, _, products = sample_coefficients_downwards(
        InducedFlag{Graph,true}, size(first(keys(data)));
        N=population, max_type_size=size(mu), all_flags=collect(keys(hosts)),
    )
    n = length(rows)
    for i in 1:n, j in i:n
        for (F, a) in rows[i].coeff, (G, b) in rows[j].coeff
            product = get(products, (F,G), nothing)
            product === nothing && continue
            for (H, weight) in product.coeff
                block = get!(data[hosts[H]], (mu, 0)) do
                    spzeros(D, n, n)
                end
                block[i,j] += a * b * weight
                i == j || (block[j,i] = block[i,j])
            end
        end
    end
    return nothing
end
