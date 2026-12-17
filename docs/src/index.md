```@meta
CurrentModule = FlagSOS
```

# FlagSOS.jl

Documentation for [FlagSOS.jl](https://github.com/DanielBrosch/FlagSOS.jl), a [Julia](https://julialang.org/) package for extremal combinatorics based on the flag algebra method and its variants. The package offers various hierarchies to compute lower bounds for problems of the form

```math
\begin{aligned}
\inf_M\enspace & F(M)\\
\text{s.t. }& G_i(M) \geq 0 \quad\text{ for }i=1,\dots,k,\\
& H_i(M) = 0 \quad\text{ for }i = 1,\dots, \ell,
\end{aligned}
```

where $F$, $G_i$, $H_i$ are quantum flags (linear combinations of sub-model density functions), and $M$ is a model of fixed size or a converging sequence in a given theory. The constraints can include labels, but then the entire $S_n$ orbit needs to be included.

## Examples
- [Basic example: Mantel's theorem](@ref)
- [Constrained example: Caccetta Haeggkvist conjecture](@ref)
- [Finite + high precision example: Error correcting codes](@ref)
- [Non-binary example: symmetric functions](@ref)

## Reducing flag blocks by type automorphisms

Set `coherent=true` to reduce the matrices for each type. For example, the
unrestricted graph problem of order four has two types on a labelled pair.
Swapping the labels interchanges two of the four possible extensions of
each pair. Their sum and difference belong to separate blocks.

```julia
using FlagSOS

T = InducedFlag{Graph,true}
m = FlagModel{T,9,Rational{Int}}()
m.objective = -1 * one(T)
m.onlyFeasibility = true
block = addRazborovBlock!(m, 4; coherent=true)
computeSDP!(m)
standard = buildStandardModel(m)
@assert sort(collect(values(standard.blockSizes))) == [1, 1, 2, 3, 3]
```

The original orders are `[2, 4, 4]`. Both models use the same eleven
four-vertex graphs. For a split type `mu`, the submodel keys are `(mu,i)`.
If `B = block.blockSymmetry[mu].Q[i]`, then each original coefficient
matrix `A` contributes `B' * A * B` to this block. A positive semidefinite
Gram matrix `Y` on the block lifts to `B * Y * B'` on the original rows.
Sum these lifts over `i` to recover a certificate.

Set the same keyword on [`addInequality_Razborov!`](@ref) to reduce
multiplier blocks while fixing the labels of the inequality. The keyword
defaults to `false` on both functions. The standalone
[`coherentReduction`](@ref) accepts ordered pair relations or permutation
generators and returns exact integer congruences by default.

## Reference

```@index
```

```@autodocs
Modules = [FlagSOS]
```
