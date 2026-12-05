# Bilinearization of arithmetic programs

This project formalizes the shared-generator invariant used in Lemma 2.4 of
OpenAI's *The Matrix Multiplication Exponent Is Nine Fourths* (2026).

## Verification

Run `lake build` with Lean 4.34.1. The project uses only Lean core.
The axiom reports for `Bilinearization.Jet.mul_mixed_mem` and
`Bilinearization.Program.bilinearization` both have empty dependency lists. The quotient-gate generator lemma
also has an empty dependency list. The scalar quotient, quotient multiplication
identity and full trace theorems use the Lean foundations `propext` and `Quot.sound`.

## Scope

| Paper argument | Lean representation |
| --- | --- |
| Keep the scalar, X-linear, Y-linear, and mixed coefficients | `Jet` stores these four components as a scalar and coefficient arrays. |
| Add at most two products of linear forms at a multiplication | `Jet.mul_mixed_mem` extends the generator list by the two outer products. |
| Use a shared generator list across all circuit outputs | `Program.bilinearization` gives one list spanning the mixed coefficient arrays of all registers. |
| Divide at a point with a nonzero denominator | `Jet.mul_div` verifies the quotient coefficient formula. `Jet.div_mixed_mem` adds two generators for a general quotient, and `Jet.scalar_div_mixed_mem` adds none for a scalar. |
| Use a shared bound in a trace containing quotients | `Jet.RegularTrace.bilinearization` bounds the common generator list by twice the charged gate count. |
| Count only nonscalar multiplications | Explicit scalar instructions are free. The model charges every general multiplication instruction, including one whose operand happens to be constant. |

The proof uses the truncated coefficient semantics defined in this project.
The remaining obligations for the paper's Lemma 2.4 include connecting
that semantics to formal polynomials, normalizing multiplication gates
with constant-polynomial inputs, finding a common regular point
in an infinite extension when necessary, and passing from output
coefficients to the matrix-multiplication tensor rank.

The project's theorem is an auxiliary result. The paper's main exponent
theorem, corollaries on geometric border rank, asymptotic rank and
nonlinear gate counts, and tensor-network compression proof are outside
the completed formalization. There is no Palomar submission in this snapshot.

[Paper](https://www.alphaxiv.org/abs/2611.matrix-multiplication-exponent-lower-bound) ·
[Published Lean scope](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/379.md)
