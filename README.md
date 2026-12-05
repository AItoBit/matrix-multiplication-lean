# Bilinearization of division-free arithmetic programs

This project formalizes the shared-generator invariant used in Lemma 2.4 of
OpenAI's *The Matrix Multiplication Exponent Is Nine Fourths* (2026).

## Verification

Run `lake build` with Lean 4.34.1. The file uses only Lean core.
The axiom reports for `Bilinearization.Jet.mul_mixed_mem` and
`Bilinearization.Program.bilinearization` both have empty dependency lists.

## Scope

| Paper argument | Lean representation |
| --- | --- |
| Keep the scalar, X-linear, Y-linear, and mixed coefficients | `Jet` stores these four components as a scalar and coefficient arrays. |
| Add at most two products of linear forms at a multiplication | `Jet.mul_mixed_mem` extends the generator list by the two outer products. |
| Use a shared generator list across all circuit outputs | `Program.bilinearization` gives one list spanning the mixed coefficient arrays of all registers. |
| Count only nonscalar multiplications | Explicit scalar instructions are free. The model charges every general multiplication instruction, including one whose operand happens to be constant. |

The proof uses the truncated coefficient semantics defined in this project.
The remaining obligations for the paper's Lemma 2.4 include connecting
that semantics to formal polynomials, normalizing multiplication gates
with constant-polynomial inputs, handling division at a regular point
over an infinite extension when necessary, and passing from output
coefficients to the matrix-multiplication tensor rank.

The project's theorem is an auxiliary result. The paper's main exponent
theorem, corollaries on geometric border rank, asymptotic rank and
nonlinear gate counts, and tensor-network compression proof are outside
the completed formalization. There is no Palomar submission in this snapshot.

[Paper](https://www.alphaxiv.org/abs/2611.matrix-multiplication-exponent-lower-bound) ·
[Published Lean scope](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/379.md)
