# Falsify2411_16777

[![CI](https://github.com/0x7E7-2023/Falsify2411_16777/actions/workflows/ci.yml/badge.svg)](https://github.com/0x7E7-2023/Falsify2411_16777/actions/workflows/ci.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-blue)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green)](LICENSE)

English | [简体中文](README.zh-CN.md)

Machine-checked refutations of ten statements used in the proofs of

> Zhidong Zhang, *Equivalence between the zero distributions of the Riemann zeta function and a two-dimensional Ising model with randomly distributed competing interactions*, [arXiv:2411.16777v4](https://arxiv.org/abs/2411.16777v4), *Phys. Lett. A* **591** (2026) 131910.

The package contains 34 theorems in core Lean 4 (no Mathlib, no `sorry`, only the three standard axioms) and 16 re-runnable Z3 queries. Page and equation numbers are those of the arXiv PDF, v4.

## Refuted statements

| Statement in the paper | Counterexample | Group |
|---|---|---|
| p. 25: the rotation matrices are unitary | The block of Eq. (28) is not unitary for any s ≠ 0. Neither are Eq. (29) and R₁R₂R₁ | 1, 2 |
| p. 28: the transfer matrix V is self-adjoint | V₂V₁ is not Hermitian for n = 2, with or without the operator U of Eq. (23) | 2 |
| p. 28: R₀⁻ is self-adjoint and the energy eigenvalues γ are real | Both fail at the complex temperatures required on p. 26, for example at e^{2K} = 2 + 2i | 2, 4 |
| p. 28, 31–32: averaging ln Z replaces the random bond by its mean | E[ln Z] > ln Z(mean) on every finite graph, at every real temperature, for every non-degenerate distribution symmetric about its mean, the Gaussian included | 3, 7 |
| p. 29–30: Eqs. (35), (36) are eigenvectors of R₀⁻ | They are not, for any n and any complex K₁\*, once two real bonds differ | 3 |
| p. 30–31: Eqs. (38), (39) | They contradict the existence of zeros of ζ on the critical line | 5 |
| p. 33: for K₁ = K₀ all zeros lie on the circle of Eq. (41) | The locus is two circles. The point v = 2 + i is not on the one in Eq. (41) | 6 |
| p. 33: for K₁ ≠ K₀ all zeros lie on a circle | Neither the zeros of the integrand of Eq. (42) nor those of a 16-configuration lattice partition function do | 8 |
| p. 35: this does not depend on lattice size or periodicity | No zero of the 3×3 torus is on the circle of Eq. (41), and the zeros of the 2×2 torus are on no common circle | 9 |
| p. 28, 36: real eigenvalues leave no zero off the critical line | A model with real eigenvalues, zeros arbitrarily high on the line and both symmetries of ζ has a zero at s = 3/4 | 10 |

The page, equation, range and conditions of every theorem are listed in [docs/lean_audit_report.md](docs/lean_audit_report.md). A three-page report with a hand-checkable argument for each statement is attached to the [latest release](https://github.com/0x7E7-2023/Falsify2411_16777/releases/latest).

## Reproducing the check

Requirements: [elan](https://github.com/leanprover/elan) (it installs Lean 4.37.1 from `lean-toolchain`), Bash with coreutils (Git Bash on Windows), and Z3 (`pip install z3-solver==5.5.0.0`).

```bash
git clone https://github.com/0x7E7-2023/Falsify2411_16777.git
cd Falsify2411_16777
bash scripts/verify.sh            # build, axiom audit, 16 Z3 queries
bash scripts/verify.sh --no-z3    # Lean part only, reported as PARTIAL
```

The script exits with a non-zero code if

- the build emits a warning;
- **any** constant of the main module, auxiliary lemmas included, depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound` (this rules out `sorry` and `native_decide`);
- the list of main theorems does not have 34 entries or does not match the index below;
- a query file differs from `smt/SHA256SUMS`;
- a query does not answer `unsat`, or Z3 is missing.

On Linux, `lake check --paranoid` (needs bubblewrap) also replays every declaration with the six kernels bundled with Lean 4.37.1. CI runs both checks from scratch on every push.

## Layout

```text
Falsify2411_16777.lean               definitions, theorems and proofs
Falsify2411_16777/AxiomAudit.lean    axiom audit
smt/                                 16 QF_NRA queries and SHA256SUMS
scripts/verify.sh                    one-command check
docs/lean_audit_report.md            range and conditions of every theorem
docs/report.html                     source of the PDF report
docs/falsification_summary_zh.md     refuted statements by section of the paper (Chinese)
```

The files in `smt/` are solver inputs, not proof objects. All but `cert5d_3x3_no_generalized_circle` and `cert5d_3x3_off_axis_root` were generated with the Python API of Z3; the generating scripts were not kept.

## Theorem index

Namespace `Falsify2411_16777`. `eq38_contradicts_any_zero` and `eq39_undefined_at_zero` use no axiom. The others use only `propext`, `Classical.choice`, `Quot.sound`.

| Group | Paper | Theorems |
|---|---|---|
| 1 | p. 25, Eqs. (28), (29) | `eq28_not_unitary`, `eq28_is_complex_orthogonal`, `eq29_not_unitary` |
| 2 | p. 25, 28, Eqs. (23), (24), (30), (31) | `transfer_V_not_hermitian`, `transfer_V_eq23_not_hermitian`, `eq31_sym_R0_not_hermitian_at_complex_T`, `eq30_sym_R0_not_unitary_at_real_T` |
| 3 | p. 27–30, Eqs. (34)–(36) | `no_bloch_eigenvector_of_unequal_bonds`, `no_eq35_eq36_eigenvector_n2`, `inhomogeneous_exact_mean_breaks_eq34_and_eq35` |
| 4 | p. 26–28, Eqs. (25), (34) | `complex_temp_nonreal_cosh_gamma` |
| 5 | p. 30–31, Eqs. (38), (39) | `eq38_contradicts_any_zero`, `eq39_undefined_at_zero` |
| 6 | p. 33, Eq. (41) | `fisher_two_circle_identity`, `fisher_locus_iff_two_circles`, `eq41_circle_misses_fisher_point` |
| 7 | p. 28, 31–32, Eq. (40) | `disorder_avg_gt_mean_bond`, `disorder_avg_ne_mean_bond_2x2`, `disorder_avg_ne_mean_bond_2x2_mixed_sign` |
| 8 | p. 33, K₁ ≠ K₀ | `no_circle_contains_three_distinct_reals`, `no_circle_contains_three_collinear`, `anisotropic_onsager_zeros_not_on_any_circle`, `anisotropic_onsager_zeros_not_on_any_circle_or_line`, `onsagerF_eq_integrand`, `bk_poly`, `bk_poly_eq_onsager_factors`, `bk_zeros_not_on_any_circle_or_line` |
| 9 | p. 35, any lattice | `ising_2x2_exact_poly`, `ising_2x2_zeros_not_on_unit_circle`, `ising_2x2_zeros_not_on_any_circle_or_line`, `torus3_exact_poly`, `torus3_zeros_off_fisher_locus`, `torus3_zeros_not_on_eq41_circle` |
| 10 | p. 28, 35–36 | `selfadjoint_hardy_symmetry_not_imply_RH` |

## Corrections

If a statement of the paper is misread here, or a theorem does not say what this page claims, please open an issue that names the theorem and the page of the paper.

## Citation

See [CITATION.cff](CITATION.cff), or use "Cite this repository" on GitHub.

## License

[MIT](LICENSE)
