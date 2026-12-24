# Lean audit report

Paper: Zhidong Zhang, arXiv:2411.16777v4 (46 pages), *Phys. Lett. A* 591 (2026) 131910. Page and equation numbers are those of the arXiv PDF, v4.

## 1. Result

- Toolchain: Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`), core library only.
- `Falsify2411_16777.lean`: 1952 lines, 115 explicit theorems. 34 of them are listed below, the other 81 are auxiliary.
- `AxiomAudit.lean` inspects every constant of the main module, not only the 34. All depend on nothing beyond `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, no `native_decide` and no added axiom.
- Two listed theorems use no axiom at all: `eq38_contradicts_any_zero`, `eq39_undefined_at_zero`.

```text
$ lake env lean Falsify2411_16777/AxiomAudit.lean
MAIN Falsify2411_16777.eq28_not_unitary : [propext, Classical.choice, Quot.sound]
...
AUDIT OK: 910 constants (737 theorems, generated ones included), 34 main theorems
```

## 2. Refuted statements

| Statement in the paper | Refuted by |
|---|---|
| p. 25: "the rotation matrices are unitary" | 1a, 1c, 2c |
| p. 28: the transfer matrix V is self-adjoint | 2a, 2a′ |
| p. 28: R₀⁻ is self-adjoint and the γ₂ⱼ are real (p. 26 requires complex T) | 2b, 4 |
| p. 28, 31–32: after averaging, the random bond equals its mean | 3c, 7a–7c |
| p. 29–30: Eqs. (35), (36) are the eigenvectors of R₀⁻ | 3a, 3b |
| p. 30–31: Eqs. (38), (39) | 5a, 5b |
| p. 33: for K₁ = K₀ all zeros lie on the circle of Eq. (41) | 6a–6c |
| p. 33: for K₁ ≠ K₀ all zeros lie on a circle | 8a–8h |
| p. 35: the circle does not depend on lattice size or periodicity | 9a–9f |
| p. 28, 36: real eigenvalues leave no zero off the critical line | 10 |

## 3. Theorems

"Ordered R" means every linearly ordered field R, ℝ included, with complex numbers modelled as R[i]. The last column gives the conditions and any ordinary mathematics used outside Lean.

| # | Page, equation | Theorem | Ranges over | Statement | Conditions |
|---|---|---|---|---|---|
| 1a | p. 25, (28) | [`eq28_not_unitary`](../Falsify2411_16777.lean#L256) | ordered R | R₁†R₁ ≠ I | one 2×2 block, c² − s² = 1, s ≠ 0 |
| 1b | (28) | [`eq28_is_complex_orthogonal`](../Falsify2411_16777.lean#L267) | any field | R₁ᵀR₁ = I | c² − s² = 1 |
| 1c | p. 25, (29) | [`eq29_not_unitary`](../Falsify2411_16777.lean#L299) | ordered R | R₂†R₂ ≠ I | n = 2, equal bonds, s₂ ≠ 0 |
| 2a | p. 22, 28, (23), (24) | [`transfer_V_not_hermitian`](../Falsify2411_16777.lean#L338) | ordered R | V† ≠ V for V = V₂V₁ | n = 2, U dropped from Eq. (23), c₁, s₁, s₂ ≠ 0 |
| 2a′ | p. 22, 28, (23), (24) | [`transfer_V_eq23_not_hermitian`](../Falsify2411_16777.lean#L363) | ordered R | the same with U kept | n = 2, equal bonds |
| 2b | p. 26, 28, (31) | [`eq31_sym_R0_not_hermitian_at_complex_T`](../Falsify2411_16777.lean#L386) | one instance | a diagonal entry of R₀⁻ has imaginary part 297/520 | e^{2K} = 2 + 2i |
| 2c | p. 25, (30) | [`eq30_sym_R0_not_unitary_at_real_T`](../Falsify2411_16777.lean#L420) | one instance | R₁R₂R₁ is not unitary | n = 2, all pairs (5/4, 3/4). For real parameters this is the complex conjugate of the printed blocks |
| 3a | p. 29–30, (35), (36) | [`no_bloch_eigenvector_of_unequal_bonds`](../Falsify2411_16777.lean#L530) | ordered R, every n | no vector with cells ηʲ(a, b), ηⁿ = 1, is an eigenvector of R₁R₂R₁ | two real bonds differ. K₁* may be complex. One bond K̃₂ per cell in Eq. (29) |
| 3b | p. 29–30, (35), (36) | [`no_eq35_eq36_eigenvector_n2`](../Falsify2411_16777.lean#L644) | ordered R | Eqs. (35) and (36) fail for the 4×4 matrices | n = 2, unequal bonds, real K₁* |
| 3c | p. 27–30, (34)–(36) | [`inhomogeneous_exact_mean_breaks_eq34_and_eq35`](../Falsify2411_16777.lean#L712) | ordered R | the trace is 1445/64, not the 85/8 of the mean bond, and 3b holds | n = 2, bonds 3 ln 2 and −ln 2 (as 2K) |
| 4 | p. 26–28, (25), (34) | [`complex_temp_nonreal_cosh_gamma`](../Falsify2411_16777.lean#L744) | ordered R | Im cosh γ = 297/520 for every cos ω | e^{2K} = 2 + 2i, J₁ = J₂ |
| 5a | p. 30, (38) | [`eq38_contradicts_any_zero`](../Falsify2411_16777.lean#L775) | any structure with 0 ≠ 1, 0·x = 0 | Eq. (38) implies that ζ has no zero on the line | contradicts Hardy's theorem, quoted on p. 36 |
| 5b | p. 30–31, (39) | [`eq39_undefined_at_zero`](../Falsify2411_16777.lean#L792) | as 5a | the logarithm of Eq. (39) does not exist at a zero | as 5a |
| 6a | p. 33, (41) | [`fisher_two_circle_identity`](../Falsify2411_16777.lean#L816) | any field | (\|v+1\|² − 2)(\|v−1\|² − 2) = \|1−v²\|² − \|2v\|² | |
| 6b | p. 33, (41) | [`fisher_locus_iff_two_circles`](../Falsify2411_16777.lean#L823) | any field | \|sinh 2K\| = 1 iff v is on one of two circles, \|v+1\| = √2 or \|v−1\| = √2 | |
| 6c | p. 33–34, (41), (42) | [`eq41_circle_misses_fisher_point`](../Falsify2411_16777.lean#L835) | one instance | v = 2 + i makes the integrand of Eq. (42) vanish and is not on the circle of Eq. (41) | K₁ = K₀, both cosines −4/5 |
| 7a | p. 28, 31–32, (40) | [`disorder_avg_gt_mean_bond`](../Falsify2411_16777.lean#L966) | ordered R, every finite graph, every real temperature | Z(J₀+δ) Z(J₀−δ) > Z(J₀)², hence E[ln Z] > ln Z(J₀) for every non-degenerate distribution symmetric about J₀, the Gaussian included | the energy of δ is not constant over the configurations. Logarithm and average are taken outside Lean |
| 7b | p. 31–32, (40) | [`disorder_avg_ne_mean_bond_2x2`](../Falsify2411_16777.lean#L1069) | one instance | Z(2) Z(0) > Z(1)² | 2×2 torus, β = ln 2 |
| 7c | p. 31–32, (40) | [`disorder_avg_ne_mean_bond_2x2_mixed_sign`](../Falsify2411_16777.lean#L1078) | one instance | Z(3) Z(−1) > Z(1)² | 2×2 torus, β = ln 2 |
| 8a | | [`no_circle_contains_three_distinct_reals`](../Falsify2411_16777.lean#L1094) | ordered R | geometric lemma | |
| 8b | | [`no_circle_contains_three_collinear`](../Falsify2411_16777.lean#L1104) | ordered R | geometric lemma | |
| 8c | p. 33, (42) | [`anisotropic_onsager_zeros_not_on_any_circle`](../Falsify2411_16777.lean#L1134) | ordered R for (3), (4) | four zeros of the integrand of Eq. (42) are not cocircular in X = e^{−K₁−K₀} or in v | K₁ = 2K, K₀ = K |
| 8d | p. 33, (42) | [`anisotropic_onsager_zeros_not_on_any_circle_or_line`](../Falsify2411_16777.lean#L1253) | ordered R | the same for circles and lines | as 8c |
| 8e | p. 34, (42) | [`onsagerF_eq_integrand`](../Falsify2411_16777.lean#L1318) | ordered R | the polynomial F of 8g is 4u³ times the integrand | |
| 8f | | [`bk_poly`](../Falsify2411_16777.lean#L1370) | any field | exact polynomial of a 16-configuration lattice with Brascamp–Kunz boundary | |
| 8g | p. 33–34, (42) | [`bk_poly_eq_onsager_factors`](../Falsify2411_16777.lean#L1379) | ordered R | that partition function is a product of two integrand factors | |
| 8h | p. 33 | [`bk_zeros_not_on_any_circle_or_line`](../Falsify2411_16777.lean#L1393) | ordered R | its zeros are not on one circle or line in X, hence not in v | K₁ = 2K, K₀ = K. Two real roots are given; over ℝ they exist by sign change |
| 9a | p. 35 | [`ising_2x2_exact_poly`](../Falsify2411_16777.lean#L1483) | any field | P(u) = 2(u⁸ + 6u⁴ + 1) on the 2×2 torus | J₁ = 1, bonds (3, −1), or equally (1, 1) |
| 9b | p. 34–35 | [`ising_2x2_zeros_not_on_unit_circle`](../Falsify2411_16777.lean#L1489) | ordered R | no zero with \|u\| = 1 | u = e^{−2K} |
| 9c | p. 33, 35 | [`ising_2x2_zeros_not_on_any_circle_or_line`](../Falsify2411_16777.lean#L1528) | ordered R | the zeros are not on one circle or line in e^{−2K}, hence not in tanh K | one zero is given; over ℂ it exists |
| 9d | p. 35 | [`torus3_exact_poly`](../Falsify2411_16777.lean#L1715) | any field | polynomial of the isotropic 3×3 torus | J₁ = J₂ |
| 9e | p. 35 | [`torus3_zeros_off_fisher_locus`](../Falsify2411_16777.lean#L1730) | ordered R | no zero has \|sinh 2K\| = 1 | as 9d |
| 9f | p. 33, 35, (41) | [`torus3_zeros_not_on_eq41_circle`](../Falsify2411_16777.lean#L1809) | ordered R | no zero is on the circle of Eq. (41) | as 9d |
| 10 | p. 28, 35–36 | [`selfadjoint_hardy_symmetry_not_imply_RH`](../Falsify2411_16777.lean#L1860) | one model over ℚ[i] | symmetric H, zeros at all 1/2 + iE, zeros arbitrarily high on the line and both symmetries of ζ allow a zero at 3/4 | a model function in place of ζ. The missing premise is that every zero comes from an eigenvalue |

## 4. SMT queries

`smt/` holds 16 QF_NRA queries. Each header states the question and the meaning of `unsat`. They are inputs for a solver, not proof objects.

| Queries | Statement refuted |
|---|---|
| `cert1`, `cert1b` | p. 25, unitarity, for all real parameters |
| `cert4`, `cert4b`, `cert4c` | p. 33, circle for K₁ ≠ K₀ |
| `cert5`, `cert5b` (2), `cert5c` | p. 35, 2×2 torus with bonds (2, −1) |
| `cert5d` (3) | p. 35, 3×3 torus with column bonds (1, −1, 1) |
| `cert5e` | p. 35, 2×3 torus with column bonds (1, −1, 1) |
| `cert6`, `cert6b`, `cert6c` | p. 31–32, mean bond, at every real temperature |

`cert5b_2x2_vieta_soundness` supports `cert5b_2x2_any_circle`. `cert5d_3x3_symmetry` and `cert5d_3x3_off_axis_root` support `cert5d_3x3_no_generalized_circle`. `cert6b` and `cert6c` reduce to one inequality each, as their headers explain.

## 5. External checkers

`lake check --paranoid` replays the whole package with the six checkers bundled with Lean 4.37.1: Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron. All six accept it (about 61,840 declarations), and the axiom list is again `propext`, `Classical.choice`, `Quot.sound`.

CI repeats this on Linux on every push, inside the bubblewrap sandbox. On Windows there is no sandbox, and the command needs the extra flag `--inadvisably-no-sandbox`.
