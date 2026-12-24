import Lean
import Falsify2411_16777

/-!
  Axiom audit for `Falsify2411_16777`. Run with
    lake env lean Falsify2411_16777/AxiomAudit.lean
  It fails (non-zero exit) unless
    1. no constant of the main module is an axiom, and every constant of it, auxiliary lemmas
       included, depends only on `propext`, `Classical.choice`, `Quot.sound`
       (`sorry` and `native_decide` both introduce other axioms and are therefore rejected);
    2. `mainTheorems` lists 34 different theorems, all declared in the main module;
    3. this file declares no axiom of its own.
  It does not judge whether a theorem says what the paper says. That needs a human reader.
-/

open Lean

namespace Falsify2411_16777

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def expectedCount : Nat := 34

/-- The theorems indexed in README.md, in file order. -/
def mainTheorems : List Name := [
  -- 1. unitarity
  ``eq28_not_unitary, ``eq28_is_complex_orthogonal, ``eq29_not_unitary,
  -- 2. self-adjointness
  ``transfer_V_not_hermitian, ``transfer_V_eq23_not_hermitian,
  ``eq31_sym_R0_not_hermitian_at_complex_T, ``eq30_sym_R0_not_unitary_at_real_T,
  -- 3. unequal bonds
  ``no_bloch_eigenvector_of_unequal_bonds, ``no_eq35_eq36_eigenvector_n2,
  ``inhomogeneous_exact_mean_breaks_eq34_and_eq35,
  -- 4. complex temperature
  ``complex_temp_nonreal_cosh_gamma,
  -- 5. Eqs. (38), (39)
  ``eq38_contradicts_any_zero, ``eq39_undefined_at_zero,
  -- 6. Eq. (41)
  ``fisher_two_circle_identity, ``fisher_locus_iff_two_circles, ``eq41_circle_misses_fisher_point,
  -- 7. averaging over the bonds
  ``disorder_avg_gt_mean_bond, ``disorder_avg_ne_mean_bond_2x2,
  ``disorder_avg_ne_mean_bond_2x2_mixed_sign,
  -- 8. K1 ≠ K0
  ``no_circle_contains_three_distinct_reals, ``no_circle_contains_three_collinear,
  ``anisotropic_onsager_zeros_not_on_any_circle, ``anisotropic_onsager_zeros_not_on_any_circle_or_line,
  ``onsagerF_eq_integrand, ``bk_poly, ``bk_poly_eq_onsager_factors,
  ``bk_zeros_not_on_any_circle_or_line,
  -- 9. finite tori
  ``ising_2x2_exact_poly, ``ising_2x2_zeros_not_on_unit_circle,
  ``ising_2x2_zeros_not_on_any_circle_or_line,
  ``torus3_exact_poly, ``torus3_zeros_off_fisher_locus, ``torus3_zeros_not_on_eq41_circle,
  -- 10. real eigenvalues and the critical line
  ``selfadjoint_hardy_symmetry_not_imply_RH]

run_cmd
  let env ← getEnv
  let some idx := env.getModuleIdx? `Falsify2411_16777 | throwError "main module not found"
  -- 1. every constant of the main module, named in the list or not
  let consts := env.header.moduleData[idx.toNat]!.constNames
  let mut theorems := 0
  for c in consts do
    match env.find? c with
    | some (.axiomInfo _) => logError m!"FAIL: axiom declared in the main module: {c}"
    | some (.thmInfo _) => theorems := theorems + 1
    | _ => pure ()
    let bad := (← collectAxioms c).toList.filter (!allowedAxioms.contains ·)
    unless bad.isEmpty do logError m!"FAIL: {c} depends on {bad}"
  -- 2. the published list
  unless mainTheorems.length == expectedCount && mainTheorems.eraseDups.length == expectedCount do
    logError m!"FAIL: expected {expectedCount} different main theorems, found \
      {mainTheorems.eraseDups.length} different in {mainTheorems.length} entries"
  for t in mainTheorems do
    unless env.getModuleIdxFor? t == some idx && (env.find? t matches some (.thmInfo _)) do
      logError m!"FAIL: not a theorem of the main module: {t}"
    IO.println s!"MAIN {t} : {(← collectAxioms t).toList}"
  -- 3. this file
  for (c, i) in env.constants.map₂.toList do
    if i matches .axiomInfo _ then logError m!"FAIL: axiom declared in the audit file: {c}"
  unless (← MonadLog.hasErrors) do
    IO.println s!"AUDIT OK: {consts.size} constants ({theorems} theorems, generated ones included), \
      {mainTheorems.length} main theorems"

end Falsify2411_16777
