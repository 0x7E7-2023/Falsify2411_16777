/-
  Falsify2411_16777.lean

  Machine-checked refutations of statements made in the proofs of
    Zhidong Zhang, "Equivalence between the zero distributions of the Riemann zeta
    function and a two-dimensional Ising model with randomly distributed competing
    interactions", arXiv:2411.16777v4, Phys. Lett. A 591 (2026) 131910.

  Each docstring names the statement and page it refutes, the range of the quantifiers, and any
  step of ordinary mathematics used outside Lean. Page numbers are those of the 46-page arXiv v4 PDF.

  Conventions:
    - Pure Lean 4.37.1 core, no external dependency.
    - No `sorry`, no `native_decide`, no custom `axiom` (enforced by `AxiomAudit.lean`).
    - `R` is any linearly ordered field, so every such statement covers ℝ, and
      `ComplexR R` = R[i] then stands for ℂ.
-/

namespace Falsify2411_16777

/-! ============================================================================
    SECTION 0: EXACT ALGEBRAIC FOUNDATIONS
    ============================================================================ -/

/-- Exact Gaussian rationals Q[i] = { re + im * i | re, im ∈ Rat }. -/
@[ext]
structure QComplex where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace QComplex

def zero : QComplex := ⟨0, 0⟩
def one : QComplex := ⟨1, 0⟩
def I : QComplex := ⟨0, 1⟩
def ofRat (q : Rat) : QComplex := ⟨q, 0⟩

def add (z w : QComplex) : QComplex := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : QComplex) : QComplex := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : QComplex) : QComplex := ⟨-z.re, -z.im⟩
def mul (z w : QComplex) : QComplex :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : QComplex) : QComplex := ⟨z.re, -z.im⟩
def normSq (z : QComplex) : Rat := z.re * z.re + z.im * z.im
def inv (z : QComplex) : QComplex :=
  let n := z.normSq
  ⟨z.re / n, -z.im / n⟩
def div (z w : QComplex) : QComplex := mul z (inv w)

instance : Zero QComplex := ⟨zero⟩
instance : One QComplex := ⟨one⟩
instance : Add QComplex := ⟨add⟩
instance : Sub QComplex := ⟨sub⟩
instance : Neg QComplex := ⟨neg⟩
instance : Mul QComplex := ⟨mul⟩
instance : Div QComplex := ⟨div⟩

def pow : QComplex → Nat → QComplex
  | _, 0 => one
  | z, n + 1 => mul (pow z n) z

instance : Pow QComplex Nat := ⟨pow⟩

@[simp] theorem zero_re : (0 : QComplex).re = 0 := rfl
@[simp] theorem zero_im : (0 : QComplex).im = 0 := rfl
@[simp] theorem one_re : (1 : QComplex).re = 1 := rfl
@[simp] theorem one_im : (1 : QComplex).im = 0 := rfl
@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl
@[simp] theorem ofRat_re (q : Rat) : (ofRat q).re = q := rfl
@[simp] theorem ofRat_im (q : Rat) : (ofRat q).im = 0 := rfl
@[simp] theorem add_re (z w : QComplex) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : QComplex) : (z + w).im = z.im + w.im := rfl
@[simp] theorem sub_re (z w : QComplex) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : QComplex) : (z - w).im = z.im - w.im := rfl
@[simp] theorem neg_re (z : QComplex) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : QComplex) : (-z).im = -z.im := rfl
@[simp] theorem mul_re (z w : QComplex) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : QComplex) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem conj_re (z : QComplex) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : QComplex) : (conj z).im = -z.im := rfl
@[simp] theorem inv_re (z : QComplex) : (inv z).re = z.re / z.normSq := rfl
@[simp] theorem inv_im (z : QComplex) : (inv z).im = -z.im / z.normSq := rfl
@[simp] theorem div_re (z w : QComplex) : (z / w).re = (z * inv w).re := rfl
@[simp] theorem div_im (z w : QComplex) : (z / w).im = (z * inv w).im := rfl
@[simp] theorem pow_zero (z : QComplex) : z ^ 0 = 1 := rfl
@[simp] theorem pow_succ (z : QComplex) (n : Nat) : z ^ (n + 1) = (z ^ n) * z := rfl

end QComplex

/-- Complexification C(R) = R[i] over an arbitrary field R (e.g., ℝ or ℚ). -/
@[ext]
structure ComplexR (R : Type) where
  re : R
  im : R

namespace ComplexR

variable {R : Type} [Lean.Grind.Field R]

def zero : ComplexR R := ⟨0, 0⟩
def one : ComplexR R := ⟨1, 0⟩
def I : ComplexR R := ⟨0, 1⟩
def ofR (r : R) : ComplexR R := ⟨r, 0⟩
def add (z w : ComplexR R) : ComplexR R := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : ComplexR R) : ComplexR R := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : ComplexR R) : ComplexR R := ⟨-z.re, -z.im⟩
def mul (z w : ComplexR R) : ComplexR R :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : ComplexR R) : ComplexR R := ⟨z.re, -z.im⟩
def normSq (z : ComplexR R) : R := z.re * z.re + z.im * z.im
def inv (z : ComplexR R) : ComplexR R :=
  ⟨z.re * (normSq z)⁻¹, -(z.im) * (normSq z)⁻¹⟩
def pow : ComplexR R → Nat → ComplexR R
  | _, 0 => one
  | z, n + 1 => mul (pow z n) z

instance : Zero (ComplexR R) := ⟨zero⟩
instance : One (ComplexR R) := ⟨one⟩
instance : Add (ComplexR R) := ⟨add⟩
instance : Sub (ComplexR R) := ⟨sub⟩
instance : Neg (ComplexR R) := ⟨neg⟩
instance : Mul (ComplexR R) := ⟨mul⟩
instance : Pow (ComplexR R) Nat := ⟨pow⟩

@[simp] theorem zero_re : (0 : ComplexR R).re = 0 := rfl
@[simp] theorem zero_im : (0 : ComplexR R).im = 0 := rfl
@[simp] theorem one_re : (1 : ComplexR R).re = 1 := rfl
@[simp] theorem one_im : (1 : ComplexR R).im = 0 := rfl
@[simp] theorem I_re : (I : ComplexR R).re = 0 := rfl
@[simp] theorem I_im : (I : ComplexR R).im = 1 := rfl
@[simp] theorem ofR_re (r : R) : (ofR r).re = r := rfl
@[simp] theorem ofR_im (r : R) : (ofR r).im = 0 := rfl
@[simp] theorem add_re (z w : ComplexR R) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : ComplexR R) : (z + w).im = z.im + w.im := rfl
@[simp] theorem sub_re (z w : ComplexR R) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : ComplexR R) : (z - w).im = z.im - w.im := rfl
@[simp] theorem neg_re (z : ComplexR R) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : ComplexR R) : (-z).im = -z.im := rfl
@[simp] theorem mul_re (z w : ComplexR R) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : ComplexR R) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem conj_re (z : ComplexR R) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : ComplexR R) : (conj z).im = -z.im := rfl
@[simp] theorem pow_zero (z : ComplexR R) : z ^ 0 = 1 := rfl
@[simp] theorem pow_succ (z : ComplexR R) (n : Nat) : z ^ (n + 1) = (z ^ n) * z := rfl

theorem mul_comm (z w : ComplexR R) : z * w = w * z := by
  ext <;> simp <;> grind

theorem mul_assoc (a b c : ComplexR R) : (a * b) * c = a * (b * c) := by
  ext <;> simp <;> grind

theorem one_mul (z : ComplexR R) : (1 : ComplexR R) * z = z := by
  ext <;> simp <;> grind

theorem mul_one (z : ComplexR R) : z * (1 : ComplexR R) = z := by
  ext <;> simp <;> grind

theorem zero_mul (z : ComplexR R) : (0 : ComplexR R) * z = 0 := by
  ext <;> simp <;> grind

theorem mul_zero (z : ComplexR R) : z * (0 : ComplexR R) = 0 := by
  ext <;> simp <;> grind

theorem left_distrib (a b c : ComplexR R) : a * (b + c) = a * b + a * c := by
  ext <;> simp <;> grind

theorem mul_pow (z w : ComplexR R) (n : Nat) : (z * w) ^ n = (z ^ n) * (w ^ n) := by
  induction n with
  | zero => simp [one_mul]
  | succ k ih =>
    simp only [pow_succ, ih]
    ext <;> simp <;> grind

theorem one_pow (n : Nat) : (1 : ComplexR R) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih, one_mul]

theorem normSq_mul (z w : ComplexR R) : normSq (z * w) = normSq z * normSq w := by
  simp [normSq]; grind

end ComplexR

/-- Squares are non-negative in any linearly ordered field. -/
theorem sq_nonneg {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (x : R) : (0 : R) ≤ x * x := by
  rcases Std.le_total (a := (0 : R)) (b := x) with h | h
  · exact Lean.Grind.OrderedRing.mul_nonneg h h
  · have hneg : (0 : R) ≤ -x := by grind
    have hmul : (0 : R) ≤ (-x) * (-x) := Lean.Grind.OrderedRing.mul_nonneg hneg hneg
    grind

/-- In any linearly ordered field, 0 < 1 (hence characteristic is 0). -/
theorem zero_lt_one {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] : (0 : R) < 1 := by
  have hle : (0 : R) ≤ 1 := by
    have h1 := sq_nonneg (1 : R)
    grind
  grind

/-- n×n matrices and length-n vectors with entries in R[i] = `ComplexR R`. -/
abbrev Mat (R : Type) (n : Nat) := Fin n → Fin n → ComplexR R
abbrev Vec (R : Type) (n : Nat) := Fin n → ComplexR R

section Matrix
variable {R : Type} [Lean.Grind.Field R]

def sumFin : {n : Nat} → (Fin n → ComplexR R) → ComplexR R
  | 0, _ => 0
  | m + 1, f => sumFin (fun i : Fin m => f i.castSucc) + f (Fin.last m)

def matId (R : Type) [Lean.Grind.Field R] (n : Nat) : Mat R n :=
  fun i j => if i = j then 1 else 0

def matDag {n : Nat} (A : Mat R n) : Mat R n :=
  fun i j => ComplexR.conj (A j i)

def matTrans {n : Nat} (A : Mat R n) : Mat R n :=
  fun i j => A j i

def matMul {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => sumFin (fun k => A i k * B k j)

def matTrace {n : Nat} (A : Mat R n) : ComplexR R :=
  sumFin (fun i => A i i)

def matMulVec {n : Nat} (A : Mat R n) (v : Vec R n) : Vec R n :=
  fun i => sumFin (fun k => A i k * v k)

def smulVec {n : Nat} (c : ComplexR R) (v : Vec R n) : Vec R n :=
  fun i => c * v i

end Matrix

/-! ============================================================================
    1. EQS. (28)–(29), P. 25: "THE ROTATION MATRICES ARE UNITARY" IS FALSE
    ============================================================================ -/

/-- Exact 2×2 hyperbolic rotation block from Eq. (28) (p. 24):
      R1(c, s) = [[ c,   i*s ],
                  [ -i*s, c  ]]
    where c = cosh(K1*), s = sinh(K1*), c² - s² = 1. -/
def R1_block {R : Type} [Lean.Grind.Field R] (c s : R) : Mat R 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨c, 0⟩
    | 0, 1 => ⟨0, s⟩
    | 1, 0 => ⟨0, -s⟩
    | _, _ => ⟨c, 0⟩

/-- **1a. The 2×2 block of Eq. (28) is not unitary** for any c, s in an ordered field with
    c² − s² = 1 and s ≠ 0: (R1† R1)₀₀ = c² + s² = 1 + 2s² ≠ 1. -/
theorem eq28_not_unitary {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (c s : R) (hhyp : c * c - s * s = 1) (hs : s ≠ 0) :
    matMul (matDag (R1_block c s)) (R1_block c s) ≠ matId R 2 := by
  have h01 : (0 : R) < 1 := zero_lt_one
  intro h
  have h00 := congrArg (fun M => (M 0 0).re) h
  simp [matMul, matDag, matId, sumFin, R1_block] at h00
  grind

/-- **1b. The same block is complex orthogonal**: R1ᵀ R1 = I. -/
theorem eq28_is_complex_orthogonal {R : Type} [Lean.Grind.Field R] (c s : R) (hhyp : c * c - s * s = 1) :
    matMul (matTrans (R1_block c s)) (R1_block c s) = matId R 2 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => ext <;> (simp [matMul, matTrans, matId, sumFin, R1_block]; try grind)
  | ⟨0, _⟩, ⟨1, _⟩ => ext <;> (simp [matMul, matTrans, matId, sumFin, R1_block]; try grind)
  | ⟨1, _⟩, ⟨0, _⟩ => ext <;> (simp [matMul, matTrans, matId, sumFin, R1_block]; try grind)
  | ⟨1, _⟩, ⟨1, _⟩ => ext <;> (simp [matMul, matTrans, matId, sumFin, R1_block]; try grind)

/-- Exact 4×4 (n=2) block-diagonal R1 matrix from Eq. (28) (p. 24). -/
def R1_4 {R : Type} [Lean.Grind.Field R] (c1 s1 : R) : Mat R 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨c1, 0⟩  | 0, 1 => ⟨0, s1⟩
    | 1, 0 => ⟨0, -s1⟩ | 1, 1 => ⟨c1, 0⟩
    | 2, 2 => ⟨c1, 0⟩  | 2, 3 => ⟨0, s1⟩
    | 3, 2 => ⟨0, -s1⟩ | 3, 3 => ⟨c1, 0⟩
    | _, _ => 0

/-- Exact 4×4 (n=2) middle rotation matrix R2 from Eq. (29) (p. 24),
    allowing inhomogeneous bonds (c2a, s2a) on (1,2) and (c2b, s2b) on wrap pair (0,3).
    Literal Eq. (29) signs: (1,2)=+i*s2a, (2,1)=-i*s2a, (0,3)=-i*s2b, (3,0)=+i*s2b. -/
def R2_4 {R : Type} [Lean.Grind.Field R] (c2a s2a c2b s2b : R) : Mat R 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨c2b, 0⟩ | 0, 3 => ⟨0, -s2b⟩
    | 1, 1 => ⟨c2a, 0⟩ | 1, 2 => ⟨0, s2a⟩
    | 2, 1 => ⟨0, -s2a⟩ | 2, 2 => ⟨c2a, 0⟩
    | 3, 0 => ⟨0, s2b⟩ | 3, 3 => ⟨c2b, 0⟩
    | _, _ => 0

/-- **1c. The matrix of Eq. (29) is not unitary** for n = 2, equal bonds and s2 ≠ 0. -/
theorem eq29_not_unitary {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (c2 s2 : R) (hhyp : c2 * c2 - s2 * s2 = 1) (hs : s2 ≠ 0) :
    matMul (matDag (R2_4 c2 s2 c2 s2)) (R2_4 c2 s2 c2 s2) ≠ matId R 4 := by
  have h01 : (0 : R) < 1 := zero_lt_one
  intro h
  have h00 := congrArg (fun M => (M 0 0).re) h
  simp [matMul, matDag, matId, sumFin, R2_4] at h00
  grind

/-! ============================================================================
    2. EQS. (23)–(24), (28)–(33), P. 28: SELF-ADJOINTNESS
    P. 22 defines the transfer matrix V = V2 V1 by Eqs. (23), (24). P. 28 says that V and the
    rotation matrix R0^- (Eq. (30)) are self-adjoint. V is not (2a, 2a'), and R0^- is not at the
    complex temperatures required on p. 26 (2b).
    ============================================================================ -/

/-- Exact 4×4 (n=2) spin transfer matrix V1 = exp(K1* X1) exp(K1* X2) (Eq. 24, p. 22). -/
def V1_spin {R : Type} [Lean.Grind.Field R] (c1 s1 : R) : Mat R 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨c1*c1, 0⟩ | 0, 1 => ⟨c1*s1, 0⟩ | 0, 2 => ⟨c1*s1, 0⟩ | 0, 3 => ⟨s1*s1, 0⟩
    | 1, 0 => ⟨c1*s1, 0⟩ | 1, 1 => ⟨c1*c1, 0⟩ | 1, 2 => ⟨s1*s1, 0⟩ | 1, 3 => ⟨c1*s1, 0⟩
    | 2, 0 => ⟨c1*s1, 0⟩ | 2, 1 => ⟨s1*s1, 0⟩ | 2, 2 => ⟨c1*c1, 0⟩ | 2, 3 => ⟨c1*s1, 0⟩
    | _, 0 => ⟨s1*s1, 0⟩ | _, 1 => ⟨c1*s1, 0⟩ | _, 2 => ⟨c1*s1, 0⟩ | _, _ => ⟨c1*c1, 0⟩

/-- 4×4 (n=2) spin matrix exp((K2a + K2b) Z1 Z2). This is Eq. (23) (p. 22) WITHOUT its global
    flip operator U in the last factor; `V2_eq23` below keeps U. -/
def V2_spin {R : Type} [Lean.Grind.Field R] (c2 s2 : R) : Mat R 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨c2 + s2, 0⟩
    | 1, 1 => ⟨c2 - s2, 0⟩
    | 2, 2 => ⟨c2 - s2, 0⟩
    | 3, 3 => ⟨c2 + s2, 0⟩
    | _, _ => 0

/-- **2a. V = V2 V1 is not self-adjoint (n = 2, U dropped).**
    For all c1, s1, s2 ≠ 0 in an ordered field, (V2 V1)₀₁ − (V2 V1)₁₀ = 2 c1 s1 s2 ≠ 0. -/
theorem transfer_V_not_hermitian {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (c1 s1 c2 s2 : R)
    (hc1 : c1 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    matDag (matMul (V2_spin c2 s2) (V1_spin c1 s1)) ≠ matMul (V2_spin c2 s2) (V1_spin c1 s1) := by
  have h01 : (0 : R) < 1 := zero_lt_one
  intro h
  have h01 := congrArg (fun M => (M 0 1).re) h
  simp [matDag, matMul, sumFin, V1_spin, V2_spin] at h01
  grind

/-- 4×4 (n=2) matrix of the spin side of Eq. (23) taken literally, with two equal bonds k and the
    flip U = X1 X2 in the last factor: exp(k P) exp(k P U) with P = Z1 Z2, that is
    exp(2k P)(1 + U)/2 + (1 − U)/2. Here c2 = cosh 2k and s2 = sinh 2k. -/
def V2_eq23 {R : Type} [Lean.Grind.Field R] (c2 s2 : R) : Mat R 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨(c2 + s2 + 1) * 2⁻¹, 0⟩ | 0, 3 => ⟨(c2 + s2 - 1) * 2⁻¹, 0⟩
    | 1, 1 => ⟨(c2 - s2 + 1) * 2⁻¹, 0⟩ | 1, 2 => ⟨(c2 - s2 - 1) * 2⁻¹, 0⟩
    | 2, 1 => ⟨(c2 - s2 - 1) * 2⁻¹, 0⟩ | 2, 2 => ⟨(c2 - s2 + 1) * 2⁻¹, 0⟩
    | 3, 0 => ⟨(c2 + s2 - 1) * 2⁻¹, 0⟩ | 3, 3 => ⟨(c2 + s2 + 1) * 2⁻¹, 0⟩
    | _, _ => 0

/-- **2a'. V = V2 V1 is not self-adjoint for the literal Eq. (23) either (n = 2, equal bonds).**
    Keeping U changes V2 but not the conclusion. -/
theorem transfer_V_eq23_not_hermitian {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (c1 s1 c2 s2 : R) (hc1 : c1 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    matDag (matMul (V2_eq23 c2 s2) (V1_spin c1 s1)) ≠ matMul (V2_eq23 c2 s2) (V1_spin c1 s1) := by
  have h01 : (0 : R) < 1 := zero_lt_one
  intro h
  have h01' := congrArg (fun M => (M 0 1).re) h
  simp [matDag, matMul, sumFin, V1_spin, V2_eq23] at h01'
  grind

/-- Exact literal 2×2 diagonal block `a` of the symmetrized R0^- from Eq. (31) (p. 25). -/
def eq31_block_a {R : Type} [Lean.Grind.Field R] (C1 S1 C2 : ComplexR R) : Mat R 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => C2 * C1
    | 0, 1 => -(ComplexR.I * C2 * S1)
    | 1, 0 => ComplexR.I * C2 * S1
    | _, _ => C2 * C1

/-- **2b. R0^- of Eqs. (30)–(33) is not Hermitian at a complex temperature (p. 26 needs complex T).**
    At e^{2K} = 2 + 2i, with the dual coupling of Eq. (25), the diagonal block `a` of Eq. (31)
    has (a₀₀).im = 297/520 ≠ 0. A Hermitian matrix has real diagonal entries, so R0^- with this
    block is not Hermitian. -/
theorem eq31_sym_R0_not_hermitian_at_complex_T :
    let C2 : ComplexR Rat := ⟨9/8, 7/8⟩
    let S2 : ComplexR Rat := ⟨7/8, 9/8⟩
    let C1 : ComplexR Rat := ⟨63/65, -16/65⟩
    let S1 : ComplexR Rat := ⟨28/65, -36/65⟩
    C2 * C2 - S2 * S2 = 1 ∧
    C1 * C1 - S1 * S1 = 1 ∧
    matDag (eq31_block_a C1 S1 C2) ≠ eq31_block_a C1 S1 C2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp <;> grind
  · ext <;> simp <;> grind
  · intro h
    have h00 := congrArg (fun M => (M 0 0).im) h
    simp [matDag, eq31_block_a] at h00
    grind

/-- Helper: for any 4×4 matrix M, (M† M)_{0,0}.re ≥ (M_{0,0}.re)² (sum of squares). -/
theorem matDag_mul_00_ge_sq (M : Mat Rat 4) :
    (M 0 0).re * (M 0 0).re ≤ (matMul (matDag M) M 0 0).re := by
  simp [matMul, matDag, sumFin]
  have h1 : (0 : Rat) ≤ (M 0 0).im * (M 0 0).im := sq_nonneg _
  have h2 : (0 : Rat) ≤ (M 1 0).re * (M 1 0).re := sq_nonneg _
  have h3 : (0 : Rat) ≤ (M 1 0).im * (M 1 0).im := sq_nonneg _
  have h4 : (0 : Rat) ≤ (M 2 0).re * (M 2 0).re := sq_nonneg _
  have h5 : (0 : Rat) ≤ (M 2 0).im * (M 2 0).im := sq_nonneg _
  have h6 : (0 : Rat) ≤ (M 3 0).re * (M 3 0).re := sq_nonneg _
  have h7 : (0 : Rat) ≤ (M 3 0).im * (M 3 0).im := sq_nonneg _
  grind

/-- **2c. The symmetrized product R1 R2 R1 is not unitary at real temperature (n = 2).**
    One instance, all hyperbolic pairs equal to (5/4, 3/4): the (0,0) entry is 85/32, so
    ((R0^-)† R0^-)₀₀ ≥ (85/32)² > 1. For real parameters R1 R2 R1 built from Eqs. (28)–(29) is the
    entrywise complex conjugate of the blocks printed in Eqs. (31)–(33), which changes neither
    unitarity nor Hermiticity. -/
theorem eq30_sym_R0_not_unitary_at_real_T :
    let R0_sym := matMul (matMul (R1_4 ((5:Rat)/4) (3/4)) (R2_4 (5/4) (3/4) (5/4) (3/4))) (R1_4 (5/4) (3/4))
    matMul (matDag R0_sym) R0_sym ≠ matId Rat 4 := by
  intro R0_sym h
  have h00_val : (R0_sym 0 0).re = 85 / 32 := by
    simp [R0_sym, matMul, sumFin, R1_4, R2_4]; grind
  have hge := matDag_mul_00_ge_sq R0_sym
  have h00 := congrArg (fun M => (M 0 0).re) h
  simp [matId] at h00
  rw [h00_val, h00] at hge
  grind

/-! ============================================================================
    3. EQS. (34)–(36), P. 27–30: UNEQUAL BONDS
    With bonds that differ from cell to cell, the trace is not the mean-bond trace of
    Eq. (34), and the plane waves of Eqs. (35)–(36) are not eigenvectors.
    ============================================================================ -/

namespace ComplexR
/-- Nonzero elements of R[i] have nonzero norm when R is ordered. -/
theorem normSq_ne_zero {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    {z : ComplexR R} (hz : z ≠ 0) : normSq z ≠ 0 := by
  intro h
  have h1 := sq_nonneg z.re
  have h2 := sq_nonneg z.im
  simp [normSq] at h
  have hre : z.re * z.re = 0 := by grind
  have him : z.im * z.im = 0 := by grind
  apply hz
  ext <;> simp <;> grind

/-- Cancellation in R[i] for ordered R. -/
theorem mul_left_cancel {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    {z x y : ComplexR R} (hz : z ≠ 0) (h : z * x = z * y) : x = y := by
  have hn := normSq_ne_zero hz
  have hr := congrArg ComplexR.re h
  have hi := congrArg ComplexR.im h
  simp [normSq] at hn hr hi
  ext <;> grind
end ComplexR

/-- Two distinct real bonds never send the same nonzero pair `(X, Y)` to the same output:
    the difference block has determinant (C − C')² − (S − S')² = −4 sinh²(k − l) ≠ 0. -/
theorem distinct_bonds_separate {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (C S C' S' : R) (h : C * C - S * S = 1) (h' : C' * C' - S' * S' = 1)
    (hne : C ≠ C' ∨ S ≠ S') (X Y : ComplexR R)
    (e1 : ComplexR.ofR C * X + ComplexR.I * ComplexR.ofR S * Y =
          ComplexR.ofR C' * X + ComplexR.I * ComplexR.ofR S' * Y)
    (e2 : ComplexR.ofR C * Y - ComplexR.I * ComplexR.ofR S * X =
          ComplexR.ofR C' * Y - ComplexR.I * ComplexR.ofR S' * X) :
    X = 0 ∧ Y = 0 := by
  have h01 : (0 : R) < 1 := zero_lt_one
  have hdet : (C - C') * (C - C') - (S - S') * (S - S') ≠ 0 := by
    intro h0
    have hsum : (C - C') * (C - C') + (C' * S - C * S') * (C' * S - C * S') = 0 := by grind
    have p1 := sq_nonneg (C - C')
    have p2 := sq_nonneg (C' * S - C * S')
    have hC : C = C' := by grind
    have hS : S = S' := by grind
    grind
  have r1 := congrArg ComplexR.re e1; have i1 := congrArg ComplexR.im e1
  have r2 := congrArg ComplexR.re e2; have i2 := congrArg ComplexR.im e2
  simp at r1 i1 r2 i2
  constructor <;> ext <;> simp <;> grind


/-- Cell amplitudes (a_j, b_j): entries 2j and 2j+1 of a vector of length 2n. -/
structure Cell (R : Type) where
  a : ComplexR R
  b : ComplexR R

/-- Eq. (28) acting on every cell. -/
def applyR1 {R : Type} [Lean.Grind.Field R] (c1 s1 : ComplexR R) (v : Nat → Cell R) : Nat → Cell R :=
  fun j => ⟨c1 * (v j).a + ComplexR.I * s1 * (v j).b, c1 * (v j).b - ComplexR.I * s1 * (v j).a⟩

/-- Eq. (29) with bond j joining b_j to a_{j+1 mod n}. -/
def applyR2 {R : Type} [Lean.Grind.Field R] (n : Nat) (C S : Nat → R) (v : Nat → Cell R) : Nat → Cell R :=
  fun j =>
    let prev := (j + (n - 1)) % n
    ⟨ComplexR.ofR (C prev) * (v j).a - ComplexR.I * ComplexR.ofR (S prev) * (v prev).b,
     ComplexR.ofR (C j) * (v j).b + ComplexR.I * ComplexR.ofR (S j) * (v ((j + 1) % n)).a⟩

/-- The phase of cell j+1 (mod n) is `eta` times the phase of cell j. -/
theorem bloch_phase_step {R : Type} [Lean.Grind.Field R] (eta : ComplexR R) (n : Nat)
    (hper : eta ^ n = 1) (j : Nat) (hj : j < n) : eta ^ ((j + 1) % n) = eta * eta ^ j := by
  by_cases h : j + 1 = n
  · rw [h, Nat.mod_self, ComplexR.pow_zero, ← hper, ← h, ComplexR.pow_succ, ComplexR.mul_comm]
  · rw [Nat.mod_eq_of_lt (by omega), ComplexR.pow_succ, ComplexR.mul_comm]

/-- Inverse of the Eq. (28) block (valid for complex K₁*, since only c1² − s1² = 1 is used). -/
theorem applyR1_inverse {R : Type} [Lean.Grind.Field R] {c1 s1 A B U W : ComplexR R}
    (h1 : c1 * c1 - s1 * s1 = 1)
    (hU : c1 * A + ComplexR.I * s1 * B = U) (hW : c1 * B - ComplexR.I * s1 * A = W) :
    A = c1 * U - ComplexR.I * s1 * W ∧ B = c1 * W + ComplexR.I * s1 * U := by
  subst hU hW
  have hr := congrArg ComplexR.re h1
  have hi := congrArg ComplexR.im h1
  simp at hr hi
  constructor <;> ext <;> simp <;> grind

/-- **3a. No plane wave is an eigenvector once two bonds differ (any n).**
    R1 is Eq. (28) in every cell, with any complex c1, s1 such that c1² − s1² = 1 (so K1* may be
    complex). R2 is Eq. (29) with real bonds that may vary from cell to cell. If two of the bonds
    differ, no vector whose cell j is ηʲ (a, b), with ηⁿ = 1 and (a, b) ≠ 0, is an eigenvector of
    R1 R2 R1, for any eigenvalue in R[i]. The vectors of Eqs. (35) and (36) are of this form.
    Eq. (29) is used with one bond K̃2 per cell, as in the random layered models that p. 16
    identifies with this one. -/
theorem no_bloch_eigenvector_of_unequal_bonds {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (n : Nat) (C S : Nat → R) (hyp : ∀ j, j < n → C j * C j - S j * S j = 1)
    (k l : Nat) (hk : k < n) (hl : l < n) (hne : C k ≠ C l ∨ S k ≠ S l)
    (c1 s1 : ComplexR R) (h1 : c1 * c1 - s1 * s1 = 1)
    (eta : ComplexR R) (hper : eta ^ n = 1)
    (a b lam : ComplexR R) (hab : a ≠ 0 ∨ b ≠ 0) :
    let v : Nat → Cell R := fun j => ⟨eta ^ j * a, eta ^ j * b⟩
    ¬ ∀ j, j < n →
      (applyR1 c1 s1 (applyR2 n C S (applyR1 c1 s1 v)) j).a = lam * (v j).a ∧
      (applyR1 c1 s1 (applyR2 n C S (applyR1 c1 s1 v)) j).b = lam * (v j).b := by
  intro v heig
  have hn : 0 < n := by omega
  -- eta ^ j is never zero
  have hpow : ∀ j, j < n → eta ^ j ≠ 0 := by
    intro j hj h0
    have hz : ∀ m, eta ^ (j + m) = 0 := by
      intro m
      induction m with
      | zero => exact h0
      | succ m ih => rw [← Nat.add_assoc, ComplexR.pow_succ, ih, ComplexR.zero_mul]
    have := hz (n - j)
    rw [show j + (n - j) = n by omega, hper] at this
    have h10 := congrArg ComplexR.re this
    simp at h10
    have h01 : (0 : R) < 1 := zero_lt_one
    grind
  let X := c1 * b - ComplexR.I * s1 * a
  let Y := eta * (c1 * a + ComplexR.I * s1 * b)
  let P := lam * (c1 * b + ComplexR.I * s1 * a)
  let Q := eta * (lam * (c1 * a - ComplexR.I * s1 * b))
  -- every bond sends (X, Y) to the same pair (P, Q)
  have hbond : ∀ j, j < n →
      ComplexR.ofR (C j) * X + ComplexR.I * ComplexR.ofR (S j) * Y = P ∧
      ComplexR.ofR (C j) * Y - ComplexR.I * ComplexR.ofR (S j) * X = Q := by
    intro j hj
    have hshift := bloch_phase_step eta n hper j hj
    have hj' : (j + 1) % n < n := Nat.mod_lt _ hn
    have hprev : ((j + 1) % n + (n - 1)) % n = j := by
      rw [Nat.mod_add_mod, show j + 1 + (n - 1) = j + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    obtain ⟨ea, eb⟩ := heig j hj
    obtain ⟨fa, fb⟩ := heig ((j + 1) % n) hj'
    have hb := (applyR1_inverse h1 ea eb).2
    have ha := (applyR1_inverse h1 fa fb).1
    simp only [applyR1, applyR2, v, hprev, hshift] at ha hb
    have hz := hpow j hj
    clear ea eb fa fb hshift hprev
    generalize eta ^ j = z at *
    constructor
    · apply ComplexR.mul_left_cancel hz
      have hr := congrArg ComplexR.re hb; have hi := congrArg ComplexR.im hb
      clear ha hb
      simp at hr hi
      ext <;> simp [X, Y, P] <;> grind
    · apply ComplexR.mul_left_cancel hz
      have hr := congrArg ComplexR.re ha; have hi := congrArg ComplexR.im ha
      clear ha hb
      simp at hr hi
      ext <;> simp [X, Y, Q] <;> grind
  obtain ⟨k1, k2⟩ := hbond k hk
  obtain ⟨l1, l2⟩ := hbond l hl
  obtain ⟨hX, hY⟩ := distinct_bonds_separate (C k) (S k) (C l) (S l) (hyp k hk) (hyp l hl) hne X Y
    (k1.trans l1.symm) (k2.trans l2.symm)
  -- X = 0 and Y = 0 force a = b = 0
  have heta : eta ≠ 0 := by
    intro h0
    have hn' : n = (n - 1) + 1 := by omega
    rw [h0, hn', ComplexR.pow_succ, ComplexR.mul_zero] at hper
    have h10 := congrArg ComplexR.re hper
    have h01 : (0 : R) < 1 := zero_lt_one
    simp at h10
    grind
  have hY' : c1 * a + ComplexR.I * s1 * b = 0 :=
    ComplexR.mul_left_cancel heta (hY.trans (ComplexR.mul_zero eta).symm)
  obtain ⟨ha0, hb0⟩ := applyR1_inverse h1 hY' hX
  have hz0 : ∀ x y : ComplexR R, x * 0 - y * 0 = 0 ∧ x * 0 + y * 0 = 0 := by
    intro x y
    constructor <;> ext <;> simp <;> grind
  rw [(hz0 _ _).1] at ha0
  rw [(hz0 _ _).2] at hb0
  exact hab.elim (fun h => h ha0) (fun h => h hb0)

/-- Eq. (35) (p. 29) for n = 2: [ sgn z₊, i sgn z₋, z₊, i z₋ ]ᵀ. Here sgn = −1 and +1 are the two
    modes j = 1, 2, and (z₊, z₋) ∈ R[i]² stands for the phase factors (e^{iδ'/2}, e^{−iδ'/2}). -/
def eq35_vec {R : Type} [Lean.Grind.Field R] (sgn : R) (zp zm : ComplexR R) : Vec R 4 :=
  fun k =>
    match k.val with
    | 0 => ComplexR.ofR sgn * zp
    | 1 => ComplexR.I * ComplexR.ofR sgn * zm
    | 2 => zp
    | _ => ComplexR.I * zm

/-- Eq. (36) (p. 30) for n = 2: [ i sgn z₊, sgn z₋, i z₊, z₋ ]ᵀ. -/
def eq36_vec {R : Type} [Lean.Grind.Field R] (sgn : R) (zp zm : ComplexR R) : Vec R 4 :=
  fun k =>
    match k.val with
    | 0 => ComplexR.I * ComplexR.ofR sgn * zp
    | 1 => ComplexR.ofR sgn * zm
    | 2 => ComplexR.I * zp
    | _ => zm

/-- Matrix–vector product of size 4 written out entry by entry. -/
theorem matMulVec_four {R : Type} [Lean.Grind.Field R] (A : Mat R 4) (v : Vec R 4) (i : Fin 4) :
    matMulVec A v i = 0 + A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 := rfl

/-- Matrix product of size 4 written out entry by entry. -/
theorem matMul_four {R : Type} [Lean.Grind.Field R] (A B : Mat R 4) (i j : Fin 4) :
    matMul A B i j =
      0 + A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := rfl

/-- **3b. Eqs. (35) and (36) fail for n = 2 and any two different real bonds.**
    Stated for the literal 4×4 matrices of Eqs. (28)–(29). Amplitudes and eigenvalue range over
    all of R[i], hence over ℂ when R = ℝ. -/
theorem no_eq35_eq36_eigenvector_n2 {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (c1 s1 ca sa cb sb : R) (h1 : c1 * c1 - s1 * s1 = 1) (ha : ca * ca - sa * sa = 1)
    (hb : cb * cb - sb * sb = 1) (hne : ca ≠ cb ∨ sa ≠ sb)
    (sgn : R) (hsgn : sgn = 1 ∨ sgn = -1) (zp zm lam : ComplexR R) (hnz : zp ≠ 0 ∨ zm ≠ 0) :
    let M := matMul (matMul (R1_4 c1 s1) (R2_4 ca sa cb sb)) (R1_4 c1 s1)
    matMulVec M (eq35_vec sgn zp zm) ≠ smulVec lam (eq35_vec sgn zp zm) ∧
    matMulVec M (eq36_vec sgn zp zm) ≠ smulVec lam (eq36_vec sgn zp zm) := by
  intro M
  -- both ansätze have the form (σa, σb, a, b)
  have key : ∀ (u : Vec R 4) (a b : ComplexR R), (a ≠ 0 ∨ b ≠ 0) →
      u 0 = ComplexR.ofR sgn * a → u 1 = ComplexR.ofR sgn * b → u 2 = a → u 3 = b →
      matMulVec M u ≠ smulVec lam u := by
    intro u a b hab u0 u1 u2 u3 heig
    have hs2 : sgn * sgn = 1 := by rcases hsgn with h | h <;> rw [h] <;> grind
    have h3 : ((3 : Fin 4) : Nat) = 3 := rfl
    have e0 := congrFun heig 0; have e1 := congrFun heig 1
    have e2 := congrFun heig 2; have e3 := congrFun heig 3
    simp [M, matMulVec_four, matMul_four, smulVec, R1_4, R2_4, h3, u0, u1, u2, u3] at e0 e1 e2 e3
    have r0 := congrArg ComplexR.re e0; have i0 := congrArg ComplexR.im e0
    have r1 := congrArg ComplexR.re e1; have i1 := congrArg ComplexR.im e1
    have r2 := congrArg ComplexR.re e2; have i2 := congrArg ComplexR.im e2
    have r3 := congrArg ComplexR.re e3; have i3 := congrArg ComplexR.im e3
    clear e0 e1 e2 e3 u0 u1 u2 u3 heig
    simp at r0 i0 r1 i1 r2 i2 r3 i3
    refine no_bloch_eigenvector_of_unequal_bonds 2 (fun j => if j = 0 then ca else cb)
      (fun j => if j = 0 then sa else sb) (fun j hj => ?_) 0 1 (by omega) (by omega)
      (by simpa using hne) (ComplexR.ofR c1) (ComplexR.ofR s1) (by ext <;> simp <;> grind)
      (ComplexR.ofR sgn) (by ext <;> simp <;> grind)
      (ComplexR.ofR sgn * a) (ComplexR.ofR sgn * b) lam ?_ (fun j hj => ?_)
    · match j, hj with
      | 0, _ => simpa using ha
      | 1, _ => simpa using hb
    · have hs0 : ComplexR.ofR sgn ≠ 0 := by
        intro h; have := congrArg ComplexR.re h; simp at this; rw [this] at hs2; grind
      have hc : ∀ z : ComplexR R, z ≠ 0 → ComplexR.ofR sgn * z ≠ 0 := fun z hz h =>
        hz (ComplexR.mul_left_cancel hs0 (h.trans (ComplexR.mul_zero _).symm))
      exact hab.imp (hc a) (hc b)
    · clear h1 ha hb hne hab hs2
      rcases hsgn with hσ | hσ <;> subst hσ <;> match j, hj with
      | 0, _ =>
        constructor <;> ext <;> simp [applyR1, applyR2]
        · clear i0 r1 i1 r2 i2 r3 i3; grind
        · clear r0 r1 i1 r2 i2 r3 i3; grind
        · clear r0 i0 i1 r2 i2 r3 i3; grind
        · clear r0 i0 r1 r2 i2 r3 i3; grind
      | 1, _ =>
        constructor <;> ext <;> simp [applyR1, applyR2]
        · clear r0 i0 r1 i1 i2 r3 i3; grind
        · clear r0 i0 r1 i1 r2 r3 i3; grind
        · clear r0 i0 r1 i1 r2 i2 i3; grind
        · clear r0 i0 r1 i1 r2 i2 r3; grind
  have hI : ∀ z : ComplexR R, z ≠ 0 → ComplexR.I * z ≠ 0 := by
    intro z hz h
    apply hz
    have hr := congrArg ComplexR.re h; have hi := congrArg ComplexR.im h
    simp at hr hi
    ext <;> simp <;> grind
  constructor
  · apply key _ zp (ComplexR.I * zm) (hnz.imp id (hI zm)) <;> ext <;> simp [eq35_vec] <;> grind
  · apply key _ (ComplexR.I * zp) zm (hnz.imp (hI zp) id) <;> ext <;> simp [eq36_vec] <;> grind

/-- **3c. Instance with one positive and one negative bond and matching mean (n = 2).**
    e^{2K} is 8 on the first bond and 1/2 on the second, so the bonds are +3 ln 2 and −ln 2 (as 2K),
    their mean is ln 2, and e^{2K} of the mean is 2: 8 · (1/2) = 2².
    (1) The trace is 1445/64, not the 85/8 of the mean-bond matrix used in Eq. (34).
    (2) No vector (35) or (36) is an eigenvector, over all of R[i].
    The mean here is the mean of the two bonds of this sample. -/
theorem inhomogeneous_exact_mean_breaks_eq34_and_eq35 {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] :
    let R0_inhom : Mat R 4 :=
      matMul (matMul (R1_4 (5/4) (3/4)) (R2_4 (65/16) (63/16) (5/4) (-3/4))) (R1_4 (5/4) (3/4))
    let R0_mean : Mat R 4 :=
      matMul (matMul (R1_4 (5/4) (3/4)) (R2_4 (5/4) (3/4) (5/4) (3/4))) (R1_4 (5/4) (3/4))
    ((65:R)/16 * (65/16) - 63/16 * (63/16) = 1 ∧
     (5:R)/4 * (5/4) - (-3/4) * (-3/4) = 1 ∧
     ((65:R)/16 + 63/16) * (5/4 + (-3/4)) = (5/4 + 3/4) * (5/4 + 3/4)) ∧
    matTrace R0_inhom ≠ matTrace R0_mean ∧
    (∀ sgn : R, (sgn = 1 ∨ sgn = -1) → ∀ zp zm lam : ComplexR R, (zp ≠ 0 ∨ zm ≠ 0) →
      matMulVec R0_inhom (eq35_vec sgn zp zm) ≠ smulVec lam (eq35_vec sgn zp zm) ∧
      matMulVec R0_inhom (eq36_vec sgn zp zm) ≠ smulVec lam (eq36_vec sgn zp zm)) := by
  have h01 : (0 : R) < 1 := zero_lt_one
  intro R0_inhom R0_mean
  refine ⟨⟨by grind, by grind, by grind⟩, ?_, fun sgn hsgn zp zm lam hnz => ?_⟩
  · intro h
    have hre := congrArg ComplexR.re h
    simp [R0_inhom, R0_mean, matTrace, matMul, sumFin, R1_4, R2_4] at hre
    grind
  · exact no_eq35_eq36_eigenvector_n2 (5/4) (3/4) (65/16) (63/16) (5/4) (-3/4)
      (by grind) (by grind) (by grind) (Or.inl (by grind)) sgn hsgn zp zm lam hnz

/-! ============================================================================
    4. EQ. (34) AT COMPLEX TEMPERATURE, P. 26–28: NON-REAL cosh γ
    ============================================================================ -/

/-- **4. At e^{2K} = 2 + 2i no mode of Eq. (34) has a real γ (J1 = J2).**
    c2 = cosh 2K, s2 = sinh 2K, c1 = cosh 2K*, s1 = sinh 2K*. The theorem checks c² − s² = 1 for
    both pairs, the duality of Eq. (25) (s1 s2 = 1, c1 s2 = c2), and that the right side of
    Eq. (34) has imaginary part 297/520 for every cos ω in R. A real γ would make it real.
    γ is the quantity γ_2j that p. 28 calls the energy eigenvalue and declares real. -/
theorem complex_temp_nonreal_cosh_gamma {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] :
    let c2 : ComplexR R := ⟨9/8, 7/8⟩
    let s2 : ComplexR R := ⟨7/8, 9/8⟩
    let c1 : ComplexR R := ⟨63/65, -16/65⟩
    let s1 : ComplexR R := ⟨28/65, -36/65⟩
    c2 * c2 - s2 * s2 = 1 ∧
    c1 * c1 - s1 * s1 = 1 ∧
    s1 * s2 = 1 ∧
    c1 * s2 = c2 ∧
    (∀ cosw : R, (c1 * c2 - s1 * s2 * ComplexR.ofR cosw).im = 297 / 520 ∧
                 (c1 * c2 - s1 * s2 * ComplexR.ofR cosw).im ≠ 0) := by
  have h01 : (0 : R) < 1 := zero_lt_one
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp <;> grind
  · ext <;> simp <;> grind
  · ext <;> simp <;> grind
  · ext <;> simp <;> grind
  · intro cosw
    simp
    constructor <;> grind

/-! ============================================================================
    5. EQS. (38)–(39), P. 30: A SINGLE EXPONENTIAL CANNOT EQUAL ζ AT A ZERO
    `ζ` is an arbitrary function here. That the Riemann zeta function has zeros on the
    critical line (Hardy's theorem, quoted on p. 36) is used outside Lean.
    ============================================================================ -/

/-- **5a. Eq. (38) is incompatible with any zero on the critical line.**
    If ζ(crit E) = exp(arg E) for all E, and exp z · exp(−z) = 1, then ζ(crit E) is never zero.
    Stated for an arbitrary carrier with 0 ≠ 1 and 0 · x = 0. -/
theorem eq38_contradicts_any_zero
    {C : Type} {zero one : C} {mul : C → C → C} {neg : C → C}
    {exp : C → C} {ζ crit arg : C → C}
    (h01 : zero ≠ one)
    (hmul0 : ∀ x, mul zero x = zero)
    (hexp : ∀ z, mul (exp z) (exp (neg z)) = one)
    (heq38 : ∀ E, ζ (crit E) = exp (arg E)) :
    (∀ E, ζ (crit E) ≠ zero) ∧ ¬ (∃ E, ζ (crit E) = zero) := by
  have hno : ∀ E, ζ (crit E) ≠ zero := by
    intro E hzero
    have h1 := hexp (arg E)
    rw [← heq38 E, hzero, hmul0] at h1
    exact h01 h1
  exact ⟨hno, fun ⟨E, hE⟩ => hno E hE⟩

/-- **5b. The logarithm in Eq. (39) has no value at a zero.**
    If ζ(crit E) = 0, no w satisfies exp w = λ^{1/2} · ζ(crit E). -/
theorem eq39_undefined_at_zero
    {C : Type} {zero one : C} {mul : C → C → C} {neg : C → C}
    {exp : C → C} {ζ crit : C → C} {lamHalf E : C}
    (h01 : zero ≠ one)
    (hmul0_left : ∀ x, mul zero x = zero)
    (hmul0_right : ∀ x, mul x zero = zero)
    (hexp : ∀ z, mul (exp z) (exp (neg z)) = one)
    (hzero : ζ (crit E) = zero) :
    ¬ ∃ w : C, exp w = mul lamHalf (ζ (crit E)) := by
  rintro ⟨w, hw⟩
  rw [hzero, hmul0_right] at hw
  have h1 := hexp w
  rw [hw, hmul0_left] at h1
  exact h01 h1

/-! ============================================================================
    6. EQ. (41), P. 32–33: THE ZEROS ARE NOT ON ONE CIRCLE IN v = tanh K
    P. 33 puts the zeros for K0 = K1 = K on the single circle |v + 1| = √2. The locus of the
    partition function of Eq. (42) is two circles, both belonging to this one ferromagnetic model.
    ============================================================================ -/

/-- **6a. (|v+1|² − 2)(|v−1|² − 2) = |1 − v²|² − |2v|².**
    Since sinh 2K = 2v/(1 − v²) for v = tanh K, the right side vanishes exactly when
    |sinh 2K| = 1, the Fisher locus of the isotropic model. -/
theorem fisher_two_circle_identity {R : Type} [Lean.Grind.Field R] (v : ComplexR R) :
    (ComplexR.normSq (v + 1) - 2) * (ComplexR.normSq (v - 1) - 2) =
      ComplexR.normSq (1 - v * v) - ComplexR.normSq (ComplexR.ofR 2 * v) := by
  simp [ComplexR.normSq]; grind

/-- **6b. The Fisher locus |sinh 2K| = 1 is the union of TWO circles, |v+1| = √2 and |v−1| = √2.**
    Eq. (41) has only the first one. The condition is stated without division as |2v| = |1 − v²|. -/
theorem fisher_locus_iff_two_circles {R : Type} [Lean.Grind.Field R] (v : ComplexR R) :
    ComplexR.normSq (ComplexR.ofR 2 * v) = ComplexR.normSq (1 - v * v) ↔
      ComplexR.normSq (v + 1) = 2 ∨ ComplexR.normSq (v - 1) = 2 := by
  have h := fisher_two_circle_identity v
  constructor
  · intro he; grind
  · rintro (he | he) <;> grind

/-- **6c. A zero of Eq. (42) that is not on the circle of Eq. (41): v = 2 + i.**
    sinh 2K = 2v/(1 − v²) = −4/5 + 3i/5 and cosh 2K = (1 + v²)/(1 − v²) = −6/5 + 2i/5. With
    K1 = K0 = K and cos ω₁ = cos ω' = −4/5 the integrand cosh² 2K − sinh 2K (cos ω₁ + cos ω') of
    Eq. (42) vanishes. The point is on |v − 1| = √2 and not on |v + 1| = √2. -/
theorem eq41_circle_misses_fisher_point :
    let v : ComplexR Rat := ⟨2, 1⟩
    let sh : ComplexR Rat := ⟨-4/5, 3/5⟩
    let ch : ComplexR Rat := ⟨-6/5, 2/5⟩
    sh * (1 - v * v) = ComplexR.ofR 2 * v ∧ ch * (1 - v * v) = 1 + v * v ∧
    ch * ch - sh * ComplexR.ofR (-4/5) - sh * ComplexR.ofR (-4/5) = 0 ∧
    ComplexR.normSq (v - 1) = 2 ∧ ComplexR.normSq (v + 1) ≠ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp <;> grind
  · ext <;> simp <;> grind
  · ext <;> simp <;> grind
  · simp [ComplexR.normSq]; grind
  · simp [ComplexR.normSq]; grind

/-! ============================================================================
    7. EQ. (40), P. 28, 31–32: AVERAGING ln Z IS NOT PUTTING IN THE MEAN BOND
    P. 31–32 says that averaging ln Z over the disorder gives Eq. (40) with the random coupling
    replaced by its mean K0. 7a refutes this for every finite graph and every non-degenerate bond
    distribution that is symmetric about its mean, the Gaussian of p. 16 included. 7b and 7c are exact numbers
    on the 2×2 torus.
    ============================================================================ -/

/-- Boltzmann weight of the spin configuration `s` on a finite graph with edge list `edges`. Edge e
    joins `src e` and `tgt e`, and x e = e^{βJ_e}, so the edge contributes e^{±βJ_e}. -/
def isingWeight {R E : Type} [Lean.Grind.Field R] (src tgt : E → Nat) (edges : List E) (x : E → R)
    (s : Nat → Bool) : R :=
  edges.foldr (fun e acc => (if s (src e) = s (tgt e) then x e else (x e)⁻¹) * acc) 1

/-- Sum over a list of configurations. -/
def sumOver {R α : Type} [Lean.Grind.Field R] (l : List α) (f : α → R) : R :=
  l.foldr (fun s acc => f s + acc) 0

/-- Ising partition function of that graph. `confs` is the list of its spin configurations. -/
def Z_graph {R E : Type} [Lean.Grind.Field R] (src tgt : E → Nat) (edges : List E)
    (confs : List (Nat → Bool)) (x : E → R) : R :=
  sumOver confs (isingWeight src tgt edges x)

/-- Squares of nonzero elements are positive. -/
theorem sq_pos_of_ne_zero {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    {a : R} (ha : a ≠ 0) : 0 < a * a := by
  have h := sq_nonneg a
  have h0 : a * a ≠ 0 := by intro h0; apply ha; grind
  grind

/-- Inverses of positive elements are positive. -/
theorem inv_pos_of_pos {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    {a : R} (ha : 0 < a) : 0 < a⁻¹ := by
  have h : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  by_cases hc : 0 < a⁻¹
  · exact hc
  · have h2 : a * (a⁻¹ * a⁻¹) = a⁻¹ := by grind
    by_cases h0 : a⁻¹ = 0
    · rw [h0] at h; have := zero_lt_one (R := R); grind
    · have := Lean.Grind.OrderedRing.mul_pos ha (sq_pos_of_ne_zero h0)
      grind

/-- Weights are positive. -/
theorem isingWeight_pos {R E : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (src tgt : E → Nat) (edges : List E) (x : E → R) (hx : ∀ e, 0 < x e) (s : Nat → Bool) :
    0 < isingWeight src tgt edges x s := by
  induction edges with
  | nil => exact zero_lt_one
  | cons e l ih =>
    refine Lean.Grind.OrderedRing.mul_pos ?_ ih
    split
    · exact hx e
    · exact inv_pos_of_pos (hx e)

/-- Weights multiply bond by bond. -/
theorem isingWeight_mul {R E : Type} [Lean.Grind.Field R]
    (src tgt : E → Nat) (edges : List E) (x y : E → R) (s : Nat → Bool) :
    isingWeight src tgt edges (fun e => x e * y e) s =
      isingWeight src tgt edges x s * isingWeight src tgt edges y s := by
  induction edges with
  | nil => simp [isingWeight]; grind
  | cons e l ih =>
    simp only [isingWeight, List.foldr_cons] at ih ⊢
    rw [ih]
    split <;> grind

/-- Inverting every bond factor inverts the weight. -/
theorem isingWeight_inv {R E : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (src tgt : E → Nat) (edges : List E) (x : E → R) (hx : ∀ e, 0 < x e) (s : Nat → Bool) :
    isingWeight src tgt edges x s * isingWeight src tgt edges (fun e => (x e)⁻¹) s = 1 := by
  induction edges with
  | nil => simp [isingWeight]; grind
  | cons e l ih =>
    have := hx e
    simp only [isingWeight, List.foldr_cons] at ih ⊢
    split <;> grind

/-- A sum of non-negative terms with one positive term is positive. -/
theorem sumOver_pos {R α : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (l : List α) (f : α → R) (h0 : ∀ s, 0 ≤ f s) (s : α) (hs : s ∈ l) (hpos : 0 < f s) :
    0 < sumOver l f := by
  have hnn : ∀ l : List α, 0 ≤ sumOver l f := by
    intro l
    induction l with
    | nil => simp [sumOver]
    | cons a l ih => have := h0 a; simp only [sumOver, List.foldr_cons] at ih ⊢; grind
  induction l with
  | nil => cases hs
  | cons a l ih =>
    have ha := h0 a
    have hl := hnn l
    simp only [sumOver, List.foldr_cons] at ih hl ⊢
    rcases List.mem_cons.mp hs with h | h
    · subst h; grind
    · have := ih h; grind

/-- `sumOver` is linear. -/
theorem sumOver_linear {R α : Type} [Lean.Grind.Field R] (l : List α) (f g h : α → R) (p q r : R) :
    sumOver l (fun s => p * f s + q * g s + r * h s) =
      p * sumOver l f + q * sumOver l g + r * sumOver l h := by
  induction l with
  | nil => simp [sumOver]; grind
  | cons a l ih => simp only [sumOver, List.foldr_cons] at ih ⊢; rw [ih]; grind

/-- **7a. E[ln Z] > ln Z(mean bond) on every finite graph.**
    Bond e has mean factor x e = e^{βJ0} and a sample has x e · r e = e^{β(J0 + δ_e)}. The mirror
    sample x e · (r e)⁻¹ = e^{β(J0 − δ_e)} is equally likely when the distribution is symmetric about
    its mean. The theorem says Z(J0 + δ) · Z(J0 − δ) > Z(J0)² for every real temperature and every δ
    whose energy is not the same for all configurations (`hne`). For independent Gaussian bonds that
    is almost every δ, as soon as one random edge joins two different sites. Taking logarithms and
    averaging over the pairs gives E[ln Z] > ln Z(J0); this last step is ordinary mathematics outside
    Lean. The edges of any m × n torus are allowed, with any fixed J1 (put r e = 1 on those edges). -/
theorem disorder_avg_gt_mean_bond {R E : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (src tgt : E → Nat) (edges : List E) (confs : List (Nat → Bool))
    (x r : E → R) (hx : ∀ e, 0 < x e) (hr : ∀ e, 0 < r e)
    (s₁ s₂ : Nat → Bool) (h₁ : s₁ ∈ confs) (h₂ : s₂ ∈ confs)
    (hne : isingWeight src tgt edges r s₁ ≠ isingWeight src tgt edges r s₂) :
    Z_graph src tgt edges confs (fun e => x e * r e) *
      Z_graph src tgt edges confs (fun e => x e * (r e)⁻¹) >
      Z_graph src tgt edges confs x * Z_graph src tgt edges confs x := by
  let w := isingWeight src tgt edges x
  let a := isingWeight src tgt edges r
  let b := isingWeight src tgt edges (fun e => (r e)⁻¹)
  have hw : ∀ s, 0 < w s := isingWeight_pos src tgt edges x hx
  have ha : ∀ s, 0 < a s := isingWeight_pos src tgt edges r hr
  have hb : ∀ s, 0 < b s := isingWeight_pos src tgt edges _ (fun e => inv_pos_of_pos (hr e))
  have hab : ∀ s, a s * b s = 1 := isingWeight_inv src tgt edges r hr
  have hA : Z_graph src tgt edges confs (fun e => x e * r e) = sumOver confs (fun s => w s * a s) := by
    simp only [Z_graph]; congr 1; funext s; exact isingWeight_mul src tgt edges x r s
  have hB : Z_graph src tgt edges confs (fun e => x e * (r e)⁻¹) = sumOver confs (fun s => w s * b s) := by
    simp only [Z_graph]; congr 1; funext s; exact isingWeight_mul src tgt edges x (fun e => (r e)⁻¹) s
  have hW : Z_graph src tgt edges confs x = sumOver confs w := rfl
  rw [hA, hB, hW]
  have pA : 0 < sumOver confs (fun s => w s * a s) :=
    sumOver_pos confs _ (fun s => by have := Lean.Grind.OrderedRing.mul_pos (hw s) (ha s); grind) s₁ h₁
      (Lean.Grind.OrderedRing.mul_pos (hw s₁) (ha s₁))
  have pW : 0 < sumOver confs w := sumOver_pos confs _ (fun s => by have := hw s; grind) s₁ h₁ (hw s₁)
  generalize hAe : sumOver confs (fun s => w s * a s) = A at pA
  generalize hBe : sumOver confs (fun s => w s * b s) = B
  generalize hWe : sumOver confs w = W at pW
  -- each term is w b (W a − A)²
  have hterm : ∀ s, W * W * (w s * a s) + A * A * (w s * b s) + (-(2 * A * W)) * w s =
      (w s * b s) * ((W * a s - A) * (W * a s - A)) := by
    intro s; have := hab s; grind
  have hwb : ∀ s, 0 < w s * b s := fun s => Lean.Grind.OrderedRing.mul_pos (hw s) (hb s)
  have hnn : ∀ s, 0 ≤ W * W * (w s * a s) + A * A * (w s * b s) + (-(2 * A * W)) * w s := by
    intro s; rw [hterm s]
    exact Lean.Grind.OrderedRing.mul_nonneg (by have := hwb s; grind) (sq_nonneg _)
  have hstrict : ∀ s, W * a s ≠ A →
      0 < W * W * (w s * a s) + A * A * (w s * b s) + (-(2 * A * W)) * w s := by
    intro s hs; rw [hterm s]
    exact Lean.Grind.OrderedRing.mul_pos (hwb s) (sq_pos_of_ne_zero (by grind))
  have hsum : 0 < sumOver confs
      (fun s => W * W * (w s * a s) + A * A * (w s * b s) + (-(2 * A * W)) * w s) := by
    by_cases h : W * a s₁ = A
    · refine sumOver_pos confs _ hnn s₂ h₂ (hstrict s₂ ?_)
      intro h'; apply hne; show a s₁ = a s₂; grind
    · exact sumOver_pos confs _ hnn s₁ h₁ (hstrict s₁ h)
  rw [sumOver_linear, hAe, hBe, hWe] at hsum
  -- A (A B − W²) > 0 and A > 0
  by_cases hc : A * B > W * W
  · exact hc
  · have := Lean.Grind.OrderedRing.mul_nonneg (a := A) (b := W * W - A * B) (by grind) (by grind)
    grind

/-- ±1 spin encoded by a Boolean. -/
def spinVal (b : Bool) : Int := if b then 1 else -1

/-- Exact natural-number power of a rational number (unfolds cleanly under simp). -/
def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => ratPow x n * x

/-- Exact integer-power of a nonzero rational x^e (for e : Int). -/
def ratZPow (x : Rat) (e : Int) : Rat :=
  if 0 ≤ e then ratPow x e.toNat else (ratPow x (-e).toNat)⁻¹

/-- Energy E(σ) of the 2×2 periodic Ising lattice from Eq. (18) (p. 16), both parallel edges counted:
      H = - ∑_{i=0..1} ∑_{j=0..1} [ J1 s_{i,j} s_{i+1,j} + J2_j s_{i,j} s_{i,j+1} ]
    with spins s00, s01, s10, s11 ∈ {-1, +1}. -/
def energy_2x2 (J1 J2a J2b : Int) (b00 b01 b10 b11 : Bool) : Int :=
  let s00 := spinVal b00
  let s01 := spinVal b01
  let s10 := spinVal b10
  let s11 := spinVal b11
  0 - (J1 * (s00 * s10 + s10 * s00 + s01 * s11 + s11 * s01) +
       J2a * (s00 * s01 + s10 * s11) +
       J2b * (s01 * s00 + s11 * s10))

/-- 2×2 periodic Ising partition function summed over all 16 configurations, x = e^{−β}. -/
def Z_2x2 (J1 J2a J2b : Int) (x : Rat) : Rat :=
  let bools : List Bool := [false, true]
  bools.foldl (fun acc0 b00 =>
    bools.foldl (fun acc1 b01 =>
      bools.foldl (fun acc2 b10 =>
        bools.foldl (fun acc3 b11 =>
          acc3 + ratZPow x (energy_2x2 J1 J2a J2b b00 b01 b10 b11)
        ) acc2
      ) acc1
    ) acc0
  ) 0

/-- Values of Z_2x2 at x = 1/2 (β = ln 2). -/
theorem Z_2x2_values_half :
    Z_2x2 1 2 2 (1/2) = 16859393 / 2048 ∧
    Z_2x2 1 0 0 (1/2) = 289 / 4 ∧
    Z_2x2 1 1 1 (1/2) = 67073 / 128 ∧
    Z_2x2 1 3 3 (1/2) = 4312006913 / 32768 ∧
    Z_2x2 1 (-1) (-1) (1/2) = 67073 / 128 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [Z_2x2, energy_2x2, spinVal, ratZPow, ratPow]; grind

/-- **7b. The 2×2 torus at β = ln 2 with J2 ∈ {2, 0}, probability 1/2 each (mean 1).**
    Z(1,2) Z(1,0) > Z(1,1)², that is E[ln Z] > ln Z(1,1). Both horizontal bonds of a sample are equal. -/
theorem disorder_avg_ne_mean_bond_2x2 :
    Z_2x2 1 2 2 (1/2) * Z_2x2 1 0 0 (1/2) ≠ Z_2x2 1 1 1 (1/2) * Z_2x2 1 1 1 (1/2) ∧
    Z_2x2 1 2 2 (1/2) * Z_2x2 1 0 0 (1/2) > Z_2x2 1 1 1 (1/2) * Z_2x2 1 1 1 (1/2) := by
  obtain ⟨h2, h0, h1, _, _⟩ := Z_2x2_values_half
  rw [h2, h0, h1]
  constructor <;> grind

/-- **7c. The same for J2 ∈ {3, −1} (mean 1)**, one ferromagnetic and one antiferromagnetic sample.
    By symmetry Z(1,−1) = Z(1,1), and the inequality reduces to Z(1,3) > Z(1,1). -/
theorem disorder_avg_ne_mean_bond_2x2_mixed_sign :
    Z_2x2 1 3 3 (1/2) * Z_2x2 1 (-1) (-1) (1/2) ≠ Z_2x2 1 1 1 (1/2) * Z_2x2 1 1 1 (1/2) ∧
    Z_2x2 1 3 3 (1/2) * Z_2x2 1 (-1) (-1) (1/2) > Z_2x2 1 1 1 (1/2) * Z_2x2 1 1 1 (1/2) := by
  obtain ⟨_, _, h1, h3, hm1⟩ := Z_2x2_values_half
  rw [h3, hm1, h1]
  constructor <;> grind

/-! ============================================================================
    8. P. 33: ZEROS FOR K1 ≠ K0 ARE NOT ON A CIRCLE
    P. 33 claims that for K1 ≠ K0 the zeros lie on a circle in X = e^{−K1−K0}, or in
    v = (1 − X)/(1 + X). Here K1 = 2K, K0 = K, w = e^{−K}, u = w², X = w³.
    8c–8d use zeros of the integrand of Eq. (42), which is the model p. 34 assigns to every replica.
    8e–8h use a 16-configuration lattice whose partition function is a product of two such factors.
    ============================================================================ -/

/-- **8a.** No circle `(x - x0)² + (y - y0)² = r2` contains 3 distinct points on the real axis. -/
theorem no_circle_contains_three_distinct_reals
    {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (x0 y0 r2 t1 t2 t3 : R) (h12 : t1 ≠ t2) (h23 : t2 ≠ t3) (h13 : t1 ≠ t3)
    (e1 : (t1 - x0) * (t1 - x0) + y0 * y0 = r2)
    (e2 : (t2 - x0) * (t2 - x0) + y0 * y0 = r2)
    (e3 : (t3 - x0) * (t3 - x0) + y0 * y0 = r2) : False := by
  grind

/-- **8b.** No circle contains 3 distinct collinear points `(px + t_k*dx, py + t_k*dy)` with `(dx, dy) ≠ (0, 0)`. -/
theorem no_circle_contains_three_collinear
    {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (x0 y0 r2 px py dx dy t1 t2 t3 : R)
    (hd : dx * dx + dy * dy ≠ 0)
    (h12 : t1 ≠ t2) (h23 : t2 ≠ t3) (h13 : t1 ≠ t3)
    (e1 : (px + t1 * dx - x0) * (px + t1 * dx - x0) + (py + t1 * dy - y0) * (py + t1 * dy - y0) = r2)
    (e2 : (px + t2 * dx - x0) * (px + t2 * dx - x0) + (py + t2 * dy - y0) * (py + t2 * dy - y0) = r2)
    (e3 : (px + t3 * dx - x0) * (px + t3 * dx - x0) + (py + t3 * dy - y0) * (py + t3 * dy - y0) = r2) :
    False := by
  grind

/-- w = e^{−K} makes the integrand of Eq. (42) vanish at K1 = 2K, K0 = K for some cosines
    c1, c2 ∈ [−1, 1]: cosh 4K cosh 2K − sinh 4K c1 − sinh 2K c2 = 0. -/
def onsagerAnisoZero (w : QComplex) (c1 c2 : Rat) : Prop :=
  let u := w * w
  let uInv := QComplex.inv u
  let u2 := u * u
  let u2Inv := QComplex.inv u2
  let ch2 := QComplex.ofRat (1/2) * (u + uInv)
  let sh2 := QComplex.ofRat (1/2) * (uInv - u)
  let ch4 := QComplex.ofRat (1/2) * (u2 + u2Inv)
  let sh4 := QComplex.ofRat (1/2) * (u2Inv - u2)
  w ≠ 0 ∧ (-1 ≤ c1 ∧ c1 ≤ 1) ∧ (-1 ≤ c2 ∧ c2 ≤ 1) ∧
  ch4 * ch2 - sh4 * QComplex.ofRat c1 - sh2 * QComplex.ofRat c2 = 0

/-- **8c. Four zeros of the integrand of Eq. (42) whose images are not on a circle.**
    w1 = (3/5)(1+i), w2 = (2/3)(1+i), w3 = (3/4)(1+i), w4 = (3/4)(1−i), all with c1 = 0 and
    rational c2 ∈ [−1, 1]. Three images are collinear in the X plane, and the four images in the
    v plane are not on a common circle. Parts (3) and (4) hold over every ordered field. -/
theorem anisotropic_onsager_zeros_not_on_any_circle :
    let w1 : QComplex := ⟨3/5, 3/5⟩
    let w2 : QComplex := ⟨2/3, 2/3⟩
    let w3 : QComplex := ⟨3/4, 3/4⟩
    let w4 : QComplex := ⟨3/4, -3/4⟩
    let c2_1 : Rat := -149175901 / 384345000
    let c2_2 : Rat := -181169 / 1503360
    let c2_3 : Rat := 181169 / 1503360
    let x1 := w1 ^ 3; let x2 := w2 ^ 3; let x3 := w3 ^ 3; let x4 := w4 ^ 3
    let v1 := (1 - x1) / (1 + x1)
    let v2 := (1 - x2) / (1 + x2)
    let v3 := (1 - x3) / (1 + x3)
    let v4 := (1 - x4) / (1 + x4)
    -- (1) All four points satisfy the zero condition with c1, c2 ∈ [-1, 1]:
    (onsagerAnisoZero w1 0 c2_1 ∧
     onsagerAnisoZero w2 0 c2_2 ∧
     onsagerAnisoZero w3 0 c2_3 ∧
     onsagerAnisoZero w4 0 c2_3) ∧
    -- (2) Coordinates in the X plane and the v plane:
    (x1 = ⟨-54/125, 54/125⟩ ∧ x2 = ⟨-16/27, 16/27⟩ ∧ x3 = ⟨-27/32, 27/32⟩ ∧ x4 = ⟨-27/32, -27/32⟩ ∧
     v1 = ⟨9793/7957, -13500/7957⟩ ∧ v2 = ⟨217/377, -864/377⟩ ∧
     v3 = ⟨-217/377, -864/377⟩ ∧ v4 = ⟨-217/377, 864/377⟩) ∧
    -- (3) No circle contains x1, x2, x3:
    (∀ (R : Type) [Lean.Grind.Field R] [LE R] [LT R]
       [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R],
       ¬ ∃ x0 y0 r2 : R,
         ((-(54:R)) * (125:R)⁻¹ - x0) * ((-(54:R)) * (125:R)⁻¹ - x0) + ((54:R) * (125:R)⁻¹ - y0) * ((54:R) * (125:R)⁻¹ - y0) = r2 ∧
         ((-(16:R)) * (27:R)⁻¹ - x0) * ((-(16:R)) * (27:R)⁻¹ - x0) + ((16:R) * (27:R)⁻¹ - y0) * ((16:R) * (27:R)⁻¹ - y0) = r2 ∧
         ((-(27:R)) * (32:R)⁻¹ - x0) * ((-(27:R)) * (32:R)⁻¹ - x0) + ((27:R) * (32:R)⁻¹ - y0) * ((27:R) * (32:R)⁻¹ - y0) = r2) ∧
    -- (4) No circle contains v1, v2, v3, v4:
    (∀ (R : Type) [Lean.Grind.Field R] [LE R] [LT R]
       [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R],
       ¬ ∃ x0 y0 r2 : R,
         ((9793:R) * (7957:R)⁻¹ - x0) * ((9793:R) * (7957:R)⁻¹ - x0) + ((-(13500:R)) * (7957:R)⁻¹ - y0) * ((-(13500:R)) * (7957:R)⁻¹ - y0) = r2 ∧
         ((217:R) * (377:R)⁻¹ - x0) * ((217:R) * (377:R)⁻¹ - x0) + ((-(864:R)) * (377:R)⁻¹ - y0) * ((-(864:R)) * (377:R)⁻¹ - y0) = r2 ∧
         ((-(217:R)) * (377:R)⁻¹ - x0) * ((-(217:R)) * (377:R)⁻¹ - x0) + ((-(864:R)) * (377:R)⁻¹ - y0) * ((-(864:R)) * (377:R)⁻¹ - y0) = r2 ∧
         ((-(217:R)) * (377:R)⁻¹ - x0) * ((-(217:R)) * (377:R)⁻¹ - x0) + ((864:R) * (377:R)⁻¹ - y0) * ((864:R) * (377:R)⁻¹ - y0) = r2) := by
  intro w1 w2 w3 w4 c2_1 c2_2 c2_3 x1 x2 x3 x4 v1 v2 v3 v4
  have hx1 : x1 = ⟨-54/125, 54/125⟩ := by ext <;> simp [x1, w1] <;> grind
  have hx2 : x2 = ⟨-16/27, 16/27⟩ := by ext <;> simp [x2, w2] <;> grind
  have hx3 : x3 = ⟨-27/32, 27/32⟩ := by ext <;> simp [x3, w3] <;> grind
  have hx4 : x4 = ⟨-27/32, -27/32⟩ := by ext <;> simp [x4, w4] <;> grind
  have hv1 : v1 = ⟨9793/7957, -13500/7957⟩ := by
    have hdef : v1 = (1 - x1) / (1 + x1) := rfl
    rw [hdef, hx1]; ext <;> simp [QComplex.normSq] <;> grind
  have hv2 : v2 = ⟨217/377, -864/377⟩ := by
    have hdef : v2 = (1 - x2) / (1 + x2) := rfl
    rw [hdef, hx2]; ext <;> simp [QComplex.normSq] <;> grind
  have hv3 : v3 = ⟨-217/377, -864/377⟩ := by
    have hdef : v3 = (1 - x3) / (1 + x3) := rfl
    rw [hdef, hx3]; ext <;> simp [QComplex.normSq] <;> grind
  have hv4 : v4 = ⟨-217/377, 864/377⟩ := by
    have hdef : v4 = (1 - x4) / (1 + x4) := rfl
    rw [hdef, hx4]; ext <;> simp [QComplex.normSq] <;> grind
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨hx1, hx2, hx3, hx4, hv1, hv2, hv3, hv4⟩, ?_, ?_⟩
  · refine ⟨by intro h; have := congrArg QComplex.re h; simp [w1] at this; grind,
            ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ?_⟩
    ext <;> simp [w1, c2_1, QComplex.normSq] <;> grind
  · refine ⟨by intro h; have := congrArg QComplex.re h; simp [w2] at this; grind,
            ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ?_⟩
    ext <;> simp [w2, c2_2, QComplex.normSq] <;> grind
  · refine ⟨by intro h; have := congrArg QComplex.re h; simp [w3] at this; grind,
            ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ?_⟩
    ext <;> simp [w3, c2_3, QComplex.normSq] <;> grind
  · refine ⟨by intro h; have := congrArg QComplex.re h; simp [w4] at this; grind,
            ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ?_⟩
    ext <;> simp [w4, c2_3, QComplex.normSq] <;> grind
  · intro R _ _ _ _ _ _
    have h01 : (0 : R) < 1 := zero_lt_one
    rintro ⟨x0, y0, r2, e1, e2, e3⟩
    -- Directly apply no_circle_contains_three_collinear along direction (-1, 1).
    let t1 : R := (54 : R) * (125 : R)⁻¹
    let t2 : R := (16 : R) * (27 : R)⁻¹
    let t3 : R := (27 : R) * (32 : R)⁻¹
    have h12 : t1 ≠ t2 := by simp [t1, t2]; grind
    have h23 : t2 ≠ t3 := by simp [t2, t3]; grind
    have h13 : t1 ≠ t3 := by simp [t1, t3]; grind
    have hd  : (-1 : R) * (-1) + 1 * 1 ≠ 0 := by grind
    apply no_circle_contains_three_collinear x0 y0 r2 0 0 (-1) 1 t1 t2 t3 hd h12 h23 h13
    · simp only [t1]; grind
    · simp only [t2]; grind
    · simp only [t3]; grind
  · intro R _ _ _ _ _ _
    have h01 : (0 : R) < 1 := zero_lt_one
    rintro ⟨x0, y0, r2, e1, e2, e3, e4⟩
    let a : R := (217 : R) * (377 : R)⁻¹
    let b : R := (864 : R) * (377 : R)⁻¹
    let c : R := (9793 : R) * (7957 : R)⁻¹
    let d : R := (13500 : R) * (7957 : R)⁻¹
    have ha : a ≠ 0 := by simp [a]; grind
    have hb : b ≠ 0 := by simp [b]; grind
    -- e2 vs e3: (a - x0)² = (-a - x0)²  => 4 a x0 = 0 => x0 = 0
    have hx0 : x0 = 0 := by
      have hdiff : (a - x0) * (a - x0) = (-a - x0) * (-a - x0) := by
        clear e1 e4; simp only [a]; grind
      grind
    -- e3 vs e4: (-b - y0)² = (b - y0)²  => 4 b y0 = 0 => y0 = 0
    have hy0 : y0 = 0 := by
      have hdiff : (-b - y0) * (-b - y0) = (b - y0) * (b - y0) := by
        clear e1 e2; simp only [b]; grind
      grind
    -- Substitute x0 = 0, y0 = 0 into e1 and e2:
    have hr1 : c * c + d * d = r2 := by clear e2 e3 e4; simp only [c, d]; rw [hx0, hy0] at e1; grind
    have hr2 : a * a + b * b = r2 := by clear e1 e3 e4; simp only [a, b]; rw [hx0, hy0] at e2; grind
    have heq : c * c + d * d = a * a + b * b := by rw [hr1, hr2]
    -- Clear denominators 7957² and 377²:
    -- (9793² + 13500²) * 377² = 278152849 * 142129 = 39533586275521
    -- (217² + 864²) * 7957²  = 793585 * 63313849   = 50244920858665 ≠ 39533586275521
    have hclear : ((9793 : R) * 9793 + 13500 * 13500) * (377 * 377) =
                  ((217 : R) * 217 + 864 * 864) * (7957 * 7957) := by
      simp only [a, b, c, d] at heq
      have h7957 : (7957 : R) ≠ 0 := by grind
      have h377  : (377 : R) ≠ 0 := by grind
      grind
    grind

/-- **8d. The images of the same four zeros are on no circle and no straight line**, in either plane.
    A |z|² + B Re z + C Im z + D = 0 with (A, B, C) ≠ 0 covers both. The points are x1, …, x4 and
    v1, …, v4 of 8c. -/
theorem anisotropic_onsager_zeros_not_on_any_circle_or_line {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] (A B C D : R) :
    (A * ((54/125) * (54/125) + (54/125) * (54/125)) + B * (-54/125) + C * (54/125) + D = 0 →
     A * ((16/27) * (16/27) + (16/27) * (16/27)) + B * (-16/27) + C * (16/27) + D = 0 →
     A * ((27/32) * (27/32) + (27/32) * (27/32)) + B * (-27/32) + C * (27/32) + D = 0 →
     A * ((27/32) * (27/32) + (27/32) * (27/32)) + B * (-27/32) + C * (-27/32) + D = 0 →
     A = 0 ∧ B = 0 ∧ C = 0) ∧
    (A * ((9793/7957) * (9793/7957) + (13500/7957) * (13500/7957)) + B * (9793/7957) + C * (-13500/7957) + D = 0 →
     A * ((217/377) * (217/377) + (864/377) * (864/377)) + B * (217/377) + C * (-864/377) + D = 0 →
     A * ((217/377) * (217/377) + (864/377) * (864/377)) + B * (-217/377) + C * (-864/377) + D = 0 →
     A * ((217/377) * (217/377) + (864/377) * (864/377)) + B * (-217/377) + C * (864/377) + D = 0 →
     A = 0 ∧ B = 0 ∧ C = 0) := by
  have h01 : (0 : R) < 1 := zero_lt_one
  constructor
  · intro e1 e2 e3 e4
    have hC : C = 0 := by clear e1 e2; grind
    subst hC
    clear e4
    have hA : A = 0 := by grind
    subst hA
    have hB : B = 0 := by grind
    exact ⟨rfl, hB, rfl⟩
  · intro e1 e2 e3 e4
    have hC : C = 0 := by clear e1 e2; grind
    have hB : B = 0 := by clear e1 e4; grind
    subst hC hB
    have hA : A = 0 := by clear e3 e4; grind
    exact ⟨hA, rfl, rfl⟩

/-- Exponent of w in w¹² e^{−βE} for the 2-column × 2-row lattice with Brascamp–Kunz boundary:
    periodic along each row (both parallel edges counted, coupling 2K), a row of fixed + spins above
    row 0 and a row of fixed +− spins below row 1 (vertical coupling K). -/
def bkExponent (b00 b01 b10 b11 : Bool) : Int :=
  let s00 := spinVal b00
  let s01 := spinVal b01
  let s10 := spinVal b10
  let s11 := spinVal b11
  let hx := s00 * s01 + s01 * s00 + s10 * s11 + s11 * s10
  let hy := (s00 * s10 + s01 * s11) + (s00 + s01) + (s10 - s11)
  12 - (2 * hx + hy)

/-- w¹² Z of that lattice, summed over its 16 configurations, w = e^{−K}. -/
def P_bk {R : Type} [Lean.Grind.Field R] (w : ComplexR R) : ComplexR R :=
  let bools : List Bool := [false, true]
  bools.foldl (fun acc0 b00 =>
    bools.foldl (fun acc1 b01 =>
      bools.foldl (fun acc2 b10 =>
        bools.foldl (fun acc3 b11 =>
          acc3 + w ^ (bkExponent b00 b01 b10 b11).toNat
        ) acc2
      ) acc1
    ) acc0
  ) 0

/-- The shift by 12 makes every exponent non-negative, so `toNat` loses nothing. -/
theorem bk_exponent_nonneg : ∀ b00 b01 b10 b11, 0 ≤ bkExponent b00 b01 b10 b11 := by decide

/-- 4u³ times the integrand of Eq. (42) at K1 = 2K, K0 = K, u = e^{−2K}, cosines a and b
    (see `onsagerF_eq_integrand`). -/
def onsagerF {R : Type} [Lean.Grind.Field R] (u : ComplexR R) (a b : R) : ComplexR R :=
  (1 + u ^ 4) * (1 + u ^ 2) - ComplexR.ofR (2 * a) * u * (1 - u ^ 4)
    - ComplexR.ofR (2 * b) * u ^ 2 * (1 - u ^ 2)

/-- **8e. `onsagerF` is 4u³ times the integrand of Eq. (42).** z stands for u⁻¹, so (u² + z²)/2 and
    (z² − u²)/2 are cosh 4K and sinh 4K, and (u + z)/2 and (z − u)/2 are cosh 2K and sinh 2K. -/
theorem onsagerF_eq_integrand {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (u z : ComplexR R) (h : u * z = 1) (a b : R) :
    ComplexR.ofR 4 * u ^ 3 *
      (ComplexR.ofR 2⁻¹ * (u ^ 2 + z ^ 2) * (ComplexR.ofR 2⁻¹ * (u + z))
        - ComplexR.ofR 2⁻¹ * (z ^ 2 - u ^ 2) * ComplexR.ofR a
        - ComplexR.ofR 2⁻¹ * (z - u) * ComplexR.ofR b) = onsagerF u a b := by
  have h01 : (0 : R) < 1 := zero_lt_one
  -- u³z = u², u³z² = u, u³z³ = 1; the rest is linear in these products
  have e1 : u ^ 3 * z = u ^ 2 := by
    have : u ^ 3 * z = u ^ 2 * (u * z) := by ext <;> simp <;> grind
    rw [this, h, ComplexR.mul_one]
  have e2 : u ^ 3 * z ^ 2 = u := by
    have : u ^ 3 * z ^ 2 = u * ((u * z) * (u * z)) := by ext <;> simp <;> grind
    rw [this, h, ComplexR.mul_one, ComplexR.mul_one]
  have e3 : u ^ 3 * z ^ 2 * z = 1 := by rw [e2, h]
  have hu : u ^ 4 * (1 + u ^ 2) = u ^ 3 * u ^ 2 * u + u ^ 2 * u ^ 2 := by ext <;> simp <;> grind
  have hu5 : u * u ^ 4 = u ^ 3 * u ^ 2 := by ext <;> simp <;> grind
  have hu2 : u * u = u ^ 2 := by ext <;> simp <;> grind
  have hexp : ComplexR.ofR 4 * u ^ 3 *
      (ComplexR.ofR 2⁻¹ * (u ^ 2 + z ^ 2) * (ComplexR.ofR 2⁻¹ * (u + z))
        - ComplexR.ofR 2⁻¹ * (z ^ 2 - u ^ 2) * ComplexR.ofR a
        - ComplexR.ofR 2⁻¹ * (z - u) * ComplexR.ofR b) =
      (u ^ 3 * u ^ 2 * u + u ^ 3 * z * u ^ 2 + u ^ 3 * z ^ 2 * u + u ^ 3 * z ^ 2 * z)
        - ComplexR.ofR (2 * a) * (u ^ 3 * z ^ 2 - u ^ 3 * u ^ 2)
        - ComplexR.ofR (2 * b) * (u ^ 3 * z - u ^ 3 * u) := by
    generalize u ^ 3 = c, u ^ 2 = d, z ^ 2 = f
    ext <;> simp <;> grind
  have hu3 : u ^ 3 * u = u ^ 2 * u ^ 2 := by ext <;> simp <;> grind
  rw [hexp, e1, e2, h, hu2, hu3, ← hu5]
  have hF : onsagerF u a b = 1 + u ^ 2 + u ^ 4 * (1 + u ^ 2) - ComplexR.ofR (2 * a) * (u - u * u ^ 4)
      - ComplexR.ofR (2 * b) * (u ^ 2 - u ^ 2 * u ^ 2) := by
    simp only [onsagerF]
    generalize u ^ 4 = c, u ^ 2 = d
    ext <;> simp <;> grind
  rw [hF, hu, ← hu5]
  generalize u ^ 4 = c, u ^ 2 = d
  ext <;> simp <;> grind

theorem ComplexR.pow_four_mul {R : Type} [Lean.Grind.Field R] (w : ComplexR R) (k : Nat) :
    w ^ (4 * k) = (w ^ 4) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega, ComplexR.pow_succ (w ^ 4), ← ih]
    simp only [ComplexR.pow_succ, ComplexR.pow_zero, ComplexR.one_mul, ComplexR.mul_assoc]

/-- Every exponent is a multiple of 4. -/
theorem bk_exponent_four : ∀ b00 b01 b10 b11,
    (bkExponent b00 b01 b10 b11).toNat = 4 * (bkExponent b00 b01 b10 b11 / 4).toNat := by decide

/-- **8f. Exact polynomial of the 16-configuration lattice**, in t = w⁴ = e^{−4K}. -/
theorem bk_poly {R : Type} [Lean.Grind.Field R] (w : ComplexR R) :
    P_bk w = ((w ^ 4) ^ 3 + ComplexR.ofR 2 * (w ^ 4) ^ 2 + 1) *
             ((w ^ 4) ^ 3 + ComplexR.ofR 2 * w ^ 4 + 1) := by
  simp only [P_bk, bk_exponent_four, ComplexR.pow_four_mul]
  generalize w ^ 4 = t
  ext <;> simp [bkExponent, spinVal] <;> grind

/-- **8g. The partition function is the product of the integrand factors of Eq. (42)** at cosines
    (0, 1/2) and (0, −1/2). For this lattice, factor zeros are therefore partition-function zeros. -/
theorem bk_poly_eq_onsager_factors {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] (w : ComplexR R) :
    P_bk w = onsagerF (w ^ 2) 0 2⁻¹ * onsagerF (w ^ 2) 0 (-2⁻¹) := by
  have h01 : (0 : R) < 1 := zero_lt_one
  have h4 : w ^ 4 = w ^ 2 * w ^ 2 := by ext <;> simp <;> grind
  rw [bk_poly, h4]
  generalize w ^ 2 = u
  ext <;> simp [onsagerF] <;> grind

/-- **8h. The zeros of this partition function are not all on one circle or line in the X = w³ plane.**
    Hypotheses: t1 and t2 are roots of the two cubic factors of 8f, written as −4r⁴. Over ℝ they
    exist: t³ + 2t² + 1 changes sign on (−3, −2) and t³ + 2t + 1 on (−1, 0) (intermediate
    value theorem, outside Lean). v = (1 − X)/(1 + X) is a Möbius map, so the
    conclusion carries over to the v plane. -/
theorem bk_zeros_not_on_any_circle_or_line
    {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (r1 r2 t1 t2 : R) (ht1 : t1 = -4 * r1 ^ 4) (ht2 : t2 = -4 * r2 ^ 4)
    (h1 : t1 ^ 3 + 2 * t1 ^ 2 + 1 = 0) (h2 : t2 ^ 3 + 2 * t2 + 1 = 0) :
    ¬ ∃ (A B C D : R), (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      ∀ w : ComplexR R, P_bk w = 0 →
        A * ComplexR.normSq (w ^ 3) + B * (w ^ 3).re + C * (w ^ 3).im + D = 0 := by
  have h01 : (0 : R) < 1 := zero_lt_one
  rintro ⟨A, B, C, D, hnt, hall⟩
  have root1 : ∀ w : ComplexR R, w ^ 4 = ComplexR.ofR t1 → P_bk w = 0 := by
    intro w hw
    rw [bk_poly, hw]
    have : (ComplexR.ofR t1) ^ 3 + ComplexR.ofR 2 * (ComplexR.ofR t1) ^ 2 + 1 = 0 := by
      ext <;> simp <;> grind
    rw [this, ComplexR.zero_mul]
  have root2 : ∀ w : ComplexR R, w ^ 4 = ComplexR.ofR t2 → P_bk w = 0 := by
    intro w hw
    rw [bk_poly, hw]
    have : (ComplexR.ofR t2) ^ 3 + ComplexR.ofR 2 * ComplexR.ofR t2 + 1 = 0 := by
      ext <;> simp <;> grind
    rw [this, ComplexR.mul_zero]
  have e1 := hall ⟨r1, r1⟩ (root1 _ (by ext <;> simp <;> grind))
  have e2 := hall ⟨-r1, -r1⟩ (root1 _ (by ext <;> simp <;> grind))
  have e3 := hall ⟨r1, -r1⟩ (root1 _ (by ext <;> simp <;> grind))
  have e4 := hall ⟨r2, r2⟩ (root2 _ (by ext <;> simp <;> grind))
  simp [ComplexR.normSq] at e1 e2 e3 e4
  have hr1 : r1 ≠ 0 := by intro h0; rw [h0] at ht1; grind
  have hr2 : r2 ≠ 0 := by intro h0; rw [h0] at ht2; grind
  have hp : r1 * r1 * r1 ≠ 0 := by grind
  have f1 : A * (8 * (r1 * r1 * r1) * (r1 * r1 * r1)) - 2 * (r1 * r1 * r1) * B + 2 * (r1 * r1 * r1) * C + D = 0 := by grind
  have f2 : A * (8 * (r1 * r1 * r1) * (r1 * r1 * r1)) + 2 * (r1 * r1 * r1) * B - 2 * (r1 * r1 * r1) * C + D = 0 := by grind
  have f3 : A * (8 * (r1 * r1 * r1) * (r1 * r1 * r1)) - 2 * (r1 * r1 * r1) * B - 2 * (r1 * r1 * r1) * C + D = 0 := by grind
  have f4 : A * (8 * (r2 * r2 * r2) * (r2 * r2 * r2)) - 2 * (r2 * r2 * r2) * B + 2 * (r2 * r2 * r2) * C + D = 0 := by grind
  clear e1 e2 e3 e4 hall root1 root2
  have hC : C = 0 := by clear f2 f4 ht1 ht2 h1 h2; grind
  have hB : B = 0 := by clear f3 f4 ht1 ht2 h1 h2; grind
  have hA : A ≠ 0 := by grind
  have hsix : (r1 * r1 * r1) * (r1 * r1 * r1) = (r2 * r2 * r2) * (r2 * r2 * r2) := by
    clear ht1 ht2 h1 h2 f2 f3; subst hB hC; grind
  -- r1⁶ = r2⁶ forces r1² = r2², hence t1 = t2, which contradicts the two cubics
  have hsq : r1 * r1 = r2 * r2 := by
    have p1 := sq_nonneg r1
    have p2 := sq_nonneg r2
    have p3 : (0 : R) ≤ (r1 * r1) * (r2 * r2) := Lean.Grind.OrderedRing.mul_nonneg p1 p2
    have p4 := sq_nonneg (r1 * r1)
    have p5 := sq_nonneg (r2 * r2)
    have hfac : (r1 * r1 - r2 * r2) *
        ((r1 * r1) * (r1 * r1) + (r1 * r1) * (r2 * r2) + (r2 * r2) * (r2 * r2)) = 0 := by
      clear ht1 ht2 h1 h2 f1 f2 f3 f4; grind
    have hpos : (r1 * r1) * (r1 * r1) + (r1 * r1) * (r2 * r2) + (r2 * r2) * (r2 * r2) ≠ 0 := by
      clear ht1 ht2 h1 h2 f1 f2 f3 f4 hfac hsix
      have : (r1 * r1) * (r1 * r1) ≠ 0 := by grind
      grind
    clear ht1 ht2 h1 h2 f1 f2 f3 f4 hsix; grind
  have ht : t1 = t2 := by rw [ht1, ht2]; clear f1 f2 f3 f4; grind
  have hneg : t1 ≤ 0 := by
    have p4 := sq_nonneg (r1 * r1)
    rw [ht1]; clear f1 f2 f3 f4 h1 h2; grind
  rw [← ht] at h2
  have : t1 * (t1 - 1) = 0 := by clear f1 f2 f3 f4; grind
  by_cases h0 : t1 = 0
  · rw [h0] at h1; grind
  · have : t1 = 1 := by grind
    grind

/-! ============================================================================
    9. P. 35: "THE SAME IS TRUE FOR THE FISHER'S ZEROS" (ANY LATTICE SIZE AND BOUNDARY)
    P. 35 recalls that the Lee–Yang theorem assumes nothing about lattice size, structure or
    periodicity, and extends this to Fisher zeros. 9a–9c refute it on the 2×2 torus, 9d–9f on the
    3×3 torus.
    ============================================================================ -/

/-- Partition polynomial ∑_σ u^{(E(σ) + 8)/2} of the 2×2 torus with J1 = 1 and bonds (3, −1),
    u = e^{−2K}. The two bonds join the same pair of spins, so only their sum enters, and the
    ferromagnetic bonds (1, 1) give the same polynomial. -/
def P_2x2 {R : Type} [Lean.Grind.Field R] (u : ComplexR R) : ComplexR R :=
  let bools : List Bool := [false, true]
  bools.foldl (fun acc0 b00 =>
    bools.foldl (fun acc1 b01 =>
      bools.foldl (fun acc2 b10 =>
        bools.foldl (fun acc3 b11 =>
          let expNat : Nat := ((energy_2x2 1 3 (-1) b00 b01 b10 b11) + 8).toNat / 2
          acc3 + u ^ expNat
        ) acc2
      ) acc1
    ) acc0
  ) 0

/-- **9a.** The 16 configurations sum to 2(u⁸ + 6u⁴ + 1). -/
theorem ising_2x2_exact_poly {R : Type} [Lean.Grind.Field R] (u : ComplexR R) :
    P_2x2 u = ComplexR.ofR 2 * (u ^ 8 + ComplexR.ofR 6 * (u ^ 4) + 1) := by
  ext <;> simp [P_2x2, energy_2x2, spinVal] <;> grind

/-- **9b. No zero of the 2×2 polynomial is on the unit circle |u| = 1 of p. 34, u = e^{−2K}.**
    The circle of Eq. (41), |u + 1| = √2 in this plane, is excluded by 9c. -/
theorem ising_2x2_zeros_not_on_unit_circle
    {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (u : ComplexR R) (hunit : ComplexR.normSq u = 1) :
    P_2x2 u ≠ 0 := by
  have h01 : (0 : R) < 1 := zero_lt_one
  rw [ising_2x2_exact_poly]
  intro h
  have hw_norm : ComplexR.normSq (u ^ 4) = 1 := by
    have h2 : ComplexR.normSq (u * u) = 1 := by rw [ComplexR.normSq_mul, hunit]; grind
    have h4 : ComplexR.normSq ((u * u) * (u * u)) = 1 := by rw [ComplexR.normSq_mul, h2]; grind
    have hw_eq : u ^ 4 = (u * u) * (u * u) := by ext <;> simp <;> grind
    rw [hw_eq]; exact h4
  have hu8 : u ^ 8 = (u ^ 4) * (u ^ 4) := by ext <;> simp <;> grind
  rw [hu8] at h
  -- Generalize u ^ 4 to an opaque variable w so grind never expands u ^ 4
  generalize u ^ 4 = w at hw_norm h
  clear u hunit hu8
  have hre := congrArg ComplexR.re h
  have him := congrArg ComplexR.im h
  simp [ComplexR.normSq] at hw_norm hre him
  have hre0 : w.re * w.re - w.im * w.im + 6 * w.re + 1 = 0 := by grind
  have him0 : (2 * w.re + 6) * w.im = 0 := by grind
  have hv2 : (0 : R) ≤ w.im * w.im := sq_nonneg w.im
  by_cases hv : w.im = 0
  · rw [hv] at hw_norm hre0
    have hsplit : (w.re - 1) * (w.re + 1) = 0 := by grind
    by_cases hw1 : w.re = 1
    · rw [hw1] at hre0; grind
    · have hw_neg1 : w.re = -1 := by grind
      rw [hw_neg1] at hre0; grind
  · have hwre : w.re = -3 := by grind
    rw [hwre] at hw_norm
    grind

/-- **9c. The zeros of the 2×2 polynomial are not all on one circle or line in the u = e^{−2K} plane.**
    Hypothesis: one zero u0 is given. It exists over ℂ (u⁴ = −3 ± 2√2), not over every R.
    The conclusion holds in the two planes named on p. 33, x = e^{−2K} and its Möbius image
    v = tanh K. -/
theorem ising_2x2_zeros_not_on_any_circle_or_line
    {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (u0 : ComplexR R) (hroot : P_2x2 u0 = 0) :
    ¬ ∃ (A B C D : R), (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      ∀ u : ComplexR R, P_2x2 u = 0 →
        A * ComplexR.normSq u + B * u.re + C * u.im + D = 0 := by
  have h01 : (0 : R) < 1 := zero_lt_one
  rintro ⟨A, B, C, D, hnt, hall⟩
  -- u0 ≠ 0 (since P(0) = 2 ≠ 0)
  have hu0_ne : ComplexR.normSq u0 ≠ 0 := by
    intro h0
    have hre2 : (0 : R) ≤ u0.re * u0.re := sq_nonneg u0.re
    have him2 : (0 : R) ≤ u0.im * u0.im := sq_nonneg u0.im
    simp [ComplexR.normSq] at h0
    have hre0 : u0.re * u0.re = 0 := by grind
    have him0 : u0.im * u0.im = 0 := by grind
    have hz : u0 = 0 := by ext <;> simp <;> grind
    rw [hz, ising_2x2_exact_poly] at hroot
    have hre := congrArg ComplexR.re hroot
    simp at hre
    grind
  -- Symmetry 1: -u0, i*u0, -i*u0 are roots because P(u) depends only on u^4
  have hpow4_neg : (-u0) ^ 4 = u0 ^ 4 := by ext <;> simp <;> grind
  have hpow4_i : (ComplexR.I * u0) ^ 4 = u0 ^ 4 := by ext <;> simp <;> grind
  have hpow4_negi : (-(ComplexR.I * u0)) ^ 4 = u0 ^ 4 := by ext <;> simp <;> grind
  have hpow8_eq : ∀ z : ComplexR R, z ^ 8 = (z ^ 4) * (z ^ 4) := fun z => by
    ext <;> simp <;> grind
  have hroot_neg : P_2x2 (-u0) = 0 := by
    rw [ising_2x2_exact_poly] at hroot ⊢
    rw [hpow8_eq u0] at hroot
    rw [hpow8_eq (-u0), hpow4_neg]; exact hroot
  have hroot_i : P_2x2 (ComplexR.I * u0) = 0 := by
    rw [ising_2x2_exact_poly] at hroot ⊢
    rw [hpow8_eq u0] at hroot
    rw [hpow8_eq (ComplexR.I * u0), hpow4_i]; exact hroot
  have hroot_negi : P_2x2 (-(ComplexR.I * u0)) = 0 := by
    rw [ising_2x2_exact_poly] at hroot ⊢
    rw [hpow8_eq u0] at hroot
    rw [hpow8_eq (-(ComplexR.I * u0)), hpow4_negi]; exact hroot
  -- Symmetry 2: u0⁻¹ is a root because P(u) = 2(u^8 + 6u^4 + 1) is palindromic
  have hu0_mul_inv : u0 * ComplexR.inv u0 = 1 := by
    ext <;> simp [ComplexR.inv, ComplexR.normSq] at hu0_ne ⊢ <;> grind
  have hinv_mul_u0 : ComplexR.inv u0 * u0 = 1 := by
    rw [ComplexR.mul_comm]; exact hu0_mul_inv
  have hprod8 : (ComplexR.inv u0 ^ 8) * (u0 ^ 8) = 1 := by
    rw [← ComplexR.mul_pow, hinv_mul_u0, ComplexR.one_pow]
  have hprod4 : (ComplexR.inv u0 ^ 4) * (u0 ^ 4) = 1 := by
    rw [← ComplexR.mul_pow, hinv_mul_u0, ComplexR.one_pow]
  have hroot_inv : P_2x2 (ComplexR.inv u0) = 0 := by
    rw [ising_2x2_exact_poly] at hroot ⊢
    have hmul0 : (ComplexR.inv u0 ^ 8) * (ComplexR.ofR 2 * (u0 ^ 8 + ComplexR.ofR 6 * u0 ^ 4 + 1)) = 0 := by
      rw [hroot, ComplexR.mul_zero]
    have hinv8 : ComplexR.inv u0 ^ 8 = (ComplexR.inv u0 ^ 4) * (ComplexR.inv u0 ^ 4) := hpow8_eq _
    have hexpand : (ComplexR.inv u0 ^ 8) * (ComplexR.ofR 2 * (u0 ^ 8 + ComplexR.ofR 6 * u0 ^ 4 + 1)) =
                   ComplexR.ofR 2 * (ComplexR.inv u0 ^ 8 + ComplexR.ofR 6 * ComplexR.inv u0 ^ 4 + 1) := by
      have hterm1 : (ComplexR.inv u0 ^ 8) * (u0 ^ 8) = 1 := hprod8
      have hterm2 : (ComplexR.inv u0 ^ 8) * (u0 ^ 4) = ComplexR.inv u0 ^ 4 := by
        rw [hinv8, ComplexR.mul_assoc, hprod4, ComplexR.mul_one]
      have h1r := congrArg ComplexR.re hterm1; have h1i := congrArg ComplexR.im hterm1
      have h2r := congrArg ComplexR.re hterm2; have h2i := congrArg ComplexR.im hterm2
      simp at h1r h1i h2r h2i
      ext <;> simp <;> grind
    rw [← hexpand]
    exact hmul0
  -- Apply the generalized circle equation to all 5 roots: u0, -u0, i*u0, -i*u0, u0⁻¹
  have e1 := hall u0 hroot
  have e2 := hall (-u0) hroot_neg
  have e3 := hall (ComplexR.I * u0) hroot_i
  have e4 := hall (-(ComplexR.I * u0)) hroot_negi
  have e5 := hall (ComplexR.inv u0) hroot_inv
  simp [ComplexR.normSq, ComplexR.inv] at hu0_ne e1 e2 e3 e4 e5
  -- From e1, e2, e3, e4 and normSq(u0) ≠ 0: B = 0 and C = 0
  have hBC : B = 0 ∧ C = 0 := by
    have hlin1 : B * u0.re + C * u0.im = 0 := by grind
    have hlin2 : -B * u0.im + C * u0.re = 0 := by grind
    constructor <;> grind
  have hA : A ≠ 0 := by
    rcases hnt with h | h | h
    · exact h
    · exact absurd hBC.1 h
    · exact absurd hBC.2 h
  -- With B = 0, C = 0, A ≠ 0: e1 and e5 force normSq(u0)² = 1
  have hnorm_pos : (0 : R) ≤ u0.re * u0.re + u0.im * u0.im := by
    have h1 := sq_nonneg u0.re
    have h2 := sq_nonneg u0.im
    grind
  have hnorm_sq1 : (u0.re * u0.re + u0.im * u0.im) * (u0.re * u0.re + u0.im * u0.im) = 1 := by
    rw [hBC.1, hBC.2] at e1 e5
    grind
  have hunit : ComplexR.normSq u0 = 1 := by
    simp [ComplexR.normSq]
    have hfac : (u0.re * u0.re + u0.im * u0.im - 1) * (u0.re * u0.re + u0.im * u0.im + 1) = 0 := by grind
    by_cases h1 : u0.re * u0.re + u0.im * u0.im = 1
    · exact h1
    · have : u0.re * u0.re + u0.im * u0.im = -1 := by grind
      grind
  exact ising_2x2_zeros_not_on_unit_circle u0 hunit hroot

/-- A row of three spins. -/
abbrev Row := Bool × Bool × Bool

/-- Sum over the 8 configurations of a row. -/
def sumRow {M : Type} [Add M] (f : Row → M) : M :=
  f (false, false, false) + f (false, false, true) + f (false, true, false) + f (false, true, true) +
  f (true, false, false) + f (true, false, true) + f (true, true, false) + f (true, true, true)

/-- −E of Eq. (18) with J1 = J2 = 1 on the 3×3 torus with rows a, b, c (18 distinct edges). -/
def torusBondSum (a b c : Row) : Int :=
  let ring (x : Row) := spinVal x.1 * spinVal x.2.1 + spinVal x.2.1 * spinVal x.2.2 + spinVal x.2.2 * spinVal x.1
  let link (x y : Row) := spinVal x.1 * spinVal y.1 + spinVal x.2.1 * spinVal y.2.1 + spinVal x.2.2 * spinVal y.2.2
  ring a + ring b + ring c + link a b + link b c + link c a

/-- 1 on an edge with opposite spins, 0 otherwise. -/
def unsat (x y : Bool) : Nat := cond x (cond y 0 1) (cond y 1 0)

/-- Number of edges with opposite spins: the exponent of q = e^{−2K} above the ground state. -/
def torusExp (a b c : Row) : Nat :=
  let ring (x : Row) := unsat x.1 x.2.1 + unsat x.2.1 x.2.2 + unsat x.2.2 x.1
  let link (x y : Row) := unsat x.1 y.1 + unsat x.2.1 y.2.1 + unsat x.2.2 y.2.2
  ring a + ring b + ring c + link a b + link b c + link c a

/-- The exponent is (E − E_min)/2 with E_min = −18. -/
theorem torusExp_eq_energy (a b c : Row) : 18 - torusBondSum a b c = 2 * (torusExp a b c : Int) := by
  have h : ∀ x y : Bool, 1 - spinVal x * spinVal y = 2 * (unsat x y : Int) := by decide
  simp only [torusBondSum, torusExp, Int.natCast_add]
  have := h a.1 a.2.1; have := h a.2.1 a.2.2; have := h a.2.2 a.1
  have := h b.1 b.2.1; have := h b.2.1 b.2.2; have := h b.2.2 b.1
  have := h c.1 c.2.1; have := h c.2.1 c.2.2; have := h c.2.2 c.1
  have := h a.1 b.1; have := h a.2.1 b.2.1; have := h a.2.2 b.2.2
  have := h b.1 c.1; have := h b.2.1 c.2.1; have := h b.2.2 c.2.2
  have := h c.1 a.1; have := h c.2.1 a.2.1; have := h c.2.2 a.2.2
  omega

/-- Partition polynomial of the isotropic ferromagnetic 3×3 torus over its 512 configurations. -/
def P_torus3 {R : Type} [Lean.Grind.Field R] (q : ComplexR R) : ComplexR R :=
  sumRow fun a => sumRow fun b => sumRow fun c => q ^ torusExp a b c

/-- 1 if e = k, else 0. -/
def ind (k e : Nat) : Nat := cond (Nat.beq e k) 1 0

/-- Number of configurations with exponent k. -/
def torusCount (k : Nat) : Nat := sumRow fun a => sumRow fun b => sumRow fun c => ind k (torusExp a b c)

/-- Number of configurations for each exponent, by kernel evaluation. They add up to 512. -/
theorem torus_histogram :
    torusCount 0 = 2 ∧ torusCount 4 = 18 ∧ torusCount 6 = 48 ∧ torusCount 8 = 198 ∧
    torusCount 10 = 144 ∧ torusCount 12 = 102 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No other exponent occurs. -/
theorem torusExp_cases (a b c : Row) :
    ind 0 (torusExp a b c) + ind 4 (torusExp a b c) + ind 6 (torusExp a b c) + ind 8 (torusExp a b c) +
      ind 10 (torusExp a b c) + ind 12 (torusExp a b c) = 1 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases c1 <;> cases c2 <;> cases c3 <;> rfl
/-- Numeral cast used only to count configurations. -/
local instance {R : Type} [Lean.Grind.Field R] : NatCast R := Lean.Grind.Semiring.natCast

/-- Sorts one power into its exponent class. -/
theorem pow_by_class {R : Type} [Lean.Grind.Field R] (q : ComplexR R) (n : Nat)
    (h : ind 0 n + ind 4 n + ind 6 n + ind 8 n + ind 10 n + ind 12 n = 1) :
    q ^ n = ComplexR.ofR (Nat.cast (ind 0 n)) * q ^ 0 + ComplexR.ofR (Nat.cast (ind 4 n)) * q ^ 4
      + ComplexR.ofR (Nat.cast (ind 6 n)) * q ^ 6 + ComplexR.ofR (Nat.cast (ind 8 n)) * q ^ 8
      + ComplexR.ofR (Nat.cast (ind 10 n)) * q ^ 10 + ComplexR.ofR (Nat.cast (ind 12 n)) * q ^ 12 := by
  have hn : n = 0 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
    simp only [ind, Bool.cond_eq_ite, Nat.beq_eq] at h
    split at h <;> split at h <;> split at h <;> split at h <;> split at h <;> split at h <;> omega
  rcases hn with h | h | h | h | h | h <;> subst h <;>
  · simp only [ind, cond]
    generalize q ^ 0 = q0, q ^ 4 = q4, q ^ 6 = q6, q ^ 8 = q8, q ^ 10 = q10, q ^ 12 = q12
    ext <;> simp <;> grind

/-- `sumRow` is additive. -/
theorem sumRow_add {R : Type} [Lean.Grind.Field R] (f g : Row → ComplexR R) :
    sumRow (fun x => f x + g x) = sumRow f + sumRow g := by
  ext <;> simp [sumRow] <;> grind

/-- `sumRow` pulls out a common factor and commutes with the cast. -/
theorem sumRow_count {R : Type} [Lean.Grind.Field R] (f : Row → Nat) (z : ComplexR R) :
    sumRow (fun x => ComplexR.ofR (Nat.cast (f x)) * z) = ComplexR.ofR (Nat.cast (sumRow f)) * z := by
  simp only [sumRow, Lean.Grind.Semiring.natCast_add]
  ext <;> simp <;> grind

/-- **9d. P(q) = 102q¹² + 144q¹⁰ + 198q⁸ + 48q⁶ + 18q⁴ + 2 on the 3×3 torus.** -/
theorem torus3_exact_poly {R : Type} [Lean.Grind.Field R] (q : ComplexR R) :
    P_torus3 q = ComplexR.ofR 102 * q ^ 12 + ComplexR.ofR 144 * q ^ 10 + ComplexR.ofR 198 * q ^ 8
      + ComplexR.ofR 48 * q ^ 6 + ComplexR.ofR 18 * q ^ 4 + ComplexR.ofR 2 := by
  have hterm := fun a b c => pow_by_class q (torusExp a b c) (torusExp_cases a b c)
  obtain ⟨h0, h4, h6, h8, h10, h12⟩ := torus_histogram
  simp only [torusCount] at h0 h4 h6 h8 h10 h12
  simp only [P_torus3, hterm, sumRow_add, sumRow_count, h0, h4, h6, h8, h10, h12]
  have hq0 : q ^ 0 = 1 := rfl
  rw [hq0]
  generalize q ^ 4 = q4, q ^ 6 = q6, q ^ 8 = q8, q ^ 10 = q10, q ^ 12 = q12
  ext <;> simp <;> grind

/-- **9e. No zero of the 3×3 torus is on the Fisher locus |sinh 2K| = 1.**
    sinh 2K = (1 − q²)/(2q), so the locus is |1 − q²|² = 4|q|². The model is isotropic,
    ferromagnetic and has no doubled edge, so this is a direct counterexample to p. 35. -/
theorem torus3_zeros_off_fisher_locus {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (q : ComplexR R) (hq : P_torus3 q = 0) :
    ComplexR.normSq (1 - q ^ 2) ≠ 4 * ComplexR.normSq q := by
  have h01 : (0 : R) < 1 := zero_lt_one
  intro hloc
  have hy : P_torus3 q = ComplexR.ofR 2 * (ComplexR.ofR 51 * (q ^ 2) ^ 6 + ComplexR.ofR 72 * (q ^ 2) ^ 5
      + ComplexR.ofR 99 * (q ^ 2) ^ 4 + ComplexR.ofR 24 * (q ^ 2) ^ 3 + ComplexR.ofR 9 * (q ^ 2) ^ 2 + 1) := by
    have e : ∀ k m, m = 2 * k → q ^ m = (q ^ 2) ^ k := by
      intro k
      induction k with
      | zero => intro m hm; subst hm; rfl
      | succ k ih =>
        intro m hm
        rw [hm, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ComplexR.pow_succ (q ^ 2), ← ih _ rfl]
        simp only [ComplexR.pow_succ, ComplexR.pow_zero, ComplexR.one_mul, ComplexR.mul_assoc]
    simp only [torus3_exact_poly, e 6 12 rfl, e 5 10 rfl, e 4 8 rfl, e 3 6 rfl, e 2 4 rfl]
    generalize (q ^ 2) ^ 6 = a, (q ^ 2) ^ 5 = b, (q ^ 2) ^ 4 = c, (q ^ 2) ^ 3 = d, (q ^ 2) ^ 2 = f
    ext <;> simp <;> grind
  have hn : ComplexR.normSq (q ^ 2) = ComplexR.normSq q * ComplexR.normSq q := by
    simp [ComplexR.normSq]; grind
  have hn0 : 0 ≤ ComplexR.normSq q := by
    have a := sq_nonneg q.re
    have b := sq_nonneg q.im
    simp [ComplexR.normSq]; grind
  rw [hy] at hq
  generalize q ^ 2 = y at hq hn hloc
  generalize ComplexR.normSq q = n at hn hn0 hloc
  -- reduce Q(y) modulo y² − 2p y + m, where y = p + i s and m = p² + s² = n²
  obtain ⟨p, s⟩ := y
  have hre := congrArg ComplexR.re hq
  have him := congrArg ComplexR.im hq
  clear hq hy
  simp [ComplexR.normSq] at hn hloc hre him
  have hp : 2 * p = 1 + n ^ 2 - 4 * n := by grind
  have hm : p * p + s * s = n ^ 2 := by grind
  have hIm : s * (306*(p * p + s * s)^2*p + 72*(p * p + s * s)^2 - 1632*(p * p + s * s)*p^3 - 864*(p * p + s * s)*p^2 - 396*(p * p + s * s)*p - 24*(p * p + s * s) + 1632*p^5 + 1152*p^4 + 792*p^3 + 96*p^2 + 18*p) = 0 := by
    clear hre hn hloc hp hm; grind
  have hRe : p * (306*(p * p + s * s)^2*p + 72*(p * p + s * s)^2 - 1632*(p * p + s * s)*p^3 - 864*(p * p + s * s)*p^2 - 396*(p * p + s * s)*p - 24*(p * p + s * s) + 1632*p^5 + 1152*p^4 + 792*p^3 + 96*p^2 + 18*p)
      + (-51*(p * p + s * s)^3 + 612*(p * p + s * s)^2*p^2 + 288*(p * p + s * s)^2*p + 99*(p * p + s * s)^2 - 816*(p * p + s * s)*p^4 - 576*(p * p + s * s)*p^3 - 396*(p * p + s * s)*p^2 - 48*(p * p + s * s)*p - 9*(p * p + s * s) + 1) = 0 := by
    clear him hIm hn hloc hp hm; grind
  rw [hm] at hIm hRe
  clear hre him hloc
  by_cases hs : s = 0
  · -- y real: y = n or y = −n
    have hfac : (p - n) * (p + n) = 0 := by rw [hs] at hm; clear hIm hRe; grind
    have hQ : 51 * p ^ 6 + 72 * p ^ 5 + 99 * p ^ 4 + 24 * p ^ 3 + 9 * p ^ 2 + 1 = 0 := by
      rw [← hm, hs] at hRe; clear hIm hp hm hn hfac; grind
    clear hIm hRe hm hn
    by_cases hpn : p = n
    · -- all coefficients are positive and n ≥ 0
      rw [hpn] at hQ
      have n2 := sq_nonneg n
      have n3 : 0 ≤ n * (n * n) := Lean.Grind.OrderedRing.mul_nonneg hn0 n2
      have n4 := sq_nonneg (n * n)
      have n5 : 0 ≤ n * ((n * n) * (n * n)) := Lean.Grind.OrderedRing.mul_nonneg hn0 n4
      have n6 := sq_nonneg (n * (n * n))
      clear hp hfac hpn hs; grind
    · -- p = −n turns hp into (n − 1)² = 0, so y = −1, but Q(−1) = 64
      have hpn' : p = -n := by grind
      have h1 : (n - 1) * (n - 1) = 0 := by clear hQ hfac hs hpn; grind
      have hn1 : n = 1 := by clear hQ hfac hs hpn hp; grind
      rw [hpn', hn1] at hQ
      clear hp hfac hs hpn hpn' h1; grind
  · have hA : 306*(n ^ 2)^2*p + 72*(n ^ 2)^2 - 1632*(n ^ 2)*p^3 - 864*(n ^ 2)*p^2 - 396*(n ^ 2)*p - 24*(n ^ 2) + 1632*p^5 + 1152*p^4 + 792*p^3 + 96*p^2 + 18*p = 0 := by
      clear hRe hp hm hn; grind
    have hB : -51*(n ^ 2)^3 + 612*(n ^ 2)^2*p^2 + 288*(n ^ 2)^2*p + 99*(n ^ 2)^2 - 816*(n ^ 2)*p^4 - 576*(n ^ 2)*p^3 - 396*(n ^ 2)*p^2 - 48*(n ^ 2)*p - 9*(n ^ 2) + 1 = 0 := by
      rw [hA] at hRe; clear hIm hp hm hn hA; grind
    have hA2 : 51*n^10 - 1020*n^9 + 8283*n^8 - 35424*n^7 + 87102*n^6 - 127632*n^5 + 113766*n^4 - 62544*n^3 + 20463*n^2 - 3588*n + 255 = 0 := by clear hB hIm hRe hm hn; grind
    have hB2 : -51*n^10 + 816*n^9 - 5019*n^8 + 15144*n^7 - 24078*n^6 + 20832*n^5 - 10182*n^4 + 2568*n^3 - 255*n^2 + 1 = 0 := by clear hA hA2 hIm hRe hm hn; grind
    -- Bezout certificate (computed with SymPy, checked here by the kernel)
    have hbez : (956205120*n^9 - 14892219045*n^8 + 87760463190*n^7 - 246551179917*n^6 + 346338103314*n^5 - 242755521435*n^4 + 87058312386*n^3 - 10775399391*n^2 + 96030966*n + 43231244) * (51*n^10 - 1020*n^9 + 8283*n^8 - 35424*n^7 + 87102*n^6 - 127632*n^5 + 113766*n^4 - 62544*n^3 + 20463*n^2 - 3588*n + 255) +
        (956205120*n^9 - 18717039525*n^8 + 147329339370*n^7 - 601417853157*n^6 + 1376812417242*n^5 - 1805896230891*n^4 + 1362102245334*n^3 - 590180720199*n^2 + 130625807142*n - 10971865588) * (-51*n^10 + 816*n^9 - 5019*n^8 + 15144*n^7 - 24078*n^6 + 20832*n^5 - 10182*n^4 + 2568*n^3 - 255*n^2 + 1) = 52101632 := by
      clear hA hB hA2 hB2 hIm hRe hp hm hn hn0; grind
    rw [hA2, hB2] at hbez
    clear hA hB hA2 hB2 hIm hRe hp hm hn hn0; grind

/-- **9f. In particular no zero of the 3×3 torus is on the circle of Eq. (41).**
    With v = tanh K = (1 − q)/(1 + q), |v + 1|² = 2 becomes |q + 1|² = 2. -/
theorem torus3_zeros_not_on_eq41_circle {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (q : ComplexR R) (hq : P_torus3 q = 0) : ComplexR.normSq (q + 1) ≠ 2 := by
  intro h
  apply torus3_zeros_off_fisher_locus q hq
  have e := fisher_two_circle_identity q
  rw [h] at e
  have h2 : ComplexR.normSq (1 - q ^ 2) = ComplexR.normSq (1 - q * q) := by
    simp [ComplexR.normSq]; grind
  have h3 : ComplexR.normSq (ComplexR.ofR 2 * q) = 4 * ComplexR.normSq q := by
    simp [ComplexR.normSq]; grind
  rw [h2, ← h3]; grind

/-! ============================================================================
    10. P. 28, 35–36: REAL EIGENVALUES DO NOT EXCLUDE ZEROS OFF THE CRITICAL LINE
    P. 28 concludes from real eigenvalues that "no nontrivial zeros lie off the critical
    line". P. 35 and p. 36 repeat the step, and p. 36 adds Hardy's theorem. The step does not follow:
    10 is a model with real eigenvalues, zeros at all points 1/2 + iE, zeros on the line at arbitrary
    height, both symmetries of ζ, and a zero off the line. The missing premise is that every zero
    comes from an eigenvalue, which is Theorem 5 itself. The single line that p. 36 also takes from
    Theorem 4 rests on the circles refuted in 6, 8 and 9.
    ============================================================================ -/

/-- Zero set of the counter-model: 1/2 ± i(n+1) for n ∈ ℕ, plus the two points 3/4 and 1/4. -/
def isZeroBad (s : QComplex) : Prop :=
  (s.re = 1/2 ∧ ∃ k : Int, k ≠ 0 ∧ s.im = (k : Rat)) ∨
  s = ⟨3/4, 0⟩ ∨
  s = ⟨1/4, 0⟩

/-- 0 on that set and 1 elsewhere. It is a model function, not ζ. -/
noncomputable def zetaBad (s : QComplex) : QComplex :=
  open Classical in
  if isZeroBad s then 0 else 1

/-- Real diagonal entries ±(n + 1). -/
def eigH (n : Nat) (sign : Bool) : Rat :=
  if sign then (((n : Int) + 1 : Int) : Rat) else -(((n : Int) + 1 : Int) : Rat)

/-- Diagonal entries of (1/2) I + iH. -/
def eigR (n : Nat) (sign : Bool) : QComplex :=
  ⟨1/2, eigH n sign⟩

/-- Coordinatewise action of H on functions ℕ × Bool → Q[i]. No ℓ² domain is defined. -/
def H_apply (v : Nat × Bool → QComplex) : Nat × Bool → QComplex :=
  fun ⟨n, b⟩ => QComplex.ofRat (eigH n b) * v (n, b)

/-- **10. The listed properties do not force all zeros onto Re s = 1/2.**
    The model satisfies: (1) H is coordinatewise symmetric; (2) its diagonal gives points with real
    part 1/2; (3) each of these points is a zero; (4) there are zeros on the line at arbitrary height;
    (5) the zero set is symmetric under s ↦ 1 − s and s ↦ s̄; (6) the function is not identically
    zero. Yet 3/4 is a zero in the critical strip. -/
theorem selfadjoint_hardy_symmetry_not_imply_RH :
    (∀ (v w : Nat × Bool → QComplex) (k : Nat × Bool),
      QComplex.conj (H_apply v k) * w k = QComplex.conj (v k) * H_apply w k) ∧
    (∀ n b, (eigR n b).re = 1/2) ∧
    (∀ n b, zetaBad (eigR n b) = 0) ∧
    (∀ N : Nat, ∃ s : QComplex, s.re = 1/2 ∧ s.im > ((N : Int) : Rat) ∧ zetaBad s = 0) ∧
    (∀ s : QComplex, zetaBad s = 0 ↔ zetaBad (1 - s) = 0) ∧
    (∀ s : QComplex, zetaBad s = 0 ↔ zetaBad (QComplex.conj s) = 0) ∧
    (zetaBad ⟨2, 0⟩ ≠ 0) ∧
    (∃ s : QComplex, 0 < s.re ∧ s.re < 1 ∧ zetaBad s = 0 ∧ s.re ≠ 1/2) := by
  have hzero_iff : ∀ s, zetaBad s = 0 ↔ isZeroBad s := by
    intro s
    unfold zetaBad
    split
    · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
    · rename_i h
      constructor
      · intro h10; have := congrArg QComplex.re h10; simp at this
      · intro hs; exact absurd hs h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Self-adjointness of H
    intro v w ⟨n, b⟩
    ext <;> simp [H_apply] <;> grind
  · -- (2) Spectrum of R on Re(s) = 1/2
    intro n b; rfl
  · -- (3) Every eigenvalue of R is a zero of zetaBad
    intro n b
    rw [hzero_iff]
    left
    cases b
    · refine ⟨rfl, -((n : Int) + 1), by omega, ?_⟩
      simp only [eigR, eigH, Bool.false_eq_true, ↓reduceIte]; grind
    · refine ⟨rfl, (n : Int) + 1, by omega, ?_⟩
      simp only [eigR, eigH, ↓reduceIte]
  · -- (4) Hardy's theorem: infinitely many critical-line zeros
    intro N
    refine ⟨eigR N true, rfl, ?_, ?_⟩
    · simp only [eigR, eigH, ↓reduceIte]; grind
    · rw [hzero_iff]
      left
      exact ⟨rfl, (N : Int) + 1, by omega, rfl⟩
  · -- (5a) Functional equation symmetry s ↔ 1 - s
    intro s
    rw [hzero_iff, hzero_iff]
    constructor
    · rintro (⟨hre, k, hk, him⟩ | h34 | h14)
      · left
        refine ⟨by simp [hre]; grind, -k, by omega, ?_⟩
        simp only [QComplex.sub_im, QComplex.one_im, him]; grind
      · right; right; subst h34; ext <;> simp <;> grind
      · right; left; subst h14; ext <;> simp <;> grind
    · rintro (⟨hre, k, hk, him⟩ | h34 | h14)
      · left
        simp only [QComplex.sub_re, QComplex.one_re, QComplex.sub_im, QComplex.one_im] at hre him
        refine ⟨by grind, -k, by omega, by grind⟩
      · right; right
        have hre := congrArg QComplex.re h34; have him := congrArg QComplex.im h34
        simp at hre him; ext <;> simp <;> grind
      · right; left
        have hre := congrArg QComplex.re h14; have him := congrArg QComplex.im h14
        simp at hre him; ext <;> simp <;> grind
  · -- (5b) Conjugation symmetry s ↔ conj s
    intro s
    rw [hzero_iff, hzero_iff]
    constructor
    · rintro (⟨hre, k, hk, him⟩ | h34 | h14)
      · left
        refine ⟨hre, -k, by omega, ?_⟩
        simp only [QComplex.conj_im, him]; grind
      · right; left; subst h34; ext <;> simp
      · right; right; subst h14; ext <;> simp
    · rintro (⟨hre, k, hk, him⟩ | h34 | h14)
      · left
        simp only [QComplex.conj_re, QComplex.conj_im] at hre him
        refine ⟨hre, -k, by omega, by grind⟩
      · right; left
        have hre := congrArg QComplex.re h34; have him := congrArg QComplex.im h34
        simp at hre him; ext <;> simp <;> grind
      · right; right
        have hre := congrArg QComplex.re h14; have him := congrArg QComplex.im h14
        simp at hre him; ext <;> simp <;> grind
  · -- (6) Non-triviality: ζ_bad(2) ≠ 0
    rw [ne_eq, hzero_iff]
    rintro (⟨hre, _⟩ | h34 | h14)
    · simp at hre; grind
    · have hre := congrArg QComplex.re h34; simp at hre; grind
    · have hre := congrArg QComplex.re h14; simp at hre; grind
  · -- (7) Off-line zero inside critical strip 0 < Re(s) < 1: s = 3/4
    refine ⟨⟨3/4, 0⟩, by grind, by grind, ?_, by grind⟩
    rw [hzero_iff]
    right; left; rfl

end Falsify2411_16777
