import HansenEconometrics.Chapter3Projections
import HansenEconometrics.Chapter8RestrictedEstimation
import HansenEconometrics.LinearAlgebraUtils
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Nat.Log

/-!
# Block Linear Algebra and GLS Projection Identities

Formalizes the deterministic matrix algebra underlying Theorems 4.1 and 4.2 of
*Linear hypothesis tests over fixed effects with serially correlated panels*:

* **Lemma A.1 (`blockChol`)**: Kronecker Cholesky factorization `C = I_n ⊗ L`,
  uniqueness of lower-triangular positive-diagonal Cholesky factors, and
  `C⁻¹ = I_n ⊗ L⁻¹` with `L⁻¹` lower triangular.
* **Lemma A.3(i) (`prop:mean1`)**: Symmetry, idempotency, mutual orthogonality,
  trace formulas, squared-matrix identity, and spectral-norm bound for
  `P*_{C⁻¹W}`, `I_{nT} - P_{C⁻¹W}`, and `P* = P*_{C⁻¹W} - d_n (I_{nT} - P_{C⁻¹W})`,
  reusing `HansenEconometrics.hatMatrix`, `annihilatorMatrix`, and `clsCorrectionMatrix`.
* **Lemma A.6 (`lem:triang`)**: Dyadic operator-norm bound
  `‖𝒯₊(A)‖₂ ≤ ⌈log₂ n⌉ ‖A‖₂` for strictly upper block-triangular truncations.
-/

open scoped Matrix BigOperators
open Matrix HansenEconometrics

namespace FixedEffects

/-! ### Block-matrix accessors and Kronecker helpers -/

section BlockHelpers

variable {n T : ℕ}

/-- The `(i, j)`-th `T × T` block of an `(nT) × (nT)` matrix indexed by `Fin n × Fin T`. -/
def blockEntry (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (i j : Fin n) :
    Matrix (Fin T) (Fin T) ℝ :=
  fun t s => A (i, t) (j, s)

/-- The `i`-th diagonal `T × T` block `A_{ii}` of an `(nT) × (nT)` matrix. -/
abbrev diagBlock (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (i : Fin n) :
    Matrix (Fin T) (Fin T) ℝ :=
  blockEntry A i i

/-- Strictly upper block-triangular truncation `𝒯₊(A)`: retains `(i, j)` blocks with `i < j`. -/
def upperBlockTriang (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) :
    Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ :=
  fun p q => if p.1 < q.1 then A p q else 0

@[simp]
lemma blockEntry_apply (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (i j : Fin n) (t s : Fin T) :
    blockEntry A i j t s = A (i, t) (j, s) := rfl

@[simp]
lemma upperBlockTriang_apply (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (p q : Fin n × Fin T) :
    upperBlockTriang A p q = if p.1 < q.1 then A p q else 0 := rfl

/-- Squared Frobenius norm of a real matrix, `∑ᵢ ∑ⱼ Aᵢⱼ²`. -/
def frobNormSq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

lemma frobNormSq_nonneg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNormSq_eq_trace_transpose_mul {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) :
    frobNormSq A = (Aᵀ * A).trace := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

lemma frobNormSq_eq_trace_sq_of_symm {α : Type*} [Fintype α]
    {A : Matrix α α ℝ} (hA : Aᵀ = A) :
    frobNormSq A = (A * A).trace := by
  rw [frobNormSq_eq_trace_transpose_mul, hA]

lemma frobNormSq_block_sum (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) :
    frobNormSq A = ∑ i : Fin n, ∑ j : Fin n, frobNormSq (blockEntry A i j) := by
  unfold frobNormSq blockEntry
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma frobNormSq_upperBlockTriang_le_half_of_symm
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A) :
    frobNormSq (upperBlockTriang A) ≤ (1 / 2 : ℝ) * frobNormSq A := by
  have hsymm : ∀ p q, A q p = A p q := fun p q => by
    have := congr_fun (congr_fun hA p) q
    simpa [Matrix.transpose_apply] using this
  have hlt_eq_gt :
      (∑ p : Fin n × Fin T, ∑ q : Fin n × Fin T,
        if p.1 < q.1 then (A p q) ^ 2 else 0) =
      (∑ p : Fin n × Fin T, ∑ q : Fin n × Fin T,
        if q.1 < p.1 then (A p q) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [hsymm]
  have hU : frobNormSq (upperBlockTriang A) =
      ∑ p : Fin n × Fin T, ∑ q : Fin n × Fin T,
        if p.1 < q.1 then (A p q) ^ 2 else 0 := by
    unfold frobNormSq upperBlockTriang
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have h2 : 2 * frobNormSq (upperBlockTriang A) ≤ frobNormSq A := by
    rw [two_mul, hU]
    nth_rewrite 2 [hlt_eq_gt]
    rw [← Finset.sum_add_distrib]
    unfold frobNormSq
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases h1 : p.1 < q.1
    · have h2 : ¬ q.1 < p.1 := not_lt.mpr h1.le
      simp [h1, h2]
    · by_cases h2 : q.1 < p.1
      · simp [h1, h2]
      · simp [h1, h2, sq_nonneg]
  linarith

end BlockHelpers

/-! ### Lemma A.1 (`blockChol`): Kronecker Cholesky Factorization -/

section BlockCholesky

/-- Predicate for a matrix indexed by a linearly ordered type to be lower triangular
with strictly positive diagonal entries. -/
def IsLowerTriangularPosDiag {α : Type*} [LinearOrder α] (L : Matrix α α ℝ) : Prop :=
  (∀ i j, i < j → L i j = 0) ∧ (∀ i, 0 < L i i)

/-- Lexicographic linear order on `Fin n × Fin T` (block-row major order). -/
def lexLt {n T : ℕ} (p q : Fin n × Fin T) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Uniqueness of lower-triangular Cholesky factors with strictly positive diagonal
on `Fin m`. -/
theorem cholesky_unique {m : ℕ} {L₁ L₂ : Matrix (Fin m) (Fin m) ℝ}
    (hL₁ : IsLowerTriangularPosDiag L₁) (hL₂ : IsLowerTriangularPosDiag L₂)
    (heq : L₁ * L₁ᵀ = L₂ * L₂ᵀ) :
    L₁ = L₂ := by
  -- Strong induction on column index `k` (via `Nat` value `k.val`).
  have hcol : ∀ k : ℕ, ∀ (j : Fin m), j.val = k → ∀ (i : Fin m), L₁ i j = L₂ i j := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      have hprev : ∀ (r : Fin m), r < j → ∀ (i : Fin m), L₁ i r = L₂ i r := by
        intro r hr i
        exact ih r.val (hj ▸ hr) r rfl i
      -- First prove equality on the diagonal `L₁ j j = L₂ j j`.
      have hdiag : L₁ j j = L₂ j j := by
        have hjj := congr_fun (congr_fun heq j) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at hjj
        have hsum_split : ∀ (L : Matrix (Fin m) (Fin m) ℝ),
            IsLowerTriangularPosDiag L →
            (∑ r : Fin m, L j r * L j r) =
              (∑ r ∈ Finset.univ.filter (· < j), L j r * L j r) + L j j * L j j := by
          intro L hL
          have h1 : ∀ r : Fin m, j < r → L j r * L j r = 0 := fun r hr => by
            rw [hL.1 j r hr, zero_mul]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)]
          congr 1
          rw [Finset.sum_eq_single j]
          · intro r hr hne
            have hnotlt : ¬ r < j := (Finset.mem_filter.mp hr).2
            have hgt : j < r := lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
            exact h1 r hgt
          · intro hjmem
            exfalso
            exact hjmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_irrefl j⟩)
        rw [hsum_split L₁ hL₁, hsum_split L₂ hL₂] at hjj
        have hlt_eq :
            (∑ r ∈ Finset.univ.filter (· < j), L₁ j r * L₁ j r) =
            (∑ r ∈ Finset.univ.filter (· < j), L₂ j r * L₂ j r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hreq := hprev r (Finset.mem_filter.mp hr).2 j
          rw [hreq]
        have hsq : L₁ j j * L₁ j j = L₂ j j * L₂ j j := by linarith
        nlinarith [hL₁.2 j, hL₂.2 j]
      -- Now prove equality for arbitrary row `i`.
      intro i
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [hL₁.1 i j hij, hL₂.1 i j hij]
      · exact hdiag
      · have hij_eq := congr_fun (congr_fun heq i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at hij_eq
        have hsum_split : ∀ (L : Matrix (Fin m) (Fin m) ℝ),
            IsLowerTriangularPosDiag L →
            (∑ r : Fin m, L i r * L j r) =
              (∑ r ∈ Finset.univ.filter (· < j), L i r * L j r) + L i j * L j j := by
          intro L hL
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)]
          congr 1
          rw [Finset.sum_eq_single j]
          · intro r hr hne
            have hnotlt : ¬ r < j := (Finset.mem_filter.mp hr).2
            have hgt : j < r := lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
            rw [hL.1 j r hgt, mul_zero]
          · intro hjmem
            exfalso
            exact hjmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_irrefl j⟩)
        rw [hsum_split L₁ hL₁, hsum_split L₂ hL₂] at hij_eq
        have hlt_eq :
            (∑ r ∈ Finset.univ.filter (· < j), L₁ i r * L₁ j r) =
            (∑ r ∈ Finset.univ.filter (· < j), L₂ i r * L₂ j r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrlt := (Finset.mem_filter.mp hr).2
          rw [hprev r hrlt i, hprev r hrlt j]
        have hmul : L₁ i j * L₁ j j = L₂ i j * L₂ j j := by linarith
        rw [hdiag] at hmul
        exact mul_right_cancel₀ (ne_of_gt (hL₂.2 j)) hmul
  ext i j
  exact hcol j.val j rfl i

/-- The inverse of a lower-triangular matrix with positive diagonal is lower triangular. -/
theorem inv_lowerTriangular {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ} [Invertible L]
    (hL : IsLowerTriangularPosDiag L) :
    ∀ i j : Fin m, i < j → (⅟ L) i j = 0 := by
  -- Strong induction on `i.val`.
  have hind : ∀ k : ℕ, ∀ (i : Fin m), i.val = k → ∀ (j : Fin m), i < j → (⅟ L) i j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi j hij
      have hmul := congr_fun (congr_fun (mul_invOf_self L) i) j
      simp only [Matrix.mul_apply, Matrix.one_apply, ne_of_lt hij, ↓reduceIte] at hmul
      have hsplit : (∑ r : Fin m, L i r * (⅟ L) r j) = L i i * (⅟ L) i j := by
        rw [Finset.sum_eq_single i]
        · intro r _ hne
          rcases lt_or_gt_of_ne hne with hrlt | hrgt
          · have hinv0 : (⅟ L) r j = 0 :=
              ih r.val (hi ▸ hrlt) r rfl j (lt_trans hrlt hij)
            rw [hinv0, mul_zero]
          · rw [hL.1 i r hrgt, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hsplit] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (hL.2 i))
  intro i j hij
  exact hind i.val i rfl j hij

/-- **Lemma A.1 (`blockChol`)**: For `Σ = I_n ⊗ Ω` with Cholesky factor `Ω = L Lᵀ`,
`C = I_n ⊗ L` satisfies `C Cᵀ = Σ`, is block lower-triangular with strictly positive
diagonal, and has inverse `C⁻¹ = I_n ⊗ L⁻¹`. -/
theorem blockChol_mul_transpose {n T : ℕ}
    (Ω L : Matrix (Fin T) (Fin T) ℝ) (hΩ : L * Lᵀ = Ω) :
    let C := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) L
    let SigmaM := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Ω
    C * Cᵀ = SigmaM := by
  intro C SigmaM
  dsimp only [C, SigmaM]
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
  simp [hΩ]

theorem blockChol_lowerTriangular {n T : ℕ}
    {L : Matrix (Fin T) (Fin T) ℝ} (hL : IsLowerTriangularPosDiag L) :
    let C := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) L
    (∀ p q : Fin n × Fin T, lexLt p q → C p q = 0) ∧
    (∀ p : Fin n × Fin T, 0 < C p p) := by
  intro C
  constructor
  · intro p q hpq
    simp only [C, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rcases hpq with hlt | ⟨heq, hlt2⟩
    · simp [ne_of_lt hlt]
    · simp [heq, hL.1 p.2 q.2 hlt2]
  · intro p
    simp [C, Matrix.kroneckerMap_apply, hL.2 p.2]

theorem blockChol_mul_inv {n T : ℕ}
    (L : Matrix (Fin T) (Fin T) ℝ) [Invertible L] :
    let C := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) L
    let Cinv := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (⅟ L)
    C * Cinv = 1 ∧ Cinv * C = 1 := by
  intro C Cinv
  constructor
  · dsimp only [C, Cinv]
    rw [← Matrix.mul_kronecker_mul]
    simp
  · dsimp only [C, Cinv]
    rw [← Matrix.mul_kronecker_mul]
    simp

/-- Invertibility instance for `C = I_n ⊗ L` given `[Invertible L]`. -/
@[implicit_reducible]
noncomputable def blockCholInvertible {n T : ℕ}
    (L : Matrix (Fin T) (Fin T) ℝ) [Invertible L] :
    Invertible (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) L) where
  invOf := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (⅟ L)
  invOf_mul_self := (blockChol_mul_inv (n := n) L).2
  mul_invOf_self := (blockChol_mul_inv (n := n) L).1

end BlockCholesky

/-! ### Lemma A.3(i) (`prop:mean1`): GLS Projection Algebra -/

section GLSProjections

variable {N p q : Type*}
variable [Fintype N] [Fintype p] [Fintype q]
variable [DecidableEq N] [DecidableEq p] [DecidableEq q]

/-- The GLS restriction projection matrix
`P*_{C⁻¹W} = W̃ (W̃ᵀ W̃)⁻¹ Rᵀ (R (W̃ᵀ W̃)⁻¹ Rᵀ)⁻¹ R (W̃ᵀ W̃)⁻¹ W̃ᵀ`,
expressed via `HansenEconometrics.clsCorrectionMatrix` (where `Rt = Rᵀ : Matrix p q ℝ`). -/
noncomputable def glsRestrProj
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    Matrix N N ℝ :=
  Wtilde * clsCorrectionMatrix Wtilde Rt * Wtildeᵀ

/-- The centered GLS quadratic-form matrix `P* = P*_{C⁻¹W} - d_n (I - P_{C⁻¹W})`. -/
noncomputable def glsPStar
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ) (dn : ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    Matrix N N ℝ :=
  glsRestrProj Wtilde Rt - dn • annihilatorMatrix Wtilde

omit [DecidableEq N] in
theorem glsRestrProj_transpose
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    (glsRestrProj Wtilde Rt)ᵀ = glsRestrProj Wtilde Rt := by
  unfold glsRestrProj
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    clsCorrectionMatrix_transpose, Matrix.mul_assoc]

omit [DecidableEq N] in
theorem glsRestrProj_idempotent
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    glsRestrProj Wtilde Rt * glsRestrProj Wtilde Rt = glsRestrProj Wtilde Rt := by
  unfold glsRestrProj clsCorrectionMatrix clsRestrictionAdjustmentMatrix
  have h1 :
      Wtilde * (⅟ (Wtildeᵀ * Wtilde) * Rt * ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ *
        ⅟ (Wtildeᵀ * Wtilde)) * Wtildeᵀ *
      (Wtilde * (⅟ (Wtildeᵀ * Wtilde) * Rt * ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ *
        ⅟ (Wtildeᵀ * Wtilde)) * Wtildeᵀ) =
      Wtilde * ⅟ (Wtildeᵀ * Wtilde) * Rt * ⅟ (clsConstraintGram Wtilde Rt) *
        (Rtᵀ * (⅟ (Wtildeᵀ * Wtilde) * (Wtildeᵀ * Wtilde)) * ⅟ (Wtildeᵀ * Wtilde) * Rt) *
        ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ * ⅟ (Wtildeᵀ * Wtilde) * Wtildeᵀ := by
    simp only [Matrix.mul_assoc]
  rw [h1, invOf_mul_self, Matrix.mul_one]
  have hgram : Rtᵀ * ⅟ (Wtildeᵀ * Wtilde) * Rt = clsConstraintGram Wtilde Rt := rfl
  have h2 :
      Wtilde * ⅟ (Wtildeᵀ * Wtilde) * Rt * ⅟ (clsConstraintGram Wtilde Rt) *
        (Rtᵀ * ⅟ (Wtildeᵀ * Wtilde) * Rt) *
        ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ * ⅟ (Wtildeᵀ * Wtilde) * Wtildeᵀ =
      Wtilde * ⅟ (Wtildeᵀ * Wtilde) * Rt *
        (⅟ (clsConstraintGram Wtilde Rt) * clsConstraintGram Wtilde Rt) *
        ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ * ⅟ (Wtildeᵀ * Wtilde) * Wtildeᵀ := by
    rw [hgram]
    simp only [Matrix.mul_assoc]
  rw [h2, invOf_mul_self, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

omit [DecidableEq N] in
theorem glsRestrProj_mul_hatMatrix
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    glsRestrProj Wtilde Rt * hatMatrix Wtilde = glsRestrProj Wtilde Rt := by
  unfold glsRestrProj hatMatrix clsCorrectionMatrix clsRestrictionAdjustmentMatrix
  have h1 :
      Wtilde * (⅟ (Wtildeᵀ * Wtilde) * Rt * ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ *
        ⅟ (Wtildeᵀ * Wtilde)) * Wtildeᵀ *
      (Wtilde * ⅟ (Wtildeᵀ * Wtilde) * Wtildeᵀ) =
      Wtilde * ⅟ (Wtildeᵀ * Wtilde) * Rt * ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ *
        (⅟ (Wtildeᵀ * Wtilde) * (Wtildeᵀ * Wtilde)) * ⅟ (Wtildeᵀ * Wtilde) * Wtildeᵀ := by
    simp only [Matrix.mul_assoc]
  rw [h1, invOf_mul_self, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- **Lemma A.3(i) (`prop:mean1`)**: Mutual orthogonality `P*_{C⁻¹W} (I - P_{C⁻¹W}) = 0`. -/
theorem glsRestrProj_mul_annihilator
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    glsRestrProj Wtilde Rt * annihilatorMatrix Wtilde = 0 := by
  unfold annihilatorMatrix
  rw [Matrix.mul_sub, Matrix.mul_one, glsRestrProj_mul_hatMatrix, sub_self]

theorem annihilator_mul_glsRestrProj
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    annihilatorMatrix Wtilde * glsRestrProj Wtilde Rt = 0 := by
  have h := congr_arg Matrix.transpose (glsRestrProj_mul_annihilator Wtilde Rt)
  rw [Matrix.transpose_mul, annihilatorMatrix_transpose, glsRestrProj_transpose,
    Matrix.transpose_zero] at h
  exact h

omit [DecidableEq N] in
/-- Trace of the restriction projection: `tr(P*_{C⁻¹W}) = q`. -/
theorem glsRestrProj_trace
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    (glsRestrProj Wtilde Rt).trace = (Fintype.card q : ℝ) := by
  unfold glsRestrProj clsCorrectionMatrix clsRestrictionAdjustmentMatrix
  rw [Matrix.trace_mul_comm]
  have h1 :
      Wtildeᵀ * (Wtilde * (⅟ (Wtildeᵀ * Wtilde) * Rt * ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ *
        ⅟ (Wtildeᵀ * Wtilde))) =
      ((Wtildeᵀ * Wtilde) * ⅟ (Wtildeᵀ * Wtilde)) *
        (Rt * ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ * ⅟ (Wtildeᵀ * Wtilde)) := by
    simp only [Matrix.mul_assoc]
  rw [h1, mul_invOf_self, Matrix.one_mul]
  rw [show Rt * ⅟ (clsConstraintGram Wtilde Rt) * Rtᵀ * ⅟ (Wtildeᵀ * Wtilde) =
      (Rt * ⅟ (clsConstraintGram Wtilde Rt)) * (Rtᵀ * ⅟ (Wtildeᵀ * Wtilde)) by
        simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm]
  have h2 :
      Rtᵀ * ⅟ (Wtildeᵀ * Wtilde) * (Rt * ⅟ (clsConstraintGram Wtilde Rt)) =
      clsConstraintGram Wtilde Rt * ⅟ (clsConstraintGram Wtilde Rt) := by
    unfold clsConstraintGram
    simp only [Matrix.mul_assoc]
  rw [h2, mul_invOf_self, Matrix.trace_one]

theorem glsPStar_transpose
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ) (dn : ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    (glsPStar Wtilde Rt dn)ᵀ = glsPStar Wtilde Rt dn := by
  unfold glsPStar
  rw [Matrix.transpose_sub, Matrix.transpose_smul, glsRestrProj_transpose,
    annihilatorMatrix_transpose]

theorem glsPStar_trace
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)]
    (hdf : (Fintype.card N : ℝ) - Fintype.card p ≠ 0) :
    let dn := (Fintype.card q : ℝ) / ((Fintype.card N : ℝ) - Fintype.card p)
    (glsPStar Wtilde Rt dn).trace = 0 := by
  intro dn
  unfold glsPStar
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, glsRestrProj_trace,
    annihilatorMatrix_trace]
  dsimp only [dn]
  rw [div_mul_cancel₀ _ hdf, sub_self]

theorem glsPStar_sq
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ) (dn : ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    glsPStar Wtilde Rt dn * glsPStar Wtilde Rt dn =
      glsRestrProj Wtilde Rt + (dn ^ 2) • annihilatorMatrix Wtilde := by
  unfold glsPStar
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    glsRestrProj_idempotent,
    Matrix.mul_smul, glsRestrProj_mul_annihilator, smul_zero,
    Matrix.smul_mul, annihilator_mul_glsRestrProj, smul_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, annihilatorMatrix_idempotent, ← sq]
  abel

theorem glsPStar_sq_trace
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)]
    (hdf : (Fintype.card N : ℝ) - Fintype.card p ≠ 0) :
    let dn := (Fintype.card q : ℝ) / ((Fintype.card N : ℝ) - Fintype.card p)
    (glsPStar Wtilde Rt dn * glsPStar Wtilde Rt dn).trace =
      (Fintype.card q : ℝ) * (1 + dn) := by
  intro dn
  rw [glsPStar_sq, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    glsRestrProj_trace, annihilatorMatrix_trace]
  dsimp only [dn]
  field_simp [hdf]

end GLSProjections

/-! ### Spectral Norm and Lemma A.6 (`lem:triang`) -/

section SpectralNormAndTriang

/-- Spectral (Euclidean operator) norm of a real matrix `A : Matrix α β ℝ`. -/
noncomputable def spectralNorm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

lemma spectralNorm_nonneg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) :
    0 ≤ spectralNorm A :=
  ContinuousLinearMap.opNorm_nonneg _

lemma euclidean_mulVec_norm_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) (v : EuclideanSpace ℝ β) :
    ‖(Matrix.toEuclideanLin A) v‖ ≤ spectralNorm A * ‖v‖ :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm v

lemma spectralNorm_le_of_mulVec_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α β ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℝ β, ‖(Matrix.toEuclideanLin A) v‖ ≤ C * ‖v‖) :
    spectralNorm A ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC h

lemma spectralNorm_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    spectralNorm (0 : Matrix α β ℝ) = 0 := by
  unfold spectralNorm
  simp

lemma spectralNorm_add_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A B : Matrix α β ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  refine spectralNorm_le_of_mulVec_le (add_nonneg (spectralNorm_nonneg A) (spectralNorm_nonneg B))
    fun v => ?_
  have hlin : (Matrix.toEuclideanLin (A + B)) v =
      (Matrix.toEuclideanLin A) v + (Matrix.toEuclideanLin B) v := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hlin, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (euclidean_mulVec_norm_le A v)
    (euclidean_mulVec_norm_le B v))

lemma spectralNorm_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  refine spectralNorm_le_of_mulVec_le (mul_nonneg (spectralNorm_nonneg A) (spectralNorm_nonneg B))
    fun v => ?_
  have hlin : (Matrix.toEuclideanLin (A * B)) v =
      (Matrix.toEuclideanLin A) ((Matrix.toEuclideanLin B) v) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hlin, mul_assoc]
  exact (euclidean_mulVec_norm_le A _).trans
    (mul_le_mul_of_nonneg_left (euclidean_mulVec_norm_le B v) (spectralNorm_nonneg A))

/-- Euclidean norm squared of a vector in `EuclideanSpace ℝ α` as a sum of squares. -/
lemma euclidean_norm_sq {α : Type*} [Fintype α] (v : EuclideanSpace ℝ α) :
    ‖v‖ ^ 2 = ∑ i : α, (v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

lemma dotProduct_mulVec_self_eq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℝ) :
    dotProduct (A *ᵥ x) (A *ᵥ x) = dotProduct x ((Aᵀ * A) *ᵥ x) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

lemma quadForm_nonneg_of_symm_idempotent {α : Type*} [Fintype α]
    {P : Matrix α α ℝ} (hT : Pᵀ = P) (hI : P * P = P) (x : α → ℝ) :
    0 ≤ dotProduct x (P *ᵥ x) := by
  have h : dotProduct x (P *ᵥ x) = dotProduct (P *ᵥ x) (P *ᵥ x) := by
    rw [dotProduct_mulVec_self_eq, hT, hI]
  rw [h]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Spectral norm bound for `P* = P*_{C⁻¹W} - d_n (I - P_{C⁻¹W})`: `‖P*‖₂ ≤ max 1 |d_n|`. -/
theorem glsPStar_spectralNorm_le {N p q : Type*}
    [Fintype N] [Fintype p] [Fintype q]
    [DecidableEq N] [DecidableEq p] [DecidableEq q]
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ) (dn : ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)] :
    spectralNorm (glsPStar Wtilde Rt dn) ≤ max 1 |dn| := by
  have hM : 0 ≤ max (1 : ℝ) |dn| := le_trans zero_le_one (le_max_left _ _)
  refine spectralNorm_le_of_mulVec_le hM fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow]
  have hPsq : (glsPStar Wtilde Rt dn)ᵀ * glsPStar Wtilde Rt dn =
      glsRestrProj Wtilde Rt + (dn ^ 2) • annihilatorMatrix Wtilde := by
    rw [glsPStar_transpose, glsPStar_sq]
  have hnorm_Pstar : ‖(Matrix.toEuclideanLin (glsPStar Wtilde Rt dn)) v‖ ^ 2 =
      dotProduct v.ofLp ((glsRestrProj Wtilde Rt) *ᵥ v.ofLp) +
      dn ^ 2 * dotProduct v.ofLp ((annihilatorMatrix Wtilde) *ᵥ v.ofLp) := by
    rw [euclidean_norm_sq]
    have h1 : ∑ i : N, ((Matrix.toEuclideanLin (glsPStar Wtilde Rt dn)) v).ofLp i ^ 2 =
        dotProduct (glsPStar Wtilde Rt dn *ᵥ v.ofLp) (glsPStar Wtilde Rt dn *ᵥ v.ofLp) := by
      simp [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sq]
    rw [h1, dotProduct_mulVec_self_eq, hPsq,
      Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hQ1_nonneg : 0 ≤ dotProduct v.ofLp (glsRestrProj Wtilde Rt *ᵥ v.ofLp) :=
    quadForm_nonneg_of_symm_idempotent (glsRestrProj_transpose Wtilde Rt)
      (glsRestrProj_idempotent Wtilde Rt) v.ofLp
  have hQ2_nonneg : 0 ≤ dotProduct v.ofLp (annihilatorMatrix Wtilde *ᵥ v.ofLp) :=
    quadForm_nonneg_of_symm_idempotent (annihilatorMatrix_transpose Wtilde)
      (annihilatorMatrix_idempotent Wtilde) v.ofLp
  have hsum_le : dotProduct v.ofLp (glsRestrProj Wtilde Rt *ᵥ v.ofLp) +
      dotProduct v.ofLp (annihilatorMatrix Wtilde *ᵥ v.ofLp) ≤ ‖v‖ ^ 2 := by
    let Q := glsRestrProj Wtilde Rt + annihilatorMatrix Wtilde
    have hQ_idem : Q * Q = Q := by
      dsimp only [Q]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        glsRestrProj_idempotent, annihilatorMatrix_idempotent,
        glsRestrProj_mul_annihilator, annihilator_mul_glsRestrProj, add_zero, zero_add]
    have hQ_symm : Qᵀ = Q := by
      dsimp only [Q]
      rw [Matrix.transpose_add, glsRestrProj_transpose, annihilatorMatrix_transpose]
    have hIsubQ_nonneg : 0 ≤ dotProduct v.ofLp (((1 : Matrix N N ℝ) - Q) *ᵥ v.ofLp) := by
      have hidem : ((1 : Matrix N N ℝ) - Q) * ((1 : Matrix N N ℝ) - Q) = 1 - Q := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hQ_idem]
        abel
      have hsym : ((1 : Matrix N N ℝ) - Q)ᵀ = 1 - Q := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, hQ_symm]
      exact quadForm_nonneg_of_symm_idempotent hsym hidem v.ofLp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hIsubQ_nonneg
    have hv : dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
      rw [euclidean_norm_sq]
      simp [dotProduct, sq]
    have hQv : dotProduct v.ofLp (Q *ᵥ v.ofLp) =
        dotProduct v.ofLp (glsRestrProj Wtilde Rt *ᵥ v.ofLp) +
        dotProduct v.ofLp (annihilatorMatrix Wtilde *ᵥ v.ofLp) := by
      dsimp only [Q]
      rw [Matrix.add_mulVec, dotProduct_add]
    linarith
  have h1_le : (1 : ℝ) ≤ (max 1 |dn|) ^ 2 := by
    have : (1 : ℝ) ≤ max 1 |dn| := le_max_left _ _
    nlinarith
  have hd_le : dn ^ 2 ≤ (max 1 |dn|) ^ 2 := by
    rw [← sq_abs dn]
    have : |dn| ≤ max 1 |dn| := le_max_right _ _
    nlinarith [abs_nonneg dn]
  rw [hnorm_Pstar]
  calc
    dotProduct v.ofLp (glsRestrProj Wtilde Rt *ᵥ v.ofLp) +
        dn ^ 2 * dotProduct v.ofLp (annihilatorMatrix Wtilde *ᵥ v.ofLp)
      ≤ (max 1 |dn|) ^ 2 * dotProduct v.ofLp (glsRestrProj Wtilde Rt *ᵥ v.ofLp) +
        (max 1 |dn|) ^ 2 * dotProduct v.ofLp (annihilatorMatrix Wtilde *ᵥ v.ofLp) := by
          gcongr
          · nlinarith
    _ = (max 1 |dn|) ^ 2 * (dotProduct v.ofLp (glsRestrProj Wtilde Rt *ᵥ v.ofLp) +
        dotProduct v.ofLp (annihilatorMatrix Wtilde *ᵥ v.ofLp)) := by ring
    _ ≤ (max 1 |dn|) ^ 2 * ‖v‖ ^ 2 := by
          gcongr

/-- **Submatrix operator-norm bound**: restricting row and column indices via injections
cannot increase the spectral norm. -/
lemma spectralNorm_submatrix_le {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (A : Matrix α β ℝ) (f : α' → α) (g : β' → β)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    spectralNorm (A.submatrix f g) ≤ spectralNorm A := by
  refine spectralNorm_le_of_mulVec_le (spectralNorm_nonneg A) fun v => ?_
  classical
  let w : EuclideanSpace ℝ β :=
    WithLp.toLp 2 (fun b => if h : ∃ b', g b' = b then v.ofLp (Classical.choose h) else 0)
  have hw_norm_sq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [euclidean_norm_sq, euclidean_norm_sq]
    have hsum : ∑ b : β, (w.ofLp b) ^ 2 =
        ∑ b ∈ Finset.univ.image g, (w.ofLp b) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      have hnot : ¬ ∃ b', g b' = b := by
        rintro ⟨b', rfl⟩
        exact hb (Finset.mem_image_of_mem g (Finset.mem_univ b'))
      simp [w, hnot]
    rw [hsum, Finset.sum_image (fun x _ y _ hxy => hg hxy)]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have hex : ∃ x, g x = g b' := ⟨b', rfl⟩
    have hch : Classical.choose hex = b' := hg (Classical.choose_spec hex)
    simp [w, hex, hch]
  have hw_norm : ‖w‖ = ‖v‖ := by
    have h1 := congr_arg Real.sqrt hw_norm_sq
    simpa [Real.sqrt_sq (norm_nonneg _)] using h1
  have hmul_eq : ∀ a' : α',
      ((Matrix.toEuclideanLin (A.submatrix f g)) v).ofLp a' =
      ((Matrix.toEuclideanLin A) w).ofLp (f a') := by
    intro a'
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply]
    have hsum : ∑ b : β, A (f a') b * w.ofLp b =
        ∑ b ∈ Finset.univ.image g, A (f a') b * w.ofLp b := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      have hnot : ¬ ∃ b', g b' = b := by
        rintro ⟨b', rfl⟩
        exact hb (Finset.mem_image_of_mem g (Finset.mem_univ b'))
      simp [w, hnot]
    rw [hsum, Finset.sum_image (fun x _ y _ hxy => hg hxy)]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have hex : ∃ x, g x = g b' := ⟨b', rfl⟩
    have hch : Classical.choose hex = b' := hg (Classical.choose_spec hex)
    simp [w, hex, hch]
  have hout_sq : ‖(Matrix.toEuclideanLin (A.submatrix f g)) v‖ ^ 2 ≤
      ‖(Matrix.toEuclideanLin A) w‖ ^ 2 := by
    rw [euclidean_norm_sq, euclidean_norm_sq]
    simp_rw [hmul_eq]
    rw [← Finset.sum_image (f := fun a => (((Matrix.toEuclideanLin A) w).ofLp a) ^ 2)
      (g := f) (fun x _ y _ hxy => hf hxy)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hout : ‖(Matrix.toEuclideanLin (A.submatrix f g)) v‖ ≤ ‖(Matrix.toEuclideanLin A) w‖ := by
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin (A.submatrix f g)) v),
      norm_nonneg ((Matrix.toEuclideanLin A) w)]
  calc
    ‖(Matrix.toEuclideanLin (A.submatrix f g)) v‖
      ≤ ‖(Matrix.toEuclideanLin A) w‖ := hout
    _ ≤ spectralNorm A * ‖w‖ := euclidean_mulVec_norm_le A w
    _ = spectralNorm A * ‖v‖ := by rw [hw_norm]

/-- **Lemma A.6 (`lem:triang`)**: For any `(nT) × (nT)` block matrix `A` with `T × T` blocks,
its strictly upper block-triangular truncation satisfies
`‖𝒯₊(A)‖₂ ≤ ⌈log₂ n⌉ · ‖A‖₂`. -/
theorem upperBlockTriang_spectralNorm_le {T : ℕ} :
    ∀ (n : ℕ) (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ),
      spectralNorm (upperBlockTriang A) ≤ (Nat.clog 2 n : ℝ) * spectralNorm A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A
    by_cases hn : n ≤ 1
    · have hU0 : upperBlockTriang A = 0 := by
        ext p q
        simp only [upperBlockTriang_apply, Matrix.zero_apply, ite_eq_right_iff]
        intro hlt
        omega
      rw [hU0, spectralNorm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (spectralNorm_nonneg A)
    · push Not at hn
      set n₁ : ℕ := n / 2 with hn₁_def
      set n₂ : ℕ := n - n₁ with hn₂_def
      have hn₁_lt : n₁ < n := Nat.div_lt_self (by omega) (by omega)
      have hn₂_lt : n₂ < n := by omega
      have hclog_eq : Nat.clog 2 n = Nat.clog 2 n₂ + 1 := by
        have hdiv : (n + 2 - 1) / 2 = n₂ := by omega
        rw [Nat.clog_of_one_lt (by omega) hn, hdiv]
      have hclog₁_le : Nat.clog 2 n₁ ≤ Nat.clog 2 n₂ := by
        exact Nat.clog_mono_right 2 (by omega)
      let f₁ : Fin n₁ × Fin T → Fin n × Fin T := fun p => (⟨p.1.val, by omega⟩, p.2)
      let f₂ : Fin n₂ × Fin T → Fin n × Fin T := fun p => (⟨n₁ + p.1.val, by omega⟩, p.2)
      have hf₁ : Function.Injective f₁ := by
        intro p q h
        exact Prod.ext (Fin.ext (congr_arg (fun x : Fin n × Fin T => x.1.val) h))
          (congr_arg (fun x : Fin n × Fin T => x.2) h)
      have hf₂ : Function.Injective f₂ := by
        intro p q h
        have h1 : n₁ + p.1.val = n₁ + q.1.val :=
          congr_arg (fun x : Fin n × Fin T => x.1.val) h
        exact Prod.ext (Fin.ext (by omega)) (congr_arg (fun x : Fin n × Fin T => x.2) h)
      let A₁₁ : Matrix (Fin n₁ × Fin T) (Fin n₁ × Fin T) ℝ := A.submatrix f₁ f₁
      let A₂₂ : Matrix (Fin n₂ × Fin T) (Fin n₂ × Fin T) ℝ := A.submatrix f₂ f₂
      let A₁₂ : Matrix (Fin n₁ × Fin T) (Fin n₂ × Fin T) ℝ := A.submatrix f₁ f₂
      let D : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ := fun p q =>
        if (p.1.val < n₁ ∧ q.1.val < n₁ ∨ n₁ ≤ p.1.val ∧ n₁ ≤ q.1.val) ∧ p.1 < q.1 then
          A p q else 0
      let R : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ := fun p q =>
        if p.1.val < n₁ ∧ n₁ ≤ q.1.val then A p q else 0
      have hdecomp : upperBlockTriang A = D + R := by
        ext p q
        simp only [upperBlockTriang_apply, Matrix.add_apply, D, R]
        by_cases hp : p.1.val < n₁ <;> by_cases hq : q.1.val < n₁
        · have hnq : ¬ n₁ ≤ q.1.val := not_le.mpr hq
          by_cases hlt : p.1 < q.1 <;> simp [hp, hq, hnq, hlt]
        · have hqge : n₁ ≤ q.1.val := le_of_not_gt hq
          have hlt : p.1 < q.1 := Fin.lt_def.mpr (by omega)
          have hnp : ¬ n₁ ≤ p.1.val := not_le.mpr hp
          simp [hp, hq, hqge, hlt, hnp]
        · have hpge : n₁ ≤ p.1.val := le_of_not_gt hp
          have hnotlt : ¬ p.1 < q.1 := by
            intro hlt
            have := Fin.lt_def.mp hlt
            omega
          simp [hp, hq, hpge, hnotlt]
        · have hpge : n₁ ≤ p.1.val := le_of_not_gt hp
          have hqge : n₁ ≤ q.1.val := le_of_not_gt hq
          by_cases hlt : p.1 < q.1 <;> simp [hp, hq, hpge, hqge, hlt]
      have hD_le : spectralNorm D ≤
          max (spectralNorm (upperBlockTriang A₁₁)) (spectralNorm (upperBlockTriang A₂₂)) := by
        set M := max (spectralNorm (upperBlockTriang A₁₁)) (spectralNorm (upperBlockTriang A₂₂))
        have hM_nonneg : 0 ≤ M := le_trans (spectralNorm_nonneg _) (le_max_left _ _)
        refine spectralNorm_le_of_mulVec_le hM_nonneg fun v => ?_
        let v₁ : EuclideanSpace ℝ (Fin n₁ × Fin T) := WithLp.toLp 2 (fun p => v.ofLp (f₁ p))
        let v₂ : EuclideanSpace ℝ (Fin n₂ × Fin T) := WithLp.toLp 2 (fun p => v.ofLp (f₂ p))
        have hv_split : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [euclidean_norm_sq, euclidean_norm_sq, euclidean_norm_sq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun p : Fin n × Fin T => p.1.val < n₁)]
          congr 1
          · refine Finset.sum_bij (fun p _ => f₁ p) ?_ ?_ ?_ ?_
            · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.isLt⟩
            · intro _ _ _ _ h; exact hf₁ h
            · intro p hp
              have hlt := (Finset.mem_filter.mp hp).2
              exact ⟨(⟨p.1.val, hlt⟩, p.2), Finset.mem_univ _, rfl⟩
            · intro p _; rfl
          · refine Finset.sum_bij (fun p _ => f₂ p) ?_ ?_ ?_ ?_
            · intro p _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f₂]; omega⟩
            · intro _ _ _ _ h; exact hf₂ h
            · intro p hp
              have hge : n₁ ≤ p.1.val := not_lt.mp (Finset.mem_filter.mp hp).2
              refine ⟨(⟨p.1.val - n₁, by omega⟩, p.2), Finset.mem_univ _, ?_⟩
              exact Prod.ext (Fin.ext (by dsimp [f₂]; omega)) rfl
            · intro p _; rfl
        have hDv_split : ‖(Matrix.toEuclideanLin D) v‖ ^ 2 =
            ‖(Matrix.toEuclideanLin (upperBlockTriang A₁₁)) v₁‖ ^ 2 +
            ‖(Matrix.toEuclideanLin (upperBlockTriang A₂₂)) v₂‖ ^ 2 := by
          rw [euclidean_norm_sq, euclidean_norm_sq, euclidean_norm_sq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun p : Fin n × Fin T => p.1.val < n₁)]
          congr 1
          · refine (Finset.sum_bij (fun p _ => f₁ p) ?_ ?_ ?_ ?_).symm
            · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.isLt⟩
            · intro _ _ _ _ h; exact hf₁ h
            · intro p hp
              have hlt := (Finset.mem_filter.mp hp).2
              exact ⟨(⟨p.1.val, hlt⟩, p.2), Finset.mem_univ _, rfl⟩
            · intro p _
              congr 1
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun q : Fin n × Fin T => q.1.val < n₁)]
              have hsecond : ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin T => ¬ q.1.val < n₁),
                  D (f₁ p) q * v.ofLp q = 0 := by
                refine Finset.sum_eq_zero fun q hq => ?_
                have hqge := (Finset.mem_filter.mp hq).2
                have hp1 : (f₁ p).1.val < n₁ := p.1.isLt
                have hnp1 : ¬ n₁ ≤ (f₁ p).1.val := not_le.mpr hp1
                simp [D, hqge, hnp1]
              rw [hsecond, add_zero]
              refine Finset.sum_bij (fun q _ => f₁ q) ?_ ?_ ?_ ?_
              · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.isLt⟩
              · intro _ _ _ _ h; exact hf₁ h
              · intro q hq
                have hlt := (Finset.mem_filter.mp hq).2
                exact ⟨(⟨q.1.val, hlt⟩, q.2), Finset.mem_univ _, rfl⟩
              · intro q _
                have hp1 : (f₁ p).1.val < n₁ := p.1.isLt
                have hq1 : (f₁ q).1.val < n₁ := q.1.isLt
                have hlt_iff : p.1 < q.1 ↔ (f₁ p).1 < (f₁ q).1 := by
                  rw [Fin.lt_def, Fin.lt_def]
                simp only [upperBlockTriang_apply, D, A₁₁, Matrix.submatrix_apply, hp1, hq1,
                  and_self, true_or, true_and, hlt_iff, v₁]
          · refine (Finset.sum_bij (fun p _ => f₂ p) ?_ ?_ ?_ ?_).symm
            · intro p _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f₂]; omega⟩
            · intro _ _ _ _ h; exact hf₂ h
            · intro p hp
              have hge : n₁ ≤ p.1.val := not_lt.mp (Finset.mem_filter.mp hp).2
              refine ⟨(⟨p.1.val - n₁, by omega⟩, p.2), Finset.mem_univ _, ?_⟩
              exact Prod.ext (Fin.ext (by dsimp [f₂]; omega)) rfl
            · intro p _
              congr 1
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun q : Fin n × Fin T => q.1.val < n₁)]
              have hfirst : ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin T => q.1.val < n₁),
                  D (f₂ p) q * v.ofLp q = 0 := by
                refine Finset.sum_eq_zero fun q hq => ?_
                have hqlt := (Finset.mem_filter.mp hq).2
                have hpge : ¬ (f₂ p).1.val < n₁ := by dsimp [f₂]; omega
                have hnqge : ¬ n₁ ≤ q.1.val := not_le.mpr hqlt
                simp [D, hpge, hnqge]
              rw [hfirst, zero_add]
              refine Finset.sum_bij (fun q _ => f₂ q) ?_ ?_ ?_ ?_
              · intro q _
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f₂]; omega⟩
              · intro _ _ _ _ h; exact hf₂ h
              · intro q hq
                have hge : n₁ ≤ q.1.val := not_lt.mp (Finset.mem_filter.mp hq).2
                refine ⟨(⟨q.1.val - n₁, by omega⟩, q.2), Finset.mem_univ _, ?_⟩
                exact Prod.ext (Fin.ext (by dsimp [f₂]; omega)) rfl
              · intro q _
                have hp2 : n₁ ≤ (f₂ p).1.val := by dsimp [f₂]; omega
                have hq2 : n₁ ≤ (f₂ q).1.val := by dsimp [f₂]; omega
                have hlt_iff : p.1 < q.1 ↔ (f₂ p).1 < (f₂ q).1 := by
                  rw [Fin.lt_def, Fin.lt_def]
                  dsimp [f₂]
                  omega
                simp only [upperBlockTriang_apply, D, A₂₂, Matrix.submatrix_apply, hp2, hq2,
                  and_self, or_true, true_and, hlt_iff, v₂]
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg _)), mul_pow,
          hDv_split, ← hv_split, mul_add]
        have h1 : ‖(Matrix.toEuclideanLin (upperBlockTriang A₁₁)) v₁‖ ^ 2 ≤ M ^ 2 * ‖v₁‖ ^ 2 := by
          have hb := euclidean_mulVec_norm_le (upperBlockTriang A₁₁) v₁
          have hle : spectralNorm (upperBlockTriang A₁₁) ≤ M := le_max_left _ _
          have hb' : ‖(Matrix.toEuclideanLin (upperBlockTriang A₁₁)) v₁‖ ≤ M * ‖v₁‖ :=
            hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
          nlinarith [norm_nonneg ((Matrix.toEuclideanLin (upperBlockTriang A₁₁)) v₁),
            mul_nonneg hM_nonneg (norm_nonneg v₁)]
        have h2 : ‖(Matrix.toEuclideanLin (upperBlockTriang A₂₂)) v₂‖ ^ 2 ≤ M ^ 2 * ‖v₂‖ ^ 2 := by
          have hb := euclidean_mulVec_norm_le (upperBlockTriang A₂₂) v₂
          have hle : spectralNorm (upperBlockTriang A₂₂) ≤ M := le_max_right _ _
          have hb' : ‖(Matrix.toEuclideanLin (upperBlockTriang A₂₂)) v₂‖ ≤ M * ‖v₂‖ :=
            hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
          nlinarith [norm_nonneg ((Matrix.toEuclideanLin (upperBlockTriang A₂₂)) v₂),
            mul_nonneg hM_nonneg (norm_nonneg v₂)]
        linarith
      have hR_le : spectralNorm R ≤ spectralNorm A₁₂ := by
        refine spectralNorm_le_of_mulVec_le (spectralNorm_nonneg A₁₂) fun v => ?_
        let v₂ : EuclideanSpace ℝ (Fin n₂ × Fin T) := WithLp.toLp 2 (fun p => v.ofLp (f₂ p))
        have hv₂_le : ‖v₂‖ ≤ ‖v‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), euclidean_norm_sq, euclidean_norm_sq]
          rw [← Finset.sum_image (f := fun p => (v.ofLp p) ^ 2) (g := f₂)
            (fun _ _ _ _ h => hf₂ h)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        have hRv_eq : ‖(Matrix.toEuclideanLin R) v‖ ^ 2 =
            ‖(Matrix.toEuclideanLin A₁₂) v₂‖ ^ 2 := by
          rw [euclidean_norm_sq, euclidean_norm_sq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun p : Fin n × Fin T => p.1.val < n₁)]
          have hzero : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin T => ¬ p.1.val < n₁),
              (((Matrix.toEuclideanLin R) v).ofLp p) ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have hnp := (Finset.mem_filter.mp hp).2
            have h0 : ((Matrix.toEuclideanLin R) v).ofLp p = 0 := by
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
              refine Finset.sum_eq_zero fun q _ => ?_
              simp [R, hnp]
            simp [h0]
          rw [hzero, add_zero]
          refine (Finset.sum_bij (fun p _ => f₁ p) ?_ ?_ ?_ ?_).symm
          · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.isLt⟩
          · intro _ _ _ _ h; exact hf₁ h
          · intro p hp
            have hlt := (Finset.mem_filter.mp hp).2
            exact ⟨(⟨p.1.val, hlt⟩, p.2), Finset.mem_univ _, rfl⟩
          · intro p _
            congr 1
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun q : Fin n × Fin T => q.1.val < n₁)]
            have hfirst : ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin T => q.1.val < n₁),
                R (f₁ p) q * v.ofLp q = 0 := by
              refine Finset.sum_eq_zero fun q hq => ?_
              have hqlt := (Finset.mem_filter.mp hq).2
              have hnqge : ¬ n₁ ≤ q.1.val := not_le.mpr hqlt
              simp [R, hnqge]
            rw [hfirst, zero_add]
            refine Finset.sum_bij (fun q _ => f₂ q) ?_ ?_ ?_ ?_
            · intro q _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f₂]; omega⟩
            · intro _ _ _ _ h; exact hf₂ h
            · intro q hq
              have hge : n₁ ≤ q.1.val := not_lt.mp (Finset.mem_filter.mp hq).2
              refine ⟨(⟨q.1.val - n₁, by omega⟩, q.2), Finset.mem_univ _, ?_⟩
              exact Prod.ext (Fin.ext (by dsimp [f₂]; omega)) rfl
            · intro q _
              have hp1 : (f₁ p).1.val < n₁ := p.1.isLt
              have hq2 : n₁ ≤ (f₂ q).1.val := by dsimp [f₂]; omega
              simp only [R, A₁₂, Matrix.submatrix_apply, hp1, hq2, and_self, ↓reduceIte, v₂]
        have hRv_norm : ‖(Matrix.toEuclideanLin R) v‖ = ‖(Matrix.toEuclideanLin A₁₂) v₂‖ := by
          have := congr_arg Real.sqrt hRv_eq
          simpa [Real.sqrt_sq (norm_nonneg _)] using this
        rw [hRv_norm]
        exact (euclidean_mulVec_norm_le A₁₂ v₂).trans
          (mul_le_mul_of_nonneg_left hv₂_le (spectralNorm_nonneg A₁₂))
      have hA₁₁_le : spectralNorm A₁₁ ≤ spectralNorm A :=
        spectralNorm_submatrix_le A f₁ f₁ hf₁ hf₁
      have hA₂₂_le : spectralNorm A₂₂ ≤ spectralNorm A :=
        spectralNorm_submatrix_le A f₂ f₂ hf₂ hf₂
      have hA₁₂_le : spectralNorm A₁₂ ≤ spectralNorm A :=
        spectralNorm_submatrix_le A f₁ f₂ hf₁ hf₂
      have hIH₁ : spectralNorm (upperBlockTriang A₁₁) ≤ (Nat.clog 2 n₂ : ℝ) * spectralNorm A := by
        calc
          spectralNorm (upperBlockTriang A₁₁)
            ≤ (Nat.clog 2 n₁ : ℝ) * spectralNorm A₁₁ := ih n₁ hn₁_lt A₁₁
          _ ≤ (Nat.clog 2 n₂ : ℝ) * spectralNorm A :=
              mul_le_mul (Nat.cast_le.mpr hclog₁_le) hA₁₁_le (spectralNorm_nonneg _)
                (Nat.cast_nonneg _)
      have hIH₂ : spectralNorm (upperBlockTriang A₂₂) ≤ (Nat.clog 2 n₂ : ℝ) * spectralNorm A := by
        calc
          spectralNorm (upperBlockTriang A₂₂)
            ≤ (Nat.clog 2 n₂ : ℝ) * spectralNorm A₂₂ := ih n₂ hn₂_lt A₂₂
          _ ≤ (Nat.clog 2 n₂ : ℝ) * spectralNorm A :=
              mul_le_mul_of_nonneg_left hA₂₂_le (Nat.cast_nonneg _)
      calc
        spectralNorm (upperBlockTriang A)
          = spectralNorm (D + R) := by rw [hdecomp]
        _ ≤ spectralNorm D + spectralNorm R := spectralNorm_add_le D R
        _ ≤ max (spectralNorm (upperBlockTriang A₁₁)) (spectralNorm (upperBlockTriang A₂₂)) +
              spectralNorm A₁₂ := add_le_add hD_le hR_le
        _ ≤ (Nat.clog 2 n₂ : ℝ) * spectralNorm A + spectralNorm A :=
              add_le_add (max_le hIH₁ hIH₂) hA₁₂_le
        _ = (Nat.clog 2 n : ℝ) * spectralNorm A := by
              rw [hclog_eq, Nat.cast_add, Nat.cast_one]
              ring

end SpectralNormAndTriang

end FixedEffects
