import FixedEffects.AsymptoticNormality
import FixedEffects.MatrixPerturbation

/-!
# Martingale Conditional Variance & Lyapunov Moment Bounds (Lemma A.7 Internals)

Formalizes the deterministic inequalities and conditional moment bounds used to verify
Conditions (a) and (b) of Lemma A.7 (`lem:asymnorm`, lines 1250–1271 of the paper):

* **Deterministic Cauchy–Schwarz & Matrix Norm Bounds**:
  - `abs_quadForm_le_frobNorm_mul_normSq`: `|vᵀ B v| ≤ ‖B‖_F · ‖v‖₂²`.
  - `abs_trace_le_sqrt_card_mul_frobNorm`: `|tr(B)| ≤ √T · ‖B‖_F`.
  - `abs_mdaDiagTerm_le`: `|a_i| ≤ ‖A_{ii}‖_F (‖ε*ᵢ‖₂² + √T)`.
  - `frobNormSq_diagBlock_le`: `‖A_{ii}‖_F² ≤ T ‖A‖₂²`.
  - `sum_frobNormSq_offDiag_row_le`: `∑_{j < i} ‖A_{ij}‖_F² ≤ T ‖A‖₂²`.
  - `sum_i_sum_lt_frobNormSq_le_half`: `∑ᵢ ∑_{j < i} ‖A_{ij}‖_F² ≤ (1/2) tr(A²)`.
  - `frobNormSq_mul_le_frobNormSq_mul`: `‖X Y‖_F² ≤ ‖X‖_F² ‖Y‖_F²`.
* **$c_r$-Inequality & Lyapunov Indicator Bound**:
  - `rpow_add_le_two_rpow_mul` / `abs_add_rpow_le`: `|x + y|^p ≤ 2^(p-1) (|x|^p + |y|^p)`.
  - `indicator_sq_le_rpow_div`: `1{|x| > ε} x² ≤ |x|^(2+δ) / ε^δ`.
* **General Quadratic-Form Variance Upper Bound**:
  - `quadFormCumulantVar_le_of_fourth_moment`: `ν_Q² ≤ (C₂ + 2) q⁻¹ tr(Q²)`.
  - `quadFormCumulantVar_TB_le`: `16 · ν_{UUᵀ}² ≤ 8 (C₂ + 2) ⌈log₂ n⌉² ‖A‖₂² tr(A²)`.
  - `quadFormCumulantVar_denom_le`: `Var(D_n | W) ≤ (C₂ + 2) / m_n`.
* **Discharging `hCondVar_bound` and `hLind_bound` of Lemma A.7**:
  - `condVar_L2_bound_from_TA_TB`: derives the `O((⌈log₂ n⌉² / q_n) / c²)` truncated L² bound
    for Condition (a) with explicit constant `C₃ = 32 B² C₁² C_A + 16 (C₂ + 2) B² C_A`.
  - `pastVec_fourth_moment_sum_le`: exact `(C₂ + 3) (∑_{j < i} ‖A_{ij}‖_F²)²` fourth-moment
    algebraic bound for `‖h_i‖₂⁴`.
  - `lyapunov_L1_bound_from_moments`: derives the `O(1 / (ε^δ q_n^(δ/2) c^(1 + δ/2)))` truncated
    L¹ bound for Condition (b) with explicit constant `C₇`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix BigOperators Topology ENNReal
open Matrix HansenEconometrics

namespace FixedEffects

/-! ### Deterministic Cauchy–Schwarz & Block-Frobenius Bounds -/

section DeterministicMatrixBounds

/-- Signed Cauchy–Schwarz inequality for `dotProduct` on `EuclideanSpace`. -/
lemma abs_dotProduct_le_euclidean_norm_mul {α : Type*} [Fintype α]
    (u v : EuclideanSpace ℝ α) :
    |dotProduct u.ofLp v.ofLp| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le.mpr ⟨?_, dotProduct_le_euclidean_norm_mul u v⟩
  have h := dotProduct_le_euclidean_norm_mul (-u) v
  have hneg : dotProduct (-u).ofLp v.ofLp = -dotProduct u.ofLp v.ofLp := by
    simp [dotProduct]
  rw [hneg, norm_neg] at h
  linarith

/-- Cauchy–Schwarz quadratic form bound: `|vᵀ B v| ≤ ‖B‖_F · ‖v‖₂²`. -/
lemma abs_quadForm_le_frobNorm_mul_normSq {α : Type*} [Fintype α]
    (B : Matrix α α ℝ) (v : α → ℝ) :
    |quadForm B v| ≤ Real.sqrt (frobNormSq B) * dotProduct v v := by
  let x : α × α → ℝ := fun p => B p.1 p.2
  let y : α × α → ℝ := fun p => v p.1 * v p.2
  have hq : quadForm B v = dotProduct x y := by
    rw [quadForm_eq_sum]
    simp only [dotProduct, Fintype.sum_prod_type, x, y]
  have hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (α × α))‖ = Real.sqrt (frobNormSq B) := by
    have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (α × α))‖ ^ 2 = frobNormSq B := by
      rw [euclidean_norm_sq]; unfold frobNormSq; rw [Fintype.sum_prod_type]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hvv : 0 ≤ dotProduct v v := by
    unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hy : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (α × α))‖ = dotProduct v v := by
    have hsq : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (α × α))‖ ^ 2 = (dotProduct v v) ^ 2 := by
      rw [euclidean_norm_sq, Fintype.sum_prod_type]
      simp only [y, mul_pow]
      unfold dotProduct
      simp only [← sq]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hvv]
  rw [hq]
  have hcs := abs_dotProduct_le_euclidean_norm_mul (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa only [hx, hy] using hcs

/-- Cauchy–Schwarz trace bound: `|tr(B)| ≤ √|α| · ‖B‖_F`. -/
lemma abs_trace_le_sqrt_card_mul_frobNorm {α : Type*} [Fintype α]
    (B : Matrix α α ℝ) :
    |B.trace| ≤ Real.sqrt (Fintype.card α : ℝ) * Real.sqrt (frobNormSq B) := by
  let x : α → ℝ := fun _ => 1
  let y : α → ℝ := fun i => B i i
  have htr : B.trace = dotProduct x y := by
    simp [Matrix.trace, Matrix.diag_apply, dotProduct, x, y]
  have hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ α)‖ = Real.sqrt (Fintype.card α : ℝ) := by
    have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ α)‖ ^ 2 = (Fintype.card α : ℝ) := by
      rw [euclidean_norm_sq]; simp [x]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hy_le : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ α)‖ ≤ Real.sqrt (frobNormSq B) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [euclidean_norm_sq]
    unfold frobNormSq
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (f := fun j => (B i j) ^ 2)
      (fun j _ => sq_nonneg (B i j)) (Finset.mem_univ i)
  rw [htr]
  have hcs := abs_dotProduct_le_euclidean_norm_mul (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [hx] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hy_le (Real.sqrt_nonneg _))

/-- Pointwise bound on the diagonal MDA term `a_i = ε*ᵢᵀ Aᵢᵢ ε*ᵢ - tr(Aᵢᵢ)` (Lemma A.7):
`|a_i| ≤ ‖Aᵢᵢ‖_F · (‖ε*ᵢ‖₂² + √T)`. -/
lemma abs_mdaDiagTerm_le {n T : ℕ}
    (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (e : Fin n → Fin T → ℝ) (i : Fin n) :
    |mdaDiagTerm A e i| ≤
      Real.sqrt (frobNormSq (diagBlock A i)) * (dotProduct (e i) (e i) + Real.sqrt (T : ℝ)) := by
  unfold mdaDiagTerm
  have h1 := abs_quadForm_le_frobNorm_mul_normSq (diagBlock A i) (e i)
  have h2 := abs_trace_le_sqrt_card_mul_frobNorm (diagBlock A i)
  simp only [Fintype.card_fin] at h2
  calc
    |quadForm (diagBlock A i) (e i) - (diagBlock A i).trace|
      ≤ |quadForm (diagBlock A i) (e i)| + |(diagBlock A i).trace| := abs_sub _ _
    _ ≤ Real.sqrt (frobNormSq (diagBlock A i)) * dotProduct (e i) (e i) +
        Real.sqrt (T : ℝ) * Real.sqrt (frobNormSq (diagBlock A i)) := add_le_add h1 h2
    _ = Real.sqrt (frobNormSq (diagBlock A i)) * (dotProduct (e i) (e i) + Real.sqrt (T : ℝ)) := by
        ring

/-- Each diagonal `T × T` block satisfies `‖Aᵢᵢ‖_F² ≤ T · ‖A‖₂²`. -/
lemma frobNormSq_diagBlock_le {n T : ℕ}
    (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (i : Fin n) :
    frobNormSq (diagBlock A i) ≤ (T : ℝ) * (spectralNorm A) ^ 2 := by
  have h1 := frobNormSq_le_card_mul_spectralNorm_sq (diagBlock A i)
  simp only [Fintype.card_fin] at h1
  have h2 : spectralNorm (diagBlock A i) ≤ spectralNorm A := by
    have hinj : Function.Injective (fun t : Fin T => (i, t)) := fun _ _ h =>
      congr_arg Prod.snd h
    exact spectralNorm_submatrix_le A (fun t => (i, t)) (fun t => (i, t)) hinj hinj
  have hsq : (spectralNorm (diagBlock A i)) ^ 2 ≤ (spectralNorm A) ^ 2 :=
    pow_le_pow_left₀ (spectralNorm_nonneg _) h2 2
  exact h1.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg T))

/-- Sum of squared Frobenius norms of off-diagonal blocks in row `i` (Lemma A.7, line 1269):
for symmetric `A`, `∑_{j < i} ‖Aᵢⱼ‖_F² ≤ T · ‖A‖₂²`. -/
lemma sum_frobNormSq_offDiag_row_le {n T : ℕ}
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j) ≤
      (T : ℝ) * (spectralNorm A) ^ 2 := by
  have hsymm : ∀ p q, A q p = A p q := fun p q => by
    have := congr_fun (congr_fun hA p) q
    simpa [Matrix.transpose_apply] using this
  have hrow_le :
      (∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j)) ≤
      ∑ t : Fin T, ∑ j : Fin n, ∑ s : Fin T, (A (i, t) (j, s)) ^ 2 := by
    calc
      ∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j)
        ≤ ∑ j : Fin n, frobNormSq (blockEntry A i j) :=
          Finset.sum_le_univ_sum_of_nonneg fun j => frobNormSq_nonneg _
      _ = ∑ t : Fin T, ∑ j : Fin n, ∑ s : Fin T, (A (i, t) (j, s)) ^ 2 := by
          unfold frobNormSq blockEntry
          rw [Finset.sum_comm]
  refine hrow_le.trans ?_
  have hper_t : ∀ t : Fin T,
      (∑ j : Fin n, ∑ s : Fin T, (A (i, t) (j, s)) ^ 2) ≤ (spectralNorm A) ^ 2 := by
    intro t
    let e_it : EuclideanSpace ℝ (Fin n × Fin T) :=
      WithLp.toLp 2 (fun p => if p = (i, t) then (1 : ℝ) else 0)
    have he_norm : ‖e_it‖ = 1 := by
      have hsq : ‖e_it‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq]
        simp [e_it]
      rw [← Real.sqrt_sq (norm_nonneg e_it), hsq, Real.sqrt_one]
    have hAe_sq : ‖(Matrix.toEuclideanLin A) e_it‖ ^ 2 =
        ∑ j : Fin n, ∑ s : Fin T, (A (i, t) (j, s)) ^ 2 := by
      rw [euclidean_norm_sq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
      have hentry : ((Matrix.toEuclideanLin A) e_it).ofLp (j, s) = A (i, t) (j, s) := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, e_it]
        rw [Finset.sum_eq_single (i, t)]
        · simp [hsymm (i, t) (j, s)]
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hentry]
    rw [← hAe_sq]
    have hle := euclidean_mulVec_norm_le A e_it
    rw [he_norm, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc
    ∑ t : Fin T, ∑ j : Fin n, ∑ s : Fin T, (A (i, t) (j, s)) ^ 2
      ≤ ∑ _t : Fin T, (spectralNorm A) ^ 2 := Finset.sum_le_sum fun t _ => hper_t t
    _ = (T : ℝ) * (spectralNorm A) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Total strictly lower-triangular squared Frobenius norm is at most `(1/2) tr(A²)`. -/
lemma sum_i_sum_lt_frobNormSq_le_half {n T : ℕ}
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j) ≤
      (1 / 2 : ℝ) * (A * A).trace := by
  have hsymm : ∀ p q, A q p = A p q := fun p q => by
    have := congr_fun (congr_fun hA p) q
    simpa [Matrix.transpose_apply] using this
  have heq :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j)) =
      frobNormSq (upperBlockTriang A) := by
    unfold frobNormSq
    simp only [Fintype.sum_prod_type, upperBlockTriang_apply]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      (∑ i : Fin n, if j < i then ∑ t : Fin T, ∑ s : Fin T, (blockEntry A i j t s) ^ 2 else 0)
        = ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T,
            (if j < i then A (j, s) (i, t) else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hji : j < i
          · simp only [hji, ↓reduceIte, blockEntry]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
            rw [hsymm (i, t) (j, s)]
          · simp [hji]
      _ = ∑ s : Fin T, ∑ i : Fin n, ∑ t : Fin T,
            (if j < i then A (j, s) (i, t) else 0) ^ 2 := by
          calc
            (∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T,
                (if j < i then A (j, s) (i, t) else 0) ^ 2)
              = ∑ i : Fin n, ∑ s : Fin T, ∑ t : Fin T,
                  (if j < i then A (j, s) (i, t) else 0) ^ 2 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ s : Fin T, ∑ i : Fin n, ∑ t : Fin T,
                  (if j < i then A (j, s) (i, t) else 0) ^ 2 := Finset.sum_comm
  rw [heq, ← frobNormSq_eq_trace_sq_of_symm hA]
  exact frobNormSq_upperBlockTriang_le_half_of_symm hA

/-- Sum of diagonal-block Frobenius norms squared is at most `tr(A²)`. -/
lemma sum_frobNormSq_diagBlock_le {n T : ℕ}
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A) :
    ∑ i : Fin n, frobNormSq (diagBlock A i) ≤ (A * A).trace := by
  rw [← frobNormSq_eq_trace_sq_of_symm hA]
  unfold frobNormSq diagBlock blockEntry
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  refine Finset.sum_le_sum fun t _ => ?_
  exact Finset.single_le_sum (f := fun j => ∑ s : Fin T, (A (i, t) (j, s)) ^ 2)
    (fun j _ => Finset.sum_nonneg fun s _ => sq_nonneg _) (Finset.mem_univ i)

/-- Submultiplicativity of the Frobenius norm: `‖X Y‖_F² ≤ ‖X‖_F² · ‖Y‖_F²`. -/
lemma frobNormSq_mul_le_frobNormSq_mul {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) :
    frobNormSq (X * Y) ≤ frobNormSq X * frobNormSq Y := by
  unfold frobNormSq
  have hentry : ∀ i k, ((X * Y) i k) ^ 2 ≤
      (∑ j : β, (X i j) ^ 2) * (∑ j : β, (Y j k) ^ 2) := by
    intro i k
    have hcs := abs_dotProduct_le_euclidean_norm_mul
      (WithLp.toLp 2 (fun j => X i j)) (WithLp.toLp 2 (fun j => Y j k))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, euclidean_norm_sq, euclidean_norm_sq] at hsq
    simpa only [Matrix.mul_apply, dotProduct] using hsq
  calc
    ∑ i : α, ∑ k : γ, ((X * Y) i k) ^ 2
      ≤ ∑ i : α, ∑ k : γ, (∑ j : β, (X i j) ^ 2) * (∑ j : β, (Y j k) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hentry i k
    _ = (∑ i : α, ∑ j : β, (X i j) ^ 2) * (∑ j : β, ∑ k : γ, (Y j k) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        exact Finset.sum_comm

end DeterministicMatrixBounds

/-! ### Elementary `c_r`-Inequality & Lyapunov Indicator Bound -/

section RealInequalities

/-- Convexity `c_r`-inequality for nonneg reals: `(a + b)^p ≤ 2^(p - 1) (a^p + b^p)` for `p ≥ 1`. -/
lemma rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hhalf] at hconv
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hdiv : ((a + b) / 2) ^ p = (a + b) ^ p / (2 : ℝ) ^ p :=
    Real.div_rpow (add_nonneg ha hb) (by norm_num) p
  rw [hdiv, div_le_iff₀ h2p] at hconv
  have hpow_eq : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  calc
    (a + b) ^ p ≤ ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) * (2 : ℝ) ^ p := hconv
    _ = ((2 : ℝ) ^ p * (1 / 2 : ℝ)) * (a ^ p + b ^ p) := by ring
    _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [hpow_eq]

/-- `c_r`-inequality for signed reals: `|x + y|^p ≤ 2^(p - 1) (|x|^p + |y|^p)` for `p ≥ 1`. -/
lemma abs_add_rpow_le {x y p : ℝ} (hp : 1 ≤ p) :
    |x + y| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|x| ^ p + |y| ^ p) := by
  have h1 : |x + y| ^ p ≤ (|x| + |y|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le x y) (by linarith)
  exact h1.trans (rpow_add_le_two_rpow_mul (abs_nonneg x) (abs_nonneg y) hp)

/-- Pointwise Lyapunov indicator bound: `1{|x| > ε} x² ≤ |x|^(2 + δ) / ε^δ` for `ε, δ > 0`. -/
lemma indicator_sq_le_rpow_div {x ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (if ε < |x| then x ^ 2 else 0) ≤ |x| ^ (2 + δ) / ε ^ δ := by
  split_ifs with hlt
  · have hεδ : 0 < ε ^ δ := Real.rpow_pos_of_pos hε δ
    rw [le_div_iff₀ hεδ]
    have hpow : ε ^ δ ≤ |x| ^ δ := Real.rpow_le_rpow hε.le hlt.le hδ.le
    have hsplit : |x| ^ (2 + δ) = x ^ 2 * |x| ^ δ := by
      rw [Real.rpow_add (lt_trans hε hlt), Real.rpow_two, sq_abs]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hpow (sq_nonneg x)
  · exact div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.rpow_nonneg hε.le _)

end RealInequalities

/-! ### General Quadratic-Form Variance Upper Bound (for `T_B`, `D_n`, and `∂_ℓ Q`) -/

section VarianceUpperBound

/-- **General quadratic-form variance upper bound (Lemma A.5 / Lemma A.7)**:
if the fourth-moment tensor `μ4` satisfies the diagonal-block variance upper bound
`∑_{t,s,u,v} (μ4_{tsuv} - δ_{ts}δ_{uv}) B_{ts} B_{uv} ≤ C₂ ‖B‖_F²`
for every symmetric `T × T` matrix `B` (which follows from `|eᵀ B e| ≤ ‖B‖_F ‖e‖₂²` and
`E[‖e‖₂⁴ | W] ≤ C₂`), then for any symmetric `nT × nT` matrix `Q` and `qR > 0`:
`quadFormCumulantVar μ4 Q qR ≤ (C₂ + 2) * qR⁻¹ * tr(Q²)`. -/
theorem quadFormCumulantVar_le_of_fourth_moment {n T : ℕ}
    (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hdiag_ub : ∀ B : Matrix (Fin T) (Fin T) ℝ, Bᵀ = B →
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
          B t s * B u v) ≤ C₂ * frobNormSq B)
    {Q : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hQ : Qᵀ = Q)
    {qR : ℝ} (hq : 0 < qR) :
    quadFormCumulantVar μ4 Q qR ≤ (C₂ + 2) * qR⁻¹ * (Q * Q).trace := by
  have hqinv : 0 ≤ qR⁻¹ := inv_nonneg.mpr hq.le
  -- Express `quadFormCumulantVar μ4 Q qR` as `qR⁻¹ * (∑ᵢ diagVar_i + 2 * ∑_{i ≠ j} ‖Qᵢⱼ‖_F²)`.
  have hdecomp : quadFormCumulantVar μ4 Q qR =
      qR⁻¹ * (∑ i : Fin n,
        ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
            diagBlock Q i t s * diagBlock Q i u v) +
      2 * qR⁻¹ * ((Q * Q).trace - ∑ i : Fin n, frobNormSq (diagBlock Q i)) := by
    unfold quadFormCumulantVar fourthCumulant
    have hdiag_frob : ∀ i : Fin n,
        (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          ((if t = u then (1 : ℝ) else 0) * (if s = v then 1 else 0) +
           (if t = v then 1 else 0) * (if s = u then 1 else 0)) *
            (diagBlock Q i t s * diagBlock Q i u v)) =
        2 * frobNormSq (diagBlock Q i) := by
      intro i
      have hQi : (diagBlock Q i)ᵀ = diagBlock Q i := by
        ext t s; simp only [Matrix.transpose_apply, diagBlock, blockEntry]
        have := congr_fun (congr_fun hQ (i, t)) (i, s)
        simpa [Matrix.transpose_apply] using this
      have hsymm_i : ∀ t s, diagBlock Q i s t = diagBlock Q i t s := fun t s => by
        have := congr_fun (congr_fun hQi t) s
        simpa [Matrix.transpose_apply] using this
      have hpart1 :
          (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
            (if t = u then (1 : ℝ) else 0) * (if s = v then 1 else 0) *
              (diagBlock Q i t s * diagBlock Q i u v)) = frobNormSq (diagBlock Q i) := by
        unfold frobNormSq
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single t]
        · rw [Finset.sum_eq_single s]
          · simp [sq]
          · intro v _ hv; simp [hv.symm]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [hu.symm]
        · intro h; exact absurd (Finset.mem_univ t) h
      have hpart2 :
          (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
            (if t = v then (1 : ℝ) else 0) * (if s = u then 1 else 0) *
              (diagBlock Q i t s * diagBlock Q i u v)) = frobNormSq (diagBlock Q i) := by
        unfold frobNormSq
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single t]
          · rw [hsymm_i t s]; simp [sq]
          · intro v _ hv; simp [hv.symm]
          · intro h; exact absurd (Finset.mem_univ t) h
        · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [hu.symm]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hsplit :
          (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
            ((if t = u then (1 : ℝ) else 0) * (if s = v then 1 else 0) +
             (if t = v then 1 else 0) * (if s = u then 1 else 0)) *
              (diagBlock Q i t s * diagBlock Q i u v)) =
          (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
            (if t = u then (1 : ℝ) else 0) * (if s = v then 1 else 0) *
              (diagBlock Q i t s * diagBlock Q i u v)) +
          (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
            (if t = v then (1 : ℝ) else 0) * (if s = u then 1 else 0) *
              (diagBlock Q i t s * diagBlock Q i u v)) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsplit, hpart1, hpart2]; ring
    have hswap : ∀ f : Fin T → Fin T → Fin T → Fin T → ℝ,
        (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          f t s u v * ∑ i : Fin n, diagBlock Q i t s * diagBlock Q i u v) =
        ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          f t s u v * (diagBlock Q i t s * diagBlock Q i u v) := by
      intro f
      simp_rw [Finset.mul_sum]
      calc
        ∑ t, ∑ s, ∑ u, ∑ v, ∑ i, f t s u v * (diagBlock Q i t s * diagBlock Q i u v)
          = ∑ t, ∑ s, ∑ u, ∑ i, ∑ v, f t s u v * (diagBlock Q i t s * diagBlock Q i u v) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t, ∑ s, ∑ i, ∑ u, ∑ v, f t s u v * (diagBlock Q i t s * diagBlock Q i u v) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t, ∑ i, ∑ s, ∑ u, ∑ v, f t s u v * (diagBlock Q i t s * diagBlock Q i u v) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ t, ∑ s, ∑ u, ∑ v, f t s u v * (diagBlock Q i t s * diagBlock Q i u v) :=
            Finset.sum_comm
    rw [hswap]
    have hinner : ∀ i : Fin n,
        (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0) -
           (if t = u then 1 else 0) * (if s = v then 1 else 0) -
           (if t = v then 1 else 0) * (if s = u then 1 else 0)) *
            (diagBlock Q i t s * diagBlock Q i u v)) =
        (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
            diagBlock Q i t s * diagBlock Q i u v) -
        2 * frobNormSq (diagBlock Q i) := by
      intro i
      rw [← hdiag_frob i]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hdecomp]
  have hdiag_sum :
      (∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
          diagBlock Q i t s * diagBlock Q i u v) ≤
      C₂ * ∑ i : Fin n, frobNormSq (diagBlock Q i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => hdiag_ub (diagBlock Q i) ?_
    ext t s; simp only [Matrix.transpose_apply, diagBlock, blockEntry]
    have := congr_fun (congr_fun hQ (i, t)) (i, s)
    simpa [Matrix.transpose_apply] using this
  have hdiag_le_tr : ∑ i : Fin n, frobNormSq (diagBlock Q i) ≤ (Q * Q).trace :=
    sum_frobNormSq_diagBlock_le hQ
  have hdiag_nn : 0 ≤ ∑ i : Fin n, frobNormSq (diagBlock Q i) :=
    Finset.sum_nonneg fun i _ => frobNormSq_nonneg _
  calc
    qR⁻¹ * (∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
          diagBlock Q i t s * diagBlock Q i u v) +
      2 * qR⁻¹ * ((Q * Q).trace - ∑ i : Fin n, frobNormSq (diagBlock Q i))
      ≤ qR⁻¹ * (C₂ * ∑ i : Fin n, frobNormSq (diagBlock Q i)) +
        2 * qR⁻¹ * ((Q * Q).trace - ∑ i : Fin n, frobNormSq (diagBlock Q i)) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiag_sum hqinv) le_rfl
    _ ≤ (C₂ + 2) * qR⁻¹ * (Q * Q).trace := by
        have hdiff : (C₂ + 2) * qR⁻¹ * (Q * Q).trace -
            (qR⁻¹ * (C₂ * ∑ i : Fin n, frobNormSq (diagBlock Q i)) +
             2 * qR⁻¹ * ((Q * Q).trace - ∑ i : Fin n, frobNormSq (diagBlock Q i))) =
            qR⁻¹ * (C₂ * ((Q * Q).trace - ∑ i : Fin n, frobNormSq (diagBlock Q i)) +
              2 * ∑ i : Fin n, frobNormSq (diagBlock Q i)) := by ring
        linarith [mul_nonneg hqinv (add_nonneg (mul_nonneg hC₂ (sub_nonneg.mpr hdiag_le_tr))
          (mul_nonneg zero_le_two hdiag_nn))]

/-- **Exact `T_B` conditional variance bound (Lemma A.7, line 1258)**:
for `U = 𝒯₊(A)` and `Q = U Uᵀ`,
`16 * Var(ε*ᵀ Q ε* | W) ≤ 8 (C₂ + 2) ⌈log₂ n⌉² ‖A‖₂² tr(A²)`. -/
theorem quadFormCumulantVar_TB_le {n T : ℕ}
    (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hdiag_ub : ∀ B : Matrix (Fin T) (Fin T) ℝ, Bᵀ = B →
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
          B t s * B u v) ≤ C₂ * frobNormSq B)
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A) :
    let Q := upperBlockTriang A * (upperBlockTriang A)ᵀ
    16 * quadFormCumulantVar μ4 Q 1 ≤
      8 * (C₂ + 2) * (Nat.clog 2 n : ℝ) ^ 2 * (spectralNorm A) ^ 2 * (A * A).trace := by
  intro Q
  have hQ : Qᵀ = Q := by
    dsimp only [Q]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hvar := quadFormCumulantVar_le_of_fourth_moment μ4 hC₂ hdiag_ub hQ one_pos
  rw [inv_one, mul_one] at hvar
  have htr := trace_sq_upperBlockTriang_mul_transpose_le hA
  dsimp only at htr
  calc
    16 * quadFormCumulantVar μ4 Q 1
      ≤ 16 * ((C₂ + 2) * (Q * Q).trace) := mul_le_mul_of_nonneg_left hvar (by norm_num)
    _ ≤ 16 * ((C₂ + 2) * ((1 / 2 : ℝ) * (Nat.clog 2 n : ℝ) ^ 2 * (spectralNorm A) ^ 2 *
          (A * A).trace)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr (by linarith)) (by norm_num)
    _ = 8 * (C₂ + 2) * (Nat.clog 2 n : ℝ) ^ 2 * (spectralNorm A) ^ 2 * (A * A).trace := by ring

/-- **Exact denominator variance bound (Lemma A.7 Part 2, line 1276)**:
for any symmetric idempotent `M` of trace `mR > 0`,
`Var(mR⁻¹ ε*ᵀ M ε* | W) = quadFormCumulantVar μ4 M (mR²) ≤ (C₂ + 2) / mR`. -/
theorem quadFormCumulantVar_denom_le {n T : ℕ}
    (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hdiag_ub : ∀ B : Matrix (Fin T) (Fin T) ℝ, Bᵀ = B →
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
          B t s * B u v) ≤ C₂ * frobNormSq B)
    {M : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ}
    (hMT : Mᵀ = M) (hMI : M * M = M) {mR : ℝ} (hm : 0 < mR) (htr : M.trace = mR) :
    quadFormCumulantVar μ4 M (mR ^ 2) ≤ (C₂ + 2) / mR := by
  have hvar := quadFormCumulantVar_le_of_fourth_moment μ4 hC₂ hdiag_ub hMT (sq_pos_of_pos hm)
  rw [hMI, htr] at hvar
  refine hvar.trans_eq ?_
  field_simp [hm.ne']

end VarianceUpperBound

/-! ### Discharging Condition (a) (`hCondVar_bound`) of Lemma A.7 -/

section ConditionA

/-- **Discharging `hCondVar_bound` in Lemma A.7 (lines 1250–1263)**:
Given the conditional variance decomposition on `E n`:
`∑ᵢ E[ξ_{n,i}² | ℱ_{n,i-1}] - 1 = (T_A + T_B_centered) / (q_n · ν_A²)`,
together with the `L²` bounds on `T_A` (from `upperBlockTriang_mulVec_normSq_le`) and
`T_B_centered` (from `quadFormCumulantVar_TB_le`), this theorem derives the exact truncated `L²`
bound required by `quadratic_form_asymNorm`, with explicit constant
`C₃ = 32 B² C₁² C_A + 16 (C₂ + 2) B² C_A`. -/
theorem condVar_L2_bound_from_TA_TB
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {qR : ℕ → ℝ} {νSq condVarSum TA TBc : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    {B C₁ C₂ C_A : ℝ}
    (hE_meas : ∀ n, MeasurableSet (E n))
    (hν_meas : ∀ n, Measurable (νSq n))
    (hq_pos : ∀ n, 0 < qR n)
    (hdecomp : ∀ n, ∀ ω ∈ E n, 0 < νSq n ω →
      condVarSum n ω - 1 = (TA n ω + TBc n ω) / (qR n * νSq n ω))
    (hTA_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn (fun ω => (TA n ω) ^ 2) (E n ∩ {ω | c ≤ νSq n ω}) μ)
    (hTB_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn (fun ω => (TBc n ω) ^ 2) (E n ∩ {ω | c ≤ νSq n ω}) μ)
    (hCV_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn (fun ω => (condVarSum n ω - 1) ^ 2) (E n ∩ {ω | c ≤ νSq n ω}) μ)
    (hTA_bound : ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νSq n ω}), (TA n ω) ^ 2 ∂μ ≤
        16 * B ^ 2 * C₁ ^ 2 * C_A * qR n * (Nat.clog 2 n : ℝ) ^ 2)
    (hTB_bound : ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νSq n ω}), (TBc n ω) ^ 2 ∂μ ≤
        8 * (C₂ + 2) * B ^ 2 * C_A * qR n * (Nat.clog 2 n : ℝ) ^ 2) :
    ∃ C₃ : ℝ, ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νSq n ω}), (condVarSum n ω - 1) ^ 2 ∂μ ≤
        C₃ * ((Nat.clog 2 n : ℝ) ^ 2 / qR n) / c ^ 2 := by
  refine ⟨32 * B ^ 2 * C₁ ^ 2 * C_A + 16 * (C₂ + 2) * B ^ 2 * C_A, fun n c hc => ?_⟩
  set S := E n ∩ {ω | c ≤ νSq n ω}
  have hS_meas : MeasurableSet S :=
    (hE_meas n).inter (measurableSet_le measurable_const (hν_meas n))
  have hqn : 0 < qR n := hq_pos n
  have hden_pos : 0 < (qR n * c) ^ 2 := sq_pos_of_pos (mul_pos hqn hc)
  have hpt : ∀ ω ∈ S, (condVarSum n ω - 1) ^ 2 ≤
      (2 / (qR n * c) ^ 2) * (TA n ω) ^ 2 + (2 / (qR n * c) ^ 2) * (TBc n ω) ^ 2 := by
    intro ω ⟨hωE, hωc⟩
    have hνpos : 0 < νSq n ω := lt_of_lt_of_le hc hωc
    rw [hdecomp n ω hωE hνpos, div_pow]
    have hsq_add : (TA n ω + TBc n ω) ^ 2 ≤ 2 * (TA n ω) ^ 2 + 2 * (TBc n ω) ^ 2 := by
      nlinarith [sq_nonneg (TA n ω - TBc n ω)]
    have hden_ge : (qR n * c) ^ 2 ≤ (qR n * νSq n ω) ^ 2 :=
      pow_le_pow_left₀ (mul_pos hqn hc).le (mul_le_mul_of_nonneg_left hωc hqn.le) 2
    calc
      (TA n ω + TBc n ω) ^ 2 / (qR n * νSq n ω) ^ 2
        ≤ (2 * (TA n ω) ^ 2 + 2 * (TBc n ω) ^ 2) / (qR n * νSq n ω) ^ 2 :=
          div_le_div_of_nonneg_right hsq_add (sq_nonneg _)
      _ ≤ (2 * (TA n ω) ^ 2 + 2 * (TBc n ω) ^ 2) / (qR n * c) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = (2 / (qR n * c) ^ 2) * (TA n ω) ^ 2 + (2 / (qR n * c) ^ 2) * (TBc n ω) ^ 2 := by ring
  have h1 := setIntegral_mono_on (hCV_int n c hc)
    (((hTA_int n c hc).const_mul _).add ((hTB_int n c hc).const_mul _)) hS_meas hpt
  simp only [Pi.add_apply] at h1
  rw [integral_add ((hTA_int n c hc).const_mul _) ((hTB_int n c hc).const_mul _),
    integral_const_mul, integral_const_mul] at h1
  have hfac_nn : 0 ≤ 2 / (qR n * c) ^ 2 := by positivity
  calc
    ∫ ω in S, (condVarSum n ω - 1) ^ 2 ∂μ
      ≤ (2 / (qR n * c) ^ 2) * (∫ ω in S, (TA n ω) ^ 2 ∂μ) +
        (2 / (qR n * c) ^ 2) * (∫ ω in S, (TBc n ω) ^ 2 ∂μ) := h1
    _ ≤ (2 / (qR n * c) ^ 2) * (16 * B ^ 2 * C₁ ^ 2 * C_A * qR n * (Nat.clog 2 n : ℝ) ^ 2) +
        (2 / (qR n * c) ^ 2) * (8 * (C₂ + 2) * B ^ 2 * C_A * qR n * (Nat.clog 2 n : ℝ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hTA_bound n c hc) hfac_nn)
          (mul_le_mul_of_nonneg_left (hTB_bound n c hc) hfac_nn)
    _ = (32 * B ^ 2 * C₁ ^ 2 * C_A + 16 * (C₂ + 2) * B ^ 2 * C_A) *
        ((Nat.clog 2 n : ℝ) ^ 2 / qR n) / c ^ 2 := by
        field_simp [hqn.ne', hc.ne']
        ring

end ConditionA

/-! ### Fourth-Moment Expansion for `‖h_i‖₂⁴` & Discharging Condition (b) (`hLind_bound`) -/

section ConditionB

/-- **Exact fourth-moment coefficient bound for `‖h_i‖₂⁴` (Lemma A.7, line 1269)**:
Expanding `E[‖h_i‖₂⁴ | W] = E[(∑_{j,k<i} ε*ⱼᵀ Aᵢⱼᵀ Aᵢₖ ε*ₖ)² | W]` yields the diagonal sum
`∑_{j<i} E[‖Aᵢⱼ ε*ⱼ‖₂⁴ | W] ≤ C₂ ∑_{j<i} ‖Aᵢⱼ‖_F⁴` plus three cross-pair sums
`∑_{j≠k} ‖Aᵢⱼ‖_F² ‖Aᵢₖ‖_F² + 2 ∑_{j≠k} ‖Aᵢⱼᵀ Aᵢₖ‖_F²`.
This deterministic bound proves that the combined coefficient is at most
`(C₂ + 3) * (∑_{j<i} ‖Aᵢⱼ‖_F²)²`. -/
theorem pastVec_fourth_moment_sum_le {n T : ℕ}
    (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (i : Fin n) :
    let I := Finset.univ.filter (· < i)
    C₂ * (∑ j ∈ I, (frobNormSq (blockEntry A i j)) ^ 2) +
      (∑ j ∈ I, ∑ k ∈ I, frobNormSq (blockEntry A i j) * frobNormSq (blockEntry A i k)) +
      2 * (∑ j ∈ I, ∑ k ∈ I,
        frobNormSq ((blockEntry A i j)ᵀ * blockEntry A i k)) ≤
      (C₂ + 3) * (∑ j ∈ I, frobNormSq (blockEntry A i j)) ^ 2 := by
  intro I
  set S : ℝ := ∑ j ∈ I, frobNormSq (blockEntry A i j)
  have hdiag : (∑ j ∈ I, (frobNormSq (blockEntry A i j)) ^ 2) ≤ S ^ 2 := by
    have hsq : S ^ 2 = ∑ j ∈ I, ∑ k ∈ I,
        frobNormSq (blockEntry A i j) * frobNormSq (blockEntry A i k) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum ..
    rw [hsq]
    refine Finset.sum_le_sum fun j hj => ?_
    have hle := Finset.single_le_sum
      (f := fun k => frobNormSq (blockEntry A i j) * frobNormSq (blockEntry A i k))
      (fun k _ => mul_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)) hj
    simpa [sq] using hle
  have hprod_eq : (∑ j ∈ I, ∑ k ∈ I,
      frobNormSq (blockEntry A i j) * frobNormSq (blockEntry A i k)) = S ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
  have hcross : (∑ j ∈ I, ∑ k ∈ I,
      frobNormSq ((blockEntry A i j)ᵀ * blockEntry A i k)) ≤ S ^ 2 := by
    rw [← hprod_eq]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have hsub := frobNormSq_mul_le_frobNormSq_mul (blockEntry A i j)ᵀ (blockEntry A i k)
    rwa [frobNormSq_transpose] at hsub
  have h1 := mul_le_mul_of_nonneg_left hdiag hC₂
  have h3 := mul_le_mul_of_nonneg_left hcross zero_le_two
  linarith

/-- Sum of `(‖Aᵢᵢ‖_F²)^(1 + δ/2)` over `i` (Lemma A.7, line 1268):
`∑ᵢ (‖Aᵢᵢ‖_F²)^(1 + δ/2) ≤ (T B²)^(δ/2) · tr(A²)` whenever `‖A‖₂ ≤ B` and `δ > 0`. -/
lemma sum_rpow_diagBlock_le {n T : ℕ}
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A)
    {B δ : ℝ} (hδ : 0 < δ) (hnorm : spectralNorm A ≤ B) :
    ∑ i : Fin n, (frobNormSq (diagBlock A i)) ^ (1 + δ / 2) ≤
      ((T : ℝ) * B ^ 2) ^ (δ / 2) * (A * A).trace := by
  have hper : ∀ i : Fin n,
      (frobNormSq (diagBlock A i)) ^ (1 + δ / 2) ≤
      ((T : ℝ) * B ^ 2) ^ (δ / 2) * frobNormSq (diagBlock A i) := by
    intro i
    have hnn := frobNormSq_nonneg (diagBlock A i)
    by_cases h0 : frobNormSq (diagBlock A i) = 0
    · rw [h0, Real.zero_rpow (by linarith), mul_zero]
    · have hpos : 0 < frobNormSq (diagBlock A i) := lt_of_le_of_ne hnn (Ne.symm h0)
      rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
      have hle : frobNormSq (diagBlock A i) ≤ (T : ℝ) * B ^ 2 :=
        (frobNormSq_diagBlock_le A i).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spectralNorm_nonneg A) hnorm 2)
            (Nat.cast_nonneg T))
      have hpow : (frobNormSq (diagBlock A i)) ^ (δ / 2) ≤ ((T : ℝ) * B ^ 2) ^ (δ / 2) :=
        Real.rpow_le_rpow hnn hle (by linarith)
      exact mul_le_mul_of_nonneg_right hpow hnn
  calc
    ∑ i : Fin n, (frobNormSq (diagBlock A i)) ^ (1 + δ / 2)
      ≤ ∑ i : Fin n, ((T : ℝ) * B ^ 2) ^ (δ / 2) * frobNormSq (diagBlock A i) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = ((T : ℝ) * B ^ 2) ^ (δ / 2) * ∑ i : Fin n, frobNormSq (diagBlock A i) := by
        rw [← Finset.mul_sum]
    _ ≤ ((T : ℝ) * B ^ 2) ^ (δ / 2) * (A * A).trace :=
        mul_le_mul_of_nonneg_left (sum_frobNormSq_diagBlock_le hA)
          (Real.rpow_nonneg (by positivity) _)

/-- Sum of `(∑_{j < i} ‖Aᵢⱼ‖_F²)^(1 + δ/2)` over `i` (Lemma A.7, line 1270):
`∑ᵢ (∑_{j < i} ‖Aᵢⱼ‖_F²)^(1 + δ/2) ≤ (1/2) (T B²)^(δ/2) · tr(A²)` whenever `‖A‖₂ ≤ B`, `δ > 0`. -/
lemma sum_rpow_offDiag_row_le {n T : ℕ}
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A)
    {B δ : ℝ} (hδ : 0 < δ) (hnorm : spectralNorm A ≤ B) :
    ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j)) ^ (1 + δ / 2) ≤
      (1 / 2 : ℝ) * ((T : ℝ) * B ^ 2) ^ (δ / 2) * (A * A).trace := by
  have hper : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j)) ^ (1 + δ / 2) ≤
      ((T : ℝ) * B ^ 2) ^ (δ / 2) *
        (∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j)) := by
    intro i
    set s := ∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j)
    have hnn : 0 ≤ s := Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
    by_cases h0 : s = 0
    · rw [h0, Real.zero_rpow (by linarith), mul_zero]
    · have hpos : 0 < s := lt_of_le_of_ne hnn (Ne.symm h0)
      rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
      have hle : s ≤ (T : ℝ) * B ^ 2 :=
        (sum_frobNormSq_offDiag_row_le hA i).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spectralNorm_nonneg A) hnorm 2)
            (Nat.cast_nonneg T))
      have hpow : s ^ (δ / 2) ≤ ((T : ℝ) * B ^ 2) ^ (δ / 2) :=
        Real.rpow_le_rpow hnn hle (by linarith)
      exact mul_le_mul_of_nonneg_right hpow hnn
  calc
    ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j)) ^ (1 + δ / 2)
      ≤ ∑ i : Fin n, ((T : ℝ) * B ^ 2) ^ (δ / 2) *
          (∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j)) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = ((T : ℝ) * B ^ 2) ^ (δ / 2) *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), frobNormSq (blockEntry A i j) := by
        rw [← Finset.mul_sum]
    _ ≤ ((T : ℝ) * B ^ 2) ^ (δ / 2) * ((1 / 2 : ℝ) * (A * A).trace) :=
        mul_le_mul_of_nonneg_left (sum_i_sum_lt_frobNormSq_le_half hA)
          (Real.rpow_nonneg (by positivity) _)
    _ = (1 / 2 : ℝ) * ((T : ℝ) * B ^ 2) ^ (δ / 2) * (A * A).trace := by ring

/-- **Discharging `hLind_bound` in Lemma A.7 (lines 1265–1271)**:
Given `δ ∈ (0, 2]`, the `(2 + δ)`-moment bounds on the diagonal and cross MDA terms on `E n`:
- `∫_{S} |a_{n,i}|^{2+δ} ≤ C₄ (T B²)^(δ/2) C_A q_n` (summed over `i`, from `abs_mdaDiagTerm_le`
  and `sum_rpow_diagBlock_le`),
- `∫_{S} |b_{n,i}|^{2+δ} ≤ (1/2) C₆ (T B²)^(δ/2) C_A q_n` (summed over `i`, from
  `pastVec_fourth_moment_sum_le`, Jensen for `2 + δ ≤ 4`, and `sum_rpow_offDiag_row_le`),
and the martingale scaling `M.ξ n i = (a_{n,i} + b_{n,i}) / (√q_n · √ν_A²)` on `E n`,
this theorem proves the exact truncated `L¹` Lindeberg bound required by `quadratic_form_asymNorm`,
with explicit constant `C₇ = 2^(1+δ) (C₄ + C₆ / 2) (T B²)^(δ/2) C_A`. -/
theorem lyapunov_L1_bound_from_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {qR : ℕ → ℝ} {νSq : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    (M : MartingaleDifferenceArray μ)
    (a b : (n : ℕ) → Fin n → Ω → ℝ)
    {B C₄ C₆ C_A δ : ℝ} (hδ : 0 < δ)
    (hE_meas : ∀ n, MeasurableSet (E n))
    (hν_meas : ∀ n, Measurable (νSq n))
    (hq_pos : ∀ n, 0 < qR n)
    (hM_eq : ∀ n, ∀ ω ∈ E n, 0 < νSq n ω → ∀ i : Fin n,
      M.ξ n i ω = (a n i ω + b n i ω) / (Real.sqrt (qR n) * Real.sqrt (νSq n ω)))
    -- Tower property on `S = E n ∩ {c ≤ νSq n}` (which is `ℱ_{n,0} ⊆ ℱ_{n,i-1}`-measurable):
    (htower : ∀ (ε : ℝ), 0 < ε → ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νSq n ω}),
        (∑ i : Fin n, (μ[fun ω' => if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
          M.ℱ n i.castSucc] ω)) ∂μ =
      ∫ ω in (E n ∩ {ω | c ≤ νSq n ω}),
        (∑ i : Fin n, if ε < |M.ξ n i ω| then (M.ξ n i ω) ^ 2 else 0) ∂μ)
    (hLind_int : ∀ (ε : ℝ), 0 < ε → ∀ n (c : ℝ), 0 < c →
      IntegrableOn
        (fun ω => ∑ i : Fin n, if ε < |M.ξ n i ω| then (M.ξ n i ω) ^ 2 else 0)
        (E n ∩ {ω | c ≤ νSq n ω}) μ)
    (ha_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn (fun ω => ∑ i : Fin n, |a n i ω| ^ (2 + δ))
        (E n ∩ {ω | c ≤ νSq n ω}) μ)
    (hb_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn (fun ω => ∑ i : Fin n, |b n i ω| ^ (2 + δ))
        (E n ∩ {ω | c ≤ νSq n ω}) μ)
    (ha_bound : ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νSq n ω}), (∑ i : Fin n, |a n i ω| ^ (2 + δ)) ∂μ ≤
        C₄ * ((T : ℝ) * B ^ 2) ^ (δ / 2) * C_A * qR n)
    (hb_bound : ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νSq n ω}), (∑ i : Fin n, |b n i ω| ^ (2 + δ)) ∂μ ≤
        (1 / 2 : ℝ) * C₆ * ((T : ℝ) * B ^ 2) ^ (δ / 2) * C_A * qR n) :
    ∃ (C₇ δ' : ℝ), 0 < δ' ∧ ∀ (ε : ℝ), 0 < ε → ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νSq n ω}),
        (∑ i : Fin n,
          (μ[fun ω' => if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
            M.ℱ n i.castSucc] ω)) ∂μ
        ≤ C₇ / (ε ^ δ' * (qR n) ^ (δ' / 2) * c ^ (1 + δ' / 2)) := by
  refine ⟨(2 : ℝ) ^ (1 + δ) * (C₄ + C₆ / 2) * ((T : ℝ) * B ^ 2) ^ (δ / 2) * C_A, δ, hδ, ?_⟩
  intro ε hε n c hc
  rw [htower ε hε n c hc]
  set S := E n ∩ {ω | c ≤ νSq n ω}
  have hS_meas : MeasurableSet S :=
    (hE_meas n).inter (measurableSet_le measurable_const (hν_meas n))
  have hqn : 0 < qR n := hq_pos n
  set Kden : ℝ := ε ^ δ * (qR n) ^ (1 + δ / 2) * c ^ (1 + δ / 2)
  have hKden_pos : 0 < Kden := by
    dsimp only [Kden]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hε δ) (Real.rpow_pos_of_pos hqn _))
      (Real.rpow_pos_of_pos hc _)
  set fac : ℝ := (2 : ℝ) ^ (1 + δ) / Kden
  have hfac_nn : 0 ≤ fac := by
    dsimp only [fac]
    exact div_nonneg (Real.rpow_nonneg (by norm_num) _) hKden_pos.le
  have hpt : ∀ ω ∈ S,
      (∑ i : Fin n, if ε < |M.ξ n i ω| then (M.ξ n i ω) ^ 2 else 0) ≤
      fac * (∑ i : Fin n, |a n i ω| ^ (2 + δ)) +
      fac * (∑ i : Fin n, |b n i ω| ^ (2 + δ)) := by
    intro ω ⟨hωE, hωc⟩
    have hνpos : 0 < νSq n ω := lt_of_lt_of_le hc hωc
    have hsq_q : 0 < Real.sqrt (qR n) := Real.sqrt_pos.mpr hqn
    have hsq_ν : 0 < Real.sqrt (νSq n ω) := Real.sqrt_pos.mpr hνpos
    have hden_rpow : (Real.sqrt (qR n) * Real.sqrt (νSq n ω)) ^ (2 + δ) =
        (qR n) ^ (1 + δ / 2) * (νSq n ω) ^ (1 + δ / 2) := by
      rw [Real.mul_rpow hsq_q.le hsq_ν.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hqn.le, ← Real.rpow_mul hνpos.le]
      have hexp : (1 / 2 : ℝ) * (2 + δ) = 1 + δ / 2 := by ring
      rw [hexp]
    have hden_ge : (qR n) ^ (1 + δ / 2) * c ^ (1 + δ / 2) ≤
        (qR n) ^ (1 + δ / 2) * (νSq n ω) ^ (1 + δ / 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc.le hωc (by linarith))
        (Real.rpow_nonneg hqn.le _)
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := indicator_sq_le_rpow_div (x := M.ξ n i ω) hε hδ
    rw [hM_eq n ω hωE hνpos i, abs_div, abs_of_pos (mul_pos hsq_q hsq_ν)] at h1 ⊢
    rw [Real.div_rpow (abs_nonneg _) (mul_pos hsq_q hsq_ν).le, hden_rpow] at h1
    have hcr : |a n i ω + b n i ω| ^ (2 + δ) ≤
        (2 : ℝ) ^ (1 + δ) * (|a n i ω| ^ (2 + δ) + |b n i ω| ^ (2 + δ)) := by
      have := abs_add_rpow_le (x := a n i ω) (y := b n i ω) (p := 2 + δ) (by linarith)
      have hexp : (2 + δ) - 1 = 1 + δ := by ring
      rwa [hexp] at this
    have hpos_den : 0 < (qR n) ^ (1 + δ / 2) * c ^ (1 + δ / 2) :=
      mul_pos (Real.rpow_pos_of_pos hqn _) (Real.rpow_pos_of_pos hc _)
    have hdiv1 : |a n i ω + b n i ω| ^ (2 + δ) /
        ((qR n) ^ (1 + δ / 2) * (νSq n ω) ^ (1 + δ / 2)) ≤
        (2 : ℝ) ^ (1 + δ) * (|a n i ω| ^ (2 + δ) + |b n i ω| ^ (2 + δ)) /
          ((qR n) ^ (1 + δ / 2) * c ^ (1 + δ / 2)) := by
      calc
        |a n i ω + b n i ω| ^ (2 + δ) / ((qR n) ^ (1 + δ / 2) * (νSq n ω) ^ (1 + δ / 2))
          ≤ |a n i ω + b n i ω| ^ (2 + δ) / ((qR n) ^ (1 + δ / 2) * c ^ (1 + δ / 2)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _) hpos_den hden_ge
        _ ≤ (2 : ℝ) ^ (1 + δ) * (|a n i ω| ^ (2 + δ) + |b n i ω| ^ (2 + δ)) /
              ((qR n) ^ (1 + δ / 2) * c ^ (1 + δ / 2)) :=
            div_le_div_of_nonneg_right hcr hpos_den.le
    have h2 : (|a n i ω + b n i ω| ^ (2 + δ) /
        ((qR n) ^ (1 + δ / 2) * (νSq n ω) ^ (1 + δ / 2))) / ε ^ δ ≤
        fac * (|a n i ω| ^ (2 + δ) + |b n i ω| ^ (2 + δ)) := by
      calc
        (|a n i ω + b n i ω| ^ (2 + δ) /
            ((qR n) ^ (1 + δ / 2) * (νSq n ω) ^ (1 + δ / 2))) / ε ^ δ
          ≤ ((2 : ℝ) ^ (1 + δ) * (|a n i ω| ^ (2 + δ) + |b n i ω| ^ (2 + δ)) /
              ((qR n) ^ (1 + δ / 2) * c ^ (1 + δ / 2))) / ε ^ δ :=
            div_le_div_of_nonneg_right hdiv1 (Real.rpow_nonneg hε.le _)
        _ = fac * (|a n i ω| ^ (2 + δ) + |b n i ω| ^ (2 + δ)) := by
            dsimp only [fac, Kden]; ring
    exact h1.trans h2
  have hint := setIntegral_mono_on (hLind_int ε hε n c hc)
    (((ha_int n c hc).const_mul fac).add ((hb_int n c hc).const_mul fac)) hS_meas hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add ((ha_int n c hc).const_mul fac) ((hb_int n c hc).const_mul fac),
    integral_const_mul, integral_const_mul] at hint
  have hq_split : (qR n) ^ (1 + δ / 2) = qR n * (qR n) ^ (δ / 2) := by
    rw [Real.rpow_add hqn, Real.rpow_one]
  calc
    ∫ ω in S, (∑ i : Fin n, if ε < |M.ξ n i ω| then (M.ξ n i ω) ^ 2 else 0) ∂μ
      ≤ fac * (∫ ω in S, (∑ i : Fin n, |a n i ω| ^ (2 + δ)) ∂μ) +
        fac * (∫ ω in S, (∑ i : Fin n, |b n i ω| ^ (2 + δ)) ∂μ) := hint
    _ ≤ fac * (C₄ * ((T : ℝ) * B ^ 2) ^ (δ / 2) * C_A * qR n) +
        fac * ((1 / 2 : ℝ) * C₆ * ((T : ℝ) * B ^ 2) ^ (δ / 2) * C_A * qR n) :=
        add_le_add (mul_le_mul_of_nonneg_left (ha_bound n c hc) hfac_nn)
          (mul_le_mul_of_nonneg_left (hb_bound n c hc) hfac_nn)
    _ = ((2 : ℝ) ^ (1 + δ) * (C₄ + C₆ / 2) * ((T : ℝ) * B ^ 2) ^ (δ / 2) * C_A) /
        (ε ^ δ * (qR n) ^ (δ / 2) * c ^ (1 + δ / 2)) := by
        dsimp only [fac, Kden]
        rw [hq_split]
        have h1 : ε ^ δ ≠ 0 := (Real.rpow_pos_of_pos hε δ).ne'
        have h2 : (qR n) ^ (δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hqn _).ne'
        have h3 : c ^ (1 + δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
        field_simp [hqn.ne', h1, h2, h3]

end ConditionB

end FixedEffects

