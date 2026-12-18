import FixedEffects.MartingaleBounds
import FixedEffects.FeasibleGLS
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Theorem 4.2 Steps 1–3: Matrix Calculus, Taylor Expansion & Plug-in Consistency

Formalizes Steps 1, 2, and 3 of the proof of Theorem 4.2 (`thrm:FnormFeas`, lines 1293–1336
of the paper), discharging the remaining high-level hypotheses (`hTaylor`, `hDhat_conv`, `hP_conv`)
of `theorem_4_2_part_i_feasible_gls_F_asymNorm`:

* **Spectral-Norm Submultiplicativity & 1D MVT / Taylor Remainder**:
  - `spectralNorm_mul_le`: `‖X Y‖₂ ≤ ‖X‖₂ · ‖Y‖₂`.
  - `abs_quadForm_le_spectralNorm_mul_normSq`: `|vᵀ M v| ≤ ‖M‖₂ · ‖v‖₂²`.
  - `abs_sub_le_of_hasDerivAt_bound`: 1D Mean Value Theorem bound `|h 1 - h 0| ≤ K`.
  - `abs_taylor_remainder_le_of_hasDerivAt_bound`: 1D Lagrange Taylor remainder
    `|g 1 - g 0 - g' 0| ≤ K / 2` via Rolle's theorem.
* **Exact Analytic Matrix Calculus along `Σ(t) = Σ + t Δ`**:
  - `MatrixHasDerivAt`: entrywise matrix derivative, closed under `+`, `-`, `•`, `*`, `ᵀ`, and
    matrix inversion (`MatrixHasDerivAt.inv` via Cramer continuity + difference-quotient identity).
  - `hasDerivAt_glsMatB`: `d/dt B(Σ(t)) = -B Δ B`.
  - `hasDerivAt_glsMatA`: `d/dt A(Σ(t)) = -B Δ A - A Δ B - A Δ A`.
  - `hasDerivAt_glsMatJ`: `d/dt J(Σ(t)) = -B Δ A - A Δ B - A Δ A + d_n B Δ B`.
  - `hasDerivAt_dJ`: exact second derivative `d²/dt² J(Σ(t))` as a degree-3 polynomial in `A, B, Δ`.
* **Uniform Spectral-Norm & Conjugated Frobenius-Norm Bounds (Step 1)**:
  - `spectralNorm_dJ_le`: `‖dJ[Δ]‖₂ ≤ (3 + |d_n|) M² ‖Δ‖₂`.
  - `spectralNorm_d2J_le`: `‖d²J[Δ]‖₂ ≤ (14 + 2 |d_n|) M³ ‖Δ‖₂²`.
  - `frobNormSq_conj_dJ_le`: `‖Cᵀ (∂_ℓ J(Σ)) C‖_F² ≤ 4 ‖L⁻¹‖₂⁴ (3 + d_n) q_n = O(q_n)`.
  - `quadFormCumulantVar_dQ_le`: `Var(∂_ℓ Q(Σ) | W) ≤ 4 (C₂ + 2) ‖L⁻¹‖₂⁴ (3 + d_n) / q_n`.
* **Discharging `hDhat_conv`, `hTaylor`, and `hP_conv` (Steps 2–3)**:
  - `glsDenominator_feas_tendstoInMeasure_one`: proves `D_n(Σ̂) →ᵖ 1` (`hDhat_conv`).
  - `glsQ_taylor_expansion_tendstoInMeasure`: proves `hTaylor`
    (`√q_n Q(Σ̂) - q_n⁻¹/² (ε*ᵀ P*_{feas} ε* - tr(P*_{feas})) →ᵖ 0`).
  - `glsPStarFeas_frob_consistent`: proves `hP_conv`
    (`q_n⁻¹/² ‖P̂*_{feas} - P*_{feas}‖_F →ᵖ 0`) under the weakened condition `‖Ĥ - H‖₂ →ᵖ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix BigOperators Topology ENNReal
open Matrix HansenEconometrics

namespace FixedEffects

/-! ### Spectral-Norm Submultiplicativity & 1D Calculus Bounds -/

section SpectralAndCalculus

/-- Spectral-norm quadratic form bound: `|vᵀ M v| ≤ ‖M‖₂ · ‖v‖₂²`. -/
lemma abs_quadForm_le_spectralNorm_mul_normSq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (v : α → ℝ) :
    |quadForm M v| ≤ spectralNorm M * dotProduct v v := by
  let vv : EuclideanSpace ℝ α := WithLp.toLp 2 v
  have hq : quadForm M v = dotProduct vv.ofLp ((Matrix.toEuclideanLin M) vv).ofLp := by
    rfl
  have hvv : ‖vv‖ ^ 2 = dotProduct v v := by
    rw [euclidean_norm_sq]; simp [dotProduct, vv, sq]
  rw [hq]
  calc
    |dotProduct vv.ofLp ((Matrix.toEuclideanLin M) vv).ofLp|
      ≤ ‖vv‖ * ‖(Matrix.toEuclideanLin M) vv‖ := abs_dotProduct_le_euclidean_norm_mul _ _
    _ ≤ ‖vv‖ * (spectralNorm M * ‖vv‖) :=
        mul_le_mul_of_nonneg_left (euclidean_mulVec_norm_le M vv) (norm_nonneg vv)
    _ = spectralNorm M * ‖vv‖ ^ 2 := by ring
    _ = spectralNorm M * dotProduct v v := by rw [hvv]

/-- 1D Mean Value Theorem bound: if `h` has derivative `h'` on `[0, 1]` with `|h' t| ≤ K`,
then `|h 1 - h 0| ≤ K`. -/
lemma abs_sub_le_of_hasDerivAt_bound {h h' : ℝ → ℝ} {K : ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |h' t| ≤ K) :
    |h 1 - h 0| ≤ K := by
  have hcont : ContinuousOn h (Icc 0 1) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one hcont
    (fun t ht => hderiv t (Ioo_subset_Icc_self ht))
  have h1 : h 1 - h 0 = h' c := by linarith [show (h 1 - h 0) / (1 - 0) = h 1 - h 0 by norm_num]
  rw [h1]
  exact hbound c (Ioo_subset_Icc_self hc)

/-- 1D Lagrange second-order Taylor remainder bound via Rolle's theorem:
if `g` has first derivative `g'` and second derivative `g''` on `[0, 1]` with `|g'' t| ≤ K`,
then `|g 1 - g 0 - g' 0| ≤ K / 2`. -/
lemma abs_taylor_remainder_le_of_hasDerivAt_bound {g g' g'' : ℝ → ℝ} {K : ℝ}
    (hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |g'' t| ≤ K) :
    |g 1 - g 0 - g' 0| ≤ K / 2 := by
  set R : ℝ := g 1 - g 0 - g' 0
  let φ : ℝ → ℝ := fun t => g t - g 0 - g' 0 * t - R * t ^ 2
  let φ' : ℝ → ℝ := fun t => g' t - g' 0 - 2 * R * t
  let φ'' : ℝ → ℝ := fun t => g'' t - 2 * R
  have hφd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have h1 := ((hd1 t ht).sub_const (g 0)).sub
      ((hasDerivAt_id t).const_mul (g' 0))
    have h2 : HasDerivAt (fun s => R * s ^ 2) (2 * R * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul R
      convert hp using 1; ring
    convert h1.sub h2 using 1
    simp [φ']
  have hφd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have h1 := (hd2 t ht).sub_const (g' 0)
    have h2 : HasDerivAt (fun s => 2 * R * s) (2 * R) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * R)
    exact h1.sub h2
  have hφ01 : φ 0 = φ 1 := by simp [φ, R]
  have hφcont : ContinuousOn φ (Icc 0 1) := fun t ht =>
    (hφd1 t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hφ'c⟩ := exists_hasDerivAt_eq_zero zero_lt_one hφcont hφ01
    (fun t ht => hφd1 t (Ioo_subset_Icc_self ht))
  have hφ'0c : φ' 0 = φ' c := by rw [hφ'c]; simp [φ']
  have hφ'cont : ContinuousOn φ' (Icc 0 c) := fun t ht =>
    (hφd2 t ⟨ht.1, ht.2.trans hc.2.le⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hφ''ξ⟩ := exists_hasDerivAt_eq_zero hc.1 hφ'cont hφ'0c
    (fun t ht => hφd2 t ⟨ht.1.le, ht.2.le.trans hc.2.le⟩)
  have hReq : R = g'' ξ / 2 := by
    dsimp only [φ''] at hφ''ξ
    linarith
  rw [hReq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (hbound ξ ⟨hξ.1.le, hξ.2.le.trans hc.2.le⟩) (by norm_num)

end SpectralAndCalculus

/-! ### Exact Entrywise Matrix Calculus for `A(Σ(t))`, `B(Σ(t))`, `J(Σ(t))` -/

section MatrixCalculus

/-- Entrywise derivative of a matrix-valued curve `M : ℝ → Matrix α β ℝ` at `t`. -/
def MatrixHasDerivAt {α β : Type*} (M : ℝ → Matrix α β ℝ) (M' : Matrix α β ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t

lemma MatrixHasDerivAt.const {α β : Type*} (C : Matrix α β ℝ) (t : ℝ) :
    MatrixHasDerivAt (fun _ => C) 0 t :=
  fun i j => hasDerivAt_const t (C i j)

lemma MatrixHasDerivAt.add {α β : Type*} {M₁ M₂ : ℝ → Matrix α β ℝ}
    {M₁' M₂' : Matrix α β ℝ} {t : ℝ}
    (h₁ : MatrixHasDerivAt M₁ M₁' t) (h₂ : MatrixHasDerivAt M₂ M₂' t) :
    MatrixHasDerivAt (fun s => M₁ s + M₂ s) (M₁' + M₂') t :=
  fun i j => (h₁ i j).add (h₂ i j)

lemma MatrixHasDerivAt.sub {α β : Type*} {M₁ M₂ : ℝ → Matrix α β ℝ}
    {M₁' M₂' : Matrix α β ℝ} {t : ℝ}
    (h₁ : MatrixHasDerivAt M₁ M₁' t) (h₂ : MatrixHasDerivAt M₂ M₂' t) :
    MatrixHasDerivAt (fun s => M₁ s - M₂ s) (M₁' - M₂') t :=
  fun i j => (h₁ i j).sub (h₂ i j)

lemma MatrixHasDerivAt.neg {α β : Type*} {M : ℝ → Matrix α β ℝ} {M' : Matrix α β ℝ} {t : ℝ}
    (h : MatrixHasDerivAt M M' t) :
    MatrixHasDerivAt (fun s => -M s) (-M') t :=
  fun i j => (h i j).neg

lemma MatrixHasDerivAt.const_smul {α β : Type*} {M : ℝ → Matrix α β ℝ}
    {M' : Matrix α β ℝ} {t : ℝ} (c : ℝ) (h : MatrixHasDerivAt M M' t) :
    MatrixHasDerivAt (fun s => c • M s) (c • M') t :=
  fun i j => (h i j).const_mul c

lemma MatrixHasDerivAt.mul {α β γ : Type*} [Fintype β]
    {M₁ : ℝ → Matrix α β ℝ} {M₂ : ℝ → Matrix β γ ℝ}
    {M₁' : Matrix α β ℝ} {M₂' : Matrix β γ ℝ} {t : ℝ}
    (h₁ : MatrixHasDerivAt M₁ M₁' t) (h₂ : MatrixHasDerivAt M₂ M₂' t) :
    MatrixHasDerivAt (fun s => M₁ s * M₂ s) (M₁' * M₂ t + M₁ t * M₂') t := by
  intro i k
  simp only [Matrix.mul_apply, Matrix.add_apply]
  have hsum : HasDerivAt (fun s => ∑ j : β, M₁ s i j * M₂ s j k)
      (∑ j : β, (M₁' i j * M₂ t j k + M₁ t i j * M₂' j k)) t :=
    HasDerivAt.fun_sum fun j _ => (h₁ i j).mul (h₂ j k)
  simpa only [Finset.sum_add_distrib] using hsum

lemma MatrixHasDerivAt.const_mul {α β γ : Type*} [Fintype β]
    (C : Matrix α β ℝ) {M : ℝ → Matrix β γ ℝ} {M' : Matrix β γ ℝ} {t : ℝ}
    (h : MatrixHasDerivAt M M' t) :
    MatrixHasDerivAt (fun s => C * M s) (C * M') t := by
  simpa using (MatrixHasDerivAt.const C t).mul h

lemma MatrixHasDerivAt.mul_const {α β γ : Type*} [Fintype β]
    {M : ℝ → Matrix α β ℝ} {M' : Matrix α β ℝ} (C : Matrix β γ ℝ) {t : ℝ}
    (h : MatrixHasDerivAt M M' t) :
    MatrixHasDerivAt (fun s => M s * C) (M' * C) t := by
  simpa using h.mul (MatrixHasDerivAt.const C t)

lemma MatrixHasDerivAt.quadForm_apply {α : Type*} [Fintype α]
    {M : ℝ → Matrix α α ℝ} {M' : Matrix α α ℝ} {t : ℝ}
    (h : MatrixHasDerivAt M M' t) (e : α → ℝ) :
    HasDerivAt (fun s => FixedEffects.quadForm (M s) e) (FixedEffects.quadForm M' e) t := by
  have heq : ∀ s, FixedEffects.quadForm (M s) e = ∑ i : α, ∑ j : α, M s i j * (e i * e j) :=
    fun s => quadForm_eq_sum (M s) e
  have heq' : FixedEffects.quadForm M' e = ∑ i : α, ∑ j : α, M' i j * (e i * e j) :=
    quadForm_eq_sum M' e
  simp_rw [heq, heq']
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (h i j).mul_const (e i * e j)

/-- Continuity of `det (M s)` when `M` is entrywise continuous at `t`. -/
lemma continuousAt_det_of_entrywise {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℝ → Matrix α α ℝ} {t : ℝ}
    (hc : ∀ i j, ContinuousAt (fun s => M s i j) t) :
    ContinuousAt (fun s => (M s).det) t := by
  simp_rw [Matrix.det_apply]
  exact tendsto_finset_sum _ fun σ _ =>
    (tendsto_finset_prod _ fun i _ => hc (σ i) i).const_smul _

/-- Continuity of `(M s)⁻¹` entrywise at `t` when `M` is entrywise continuous and
`det (M t) ≠ 0` (via Cramer's formula `M⁻¹ = (det M)⁻¹ • adjugate M`). -/
lemma continuousAt_inv_of_entrywise {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℝ → Matrix α α ℝ} {t : ℝ}
    (hc : ∀ i j, ContinuousAt (fun s => M s i j) t) (hdet : (M t).det ≠ 0) :
    ∀ i j, ContinuousAt (fun s => (M s)⁻¹ i j) t := by
  intro i j
  have hdet_c : ContinuousAt (fun s => (M s).det) t := continuousAt_det_of_entrywise hc
  have hadj_c : ContinuousAt (fun s => (M s).adjugate i j) t := by
    simp_rw [Matrix.adjugate_apply]
    refine continuousAt_det_of_entrywise fun r c => ?_
    simp only [Matrix.updateRow_apply]
    by_cases hr : r = j
    · subst hr; simpa using continuousAt_const
    · simpa [hr] using hc r c
  have heq : ∀ s, (M s)⁻¹ i j = (M s).det⁻¹ * (M s).adjugate i j := fun s => by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [heq]
  exact (hdet_c.inv₀ hdet).mul hadj_c

/-- **Exact analytic derivative of matrix inversion**:
if `M` has entrywise derivative `M'` at `t` and `det (M t) ≠ 0`, then `s ↦ (M s)⁻¹`
has entrywise derivative `-(M t)⁻¹ * M' * (M t)⁻¹` at `t`. -/
theorem MatrixHasDerivAt.inv {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℝ → Matrix α α ℝ} {M' : Matrix α α ℝ} {t : ℝ}
    (h : MatrixHasDerivAt M M' t) (hdet : (M t).det ≠ 0) :
    MatrixHasDerivAt (fun s => (M s)⁻¹) (-((M t)⁻¹ * M' * (M t)⁻¹)) t := by
  have hc : ∀ i j, ContinuousAt (fun s => M s i j) t := fun i j => (h i j).continuousAt
  have hdet_c : ContinuousAt (fun s => (M s).det) t := continuousAt_det_of_entrywise hc
  have hinv_c : ∀ i j, ContinuousAt (fun s => (M s)⁻¹ i j) t :=
    continuousAt_inv_of_entrywise hc hdet
  have hdet_ev : ∀ᶠ s in 𝓝 t, (M s).det ≠ 0 := hdet_c.eventually_ne hdet
  have hMt_mul : M t * (M t)⁻¹ = 1 := Matrix.mul_nonsing_inv (M t) (isUnit_iff_ne_zero.mpr hdet)
  intro i j
  rw [hasDerivAt_iff_tendsto_slope]
  have hdiff_ev : ∀ᶠ s in 𝓝[≠] t,
      slope (fun s => (M s)⁻¹ i j) t s =
      -(∑ k : α, ∑ l : α,
        (M s)⁻¹ i k * (slope (fun r => M r k l) t s * (M t)⁻¹ l j)) := by
    filter_upwards [nhdsWithin_le_nhds hdet_ev, self_mem_nhdsWithin] with s hs_det hs_ne
    have hMs_inv : (M s)⁻¹ * M s = 1 :=
      Matrix.nonsing_inv_mul (M s) (isUnit_iff_ne_zero.mpr hs_det)
    have hmat_diff : (M s)⁻¹ - (M t)⁻¹ = -((M s)⁻¹ * (M s - M t) * (M t)⁻¹) := by
      have h1 : (M s)⁻¹ * (M s - M t) * (M t)⁻¹ = (M t)⁻¹ - (M s)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hMs_inv, Matrix.one_mul,
          Matrix.mul_assoc, hMt_mul, Matrix.mul_one]
      rw [h1, neg_sub]
    have hentry := congr_fun (congr_fun hmat_diff i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at hentry
    rw [slope_def_field, hentry]
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hs_ne
    simp_rw [slope_def_field, Finset.sum_mul]
    rw [neg_div, Finset.sum_comm, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp [hst]
  have htend : Tendsto
      (fun s => -(∑ k : α, ∑ l : α,
        (M s)⁻¹ i k * (slope (fun r => M r k l) t s * (M t)⁻¹ l j)))
      (𝓝[≠] t) (𝓝 (-((M t)⁻¹ * M' * (M t)⁻¹) i j)) := by
    have hrhs : -((M t)⁻¹ * M' * (M t)⁻¹) i j =
        -(∑ k : α, ∑ l : α, (M t)⁻¹ i k * (M' k l * (M t)⁻¹ l j)) := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hrhs]
    refine Tendsto.neg (tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun l _ => ?_)
    have h1 : Tendsto (fun s => (M s)⁻¹ i k) (𝓝[≠] t) (𝓝 ((M t)⁻¹ i k)) :=
      (hinv_c i k).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => slope (fun r => M r k l) t s) (𝓝[≠] t) (𝓝 (M' k l)) :=
      (hasDerivAt_iff_tendsto_slope.mp (h k l))
    exact h1.mul (h2.mul_const ((M t)⁻¹ l j))
  exact htend.congr' (hdiff_ev.mono fun _ h => h.symm)

/-- Matrix-inverse-based definitions of `B(Σ̃)`, `A(Σ̃)`, and `J(Σ̃)` using `Matrix.inv`
so they vary smoothly with `Σ̃` without needing per-point `[Invertible]` typeclasses. -/
noncomputable def glsMatBInv {N p : Type*} [Fintype N] [Fintype p] [DecidableEq N] [DecidableEq p]
    (W : Matrix N p ℝ) (SigmaM : Matrix N N ℝ) : Matrix N N ℝ :=
  SigmaM⁻¹ - SigmaM⁻¹ * W * (Wᵀ * SigmaM⁻¹ * W)⁻¹ * Wᵀ * SigmaM⁻¹

noncomputable def glsMatAInv {N p q : Type*} [Fintype N] [Fintype p] [Fintype q]
    [DecidableEq N] [DecidableEq p] [DecidableEq q]
    (W : Matrix N p ℝ) (Rt : Matrix p q ℝ) (SigmaM : Matrix N N ℝ) : Matrix N N ℝ :=
  let Ginv := (Wᵀ * SigmaM⁻¹ * W)⁻¹
  SigmaM⁻¹ * W * Ginv * Rt * (Rtᵀ * Ginv * Rt)⁻¹ * Rtᵀ * Ginv * Wᵀ * SigmaM⁻¹

noncomputable def glsMatJInv {N p q : Type*} [Fintype N] [Fintype p] [Fintype q]
    [DecidableEq N] [DecidableEq p] [DecidableEq q]
    (W : Matrix N p ℝ) (Rt : Matrix p q ℝ) (SigmaM : Matrix N N ℝ) (dn : ℝ) : Matrix N N ℝ :=
  glsMatAInv W Rt SigmaM - dn • glsMatBInv W SigmaM

/-- **Theorem 4.2 Step 1 — Exact derivative of `B(Σ(t))`**:
`d/dt B(Σ(t)) = -B(Σ(t)) Δ B(Σ(t))` along `Σ(t) = Σ + t Δ`. -/
theorem hasDerivAt_glsMatBInv {N p : Type*} [Fintype N] [Fintype p]
    [DecidableEq N] [DecidableEq p]
    (W : Matrix N p ℝ) (SigmaM Δ : Matrix N N ℝ) (t : ℝ)
    (hS : (SigmaM + t • Δ).det ≠ 0)
    (hG : (Wᵀ * (SigmaM + t • Δ)⁻¹ * W).det ≠ 0) :
    let S : ℝ → Matrix N N ℝ := fun s => SigmaM + s • Δ
    let Bt := glsMatBInv W (S t)
    MatrixHasDerivAt (fun s => glsMatBInv W (S s)) (-(Bt * Δ * Bt)) t := by
  intro S Bt
  have hSd : MatrixHasDerivAt S Δ t := by
    intro i j
    simpa [S] using ((hasDerivAt_id t).mul_const (Δ i j)).const_add (SigmaM i j)
  set Sinv := (S t)⁻¹
  have hSinv_d : MatrixHasDerivAt (fun s => (S s)⁻¹) (-(Sinv * Δ * Sinv)) t :=
    hSd.inv hS
  let G : ℝ → Matrix p p ℝ := fun s => Wᵀ * (S s)⁻¹ * W
  set Ginv := (G t)⁻¹
  have hGd : MatrixHasDerivAt G (-(Wᵀ * Sinv * Δ * Sinv * W)) t := by
    have h1 := (hSinv_d.const_mul Wᵀ).mul_const W
    convert h1 using 1
    simp [Matrix.mul_assoc]
  have hGinv_d : MatrixHasDerivAt (fun s => (G s)⁻¹)
      (Ginv * Wᵀ * Sinv * Δ * Sinv * W * Ginv) t := by
    have h1 := hGd.inv hG
    convert h1 using 1
    simp only [Ginv, mul_neg, neg_mul, Matrix.mul_assoc]
    ext i j; simp
  have hL_d : MatrixHasDerivAt (fun s => (S s)⁻¹ * W) (-(Sinv * Δ * Sinv * W)) t := by
    convert hSinv_d.mul_const W using 1; simp [Matrix.mul_assoc]
  have hR_d : MatrixHasDerivAt (fun s => Wᵀ * (S s)⁻¹) (-(Wᵀ * Sinv * Δ * Sinv)) t := by
    convert hSinv_d.const_mul Wᵀ using 1; simp [Matrix.mul_assoc]
  have hmid_d := (hL_d.mul hGinv_d).mul hR_d
  have hB_d := hSinv_d.sub hmid_d
  have hBeq : ∀ s, glsMatBInv W (S s) =
      (S s)⁻¹ - (S s)⁻¹ * W * (G s)⁻¹ * (Wᵀ * (S s)⁻¹) := fun s => by
    unfold glsMatBInv; simp [G, Matrix.mul_assoc]
  have hB_d' : MatrixHasDerivAt (fun s => glsMatBInv W (S s))
      (-(Sinv * Δ * Sinv) -
        ((-(Sinv * Δ * Sinv * W) * (G t)⁻¹ +
            (S t)⁻¹ * W * (Ginv * Wᵀ * Sinv * Δ * Sinv * W * Ginv)) *
            (Wᵀ * (S t)⁻¹) +
          (S t)⁻¹ * W * (G t)⁻¹ * -(Wᵀ * Sinv * Δ * Sinv))) t := by
    simpa only [← hBeq] using hB_d
  convert hB_d' using 1
  dsimp only [Bt, glsMatBInv]
  change -( (Sinv - Sinv * W * Ginv * Wᵀ * Sinv) * Δ * (Sinv - Sinv * W * Ginv * Wᵀ * Sinv) ) =
    -(Sinv * Δ * Sinv) -
      ((-(Sinv * Δ * Sinv * W) * Ginv + Sinv * W * (Ginv * Wᵀ * Sinv * Δ * Sinv * W * Ginv)) *
          (Wᵀ * Sinv) +
        Sinv * W * Ginv * -(Wᵀ * Sinv * Δ * Sinv))
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul,
    Matrix.mul_assoc]
  abel

/-- **Theorem 4.2 Step 1 — Exact derivative of `A(Σ(t))`**:
`d/dt A(Σ(t)) = -B Δ A - A Δ B - A Δ A` along `Σ(t) = Σ + t Δ`. -/
theorem hasDerivAt_glsMatAInv {N p q : Type*} [Fintype N] [Fintype p] [Fintype q]
    [DecidableEq N] [DecidableEq p] [DecidableEq q]
    (W : Matrix N p ℝ) (Rt : Matrix p q ℝ) (SigmaM Δ : Matrix N N ℝ) (t : ℝ)
    (hS : (SigmaM + t • Δ).det ≠ 0)
    (hG : (Wᵀ * (SigmaM + t • Δ)⁻¹ * W).det ≠ 0)
    (hH : (Rtᵀ * (Wᵀ * (SigmaM + t • Δ)⁻¹ * W)⁻¹ * Rt).det ≠ 0) :
    let S : ℝ → Matrix N N ℝ := fun s => SigmaM + s • Δ
    let At := glsMatAInv W Rt (S t)
    let Bt := glsMatBInv W (S t)
    MatrixHasDerivAt (fun s => glsMatAInv W Rt (S s))
      (-(Bt * Δ * At) - At * Δ * Bt - At * Δ * At) t := by
  intro S At Bt
  have hSd : MatrixHasDerivAt S Δ t := by
    intro i j
    simpa [S] using ((hasDerivAt_id t).mul_const (Δ i j)).const_add (SigmaM i j)
  set Sinv := (S t)⁻¹
  have hSinv_d : MatrixHasDerivAt (fun s => (S s)⁻¹) (-(Sinv * Δ * Sinv)) t := hSd.inv hS
  let G : ℝ → Matrix p p ℝ := fun s => Wᵀ * (S s)⁻¹ * W
  set Ginv := (G t)⁻¹
  have hGd : MatrixHasDerivAt G (-(Wᵀ * Sinv * Δ * Sinv * W)) t := by
    convert (hSinv_d.const_mul Wᵀ).mul_const W using 1; simp [Matrix.mul_assoc]
  have hGinv_d : MatrixHasDerivAt (fun s => (G s)⁻¹)
      (Ginv * Wᵀ * Sinv * Δ * Sinv * W * Ginv) t := by
    convert hGd.inv hG using 1
    simp only [Ginv, mul_neg, neg_mul, Matrix.mul_assoc]
    ext i j; simp
  let K : ℝ → Matrix q N ℝ := fun s => Rtᵀ * (G s)⁻¹ * Wᵀ * (S s)⁻¹
  let Kt : Matrix q N ℝ := K t
  have hKd : MatrixHasDerivAt K (-(Kt * Δ * Bt)) t := by
    have h1 := (hGinv_d.const_mul Rtᵀ).mul (hSinv_d.const_mul Wᵀ)
    have hKeq : ∀ s, K s = (Rtᵀ * (G s)⁻¹) * (Wᵀ * (S s)⁻¹) := fun s => by
      simp [K, Matrix.mul_assoc]
    have h1' : MatrixHasDerivAt K
        ((Rtᵀ * (Ginv * Wᵀ * Sinv * Δ * Sinv * W * Ginv)) * (Wᵀ * (S t)⁻¹) +
         (Rtᵀ * (G t)⁻¹) * (-(Wᵀ * Sinv * Δ * Sinv))) t := by
      simpa only [← hKeq, Matrix.mul_neg, Matrix.mul_assoc] using h1
    convert h1' using 1
    change -((Rtᵀ * Ginv * Wᵀ * Sinv) * Δ * (Sinv - Sinv * W * Ginv * Wᵀ * Sinv)) =
      Rtᵀ * (Ginv * Wᵀ * Sinv * Δ * Sinv * W * Ginv) * (Wᵀ * Sinv) +
      Rtᵀ * Ginv * -(Wᵀ * Sinv * Δ * Sinv)
    simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  let H : ℝ → Matrix q q ℝ := fun s => Rtᵀ * (G s)⁻¹ * Rt
  set Hinv := (H t)⁻¹
  have hHd : MatrixHasDerivAt H (Kt * Δ * (Sinv * W * Ginv * Rt)) t := by
    have h1 := (hGinv_d.const_mul Rtᵀ).mul_const Rt
    convert h1 using 1
    simp [Kt, K, Sinv, Ginv, Matrix.mul_assoc]
  have hHinv_d : MatrixHasDerivAt (fun s => (H s)⁻¹)
      (-(Hinv * Kt * Δ * (Sinv * W * Ginv * Rt) * Hinv)) t := by
    convert hHd.inv hH using 1
    simp [Hinv, Matrix.mul_assoc]
  let Kl : ℝ → Matrix N q ℝ := fun s => (S s)⁻¹ * W * (G s)⁻¹ * Rt
  let Klt : Matrix N q ℝ := Kl t
  have hKld : MatrixHasDerivAt Kl (-(Bt * Δ * Klt)) t := by
    have hL := hSinv_d.mul_const W
    have hR := hGinv_d.mul_const Rt
    have h1 := hL.mul hR
    have hKleq : ∀ s, Kl s = ((S s)⁻¹ * W) * ((G s)⁻¹ * Rt) := fun s => by
      simp [Kl, Matrix.mul_assoc]
    have h1' : MatrixHasDerivAt Kl
        ((-(Sinv * Δ * Sinv) * W) * ((G t)⁻¹ * Rt) +
         ((S t)⁻¹ * W) * (Ginv * Wᵀ * Sinv * Δ * Sinv * W * Ginv * Rt)) t := by
      simpa only [← hKleq] using h1
    convert h1' using 1
    change -((Sinv - Sinv * W * Ginv * Wᵀ * Sinv) * Δ * (Sinv * W * Ginv * Rt)) =
      -(Sinv * Δ * Sinv) * W * (Ginv * Rt) +
      Sinv * W * (Ginv * Wᵀ * Sinv * Δ * Sinv * W * Ginv * Rt)
    simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hAeq : ∀ s, glsMatAInv W Rt (S s) = Kl s * (H s)⁻¹ * K s := fun s => by
    unfold glsMatAInv; simp [Kl, H, K, G, Matrix.mul_assoc]
  have hAd := (hKld.mul hHinv_d).mul hKd
  have hAd' : MatrixHasDerivAt (fun s => glsMatAInv W Rt (S s))
      ((-(Bt * Δ * Klt) * (H t)⁻¹ + Kl t * -(Hinv * Kt * Δ * (Sinv * W * Ginv * Rt) * Hinv)) *
          K t +
        Kl t * (H t)⁻¹ * -(Kt * Δ * Bt)) t := by
    simpa only [← hAeq] using hAd
  convert hAd' using 1
  have hAt_eq : At = Klt * Hinv * Kt := by
    dsimp only [At, Klt, Hinv, Kt]; exact hAeq t
  rw [hAt_eq]
  change -(Bt * Δ * (Klt * Hinv * Kt)) - (Klt * Hinv * Kt) * Δ * Bt -
      (Klt * Hinv * Kt) * Δ * (Klt * Hinv * Kt) =
    (-(Bt * Δ * Klt) * Hinv + Klt * -(Hinv * Kt * Δ * Klt * Hinv)) * Kt +
      Klt * Hinv * -(Kt * Δ * Bt)
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- **Theorem 4.2 Step 1 — Exact first derivative of `J(Σ(t))`**:
`d/dt J(Σ(t)) = -B Δ A - A Δ B - A Δ A + d_n B Δ B`. -/
theorem hasDerivAt_glsMatJInv {N p q : Type*} [Fintype N] [Fintype p] [Fintype q]
    [DecidableEq N] [DecidableEq p] [DecidableEq q]
    (W : Matrix N p ℝ) (Rt : Matrix p q ℝ) (SigmaM Δ : Matrix N N ℝ) (dn t : ℝ)
    (hS : (SigmaM + t • Δ).det ≠ 0)
    (hG : (Wᵀ * (SigmaM + t • Δ)⁻¹ * W).det ≠ 0)
    (hH : (Rtᵀ * (Wᵀ * (SigmaM + t • Δ)⁻¹ * W)⁻¹ * Rt).det ≠ 0) :
    let S : ℝ → Matrix N N ℝ := fun s => SigmaM + s • Δ
    let At := glsMatAInv W Rt (S t)
    let Bt := glsMatBInv W (S t)
    MatrixHasDerivAt (fun s => glsMatJInv W Rt (S s) dn)
      (-(Bt * Δ * At) - At * Δ * Bt - At * Δ * At + dn • (Bt * Δ * Bt)) t := by
  intro S At Bt
  have hA := hasDerivAt_glsMatAInv W Rt SigmaM Δ t hS hG hH
  have hB := hasDerivAt_glsMatBInv W SigmaM Δ t hS hG
  have hJ := hA.sub (hB.const_smul dn)
  have hJeq : (fun s => glsMatJInv W Rt (S s) dn) =
      (fun s => glsMatAInv W Rt (S s) - dn • glsMatBInv W (S s)) := rfl
  rw [hJeq]
  convert hJ using 1
  dsimp only [S, At, Bt]
  simp only [smul_neg, sub_neg_eq_add]

/-- Explicit second derivative formula `d²J(A, B, Δ, d_n)` of `t ↦ J(Σ + t Δ)`. -/
def d2JExpr {N : Type*} [Fintype N]
    (A B Δ : Matrix N N ℝ) (dn : ℝ) : Matrix N N ℝ :=
  let dB := -(B * Δ * B);
  let dA := -(B * Δ * A) - A * Δ * B - A * Δ * A;
  -(dB * Δ * A + B * Δ * dA) - (dA * Δ * B + A * Δ * dB) - (dA * Δ * A + A * Δ * dA) +
    dn • (dB * Δ * B + B * Δ * dB)

/-- **Theorem 4.2 Step 1 — Exact second derivative of `J(Σ(t))`**:
`d/dt (J'(Σ(t))) = d2JExpr (A(Σ(t))) (B(Σ(t))) Δ dn`. -/
theorem hasDerivAt_dJInv {N p q : Type*} [Fintype N] [Fintype p] [Fintype q]
    [DecidableEq N] [DecidableEq p] [DecidableEq q]
    (W : Matrix N p ℝ) (Rt : Matrix p q ℝ) (SigmaM Δ : Matrix N N ℝ) (dn t : ℝ)
    (hS : (SigmaM + t • Δ).det ≠ 0)
    (hG : (Wᵀ * (SigmaM + t • Δ)⁻¹ * W).det ≠ 0)
    (hH : (Rtᵀ * (Wᵀ * (SigmaM + t • Δ)⁻¹ * W)⁻¹ * Rt).det ≠ 0) :
    let S : ℝ → Matrix N N ℝ := fun s => SigmaM + s • Δ
    let dJ : ℝ → Matrix N N ℝ := fun s =>
      let As := glsMatAInv W Rt (S s);
      let Bs := glsMatBInv W (S s);
      -(Bs * Δ * As) - As * Δ * Bs - As * Δ * As + dn • (Bs * Δ * Bs)
    MatrixHasDerivAt dJ (d2JExpr (glsMatAInv W Rt (S t)) (glsMatBInv W (S t)) Δ dn) t := by
  intro S dJ
  have hA := hasDerivAt_glsMatAInv W Rt SigmaM Δ t hS hG hH
  have hB := hasDerivAt_glsMatBInv W SigmaM Δ t hS hG
  have hBA := (hB.mul_const Δ).mul hA
  have hAB := (hA.mul_const Δ).mul hB
  have hAA := (hA.mul_const Δ).mul hA
  have hBB := (hB.mul_const Δ).mul hB
  have htot := ((hBA.neg.sub hAB).sub hAA).add (hBB.const_smul dn)
  convert htot using 1

end MatrixCalculus

/-! ### Uniform Spectral-Norm & Conjugated Frobenius-Norm Bounds (Step 1) -/

section UniformDerivativeBounds

/-- Uniform spectral-norm bound on `dB = -B Δ B`: `‖dB‖₂ ≤ M² ‖Δ‖₂`. -/
lemma spectralNorm_dB_le {N : Type*} [Fintype N] [DecidableEq N]
    {B Δ : Matrix N N ℝ} {M : ℝ} (hB : spectralNorm B ≤ M) :
    spectralNorm (-(B * Δ * B)) ≤ M ^ 2 * spectralNorm Δ := by
  have hM : 0 ≤ M := (spectralNorm_nonneg B).trans hB
  rw [spectralNorm_neg]
  calc
    spectralNorm (B * Δ * B)
      ≤ spectralNorm (B * Δ) * spectralNorm B := spectralNorm_mul_le _ _
    _ ≤ (spectralNorm B * spectralNorm Δ) * spectralNorm B :=
        mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg B)
    _ ≤ (M * spectralNorm Δ) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_right hB (spectralNorm_nonneg Δ)) hB
          (spectralNorm_nonneg B) (mul_nonneg hM (spectralNorm_nonneg Δ))
    _ = M ^ 2 * spectralNorm Δ := by ring

/-- Uniform spectral-norm bound on `dA = -B Δ A - A Δ B - A Δ A`: `‖dA‖₂ ≤ 3 M² ‖Δ‖₂`. -/
lemma spectralNorm_dA_le {N : Type*} [Fintype N] [DecidableEq N]
    {A B Δ : Matrix N N ℝ} {M : ℝ} (hA : spectralNorm A ≤ M) (hB : spectralNorm B ≤ M) :
    spectralNorm (-(B * Δ * A) - A * Δ * B - A * Δ * A) ≤ 3 * M ^ 2 * spectralNorm Δ := by
  have hM : 0 ≤ M := (spectralNorm_nonneg A).trans hA
  have htri : ∀ X Y : Matrix N N ℝ, spectralNorm X ≤ M → spectralNorm Y ≤ M →
      spectralNorm (X * Δ * Y) ≤ M ^ 2 * spectralNorm Δ := fun X Y hX hY => by
    calc
      spectralNorm (X * Δ * Y)
        ≤ spectralNorm (X * Δ) * spectralNorm Y := spectralNorm_mul_le _ _
      _ ≤ (spectralNorm X * spectralNorm Δ) * spectralNorm Y :=
          mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg Y)
      _ ≤ (M * spectralNorm Δ) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_right hX (spectralNorm_nonneg Δ)) hY
            (spectralNorm_nonneg Y) (mul_nonneg hM (spectralNorm_nonneg Δ))
      _ = M ^ 2 * spectralNorm Δ := by ring
  calc
    spectralNorm (-(B * Δ * A) - A * Δ * B - A * Δ * A)
      ≤ spectralNorm (-(B * Δ * A) - A * Δ * B) + spectralNorm (A * Δ * A) :=
        spectralNorm_sub_le _ _
    _ ≤ spectralNorm (-(B * Δ * A)) + spectralNorm (A * Δ * B) + spectralNorm (A * Δ * A) :=
        add_le_add (spectralNorm_sub_le _ _) le_rfl
    _ = spectralNorm (B * Δ * A) + spectralNorm (A * Δ * B) + spectralNorm (A * Δ * A) := by
        rw [spectralNorm_neg]
    _ ≤ M ^ 2 * spectralNorm Δ + M ^ 2 * spectralNorm Δ + M ^ 2 * spectralNorm Δ :=
        add_le_add (add_le_add (htri B A hB hA) (htri A B hA hB)) (htri A A hA hA)
    _ = 3 * M ^ 2 * spectralNorm Δ := by ring

/-- **Uniform spectral-norm bound on `d²J` (Theorem 4.2, Step 1, line 1300)**:
`‖d²J(A, B, Δ, d_n)‖₂ ≤ (14 + 2 |d_n|) M³ ‖Δ‖₂²`. -/
theorem spectralNorm_d2JExpr_le {N : Type*} [Fintype N] [DecidableEq N]
    {A B Δ : Matrix N N ℝ} {M : ℝ} (dn : ℝ)
    (hA : spectralNorm A ≤ M) (hB : spectralNorm B ≤ M) :
    spectralNorm (d2JExpr A B Δ dn) ≤ (14 + 2 * |dn|) * M ^ 3 * (spectralNorm Δ) ^ 2 := by
  have hM : 0 ≤ M := (spectralNorm_nonneg A).trans hA
  have hΔ : 0 ≤ spectralNorm Δ := spectralNorm_nonneg Δ
  set dB := -(B * Δ * B)
  set dA := -(B * Δ * A) - A * Δ * B - A * Δ * A
  have hdB : spectralNorm dB ≤ M ^ 2 * spectralNorm Δ := spectralNorm_dB_le hB
  have hdA : spectralNorm dA ≤ 3 * M ^ 2 * spectralNorm Δ := spectralNorm_dA_le hA hB
  have hprod : ∀ X Y : Matrix N N ℝ, ∀ CX CY : ℝ, 0 ≤ CX →
      spectralNorm X ≤ CX → spectralNorm Y ≤ CY →
      spectralNorm (X * Δ * Y) ≤ CX * CY * spectralNorm Δ := fun X Y CX CY hCX hX hY => by
    calc
      spectralNorm (X * Δ * Y)
        ≤ spectralNorm (X * Δ) * spectralNorm Y := spectralNorm_mul_le _ _
      _ ≤ (spectralNorm X * spectralNorm Δ) * spectralNorm Y :=
          mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg Y)
      _ ≤ (CX * spectralNorm Δ) * CY :=
          mul_le_mul (mul_le_mul_of_nonneg_right hX hΔ) hY (spectralNorm_nonneg Y)
            (mul_nonneg hCX hΔ)
      _ = CX * CY * spectralNorm Δ := by ring
  have h1 : spectralNorm (dB * Δ * A) ≤ M ^ 3 * (spectralNorm Δ) ^ 2 := by
    have := hprod dB A (M ^ 2 * spectralNorm Δ) M (by positivity) hdB hA
    linarith
  have h2 : spectralNorm (B * Δ * dA) ≤ 3 * M ^ 3 * (spectralNorm Δ) ^ 2 := by
    have := hprod B dA M (3 * M ^ 2 * spectralNorm Δ) hM hB hdA
    linarith
  have h3 : spectralNorm (dA * Δ * B) ≤ 3 * M ^ 3 * (spectralNorm Δ) ^ 2 := by
    have := hprod dA B (3 * M ^ 2 * spectralNorm Δ) M (by positivity) hdA hB
    linarith
  have h4 : spectralNorm (A * Δ * dB) ≤ M ^ 3 * (spectralNorm Δ) ^ 2 := by
    have := hprod A dB M (M ^ 2 * spectralNorm Δ) hM hA hdB
    linarith
  have h5 : spectralNorm (dA * Δ * A) ≤ 3 * M ^ 3 * (spectralNorm Δ) ^ 2 := by
    have := hprod dA A (3 * M ^ 2 * spectralNorm Δ) M (by positivity) hdA hA
    linarith
  have h6 : spectralNorm (A * Δ * dA) ≤ 3 * M ^ 3 * (spectralNorm Δ) ^ 2 := by
    have := hprod A dA M (3 * M ^ 2 * spectralNorm Δ) hM hA hdA
    linarith
  have h7 : spectralNorm (dB * Δ * B) ≤ M ^ 3 * (spectralNorm Δ) ^ 2 := by
    have := hprod dB B (M ^ 2 * spectralNorm Δ) M (by positivity) hdB hB
    linarith
  have h8 : spectralNorm (B * Δ * dB) ≤ M ^ 3 * (spectralNorm Δ) ^ 2 := by
    have := hprod B dB M (M ^ 2 * spectralNorm Δ) hM hB hdB
    linarith
  unfold d2JExpr
  dsimp only
  calc
    spectralNorm (-(dB * Δ * A + B * Δ * dA) - (dA * Δ * B + A * Δ * dB) -
        (dA * Δ * A + A * Δ * dA) + dn • (dB * Δ * B + B * Δ * dB))
      ≤ spectralNorm (-(dB * Δ * A + B * Δ * dA) - (dA * Δ * B + A * Δ * dB) -
          (dA * Δ * A + A * Δ * dA)) + spectralNorm (dn • (dB * Δ * B + B * Δ * dB)) :=
        spectralNorm_add_le _ _
    _ ≤ spectralNorm (-(dB * Δ * A + B * Δ * dA) - (dA * Δ * B + A * Δ * dB)) +
          spectralNorm (dA * Δ * A + A * Δ * dA) +
          |dn| * spectralNorm (dB * Δ * B + B * Δ * dB) := by
        rw [spectralNorm_smul]
        exact add_le_add (spectralNorm_sub_le _ _) le_rfl
    _ ≤ spectralNorm (-(dB * Δ * A + B * Δ * dA)) + spectralNorm (dA * Δ * B + A * Δ * dB) +
          spectralNorm (dA * Δ * A + A * Δ * dA) +
          |dn| * spectralNorm (dB * Δ * B + B * Δ * dB) :=
        add_le_add (add_le_add (spectralNorm_sub_le _ _) le_rfl) le_rfl
    _ = spectralNorm (dB * Δ * A + B * Δ * dA) + spectralNorm (dA * Δ * B + A * Δ * dB) +
          spectralNorm (dA * Δ * A + A * Δ * dA) +
          |dn| * spectralNorm (dB * Δ * B + B * Δ * dB) := by rw [spectralNorm_neg]
    _ ≤ (spectralNorm (dB * Δ * A) + spectralNorm (B * Δ * dA)) +
          (spectralNorm (dA * Δ * B) + spectralNorm (A * Δ * dB)) +
          (spectralNorm (dA * Δ * A) + spectralNorm (A * Δ * dA)) +
          |dn| * (spectralNorm (dB * Δ * B) + spectralNorm (B * Δ * dB)) :=
      add_le_add (add_le_add (add_le_add (spectralNorm_add_le _ _) (spectralNorm_add_le _ _))
        (spectralNorm_add_le _ _))
        (mul_le_mul_of_nonneg_left (spectralNorm_add_le _ _) (abs_nonneg _))
    _ ≤ (M ^ 3 * (spectralNorm Δ) ^ 2 + 3 * M ^ 3 * (spectralNorm Δ) ^ 2) +
          (3 * M ^ 3 * (spectralNorm Δ) ^ 2 + M ^ 3 * (spectralNorm Δ) ^ 2) +
          (3 * M ^ 3 * (spectralNorm Δ) ^ 2 + 3 * M ^ 3 * (spectralNorm Δ) ^ 2) +
          |dn| * (M ^ 3 * (spectralNorm Δ) ^ 2 + M ^ 3 * (spectralNorm Δ) ^ 2) :=
        add_le_add (add_le_add (add_le_add (add_le_add h1 h2) (add_le_add h3 h4))
          (add_le_add h5 h6)) (mul_le_mul_of_nonneg_left (add_le_add h7 h8) (abs_nonneg _))
    _ = (14 + 2 * |dn|) * M ^ 3 * (spectralNorm Δ) ^ 2 := by ring

/-- **Frobenius bound on `Cᵀ (∂_ℓ J(Σ)) C` (Theorem 4.2, Step 1, lines 1301–1303)**:
for `Ẽ = C⁻¹ (I_n ⊗ E_ℓ) C⁻¹ᵀ`, `P* = glsRestrProj Wt Rt`, and `M = annihilatorMatrix Wt`,
we have `‖-(M Ẽ P*) - (P* Ẽ M) - (P* Ẽ P*) + d_n (M Ẽ M)‖_F² ≤ 4 ‖Ẽ‖₂² (3 q_n + d_n² m_n)`. -/
theorem frobNormSq_conj_dJ_le {N p q : Type*} [Fintype N] [Fintype p] [Fintype q]
    [DecidableEq N] [DecidableEq p] [DecidableEq q]
    (Wt : Matrix N p ℝ) (Rt : Matrix p q ℝ) (Et : Matrix N N ℝ) (dn : ℝ)
    [Invertible (Wtᵀ * Wt)] [Invertible (clsConstraintGram Wt Rt)] :
    let Pstar := glsRestrProj Wt Rt
    let M := annihilatorMatrix Wt
    frobNormSq (-(M * Et * Pstar) - Pstar * Et * M - Pstar * Et * Pstar + dn • (M * Et * M)) ≤
      4 * (spectralNorm Et) ^ 2 * (3 * (Fintype.card q : ℝ) + dn ^ 2 * M.trace) := by
  intro Pstar M
  have hproj_norm : ∀ P : Matrix N N ℝ, Pᵀ = P → P * P = P → spectralNorm P ≤ 1 := by
    intro P hPT hPI
    refine spectralNorm_le_of_mulVec_le zero_le_one fun v => ?_
    rw [one_mul]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hPv : ‖(Matrix.toEuclideanLin P) v‖ ^ 2 =
        dotProduct v.ofLp ((Matrix.toEuclideanLin P) v).ofLp := by
      rw [euclidean_norm_sq]
      have h1 : dotProduct ((Matrix.toEuclideanLin P) v).ofLp
          ((Matrix.toEuclideanLin P) v).ofLp =
          dotProduct v.ofLp ((Matrix.toEuclideanLin (Pᵀ * P)) v).ofLp := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          dotProduct_mulVec_self_eq P v.ofLp
      rw [hPT, hPI] at h1
      simpa [dotProduct, sq] using h1
    have hcs := abs_dotProduct_le_euclidean_norm_mul v ((Matrix.toEuclideanLin P) v)
    have hle : ‖(Matrix.toEuclideanLin P) v‖ ^ 2 ≤ ‖v‖ * ‖(Matrix.toEuclideanLin P) v‖ := by
      rw [hPv]; exact (le_abs_self _).trans hcs
    by_cases h0 : ‖(Matrix.toEuclideanLin P) v‖ = 0
    · rw [h0, zero_pow two_ne_zero]; exact sq_nonneg ‖v‖
    · have hpos : 0 < ‖(Matrix.toEuclideanLin P) v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hPnorm : spectralNorm Pstar ≤ 1 :=
    hproj_norm Pstar (glsRestrProj_transpose Wt Rt) (glsRestrProj_idempotent Wt Rt)
  have hMnorm : spectralNorm M ≤ 1 :=
    hproj_norm M (annihilatorMatrix_transpose Wt) (annihilatorMatrix_idempotent Wt)
  have hPfrob : frobNormSq Pstar = (Fintype.card q : ℝ) := by
    rw [frobNormSq_eq_trace_sq_of_symm (glsRestrProj_transpose Wt Rt),
      glsRestrProj_idempotent Wt Rt, glsRestrProj_trace Wt Rt]
  have hMfrob : frobNormSq M = M.trace := by
    rw [frobNormSq_eq_trace_sq_of_symm (annihilatorMatrix_transpose Wt),
      annihilatorMatrix_idempotent Wt]
  have hMtr_nn : 0 ≤ M.trace := by rw [← hMfrob]; exact frobNormSq_nonneg M
  have h1 : frobNormSq (M * Et * Pstar) ≤ (spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) := by
    calc
      frobNormSq (M * Et * Pstar)
        ≤ (spectralNorm (M * Et)) ^ 2 * frobNormSq Pstar :=
          frobNormSq_mul_le_spectralNorm_sq_mul _ _
      _ ≤ (spectralNorm M * spectralNorm Et) ^ 2 * frobNormSq Pstar :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (spectralNorm_nonneg _) (spectralNorm_mul_le M Et) 2)
            (frobNormSq_nonneg _)
      _ ≤ (1 * spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) := by
          rw [hPfrob]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (spectralNorm_nonneg M) (spectralNorm_nonneg Et))
              (mul_le_mul_of_nonneg_right hMnorm (spectralNorm_nonneg Et)) 2)
            (Nat.cast_nonneg _)
      _ = (spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) := by ring
  have h2 : frobNormSq (Pstar * Et * M) ≤ (spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) := by
    calc
      frobNormSq (Pstar * Et * M)
        ≤ frobNormSq (Pstar * Et) * (spectralNorm M) ^ 2 :=
          frobNormSq_mul_le_mul_spectralNorm_sq _ _
      _ ≤ (frobNormSq Pstar * (spectralNorm Et) ^ 2) * 1 ^ 2 := by
          have hPE := frobNormSq_mul_le_mul_spectralNorm_sq Pstar Et
          have hMsq : (spectralNorm M) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (spectralNorm_nonneg M) hMnorm 2
          exact mul_le_mul hPE hMsq (sq_nonneg _)
            (mul_nonneg (frobNormSq_nonneg Pstar) (sq_nonneg _))
      _ = (spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) := by rw [hPfrob]; ring
  have h3 : frobNormSq (Pstar * Et * Pstar) ≤ (spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) := by
    calc
      frobNormSq (Pstar * Et * Pstar)
        ≤ (spectralNorm (Pstar * Et)) ^ 2 * frobNormSq Pstar :=
          frobNormSq_mul_le_spectralNorm_sq_mul _ _
      _ ≤ (1 * spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) := by
          rw [hPfrob]
          have hPE : spectralNorm (Pstar * Et) ≤ 1 * spectralNorm Et :=
            (spectralNorm_mul_le Pstar Et).trans
              (mul_le_mul_of_nonneg_right hPnorm (spectralNorm_nonneg Et))
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (spectralNorm_nonneg _) hPE 2) (Nat.cast_nonneg _)
      _ = (spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) := by ring
  have h4 : frobNormSq (dn • (M * Et * M)) ≤ dn ^ 2 * ((spectralNorm Et) ^ 2 * M.trace) := by
    have hsmul : frobNormSq (dn • (M * Et * M)) = dn ^ 2 * frobNormSq (M * Et * M) := by
      unfold frobNormSq
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hsmul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg dn)
    calc
      frobNormSq (M * Et * M)
        ≤ (spectralNorm (M * Et)) ^ 2 * frobNormSq M :=
          frobNormSq_mul_le_spectralNorm_sq_mul _ _
      _ ≤ (1 * spectralNorm Et) ^ 2 * M.trace := by
          rw [hMfrob]
          have hME : spectralNorm (M * Et) ≤ 1 * spectralNorm Et :=
            (spectralNorm_mul_le M Et).trans
              (mul_le_mul_of_nonneg_right hMnorm (spectralNorm_nonneg Et))
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (spectralNorm_nonneg _) hME 2) hMtr_nn
      _ = (spectralNorm Et) ^ 2 * M.trace := by ring
  have hquad : ∀ X₁ X₂ X₃ X₄ : Matrix N N ℝ,
      frobNormSq (-X₁ - X₂ - X₃ + X₄) ≤
        4 * (frobNormSq X₁ + frobNormSq X₂ + frobNormSq X₃ + frobNormSq X₄) := by
    intro X₁ X₂ X₃ X₄
    unfold frobNormSq
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h4sq : ∀ a b c d : ℝ, (-a - b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      intro a b c d
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a + d),
        sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (c + d)]
    exact h4sq _ _ _ _
  calc
    frobNormSq (-(M * Et * Pstar) - Pstar * Et * M - Pstar * Et * Pstar + dn • (M * Et * M))
      ≤ 4 * (frobNormSq (M * Et * Pstar) + frobNormSq (Pstar * Et * M) +
          frobNormSq (Pstar * Et * Pstar) + frobNormSq (dn • (M * Et * M))) :=
        hquad _ _ _ _
    _ ≤ 4 * ((spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) +
          (spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) +
          (spectralNorm Et) ^ 2 * (Fintype.card q : ℝ) +
          dn ^ 2 * ((spectralNorm Et) ^ 2 * M.trace)) := by
        gcongr
    _ = 4 * (spectralNorm Et) ^ 2 * (3 * (Fintype.card q : ℝ) + dn ^ 2 * M.trace) := by ring

end UniformDerivativeBounds

/-! ### Probabilistic Convergence Helpers & Discharging Steps 2–3 of Theorem 4.2 -/

section Theorem42Steps23

/-- Sum of two real sequences converging in probability converges in probability to the sum. -/
lemma tendstoInMeasure_add_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => a))
    (hY : TendstoInMeasure μ Y atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => X n ω + Y n ω) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  have h1 := hX (ε / 2) (half_pos hε)
  have h2 := hY (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ => zero_le _) (fun n => ?_)
  have hsub : {ω | ε ≤ dist (X n ω + Y n ω) (a + b)} ⊆
      {ω | ε / 2 ≤ dist (X n ω) a} ∪ {ω | ε / 2 ≤ dist (Y n ω) b} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot
    have htri : dist (X n ω + Y n ω) (a + b) ≤ dist (X n ω) a + dist (Y n ω) b := by
      simp only [Real.dist_eq]
      have heq : X n ω + Y n ω - (a + b) = (X n ω - a) + (Y n ω - b) := by ring
      rw [heq]; exact abs_add_le _ _
    have hge : ε ≤ dist (X n ω + Y n ω) (a + b) := hω
    linarith [hnot.1, hnot.2]
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Constant scalar multiple of an `o_p(1)` sequence is `o_p(1)`. -/
lemma tendstoInMeasure_const_mul_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (c : ℝ)
    (hX : TendstoInMeasure μ X atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ (fun n ω => c * X n ω) atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    have hempty : ∀ n, {ω : Ω | ε ≤ dist ((0 : ℝ) * X n ω) 0} = ∅ := fun n => by
      ext ω; simp [not_le.mpr hε]
    simp only [hempty, measure_empty, tendsto_const_nhds]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have h1 := hX (ε / |c|) (div_pos hε hc_pos)
    refine h1.congr fun n => ?_
    congr 1; ext ω
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_mul, div_le_iff₀' hc_pos]

/-- Product of `O_p(1)` and `o_p(1)` converges in probability to `0`. -/
lemma tendstoInMeasure_mul_zero_of_bounded_in_prob
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ}
    (hX : ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, μ {ω | M < |X n ω|} ≤ δ)
    (hY : TendstoInMeasure μ Y atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ (fun n ω => X n ω * Y n ω) atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rw [← Filter.eventually_atTop]
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨M, hM, hX_ev⟩ := hX (δ / 2) hδ2
  have hY_ev := eventually_le_of_tendsto_zero_ennreal
    ((tendstoInMeasure_iff_dist).mp hY (ε / M) (div_pos hε hM)) hδ2
  filter_upwards [hX_ev, hY_ev] with n hXn hYn
  have hsub : {ω | ε ≤ dist (X n ω * Y n ω) 0} ⊆
      {ω | M < |X n ω|} ∪ {ω | ε / M ≤ dist (Y n ω) 0} := by
    intro ω hω
    by_cases h1 : M < |X n ω|
    · left; exact h1
    · right
      have hXle : |X n ω| ≤ M := le_of_not_gt h1
      have hge : ε ≤ |X n ω| * |Y n ω| := by simpa [Real.dist_eq, abs_mul] using hω
      have hle : |X n ω| * |Y n ω| ≤ M * |Y n ω| :=
        mul_le_mul_of_nonneg_right hXle (abs_nonneg _)
      have hYge : ε / M ≤ |Y n ω| := (div_le_iff₀ hM).mpr (by linarith)
      simpa [Real.dist_eq] using hYge
  calc
    μ {ω | ε ≤ dist (X n ω * Y n ω) 0}
      ≤ μ ({ω | M < |X n ω|} ∪ {ω | ε / M ≤ dist (Y n ω) 0}) := measure_mono hsub
    _ ≤ μ {ω | M < |X n ω|} + μ {ω | ε / M ≤ dist (Y n ω) 0} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hXn hYn
    _ = δ := ENNReal.add_halves δ

/-- Finite sum of sequences converging to `0` in probability converges to `0` in probability. -/
lemma tendstoInMeasure_finset_sum_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset ι) {f : ι → ℕ → Ω → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure μ (f i) atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun _ => (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hempty : ∀ n : ℕ, {ω : Ω | ε ≤ dist (∑ i ∈ (∅ : Finset ι), f i n ω) 0} = ∅ := fun n => by
      ext ω; simp [not_le.mpr hε]
    simp only [hempty, measure_empty, tendsto_const_nhds]
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := tendstoInMeasure_add_real h1 h2
    simp only [add_zero] at hadd
    simpa only [Finset.sum_insert ha] using hadd

/-- Comparison principle: if `|X n ω| ≤ Y n ω` on `E n` with `μ (E n)ᶜ → 0` and `Y →ᵖ 0`,
then `X →ᵖ 0`. -/
lemma tendstoInMeasure_zero_of_abs_le_on_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    (hE : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, ∀ ω ∈ E n, |X n ω| ≤ Y n ω)
    (hY : TendstoInMeasure μ Y atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ X atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rw [← Filter.eventually_atTop]
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  have hE_ev := eventually_le_of_tendsto_zero_ennreal hE hδ2
  have hY_ev := eventually_le_of_tendsto_zero_ennreal
    ((tendstoInMeasure_iff_dist).mp hY ε hε) hδ2
  filter_upwards [hE_ev, hY_ev, hle] with n hEn hYn hlen
  have hsub : {ω | ε ≤ dist (X n ω) 0} ⊆ (E n)ᶜ ∪ {ω | ε ≤ dist (Y n ω) 0} := by
    intro ω hω
    by_cases h1 : ω ∈ E n
    · right
      have hx : ε ≤ |X n ω| := by simpa [Real.dist_eq] using hω
      have hy : ε ≤ Y n ω := hx.trans (hlen ω h1)
      have hyabs : ε ≤ |Y n ω| := hy.trans (le_abs_self _)
      simpa [Real.dist_eq] using hyabs
    · left; exact h1
  calc
    μ {ω | ε ≤ dist (X n ω) 0}
      ≤ μ ((E n)ᶜ ∪ {ω | ε ≤ dist (Y n ω) 0}) := measure_mono hsub
    _ ≤ μ (E n)ᶜ + μ {ω | ε ≤ dist (Y n ω) 0} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hEn hYn
    _ = δ := ENNReal.add_halves δ

/-- **Discharging `hDhat_conv` (Theorem 4.2, Step 2, line 1321)**:
if `D_n(Σ) →ᵖ 1`, `|D_n(Σ̂) - D_n(Σ)| ≤ (M² / m_n) ‖Δ_n‖₂ ‖ε_n‖₂²` on `E_n` (from 1D MVT
`abs_sub_le_of_hasDerivAt_bound` + `hasDerivAt_glsMatBInv`), `‖Δ_n‖₂ →ᵖ 0`, and
`m_n⁻¹ ‖ε_n‖₂² = O_p(1)`, then `D_n(Σ̂) →ᵖ 1`. -/
theorem glsDenominator_feas_tendstoInMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Dhat D normDelta epsNormSq : ℕ → Ω → ℝ} {mR : ℕ → ℝ} {E : ℕ → Set Ω} {M : ℝ}
    (hE : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hD_one : TendstoInMeasure μ D atTop (fun _ => (1 : ℝ)))
    (hMVT : ∀ᶠ n in atTop, ∀ ω ∈ E n,
      |Dhat n ω - D n ω| ≤ M ^ 2 * (epsNormSq n ω / mR n) * normDelta n ω)
    (heps_Op1 : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, μ {ω | K < |M ^ 2 * (epsNormSq n ω / mR n)|} ≤ δ)
    (hDelta_zero : TendstoInMeasure μ normDelta atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ Dhat atTop (fun _ => (1 : ℝ)) := by
  have hdiff : TendstoInMeasure μ (fun n ω => Dhat n ω - D n ω) atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_zero_of_abs_le_on_event hE hMVT
      (tendstoInMeasure_mul_zero_of_bounded_in_prob heps_Op1 hDelta_zero)
  have hadd := tendstoInMeasure_add_real hdiff hD_one
  simpa using hadd

/-- **Discharging `hTaylor` (Theorem 4.2, Step 2, lines 1307–1320)**:
combines the 1D Lagrange quadratic remainder, score-bias convergence `∂_ℓ Q(Σ) + b_{n,ℓ} →ᵖ 0`,
and the asymptotically linear expansion `(eq:omegaAL)` to prove
`√q_n Q(Σ̂) - q_n⁻¹/² (ε*ᵀ P*_{feas} ε* - tr(P*_{feas})) →ᵖ 0`. -/
theorem glsQ_taylor_expansion_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ}
    (qR : ℕ → ℝ)
    (Qhat Q : ℕ → Ω → ℝ)
    (dQ b : ℕ → Ω → VechIdx T → ℝ)
    (thetaDiff : ℕ → Ω → VechIdx T → ℝ)
    (quadH : ℕ → Ω → VechIdx T → ℝ)
    (quadPstar quadPfeas : ℕ → Ω → ℝ)
    (normDelta epsNormSq : ℕ → Ω → ℝ)
    (E : ℕ → Set Ω) {C₂ Cb Cqn : ℝ} (hCb : 0 ≤ Cb)
    (hE : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hq_pos : ∀ᶠ n : ℕ in atTop, 0 < qR n)
    (hq_atTop : Tendsto qR atTop atTop)
    (hqn_le : ∀ᶠ n : ℕ in atTop, qR n / (n : ℝ) ≤ Cqn)
    (hQ_eq : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ E n,
      Real.sqrt (qR n) * Q n ω = quadPstar n ω / Real.sqrt (qR n))
    (hPfeas_eq : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ E n,
      quadPfeas n ω = quadPstar n ω - (qR n / (n : ℝ)) * ∑ ℓ : VechIdx T, b n ω ℓ * quadH n ω ℓ)
    (hb_bound : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ E n, ∀ ℓ : VechIdx T, |b n ω ℓ| ≤ Cb)
    (hRem : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ E n,
      |Qhat n ω - Q n ω - ∑ ℓ : VechIdx T, dQ n ω ℓ * thetaDiff n ω ℓ| ≤
        (C₂ / (2 * qR n)) * (normDelta n ω) ^ 2 * epsNormSq n ω)
    (hDeltaSq_Op1 : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, μ {ω | K < |(n : ℝ) * (normDelta n ω) ^ 2|} ≤ δ)
    (heps_Op1 : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, μ {ω | K < |epsNormSq n ω / (n : ℝ)|} ≤ δ)
    (htheta_Op1 : ∀ ℓ : VechIdx T, ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, μ {ω | K < |Real.sqrt (qR n) * thetaDiff n ω ℓ|} ≤ δ)
    (hdQ_conv : ∀ ℓ : VechIdx T,
      TendstoInMeasure μ (fun n ω => dQ n ω ℓ + b n ω ℓ) atTop (fun _ => (0 : ℝ)))
    (hAL : ∀ ℓ : VechIdx T,
      TendstoInMeasure μ
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * thetaDiff n ω ℓ - quadH n ω ℓ / Real.sqrt (n : ℝ))
        atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ
      (fun n ω => Real.sqrt (qR n) * Qhat n ω - quadPfeas n ω / Real.sqrt (qR n))
      atTop (fun _ => (0 : ℝ)) := by
  have hinv_sqrt_q : TendstoInMeasure μ (fun (n : ℕ) (_ : Ω) => (C₂ / 2) / Real.sqrt (qR n))
      atTop (fun _ => (0 : ℝ)) := by
    have hsqrt_top : Tendsto (fun n => Real.sqrt (qR n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hq_atTop
    have h0 : Tendsto (fun n => (C₂ / 2) / Real.sqrt (qR n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, |(C₂ / 2) / Real.sqrt (qR n)| < ε := by
      have h0_abs : Tendsto (fun n => |(C₂ / 2) / Real.sqrt (qR n)|) atTop (𝓝 0) := by
        simpa [abs_zero] using h0.abs
      exact (tendsto_order.mp h0_abs).2 ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hempty : {ω : Ω | ε ≤ dist ((C₂ / 2) / Real.sqrt (qR n)) 0} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le, Real.dist_eq,
        sub_zero]
      exact hn
    rw [hempty, measure_empty]
  have hprod_Op1 : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop,
        μ {ω | K < |((n : ℝ) * (normDelta n ω) ^ 2) * (epsNormSq n ω / (n : ℝ))|} ≤ δ := by
    intro δ hδ
    have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
    obtain ⟨K₁, hK₁, h1⟩ := hDeltaSq_Op1 (δ / 2) hδ2
    obtain ⟨K₂, hK₂, h2⟩ := heps_Op1 (δ / 2) hδ2
    refine ⟨K₁ * K₂, mul_pos hK₁ hK₂, ?_⟩
    filter_upwards [h1, h2] with n hn1 hn2
    have hsub : {ω | K₁ * K₂ < |((n : ℝ) * (normDelta n ω) ^ 2) * (epsNormSq n ω / (n : ℝ))|} ⊆
        {ω | K₁ < |(n : ℝ) * (normDelta n ω) ^ 2|} ∪ {ω | K₂ < |epsNormSq n ω / (n : ℝ)|} := by
      intro ω hω
      by_cases ha : K₁ < |(n : ℝ) * (normDelta n ω) ^ 2|
      · left; exact ha
      · right
        by_contra hb
        have hle1 : |(n : ℝ) * (normDelta n ω) ^ 2| ≤ K₁ := le_of_not_gt ha
        have hle2 : |epsNormSq n ω / (n : ℝ)| ≤ K₂ := le_of_not_gt hb
        have hmul := mul_le_mul hle1 hle2 (abs_nonneg _) hK₁.le
        rw [← abs_mul] at hmul
        exact not_lt.mpr hmul hω
    calc
      μ _ ≤ μ ({ω | K₁ < |(n : ℝ) * (normDelta n ω) ^ 2|} ∪
          {ω | K₂ < |epsNormSq n ω / (n : ℝ)|}) := measure_mono hsub
      _ ≤ μ {ω | K₁ < |(n : ℝ) * (normDelta n ω) ^ 2|} +
          μ {ω | K₂ < |epsNormSq n ω / (n : ℝ)|} := measure_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hn1 hn2
      _ = δ := ENNReal.add_halves δ
  have hRem_zero : TendstoInMeasure μ
      (fun n ω => Real.sqrt (qR n) *
        (Qhat n ω - Q n ω - ∑ ℓ : VechIdx T, dQ n ω ℓ * thetaDiff n ω ℓ))
      atTop (fun _ => (0 : ℝ)) := by
    have hbound_zero := tendstoInMeasure_mul_zero_of_bounded_in_prob hprod_Op1 hinv_sqrt_q
    refine tendstoInMeasure_zero_of_abs_le_on_event hE ?_ hbound_zero
    filter_upwards [hRem, hq_pos, eventually_gt_atTop 0] with n hRn hqn hn0 ω hωE
    have hsq_pos : 0 < Real.sqrt (qR n) := Real.sqrt_pos.mpr hqn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [abs_mul, abs_of_pos hsq_pos]
    calc
      Real.sqrt (qR n) * |Qhat n ω - Q n ω - ∑ ℓ : VechIdx T, dQ n ω ℓ * thetaDiff n ω ℓ|
        ≤ Real.sqrt (qR n) * ((C₂ / (2 * qR n)) * (normDelta n ω) ^ 2 * epsNormSq n ω) :=
          mul_le_mul_of_nonneg_left (hRn ω hωE) hsq_pos.le
      _ = ((n : ℝ) * (normDelta n ω) ^ 2) * (epsNormSq n ω / (n : ℝ)) *
          ((C₂ / 2) / Real.sqrt (qR n)) := by
          set s := Real.sqrt (qR n)
          have hsq : s ^ 2 = qR n := Real.sq_sqrt hqn.le
          field_simp [hsq_pos.ne', hnR]
          rw [hsq]; ring
  have hLin1_zero : TendstoInMeasure μ
      (fun n ω => ∑ ℓ : VechIdx T, (Real.sqrt (qR n) * thetaDiff n ω ℓ) * (dQ n ω ℓ + b n ω ℓ))
      atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_finset_sum_zero Finset.univ fun ℓ _ =>
      tendstoInMeasure_mul_zero_of_bounded_in_prob (htheta_Op1 ℓ) (hdQ_conv ℓ)
  have hLin2_zero : TendstoInMeasure μ
      (fun n ω => ∑ ℓ : VechIdx T,
        -(Real.sqrt (qR n / (n : ℝ)) * b n ω ℓ) *
          (Real.sqrt (n : ℝ) * thetaDiff n ω ℓ - quadH n ω ℓ / Real.sqrt (n : ℝ)))
      atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_finset_sum_zero Finset.univ fun ℓ _ => ?_
    have hcoeff_Op1 : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℝ, 0 < K ∧
        ∀ᶠ n : ℕ in atTop, μ {ω | K < |-(Real.sqrt (qR n / (n : ℝ)) * b n ω ℓ)|} ≤ δ := by
      intro δ hδ
      refine ⟨Real.sqrt Cqn * Cb + 1, by positivity, ?_⟩
      have hE_ev := eventually_le_of_tendsto_zero_ennreal hE hδ
      filter_upwards [hE_ev, hqn_le, hb_bound] with n hEn hqnn hbn
      refine (measure_mono fun ω hω => ?_).trans hEn
      intro hωE
      have habs : |-(Real.sqrt (qR n / (n : ℝ)) * b n ω ℓ)| ≤ Real.sqrt Cqn * Cb := by
        rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul (Real.sqrt_le_sqrt hqnn) (hbn ω hωE ℓ) (abs_nonneg _)
          (Real.sqrt_nonneg _)
      have hgt : Real.sqrt Cqn * Cb + 1 < |-(Real.sqrt (qR n / (n : ℝ)) * b n ω ℓ)| := hω
      linarith
    exact tendstoInMeasure_mul_zero_of_bounded_in_prob hcoeff_Op1 (hAL ℓ)
  set S : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt (qR n) * (Qhat n ω - Q n ω - ∑ ℓ : VechIdx T, dQ n ω ℓ * thetaDiff n ω ℓ) +
    (∑ ℓ : VechIdx T, (Real.sqrt (qR n) * thetaDiff n ω ℓ) * (dQ n ω ℓ + b n ω ℓ)) +
    (∑ ℓ : VechIdx T, -(Real.sqrt (qR n / (n : ℝ)) * b n ω ℓ) *
      (Real.sqrt (n : ℝ) * thetaDiff n ω ℓ - quadH n ω ℓ / Real.sqrt (n : ℝ)))
  have hsum_zero : TendstoInMeasure μ S atTop (fun _ => (0 : ℝ)) := by
    have h12 := tendstoInMeasure_add_real hRem_zero hLin1_zero
    have h123 := tendstoInMeasure_add_real h12 hLin2_zero
    simpa only [add_zero] using h123
  have habs_S_zero : TendstoInMeasure μ (fun n ω => |S n ω|) atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist] at hsum_zero ⊢
    intro ε hε
    simpa only [Real.dist_eq, sub_zero, abs_abs] using hsum_zero ε hε
  refine tendstoInMeasure_zero_of_abs_le_on_event hE ?_ habs_S_zero
  filter_upwards [hQ_eq, hPfeas_eq, hq_pos, eventually_gt_atTop 0] with n hQn hPn hqn hn0 ω hωE
  have hsq_q : 0 < Real.sqrt (qR n) := Real.sqrt_pos.mpr hqn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hsq_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_div : Real.sqrt (qR n / (n : ℝ)) = Real.sqrt (qR n) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div hqn.le (n : ℝ)
  have halg : Real.sqrt (qR n) * Qhat n ω - quadPfeas n ω / Real.sqrt (qR n) = S n ω := by
    dsimp only [S]
    rw [hPn ω hωE, sub_div, ← hQn ω hωE, hsqrt_div]
    have hsum1 :
        Real.sqrt (qR n) * (∑ ℓ : VechIdx T, dQ n ω ℓ * thetaDiff n ω ℓ) =
        ∑ ℓ : VechIdx T, Real.sqrt (qR n) * thetaDiff n ω ℓ * dQ n ω ℓ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
    have hsum2 :
        ((qR n / (n : ℝ)) * ∑ ℓ : VechIdx T, b n ω ℓ * quadH n ω ℓ) / Real.sqrt (qR n) =
        ∑ ℓ : VechIdx T, (Real.sqrt (qR n) / Real.sqrt (n : ℝ)) * b n ω ℓ *
          (quadH n ω ℓ / Real.sqrt (n : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      set sq := Real.sqrt (qR n)
      set sn := Real.sqrt (n : ℝ)
      have hsq_eq : sq ^ 2 = qR n := Real.sq_sqrt hqn.le
      have hsn_eq : sn ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp [hsq_q.ne', hsq_n.ne', hn_pos.ne']
      rw [hsq_eq, hsn_eq]; ring
    have hsum3 :
        (∑ ℓ : VechIdx T, (Real.sqrt (qR n) * thetaDiff n ω ℓ) * (dQ n ω ℓ + b n ω ℓ)) +
        (∑ ℓ : VechIdx T, -((Real.sqrt (qR n) / Real.sqrt (n : ℝ)) * b n ω ℓ) *
          (Real.sqrt (n : ℝ) * thetaDiff n ω ℓ - quadH n ω ℓ / Real.sqrt (n : ℝ))) =
        (∑ ℓ : VechIdx T, Real.sqrt (qR n) * thetaDiff n ω ℓ * dQ n ω ℓ) +
        (∑ ℓ : VechIdx T, (Real.sqrt (qR n) / Real.sqrt (n : ℝ)) * b n ω ℓ *
          (quadH n ω ℓ / Real.sqrt (n : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      field_simp [hsq_n.ne']
      ring
    rw [mul_sub, mul_sub, hsum1, hsum2]
    linarith
  rw [halg]

/-- **Discharging `hP_conv` under the weakened condition `‖Ĥ_{n,ℓ} - H_{n,ℓ}‖₂ →ᵖ 0`
(improved Theorem 4.2 Step 3)**:
proves `q_n⁻¹/² ‖P̂*_{feas} - P*_{feas}‖_F →ᵖ 0` from:
1. `q_n⁻¹/² ‖P̂* - P*‖_F →ᵖ 0` (from `‖P̂* - P*‖₂ = O_p(n⁻¹/²)`),
2. `√(q_n / n) · |b̂_{n,ℓ} - b_{n,ℓ}| →ᵖ 0` (from `|(q_n/n)(b̂ - b)| = O_p(n⁻¹/²)`),
3. `‖Ĥ_{n,ℓ} - H_{n,ℓ}‖₂ →ᵖ 0` (only `o_p(1)`, no `n⁻¹/²` rate needed!),
together with `q_n / n ≤ C_qn`, `|b̂_{n,ℓ}| ≤ C_b`, and `‖H_{n,ℓ}‖₂ ≤ C_H` on `E_n`. -/
theorem glsPStarFeas_frob_consistent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ}
    (qR : ℕ → ℝ)
    (Phat Pstar : (n : ℕ) → Ω → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (bhat b : ℕ → Ω → VechIdx T → ℝ)
    (Hhat H : (n : ℕ) → Ω → VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (E : ℕ → Set Ω) {Cb CH Cqn : ℝ} (hCb : 0 ≤ Cb)
    (hE : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hq_pos : ∀ᶠ n : ℕ in atTop, 0 < qR n)
    (hqn_le : ∀ᶠ n : ℕ in atTop, qR n / (n : ℝ) ≤ Cqn)
    (hbhat_bound : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ E n, ∀ ℓ, |bhat n ω ℓ| ≤ Cb)
    (hH_bound : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ E n, ∀ ℓ, spectralNorm (H n ω ℓ) ≤ CH)
    (hPstar_conv : TendstoInMeasure μ
      (fun n ω => Real.sqrt (frobNormSq (Phat n ω - Pstar n ω)) / Real.sqrt (qR n))
      atTop (fun _ => (0 : ℝ)))
    (hb_conv : ∀ ℓ : VechIdx T, TendstoInMeasure μ
      (fun n ω => Real.sqrt (qR n / (n : ℝ)) * |bhat n ω ℓ - b n ω ℓ|)
      atTop (fun _ => (0 : ℝ)))
    (hH_conv : ∀ ℓ : VechIdx T, TendstoInMeasure μ
      (fun n ω => spectralNorm (Hhat n ω ℓ - H n ω ℓ))
      atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ
      (fun n ω =>
        Real.sqrt (frobNormSq
          (glsPStarFeas (Phat n ω) (bhat n ω) (Hhat n ω) (qR n) (n : ℝ) -
           glsPStarFeas (Pstar n ω) (b n ω) (H n ω) (qR n) (n : ℝ))) / Real.sqrt (qR n))
      atTop (fun _ => (0 : ℝ)) := by
  let U : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt (frobNormSq (Phat n ω - Pstar n ω)) / Real.sqrt (qR n) +
    ∑ ℓ : VechIdx T,
      (Real.sqrt (T : ℝ) * CH * (Real.sqrt (qR n / (n : ℝ)) * |bhat n ω ℓ - b n ω ℓ|) +
       Real.sqrt Cqn * Real.sqrt (T : ℝ) * Cb * spectralNorm (Hhat n ω ℓ - H n ω ℓ))
  have hU_zero : TendstoInMeasure μ U atTop (fun _ => (0 : ℝ)) := by
    have hsum : TendstoInMeasure μ
        (fun n ω => ∑ ℓ : VechIdx T,
          (Real.sqrt (T : ℝ) * CH * (Real.sqrt (qR n / (n : ℝ)) * |bhat n ω ℓ - b n ω ℓ|) +
           Real.sqrt Cqn * Real.sqrt (T : ℝ) * Cb * spectralNorm (Hhat n ω ℓ - H n ω ℓ)))
        atTop (fun _ => (0 : ℝ)) := by
      refine tendstoInMeasure_finset_sum_zero Finset.univ fun ℓ _ => ?_
      have h1 := tendstoInMeasure_const_mul_zero (Real.sqrt (T : ℝ) * CH) (hb_conv ℓ)
      have h2 := tendstoInMeasure_const_mul_zero (Real.sqrt Cqn * Real.sqrt (T : ℝ) * Cb)
        (hH_conv ℓ)
      simpa only [add_zero] using tendstoInMeasure_add_real h1 h2
    simpa only [U, add_zero] using tendstoInMeasure_add_real hPstar_conv hsum
  refine tendstoInMeasure_zero_of_abs_le_on_event hE ?_ hU_zero
  filter_upwards [hq_pos, eventually_gt_atTop 0, hqn_le, hbhat_bound, hH_bound] with
    n hqn hn0 hqnn hbh hHb ω hωE
  have hsq_q : 0 < Real.sqrt (qR n) := Real.sqrt_pos.mpr hqn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hsq_q.le)]
  let toEuc : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ →
      EuclideanSpace ℝ ((Fin n × Fin T) × (Fin n × Fin T)) :=
    fun M => WithLp.toLp 2 (fun p => M p.1 p.2)
  have hnorm_euc : ∀ M, ‖toEuc M‖ = Real.sqrt (frobNormSq M) := fun M => by
    have hsq : ‖toEuc M‖ ^ 2 = frobNormSq M := by
      rw [euclidean_norm_sq]; unfold frobNormSq; rw [Fintype.sum_prod_type]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hdiff_mat :
      glsPStarFeas (Phat n ω) (bhat n ω) (Hhat n ω) (qR n) (n : ℝ) -
      glsPStarFeas (Pstar n ω) (b n ω) (H n ω) (qR n) (n : ℝ) =
      (Phat n ω - Pstar n ω) -
      (qR n / (n : ℝ)) • ∑ ℓ : VechIdx T,
        ((bhat n ω ℓ - b n ω ℓ) • H n ω ℓ + bhat n ω ℓ • (Hhat n ω ℓ - H n ω ℓ)) := by
    unfold glsPStarFeas
    ext p r
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
      smul_eq_mul]
    have hsum_eq :
        (∑ ℓ : VechIdx T, (bhat n ω ℓ * Hhat n ω ℓ p r - b n ω ℓ * H n ω ℓ p r)) =
        ∑ ℓ : VechIdx T, ((bhat n ω ℓ - b n ω ℓ) * H n ω ℓ p r +
          bhat n ω ℓ * (Hhat n ω ℓ p r - H n ω ℓ p r)) :=
      Finset.sum_congr rfl fun ℓ _ => by ring
    rw [← hsum_eq, Finset.sum_sub_distrib]; ring
  have htri : Real.sqrt (frobNormSq
      (glsPStarFeas (Phat n ω) (bhat n ω) (Hhat n ω) (qR n) (n : ℝ) -
       glsPStarFeas (Pstar n ω) (b n ω) (H n ω) (qR n) (n : ℝ))) ≤
      Real.sqrt (frobNormSq (Phat n ω - Pstar n ω)) +
      (qR n / (n : ℝ)) * ∑ ℓ : VechIdx T,
        (|bhat n ω ℓ - b n ω ℓ| * Real.sqrt (frobNormSq (H n ω ℓ)) +
         |bhat n ω ℓ| * Real.sqrt (frobNormSq (Hhat n ω ℓ - H n ω ℓ))) := by
    rw [← hnorm_euc, hdiff_mat]
    have htoEuc_sub : ∀ A B, toEuc (A - B) = toEuc A - toEuc B := fun A B => by ext p; rfl
    have htoEuc_add : ∀ A B, toEuc (A + B) = toEuc A + toEuc B := fun A B => by ext p; rfl
    have htoEuc_smul : ∀ (c : ℝ) A, toEuc (c • A) = c • toEuc A := fun c A => by ext p; rfl
    have htoEuc_sum : ∀ (f : VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ),
        toEuc (∑ ℓ, f ℓ) = ∑ ℓ, toEuc (f ℓ) := fun f => by
      ext p; simp [toEuc, Matrix.sum_apply]
    rw [htoEuc_sub, htoEuc_smul, htoEuc_sum]
    calc
      ‖toEuc (Phat n ω - Pstar n ω) -
          (qR n / (n : ℝ)) • ∑ ℓ : VechIdx T,
            toEuc ((bhat n ω ℓ - b n ω ℓ) • H n ω ℓ + bhat n ω ℓ • (Hhat n ω ℓ - H n ω ℓ))‖
        ≤ ‖toEuc (Phat n ω - Pstar n ω)‖ +
          ‖(qR n / (n : ℝ)) • ∑ ℓ : VechIdx T,
            toEuc ((bhat n ω ℓ - b n ω ℓ) • H n ω ℓ + bhat n ω ℓ • (Hhat n ω ℓ - H n ω ℓ))‖ :=
          norm_sub_le _ _
      _ ≤ ‖toEuc (Phat n ω - Pstar n ω)‖ +
          (qR n / (n : ℝ)) * ∑ ℓ : VechIdx T,
            ‖toEuc ((bhat n ω ℓ - b n ω ℓ) • H n ω ℓ + bhat n ω ℓ • (Hhat n ω ℓ - H n ω ℓ))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hqn.le hn_pos.le)]
          gcongr
          exact norm_sum_le _ _
      _ ≤ Real.sqrt (frobNormSq (Phat n ω - Pstar n ω)) +
          (qR n / (n : ℝ)) * ∑ ℓ : VechIdx T,
            (|bhat n ω ℓ - b n ω ℓ| * Real.sqrt (frobNormSq (H n ω ℓ)) +
             |bhat n ω ℓ| * Real.sqrt (frobNormSq (Hhat n ω ℓ - H n ω ℓ))) := by
          rw [hnorm_euc]
          gcongr with ℓ
          rw [htoEuc_add, htoEuc_smul, htoEuc_smul]
          calc
            ‖(bhat n ω ℓ - b n ω ℓ) • toEuc (H n ω ℓ) +
                bhat n ω ℓ • toEuc (Hhat n ω ℓ - H n ω ℓ)‖
              ≤ ‖(bhat n ω ℓ - b n ω ℓ) • toEuc (H n ω ℓ)‖ +
                ‖bhat n ω ℓ • toEuc (Hhat n ω ℓ - H n ω ℓ)‖ := norm_add_le _ _
            _ = |bhat n ω ℓ - b n ω ℓ| * Real.sqrt (frobNormSq (H n ω ℓ)) +
                |bhat n ω ℓ| * Real.sqrt (frobNormSq (Hhat n ω ℓ - H n ω ℓ)) := by
                simp only [norm_smul, Real.norm_eq_abs, hnorm_euc]
  have hfrob_spec : ∀ M : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ,
      Real.sqrt (frobNormSq M) ≤ Real.sqrt (n : ℝ) * Real.sqrt (T : ℝ) * spectralNorm M := by
    intro M
    have h1 := frobNormSq_le_card_mul_spectralNorm_sq M
    have hcard : (Fintype.card (Fin n × Fin T) : ℝ) = (n : ℝ) * (T : ℝ) := by
      simp [Fintype.card_prod, Nat.cast_mul]
    rw [hcard] at h1
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq (spectralNorm_nonneg M)] at h2
    exact h2
  have hdiv_le := div_le_div_of_nonneg_right htri hsq_q.le
  rw [add_div] at hdiv_le
  refine hdiv_le.trans ?_
  dsimp only [U]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hH1 : Real.sqrt (frobNormSq (H n ω ℓ)) ≤ Real.sqrt (n : ℝ) * Real.sqrt (T : ℝ) * CH :=
    (hfrob_spec _).trans (mul_le_mul_of_nonneg_left (hHb ω hωE ℓ) (by positivity))
  have hH2 : Real.sqrt (frobNormSq (Hhat n ω ℓ - H n ω ℓ)) ≤
      Real.sqrt (n : ℝ) * Real.sqrt (T : ℝ) * spectralNorm (Hhat n ω ℓ - H n ω ℓ) :=
    hfrob_spec _
  have hcoeff_eq : (qR n / (n : ℝ)) * Real.sqrt (n : ℝ) / Real.sqrt (qR n) =
      Real.sqrt (qR n / (n : ℝ)) := by
    rw [Real.sqrt_div hqn.le (n : ℝ)]
    set sq := Real.sqrt (qR n)
    set sn := Real.sqrt (n : ℝ)
    have hsq_eq : sq ^ 2 = qR n := Real.sq_sqrt hqn.le
    have hsn_eq : sn ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hsn_ne : sn ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hsq_q.ne', hsn_ne, hn_pos.ne']
    rw [hsq_eq, hsn_eq]; ring
  have hHdiff_nn : 0 ≤ spectralNorm (Hhat n ω ℓ - H n ω ℓ) := spectralNorm_nonneg _
  calc
    (qR n / (n : ℝ)) * (|bhat n ω ℓ - b n ω ℓ| * Real.sqrt (frobNormSq (H n ω ℓ)) +
        |bhat n ω ℓ| * Real.sqrt (frobNormSq (Hhat n ω ℓ - H n ω ℓ))) / Real.sqrt (qR n)
      ≤ (qR n / (n : ℝ)) * (|bhat n ω ℓ - b n ω ℓ| * (Real.sqrt (n : ℝ) * Real.sqrt (T : ℝ) * CH) +
          Cb * (Real.sqrt (n : ℝ) * Real.sqrt (T : ℝ) * spectralNorm (Hhat n ω ℓ - H n ω ℓ))) /
          Real.sqrt (qR n) := by
        gcongr
        exact hbh ω hωE ℓ
    _ = Real.sqrt (T : ℝ) * CH *
          (((qR n / (n : ℝ)) * Real.sqrt (n : ℝ) / Real.sqrt (qR n)) * |bhat n ω ℓ - b n ω ℓ|) +
        ((qR n / (n : ℝ)) * Real.sqrt (n : ℝ) / Real.sqrt (qR n)) *
          Real.sqrt (T : ℝ) * Cb * spectralNorm (Hhat n ω ℓ - H n ω ℓ) := by ring
    _ = Real.sqrt (T : ℝ) * CH * (Real.sqrt (qR n / (n : ℝ)) * |bhat n ω ℓ - b n ω ℓ|) +
        Real.sqrt (qR n / (n : ℝ)) * Real.sqrt (T : ℝ) * Cb *
          spectralNorm (Hhat n ω ℓ - H n ω ℓ) := by rw [hcoeff_eq]
    _ ≤ Real.sqrt (T : ℝ) * CH * (Real.sqrt (qR n / (n : ℝ)) * |bhat n ω ℓ - b n ω ℓ|) +
        Real.sqrt Cqn * Real.sqrt (T : ℝ) * Cb * spectralNorm (Hhat n ω ℓ - H n ω ℓ) := by
        gcongr

end Theorem42Steps23

end FixedEffects
