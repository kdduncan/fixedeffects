import FixedEffects.HallHeyde
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of Hall–Heyde (1980, Corollary 3.1) / Dvoretzky (1972, Theorem 2.2)

This module proves `HallHeydeCorollary31 μ` unconditionally from Mathlib `v4.29.0` and
`HansenEconometrics`'s Lévy continuity theorem
(`HansenEconometrics.TendstoInDistribution.of_tendsto_charFun`), discharging the sole external
CLT hypothesis in the formalization.

## Proof Structure (Billingsley 1995, Thm. 35.12 / Dvoretzky 1972, Thm. 2.2)

1. **Elementary real & complex Taylor bounds** via 1D FTC (`intervalIntegral`):
   - `‖e^{ix} - (1 + ix - x²/2)‖ ≤ min(x², |x|³/6)`,
   - `|e^{-u} - (1 - u)| ≤ u²/2` for `u ≥ 0`.
2. **Bounded convergence in measure → `L¹` convergence**:
   nonnegative sequences uniformly bounded a.e. and converging in measure to `0` have integrals
   tending to `0`.
3. **Predictable variance truncation** `I_{n,k} = 1{∑_{j ≤ k} σ²_{n,j} ≤ 2}`:
   preserves the martingale difference property, guarantees `Ṽ_n ≤ 2` and `L̃_n(ε) ≤ 2` a.s.,
   and agrees with the original array on `{V_n ≤ 2}` (whose complement has probability `→ 0`).
4. **Telescoping on `Z_{n,m} = exp(i t S̃_{n,m} + (t²/2) Ṽ_{n,m})`**:
   yields `E[exp(i t S_n)] → exp(-t²/2)` for every `t ∈ ℝ`, and
   `HansenEconometrics.TendstoInDistribution.of_tendsto_charFun` concludes `∑_k ξ_{n,k} ⇒ N(0, 1)`.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology BigOperators ENNReal

namespace FixedEffects

/-! ### 1. Elementary Real & Complex Taylor Bounds -/

section TaylorBounds

private lemma hasDerivAt_exp_mul_I (u : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((u : ℂ) * Complex.I)) u := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) u :=
    h1.mul_const Complex.I
  simpa [mul_comm] using h2.cexp

private lemma norm_exp_I_mul_sub_one_le_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ x := by
  have hftc : (∫ u in (0 : ℝ)..x, Complex.I * Complex.exp ((u : ℂ) * Complex.I)) =
      Complex.exp ((x : ℂ) * Complex.I) - 1 := by
    have hcont : Continuous (fun u : ℝ => Complex.I * Complex.exp ((u : ℂ) * Complex.I)) := by
      fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_exp_mul_I u) (hcont.intervalIntegrable 0 x)
    simpa using this
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := (0 : ℝ)) (b := x) (f := fun u : ℝ => Complex.I * Complex.exp ((u : ℂ) * Complex.I))
    (fun u _ => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I])
  simpa [abs_of_nonneg hx] using hle

/-- First-order complex exponential bound: `‖e^{ix} - 1‖ ≤ |x|`. -/
lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact norm_exp_I_mul_sub_one_le_nonneg hx
  · push Not at hx
    have hneg : 0 ≤ -x := by linarith
    have hconj : starRingEnd ℂ (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - 1) =
        Complex.exp ((x : ℂ) * Complex.I) - 1 := by
      simp [← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    rw [← hconj, Complex.norm_conj, abs_of_neg hx]
    exact norm_exp_I_mul_sub_one_le_nonneg hneg

private lemma norm_exp_I_mul_sub_one_sub_le_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 / 2 := by
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I)
        (Complex.I * (Complex.exp ((u : ℂ) * Complex.I) - 1)) u := by
    intro u
    have h1 := (hasDerivAt_exp_mul_I u).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) u :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    convert h1.sub h2 using 1
    ring
  have hcont : Continuous (fun u : ℝ => Complex.I * (Complex.exp ((u : ℂ) * Complex.I) - 1)) := by
    fun_prop
  have hftc : (∫ u in (0 : ℝ)..x, Complex.I * (Complex.exp ((u : ℂ) * Complex.I) - 1)) =
      Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
      (hcont.intervalIntegrable 0 x)
    simpa using this
  rw [← hftc]
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) x,
      ‖Complex.I * (Complex.exp ((u : ℂ) * Complex.I) - 1)‖ ≤ u := fun u hu => by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_exp_I_mul_sub_one_le_nonneg hu.1.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le hx (ae_of_all _ hbound)
    (continuous_id.intervalIntegrable (μ := volume) 0 x)
  have heval : ∫ u in (0 : ℝ)..x, u = x ^ 2 / 2 := by
    simp [integral_id]
  linarith

/-- Second-order complex exponential bound: `‖e^{ix} - 1 - ix‖ ≤ x² / 2`. -/
lemma norm_exp_I_mul_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 / 2 := by
  by_cases hx : 0 ≤ x
  · exact norm_exp_I_mul_sub_one_sub_le_nonneg hx
  · push Not at hx
    have hneg : 0 ≤ -x := by linarith
    have hconj : starRingEnd ℂ
        (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - 1 - ((-x : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I := by
      simp only [map_sub, map_one, map_mul, ← Complex.exp_conj, Complex.ofReal_neg,
        map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg]
    rw [← hconj, Complex.norm_conj]
    simpa [neg_sq] using norm_exp_I_mul_sub_one_sub_le_nonneg hneg

/-- Quadratic remainder bound for `e^{ix}`: `‖e^{ix} - (1 + ix - x²/2)‖ ≤ x²`. -/
lemma norm_exp_I_mul_sub_quad_le_sq (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
      (1 + (x : ℂ) * Complex.I - ((x : ℂ) ^ 2 / 2))‖ ≤ x ^ 2 := by
  have hsplit : Complex.exp ((x : ℂ) * Complex.I) -
      (1 + (x : ℂ) * Complex.I - ((x : ℂ) ^ 2 / 2)) =
      (Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I) + ((x : ℂ) ^ 2 / 2) := by
    ring
  rw [hsplit]
  have hnorm_sq : ‖((x : ℂ) ^ 2 / 2)‖ = x ^ 2 / 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_ofNat]
  calc
    ‖(Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I) + ((x : ℂ) ^ 2 / 2)‖
      ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ + ‖((x : ℂ) ^ 2 / 2)‖ :=
        norm_add_le _ _
    _ ≤ x ^ 2 / 2 + x ^ 2 / 2 := by rw [hnorm_sq]; linarith [norm_exp_I_mul_sub_one_sub_le x]
    _ = x ^ 2 := by ring

private lemma norm_exp_I_mul_sub_quad_le_cube_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
      (1 + (x : ℂ) * Complex.I - ((x : ℂ) ^ 2 / 2))‖ ≤ x ^ 3 / 6 := by
  have hderiv : ∀ u : ℝ,
      HasDerivAt
        (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) -
          (1 + (s : ℂ) * Complex.I - ((s : ℂ) ^ 2 / 2)))
        (Complex.I * (Complex.exp ((u : ℂ) * Complex.I) - 1 - (u : ℂ) * Complex.I)) u := by
    intro u
    have h1 := hasDerivAt_exp_mul_I u
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) u :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 / 2) ((2 * (u : ℂ) ^ 1 * 1) / 2) u :=
      (Complex.ofRealCLM.hasDerivAt.pow 2).div_const 2
    have hsub := h1.sub ((h2.const_add 1).sub h3)
    convert hsub using 1
    ring_nf
    simp [Complex.I_sq]
  have hcont : Continuous
      (fun u : ℝ => Complex.I * (Complex.exp ((u : ℂ) * Complex.I) - 1 - (u : ℂ) * Complex.I)) :=
    by fun_prop
  have hftc : (∫ u in (0 : ℝ)..x,
        Complex.I * (Complex.exp ((u : ℂ) * Complex.I) - 1 - (u : ℂ) * Complex.I)) =
      Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I - ((x : ℂ) ^ 2 / 2)) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
      (hcont.intervalIntegrable 0 x)
    simpa using this
  rw [← hftc]
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) x,
      ‖Complex.I * (Complex.exp ((u : ℂ) * Complex.I) - 1 - (u : ℂ) * Complex.I)‖ ≤
        u ^ 2 / 2 := fun u _ => by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_exp_I_mul_sub_one_sub_le u
  have hcont_r : Continuous (fun u : ℝ => u ^ 2 / 2) := by fun_prop
  have hint := intervalIntegral.norm_integral_le_of_norm_le hx (ae_of_all _ hbound)
    (hcont_r.intervalIntegrable (μ := volume) 0 x)
  have heval : ∫ u in (0 : ℝ)..x, u ^ 2 / 2 = x ^ 3 / 6 := by
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
    ring
  linarith

/-- Cubic remainder bound for `e^{ix}`: `‖e^{ix} - (1 + ix - x²/2)‖ ≤ |x|³ / 6`. -/
lemma norm_exp_I_mul_sub_quad_le_cube (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
      (1 + (x : ℂ) * Complex.I - ((x : ℂ) ^ 2 / 2))‖ ≤ |x| ^ 3 / 6 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact norm_exp_I_mul_sub_quad_le_cube_nonneg hx
  · push Not at hx
    have hneg : 0 ≤ -x := by linarith
    have hconj : starRingEnd ℂ
        (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) -
          (1 + ((-x : ℝ) : ℂ) * Complex.I - (((-x : ℝ) : ℂ) ^ 2 / 2))) =
        Complex.exp ((x : ℂ) * Complex.I) -
          (1 + (x : ℂ) * Complex.I - ((x : ℂ) ^ 2 / 2)) := by
      simp only [map_sub, map_add, map_one, map_div₀, map_pow, map_mul, map_ofNat,
        ← Complex.exp_conj, Complex.ofReal_neg, map_neg, Complex.conj_ofReal, Complex.conj_I,
        neg_mul, mul_neg, neg_neg, neg_sq]
    rw [← hconj, Complex.norm_conj, abs_of_neg hx]
    exact norm_exp_I_mul_sub_quad_le_cube_nonneg hneg

/-- Lindeberg-split remainder bound for `e^{i t x}`:
`‖e^{i t x} - (1 + i t x - t² x² / 2)‖ ≤ (|t|³ ε / 6) x² + t² x² · 1{|x| > ε}`. -/
lemma norm_exp_I_mul_sub_quad_split (t x ε : ℝ) (hε : 0 < ε) :
    ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
      (1 + ((t * x : ℝ) : ℂ) * Complex.I - (((t * x : ℝ) : ℂ) ^ 2 / 2))‖ ≤
      (|t| ^ 3 * ε / 6) * x ^ 2 + t ^ 2 * (if ε < |x| then x ^ 2 else 0) := by
  by_cases hx : ε < |x|
  · rw [if_pos hx]
    have h1 := norm_exp_I_mul_sub_quad_le_sq (t * x)
    have hnn : 0 ≤ (|t| ^ 3 * ε / 6) * x ^ 2 := by positivity
    calc
      ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
          (1 + ((t * x : ℝ) : ℂ) * Complex.I - (((t * x : ℝ) : ℂ) ^ 2 / 2))‖
        ≤ (t * x) ^ 2 := h1
      _ = t ^ 2 * x ^ 2 := by ring
      _ ≤ (|t| ^ 3 * ε / 6) * x ^ 2 + t ^ 2 * x ^ 2 := by linarith
  · rw [if_neg hx, mul_zero, add_zero]
    push Not at hx
    have h1 := norm_exp_I_mul_sub_quad_le_cube (t * x)
    calc
      ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
          (1 + ((t * x : ℝ) : ℂ) * Complex.I - (((t * x : ℝ) : ℂ) ^ 2 / 2))‖
        ≤ |t * x| ^ 3 / 6 := h1
      _ = (|t| ^ 3 * |x| / 6) * x ^ 2 := by
          rw [abs_mul, mul_pow]
          have : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ', sq_abs]
          rw [this]; ring
      _ ≤ (|t| ^ 3 * ε / 6) * x ^ 2 := by gcongr

/-- Real negative-exponential quadratic bound: `|e^{-u} - (1 - u)| ≤ u² / 2` for `u ≥ 0`. -/
lemma abs_exp_neg_sub_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - Real.exp (-s) ∧ 1 - Real.exp (-s) ≤ s := fun s hs => by
    constructor
    · have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · have := Real.add_one_le_exp (-s); linarith
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r => Real.exp (-r) - (1 - r)) (1 - Real.exp (-s)) s := by
    intro s
    have hA : HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have hB : HasDerivAt (fun r => 1 - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    convert hA.sub hB using 1
    ring
  have hcont : Continuous (fun s : ℝ => 1 - Real.exp (-s)) := by fun_prop
  have hftc : (∫ s in (0 : ℝ)..u, (1 - Real.exp (-s))) = Real.exp (-u) - (1 - u) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable 0 u)
    simpa using this
  rw [← hftc]
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..u, (1 - Real.exp (-s)) :=
    intervalIntegral.integral_nonneg hu fun s hs => (h1 s hs.1).1
  rw [abs_of_nonneg hnn]
  have hle : (∫ s in (0 : ℝ)..u, (1 - Real.exp (-s))) ≤ ∫ s in (0 : ℝ)..u, s :=
    intervalIntegral.integral_mono_on hu (hcont.intervalIntegrable 0 u)
      (continuous_id.intervalIntegrable 0 u) fun s hs => (h1 s hs.1).2
  have heval : ∫ s in (0 : ℝ)..u, s = u ^ 2 / 2 := by
    simp [integral_id]
  linarith

end TaylorBounds

/-! ### 2. Bounded Convergence in Measure to `L¹` -/

section BoundedConvergenceInMeasure

private lemma tendsto_ennreal_zero_of_le {f g : ℕ → ℝ≥0∞}
    (hle : ∀ n, f n ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le _) hle

/-- If `0 ≤ X_n ≤ M` a.e., `X_n` is strongly measurable, and `X_n →ᵖ 0`, then `∫ X_n ∂μ → 0`. -/
lemma tendsto_integral_of_tendstoInMeasure_of_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hX_sm : ∀ n, StronglyMeasurable (X n))
    (hX_nn : ∀ n, 0 ≤ᵐ[μ] X n)
    (hX_le : ∀ n, ∀ᵐ ω ∂μ, X n ω ≤ M)
    (hX_int : ∀ n, Integrable (X n) μ)
    (hX_prob : TendstoInMeasure μ X atTop (fun _ => (0 : ℝ))) :
    Tendsto (fun n => ∫ ω, X n ω ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  have hmeas_zero : Tendsto (fun n => μ {ω | ε / 2 ≤ dist (X n ω) 0}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_dist).mp hX_prob (ε / 2) hδ
  have hreal_zero : Tendsto (fun n => μ.real {ω | ε / 2 ≤ dist (X n ω) 0}) atTop (𝓝 0) := by
    simpa [Measure.real] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_zero
  have hM1 : 0 < M + 1 := by linarith
  have hev : ∀ᶠ n in atTop, μ.real {ω | ε / 2 ≤ dist (X n ω) 0} < (ε / 2) / (M + 1) :=
    (tendsto_order.mp hreal_zero).2 _ (div_pos hδ hM1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hint_nn : 0 ≤ ∫ ω, X n ω ∂μ := integral_nonneg_of_ae (hX_nn n)
  rw [abs_of_nonneg hint_nn]
  set S : Set Ω := {ω | ε / 2 ≤ dist (X n ω) 0}
  have hS_meas : MeasurableSet S :=
    ((hX_sm n).measurable.dist measurable_const) measurableSet_Ici
  have hpt : X n ≤ᵐ[μ] (fun ω => ε / 2 + S.indicator (fun _ => M) ω) := by
    filter_upwards [hX_nn n, hX_le n] with ω hnn hle
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]; linarith
    · simp only [Set.indicator_of_notMem hω, add_zero]
      have hlt : dist (X n ω) 0 < ε / 2 := lt_of_not_ge hω
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
      exact hlt.le
  have hind_int : Integrable (S.indicator (fun _ : Ω => M)) μ :=
    (integrable_const M).indicator hS_meas
  have hle_int : ∫ ω, X n ω ∂μ ≤ ∫ ω, (ε / 2 + S.indicator (fun _ => M) ω) ∂μ :=
    integral_mono_ae (hX_int n) ((integrable_const _).add hind_int) hpt
  rw [integral_add (integrable_const _) hind_int, integral_const, probReal_univ, one_smul,
    integral_indicator hS_meas, setIntegral_const, smul_eq_mul] at hle_int
  have hsmall := hN n hn
  have hS_nn : 0 ≤ μ.real S := measureReal_nonneg
  calc
    ∫ ω, X n ω ∂μ ≤ ε / 2 + μ.real S * M := hle_int
    _ ≤ ε / 2 + μ.real S * (M + 1) := by gcongr; linarith
    _ < ε / 2 + ((ε / 2) / (M + 1)) * (M + 1) := by gcongr
    _ = ε := by field_simp [hM1.ne']; ring

/-- If `0 ≤ V_n ≤ 2` a.e., `V_n` is strongly measurable, and `V_n →ᵖ 1`, then
`∫ |1 - exp((t²/2)(V_n - 1))| ∂μ → 0`. -/
lemma tendsto_integral_exp_sub_one_of_tendstoInMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : ℕ → Ω → ℝ} (t : ℝ)
    (hV_sm : ∀ n, StronglyMeasurable (V n))
    (hV_nn : ∀ n, 0 ≤ᵐ[μ] V n)
    (hV_le : ∀ n, ∀ᵐ ω ∂μ, V n ω ≤ 2)
    (hV_one : TendstoInMeasure μ V atTop (fun _ => (1 : ℝ))) :
    Tendsto (fun n => ∫ ω, |1 - Real.exp (t ^ 2 / 2 * (V n ω - 1))| ∂μ) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun v => |1 - Real.exp (t ^ 2 / 2 * (v - 1))|
  have hg_cont : Continuous g := by fun_prop
  have hg_one : g 1 = 0 := by simp [g]
  refine tendsto_integral_of_tendstoInMeasure_of_bound (M := 1 + Real.exp (t ^ 2 / 2))
    (by positivity)
    (fun n => hg_cont.comp_stronglyMeasurable (hV_sm n))
    (fun n => ae_of_all _ fun ω => abs_nonneg _)
    (fun n => ?_)
    (fun n => ?_)
    ?_
  · filter_upwards [hV_nn n, hV_le n] with ω _ hle
    have hexp_le : Real.exp (t ^ 2 / 2 * (V n ω - 1)) ≤ Real.exp (t ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have : V n ω - 1 ≤ 1 := by linarith
      nlinarith [sq_nonneg t]
    calc
      |1 - Real.exp (t ^ 2 / 2 * (V n ω - 1))|
        ≤ |1| + |Real.exp (t ^ 2 / 2 * (V n ω - 1))| := abs_sub _ _
      _ = 1 + Real.exp (t ^ 2 / 2 * (V n ω - 1)) := by
          rw [abs_one, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 + Real.exp (t ^ 2 / 2) := by linarith
  · refine Integrable.of_bound (hg_cont.comp_aestronglyMeasurable (hV_sm n).aestronglyMeasurable)
      (1 + Real.exp (t ^ 2 / 2)) ?_
    filter_upwards [hV_nn n, hV_le n] with ω _ hle
    rw [Real.norm_eq_abs, abs_abs]
    have hexp_le : Real.exp (t ^ 2 / 2 * (V n ω - 1)) ≤ Real.exp (t ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have : V n ω - 1 ≤ 1 := by linarith
      nlinarith [sq_nonneg t]
    calc
      |1 - Real.exp (t ^ 2 / 2 * (V n ω - 1))|
        ≤ |1| + |Real.exp (t ^ 2 / 2 * (V n ω - 1))| := abs_sub _ _
      _ = 1 + Real.exp (t ^ 2 / 2 * (V n ω - 1)) := by
          rw [abs_one, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 + Real.exp (t ^ 2 / 2) := by linarith
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hcont1 : ContinuousAt g 1 := hg_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont1
    obtain ⟨δ, hδ, hball⟩ := hcont1 ε hε
    have hV_δ := (tendstoInMeasure_iff_dist).mp hV_one δ hδ
    refine tendsto_ennreal_zero_of_le (fun n => ?_) hV_δ
    refine measure_mono fun ω hω => ?_
    by_contra hlt
    have hlt' : dist (V n ω) 1 < δ := lt_of_not_ge hlt
    have hsmall : dist (g (V n ω)) (g 1) < ε := hball hlt'
    rw [hg_one] at hsmall
    exact not_lt.mpr hω hsmall

end BoundedConvergenceInMeasure

/-! ### 3. Deterministic Predictable Truncation & Complex `condExp` Helpers -/

section TruncationHelpers

/-- Deterministic extremal bound for predictable variance truncation:
if `a k ≥ 0` for all `k : Fin n`, then for every `m : Fin (n + 1)`,
`∑_{k < m} (if ∑_{j ≤ k} a j ≤ 2 then a k else 0) ≤ 2`. -/
private lemma sum_truncated_le_two {n : ℕ} (a : Fin n → ℝ) (ha : ∀ k, 0 ≤ a k)
    (m : Fin (n + 1)) :
    (∑ k : Fin n with k.1 < m.1,
      if (∑ j : Fin n with j.1 < k.succ.1, a j) ≤ 2 then a k else 0) ≤ 2 := by
  set S : Finset (Fin n) :=
    Finset.univ.filter fun k => k.1 < m.1 ∧ (∑ j : Fin n with j.1 < k.succ.1, a j) ≤ 2
  have hrew :
      (∑ k : Fin n with k.1 < m.1,
        if (∑ j : Fin n with j.1 < k.succ.1, a j) ≤ 2 then a k else 0) =
      ∑ k ∈ S, a k := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k.1 < m.1
    · by_cases h2 : (∑ j : Fin n with j.1 < k.succ.1, a j) ≤ 2
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
    · simp [h1]
  rw [hrew]
  by_cases hne : S.Nonempty
  · set kmax : Fin n := S.max' hne
    have hkmax_mem : kmax ∈ S := Finset.max'_mem S hne
    have hkmax_le : (∑ j : Fin n with j.1 < kmax.succ.1, a j) ≤ 2 :=
      (Finset.mem_filter.mp hkmax_mem).2.2
    have hsub : S ⊆ Finset.univ.filter fun j : Fin n => j.1 < kmax.succ.1 := fun j hj => by
      have hle : j ≤ kmax := Finset.le_max' S j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_succ_of_le hle⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ha j).trans hkmax_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

/-- Complex coercion commutes with conditional expectation. -/
private lemma condExp_ofReal_ae {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[fun ω => (f ω : ℂ) | m] =ᵐ[μ] fun ω => (μ[f | m] ω : ℂ) :=
  (Complex.ofRealCLM.comp_condExp_comm (m := m) hf).symm

/-- Finite telescoping sum on `Fin (m + 1)`. -/
private lemma fin_sum_sub_telescope {m : ℕ} (f : Fin (m + 1) → ℂ) :
    ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j => f j.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hih ⊢
    rw [hih, Fin.succ_last]
    ring

/-- Partial-sum filter insertion: `{j | j < k + 1} = insert k {j | j < k}`. -/
private lemma fin_filter_lt_succ {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun j : Fin n => j.1 < k.succ.1) =
      insert k (Finset.univ.filter fun j : Fin n => j.1 < k.castSucc.1) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h1 | h2
    · left; exact Fin.ext h1
    · right; exact h2
  · rintro (rfl | h2)
    · exact le_rfl
    · exact h2.le

end TruncationHelpers

/-! ### 4. Truncated Martingale Difference Array & Telescoping Step Bounds -/

section TruncatedArray

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Conditional variance `σ²_{n,k} = E[ξ²_{n,k} | ℱ_{n,k}]`. -/
private noncomputable def mdaSigmaSq (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    Ω → ℝ :=
  μ[fun ω => (M.ξ n k ω) ^ 2 | M.ℱ n k.castSucc]

/-- Partial cumulative conditional variance `V_{n,m} = ∑_{k < m} σ²_{n,k}`. -/
private noncomputable def mdaVpart (M : MartingaleDifferenceArray μ) (n : ℕ) (m : Fin (n + 1)) :
    Ω → ℝ :=
  fun ω => ∑ k : Fin n with k.1 < m.1, mdaSigmaSq M n k ω

/-- Predictable truncation indicator `I_{n,k} = 1{V_{n,k+1} ≤ 2}`. -/
private noncomputable def mdaInd (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    Ω → ℝ :=
  fun ω => if mdaVpart M n k.succ ω ≤ 2 then 1 else 0

/-- Truncated martingale difference `ξ̃_{n,k} = I_{n,k} ξ_{n,k}`. -/
private noncomputable def mdaXiT (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    Ω → ℝ :=
  fun ω => mdaInd M n k ω * M.ξ n k ω

/-- Truncated conditional variance `σ̃²_{n,k} = I_{n,k} σ²_{n,k}`. -/
private noncomputable def mdaSigmaTSq (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    Ω → ℝ :=
  fun ω => mdaInd M n k ω * mdaSigmaSq M n k ω

/-- Partial cumulative truncated conditional variance `Ṽ_{n,m} = ∑_{k < m} σ̃²_{n,k}`. -/
private noncomputable def mdaVtPart (M : MartingaleDifferenceArray μ) (n : ℕ) (m : Fin (n + 1)) :
    Ω → ℝ :=
  fun ω => ∑ k : Fin n with k.1 < m.1, mdaSigmaTSq M n k ω

/-- Partial truncated sum `S̃_{n,m} = ∑_{k < m} ξ̃_{n,k}`. -/
private noncomputable def mdaStPart (M : MartingaleDifferenceArray μ) (n : ℕ) (m : Fin (n + 1)) :
    Ω → ℝ :=
  fun ω => ∑ k : Fin n with k.1 < m.1, mdaXiT M n k ω

/-- Truncated conditional Lindeberg summand
`L̃_{n,k}(ε) = E[ξ̃²_{n,k} 1{|ξ̃_{n,k}| > ε} | ℱ_{n,k}]`. -/
private noncomputable def mdaLt (M : MartingaleDifferenceArray μ) (ε : ℝ) (n : ℕ) (k : Fin n) :
    Ω → ℝ :=
  μ[fun ω => if ε < |mdaXiT M n k ω| then (mdaXiT M n k ω) ^ 2 else 0 | M.ℱ n k.castSucc]

/-- Exponential martingale proxy `Z_{n,m}(t) = exp(i t S̃_{n,m} + (t²/2) Ṽ_{n,m})`. -/
private noncomputable def mdaZ (M : MartingaleDifferenceArray μ) (t : ℝ) (n : ℕ)
    (m : Fin (n + 1)) : Ω → ℂ :=
  fun ω => Complex.exp (((t : ℂ) * (mdaStPart M n m ω : ℝ)) * Complex.I +
    (((t ^ 2 / 2 * mdaVtPart M n m ω : ℝ) : ℂ)))

omit [IsProbabilityMeasure μ] in
private lemma mdaInd_sm (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    StronglyMeasurable[M.ℱ n k.castSucc] (mdaInd M n k) := by
  have hVp : StronglyMeasurable[M.ℱ n k.castSucc] (mdaVpart M n k.succ) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
    have hj_lt : j.1 < k.1 + 1 := (Finset.mem_filter.mp hj).2
    have hj_le : j.castSucc ≤ k.castSucc := Nat.lt_succ_iff.mp hj_lt
    exact (stronglyMeasurable_condExp (m := M.ℱ n j.castSucc)).mono (M.mono n hj_le)
  have hset : MeasurableSet[M.ℱ n k.castSucc] {ω | mdaVpart M n k.succ ω ≤ 2} :=
    hVp.measurable measurableSet_Iic
  exact stronglyMeasurable_const.ite hset stronglyMeasurable_const

omit [IsProbabilityMeasure μ] in
private lemma mdaInd_bound (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) (ω : Ω) :
    ‖mdaInd M n k ω‖ ≤ 1 := by
  dsimp only [mdaInd]; split_ifs <;> norm_num

omit [IsProbabilityMeasure μ] in
private lemma mdaInd_sq (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) (ω : Ω) :
    (mdaInd M n k ω) ^ 2 = mdaInd M n k ω := by
  dsimp only [mdaInd]; split_ifs <;> norm_num

omit [IsProbabilityMeasure μ] in
private lemma mdaXiT_sm (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    StronglyMeasurable[M.ℱ n k.succ] (mdaXiT M n k) :=
  ((mdaInd_sm M n k).mono (M.mono n (Fin.castSucc_le_succ k))).mul (M.adapted n k)

omit [IsProbabilityMeasure μ] in
private lemma mdaSigmaTSq_sm (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    StronglyMeasurable[M.ℱ n k.castSucc] (mdaSigmaTSq M n k) :=
  (mdaInd_sm M n k).mul stronglyMeasurable_condExp

omit [IsProbabilityMeasure μ] in
private lemma mdaStPart_sm (M : MartingaleDifferenceArray μ) (n : ℕ) (m : Fin (n + 1)) :
    StronglyMeasurable[M.ℱ n m] (mdaStPart M n m) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  have hj_lt : j.1 < m.1 := (Finset.mem_filter.mp hj).2
  have hj_le : j.succ ≤ m := hj_lt
  exact (mdaXiT_sm M n j).mono (M.mono n hj_le)

omit [IsProbabilityMeasure μ] in
private lemma mdaVtPart_sm_succ (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    StronglyMeasurable[M.ℱ n k.castSucc] (mdaVtPart M n k.succ) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  have hj_lt : j.1 < k.1 + 1 := (Finset.mem_filter.mp hj).2
  have hj_le : j.castSucc ≤ k.castSucc := Nat.lt_succ_iff.mp hj_lt
  exact (mdaSigmaTSq_sm M n j).mono (M.mono n hj_le)

omit [IsProbabilityMeasure μ] in
private lemma mdaVtPart_sm (M : MartingaleDifferenceArray μ) (n : ℕ) (m : Fin (n + 1)) :
    StronglyMeasurable[M.ℱ n m] (mdaVtPart M n m) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  have hj_lt : j.1 < m.1 := (Finset.mem_filter.mp hj).2
  have hj_le : j.castSucc ≤ m := le_of_lt hj_lt
  exact (mdaSigmaTSq_sm M n j).mono (M.mono n hj_le)

private lemma mdaXiT_int (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    Integrable (mdaXiT M n k) μ :=
  ((M.memLp_two n k).integrable one_le_two).bdd_mul
    ((mdaInd_sm M n k).mono (M.le_ambient n _)).aestronglyMeasurable
    (ae_of_all _ (mdaInd_bound M n k))

omit [IsProbabilityMeasure μ] in
private lemma mdaXiT_sq_int (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    Integrable (fun ω => (mdaXiT M n k ω) ^ 2) μ := by
  have heq : (fun ω => (mdaXiT M n k ω) ^ 2) = fun ω => mdaInd M n k ω * (M.ξ n k ω) ^ 2 := by
    ext ω; dsimp only [mdaXiT]; rw [mul_pow, mdaInd_sq]
  rw [heq]
  exact (M.memLp_two n k).integrable_sq.bdd_mul
    ((mdaInd_sm M n k).mono (M.le_ambient n _)).aestronglyMeasurable
    (ae_of_all _ (mdaInd_bound M n k))

private lemma mdaXiT_condExp_zero (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    μ[mdaXiT M n k | M.ℱ n k.castSucc] =ᵐ[μ] 0 := by
  have h1 : μ[mdaXiT M n k | M.ℱ n k.castSucc] =ᵐ[μ]
      fun ω => mdaInd M n k ω * μ[M.ξ n k | M.ℱ n k.castSucc] ω :=
    condExp_stronglyMeasurable_mul_of_bound (M.le_ambient n _) (mdaInd_sm M n k)
      ((M.memLp_two n k).integrable one_le_two) 1 (ae_of_all _ (mdaInd_bound M n k))
  filter_upwards [h1, M.condExp_zero n k] with ω hω1 hω2
  simp [hω1, hω2]

private lemma mdaXiT_sq_condExp (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    μ[fun ω => (mdaXiT M n k ω) ^ 2 | M.ℱ n k.castSucc] =ᵐ[μ] mdaSigmaTSq M n k := by
  have heq : (fun ω => (mdaXiT M n k ω) ^ 2) = fun ω => mdaInd M n k ω * (M.ξ n k ω) ^ 2 := by
    ext ω; dsimp only [mdaXiT]; rw [mul_pow, mdaInd_sq]
  rw [heq]
  exact condExp_stronglyMeasurable_mul_of_bound (M.le_ambient n _) (mdaInd_sm M n k)
    (M.memLp_two n k).integrable_sq 1 (ae_of_all _ (mdaInd_bound M n k))

omit [IsProbabilityMeasure μ] in
private lemma mdaVtPart_bounds (M : MartingaleDifferenceArray μ) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ m : Fin (n + 1), 0 ≤ mdaVtPart M n m ω ∧ mdaVtPart M n m ω ≤ 2 := by
  have hall : ∀ᵐ ω ∂μ, ∀ k : Fin n, 0 ≤ mdaSigmaSq M n k ω :=
    ae_all_iff.mpr fun k => condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
  filter_upwards [hall] with ω hω m
  constructor
  · refine Finset.sum_nonneg fun k _ => ?_
    dsimp only [mdaSigmaTSq, mdaInd]; split_ifs
    · simpa using hω k
    · simp
  · have hrew : mdaVtPart M n m ω =
        ∑ k : Fin n with k.1 < m.1,
          if (∑ j : Fin n with j.1 < k.succ.1, mdaSigmaSq M n j ω) ≤ 2
          then mdaSigmaSq M n k ω else 0 := by
      dsimp only [mdaVtPart, mdaSigmaTSq, mdaInd, mdaVpart]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hrew]
    exact sum_truncated_le_two (fun k => mdaSigmaSq M n k ω) hω m

omit [IsProbabilityMeasure μ] in
private lemma mdaSigmaTSq_bounds (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    ∀ᵐ ω ∂μ, 0 ≤ mdaSigmaTSq M n k ω ∧ mdaSigmaTSq M n k ω ≤ 2 := by
  have hall : ∀ᵐ ω ∂μ, ∀ j : Fin n, 0 ≤ mdaSigmaSq M n j ω :=
    ae_all_iff.mpr fun j => condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
  filter_upwards [hall, mdaVtPart_bounds M n] with ω hω hVt
  have hnn : 0 ≤ mdaSigmaTSq M n k ω := by
    dsimp only [mdaSigmaTSq, mdaInd]; split_ifs <;> [simpa using hω k; simp]
  have hle : mdaSigmaTSq M n k ω ≤ mdaVtPart M n (Fin.last n) ω := by
    dsimp only [mdaVtPart]
    refine Finset.single_le_sum (f := fun j => mdaSigmaTSq M n j ω) (fun j _ => ?_) ?_
    · dsimp only [mdaSigmaTSq, mdaInd]; split_ifs <;> [simpa using hω j; simp]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, k.isLt⟩
  exact ⟨hnn, hle.trans (hVt (Fin.last n)).2⟩

private lemma mdaSigmaTSq_int (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    Integrable (mdaSigmaTSq M n k) μ :=
  Integrable.of_bound ((mdaSigmaTSq_sm M n k).mono (M.le_ambient n _)).aestronglyMeasurable 2 (by
    filter_upwards [mdaSigmaTSq_bounds M n k] with ω ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2)

private lemma mdaSigmaTSq_sq_int (M : MartingaleDifferenceArray μ) (n : ℕ) (k : Fin n) :
    Integrable (fun ω => (mdaSigmaTSq M n k ω) ^ 2) μ :=
  Integrable.of_bound
    (((mdaSigmaTSq_sm M n k).pow 2).mono (M.le_ambient n _)).aestronglyMeasurable 4 (by
      filter_upwards [mdaSigmaTSq_bounds M n k] with ω ⟨h1, h2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)

omit [IsProbabilityMeasure μ] in
private lemma mdaLt_term_int (M : MartingaleDifferenceArray μ) (ε : ℝ) (n : ℕ) (k : Fin n) :
    Integrable (fun ω => if ε < |mdaXiT M n k ω| then (mdaXiT M n k ω) ^ 2 else 0) μ := by
  have hset : MeasurableSet {ω | ε < |mdaXiT M n k ω|} :=
    ((mdaXiT_sm M n k).mono (M.le_ambient n _)).norm.measurable measurableSet_Ioi
  have heq : (fun ω => if ε < |mdaXiT M n k ω| then (mdaXiT M n k ω) ^ 2 else 0) =
      {ω | ε < |mdaXiT M n k ω|}.indicator (fun ω => (mdaXiT M n k ω) ^ 2) := by
    ext ω; simp [Set.indicator]
  rw [heq]
  exact (mdaXiT_sq_int M n k).indicator hset

private lemma mdaZ_int (M : MartingaleDifferenceArray μ) (t : ℝ) (n : ℕ) (m : Fin (n + 1)) :
    Integrable (mdaZ M t n m) μ := by
  have h1 : StronglyMeasurable[M.ℱ n m]
      (fun ω => ((t : ℂ) * (mdaStPart M n m ω : ℝ)) * Complex.I) :=
    (stronglyMeasurable_const.mul
      (Complex.continuous_ofReal.comp_stronglyMeasurable (mdaStPart_sm M n m))).mul
      stronglyMeasurable_const
  have h2 : StronglyMeasurable[M.ℱ n m]
      (fun ω => (((t ^ 2 / 2 * mdaVtPart M n m ω : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul (mdaVtPart_sm M n m))
  have hsm : StronglyMeasurable[M.ℱ n m] (mdaZ M t n m) :=
    Complex.continuous_exp.comp_stronglyMeasurable (h1.add h2)
  refine Integrable.of_bound (hsm.mono (M.le_ambient n _)).aestronglyMeasurable
    (Real.exp (t ^ 2)) ?_
  filter_upwards [mdaVtPart_bounds M n] with ω hω
  dsimp only [mdaZ]
  rw [Complex.exp_add, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.norm_exp_ofReal]
  apply Real.exp_le_exp.mpr
  nlinarith [(hω m).2, sq_nonneg t]

/-- **Single telescoping step bound**: for every `n`, `t`, `ε > 0`, and `k : Fin n`,
`‖E[Z_{n,k+1} - Z_{n,k}]‖` is bounded by
`e^{t²} ((|t|³ ε / 6) E[σ̃²_{n,k}] + t² E[L̃_{n,k}(ε)] + (t⁴/8) E[σ̃⁴_{n,k}])`. -/
private lemma mda_telescoping_step_bound (M : MartingaleDifferenceArray μ)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (k : Fin n) :
    ‖∫ ω, (mdaZ M t n k.succ ω - mdaZ M t n k.castSucc ω) ∂μ‖ ≤
      Real.exp (t ^ 2) *
        ((|t| ^ 3 * ε / 6) * (∫ ω, mdaSigmaTSq M n k ω ∂μ) +
         t ^ 2 * (∫ ω, mdaLt M ε n k ω ∂μ) +
         (t ^ 4 / 8) * (∫ ω, (mdaSigmaTSq M n k ω) ^ 2 ∂μ)) := by
  let Wk : Ω → ℂ := fun ω =>
    Complex.exp (((t : ℂ) * (mdaStPart M n k.castSucc ω : ℝ)) * Complex.I +
      (((t ^ 2 / 2 * mdaVtPart M n k.succ ω : ℝ) : ℂ)))
  let Dk : Ω → ℂ := fun ω =>
    Complex.exp (((t : ℂ) * (mdaXiT M n k ω : ℝ)) * Complex.I) -
      ((Real.exp (-(t ^ 2 / 2 * mdaSigmaTSq M n k ω)) : ℝ) : ℂ)
  have hSt_step : ∀ ω, mdaStPart M n k.succ ω = mdaStPart M n k.castSucc ω + mdaXiT M n k ω :=
    fun ω => by
      dsimp only [mdaStPart]
      rw [fin_filter_lt_succ k, Finset.sum_insert (by simp)]
      ring
  have hVt_step : ∀ ω,
      mdaVtPart M n k.succ ω = mdaVtPart M n k.castSucc ω + mdaSigmaTSq M n k ω :=
    fun ω => by
      dsimp only [mdaVtPart]
      rw [fin_filter_lt_succ k, Finset.sum_insert (by simp)]
      ring
  have hfac : ∀ ω, mdaZ M t n k.succ ω - mdaZ M t n k.castSucc ω = Wk ω * Dk ω := fun ω => by
    dsimp only [mdaZ, Wk, Dk]
    rw [hSt_step ω, hVt_step ω, mul_sub, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  have hWk_sm : StronglyMeasurable[M.ℱ n k.castSucc] Wk := by
    have h1 : StronglyMeasurable[M.ℱ n k.castSucc]
        (fun ω => ((t : ℂ) * (mdaStPart M n k.castSucc ω : ℝ)) * Complex.I) :=
      (stronglyMeasurable_const.mul
        (Complex.continuous_ofReal.comp_stronglyMeasurable (mdaStPart_sm M n k.castSucc))).mul
        stronglyMeasurable_const
    have h2 : StronglyMeasurable[M.ℱ n k.castSucc]
        (fun ω => (((t ^ 2 / 2 * mdaVtPart M n k.succ ω : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp_stronglyMeasurable
        (stronglyMeasurable_const.mul (mdaVtPart_sm_succ M n k))
    exact Complex.continuous_exp.comp_stronglyMeasurable (h1.add h2)
  have hWk_bound : ∀ᵐ ω ∂μ, ‖Wk ω‖ ≤ Real.exp (t ^ 2) := by
    filter_upwards [mdaVtPart_bounds M n] with ω hω
    dsimp only [Wk]
    rw [Complex.exp_add, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, Complex.norm_exp_ofReal]
    apply Real.exp_le_exp.mpr
    nlinarith [(hω k.succ).2, sq_nonneg t]
  have h1_int :
      Integrable (fun ω => Complex.exp (((t : ℂ) * (mdaXiT M n k ω : ℝ)) * Complex.I)) μ := by
    have hc : Continuous (fun x : ℝ => Complex.exp (((t : ℂ) * (x : ℂ)) * Complex.I)) := by fun_prop
    have hξt_aesm : AEStronglyMeasurable (mdaXiT M n k) μ :=
      ((mdaXiT_sm M n k).mono (M.le_ambient n _)).aestronglyMeasurable
    exact Integrable.of_bound (hc.comp_aestronglyMeasurable hξt_aesm)
      1 (ae_of_all _ fun ω => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have h2_sm : StronglyMeasurable[M.ℱ n k.castSucc]
      (fun ω => ((Real.exp (-(t ^ 2 / 2 * mdaSigmaTSq M n k ω)) : ℝ) : ℂ)) := by
    have hc : Continuous (fun s : ℝ => ((Real.exp (-(t ^ 2 / 2 * s)) : ℝ) : ℂ)) := by fun_prop
    exact hc.comp_stronglyMeasurable (mdaSigmaTSq_sm M n k)
  have h2_int :
      Integrable (fun ω => ((Real.exp (-(t ^ 2 / 2 * mdaSigmaTSq M n k ω)) : ℝ) : ℂ)) μ :=
    Integrable.of_bound (h2_sm.mono (M.le_ambient n _)).aestronglyMeasurable 1 (by
      filter_upwards [mdaSigmaTSq_bounds M n k] with ω ⟨h1, _⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  have hDk_int : Integrable Dk μ := h1_int.sub h2_int
  have hpull : μ[fun ω => Wk ω * Dk ω | M.ℱ n k.castSucc] =ᵐ[μ]
      fun ω => Wk ω * μ[Dk | M.ℱ n k.castSucc] ω :=
    condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (M.le_ambient n _) hWk_sm hDk_int (Real.exp (t ^ 2)) hWk_bound
  have hint_tower : ∫ ω, (mdaZ M t n k.succ ω - mdaZ M t n k.castSucc ω) ∂μ =
      ∫ ω, Wk ω * μ[Dk | M.ℱ n k.castSucc] ω ∂μ := by
    simp_rw [hfac]
    rw [← integral_condExp (M.le_ambient n k.castSucc)]
    exact integral_congr_ae hpull
  -- Decompose `μ[Dk | ℱ_{n,k}] = μ[Rem | ℱ_{n,k}] + ((1 - t²/2 σ̃²) - exp(-t²/2 σ̃²))`.
  let Rem : Ω → ℂ := fun ω =>
    Complex.exp (((t * mdaXiT M n k ω : ℝ) : ℂ) * Complex.I) -
      (1 + ((t * mdaXiT M n k ω : ℝ) : ℂ) * Complex.I - (((t * mdaXiT M n k ω : ℝ) : ℂ) ^ 2 / 2))
  have hlin_int : Integrable (fun ω => ((t : ℂ) * Complex.I) * (mdaXiT M n k ω : ℂ)) μ :=
    (mdaXiT_int M n k).ofReal.const_mul _
  have hsq_int :
      Integrable (fun ω => ((t : ℂ) ^ 2 / 2) * (((mdaXiT M n k ω) ^ 2 : ℝ) : ℂ)) μ :=
    (mdaXiT_sq_int M n k).ofReal.const_mul _
  have hRem_eq : Rem = fun ω =>
      Complex.exp (((t : ℂ) * (mdaXiT M n k ω : ℝ)) * Complex.I) -
        ((1 + ((t : ℂ) * Complex.I) * (mdaXiT M n k ω : ℂ)) -
          ((t : ℂ) ^ 2 / 2) * (((mdaXiT M n k ω) ^ 2 : ℝ) : ℂ)) := by
    ext ω; dsimp only [Rem]; push_cast; ring
  have hRem_int : Integrable Rem μ := by
    rw [hRem_eq]
    exact h1_int.sub (((integrable_const (1 : ℂ)).add hlin_int).sub hsq_int)
  have hRem_condExp : μ[Rem | M.ℱ n k.castSucc] =ᵐ[μ]
      fun ω => μ[fun ω' => Complex.exp (((t : ℂ) * (mdaXiT M n k ω' : ℝ)) * Complex.I) |
          M.ℱ n k.castSucc] ω -
        (1 - (((t ^ 2 / 2 * mdaSigmaTSq M n k ω : ℝ) : ℂ))) := by
    rw [hRem_eq]
    have hsub1 := condExp_sub h1_int (((integrable_const (1 : ℂ)).add hlin_int).sub hsq_int)
      (M.ℱ n k.castSucc)
    have hsub2 := condExp_sub ((integrable_const (1 : ℂ)).add hlin_int) hsq_int
      (M.ℱ n k.castSucc)
    have hadd := condExp_add (integrable_const (1 : ℂ)) hlin_int (M.ℱ n k.castSucc)
    have hconst : μ[fun _ : Ω => (1 : ℂ) | M.ℱ n k.castSucc] = fun _ => (1 : ℂ) :=
      condExp_const (M.le_ambient n _) (1 : ℂ)
    have hsmul1 : μ[fun ω => ((t : ℂ) * Complex.I) * (mdaXiT M n k ω : ℂ) | M.ℱ n k.castSucc] =ᵐ[μ]
        fun ω => ((t : ℂ) * Complex.I) *
          μ[fun ω' => (mdaXiT M n k ω' : ℂ) | M.ℱ n k.castSucc] ω :=
      condExp_smul ((t : ℂ) * Complex.I) _ _
    have hsmul2 :
        μ[fun ω => ((t : ℂ) ^ 2 / 2) * (((mdaXiT M n k ω) ^ 2 : ℝ) : ℂ) | M.ℱ n k.castSucc] =ᵐ[μ]
        fun ω => ((t : ℂ) ^ 2 / 2) *
          μ[fun ω' => (((mdaXiT M n k ω') ^ 2 : ℝ) : ℂ) | M.ℱ n k.castSucc] ω :=
      condExp_smul ((t : ℂ) ^ 2 / 2) _ _
    filter_upwards [hsub1, hsub2, hadd, hsmul1, hsmul2,
      condExp_ofReal_ae (m := M.ℱ n k.castSucc) (mdaXiT_int M n k),
      condExp_ofReal_ae (m := M.ℱ n k.castSucc) (mdaXiT_sq_int M n k),
      mdaXiT_condExp_zero M n k, mdaXiT_sq_condExp M n k] with
      ω hs1 hs2 ha hsm1 hsm2 hor1 hor2 h0 hsq
    simp only [Pi.sub_apply, Pi.add_apply] at hs1 hs2 ha
    change μ[(fun ω => Complex.exp (((t : ℂ) * (mdaXiT M n k ω : ℝ)) * Complex.I)) -
        (((fun _ => (1 : ℂ)) + fun ω => ((t : ℂ) * Complex.I) * (mdaXiT M n k ω : ℂ)) -
          fun ω => ((t : ℂ) ^ 2 / 2) * (((mdaXiT M n k ω) ^ 2 : ℝ) : ℂ)) |
        M.ℱ n k.castSucc] ω = _
    rw [hs1, hs2, ha, hconst, hsm1, hsm2, hor1, hor2, h0, hsq]
    simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
    push_cast; ring
  have hDk_condExp : μ[Dk | M.ℱ n k.castSucc] =ᵐ[μ]
      fun ω => μ[Rem | M.ℱ n k.castSucc] ω +
        (((1 - t ^ 2 / 2 * mdaSigmaTSq M n k ω) -
          Real.exp (-(t ^ 2 / 2 * mdaSigmaTSq M n k ω)) : ℝ) : ℂ) := by
    have hsub := condExp_sub h1_int h2_int (M.ℱ n k.castSucc)
    have hfixed := condExp_of_stronglyMeasurable (M.le_ambient n k.castSucc) h2_sm h2_int
    filter_upwards [hsub, hRem_condExp] with ω hs hr
    simp only [Pi.sub_apply] at hs
    change μ[(fun ω => Complex.exp (((t : ℂ) * (mdaXiT M n k ω : ℝ)) * Complex.I)) -
        fun ω => ((Real.exp (-(t ^ 2 / 2 * mdaSigmaTSq M n k ω)) : ℝ) : ℂ) |
        M.ℱ n k.castSucc] ω = _
    rw [hs, hfixed, hr]
    push_cast; ring
  have hRem_norm_bound : (fun ω => ‖μ[Rem | M.ℱ n k.castSucc] ω‖) ≤ᵐ[μ]
      fun ω => (|t| ^ 3 * ε / 6) * mdaSigmaTSq M n k ω + t ^ 2 * mdaLt M ε n k ω := by
    have hjensen :=
      AEStronglyMeasurable.norm_condExp_le (m := M.ℱ n k.castSucc) hRem_int.aestronglyMeasurable
    have hsplit_int : Integrable (fun ω =>
        (|t| ^ 3 * ε / 6) * (mdaXiT M n k ω) ^ 2 +
        t ^ 2 * (if ε < |mdaXiT M n k ω| then (mdaXiT M n k ω) ^ 2 else 0)) μ :=
      ((mdaXiT_sq_int M n k).const_mul _).add ((mdaLt_term_int M ε n k).const_mul _)
    have hmono := condExp_mono (m := M.ℱ n k.castSucc) hRem_int.norm hsplit_int
      (ae_of_all _ fun ω => norm_exp_I_mul_sub_quad_split t (mdaXiT M n k ω) ε hε)
    have hadd := condExp_add ((mdaXiT_sq_int M n k).const_mul (|t| ^ 3 * ε / 6))
      ((mdaLt_term_int M ε n k).const_mul (t ^ 2)) (M.ℱ n k.castSucc)
    have hsm1 : μ[fun ω => (|t| ^ 3 * ε / 6) * (mdaXiT M n k ω) ^ 2 | M.ℱ n k.castSucc] =ᵐ[μ]
        fun ω => (|t| ^ 3 * ε / 6) *
          μ[fun ω' => (mdaXiT M n k ω') ^ 2 | M.ℱ n k.castSucc] ω :=
      condExp_smul (|t| ^ 3 * ε / 6) _ _
    have hsm2 : μ[fun ω => t ^ 2 * (if ε < |mdaXiT M n k ω| then (mdaXiT M n k ω) ^ 2 else 0) |
        M.ℱ n k.castSucc] =ᵐ[μ] fun ω => t ^ 2 * mdaLt M ε n k ω :=
      condExp_smul (t ^ 2) _ _
    filter_upwards [hjensen, hmono, hadd, hsm1, hsm2, mdaXiT_sq_condExp M n k] with
      ω hj hm ha hs1 hs2 hsq
    simp only [Pi.add_apply] at ha
    calc
      ‖μ[Rem | M.ℱ n k.castSucc] ω‖ ≤ μ[fun ω' => ‖Rem ω'‖ | M.ℱ n k.castSucc] ω := hj
      _ ≤ μ[(fun ω' => (|t| ^ 3 * ε / 6) * (mdaXiT M n k ω') ^ 2) +
            fun ω' => t ^ 2 * (if ε < |mdaXiT M n k ω'| then (mdaXiT M n k ω') ^ 2 else 0) |
          M.ℱ n k.castSucc] ω := hm
      _ = (|t| ^ 3 * ε / 6) * mdaSigmaTSq M n k ω + t ^ 2 * mdaLt M ε n k ω := by
          rw [ha, hs1, hs2, hsq]
  have hprod_int : Integrable (fun ω => Wk ω * μ[Dk | M.ℱ n k.castSucc] ω) μ :=
    (integrable_condExp (m := M.ℱ n k.castSucc) (f := Dk)).bdd_mul
      ((hWk_sm).mono (M.le_ambient n _)).aestronglyMeasurable hWk_bound
  have hσt_int := mdaSigmaTSq_int M n k
  have hσtsq_int := mdaSigmaTSq_sq_int M n k
  have hLt_int : Integrable (mdaLt M ε n k) μ := integrable_condExp
  have h12_int : Integrable (fun ω =>
      (|t| ^ 3 * ε / 6) * mdaSigmaTSq M n k ω + t ^ 2 * mdaLt M ε n k ω) μ :=
    (hσt_int.const_mul _).add (hLt_int.const_mul _)
  have hrhs_int : Integrable (fun ω =>
      Real.exp (t ^ 2) *
        ((|t| ^ 3 * ε / 6) * mdaSigmaTSq M n k ω + t ^ 2 * mdaLt M ε n k ω +
          (t ^ 4 / 8) * (mdaSigmaTSq M n k ω) ^ 2)) μ :=
    (h12_int.add (hσtsq_int.const_mul _)).const_mul _
  have hpt_step : (fun ω => ‖Wk ω * μ[Dk | M.ℱ n k.castSucc] ω‖) ≤ᵐ[μ]
      fun ω => Real.exp (t ^ 2) *
        ((|t| ^ 3 * ε / 6) * mdaSigmaTSq M n k ω + t ^ 2 * mdaLt M ε n k ω +
          (t ^ 4 / 8) * (mdaSigmaTSq M n k ω) ^ 2) := by
    filter_upwards [hWk_bound, hDk_condExp, hRem_norm_bound, mdaSigmaTSq_bounds M n k] with
      ω hW hD hR ⟨hnn, _⟩
    rw [norm_mul, hD]
    have hexp_err : ‖(((1 - t ^ 2 / 2 * mdaSigmaTSq M n k ω) -
        Real.exp (-(t ^ 2 / 2 * mdaSigmaTSq M n k ω)) : ℝ) : ℂ)‖ ≤
        (t ^ 4 / 8) * (mdaSigmaTSq M n k ω) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have h := abs_exp_neg_sub_one_sub_le (u := t ^ 2 / 2 * mdaSigmaTSq M n k ω)
        (by nlinarith [sq_nonneg t])
      linarith [show (t ^ 2 / 2 * mdaSigmaTSq M n k ω) ^ 2 / 2 =
        (t ^ 4 / 8) * (mdaSigmaTSq M n k ω) ^ 2 by ring]
    have hD_le : ‖μ[Rem | M.ℱ n k.castSucc] ω +
        (((1 - t ^ 2 / 2 * mdaSigmaTSq M n k ω) -
          Real.exp (-(t ^ 2 / 2 * mdaSigmaTSq M n k ω)) : ℝ) : ℂ)‖ ≤
        (|t| ^ 3 * ε / 6) * mdaSigmaTSq M n k ω + t ^ 2 * mdaLt M ε n k ω +
          (t ^ 4 / 8) * (mdaSigmaTSq M n k ω) ^ 2 :=
      (norm_add_le _ _).trans (add_le_add hR hexp_err)
    exact mul_le_mul hW hD_le (norm_nonneg _) (Real.exp_pos _).le
  calc
    ‖∫ ω, (mdaZ M t n k.succ ω - mdaZ M t n k.castSucc ω) ∂μ‖
      = ‖∫ ω, Wk ω * μ[Dk | M.ℱ n k.castSucc] ω ∂μ‖ := by rw [hint_tower]
    _ ≤ ∫ ω, ‖Wk ω * μ[Dk | M.ℱ n k.castSucc] ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, Real.exp (t ^ 2) *
          ((|t| ^ 3 * ε / 6) * mdaSigmaTSq M n k ω + t ^ 2 * mdaLt M ε n k ω +
            (t ^ 4 / 8) * (mdaSigmaTSq M n k ω) ^ 2) ∂μ :=
        integral_mono_ae hprod_int.norm hrhs_int hpt_step
    _ = Real.exp (t ^ 2) *
          ((|t| ^ 3 * ε / 6) * (∫ ω, mdaSigmaTSq M n k ω ∂μ) +
           t ^ 2 * (∫ ω, mdaLt M ε n k ω ∂μ) +
           (t ^ 4 / 8) * (∫ ω, (mdaSigmaTSq M n k ω) ^ 2 ∂μ)) := by
        rw [integral_const_mul, integral_add h12_int (hσtsq_int.const_mul _),
          integral_add (hσt_int.const_mul _) (hLt_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]

/-- **Row-level characteristic-function bound for the truncated MDA**:
combines the telescoping increments and the `Ṽ_n - 1` remainder for fixed `n, t, ε > 0`. -/
private lemma mda_trunc_charFun_bound (M : MartingaleDifferenceArray μ)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ‖(∫ ω, Complex.exp (((t : ℂ) * (∑ k : Fin n, mdaXiT M n k ω : ℝ)) * Complex.I) ∂μ) -
      Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
    Real.exp (t ^ 2 / 2) * (|t| ^ 3 * ε / 3 + t ^ 4 * ε ^ 2 / 4) +
    Real.exp (t ^ 2 / 2) * (t ^ 2 + t ^ 4 / 4) * (∫ ω, (∑ k : Fin n, mdaLt M ε n k ω) ∂μ) +
    (∫ ω, |1 - Real.exp (t ^ 2 / 2 * ((∑ k : Fin n, mdaSigmaTSq M n k ω) - 1))| ∂μ) := by
  let Sttot : Ω → ℝ := fun ω => ∑ k : Fin n, mdaXiT M n k ω
  let Vttot : Ω → ℝ := fun ω => ∑ k : Fin n, mdaSigmaTSq M n k ω
  let LtSum : Ω → ℝ := fun ω => ∑ k : Fin n, mdaLt M ε n k ω
  have hSt_last : ∀ ω, mdaStPart M n (Fin.last n) ω = Sttot ω := fun ω => by
    dsimp only [mdaStPart, Sttot]; congr 1; ext k; simp [Fin.is_lt]
  have hVt_last : ∀ ω, mdaVtPart M n (Fin.last n) ω = Vttot ω := fun ω => by
    dsimp only [mdaVtPart, Vttot]; congr 1; ext k; simp [Fin.is_lt]
  have hSt_sm : StronglyMeasurable Sttot :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ => (mdaXiT_sm M n k).mono (M.le_ambient n _)
  have hVt_sm : StronglyMeasurable Vttot :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ => (mdaSigmaTSq_sm M n k).mono (M.le_ambient n _)
  have hLtSum_int : Integrable LtSum μ :=
    integrable_finset_sum _ fun k _ => integrable_condExp
  -- Algebraic splitting of `e^{i t Sttot} - e^{-t²/2}`.
  have hsplit_pt : ∀ ω,
      Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) -
        Complex.exp (-((t : ℂ) ^ 2 / 2)) =
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * (mdaZ M t n (Fin.last n) ω - 1) +
      Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) *
        ((1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) : ℝ) : ℂ) := fun ω => by
    dsimp only [mdaZ]
    rw [hSt_last ω, hVt_last ω]
    have h1 : Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (((t : ℂ) * (Sttot ω : ℂ)) * Complex.I +
          (((t ^ 2 / 2 * Vttot ω : ℝ) : ℂ))) =
        Complex.exp (((t : ℂ) * (Sttot ω : ℂ)) * Complex.I) *
          Complex.exp (((t ^ 2 / 2 * (Vttot ω - 1) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_sub, mul_one, h1, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
      mul_sub, mul_one]
    ring
  have hSt_e_int :
      Integrable (fun ω => Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I)) μ := by
    have hc : Continuous (fun x : ℝ => Complex.exp (((t : ℂ) * (x : ℂ)) * Complex.I)) := by fun_prop
    exact Integrable.of_bound (hc.comp_aestronglyMeasurable hSt_sm.aestronglyMeasurable) 1
      (ae_of_all _ fun ω => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hterm2_int : Integrable (fun ω =>
      Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) *
        ((1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) : ℝ) : ℂ)) μ := by
    have hc1 : Continuous (fun x : ℝ => Complex.exp (((t : ℂ) * (x : ℂ)) * Complex.I)) := by
      fun_prop
    have hc2 : Continuous (fun y : ℝ => ((1 - Real.exp (t ^ 2 / 2 * (y - 1)) : ℝ) : ℂ)) := by
      fun_prop
    refine Integrable.of_bound
      ((hc1.comp_aestronglyMeasurable hSt_sm.aestronglyMeasurable).mul
        (hc2.comp_aestronglyMeasurable hVt_sm.aestronglyMeasurable))
      (1 + Real.exp (t ^ 2 / 2)) ?_
    filter_upwards [mdaVtPart_bounds M n] with ω hω
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hVle : Vttot ω ≤ 2 := by simpa [hVt_last] using (hω (Fin.last n)).2
    have hexp_le : Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) ≤ Real.exp (t ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have : Vttot ω - 1 ≤ 1 := by linarith
      nlinarith [sq_nonneg t]
    calc
      |1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1))|
        ≤ |1| + |Real.exp (t ^ 2 / 2 * (Vttot ω - 1))| := abs_sub _ _
      _ = 1 + Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) := by
          rw [abs_one, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 + Real.exp (t ^ 2 / 2) := by linarith
  have hterm1_int : Integrable (fun ω =>
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * (mdaZ M t n (Fin.last n) ω - 1)) μ :=
    ((mdaZ_int M t n (Fin.last n)).sub (integrable_const 1)).const_mul _
  have hint_split :
      (∫ ω, Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) ∂μ) -
        Complex.exp (-((t : ℂ) ^ 2 / 2)) =
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * (∫ ω, (mdaZ M t n (Fin.last n) ω - 1) ∂μ) +
      ∫ ω, Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) *
        ((1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) : ℝ) : ℂ) ∂μ := by
    have h1 : (∫ ω, Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) ∂μ) -
        Complex.exp (-((t : ℂ) ^ 2 / 2)) =
        ∫ ω, (Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) -
          Complex.exp (-((t : ℂ) ^ 2 / 2))) ∂μ := by
      rw [integral_sub hSt_e_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h1]
    simp_rw [hsplit_pt]
    rw [integral_add hterm1_int hterm2_int]
    congr 1
    exact integral_const_mul (Complex.exp (-((t : ℂ) ^ 2 / 2)))
      (fun ω => mdaZ M t n (Fin.last n) ω - 1)
  -- Bound `∑ k, ∫ σ̃²_{n,k} ≤ 2`.
  have hσt_sum_le : (∑ k : Fin n, ∫ ω, mdaSigmaTSq M n k ω ∂μ) ≤ 2 := by
    rw [← integral_finset_sum _ fun k _ => mdaSigmaTSq_int M n k]
    calc
      ∫ ω, Vttot ω ∂μ ≤ ∫ _ : Ω, (2 : ℝ) ∂μ :=
        integral_mono_ae (integrable_finset_sum _ fun k _ => mdaSigmaTSq_int M n k)
          (integrable_const 2) (by
            filter_upwards [mdaVtPart_bounds M n] with ω hω
            simpa [hVt_last] using (hω (Fin.last n)).2)
      _ = 2 := by rw [integral_const, probReal_univ, one_smul]
  -- Bound `∑ k, ∫ σ̃⁴_{n,k} ≤ 2 ε² + 2 ∫ LtSum`.
  have hσtsq_sum_le :
      (∑ k : Fin n, ∫ ω, (mdaSigmaTSq M n k ω) ^ 2 ∂μ) ≤ 2 * ε ^ 2 + 2 * (∫ ω, LtSum ω ∂μ) := by
    have hσt_le_eps : ∀ k : Fin n,
        mdaSigmaTSq M n k ≤ᵐ[μ] fun ω => ε ^ 2 + mdaLt M ε n k ω := fun k => by
      have hpt : (fun ω => (mdaXiT M n k ω) ^ 2) ≤ᵐ[μ]
          fun ω => ε ^ 2 + (if ε < |mdaXiT M n k ω| then (mdaXiT M n k ω) ^ 2 else 0) :=
        ae_of_all _ fun ω => by
          dsimp only
          by_cases h : ε < |mdaXiT M n k ω|
          · rw [if_pos h]; linarith [sq_nonneg ε]
          · rw [if_neg h, add_zero]
            push Not at h
            have : |mdaXiT M n k ω| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
            simpa [sq_abs] using this
      have hmono := condExp_mono (m := M.ℱ n k.castSucc) (mdaXiT_sq_int M n k)
        ((integrable_const (ε ^ 2)).add (mdaLt_term_int M ε n k)) hpt
      have hadd := condExp_add (integrable_const (ε ^ 2)) (mdaLt_term_int M ε n k)
        (M.ℱ n k.castSucc)
      have hconst : μ[fun _ : Ω => ε ^ 2 | M.ℱ n k.castSucc] = fun _ => ε ^ 2 :=
        condExp_const (M.le_ambient n _) (ε ^ 2)
      filter_upwards [mdaXiT_sq_condExp M n k, hmono, hadd] with ω hsq hm ha
      simp only [Pi.add_apply] at ha
      rw [← hsq]; exact hm.trans_eq (by rw [ha, hconst]; rfl)
    have hLt_nn : ∀ k : Fin n, 0 ≤ᵐ[μ] mdaLt M ε n k := fun k =>
      condExp_nonneg (ae_of_all _ fun ω => by dsimp only; split_ifs <;> positivity)
    rw [← integral_finset_sum _ fun k _ => mdaSigmaTSq_sq_int M n k]
    have hpt_sum : (fun ω => ∑ k : Fin n, (mdaSigmaTSq M n k ω) ^ 2) ≤ᵐ[μ]
        fun ω => 2 * ε ^ 2 + 2 * LtSum ω := by
      filter_upwards [ae_all_iff.mpr hσt_le_eps, ae_all_iff.mpr hLt_nn,
        mdaVtPart_bounds M n, ae_all_iff.mpr (mdaSigmaTSq_bounds M n)] with ω heps hLnn hVt hσb
      have hLsum_nn : 0 ≤ LtSum ω := Finset.sum_nonneg fun k _ => hLnn k
      have hVle2 : Vttot ω ≤ 2 := by simpa [hVt_last] using (hVt (Fin.last n)).2
      calc
        ∑ k : Fin n, (mdaSigmaTSq M n k ω) ^ 2
          ≤ ∑ k : Fin n, (ε ^ 2 + LtSum ω) * mdaSigmaTSq M n k ω := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hLk_le : mdaLt M ε n k ω ≤ LtSum ω :=
              Finset.single_le_sum (fun j _ => hLnn j) (Finset.mem_univ k)
            have hk_le : mdaSigmaTSq M n k ω ≤ ε ^ 2 + LtSum ω := (heps k).trans (by linarith)
            rw [sq]
            exact mul_le_mul_of_nonneg_right hk_le (hσb k).1
        _ = (ε ^ 2 + LtSum ω) * Vttot ω := by rw [← Finset.mul_sum]
        _ ≤ (ε ^ 2 + LtSum ω) * 2 := mul_le_mul_of_nonneg_left hVle2 (by positivity)
        _ = 2 * ε ^ 2 + 2 * LtSum ω := by ring
    calc
      ∫ ω, (∑ k : Fin n, (mdaSigmaTSq M n k ω) ^ 2) ∂μ
        ≤ ∫ ω, (2 * ε ^ 2 + 2 * LtSum ω) ∂μ :=
          integral_mono_ae (integrable_finset_sum _ fun k _ => mdaSigmaTSq_sq_int M n k)
            ((integrable_const _).add (hLtSum_int.const_mul 2)) hpt_sum
      _ = 2 * ε ^ 2 + 2 * (∫ ω, LtSum ω ∂μ) := by
          rw [integral_add (integrable_const _) (hLtSum_int.const_mul 2),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  -- Telescope `Z (Fin.last n) - 1`.
  have hZ_diff_bound :
      ‖∫ ω, (mdaZ M t n (Fin.last n) ω - 1) ∂μ‖ ≤
      Real.exp (t ^ 2) *
        ((|t| ^ 3 * ε / 3 + t ^ 4 * ε ^ 2 / 4) +
         (t ^ 2 + t ^ 4 / 4) * (∫ ω, LtSum ω ∂μ)) := by
    have htele : ∀ ω, mdaZ M t n (Fin.last n) ω - 1 =
        ∑ k : Fin n, (mdaZ M t n k.succ ω - mdaZ M t n k.castSucc ω) := fun ω => by
      have hZ0 : mdaZ M t n 0 ω = 1 := by dsimp only [mdaZ, mdaStPart, mdaVtPart]; simp
      rw [← hZ0]
      exact (fin_sum_sub_telescope (fun m => mdaZ M t n m ω)).symm
    have hint_sum : ∫ ω, (mdaZ M t n (Fin.last n) ω - 1) ∂μ =
        ∑ k : Fin n, ∫ ω, (mdaZ M t n k.succ ω - mdaZ M t n k.castSucc ω) ∂μ := by
      simp_rw [htele]
      exact integral_finset_sum _ fun k _ => (mdaZ_int M t n k.succ).sub (mdaZ_int M t n k.castSucc)
    rw [hint_sum]
    have hLt_sum_eq : (∑ k : Fin n, ∫ ω, mdaLt M ε n k ω ∂μ) = ∫ ω, LtSum ω ∂μ :=
      (integral_finset_sum _ fun k _ => integrable_condExp).symm
    calc
      ‖∑ k : Fin n, ∫ ω, (mdaZ M t n k.succ ω - mdaZ M t n k.castSucc ω) ∂μ‖
        ≤ ∑ k : Fin n, ‖∫ ω, (mdaZ M t n k.succ ω - mdaZ M t n k.castSucc ω) ∂μ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin n, Real.exp (t ^ 2) *
            ((|t| ^ 3 * ε / 6) * (∫ ω, mdaSigmaTSq M n k ω ∂μ) +
             t ^ 2 * (∫ ω, mdaLt M ε n k ω ∂μ) +
             (t ^ 4 / 8) * (∫ ω, (mdaSigmaTSq M n k ω) ^ 2 ∂μ)) :=
          Finset.sum_le_sum fun k _ => mda_telescoping_step_bound M t hε n k
      _ = Real.exp (t ^ 2) *
            ((|t| ^ 3 * ε / 6) * (∑ k : Fin n, ∫ ω, mdaSigmaTSq M n k ω ∂μ) +
             t ^ 2 * (∑ k : Fin n, ∫ ω, mdaLt M ε n k ω ∂μ) +
             (t ^ 4 / 8) * (∑ k : Fin n, ∫ ω, (mdaSigmaTSq M n k ω) ^ 2 ∂μ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (t ^ 2) *
            ((|t| ^ 3 * ε / 6) * 2 +
             t ^ 2 * (∫ ω, LtSum ω ∂μ) +
             (t ^ 4 / 8) * (2 * ε ^ 2 + 2 * (∫ ω, LtSum ω ∂μ))) := by
          rw [hLt_sum_eq]
          have h1 : (|t| ^ 3 * ε / 6) * (∑ k : Fin n, ∫ ω, mdaSigmaTSq M n k ω ∂μ) ≤
              (|t| ^ 3 * ε / 6) * 2 := mul_le_mul_of_nonneg_left hσt_sum_le (by positivity)
          have h2 : (t ^ 4 / 8) * (∑ k : Fin n, ∫ ω, (mdaSigmaTSq M n k ω) ^ 2 ∂μ) ≤
              (t ^ 4 / 8) * (2 * ε ^ 2 + 2 * (∫ ω, LtSum ω ∂μ)) :=
            mul_le_mul_of_nonneg_left hσtsq_sum_le (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp (t ^ 2) *
            ((|t| ^ 3 * ε / 3 + t ^ 4 * ε ^ 2 / 4) +
             (t ^ 2 + t ^ 4 / 4) * (∫ ω, LtSum ω ∂μ)) := by ring
  have hterm2_bound :
      ‖∫ ω, Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) *
          ((1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) : ℝ) : ℂ) ∂μ‖ ≤
      ∫ ω, |1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1))| ∂μ := by
    calc
      ‖∫ ω, Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) *
          ((1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) : ℝ) : ℂ) ∂μ‖
        ≤ ∫ ω, ‖Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) *
            ((1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) : ℝ) : ℂ)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ ω, |1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1))| ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          dsimp only
          rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
  have hnorm_exp_neg : ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-(t ^ 2 / 2)) := by
    have : -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal]
  have hexp_mul : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2) = Real.exp (t ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hint_split]
  calc
    ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (∫ ω, (mdaZ M t n (Fin.last n) ω - 1) ∂μ) +
        ∫ ω, Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) *
          ((1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) : ℝ) : ℂ) ∂μ‖
      ≤ ‖Complex.exp (-((t : ℂ) ^ 2 / 2)) * (∫ ω, (mdaZ M t n (Fin.last n) ω - 1) ∂μ)‖ +
        ‖∫ ω, Complex.exp (((t : ℂ) * (Sttot ω : ℝ)) * Complex.I) *
          ((1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1)) : ℝ) : ℂ) ∂μ‖ :=
        norm_add_le _ _
    _ ≤ Real.exp (-(t ^ 2 / 2)) * (Real.exp (t ^ 2) *
          ((|t| ^ 3 * ε / 3 + t ^ 4 * ε ^ 2 / 4) +
           (t ^ 2 + t ^ 4 / 4) * (∫ ω, LtSum ω ∂μ))) +
        (∫ ω, |1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1))| ∂μ) := by
        rw [norm_mul, hnorm_exp_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left hZ_diff_bound (Real.exp_pos _).le) hterm2_bound
    _ = Real.exp (t ^ 2 / 2) * (|t| ^ 3 * ε / 3 + t ^ 4 * ε ^ 2 / 4) +
        Real.exp (t ^ 2 / 2) * (t ^ 2 + t ^ 4 / 4) * (∫ ω, LtSum ω ∂μ) +
        (∫ ω, |1 - Real.exp (t ^ 2 / 2 * (Vttot ω - 1))| ∂μ) := by
        rw [← mul_assoc, hexp_mul]; ring

end TruncatedArray

/-! ### 5. Main Theorem: Proof of Hall–Heyde (1980, Corollary 3.1) -/

section MainProof

/-- **Pointwise characteristic-function convergence for Hall–Heyde Corollary 3.1**:
under the conditional variance and conditional Lindeberg conditions,
`E[exp(i t ∑_k ξ_{n,k})] → exp(-t²/2)` for every `t ∈ ℝ`. -/
theorem hallHeyde_charFun_tendsto
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : MartingaleDifferenceArray μ)
    (hVar : TendstoInMeasure μ
      (fun n ω => ∑ i : Fin n,
        (μ[fun ω' => (M.ξ n i ω') ^ 2 | M.ℱ n i.castSucc] ω))
      atTop (fun _ => (1 : ℝ)))
    (hLind : ∀ ε : ℝ, 0 < ε →
      TendstoInMeasure μ
        (fun n ω => ∑ i : Fin n,
          (μ[fun ω' =>
              if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
            M.ℱ n i.castSucc] ω))
        atTop (fun _ => (0 : ℝ)))
    (t : ℝ) :
    Tendsto
      (fun n => ∫ ω, Complex.exp (((t : ℂ) * (∑ i : Fin n, M.ξ n i ω : ℝ)) * Complex.I) ∂μ)
      atTop (𝓝 (Complex.exp (-((t : ℂ) ^ 2 / 2)))) := by
  let Vtot : ℕ → Ω → ℝ := fun n ω => ∑ k : Fin n, mdaSigmaSq M n k ω
  let Vttot : ℕ → Ω → ℝ := fun n ω => ∑ k : Fin n, mdaSigmaTSq M n k ω
  let Stot : ℕ → Ω → ℝ := fun n ω => ∑ k : Fin n, M.ξ n k ω
  let Sttot : ℕ → Ω → ℝ := fun n ω => ∑ k : Fin n, mdaXiT M n k ω
  have hVt_last : ∀ n ω, mdaVtPart M n (Fin.last n) ω = Vttot n ω := fun n ω => by
    dsimp only [mdaVtPart, Vttot]; congr 1; ext k; simp [Fin.is_lt]
  -- `{Vtot n > 2}` has probability `→ 0`.
  have hV_gt_two : Tendsto (fun n => μ {ω | 2 < Vtot n ω}) atTop (𝓝 0) := by
    have h1 := (tendstoInMeasure_iff_dist).mp hVar 1 one_pos
    refine tendsto_ennreal_zero_of_le (fun n => measure_mono fun ω hω => ?_) h1
    have hgt : 2 < Vtot n ω := hω
    rw [Set.mem_setOf_eq, Real.dist_eq]
    have : 1 ≤ Vtot n ω - 1 := by linarith
    exact this.trans (le_abs_self _)
  -- Truncated and original arrays agree a.e. on `{Vtot ≤ 2}`.
  have hagree : ∀ n, ∀ᵐ ω ∂μ, Vtot n ω ≤ 2 →
      Sttot n ω = Stot n ω ∧ Vttot n ω = Vtot n ω := fun n => by
    have hall : ∀ᵐ ω ∂μ, ∀ k : Fin n, 0 ≤ mdaSigmaSq M n k ω :=
      ae_all_iff.mpr fun k => condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    filter_upwards [hall] with ω hω hle
    have hind_one : ∀ k : Fin n, mdaInd M n k ω = 1 := fun k => by
      dsimp only [mdaInd]
      rw [if_pos]
      calc
        mdaVpart M n k.succ ω ≤ Vtot n ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hω j
        _ ≤ 2 := hle
    constructor
    · exact Finset.sum_congr rfl fun k _ => by dsimp only [mdaXiT]; rw [hind_one k, one_mul]
    · exact Finset.sum_congr rfl fun k _ => by dsimp only [mdaSigmaTSq]; rw [hind_one k, one_mul]
  -- `Vttot →ᵖ 1`.
  have hVttot_one : TendstoInMeasure μ Vttot atTop (fun _ => (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist]
    intro η hη
    have hVη := (tendstoInMeasure_iff_dist).mp hVar η hη
    have hsum : Tendsto (fun n => μ {ω | 2 < Vtot n ω} + μ {ω | η ≤ dist (Vtot n ω) 1})
        atTop (𝓝 0) := by
      simpa using hV_gt_two.add hVη
    refine tendsto_ennreal_zero_of_le (fun n => ?_) hsum
    have hne_ae : μ {ω | ¬ (Vtot n ω ≤ 2 → Sttot n ω = Stot n ω ∧ Vttot n ω = Vtot n ω)} = 0 :=
      ae_iff.mp (hagree n)
    have hsub : {ω | η ≤ dist (Vttot n ω) 1} ⊆
        {ω | ¬ (Vtot n ω ≤ 2 → Sttot n ω = Stot n ω ∧ Vttot n ω = Vtot n ω)} ∪
        ({ω | 2 < Vtot n ω} ∪ {ω | η ≤ dist (Vtot n ω) 1}) := fun ω hω => by
      by_cases hA : Vtot n ω ≤ 2 → Sttot n ω = Stot n ω ∧ Vttot n ω = Vtot n ω
      · right
        by_cases h2 : 2 < Vtot n ω
        · left; exact h2
        · right
          push Not at h2
          simpa [(hA h2).2] using hω
      · left; exact hA
    calc
      μ {ω | η ≤ dist (Vttot n ω) 1}
        ≤ μ ({ω | ¬ (Vtot n ω ≤ 2 → Sttot n ω = Stot n ω ∧ Vttot n ω = Vtot n ω)} ∪
            ({ω | 2 < Vtot n ω} ∪ {ω | η ≤ dist (Vtot n ω) 1})) := measure_mono hsub
      _ ≤ μ {ω | ¬ (Vtot n ω ≤ 2 → Sttot n ω = Stot n ω ∧ Vttot n ω = Vtot n ω)} +
          μ ({ω | 2 < Vtot n ω} ∪ {ω | η ≤ dist (Vtot n ω) 1}) := measure_union_le _ _
      _ ≤ 0 + (μ {ω | 2 < Vtot n ω} + μ {ω | η ≤ dist (Vtot n ω) 1}) := by
          rw [hne_ae]; exact add_le_add le_rfl (measure_union_le _ _)
      _ = μ {ω | 2 < Vtot n ω} + μ {ω | η ≤ dist (Vtot n ω) 1} := zero_add _
  -- Part A: `‖E[e^{i t Stot}] - E[e^{i t Sttot}]‖ → 0`.
  have hS_diff : Tendsto
      (fun n => ‖(∫ ω, Complex.exp (((t : ℂ) * (Stot n ω : ℝ)) * Complex.I) ∂μ) -
        (∫ ω, Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I) ∂μ)‖)
      atTop (𝓝 0) := by
    have h2V : Tendsto (fun n => 2 * μ.real {ω | 2 < Vtot n ω}) atTop (𝓝 0) := by
      have htoReal : Tendsto (fun n => μ.real {ω | 2 < Vtot n ω}) atTop (𝓝 0) := by
        simpa [Measure.real] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hV_gt_two
      simpa using htoReal.const_mul 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2V
    have hS_sm : StronglyMeasurable (Stot n) :=
      Finset.stronglyMeasurable_fun_sum _ fun k _ => (M.adapted n k).mono (M.le_ambient n _)
    have hSt_sm : StronglyMeasurable (Sttot n) :=
      Finset.stronglyMeasurable_fun_sum _ fun k _ => (mdaXiT_sm M n k).mono (M.le_ambient n _)
    have hcont_e : Continuous (fun x : ℝ => Complex.exp (((t : ℂ) * (x : ℂ)) * Complex.I)) := by
      fun_prop
    have hint1 : Integrable (fun ω => Complex.exp (((t : ℂ) * (Stot n ω : ℝ)) * Complex.I)) μ :=
      Integrable.of_bound (hcont_e.comp_aestronglyMeasurable hS_sm.aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have hint2 : Integrable (fun ω => Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I)) μ :=
      Integrable.of_bound (hcont_e.comp_aestronglyMeasurable hSt_sm.aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    rw [← integral_sub hint1 hint2]
    set B : Set Ω := {ω | 2 < Vtot n ω}
    have hB_meas : MeasurableSet B := by
      have hV_sm : StronglyMeasurable (Vtot n) :=
        Finset.stronglyMeasurable_fun_sum _ fun k _ =>
          (stronglyMeasurable_condExp (m := M.ℱ n k.castSucc)).mono (M.le_ambient n _)
      exact hV_sm.measurable measurableSet_Ioi
    have hpt : (fun ω => ‖Complex.exp (((t : ℂ) * (Stot n ω : ℝ)) * Complex.I) -
        Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I)‖) ≤ᵐ[μ]
        B.indicator (fun _ => (2 : ℝ)) := by
      filter_upwards [hagree n] with ω hω
      by_cases hB : ω ∈ B
      · simp only [Set.indicator_of_mem hB]
        calc
          ‖Complex.exp (((t : ℂ) * (Stot n ω : ℝ)) * Complex.I) -
              Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I)‖
            ≤ ‖Complex.exp (((t : ℂ) * (Stot n ω : ℝ)) * Complex.I)‖ +
              ‖Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
                Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
          _ = 2 := by norm_num
      · simp only [Set.indicator_of_notMem hB]
        rw [(hω (not_lt.mp hB)).1, sub_self, norm_zero]
    calc
      ‖∫ ω, (Complex.exp (((t : ℂ) * (Stot n ω : ℝ)) * Complex.I) -
          Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I)) ∂μ‖
        ≤ ∫ ω, ‖Complex.exp (((t : ℂ) * (Stot n ω : ℝ)) * Complex.I) -
            Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, B.indicator (fun _ => (2 : ℝ)) ω ∂μ :=
          integral_mono_ae (hint1.sub hint2).norm ((integrable_const 2).indicator hB_meas) hpt
      _ = 2 * μ.real B := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm]
  -- Part B: `‖E[e^{i t Sttot}] - e^{-t²/2}‖ → 0`.
  have hSt_tendsto : Tendsto
      (fun n => ‖(∫ ω, Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I) ∂μ) -
        Complex.exp (-((t : ℂ) ^ 2 / 2))‖)
      atTop (𝓝 0) := by
    have hV_exp_zero : Tendsto
        (fun n => ∫ ω, |1 - Real.exp (t ^ 2 / 2 * (Vttot n ω - 1))| ∂μ) atTop (𝓝 0) :=
      tendsto_integral_exp_sub_one_of_tendstoInMeasure_one t
        (fun n => Finset.stronglyMeasurable_fun_sum _ fun k _ =>
          (mdaSigmaTSq_sm M n k).mono (M.le_ambient n _))
        (fun n => by
          filter_upwards [mdaVtPart_bounds M n] with ω hω
          simpa [hVt_last] using (hω (Fin.last n)).1)
        (fun n => by
          filter_upwards [mdaVtPart_bounds M n] with ω hω
          simpa [hVt_last] using (hω (Fin.last n)).2)
        hVttot_one
    rw [Metric.tendsto_atTop]
    intro η hη
    set Cη : ℝ := Real.exp (t ^ 2 / 2) * (|t| ^ 3 / 3 + t ^ 4 / 4) + 1
    have hCη_pos : 0 < Cη := by positivity
    set ε : ℝ := min 1 ((η / 2) / Cη)
    have hε_pos : 0 < ε := lt_min one_pos (div_pos (by linarith) hCη_pos)
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    have hε_small : Real.exp (t ^ 2 / 2) * (|t| ^ 3 * ε / 3 + t ^ 4 * ε ^ 2 / 4) < η / 2 := by
      have hε_sq : ε ^ 2 ≤ ε := by nlinarith
      have hle1 : Real.exp (t ^ 2 / 2) * (|t| ^ 3 * ε / 3 + t ^ 4 * ε ^ 2 / 4) ≤
          Real.exp (t ^ 2 / 2) * (|t| ^ 3 / 3 + t ^ 4 / 4) * ε := by
        have : |t| ^ 3 * ε / 3 + t ^ 4 * ε ^ 2 / 4 ≤ (|t| ^ 3 / 3 + t ^ 4 / 4) * ε := by
          nlinarith [sq_nonneg (t ^ 2)]
        have hexp_nn : 0 ≤ Real.exp (t ^ 2 / 2) := (Real.exp_pos _).le
        nlinarith
      have hle2 : ε ≤ (η / 2) / Cη := min_le_right _ _
      have hlt3 : Real.exp (t ^ 2 / 2) * (|t| ^ 3 / 3 + t ^ 4 / 4) < Cη := by
        dsimp only [Cη]; linarith
      calc
        Real.exp (t ^ 2 / 2) * (|t| ^ 3 * ε / 3 + t ^ 4 * ε ^ 2 / 4)
          ≤ Real.exp (t ^ 2 / 2) * (|t| ^ 3 / 3 + t ^ 4 / 4) * ε := hle1
        _ < Cη * ε := mul_lt_mul_of_pos_right hlt3 hε_pos
        _ ≤ Cη * ((η / 2) / Cη) := mul_le_mul_of_nonneg_left hle2 hCη_pos.le
        _ = η / 2 := by field_simp [hCη_pos.ne']
    let LtSum : ℕ → Ω → ℝ := fun n ω => ∑ k : Fin n, mdaLt M ε n k ω
    have hL_int_term : ∀ n (k : Fin n),
        Integrable (fun ω => if ε < |M.ξ n k ω| then (M.ξ n k ω) ^ 2 else 0) μ := fun n k => by
      have hset : MeasurableSet {ω | ε < |M.ξ n k ω|} :=
        ((M.adapted n k).mono (M.le_ambient n _)).norm.measurable measurableSet_Ioi
      have heq : (fun ω => if ε < |M.ξ n k ω| then (M.ξ n k ω) ^ 2 else 0) =
          {ω | ε < |M.ξ n k ω|}.indicator (fun ω => (M.ξ n k ω) ^ 2) := by
        ext ω; simp [Set.indicator]
      rw [heq]
      exact (M.memLp_two n k).integrable_sq.indicator hset
    have hLt_nn : ∀ n (k : Fin n), 0 ≤ᵐ[μ] mdaLt M ε n k := fun n k =>
      condExp_nonneg (ae_of_all _ fun ω => by dsimp only; split_ifs <;> positivity)
    have hLt_le_σt : ∀ n (k : Fin n), mdaLt M ε n k ≤ᵐ[μ] mdaSigmaTSq M n k := fun n k => by
      have hmono := condExp_mono (m := M.ℱ n k.castSucc) (mdaLt_term_int M ε n k)
        (mdaXiT_sq_int M n k)
        (ae_of_all _ fun ω => by dsimp only; split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      exact hmono.trans (mdaXiT_sq_condExp M n k).le
    have hLt_le_L : ∀ n (k : Fin n),
        mdaLt M ε n k ≤ᵐ[μ]
          μ[fun ω => if ε < |M.ξ n k ω| then (M.ξ n k ω) ^ 2 else 0 | M.ℱ n k.castSucc] :=
      fun n k => by
        refine condExp_mono (mdaLt_term_int M ε n k) (hL_int_term n k) (ae_of_all _ fun ω => ?_)
        dsimp only [mdaXiT, mdaInd]
        by_cases hV : mdaVpart M n k.succ ω ≤ 2
        · simp [hV]
        · simp only [if_neg hV, zero_mul, abs_zero, not_lt.mpr hε_pos.le, ↓reduceIte]
          split_ifs <;> positivity
    have hLtSum_L1 : Tendsto (fun n => ∫ ω, LtSum n ω ∂μ) atTop (𝓝 0) := by
      refine tendsto_integral_of_tendstoInMeasure_of_bound (M := 2) (by norm_num)
        (fun n => Finset.stronglyMeasurable_fun_sum _ fun k _ =>
          (stronglyMeasurable_condExp (m := M.ℱ n k.castSucc)).mono (M.le_ambient n _))
        (fun n => by
          filter_upwards [ae_all_iff.mpr (hLt_nn n)] with ω hω
          exact Finset.sum_nonneg fun k _ => hω k)
        (fun n => by
          filter_upwards [ae_all_iff.mpr (hLt_le_σt n), mdaVtPart_bounds M n] with ω h1 h2
          calc
            LtSum n ω ≤ Vttot n ω := Finset.sum_le_sum fun k _ => h1 k
            _ = mdaVtPart M n (Fin.last n) ω := (hVt_last n ω).symm
            _ ≤ 2 := (h2 (Fin.last n)).2)
        (fun n => integrable_finset_sum _ fun k _ => integrable_condExp) ?_
      rw [tendstoInMeasure_iff_dist]
      intro δ hδ
      have hLδ := (tendstoInMeasure_iff_dist).mp (hLind ε hε_pos) δ hδ
      refine tendsto_ennreal_zero_of_le (fun n => ?_) hLδ
      have hae : ∀ᵐ ω ∂μ, 0 ≤ LtSum n ω ∧
          LtSum n ω ≤ ∑ k : Fin n,
            μ[fun ω' => if ε < |M.ξ n k ω'| then (M.ξ n k ω') ^ 2 else 0 |
              M.ℱ n k.castSucc] ω := by
        filter_upwards [ae_all_iff.mpr (hLt_nn n), ae_all_iff.mpr (hLt_le_L n)] with ω h1 h2
        exact ⟨Finset.sum_nonneg fun k _ => h1 k, Finset.sum_le_sum fun k _ => h2 k⟩
      set Ebad : Set Ω := {ω | ¬ (0 ≤ LtSum n ω ∧
          LtSum n ω ≤ ∑ k : Fin n,
            μ[fun ω' => if ε < |M.ξ n k ω'| then (M.ξ n k ω') ^ 2 else 0 |
              M.ℱ n k.castSucc] ω)}
      have hbad : μ Ebad = 0 := ae_iff.mp hae
      have hsub : {ω | δ ≤ dist (LtSum n ω) 0} ⊆
          Ebad ∪ {ω | δ ≤ dist (∑ k : Fin n,
            μ[fun ω' => if ε < |M.ξ n k ω'| then (M.ξ n k ω') ^ 2 else 0 |
              M.ℱ n k.castSucc] ω) 0} := fun ω hω => by
        by_cases hE : ω ∈ Ebad
        · left; exact hE
        · right
          have hgood : 0 ≤ LtSum n ω ∧
              LtSum n ω ≤ ∑ k : Fin n,
                μ[fun ω' => if ε < |M.ξ n k ω'| then (M.ξ n k ω') ^ 2 else 0 |
                  M.ℱ n k.castSucc] ω := not_not.mp hE
          simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] at hω ⊢
          rw [abs_of_nonneg hgood.1] at hω
          exact (hω.trans hgood.2).trans (le_abs_self _)
      calc
        μ {ω | δ ≤ dist (LtSum n ω) 0}
          ≤ μ (Ebad ∪ _) := measure_mono hsub
        _ ≤ μ Ebad + μ _ := measure_union_le _ _
        _ = μ _ := by rw [hbad, zero_add]
    have hrem_zero : Tendsto (fun n =>
        Real.exp (t ^ 2 / 2) * (t ^ 2 + t ^ 4 / 4) * (∫ ω, LtSum n ω ∂μ) +
        (∫ ω, |1 - Real.exp (t ^ 2 / 2 * (Vttot n ω - 1))| ∂μ)) atTop (𝓝 0) := by
      simpa using (hLtSum_L1.const_mul (Real.exp (t ^ 2 / 2) * (t ^ 2 + t ^ 4 / 4))).add hV_exp_zero
    have hev := (tendsto_order.mp hrem_zero).2 (η / 2) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith [mda_trunc_charFun_bound M t hε_pos n, hN n hn]
  -- Part C: Triangle inequality.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using hS_diff.add hSt_tendsto)
  have htri :
      (∫ ω, Complex.exp (((t : ℂ) * (Stot n ω : ℝ)) * Complex.I) ∂μ) -
        Complex.exp (-((t : ℂ) ^ 2 / 2)) =
      ((∫ ω, Complex.exp (((t : ℂ) * (Stot n ω : ℝ)) * Complex.I) ∂μ) -
        (∫ ω, Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I) ∂μ)) +
      ((∫ ω, Complex.exp (((t : ℂ) * (Sttot n ω : ℝ)) * Complex.I) ∂μ) -
        Complex.exp (-((t : ℂ) ^ 2 / 2))) := by ring
  rw [htri]
  exact norm_add_le _ _

/-- **Hall–Heyde (1980, Corollary 3.1) / Dvoretzky (1972, Theorem 2.2) — Unconditionally Proved**:
every square-integrable scalar martingale difference array satisfying conditional variance
convergence to `1` and the conditional Lindeberg condition converges in distribution to
`N(0, 1)`. -/
theorem hallHeydeCorollary31 {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    HallHeydeCorollary31 μ := by
  intro M hVar hLind
  have hS_meas : ∀ n, AEMeasurable (fun ω => ∑ i : Fin n, M.ξ n i ω) μ := fun n =>
    (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (M.adapted n i).mono (M.le_ambient n _)).aemeasurable
  refine HansenEconometrics.TendstoInDistribution.of_tendsto_charFun hS_meas aemeasurable_id
    fun t => ?_
  have hchar_n : ∀ n,
      charFun (μ.map (fun ω => ∑ i : Fin n, M.ξ n i ω)) t =
      ∫ ω, Complex.exp (((t : ℂ) * (∑ i : Fin n, M.ξ n i ω : ℝ)) * Complex.I) ∂μ := fun n => by
    rw [charFun_apply_real, integral_map (hS_meas n) (by fun_prop)]
  have hchar_lim :
      charFun ((gaussianReal 0 1).map (id : ℝ → ℝ)) t = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    rw [Measure.map_id, charFun_gaussianReal]
    simp
  simp_rw [hchar_n, hchar_lim]
  exact hallHeyde_charFun_tendsto M hVar hLind t

end MainProof

end FixedEffects
