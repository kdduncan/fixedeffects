import FixedEffects.AsymptoticNormality
import FixedEffects.MatrixPerturbation

/-!
# Theorem 4.2 (`thrm:FnormFeas`): Feasible GLS `F`-Test

Formalizes Theorem 4.2 of *Linear hypothesis tests over fixed effects with serially
correlated panels*:

* **Deterministic Cumulant-Variance Perturbation Bound** (`abs_quadFormCumulantVar_sub_le`):
  Exact Cauchy–Schwarz / Frobenius bound on
  `|quadFormCumulantVar μ4_1 A q - quadFormCumulantVar μ4_2 B q|`.
* **Variance Estimator Consistency** (`feasible_variance_consistent`):
  Proves `ν̂²_{feas} - ν²_{feas} →ᵖ 0` from `μ̂4 →ᵖ μ4`, `q⁻¹/² ‖P̂*_{feas} - P*_{feas}‖_F →ᵖ 0`,
  and `q⁻¹/² ‖P*_{feas}‖_F = O_p(1)` (Step 3 of Theorem 4.2).
* **Theorem 4.2(i)** (`theorem_4_2_part_i_feasible_gls_F_asymNorm`):
  Asymptotic normality `(q_n¹/² / ν̂_{feas,n}) (F_n(Σ̂) - 1) ⇒ N(0, 1)` under the
  explicit Hall–Heyde Corollary 3.1 hypothesis `hHH : HallHeydeCorollary31 μ`.
* **Theorem 4.2(ii)** (`theorem_4_2_part_ii_scalar_invariance`,
  `theorem_4_2_part_ii_blockDiag_spectralNorm_le`):
  Exact scalar invariance `F_n(c Σ̃) = F_n(Σ̃)` (so `σ̂_η²` cancels identically in AR(`p`) FGLS)
  and uniform spectral-norm bound for block-diagonal influence matrices `H_{n,ℓ}`.
* **Theorem 4.2(iii)** (`theorem_4_2_part_iii_negligible_first_stage`):
  When `q_n / n → 0`, first-stage estimation of `Ω` is asymptotically negligible:
  `ν²_{feas,n} - ν²_{F,n} →ᵖ 0`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix BigOperators Topology ENNReal
open Matrix HansenEconometrics

namespace FixedEffects

/-! ### Deterministic Cumulant-Variance Perturbation Bound -/

section VariancePerturbation

/-- Maximum absolute fourth-cumulant magnitude `max_{t,s,u,v} |κ*_{tsuv}|`. -/
def maxAbsCumulant {T : ℕ} (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T, |fourthCumulant μ4 t s u v|

/-- Total L¹ distance between two fourth-cumulant tensors. -/
def cumulantL1Dist {T : ℕ} (μ4₁ μ4₂ : Fin T → Fin T → Fin T → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
    |fourthCumulant μ4₁ t s u v - fourthCumulant μ4₂ t s u v|

lemma maxAbsCumulant_nonneg {T : ℕ} (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ) :
    0 ≤ maxAbsCumulant μ4 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma cumulantL1Dist_nonneg {T : ℕ} (μ4₁ μ4₂ : Fin T → Fin T → Fin T → Fin T → ℝ) :
    0 ≤ cumulantL1Dist μ4₁ μ4₂ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Deterministic perturbation bound for `quadFormCumulantVar`**:
for any symmetric `(nT) × (nT)` matrices `A, B`, fourth-moment tensors `μ4₁, μ4₂`, and `qR > 0`,
`|ν²(μ4₁, A, qR) - ν²(μ4₂, B, qR)| ≤ cumulantL1Dist μ4₁ μ4₂ · (qR⁻¹ ‖A‖_F²) +
  (maxAbsCumulant μ4₂ + 2) · qR⁻¹ √(‖A - B‖_F²) · (√(‖A‖_F²) + √(‖B‖_F²))`. -/
theorem abs_quadFormCumulantVar_sub_le {n T : ℕ}
    (μ4₁ μ4₂ : Fin T → Fin T → Fin T → Fin T → ℝ)
    {A B : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) {qR : ℝ} (hq : 0 < qR) :
    |quadFormCumulantVar μ4₁ A qR - quadFormCumulantVar μ4₂ B qR| ≤
      cumulantL1Dist μ4₁ μ4₂ * (qR⁻¹ * frobNormSq A) +
      (maxAbsCumulant μ4₂ + 2) *
        (qR⁻¹ * (Real.sqrt (frobNormSq (A - B)) *
          (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)))) := by
  have hqinv : 0 ≤ qR⁻¹ := inv_nonneg.mpr hq.le
  -- Bound `|∑ᵢ A_{ii,ts} A_{ii,uv}| ≤ frobNormSq A`.
  have hdiag_bound : ∀ t s u v : Fin T,
      |∑ i : Fin n, diagBlock A i t s * diagBlock A i u v| ≤ frobNormSq A := by
    intro t s u v
    have h0 := abs_diagBlock_prod_sub_le_frob A 0 t s u v
    have hB0 : ∀ i : Fin n, diagBlock (0 : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) i t s *
        diagBlock (0 : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) i u v = 0 := fun _ => by
      simp [diagBlock, blockEntry]
    have hf0 : frobNormSq (0 : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) = 0 := by
      simp [frobNormSq]
    simp only [hB0, Finset.sum_const_zero, sub_zero, hf0, Real.sqrt_zero, add_zero] at h0
    rwa [Real.mul_self_sqrt (frobNormSq_nonneg A)] at h0
  -- Split `quadFormCumulantVar μ4₁ A qR - quadFormCumulantVar μ4₂ B qR`.
  set S_A : Fin T → Fin T → Fin T → Fin T → ℝ :=
    fun t s u v => ∑ i : Fin n, diagBlock A i t s * diagBlock A i u v
  set S_B : Fin T → Fin T → Fin T → Fin T → ℝ :=
    fun t s u v => ∑ i : Fin n, diagBlock B i t s * diagBlock B i u v
  have hdiff_eq :
      quadFormCumulantVar μ4₁ A qR - quadFormCumulantVar μ4₂ B qR =
      qR⁻¹ * (∑ t, ∑ s, ∑ u, ∑ v,
        (fourthCumulant μ4₁ t s u v - fourthCumulant μ4₂ t s u v) * S_A t s u v) +
      qR⁻¹ * (∑ t, ∑ s, ∑ u, ∑ v,
        fourthCumulant μ4₂ t s u v * (S_A t s u v - S_B t s u v)) +
      2 * qR⁻¹ * ((A * A).trace - (B * B).trace) := by
    unfold quadFormCumulantVar
    have hsum :
        (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          fourthCumulant μ4₁ t s u v * S_A t s u v) -
        (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          fourthCumulant μ4₂ t s u v * S_B t s u v) =
        (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          (fourthCumulant μ4₁ t s u v - fourthCumulant μ4₂ t s u v) * S_A t s u v) +
        (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          fourthCumulant μ4₂ t s u v * (S_A t s u v - S_B t s u v)) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    dsimp only [S_A, S_B] at hsum ⊢
    linarith [congr_arg (fun x => qR⁻¹ * x) hsum]
  rw [hdiff_eq]
  -- Bound the three parts.
  have hP1 :
      |qR⁻¹ * ∑ t, ∑ s, ∑ u, ∑ v,
        (fourthCumulant μ4₁ t s u v - fourthCumulant μ4₂ t s u v) * S_A t s u v| ≤
      cumulantL1Dist μ4₁ μ4₂ * (qR⁻¹ * frobNormSq A) := by
    rw [abs_mul, abs_of_nonneg hqinv]
    have hsum_le :
        |∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          (fourthCumulant μ4₁ t s u v - fourthCumulant μ4₂ t s u v) * S_A t s u v| ≤
        cumulantL1Dist μ4₁ μ4₂ * frobNormSq A := by
      unfold cumulantL1Dist
      simp_rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdiag_bound t s u v) (abs_nonneg _)
    calc
      qR⁻¹ * |∑ t, ∑ s, ∑ u, ∑ v,
          (fourthCumulant μ4₁ t s u v - fourthCumulant μ4₂ t s u v) * S_A t s u v|
        ≤ qR⁻¹ * (cumulantL1Dist μ4₁ μ4₂ * frobNormSq A) :=
          mul_le_mul_of_nonneg_left hsum_le hqinv
      _ = cumulantL1Dist μ4₁ μ4₂ * (qR⁻¹ * frobNormSq A) := by ring
  set Fgap := Real.sqrt (frobNormSq (A - B)) *
      (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B))
  have hP2 :
      |qR⁻¹ * ∑ t, ∑ s, ∑ u, ∑ v,
        fourthCumulant μ4₂ t s u v * (S_A t s u v - S_B t s u v)| ≤
      maxAbsCumulant μ4₂ * (qR⁻¹ * Fgap) := by
    rw [abs_mul, abs_of_nonneg hqinv]
    have hsum_le :
        |∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          fourthCumulant μ4₂ t s u v * (S_A t s u v - S_B t s u v)| ≤
        maxAbsCumulant μ4₂ * Fgap := by
      unfold maxAbsCumulant
      simp_rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_diagBlock_prod_sub_le_frob A B t s u v) (abs_nonneg _)
    calc
      qR⁻¹ * |∑ t, ∑ s, ∑ u, ∑ v,
          fourthCumulant μ4₂ t s u v * (S_A t s u v - S_B t s u v)|
        ≤ qR⁻¹ * (maxAbsCumulant μ4₂ * Fgap) := mul_le_mul_of_nonneg_left hsum_le hqinv
      _ = maxAbsCumulant μ4₂ * (qR⁻¹ * Fgap) := by ring
  have hP3 : |2 * qR⁻¹ * ((A * A).trace - (B * B).trace)| ≤ 2 * (qR⁻¹ * Fgap) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hqinv)]
    calc
      2 * qR⁻¹ * |(A * A).trace - (B * B).trace|
        ≤ 2 * qR⁻¹ * Fgap :=
          mul_le_mul_of_nonneg_left (abs_trace_sq_sub_le_frob hA hB) (mul_nonneg zero_le_two hqinv)
      _ = 2 * (qR⁻¹ * Fgap) := by ring
  calc
    |qR⁻¹ * (∑ t, ∑ s, ∑ u, ∑ v,
        (fourthCumulant μ4₁ t s u v - fourthCumulant μ4₂ t s u v) * S_A t s u v) +
      qR⁻¹ * (∑ t, ∑ s, ∑ u, ∑ v,
        fourthCumulant μ4₂ t s u v * (S_A t s u v - S_B t s u v)) +
      2 * qR⁻¹ * ((A * A).trace - (B * B).trace)|
      ≤ |qR⁻¹ * (∑ t, ∑ s, ∑ u, ∑ v,
          (fourthCumulant μ4₁ t s u v - fourthCumulant μ4₂ t s u v) * S_A t s u v)| +
        |qR⁻¹ * (∑ t, ∑ s, ∑ u, ∑ v,
          fourthCumulant μ4₂ t s u v * (S_A t s u v - S_B t s u v))| +
        |2 * qR⁻¹ * ((A * A).trace - (B * B).trace)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ cumulantL1Dist μ4₁ μ4₂ * (qR⁻¹ * frobNormSq A) +
        maxAbsCumulant μ4₂ * (qR⁻¹ * Fgap) + 2 * (qR⁻¹ * Fgap) :=
          add_le_add (add_le_add hP1 hP2) hP3
    _ = cumulantL1Dist μ4₁ μ4₂ * (qR⁻¹ * frobNormSq A) +
        (maxAbsCumulant μ4₂ + 2) * (qR⁻¹ * Fgap) := by ring

end VariancePerturbation

/-! ### Theorem 4.2(iii): Negligibility when `q_n / n → 0` -/

section Theorem42PartIII

/-- **Theorem 4.2(iii)**: When `q_n / n → 0`, first-stage estimation of `Ω` is asymptotically
negligible: `ν²_{feas,n} - ν²_{F,n} →ᵖ 0`. -/
theorem theorem_4_2_part_iii_negligible_first_stage
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ}
    (qR : ℕ → ℝ)
    (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ)
    (Pstar : (n : ℕ) → Ω → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (b : (n : ℕ) → Ω → VechIdx T → ℝ)
    (H : (n : ℕ) → Ω → VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (E : ℕ → Set Ω)
    {Cb CH CP : ℝ} (hCb : 0 ≤ Cb) (hCH : 0 ≤ CH) (hCP : 0 ≤ CP)
    (hE_prob : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hq_pos : ∀ᶠ n in atTop, 0 < qR n)
    (hqn_zero : Tendsto (fun n => qR n / (n : ℝ)) atTop (𝓝 0))
    (hP_symm : ∀ n ω, (Pstar n ω)ᵀ = Pstar n ω)
    (hH_symm : ∀ n ω ℓ, (H n ω ℓ)ᵀ = H n ω ℓ)
    (hb_bound : ∀ n, ∀ ω ∈ E n, ∀ ℓ, |b n ω ℓ| ≤ Cb)
    (hH_bound : ∀ n, ∀ ω ∈ E n, ∀ ℓ, spectralNorm (H n ω ℓ) ≤ CH)
    (hP_frob : ∀ n, ∀ ω ∈ E n, frobNormSq (Pstar n ω) ≤ CP * qR n) :
    TendstoInMeasure μ
      (fun n ω =>
        quadFormCumulantVar μ4
          (glsPStarFeas (Pstar n ω) (b n ω) (H n ω) (qR n) (n : ℝ)) (qR n) -
        quadFormCumulantVar μ4 (Pstar n ω) (qR n))
      atTop (fun _ => (0 : ℝ)) := by
  -- Deterministic upper bound on `E n`: `O(√(q_n / n)) → 0`.
  set K : ℝ := (Fintype.card (VechIdx T) : ℝ) * Cb * CH
  have hK_nonneg : 0 ≤ K := by positivity
  set Cscale : ℝ := (maxAbsCumulant μ4 + 2) * (K * Real.sqrt (T : ℝ))
  have hCscale_nonneg : 0 ≤ Cscale := mul_nonneg (by linarith [maxAbsCumulant_nonneg μ4])
    (mul_nonneg hK_nonneg (Real.sqrt_nonneg _))
  -- Build a deterministic vanishing bound `r n → 0` with `|ν²_feas - ν²_F| ≤ r n` on `E n`.
  let r : ℕ → ℝ := fun n =>
    Cscale * Real.sqrt (qR n / (n : ℝ)) *
      (K * Real.sqrt (T : ℝ) * Real.sqrt (qR n / (n : ℝ)) + 2 * Real.sqrt CP)
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n => Real.sqrt (qR n / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hqn_zero
    have h1 : Tendsto (fun n => Cscale * Real.sqrt (qR n / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hsqrt.const_mul Cscale
    have h2 : Tendsto (fun n =>
        K * Real.sqrt (T : ℝ) * Real.sqrt (qR n / (n : ℝ)) + 2 * Real.sqrt CP)
        atTop (𝓝 (2 * Real.sqrt CP)) := by
      simpa using (hsqrt.const_mul (K * Real.sqrt (T : ℝ))).add_const (2 * Real.sqrt CP)
    simpa [r] using h1.mul h2
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rw [← Filter.eventually_atTop]
  have hE_ev := eventually_le_of_tendsto_zero_ennreal hE_prob hδ
  have hr_ev : ∀ᶠ n in atTop, r n < ε := (tendsto_order.mp hr_zero).2 ε hε
  have hn_pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  filter_upwards [hE_ev, hr_ev, hq_pos, hn_pos] with n hEn hrn hqn hn0
  refine (measure_mono fun ω hω => ?_).trans hEn
  intro hωE
  set Pfeas := glsPStarFeas (Pstar n ω) (b n ω) (H n ω) (qR n) (n : ℝ)
  have hPfeas_symm : Pfeasᵀ = Pfeas :=
    glsPStarFeas_transpose (hP_symm n ω) (b n ω) (hH_symm n ω) (qR n) (n : ℝ)
  -- Apply `abs_quadFormCumulantVar_sub_le` with identical `μ4`.
  have hpert := abs_quadFormCumulantVar_sub_le μ4 μ4 hPfeas_symm (hP_symm n ω) hqn
  have hdist0 : cumulantL1Dist μ4 μ4 = 0 := by simp [cumulantL1Dist]
  rw [hdist0, zero_mul, zero_add] at hpert
  -- Bound `q_n⁻¹ ‖Pfeas - Pstar‖_F² ≤ K² T (q_n / n)`.
  have hgap_sq := glsPStarFeas_sub_PStar_frobNormSq_le (Pstar n ω) (b n ω) (H n ω)
    hqn hn0 hCb (hb_bound n ω hωE) (hH_bound n ω hωE)
  have hgap_sqrt : Real.sqrt (frobNormSq (Pfeas - Pstar n ω)) / Real.sqrt (qR n) ≤
      K * Real.sqrt (T : ℝ) * Real.sqrt (qR n / (n : ℝ)) := by
    have hq_sqrt_pos : 0 < Real.sqrt (qR n) := Real.sqrt_pos.mpr hqn
    have hlhs_eq : Real.sqrt (frobNormSq (Pfeas - Pstar n ω)) / Real.sqrt (qR n) =
        Real.sqrt ((qR n)⁻¹ * frobNormSq (Pfeas - Pstar n ω)) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr hqn.le), Real.sqrt_inv, div_eq_inv_mul]
    rw [hlhs_eq]
    have h1 := Real.sqrt_le_sqrt hgap_sq
    have hrhs_eq : Real.sqrt (K ^ 2 * (T : ℝ) * (qR n / (n : ℝ))) =
        K * Real.sqrt (T : ℝ) * Real.sqrt (qR n / (n : ℝ)) := by
      rw [Real.sqrt_mul (mul_nonneg (sq_nonneg K) (Nat.cast_nonneg T)),
        Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK_nonneg]
    exact h1.trans_eq hrhs_eq
  -- Triangle inequality on Frobenius norms: `‖Pfeas‖_F ≤ ‖Pfeas - Pstar‖_F + ‖Pstar‖_F`.
  have hPstar_sqrt : Real.sqrt (frobNormSq (Pstar n ω)) / Real.sqrt (qR n) ≤ Real.sqrt CP := by
    have hq_sqrt_pos : 0 < Real.sqrt (qR n) := Real.sqrt_pos.mpr hqn
    rw [div_le_iff₀ hq_sqrt_pos, ← Real.sqrt_mul hCP]
    exact Real.sqrt_le_sqrt (hP_frob n ω hωE)
  have hPfeas_tri : Real.sqrt (frobNormSq Pfeas) ≤
      Real.sqrt (frobNormSq (Pfeas - Pstar n ω)) + Real.sqrt (frobNormSq (Pstar n ω)) := by
    let v1 : EuclideanSpace ℝ ((Fin n × Fin T) × (Fin n × Fin T)) :=
      WithLp.toLp 2 (fun p => (Pfeas - Pstar n ω) p.1 p.2)
    let v2 : EuclideanSpace ℝ ((Fin n × Fin T) × (Fin n × Fin T)) :=
      WithLp.toLp 2 (fun p => Pstar n ω p.1 p.2)
    have hsum_eq : v1 + v2 = WithLp.toLp 2 (fun p => Pfeas p.1 p.2) := by
      ext p; simp [v1, v2]
    have hnv : ∀ M : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ,
        ‖(WithLp.toLp 2 (fun p => M p.1 p.2) :
          EuclideanSpace ℝ ((Fin n × Fin T) × (Fin n × Fin T)))‖ =
        Real.sqrt (frobNormSq M) := by
      intro M
      have hsq : ‖(WithLp.toLp 2 (fun p => M p.1 p.2) :
          EuclideanSpace ℝ ((Fin n × Fin T) × (Fin n × Fin T)))‖ ^ 2 = frobNormSq M := by
        rw [euclidean_norm_sq]; unfold frobNormSq; rw [Fintype.sum_prod_type]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have htri := norm_add_le v1 v2
    rw [hsum_eq, hnv Pfeas, hnv (Pfeas - Pstar n ω), hnv (Pstar n ω)] at htri
    exact htri
  -- Combine into `|ν²_feas - ν²_F| ≤ r n < ε`, contradicting `hω`.
  have hq_split : (qR n)⁻¹ * (Real.sqrt (frobNormSq (Pfeas - Pstar n ω)) *
      (Real.sqrt (frobNormSq Pfeas) + Real.sqrt (frobNormSq (Pstar n ω)))) =
      (Real.sqrt (frobNormSq (Pfeas - Pstar n ω)) / Real.sqrt (qR n)) *
      ((Real.sqrt (frobNormSq Pfeas) / Real.sqrt (qR n)) +
       (Real.sqrt (frobNormSq (Pstar n ω)) / Real.sqrt (qR n))) := by
    set s := Real.sqrt (qR n)
    have hsq : s ^ 2 = qR n := Real.sq_sqrt hqn.le
    have hne : s ≠ 0 := (Real.sqrt_pos.mpr hqn).ne'
    field_simp [hne]
    rw [hsq]; ring
  have hsum_norm : Real.sqrt (frobNormSq Pfeas) / Real.sqrt (qR n) +
      Real.sqrt (frobNormSq (Pstar n ω)) / Real.sqrt (qR n) ≤
      K * Real.sqrt (T : ℝ) * Real.sqrt (qR n / (n : ℝ)) + 2 * Real.sqrt CP := by
    have hq_sqrt_pos : 0 < Real.sqrt (qR n) := Real.sqrt_pos.mpr hqn
    have h1 : Real.sqrt (frobNormSq Pfeas) / Real.sqrt (qR n) ≤
        Real.sqrt (frobNormSq (Pfeas - Pstar n ω)) / Real.sqrt (qR n) +
        Real.sqrt (frobNormSq (Pstar n ω)) / Real.sqrt (qR n) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hPfeas_tri hq_sqrt_pos.le
    linarith
  have habs_le : |quadFormCumulantVar μ4 Pfeas (qR n) -
      quadFormCumulantVar μ4 (Pstar n ω) (qR n)| ≤ r n := by
    rw [hq_split] at hpert
    refine hpert.trans ?_
    have hnonneg1 : 0 ≤ Real.sqrt (frobNormSq (Pfeas - Pstar n ω)) / Real.sqrt (qR n) := by
      positivity
    have hnonneg2 : 0 ≤ Real.sqrt (frobNormSq Pfeas) / Real.sqrt (qR n) +
        Real.sqrt (frobNormSq (Pstar n ω)) / Real.sqrt (qR n) := by positivity
    have hprod := mul_le_mul hgap_sqrt hsum_norm hnonneg2 (by positivity)
    have hK0 : 0 ≤ maxAbsCumulant μ4 + 2 := by linarith [maxAbsCumulant_nonneg μ4]
    have hscaled := mul_le_mul_of_nonneg_left hprod hK0
    refine hscaled.trans_eq ?_
    dsimp only [r, Cscale]; ring
  have hdist_ge : ε ≤ |quadFormCumulantVar μ4 Pfeas (qR n) -
      quadFormCumulantVar μ4 (Pstar n ω) (qR n)| := by
    simpa [Real.dist_eq] using hω
  linarith

end Theorem42PartIII

/-! ### Theorem 4.2(ii): Scalar Invariance and Block-Diagonal Influence Norm Bound -/

section Theorem42PartII

/-- **Theorem 4.2(ii) — Exact scalar invariance of `F_n(c Σ̃) = F_n(Σ̃)`**:
for any `c > 0`, replacing `Σ̃` by `c • Σ̃` (so `Σ̃⁻¹` by `c⁻¹ • Σ̃⁻¹`) leaves the feasible
GLS `F`-statistic `F_n(Σ̃) = (q⁻¹ εᵀ A(Σ̃) ε) / (m_n⁻¹ εᵀ B(Σ̃) ε)` identically unchanged.
In particular, under AR(`p`) errors `Σ̂ = I_n ⊗ σ̂_η² Γ̃(α̂)`, `σ̂_η²` cancels identically. -/
theorem theorem_4_2_part_ii_scalar_invariance {n T p q : ℕ}
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    (SigmaInv : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (e : Fin n × Fin T → ℝ) (qR mR c : ℝ) (hc : c ≠ 0)
    [Invertible (Wᵀ * SigmaInv * W)]
    [Invertible (Rtᵀ * ⅟(Wᵀ * SigmaInv * W) * Rt)]
    [Invertible (Wᵀ * (c⁻¹ • SigmaInv) * W)]
    [Invertible (Rtᵀ * ⅟(Wᵀ * (c⁻¹ • SigmaInv) * W) * Rt)] :
    (quadForm (glsMatA W Rt (c⁻¹ • SigmaInv)) e / qR) /
      (quadForm (glsMatB W (c⁻¹ • SigmaInv)) e / mR) =
    (quadForm (glsMatA W Rt SigmaInv) e / qR) /
      (quadForm (glsMatB W SigmaInv) e / mR) := by
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  rw [glsMatA_smul W Rt SigmaInv hcinv, glsMatB_smul W SigmaInv hcinv]
  have hQA : quadForm (c⁻¹ • glsMatA W Rt SigmaInv) e =
      c⁻¹ * quadForm (glsMatA W Rt SigmaInv) e := by
    unfold quadForm
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hQB : quadForm (c⁻¹ • glsMatB W SigmaInv) e =
      c⁻¹ * quadForm (glsMatB W SigmaInv) e := by
    unfold quadForm
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hQA, hQB]
  by_cases hq0 : qR = 0
  · simp [hq0]
  · by_cases hm0 : mR = 0
    · simp [hm0]
    · by_cases hB0 : quadForm (glsMatB W SigmaInv) e = 0
      · simp [hB0]
      · field_simp [hcinv, hq0, hm0, hB0]

/-- **Theorem 4.2(ii) — Uniform spectral norm bound for block-diagonal `H_{n,ℓ}`**:
for AR(`p`) estimators (`α̃^∞` or `α̂_QML`), each `H_{n,ℓ} = diag(G_{i,ℓ})` has spectral norm
at most `C_H` whenever every `T × T` block `G_{i,ℓ}` satisfies `‖G_{i,ℓ}‖₂ ≤ C_H`. -/
theorem theorem_4_2_part_ii_blockDiag_spectralNorm_le {n T : ℕ}
    (G : Fin n → Matrix (Fin T) (Fin T) ℝ) {CH : ℝ} (hCH : 0 ≤ CH)
    (hG : ∀ i : Fin n, spectralNorm (G i) ≤ CH) :
    let H : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ :=
      fun p q => if p.1 = q.1 then G p.1 p.2 q.2 else 0
    spectralNorm H ≤ CH := by
  intro H
  refine spectralNorm_le_of_mulVec_le hCH fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCH (norm_nonneg _)),
    mul_pow, euclidean_norm_sq, euclidean_norm_sq]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let vi : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun t => v.ofLp (i, t))
  have hvi : ∑ t : Fin T, (v.ofLp (i, t)) ^ 2 = ‖vi‖ ^ 2 := by rw [euclidean_norm_sq]
  have hHvi : ∑ t : Fin T, (((Matrix.toEuclideanLin H) v).ofLp (i, t)) ^ 2 =
      ‖(Matrix.toEuclideanLin (G i)) vi‖ ^ 2 := by
    rw [euclidean_norm_sq]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, H]
    rw [Finset.sum_eq_single i]
    · simp [vi]
    · intro j _ hne; refine Finset.sum_eq_zero fun s _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hvi, hHvi, ← mul_pow]
  have hb := (euclidean_mulVec_norm_le (G i) vi).trans
    (mul_le_mul_of_nonneg_right (hG i) (norm_nonneg vi))
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end Theorem42PartII

/-! ### Theorem 4.2(i): Plug-in Variance Consistency and Asymptotic Normality -/

section Theorem42PartI

/-- **Ratio-of-standard-deviations consistency**:
if `ν̂² - ν² →ᵖ 0` and `ν²` is bounded away from `0` in probability,
then `√(ν̂²) / √(ν²) →ᵖ 1`. -/
lemma sqrt_ratio_tendstoInMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {νhatSq νSq : ℕ → Ω → ℝ}
    (hdiff : TendstoInMeasure μ (fun n ω => νhatSq n ω - νSq n ω) atTop (fun _ => (0 : ℝ)))
    (hν_pos_prob : ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ {ω | νSq n ω < c} ≤ δ) :
    TendstoInMeasure μ (fun n ω => Real.sqrt (νhatSq n ω) / Real.sqrt (νSq n ω))
      atTop (fun _ => (1 : ℝ)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rw [← Filter.eventually_atTop]
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨c, hc_pos, hc_ev⟩ := hν_pos_prob (δ / 2) hδ2
  -- Choose `η = min (c / 2) (ε * c)` so that `|ν̂² - ν²| < η` and `ν² ≥ c` imply
  -- `|√ν̂² / √ν² - 1| = |ν̂² - ν²| / (√ν² (√ν̂² + √ν²)) ≤ |ν̂² - ν²| / ν² < ε`.
  set η : ℝ := min (c / 2) (ε * c)
  have hη_pos : 0 < η := lt_min (half_pos hc_pos) (mul_pos hε hc_pos)
  have hdiff_ev : ∀ᶠ n in atTop, μ {ω | η ≤ dist (νhatSq n ω - νSq n ω) 0} ≤ δ / 2 :=
    eventually_le_of_tendsto_zero_ennreal ((tendstoInMeasure_iff_dist).mp hdiff η hη_pos) hδ2
  filter_upwards [hc_ev, hdiff_ev] with n hcn hdn
  have hsub : {ω | ε ≤ dist (Real.sqrt (νhatSq n ω) / Real.sqrt (νSq n ω)) 1} ⊆
      {ω | νSq n ω < c} ∪ {ω | η ≤ dist (νhatSq n ω - νSq n ω) 0} := by
    intro ω hω
    by_cases h1 : νSq n ω < c
    · left; exact h1
    · right
      by_contra hnot
      have hνge : c ≤ νSq n ω := le_of_not_gt h1
      have hνpos : 0 < νSq n ω := lt_of_lt_of_le hc_pos hνge
      have hlt_η : |νhatSq n ω - νSq n ω| < η := by
        simp only [Set.mem_setOf_eq, not_le, Real.dist_eq, sub_zero] at hnot
        exact hnot
      have hlt_c2 : |νhatSq n ω - νSq n ω| < c / 2 := lt_of_lt_of_le hlt_η (min_le_left _ _)
      have hlt_εc : |νhatSq n ω - νSq n ω| < ε * c := lt_of_lt_of_le hlt_η (min_le_right _ _)
      have hhat_pos : 0 < νhatSq n ω := by
        have hb := abs_lt.mp hlt_c2
        linarith
      have hsqrt_pos : 0 < Real.sqrt (νSq n ω) := Real.sqrt_pos.mpr hνpos
      have hhat_sqrt_pos : 0 < Real.sqrt (νhatSq n ω) := Real.sqrt_pos.mpr hhat_pos
      have hrat_eq : Real.sqrt (νhatSq n ω) / Real.sqrt (νSq n ω) - 1 =
          (νhatSq n ω - νSq n ω) /
            (Real.sqrt (νSq n ω) * (Real.sqrt (νhatSq n ω) + Real.sqrt (νSq n ω))) := by
        have hsum_pos : 0 < Real.sqrt (νhatSq n ω) + Real.sqrt (νSq n ω) :=
          add_pos hhat_sqrt_pos hsqrt_pos
        have hsq1 : Real.sqrt (νhatSq n ω) ^ 2 = νhatSq n ω := Real.sq_sqrt hhat_pos.le
        have hsq2 : Real.sqrt (νSq n ω) ^ 2 = νSq n ω := Real.sq_sqrt hνpos.le
        field_simp [hsqrt_pos.ne', hsum_pos.ne']
        nlinarith [hsq1, hsq2]
      have hden_ge : νSq n ω ≤
          Real.sqrt (νSq n ω) * (Real.sqrt (νhatSq n ω) + Real.sqrt (νSq n ω)) := by
        have hsq2 : Real.sqrt (νSq n ω) * Real.sqrt (νSq n ω) = νSq n ω :=
          Real.mul_self_sqrt hνpos.le
        nlinarith [hsqrt_pos, hhat_sqrt_pos, hsq2]
      have habs_lt : |Real.sqrt (νhatSq n ω) / Real.sqrt (νSq n ω) - 1| < ε := by
        rw [hrat_eq, abs_div, abs_of_pos (lt_of_lt_of_le hνpos hden_ge)]
        calc
          |νhatSq n ω - νSq n ω| /
              (Real.sqrt (νSq n ω) * (Real.sqrt (νhatSq n ω) + Real.sqrt (νSq n ω)))
            ≤ |νhatSq n ω - νSq n ω| / νSq n ω :=
              div_le_div_of_nonneg_left (abs_nonneg _) hνpos hden_ge
          _ ≤ |νhatSq n ω - νSq n ω| / c :=
              div_le_div_of_nonneg_left (abs_nonneg _) hc_pos hνge
          _ < (ε * c) / c := div_lt_div_of_pos_right hlt_εc hc_pos
          _ = ε := mul_div_cancel_right₀ ε hc_pos.ne'
      have hge : ε ≤ |Real.sqrt (νhatSq n ω) / Real.sqrt (νSq n ω) - 1| := by
        simpa [Real.dist_eq] using hω
      linarith
  calc
    μ {ω | ε ≤ dist (Real.sqrt (νhatSq n ω) / Real.sqrt (νSq n ω)) 1}
      ≤ μ ({ω | νSq n ω < c} ∪ {ω | η ≤ dist (νhatSq n ω - νSq n ω) 0}) := measure_mono hsub
    _ ≤ μ {ω | νSq n ω < c} + μ {ω | η ≤ dist (νhatSq n ω - νSq n ω) 0} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hcn hdn
    _ = δ := ENNReal.add_halves δ

/-- **Step 3 of Theorem 4.2 — Consistency of plug-in variance `ν̂²_{feas} - ν²_{feas} →ᵖ 0`**:
Follows directly from `abs_quadFormCumulantVar_sub_le` given:
1. `cumulantL1Dist μ̂4_n μ4 →ᵖ 0` (from `Ω̂ →ᵖ Ω`, `μ̂_{tsuv} →ᵖ μ_{tsuv}`, and Lemma A.2),
2. `q_n⁻¹/² ‖P̂*_{feas,n} - P*_{feas,n}‖_F →ᵖ 0`,
3. `q_n⁻¹ ‖P*_{feas,n}‖_F² ≤ C_A` on `E_n` with `μ(E_nᶜ) → 0`. -/
theorem feasible_variance_consistent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ}
    (qR : ℕ → ℝ)
    (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ)
    (μ4hat : ℕ → Ω → Fin T → Fin T → Fin T → Fin T → ℝ)
    (Phat Pfeas : (n : ℕ) → Ω → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (E : ℕ → Set Ω) {CA : ℝ} (hCA : 0 ≤ CA)
    (hE_prob : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hq_pos : ∀ᶠ n in atTop, 0 < qR n)
    (hPhat_symm : ∀ n ω, (Phat n ω)ᵀ = Phat n ω)
    (hPfeas_symm : ∀ n ω, (Pfeas n ω)ᵀ = Pfeas n ω)
    (hPfeas_frob : ∀ n, ∀ ω ∈ E n, frobNormSq (Pfeas n ω) ≤ CA * qR n)
    (hμ4_conv : TendstoInMeasure μ (fun n ω => cumulantL1Dist (μ4hat n ω) μ4)
      atTop (fun _ => (0 : ℝ)))
    (hP_conv : TendstoInMeasure μ
      (fun n ω => Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n))
      atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ
      (fun n ω =>
        quadFormCumulantVar (μ4hat n ω) (Phat n ω) (qR n) -
        quadFormCumulantVar μ4 (Pfeas n ω) (qR n))
      atTop (fun _ => (0 : ℝ)) := by
  -- Use `abs_quadFormCumulantVar_sub_le` on `E_n` where `q⁻¹/² ‖Pfeas‖_F ≤ √CA`.
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rw [← Filter.eventually_atTop]
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
  set Kκ : ℝ := maxAbsCumulant μ4 + 2
  have hKκ_pos : 0 < Kκ := by linarith [maxAbsCumulant_nonneg μ4]
  -- Choose thresholds `η_P` and `η_μ` so that when `Pgap < η_P` and `μgap < η_μ` on `E_n`,
  -- the total perturbation is `< ε`.
  set B_P : ℝ := 1 + Real.sqrt CA
  have hB_P_pos : 0 < B_P := by linarith [Real.sqrt_nonneg CA]
  set η_P : ℝ := min 1 (ε / (2 * Kκ * (1 + 2 * Real.sqrt CA)))
  have hηP_pos : 0 < η_P := by
    refine lt_min one_pos (div_pos hε ?_)
    have h1 : 0 < 1 + 2 * Real.sqrt CA := by linarith [Real.sqrt_nonneg CA]
    positivity
  set η_μ : ℝ := ε / (2 * B_P ^ 2)
  have hημ_pos : 0 < η_μ := div_pos hε (by positivity)
  have hE_ev := eventually_le_of_tendsto_zero_ennreal hE_prob hδ3
  have hμ_ev := eventually_le_of_tendsto_zero_ennreal
    ((tendstoInMeasure_iff_dist).mp hμ4_conv η_μ hημ_pos) hδ3
  have hP_ev := eventually_le_of_tendsto_zero_ennreal
    ((tendstoInMeasure_iff_dist).mp hP_conv η_P hηP_pos) hδ3
  filter_upwards [hE_ev, hμ_ev, hP_ev, hq_pos] with n hEn hμn hPn hqn
  set S_μ := {ω | η_μ ≤ dist (cumulantL1Dist (μ4hat n ω) μ4) 0}
  set S_P := {ω | η_P ≤ dist (Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n)) 0}
  have hsub :
      {ω | ε ≤ dist (quadFormCumulantVar (μ4hat n ω) (Phat n ω) (qR n) -
        quadFormCumulantVar μ4 (Pfeas n ω) (qR n)) 0} ⊆
      (E n)ᶜ ∪ S_μ ∪ S_P := by
    intro ω hω
    by_cases h1 : ω ∈ E n
    · by_cases h2 : ω ∈ S_μ
      · left; right; exact h2
      · by_cases h3 : ω ∈ S_P
        · right; exact h3
        · exfalso
          have hμ_lt : cumulantL1Dist (μ4hat n ω) μ4 < η_μ := by
            simp only [S_μ, Set.mem_setOf_eq, not_le, Real.dist_eq, sub_zero,
              abs_of_nonneg (cumulantL1Dist_nonneg _ _)] at h2
            exact h2
          have hP_lt :
              Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n) < η_P := by
            have hnn : 0 ≤ Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n) := by
              positivity
            simp only [S_P, Set.mem_setOf_eq, not_le, Real.dist_eq, sub_zero,
              abs_of_nonneg hnn] at h3
            exact h3
          have hP_lt_one :
              Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n) < 1 :=
            lt_of_lt_of_le hP_lt (min_le_left _ _)
          have hPfeas_le :
              Real.sqrt (frobNormSq (Pfeas n ω)) / Real.sqrt (qR n) ≤ Real.sqrt CA := by
            have hq_sqrt_pos : 0 < Real.sqrt (qR n) := Real.sqrt_pos.mpr hqn
            rw [div_le_iff₀ hq_sqrt_pos, ← Real.sqrt_mul hCA]
            exact Real.sqrt_le_sqrt (hPfeas_frob n ω h1)
          have hPhat_tri : Real.sqrt (frobNormSq (Phat n ω)) ≤
              Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) +
              Real.sqrt (frobNormSq (Pfeas n ω)) := by
            let v1 : EuclideanSpace ℝ ((Fin n × Fin T) × (Fin n × Fin T)) :=
              WithLp.toLp 2 (fun p => (Phat n ω - Pfeas n ω) p.1 p.2)
            let v2 : EuclideanSpace ℝ ((Fin n × Fin T) × (Fin n × Fin T)) :=
              WithLp.toLp 2 (fun p => Pfeas n ω p.1 p.2)
            have hsum_eq : v1 + v2 = WithLp.toLp 2 (fun p => Phat n ω p.1 p.2) := by
              ext p; simp [v1, v2]
            have hnv : ∀ M : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ,
                ‖(WithLp.toLp 2 (fun p => M p.1 p.2) :
                  EuclideanSpace ℝ ((Fin n × Fin T) × (Fin n × Fin T)))‖ =
                Real.sqrt (frobNormSq M) := by
              intro M
              have hsq : ‖(WithLp.toLp 2 (fun p => M p.1 p.2) :
                  EuclideanSpace ℝ ((Fin n × Fin T) × (Fin n × Fin T)))‖ ^ 2 = frobNormSq M := by
                rw [euclidean_norm_sq]; unfold frobNormSq; rw [Fintype.sum_prod_type]
              rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
            have htri := norm_add_le v1 v2
            rw [hsum_eq, hnv (Phat n ω), hnv (Phat n ω - Pfeas n ω), hnv (Pfeas n ω)] at htri
            exact htri
          have hq_sqrt_pos : 0 < Real.sqrt (qR n) := Real.sqrt_pos.mpr hqn
          have hPhat_div_le : Real.sqrt (frobNormSq (Phat n ω)) / Real.sqrt (qR n) ≤ B_P := by
            have h1' : Real.sqrt (frobNormSq (Phat n ω)) / Real.sqrt (qR n) ≤
                Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n) +
                Real.sqrt (frobNormSq (Pfeas n ω)) / Real.sqrt (qR n) := by
              rw [← add_div]
              exact div_le_div_of_nonneg_right hPhat_tri hq_sqrt_pos.le
            dsimp only [B_P]; linarith
          have hPhat_sq_le : (qR n)⁻¹ * frobNormSq (Phat n ω) ≤ B_P ^ 2 := by
            have heq : (qR n)⁻¹ * frobNormSq (Phat n ω) =
                (Real.sqrt (frobNormSq (Phat n ω)) / Real.sqrt (qR n)) ^ 2 := by
              rw [div_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt hqn.le, div_eq_inv_mul]
            rw [heq]
            exact pow_le_pow_left₀ (by positivity) hPhat_div_le 2
          have hterm1 :
              cumulantL1Dist (μ4hat n ω) μ4 * ((qR n)⁻¹ * frobNormSq (Phat n ω)) < ε / 2 := by
            calc
              cumulantL1Dist (μ4hat n ω) μ4 * ((qR n)⁻¹ * frobNormSq (Phat n ω))
                ≤ cumulantL1Dist (μ4hat n ω) μ4 * B_P ^ 2 :=
                  mul_le_mul_of_nonneg_left hPhat_sq_le (cumulantL1Dist_nonneg _ _)
              _ < η_μ * B_P ^ 2 := mul_lt_mul_of_pos_right hμ_lt (pow_pos hB_P_pos 2)
              _ = ε / 2 := by dsimp only [η_μ]; field_simp [hB_P_pos.ne']
          have hterm2 : Kκ * ((qR n)⁻¹ * (Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) *
              (Real.sqrt (frobNormSq (Phat n ω)) +
               Real.sqrt (frobNormSq (Pfeas n ω))))) < ε / 2 := by
            have hq_split : (qR n)⁻¹ * (Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) *
                (Real.sqrt (frobNormSq (Phat n ω)) + Real.sqrt (frobNormSq (Pfeas n ω)))) =
                (Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n)) *
                (Real.sqrt (frobNormSq (Phat n ω)) / Real.sqrt (qR n) +
                 Real.sqrt (frobNormSq (Pfeas n ω)) / Real.sqrt (qR n)) := by
              set s := Real.sqrt (qR n)
              have hsq : s ^ 2 = qR n := Real.sq_sqrt hqn.le
              field_simp [hq_sqrt_pos.ne']
              rw [hsq]; ring
            rw [hq_split]
            have hsum_le : Real.sqrt (frobNormSq (Phat n ω)) / Real.sqrt (qR n) +
                Real.sqrt (frobNormSq (Pfeas n ω)) / Real.sqrt (qR n) ≤ 1 + 2 * Real.sqrt CA := by
              dsimp only [B_P] at hPhat_div_le; linarith
            have hdenom_pos : 0 < 1 + 2 * Real.sqrt CA := by linarith [Real.sqrt_nonneg CA]
            have hlt_frac : Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n) <
                ε / (2 * Kκ * (1 + 2 * Real.sqrt CA)) :=
              lt_of_lt_of_le hP_lt (min_le_right _ _)
            calc
              Kκ * ((Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n)) *
                  (Real.sqrt (frobNormSq (Phat n ω)) / Real.sqrt (qR n) +
                   Real.sqrt (frobNormSq (Pfeas n ω)) / Real.sqrt (qR n)))
                ≤ Kκ * ((Real.sqrt (frobNormSq (Phat n ω - Pfeas n ω)) / Real.sqrt (qR n)) *
                    (1 + 2 * Real.sqrt CA)) := by
                  gcongr
              _ < Kκ * ((ε / (2 * Kκ * (1 + 2 * Real.sqrt CA))) * (1 + 2 * Real.sqrt CA)) := by
                  exact mul_lt_mul_of_pos_left
                    (mul_lt_mul_of_pos_right hlt_frac hdenom_pos) hKκ_pos
              _ = ε / 2 := by field_simp [hKκ_pos.ne', hdenom_pos.ne']
          have hpert := abs_quadFormCumulantVar_sub_le (μ4hat n ω) μ4
            (hPhat_symm n ω) (hPfeas_symm n ω) hqn
          have hge : ε ≤ |quadFormCumulantVar (μ4hat n ω) (Phat n ω) (qR n) -
              quadFormCumulantVar μ4 (Pfeas n ω) (qR n)| := by
            simpa [Real.dist_eq] using hω
          dsimp only [Kκ] at hterm2
          linarith
    · left; left; exact h1
  calc
    μ {ω | ε ≤ dist (quadFormCumulantVar (μ4hat n ω) (Phat n ω) (qR n) -
        quadFormCumulantVar μ4 (Pfeas n ω) (qR n)) 0}
      ≤ μ ((E n)ᶜ ∪ S_μ ∪ S_P) := measure_mono hsub
    _ ≤ μ ((E n)ᶜ ∪ S_μ) + μ S_P := measure_union_le _ _
    _ ≤ μ (E n)ᶜ + μ S_μ + μ S_P := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add hEn hμn) hPn
    _ = δ := by
        rw [ENNReal.div_eq_inv_mul, ← add_mul, ← add_mul]
        have h3 : (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ := by ring
        rw [h3, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- **Theorem 4.2(i) (`thrm:FnormFeas`) — Asymptotic Normality of the Feasible GLS `F`-Test**:
Combines:
- Lemma A.5 (`quadFormCumulantVar_ge_min_mul_trace_sq`) + `liminf q⁻¹ tr((P*_{feas})²) > 0`
  in probability to get `ν_{feas}⁻² = O_p(1)`,
- Lemma A.7 (`quadratic_form_asymNorm`) applied unconditionally to `P*_{feas}` via
  `hallHeydeCorollary31`,
- Step 2 Taylor expansion `q_n¹/² Q(Σ̂) = q_n⁻¹/² (ε*ᵀ P*_{feas} ε* - tr(P*_{feas})) + o_p(1)`,
- `D_n(Σ̂) →ᵖ 1`,
- Step 3 plug-in variance consistency `ν̂²_{feas} - ν²_{feas} →ᵖ 0`
  (via `feasible_variance_consistent`),
- and Slutsky's theorem (`tendstoInDistribution_div_one` and `sqrt_ratio_tendstoInMeasure_one`),

to conclude:
`(q_n¹/² / ν̂_{feas,n}) · (F_n(Σ̂) - 1) ⇒ N(0, 1)`. -/
theorem theorem_4_2_part_i_feasible_gls_F_asymNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ}
    (qR : ℕ → ℝ)
    (Pfeas : (n : ℕ) → Ω → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (e : (n : ℕ) → Ω → Fin n → Fin T → ℝ)
    (Fhat Qhat Dhat νFeasSq νHatSq : ℕ → Ω → ℝ)
    (E : ℕ → Set Ω)
    (M : MartingaleDifferenceArray μ)
    (hP_symm : ∀ n ω, (Pfeas n ω)ᵀ = Pfeas n ω)
    (hE_meas : ∀ n, MeasurableSet (E n))
    (hν_meas : ∀ n, Measurable (νFeasSq n))
    (hE_prob : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hq_pos : ∀ n, 0 < qR n)
    (hq_growth : Tendsto (fun n => ((Nat.clog 2 n : ℝ) ^ 2) / qR n) atTop (𝓝 0))
    (hq_atTop : Tendsto qR atTop atTop)
    -- Non-degeneracy: `ν_{feas}²` bounded away from `0` in probability (from `lem:varlb` +
    -- `liminf q⁻¹ tr((P*_{feas})²) > 0` in probability).
    (hν_pos_prob : ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ {ω | νFeasSq n ω < c} ≤ δ)
    -- Exact algebraic identity under `H_0`: `F_n(Σ̂) - 1 = Q(Σ̂) / D_n(Σ̂)` on `E_n`.
    (hF_id : ∀ n, ∀ ω ∈ E n, Dhat n ω ≠ 0 → Fhat n ω - 1 = Qhat n ω / Dhat n ω)
    -- Step 2 Taylor expansion: `q_n¹/² Q(Σ̂) - q_n⁻¹/² (ε*ᵀ P*_{feas} ε* - tr(P*_{feas})) →ᵖ 0`.
    (hTaylor : TendstoInMeasure μ
      (fun n ω => Real.sqrt (qR n) * Qhat n ω -
        (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) / Real.sqrt (qR n))
      atTop (fun _ => (0 : ℝ)))
    -- Martingale difference array matching `P*_{feas}`:
    (hM_eq : ∀ n, ∀ ω ∈ E n,
      ∀ i : Fin n,
        M.ξ n i ω =
          (mdaDiagTerm (Pfeas n ω) (e n ω) i + mdaCrossTerm (Pfeas n ω) (e n ω) i) /
            (Real.sqrt (qR n) * Real.sqrt (νFeasSq n ω)))
    (hCondVar_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn
        (fun ω => ((∑ i : Fin n,
          (μ[fun ω' => (M.ξ n i ω') ^ 2 | M.ℱ n i.castSucc] ω)) - 1) ^ 2)
        (E n ∩ {ω | c ≤ νFeasSq n ω}) μ)
    (hCondVar_bound : ∃ C₃ : ℝ, ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νFeasSq n ω}),
        ((∑ i : Fin n,
          (μ[fun ω' => (M.ξ n i ω') ^ 2 | M.ℱ n i.castSucc] ω)) - 1) ^ 2 ∂μ
        ≤ C₃ * ((Nat.clog 2 n : ℝ) ^ 2 / qR n) / c ^ 2)
    (hLind_nonneg : ∀ (ε : ℝ), 0 < ε → ∀ n, ∀ᵐ ω ∂μ,
      0 ≤ ∑ i : Fin n,
        (μ[fun ω' => if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
          M.ℱ n i.castSucc] ω))
    (hLind_int : ∀ (ε : ℝ), 0 < ε → ∀ n (c : ℝ), 0 < c →
      IntegrableOn
        (fun ω => ∑ i : Fin n,
          (μ[fun ω' => if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
            M.ℱ n i.castSucc] ω))
        (E n ∩ {ω | c ≤ νFeasSq n ω}) μ)
    (hLind_bound : ∃ (C₇ δ : ℝ), 0 < δ ∧ ∀ (ε : ℝ), 0 < ε → ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νFeasSq n ω}),
        (∑ i : Fin n,
          (μ[fun ω' => if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
            M.ℱ n i.castSucc] ω)) ∂μ
        ≤ C₇ / (ε ^ δ * (qR n) ^ (δ / 2) * c ^ (1 + δ / 2)))
    -- Denominator consistency `D_n(Σ̂) →ᵖ 1` and variance consistency `ν̂² - ν² →ᵖ 0`:
    (hDhat_conv : TendstoInMeasure μ Dhat atTop (fun _ => (1 : ℝ)))
    (hνhat_conv : TendstoInMeasure μ (fun n ω => νHatSq n ω - νFeasSq n ω)
      atTop (fun _ => (0 : ℝ)))
    -- Measurability of the statistic components:
    (hDhat_meas : ∀ n, AEMeasurable (Dhat n) μ)
    (hνHat_meas : ∀ n, AEMeasurable (νHatSq n) μ)
    (hNum_meas : ∀ n, AEMeasurable
      (fun ω => (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) /
        (Real.sqrt (qR n) * Real.sqrt (νFeasSq n ω))) μ)
    (hQhat_scaled_meas : ∀ n, AEMeasurable
      (fun ω => Real.sqrt (qR n) * Qhat n ω / Real.sqrt (νFeasSq n ω)) μ)
    (hFstat_meas : ∀ n, AEMeasurable
      (fun ω => (Real.sqrt (qR n) / Real.sqrt (νHatSq n ω)) * (Fhat n ω - 1)) μ) :
    TendstoInDistribution
      (fun n ω => (Real.sqrt (qR n) / Real.sqrt (νHatSq n ω)) * (Fhat n ω - 1))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  -- Step 1: Apply Lemma A.7 (`quadratic_form_asymNorm`) to `A_n = P*_{feas}`.
  have hLead : TendstoInDistribution
      (fun n ω => (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) /
        (Real.sqrt (qR n) * Real.sqrt (νFeasSq n ω)))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) :=
    quadratic_form_asymNorm qR Pfeas e νFeasSq E M hP_symm hE_meas hν_meas hE_prob
      hq_growth hq_atTop hν_pos_prob hM_eq hCondVar_int hCondVar_bound
      hLind_nonneg hLind_int hLind_bound hNum_meas
  -- Step 2: Divide the Taylor remainder `o_p(1)` by `√(ν_{feas}²)` (bounded away from 0 in prob).
  have hTaylor_scaled : TendstoInMeasure μ
      (fun n ω => Real.sqrt (qR n) * Qhat n ω / Real.sqrt (νFeasSq n ω) -
        (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) /
          (Real.sqrt (qR n) * Real.sqrt (νFeasSq n ω)))
      atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    rw [← Filter.eventually_atTop]
    have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
    obtain ⟨c, hc_pos, hc_ev⟩ := hν_pos_prob (δ / 2) hδ2
    have hη_pos : 0 < ε * Real.sqrt c := mul_pos hε (Real.sqrt_pos.mpr hc_pos)
    have hT_ev := eventually_le_of_tendsto_zero_ennreal
      ((tendstoInMeasure_iff_dist).mp hTaylor (ε * Real.sqrt c) hη_pos) hδ2
    filter_upwards [hc_ev, hT_ev] with n hcn hTn
    have hsub :
        {ω | ε ≤ dist (Real.sqrt (qR n) * Qhat n ω / Real.sqrt (νFeasSq n ω) -
          (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) /
            (Real.sqrt (qR n) * Real.sqrt (νFeasSq n ω))) 0} ⊆
        {ω | νFeasSq n ω < c} ∪
        {ω | ε * Real.sqrt c ≤ dist (Real.sqrt (qR n) * Qhat n ω -
          (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) /
            Real.sqrt (qR n)) 0} := by
      intro ω hω
      by_cases h1 : νFeasSq n ω < c
      · left; exact h1
      · right
        have hνge : c ≤ νFeasSq n ω := le_of_not_gt h1
        have hsq_pos : 0 < Real.sqrt (νFeasSq n ω) :=
          Real.sqrt_pos.mpr (lt_of_lt_of_le hc_pos hνge)
        have hsq_ge : Real.sqrt c ≤ Real.sqrt (νFeasSq n ω) := Real.sqrt_le_sqrt hνge
        have hfactor :
            Real.sqrt (qR n) * Qhat n ω / Real.sqrt (νFeasSq n ω) -
            (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) /
              (Real.sqrt (qR n) * Real.sqrt (νFeasSq n ω)) =
            (Real.sqrt (qR n) * Qhat n ω -
              (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) / Real.sqrt (qR n)) /
              Real.sqrt (νFeasSq n ω) := by
          field_simp [hsq_pos.ne', (Real.sqrt_pos.mpr (hq_pos n)).ne']
        have hge : ε ≤ |(Real.sqrt (qR n) * Qhat n ω -
            (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) / Real.sqrt (qR n)) /
            Real.sqrt (νFeasSq n ω)| := by
          simpa [Real.dist_eq, hfactor] using hω
        rw [abs_div, abs_of_pos hsq_pos, le_div_iff₀ hsq_pos] at hge
        have hle_mul : ε * Real.sqrt c ≤ ε * Real.sqrt (νFeasSq n ω) :=
          mul_le_mul_of_nonneg_left hsq_ge hε.le
        simpa [Real.dist_eq] using hle_mul.trans hge
    calc
      μ _ ≤ μ ({ω | νFeasSq n ω < c} ∪ _) := measure_mono hsub
      _ ≤ μ {ω | νFeasSq n ω < c} + μ _ := measure_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hcn hTn
      _ = δ := ENNReal.add_halves δ
  have hQhat_norm : TendstoInDistribution
      (fun n ω => Real.sqrt (qR n) * Qhat n ω / Real.sqrt (νFeasSq n ω))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) :=
    tendstoInDistribution_of_tendstoInMeasure_sub
      (X := fun n ω => (quadForm (Pfeas n ω) (stackVec (e n ω)) - (Pfeas n ω).trace) /
        (Real.sqrt (qR n) * Real.sqrt (νFeasSq n ω)))
      (Y := fun n ω => Real.sqrt (qR n) * Qhat n ω / Real.sqrt (νFeasSq n ω))
      (Z := (id : ℝ → ℝ))
      hLead hTaylor_scaled hQhat_scaled_meas
  -- Step 3: Combined denominator `(√ν̂² / √ν²) * D_n(Σ̂) →ᵖ 1`.
  have hRatio_conv : TendstoInMeasure μ
      (fun n ω => Real.sqrt (νHatSq n ω) / Real.sqrt (νFeasSq n ω))
      atTop (fun _ => (1 : ℝ)) :=
    sqrt_ratio_tendstoInMeasure_one hνhat_conv hν_pos_prob
  have hCombDen_conv : TendstoInMeasure μ
      (fun n ω => (Real.sqrt (νHatSq n ω) / Real.sqrt (νFeasSq n ω)) * Dhat n ω)
      atTop (fun _ => (1 : ℝ)) := by
    have hmul := TendstoInMeasure.mul_limits_real hRatio_conv hDhat_conv
    simpa [mul_one] using hmul
  have hCombDen_meas : ∀ n, AEMeasurable
      (fun ω => (Real.sqrt (νHatSq n ω) / Real.sqrt (νFeasSq n ω)) * Dhat n ω) μ := fun n =>
    ((Real.continuous_sqrt.measurable.comp_aemeasurable (hνHat_meas n)).div
      (Real.continuous_sqrt.measurable.comp_aemeasurable (hν_meas n).aemeasurable)).mul
      (hDhat_meas n)
  -- Step 4: Apply Slutsky division by the combined denominator `→ᵖ 1`.
  have hDiv_norm : TendstoInDistribution
      (fun n ω => (Real.sqrt (qR n) * Qhat n ω / Real.sqrt (νFeasSq n ω)) /
        ((Real.sqrt (νHatSq n ω) / Real.sqrt (νFeasSq n ω)) * Dhat n ω))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) :=
    tendstoInDistribution_div_one hQhat_norm hCombDen_conv hCombDen_meas
      (fun n => (hQhat_scaled_meas n).div (hCombDen_meas n))
  -- Step 5: On `E_n ∩ {Dhat ≠ 0} ∩ {νFeasSq > 0}` (whose complement has vanishing probability),
  -- this ratio equals `(√q_n / √ν̂²_{feas}) * (F_n(Σ̂) - 1)`.
  set E' : ℕ → Set Ω := fun n => E n ∩ {ω | Dhat n ω ≠ 0} ∩ {ω | 0 < νFeasSq n ω}
  have hE'_prob : Tendsto (fun n => μ (E' n)ᶜ) atTop (𝓝 0) := by
    have hD_zero : Tendsto (fun n => μ {ω | Dhat n ω = 0}) atTop (𝓝 0) := by
      have hdist := (tendstoInMeasure_iff_dist).mp hDhat_conv (1 / 2) (by norm_num)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
        (fun _ => zero_le _) (fun n => measure_mono fun ω hω => ?_)
      have h0 : Dhat n ω = 0 := hω
      simp [Real.dist_eq, h0]; norm_num
    have hν_nonpos : Tendsto (fun n => μ {ω | νFeasSq n ω ≤ 0}) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro δ hδ
      rw [← Filter.eventually_atTop]
      obtain ⟨c, hc_pos, hc_ev⟩ := hν_pos_prob δ hδ
      filter_upwards [hc_ev] with n hcn
      exact (measure_mono fun ω hω => lt_of_le_of_lt hω hc_pos).trans hcn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hE_prob.add hD_zero).add hν_nonpos) (fun _ => zero_le _) (fun n => ?_)
    have hsub : (E' n)ᶜ ⊆ (E n)ᶜ ∪ {ω | Dhat n ω = 0} ∪ {ω | νFeasSq n ω ≤ 0} := by
      intro ω hω
      by_cases h1 : ω ∈ E n
      · by_cases h2 : Dhat n ω = 0
        · left; right; exact h2
        · right
          by_contra hgt
          simp only [Set.mem_setOf_eq, not_le] at hgt
          exact hω ⟨⟨h1, h2⟩, hgt⟩
      · left; left; exact h1
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  refine tendstoInDistribution_of_agree_on_event hDiv_norm hE'_prob ?_ hFstat_meas
  intro n ω ⟨⟨hωE, hDne⟩, hνpos⟩
  rw [hF_id n ω hωE hDne]
  have hsq_ne : Real.sqrt (νFeasSq n ω) ≠ 0 := (Real.sqrt_pos.mpr hνpos).ne'
  by_cases hhat0 : Real.sqrt (νHatSq n ω) = 0
  · simp [hhat0]
  · field_simp [hDne, hsq_ne, hhat0]

end Theorem42PartI

end FixedEffects
