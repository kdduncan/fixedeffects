import FixedEffects.FeasibleGLS
import FixedEffects.MartingaleBounds

/-!
# Corollary 4.1 (`cor:WolsFeas`): Feasible Centered OLS Wald Test

Formalizes Corollary 4.1 of *Linear hypothesis tests over fixed effects with serially
correlated panels* (lines 621–626 and 1345–1352 of the paper):

* **OLS Sensitivity Weights & Sharper Bound** (`olsSensWeight`, `abs_olsSensWeight_le_one`):
  Defines `p̄_{n,ℓ} := q⁻¹ ∑ᵢ tr(E_ℓ P*_{n,ii})` and proves the exact bound `|p̄_{n,ℓ}| ≤ 1`
  whenever `P*_n` is symmetric idempotent of trace `q` (using `‖E_ℓ‖₂ = 1` and
  `abs_trace_mul_proj_le`, strictly sharper than `√2`).
* **Effective Feasible OLS Matrix** (`olsFeasMat`, `olsFeasMat_transpose`,
  `olsFeasMat_spectralNorm_le`, `olsFeasMat_frobNormSq_le`):
  Defines `A_{n,OLS,feas} := Cᵀ P*_n C - (q_n / n) ∑_ℓ p̄_{n,ℓ} H_{n,ℓ}` and proves its
  symmetry, `O(1)` spectral-norm bound, and `O(q_n)` squared Frobenius-norm bound.
* **Corollary 4.1 Part 1 — Centered OLS Wald Statistic** (`corollary_4_1_ols_wald_asymNorm`):
  `(√q_n / ν̂_{OLS,feas}) · (W_{n,OLS} - q_n⁻¹ tr(Σ̂ P*_n)) ⇒ N(0, 1)` under the explicit
  Hall–Heyde Corollary 3.1 hypothesis `hHH : HallHeydeCorollary31 μ`.
* **Corollary 4.1 Part 2 — Ratio Statistic `Ĝ_n`** (`corollary_4_1_ols_ratio_asymNorm`):
  `(√q_n · (q_n⁻¹ tr(Σ̂ P*_n)) / ν̂_{OLS,feas}) · Ĝ_n ⇒ N(0, 1)` from the exact algebraic
  identity `Ĝ_n = (W_{n,OLS} - q_n⁻¹ tr(Σ̂ P*_n)) / (q_n⁻¹ tr(Σ̂ P*_n))`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix BigOperators Topology ENNReal
open Matrix HansenEconometrics

namespace FixedEffects

/-! ### OLS Sensitivity Weights & Effective Feasible OLS Matrix -/

section OLSMatrixBounds

/-- OLS sensitivity weights `p̄_{n,ℓ} = q⁻¹ ∑ᵢ tr(E_ℓ P*_{n,ii})` (Corollary 4.1). -/
noncomputable def olsSensWeight {n T : ℕ}
    (Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (qR : ℝ) (ℓ : VechIdx T) : ℝ :=
  qR⁻¹ * ∑ i : Fin n, (vechBasis ℓ * diagBlock Pstar i).trace

/-- Exact trace representation `p̄_{n,ℓ} = q⁻¹ tr((I_n ⊗ E_ℓ) P*_n)`. -/
theorem olsSensWeight_eq_trace {n T : ℕ}
    (Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (qR : ℝ) (ℓ : VechIdx T) :
    let Ebig := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (vechBasis ℓ)
    olsSensWeight Pstar qR ℓ = qR⁻¹ * (Ebig * Pstar).trace := by
  intro Ebig
  unfold olsSensWeight
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Ebig, Matrix.kroneckerMap_apply,
    Matrix.one_apply, diagBlock, blockEntry]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    refine Finset.sum_eq_zero fun s _ => by simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Exact bound `|p̄_{n,ℓ}| ≤ 1` (Corollary 4.1, sharpened)**:
for any symmetric idempotent `P*_n` with `tr(P*_n) = qR > 0`, `|p̄_{n,ℓ}| ≤ 1`. -/
theorem abs_olsSensWeight_le_one {n T : ℕ}
    {Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ}
    (hPT : Pstarᵀ = Pstar) (hPI : Pstar * Pstar = Pstar)
    {qR : ℝ} (hq : 0 < qR) (htr : Pstar.trace = qR) (ℓ : VechIdx T) :
    |olsSensWeight Pstar qR ℓ| ≤ 1 := by
  rw [olsSensWeight_eq_trace, abs_mul, abs_of_pos (inv_pos.mpr hq)]
  set Ebig := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (vechBasis ℓ)
  have htr_le := abs_trace_mul_proj_le hPT hPI Ebig
  rw [htr] at htr_le
  have hEnorm : spectralNorm Ebig ≤ 1 :=
    (spectralNorm_one_kronecker_le (n := n) (vechBasis ℓ)).trans (spectralNorm_vechBasis_le_one ℓ)
  calc
    qR⁻¹ * |(Ebig * Pstar).trace|
      ≤ qR⁻¹ * (spectralNorm Ebig * qR) := mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr hq.le)
    _ ≤ qR⁻¹ * (1 * qR) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEnorm hq.le) (inv_nonneg.mpr hq.le)
    _ = 1 := by field_simp [hq.ne']

/-- Effective feasible OLS quadratic-form matrix (Corollary 4.1):
`A_{n,OLS,feas} = Cᵀ P*_n C - (q_n / n) ∑_ℓ p̄_{n,ℓ} H_{n,ℓ}`. -/
noncomputable def olsFeasMat {n T : ℕ}
    (C Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (pbar : VechIdx T → ℝ)
    (H : VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (qR nR : ℝ) : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ :=
  Cᵀ * Pstar * C - (qR / nR) • ∑ ℓ : VechIdx T, pbar ℓ • H ℓ

/-- Symmetry of `A_{n,OLS,feas}`. -/
lemma olsFeasMat_transpose {n T : ℕ}
    (C : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    {Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hPT : Pstarᵀ = Pstar)
    (pbar : VechIdx T → ℝ)
    {H : VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ}
    (hH : ∀ ℓ, (H ℓ)ᵀ = H ℓ) (qR nR : ℝ) :
    (olsFeasMat C Pstar pbar H qR nR)ᵀ = olsFeasMat C Pstar pbar H qR nR := by
  unfold olsFeasMat
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hPT, Matrix.mul_assoc, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 2
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Matrix.transpose_smul, hH ℓ]

/-- Uniform spectral-norm bound `‖A_{n,OLS,feas}‖₂ ≤ ‖C‖₂² ‖P*_n‖₂ + (q_n/n) m C_H = O(1)`
(Corollary 4.1, line 1351). -/
theorem olsFeasMat_spectralNorm_le {n T : ℕ}
    (C Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (pbar : VechIdx T → ℝ)
    (H : VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    {qR nR CH : ℝ} (hq : 0 ≤ qR) (hn : 0 < nR)
    (hpbar : ∀ ℓ, |pbar ℓ| ≤ 1)
    (hH : ∀ ℓ, spectralNorm (H ℓ) ≤ CH) :
    spectralNorm (olsFeasMat C Pstar pbar H qR nR) ≤
      (spectralNorm C) ^ 2 * spectralNorm Pstar +
        (qR / nR) * (Fintype.card (VechIdx T) : ℝ) * CH := by
  have h1 := glsPStarFeas_spectralNorm_le (Cᵀ * Pstar * C) pbar H
    hq hn zero_le_one hpbar hH
  have hbase : spectralNorm (Cᵀ * Pstar * C) ≤ (spectralNorm C) ^ 2 * spectralNorm Pstar := by
    have hCT : spectralNorm Cᵀ = spectralNorm C := spectralNorm_transpose C
    have hsub : ∀ X Y : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ,
        spectralNorm (X * Y) ≤ spectralNorm X * spectralNorm Y := by
      intro X Y
      refine spectralNorm_le_of_mulVec_le
        (mul_nonneg (spectralNorm_nonneg X) (spectralNorm_nonneg Y)) fun v => ?_
      have hcomp : (Matrix.toEuclideanLin (X * Y)) v =
          (Matrix.toEuclideanLin X) ((Matrix.toEuclideanLin Y) v) := by
        ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hcomp]
      calc
        ‖(Matrix.toEuclideanLin X) ((Matrix.toEuclideanLin Y) v)‖
          ≤ spectralNorm X * ‖(Matrix.toEuclideanLin Y) v‖ := euclidean_mulVec_norm_le X _
        _ ≤ spectralNorm X * (spectralNorm Y * ‖v‖) :=
            mul_le_mul_of_nonneg_left (euclidean_mulVec_norm_le Y v) (spectralNorm_nonneg X)
        _ = spectralNorm X * spectralNorm Y * ‖v‖ := by ring
    calc
      spectralNorm (Cᵀ * Pstar * C)
        ≤ spectralNorm (Cᵀ * Pstar) * spectralNorm C := hsub _ _
      _ ≤ (spectralNorm Cᵀ * spectralNorm Pstar) * spectralNorm C :=
          mul_le_mul_of_nonneg_right (hsub _ _) (spectralNorm_nonneg C)
      _ = (spectralNorm C) ^ 2 * spectralNorm Pstar := by rw [hCT]; ring
  have heq : olsFeasMat C Pstar pbar H qR nR =
      glsPStarFeas (Cᵀ * Pstar * C) pbar H qR nR := rfl
  rw [heq]
  linarith

/-- Frobenius-norm bound `tr((A_{n,OLS,feas})²) = O(q_n)` (Corollary 4.1, line 1351):
`frobNormSq (A_{n,OLS,feas}) ≤ 2 ‖C‖₂⁴ q_n + 2 (m C_H)² T (q_n / n) q_n`. -/
theorem olsFeasMat_frobNormSq_le {n T : ℕ}
    (C : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    {Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ}
    (hPT : Pstarᵀ = Pstar) (hPI : Pstar * Pstar = Pstar)
    (pbar : VechIdx T → ℝ)
    (H : VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    {qR : ℝ} (hq : 0 < qR) (hn : 0 < n) (htr : Pstar.trace = qR)
    {CH : ℝ}
    (hpbar : ∀ ℓ, |pbar ℓ| ≤ 1)
    (hH : ∀ ℓ, spectralNorm (H ℓ) ≤ CH) :
    frobNormSq (olsFeasMat C Pstar pbar H qR (n : ℝ)) ≤
      (2 * (spectralNorm C) ^ 4 +
        2 * ((Fintype.card (VechIdx T) : ℝ) * CH) ^ 2 * (T : ℝ) * (qR / (n : ℝ))) * qR := by
  set B₀ := Cᵀ * Pstar * C
  set D := olsFeasMat C Pstar pbar H qR (n : ℝ) - B₀
  have hsplit : olsFeasMat C Pstar pbar H qR (n : ℝ) = B₀ + D := by
    dsimp only [D]; abel
  have h2sq : frobNormSq (B₀ + D) ≤ 2 * frobNormSq B₀ + 2 * frobNormSq D := by
    unfold frobNormSq
    simp only [Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => ?_
    nlinarith [sq_nonneg (B₀ p r - D p r)]
  have hB₀ : frobNormSq B₀ ≤ (spectralNorm C) ^ 4 * qR := by
    have hPf : frobNormSq Pstar = qR := by
      rw [frobNormSq_eq_trace_sq_of_symm hPT, hPI, htr]
    have hCT : spectralNorm Cᵀ = spectralNorm C := spectralNorm_transpose C
    calc
      frobNormSq (Cᵀ * Pstar * C)
        ≤ frobNormSq (Cᵀ * Pstar) * (spectralNorm C) ^ 2 :=
          frobNormSq_mul_le_mul_spectralNorm_sq _ _
      _ ≤ ((spectralNorm Cᵀ) ^ 2 * frobNormSq Pstar) * (spectralNorm C) ^ 2 :=
          mul_le_mul_of_nonneg_right (frobNormSq_mul_le_spectralNorm_sq_mul _ _) (sq_nonneg _)
      _ = (spectralNorm C) ^ 4 * qR := by rw [hCT, hPf]; ring
  have hD : frobNormSq D ≤
      ((Fintype.card (VechIdx T) : ℝ) * CH) ^ 2 * (T : ℝ) * (qR / (n : ℝ)) * qR := by
    have h1 := glsPStarFeas_sub_PStar_frobNormSq_le B₀ pbar H hq hn zero_le_one hpbar hH
    have heq : glsPStarFeas B₀ pbar H qR (n : ℝ) - B₀ = D := rfl
    rw [heq] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hq.le
    rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at hmul
    refine hmul.trans_eq ?_; ring
  rw [hsplit]
  calc
    frobNormSq (B₀ + D)
      ≤ 2 * frobNormSq B₀ + 2 * frobNormSq D := h2sq
    _ ≤ 2 * ((spectralNorm C) ^ 4 * qR) +
        2 * (((Fintype.card (VechIdx T) : ℝ) * CH) ^ 2 * (T : ℝ) * (qR / (n : ℝ)) * qR) :=
        add_le_add (mul_le_mul_of_nonneg_left hB₀ zero_le_two)
          (mul_le_mul_of_nonneg_left hD zero_le_two)
    _ = (2 * (spectralNorm C) ^ 4 +
          2 * ((Fintype.card (VechIdx T) : ℝ) * CH) ^ 2 * (T : ℝ) * (qR / (n : ℝ))) * qR := by
        ring

end OLSMatrixBounds

/-! ### Corollary 4.1: Asymptotic Normality of Feasible Centered OLS Wald & Ratio Statistics -/

section Corollary41Main

/-- **Corollary 4.1 (`cor:WolsFeas`), Part 1 — Feasible Centered OLS Wald Test**:
Unconditionally (via `hallHeydeCorollary31`), the centered feasible OLS Wald statistic satisfies:
`(√q_n / ν̂_{OLS,feas}) · (W_{n,OLS} - q_n⁻¹ tr(Σ̂ P*_n)) ⇒ N(0, 1)`. -/
theorem corollary_4_1_ols_wald_asymNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ}
    (qR : ℕ → ℝ)
    (Aols : (n : ℕ) → Ω → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (e : (n : ℕ) → Ω → Fin n → Fin T → ℝ)
    (Wols trHat νOlsSq νHatSq : ℕ → Ω → ℝ)
    (E : ℕ → Set Ω)
    (M : MartingaleDifferenceArray μ)
    (hA_symm : ∀ n ω, (Aols n ω)ᵀ = Aols n ω)
    (hE_meas : ∀ n, MeasurableSet (E n))
    (hν_meas : ∀ n, Measurable (νOlsSq n))
    (hE_prob : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hq_pos : ∀ n, 0 < qR n)
    (hq_growth : Tendsto (fun n => ((Nat.clog 2 n : ℝ) ^ 2) / qR n) atTop (𝓝 0))
    (hq_atTop : Tendsto qR atTop atTop)
    (hν_pos_prob : ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ {ω | νOlsSq n ω < c} ≤ δ)
    -- Expansion (line 1348–1349):
    -- `√q_n (W_OLS - q⁻¹ tr(Σ̂ P*)) - q⁻¹/² (ε*ᵀ A_OLS ε* - tr(A_OLS)) →ᵖ 0`:
    (hExp : TendstoInMeasure μ
      (fun n ω => Real.sqrt (qR n) * (Wols n ω - trHat n ω) -
        (quadForm (Aols n ω) (stackVec (e n ω)) - (Aols n ω).trace) / Real.sqrt (qR n))
      atTop (fun _ => (0 : ℝ)))
    (hM_eq : ∀ n, ∀ ω ∈ E n,
      ∀ i : Fin n,
        M.ξ n i ω =
          (mdaDiagTerm (Aols n ω) (e n ω) i + mdaCrossTerm (Aols n ω) (e n ω) i) /
            (Real.sqrt (qR n) * Real.sqrt (νOlsSq n ω)))
    (hCondVar_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn
        (fun ω => ((∑ i : Fin n,
          (μ[fun ω' => (M.ξ n i ω') ^ 2 | M.ℱ n i.castSucc] ω)) - 1) ^ 2)
        (E n ∩ {ω | c ≤ νOlsSq n ω}) μ)
    (hCondVar_bound : ∃ C₃ : ℝ, ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νOlsSq n ω}),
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
        (E n ∩ {ω | c ≤ νOlsSq n ω}) μ)
    (hLind_bound : ∃ (C₇ δ : ℝ), 0 < δ ∧ ∀ (ε : ℝ), 0 < ε → ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νOlsSq n ω}),
        (∑ i : Fin n,
          (μ[fun ω' => if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
            M.ℱ n i.castSucc] ω)) ∂μ
        ≤ C₇ / (ε ^ δ * (qR n) ^ (δ / 2) * c ^ (1 + δ / 2)))
    (hνhat_conv : TendstoInMeasure μ (fun n ω => νHatSq n ω - νOlsSq n ω)
      atTop (fun _ => (0 : ℝ)))
    (hνHat_meas : ∀ n, AEMeasurable (νHatSq n) μ)
    (hNum_meas : ∀ n, AEMeasurable
      (fun ω => (quadForm (Aols n ω) (stackVec (e n ω)) - (Aols n ω).trace) /
        (Real.sqrt (qR n) * Real.sqrt (νOlsSq n ω))) μ)
    (hWols_scaled_meas : ∀ n, AEMeasurable
      (fun ω => Real.sqrt (qR n) * (Wols n ω - trHat n ω) / Real.sqrt (νOlsSq n ω)) μ)
    (hStat_meas : ∀ n, AEMeasurable
      (fun ω => (Real.sqrt (qR n) / Real.sqrt (νHatSq n ω)) * (Wols n ω - trHat n ω)) μ) :
    TendstoInDistribution
      (fun n ω => (Real.sqrt (qR n) / Real.sqrt (νHatSq n ω)) * (Wols n ω - trHat n ω))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  -- Directly invoke `theorem_4_2_part_i_feasible_gls_F_asymNorm` with `Dhat ≡ 1`
  -- and `Fhat n ω = (Wols n ω - trHat n ω) + 1`!
  have hD_one : TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) => (1 : ℝ)) atTop (fun _ => (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hempty : {ω : Ω | ε ≤ dist (1 : ℝ) 1} = ∅ := by
      ext ω; simp [not_le.mpr hε]
    simp only [hempty, measure_empty, tendsto_const_nhds]
  have hres := theorem_4_2_part_i_feasible_gls_F_asymNorm qR Aols e
    (fun n ω => (Wols n ω - trHat n ω) + 1)
    (fun n ω => Wols n ω - trHat n ω)
    (fun _ _ => (1 : ℝ))
    νOlsSq νHatSq E M hA_symm hE_meas hν_meas hE_prob hq_pos hq_growth hq_atTop
    hν_pos_prob
    (fun _ _ _ _ => by ring)
    hExp hM_eq hCondVar_int hCondVar_bound hLind_nonneg hLind_int hLind_bound
    hD_one hνhat_conv
    (fun _ => aemeasurable_const)
    hνHat_meas hNum_meas hWols_scaled_meas
    (by simpa [add_sub_cancel_right] using hStat_meas)
  simpa [add_sub_cancel_right] using hres

/-- **Corollary 4.1 (`cor:WolsFeas`), Part 2 — Feasible Ratio Statistic `Ĝ_n`**:
Since `Ĝ_n = (W_{n,OLS} - trHat_n) / trHat_n`, whenever `trHat_n ≠ 0` on events `E_n` with
`μ(E_nᶜ) → 0`,
`(√q_n · trHat_n / ν̂_{OLS,feas}) · Ĝ_n ⇒ N(0, 1)`. -/
theorem corollary_4_1_ols_ratio_asymNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {qR : ℕ → ℝ} {Wols trHat νHatSq Ghat : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    (hWald : TendstoInDistribution
      (fun n ω => (Real.sqrt (qR n) / Real.sqrt (νHatSq n ω)) * (Wols n ω - trHat n ω))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1))
    (hE_prob : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hG_def : ∀ n, ∀ ω ∈ E n, trHat n ω ≠ 0 ∧ Ghat n ω = (Wols n ω - trHat n ω) / trHat n ω)
    (hG_meas : ∀ n, AEMeasurable
      (fun ω => (Real.sqrt (qR n) * trHat n ω / Real.sqrt (νHatSq n ω)) * Ghat n ω) μ) :
    TendstoInDistribution
      (fun n ω => (Real.sqrt (qR n) * trHat n ω / Real.sqrt (νHatSq n ω)) * Ghat n ω)
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_agree_on_event hWald hE_prob ?_ hG_meas
  intro n ω hωE
  obtain ⟨htr_ne, hGeq⟩ := hG_def n ω hωE
  rw [hGeq]
  field_simp [htr_ne]

end Corollary41Main

end FixedEffects
