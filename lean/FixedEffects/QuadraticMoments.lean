import FixedEffects.BlockLinearAlgebra
import Mathlib.Probability.ConditionalExpectation

/-!
# Exact Conditional Moments and Variance Lower Bounds for Quadratic Forms

Formalizes the finite-sample conditional moment identities and deterministic variance
lower bounds underlying Theorem 4.1 and Theorem 4.2 of
*Linear hypothesis tests over fixed effects with serially correlated panels*:

* **Lemma A.2 (`lem:crossprod`)**: Fourth cross-product moments of Cholesky-transformed
  errors `ε*ᵢ = L⁻¹ εᵢ` expressed as lower-triangular sums of conditional fourth moments
  of `εᵢ`.
* **Lemma A.3(ii) (`prop:mean1`)**: Conditional expectations `E[ε*ᵀ A ε* | W] = tr(A)`,
  yielding `E[N_n | W] = 1`, `E[D_n | W] = 1`, `E[ε*ᵀ P* ε* | W] = 0`, and the exact
  algebraic identity `F_n - 1 = (q⁻¹ ε*ᵀ P* ε*) / D_n`.
* **Lemma A.4 (`lem:Fvar`)**: Exact conditional variance `ν_F² = Var(q⁻¹/² ε*ᵀ P* ε* | W)`
  for balanced panels.
* **Lemma A.5 (`lem:varlb`)**: Exact cumulant variance representation for general symmetric
  `W`-measurable `A_n`, and deterministic lower bound
  `ν_A² ≥ min(c₁, 2) · q⁻¹ tr(A_n²)` with `c₁ = c₀ / ‖L‖₂⁴ = c₀ / λ_max(Ω)²`,
  specializing to `ν_F² ≥ min(c₁, 2) (1 + d_n) ≥ min(c₁, 2) > 0`.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators
open Matrix HansenEconometrics

namespace FixedEffects

/-! ### Helper: Frobenius norm submultiplicativity with spectral norm -/

section FrobSpectral

lemma frobNormSq_transpose {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  rfl

lemma dotProduct_le_euclidean_norm_mul {α : Type*} [Fintype α]
    (u v : EuclideanSpace ℝ α) :
    dotProduct u.ofLp v.ofLp ≤ ‖u‖ * ‖v‖ := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) u.ofLp v.ofLp
  have hsq : (dotProduct u.ofLp v.ofLp) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, euclidean_norm_sq, euclidean_norm_sq]
    exact h1
  nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]

lemma spectralNorm_transpose_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℝ) :
    spectralNorm Mᵀ ≤ spectralNorm M := by
  refine spectralNorm_le_of_mulVec_le (spectralNorm_nonneg M) fun v => ?_
  set u : EuclideanSpace ℝ β := (Matrix.toEuclideanLin Mᵀ) v
  by_cases hu : ‖u‖ = 0
  · rw [hu]; exact mul_nonneg (spectralNorm_nonneg M) (norm_nonneg v)
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hsq : ‖u‖ ^ 2 ≤ spectralNorm M * ‖v‖ * ‖u‖ := by
      have hinner : ‖u‖ ^ 2 = dotProduct v.ofLp ((Matrix.toEuclideanLin M) u).ofLp := by
        rw [euclidean_norm_sq]
        have h1 : ∑ j : β, (u.ofLp j) ^ 2 = dotProduct u.ofLp (Mᵀ *ᵥ v.ofLp) := by
          simp [u, dotProduct, Matrix.toLpLin_apply, sq]
        rw [h1, dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm]
        rfl
      rw [hinner]
      calc
        dotProduct v.ofLp ((Matrix.toEuclideanLin M) u).ofLp
          ≤ ‖v‖ * ‖(Matrix.toEuclideanLin M) u‖ := dotProduct_le_euclidean_norm_mul v _
        _ ≤ ‖v‖ * (spectralNorm M * ‖u‖) :=
            mul_le_mul_of_nonneg_left (euclidean_mulVec_norm_le M u) (norm_nonneg v)
        _ = spectralNorm M * ‖v‖ * ‖u‖ := by ring
    nlinarith

lemma spectralNorm_transpose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) :
    spectralNorm Aᵀ = spectralNorm A :=
  le_antisymm (spectralNorm_transpose_le A) (by simpa using spectralNorm_transpose_le Aᵀ)

/-- Submultiplicativity: `‖A B‖_F² ≤ ‖A‖₂² ‖B‖_F²`. -/
lemma frobNormSq_mul_le_spectralNorm_sq_mul {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    frobNormSq (A * B) ≤ (spectralNorm A) ^ 2 * frobNormSq B := by
  have hcol : ∀ k : γ, ∑ i : α, ((A * B) i k) ^ 2 ≤
      (spectralNorm A) ^ 2 * ∑ j : β, (B j k) ^ 2 := by
    intro k
    let v : EuclideanSpace ℝ β := WithLp.toLp 2 (fun j => B j k)
    have hv : ‖v‖ ^ 2 = ∑ j : β, (B j k) ^ 2 := by
      rw [euclidean_norm_sq]
    have hAv : ‖(Matrix.toEuclideanLin A) v‖ ^ 2 = ∑ i : α, ((A * B) i k) ^ 2 := by
      rw [euclidean_norm_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, v]
    rw [← hv, ← hAv, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (euclidean_mulVec_norm_le A v) 2
  unfold frobNormSq
  rw [Finset.sum_comm]
  calc
    ∑ k : γ, ∑ i : α, ((A * B) i k) ^ 2
      ≤ ∑ k : γ, (spectralNorm A) ^ 2 * ∑ j : β, (B j k) ^ 2 :=
        Finset.sum_le_sum fun k _ => hcol k
    _ = (spectralNorm A) ^ 2 * ∑ k : γ, ∑ j : β, (B j k) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (spectralNorm A) ^ 2 * ∑ j : β, ∑ k : γ, (B j k) ^ 2 := by rw [Finset.sum_comm]

/-- Right submultiplicativity: `‖A B‖_F² ≤ ‖A‖_F² ‖B‖₂²`. -/
lemma frobNormSq_mul_le_mul_spectralNorm_sq {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * (spectralNorm B) ^ 2 := by
  calc
    frobNormSq (A * B)
      = frobNormSq (A * B)ᵀ := (frobNormSq_transpose _).symm
    _ = frobNormSq (Bᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
    _ ≤ (spectralNorm Bᵀ) ^ 2 * frobNormSq Aᵀ := frobNormSq_mul_le_spectralNorm_sq_mul Bᵀ Aᵀ
    _ = frobNormSq A * (spectralNorm B) ^ 2 := by
        rw [spectralNorm_transpose, frobNormSq_transpose, mul_comm]

/-- For `L` and `B`, `‖Lᵀ B L‖_F² ≤ ‖L‖₂⁴ ‖B‖_F²`. -/
lemma frobNormSq_conj_le {T : ℕ} (L B : Matrix (Fin T) (Fin T) ℝ) :
    frobNormSq (Lᵀ * B * L) ≤ (spectralNorm L) ^ 4 * frobNormSq B := by
  calc
    frobNormSq (Lᵀ * B * L)
      ≤ frobNormSq (Lᵀ * B) * (spectralNorm L) ^ 2 :=
        frobNormSq_mul_le_mul_spectralNorm_sq (Lᵀ * B) L
    _ ≤ ((spectralNorm Lᵀ) ^ 2 * frobNormSq B) * (spectralNorm L) ^ 2 := by
        gcongr
        exact frobNormSq_mul_le_spectralNorm_sq_mul Lᵀ B
    _ = (spectralNorm L) ^ 4 * frobNormSq B := by
        rw [spectralNorm_transpose]; ring

end FrobSpectral

/-! ### Conditional expectation finite-sum helper -/

section CondExpHelpers

lemma condExp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {m : MeasurableSpace Ω}
    {μ : Measure Ω} {s : Finset ι} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω => ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω => ∑ i ∈ s, (μ[f i | m] ω) := by
  have hfun : (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by
    funext ω; simp [Finset.sum_apply]
  rw [hfun]
  filter_upwards [condExp_finset_sum hf m] with ω hω
  simpa [Finset.sum_apply] using hω

lemma condExp_const_mul_fun {Ω : Type*} [MeasurableSpace Ω] {m : MeasurableSpace Ω}
    {μ : Measure Ω} (c : ℝ) (f : Ω → ℝ) :
    μ[fun ω => c * f ω | m] =ᵐ[μ] fun ω => c * (μ[f | m] ω) := by
  have hfun : (fun ω => c * f ω) = c • f := by
    funext ω; simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  filter_upwards [condExp_smul c f m] with ω hω
  simpa [Pi.smul_apply, smul_eq_mul] using hω

end CondExpHelpers

/-! ### Lemma A.2 (`lem:crossprod`): Fourth Moments of Cholesky-Transformed Errors -/

section CrossProdMoments

/-- The `i`-th individual's Cholesky-transformed error `ε*_{it} = (L⁻¹ εᵢ)_t`. -/
noncomputable def epsStar {Ω : Type*} {n T : ℕ}
    (L : Matrix (Fin T) (Fin T) ℝ) [Invertible L]
    (ε : Fin n → Fin T → Ω → ℝ) (i : Fin n) (t : Fin T) (ω : Ω) : ℝ :=
  ∑ e : Fin T, (⅟ L) t e * ε i e ω

/-- Lower-triangular sum identity: when `L` is lower triangular with positive diagonal,
`ε*_{it} = ∑_{e ≤ t} (L⁻¹)_{t,e} ε_{ie}`. -/
lemma epsStar_eq_sum_le {Ω : Type*} {n T : ℕ}
    {L : Matrix (Fin T) (Fin T) ℝ} [Invertible L]
    (hL : IsLowerTriangularPosDiag L)
    (ε : Fin n → Fin T → Ω → ℝ) (i : Fin n) (t : Fin T) (ω : Ω) :
    epsStar L ε i t ω =
      ∑ e ∈ Finset.univ.filter (· ≤ t), (⅟ L) t e * ε i e ω := by
  unfold epsStar
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
  have hgt : t < e := not_le.mp (fun hle => he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hle⟩))
  rw [inv_lowerTriangular hL t e hgt, zero_mul]

/-- **Lemma A.2 (`lem:crossprod`)**: Conditional fourth cross-product moments of `ε* = C⁻¹ ε`
given `m_W` equal the fourfold lower-triangular linear combination of conditional fourth
cross-product moments of `ε`. -/
theorem condExp_epsStar_four {Ω : Type*} [MeasurableSpace Ω] {mW : MeasurableSpace Ω}
    (μ : Measure Ω)
    {n T : ℕ} {L : Matrix (Fin T) (Fin T) ℝ} [Invertible L]
    (hL : IsLowerTriangularPosDiag L)
    (ε : Fin n → Fin T → Ω → ℝ) (i : Fin n) (t s u v : Fin T)
    (hint : ∀ e d f g : Fin T,
      Integrable (fun ω => ε i e ω * ε i d ω * ε i f ω * ε i g ω) μ) :
    μ[fun ω => epsStar L ε i t ω * epsStar L ε i s ω *
          epsStar L ε i u ω * epsStar L ε i v ω | mW]
      =ᵐ[μ]
    fun ω =>
      ∑ e ∈ Finset.univ.filter (· ≤ t),
      ∑ d ∈ Finset.univ.filter (· ≤ s),
      ∑ f ∈ Finset.univ.filter (· ≤ u),
      ∑ g ∈ Finset.univ.filter (· ≤ v),
        ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
          (μ[fun ω' => ε i e ω' * ε i d ω' * ε i f ω' * ε i g ω' | mW] ω) := by
  set St := Finset.univ.filter (· ≤ t)
  set Ss := Finset.univ.filter (· ≤ s)
  set Su := Finset.univ.filter (· ≤ u)
  set Sv := Finset.univ.filter (· ≤ v)
  have hexpand :
      (fun ω => epsStar L ε i t ω * epsStar L ε i s ω *
          epsStar L ε i u ω * epsStar L ε i v ω) =
      fun ω =>
        ∑ e ∈ St, ∑ d ∈ Ss, ∑ f ∈ Su, ∑ g ∈ Sv,
          ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
            (ε i e ω * ε i d ω * ε i f ω * ε i g ω) := by
    funext ω
    simp_rw [epsStar_eq_sum_le hL]
    calc
      (∑ e ∈ St, (⅟ L) t e * ε i e ω) * (∑ d ∈ Ss, (⅟ L) s d * ε i d ω) *
          (∑ f ∈ Su, (⅟ L) u f * ε i f ω) * (∑ g ∈ Sv, (⅟ L) v g * ε i g ω)
        = (∑ e ∈ St, (⅟ L) t e * ε i e ω *
            ((∑ d ∈ Ss, (⅟ L) s d * ε i d ω) *
             ((∑ f ∈ Su, (⅟ L) u f * ε i f ω) *
              (∑ g ∈ Sv, (⅟ L) v g * ε i g ω)))) := by
          rw [mul_assoc, mul_assoc, Finset.sum_mul]
      _ = ∑ e ∈ St, ∑ d ∈ Ss, ∑ f ∈ Su, ∑ g ∈ Sv,
            ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
              (ε i e ω * ε i d ω * ε i f ω * ε i g ω) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
  rw [hexpand]
  have hint_term : ∀ e d f g : Fin T,
      Integrable (fun ω => ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
        (ε i e ω * ε i d ω * ε i f ω * ε i g ω)) μ := fun e d f g =>
    (hint e d f g).const_mul _
  have hsum1 := condExp_finset_sum_fun (m := mW) (μ := μ) (s := St)
    (f := fun e ω => ∑ d ∈ Ss, ∑ f ∈ Su, ∑ g ∈ Sv,
      ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
        (ε i e ω * ε i d ω * ε i f ω * ε i g ω))
    (fun e _ => integrable_finset_sum _ fun d _ => integrable_finset_sum _ fun f _ =>
      integrable_finset_sum _ fun g _ => hint_term e d f g)
  have hinner1 : ∀ e ∈ St,
      μ[fun ω => ∑ d ∈ Ss, ∑ f ∈ Su, ∑ g ∈ Sv,
          ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
            (ε i e ω * ε i d ω * ε i f ω * ε i g ω) | mW] =ᵐ[μ]
      fun ω => ∑ d ∈ Ss, ∑ f ∈ Su, ∑ g ∈ Sv,
          ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
            (μ[fun ω' => ε i e ω' * ε i d ω' * ε i f ω' * ε i g ω' | mW] ω) := by
    intro e _
    have hsum2 := condExp_finset_sum_fun (m := mW) (μ := μ) (s := Ss)
      (f := fun d ω => ∑ f ∈ Su, ∑ g ∈ Sv,
        ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
          (ε i e ω * ε i d ω * ε i f ω * ε i g ω))
      (fun d _ => integrable_finset_sum _ fun f _ =>
        integrable_finset_sum _ fun g _ => hint_term e d f g)
    have hinner2 : ∀ d ∈ Ss,
        μ[fun ω => ∑ f ∈ Su, ∑ g ∈ Sv,
            ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
              (ε i e ω * ε i d ω * ε i f ω * ε i g ω) | mW] =ᵐ[μ]
        fun ω => ∑ f ∈ Su, ∑ g ∈ Sv,
            ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
              (μ[fun ω' => ε i e ω' * ε i d ω' * ε i f ω' * ε i g ω' | mW] ω) := by
      intro d _
      have hsum3 := condExp_finset_sum_fun (m := mW) (μ := μ) (s := Su)
        (f := fun f ω => ∑ g ∈ Sv,
          ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
            (ε i e ω * ε i d ω * ε i f ω * ε i g ω))
        (fun f _ => integrable_finset_sum _ fun g _ => hint_term e d f g)
      have hinner3 : ∀ f ∈ Su,
          μ[fun ω => ∑ g ∈ Sv,
              ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
                (ε i e ω * ε i d ω * ε i f ω * ε i g ω) | mW] =ᵐ[μ]
          fun ω => ∑ g ∈ Sv,
              ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
                (μ[fun ω' => ε i e ω' * ε i d ω' * ε i f ω' * ε i g ω' | mW] ω) := by
        intro f _
        have hsum4 := condExp_finset_sum_fun (m := mW) (μ := μ) (s := Sv)
          (f := fun g ω =>
            ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
              (ε i e ω * ε i d ω * ε i f ω * ε i g ω))
          (fun g _ => hint_term e d f g)
        have hinner4 : ∀ g ∈ Sv,
            μ[fun ω => ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
                (ε i e ω * ε i d ω * ε i f ω * ε i g ω) | mW] =ᵐ[μ]
            fun ω => ((⅟ L) t e * (⅟ L) s d * (⅟ L) u f * (⅟ L) v g) *
                (μ[fun ω' => ε i e ω' * ε i d ω' * ε i f ω' * ε i g ω' | mW] ω) :=
          fun g _ => condExp_const_mul_fun _ _
        have hall4 := (ae_ball_iff (Finset.countable_toSet Sv)).mpr hinner4
        filter_upwards [hsum4, hall4] with ω hω1 hω2
        exact hω1.trans (Finset.sum_congr rfl hω2)
      have hall3 := (ae_ball_iff (Finset.countable_toSet Su)).mpr hinner3
      filter_upwards [hsum3, hall3] with ω hω1 hω2
      exact hω1.trans (Finset.sum_congr rfl hω2)
    have hall2 := (ae_ball_iff (Finset.countable_toSet Ss)).mpr hinner2
    filter_upwards [hsum2, hall2] with ω hω1 hω2
    exact hω1.trans (Finset.sum_congr rfl hω2)
  have hall1 := (ae_ball_iff (Finset.countable_toSet St)).mpr hinner1
  filter_upwards [hsum1, hall1] with ω hω1 hω2
  exact hω1.trans (Finset.sum_congr rfl hω2)

end CrossProdMoments

/-! ### Algebraic Quadratic-Form Mean, Variance, and Lower Bound (Lemmas A.3(ii), A.4, A.5) -/

section QuadraticFormMoments

/-- Quadratic form `xᵀ A x = ∑ p, ∑ q, A p q * x p * x q`. -/
def quadForm {α : Type*} [Fintype α] (A : Matrix α α ℝ) (x : α → ℝ) : ℝ :=
  dotProduct x (A *ᵥ x)

lemma quadForm_eq_sum {α : Type*} [Fintype α] (A : Matrix α α ℝ) (x : α → ℝ) :
    quadForm A x = ∑ p : α, ∑ q : α, A p q * (x p * x q) := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- **Lemma A.3(ii) (`prop:mean1`)**: Exact algebraic identity `F_n - 1 = (q⁻¹ ε*ᵀ P* ε*) / D_n`
for the infeasible GLS `F`-statistic `F_n = N_n / D_n`. -/
theorem glsFStat_sub_one_eq {N p q : Type*}
    [Fintype N] [Fintype p] [Fintype q]
    [DecidableEq N] [DecidableEq p] [DecidableEq q]
    (Wtilde : Matrix N p ℝ) (Rt : Matrix p q ℝ) (e : N → ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)]
    (hq : (Fintype.card q : ℝ) ≠ 0)
    (hdf : (Fintype.card N : ℝ) - Fintype.card p ≠ 0) :
    let qR : ℝ := Fintype.card q
    let dfR : ℝ := (Fintype.card N : ℝ) - Fintype.card p
    let dn : ℝ := qR / dfR
    let Nn : ℝ := quadForm (glsRestrProj Wtilde Rt) e / qR
    let Dn : ℝ := quadForm (annihilatorMatrix Wtilde) e / dfR
    Dn ≠ 0 →
    Nn / Dn - 1 = (quadForm (glsPStar Wtilde Rt dn) e / qR) / Dn := by
  intro qR dfR dn Nn Dn hDn
  have hQ : quadForm (glsPStar Wtilde Rt dn) e =
      quadForm (glsRestrProj Wtilde Rt) e - dn * quadForm (annihilatorMatrix Wtilde) e := by
    unfold quadForm glsPStar
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hQ]
  dsimp only [Nn, Dn, dn] at hDn ⊢
  have hQann : quadForm (annihilatorMatrix Wtilde) e ≠ 0 := by
    intro h0; apply hDn; simp [h0]
  have hqR : qR ≠ 0 := hq
  have hdfR : dfR ≠ 0 := hdf
  field_simp [hqR, hdfR, hQann]

/-- **Lemma A.3(ii) (`prop:mean1`)**: Conditional expectation of a quadratic form `ε*ᵀ A ε*`
given `m_W`, when `A` is `m_W`-measurable and `E[ε*ₚ ε*_q | m_W] = δ_{pq}`. -/
theorem condExp_quadForm_eq_trace {Ω : Type*} [MeasurableSpace Ω] {mW : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {α : Type*} [Fintype α] [DecidableEq α]
    (A : Ω → Matrix α α ℝ) (e : α → Ω → ℝ)
    (hA_meas : ∀ p q, StronglyMeasurable[mW] (fun ω => A ω p q))
    (hint_prod : ∀ p q, Integrable (fun ω => A ω p q * (e p ω * e q ω)) μ)
    (hint_ee : ∀ p q, Integrable (fun ω => e p ω * e q ω) μ)
    (hcov : ∀ p q, μ[fun ω => e p ω * e q ω | mW] =ᵐ[μ]
      fun _ => if p = q then (1 : ℝ) else 0) :
    μ[fun ω => quadForm (A ω) (fun p => e p ω) | mW] =ᵐ[μ]
      fun ω => (A ω).trace := by
  have hexp : (fun ω => quadForm (A ω) (fun p => e p ω)) =
      fun ω => ∑ p : α, ∑ q : α, A ω p q * (e p ω * e q ω) := by
    funext ω; exact quadForm_eq_sum (A ω) (fun p => e p ω)
  rw [hexp]
  have hsum1 := condExp_finset_sum_fun (m := mW) (μ := μ) (s := Finset.univ)
    (f := fun p ω => ∑ q : α, A ω p q * (e p ω * e q ω))
    (fun p _ => integrable_finset_sum _ fun q _ => hint_prod p q)
  have hinner : ∀ p : α,
      μ[fun ω => ∑ q : α, A ω p q * (e p ω * e q ω) | mW] =ᵐ[μ]
        fun ω => A ω p p := by
    intro p
    have hsum2 := condExp_finset_sum_fun (m := mW) (μ := μ) (s := Finset.univ)
      (f := fun q ω => A ω p q * (e p ω * e q ω))
      (fun q _ => hint_prod p q)
    have hterm : ∀ q : α,
        μ[fun ω => A ω p q * (e p ω * e q ω) | mW] =ᵐ[μ]
          fun ω => A ω p q * (if p = q then (1 : ℝ) else 0) := by
      intro q
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := mW) (μ := μ)
        (hA_meas p q) (hint_prod p q) (hint_ee p q)
      filter_upwards [hpull, hcov p q] with ω hω1 hω2
      change μ[(fun ω' => A ω' p q) * (fun ω' => e p ω' * e q ω') | mW] ω = _
      rw [hω1]
      change A ω p q * μ[fun ω' => e p ω' * e q ω' | mW] ω = _
      rw [hω2]
    have hall := ae_all_iff.mpr hterm
    filter_upwards [hsum2, hall] with ω hω1 hω2
    have hsimp : (∑ q : α, μ[fun ω' => A ω' p q * (e p ω' * e q ω') | mW] ω) =
        ∑ q : α, A ω p q * (if p = q then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun q _ => hω2 q
    rw [hω1, hsimp]
    simp
  have hall := ae_all_iff.mpr hinner
  filter_upwards [hsum1, hall] with ω hω1 hω2
  have htr : (A ω).trace = ∑ p : α, A ω p p := rfl
  rw [htr, hω1]
  exact Finset.sum_congr rfl fun p _ => hω2 p

/-- The fourth cumulant tensor of standardized errors `ε*ᵢ`:
`κ*_{tsuv} = μ*_{tsuv} - δ_{ts}δ_{uv} - δ_{tu}δ_{sv} - δ_{tv}δ_{su}`. -/
def fourthCumulant {T : ℕ} (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ)
    (t s u v : Fin T) : ℝ :=
  μ4 t s u v
    - (if t = s then 1 else 0) * (if u = v then 1 else 0)
    - (if t = u then 1 else 0) * (if s = v then 1 else 0)
    - (if t = v then 1 else 0) * (if s = u then 1 else 0)

/-- The cumulant variance expression `ν_A²` for a symmetric `(nT) × (nT)` matrix `A`:
`ν_A² = q⁻¹ ∑_{t,s,u,v} κ*_{tsuv} ∑ᵢ A_{ii,ts} A_{ii,uv} + 2 q⁻¹ tr(A²)`. -/
noncomputable def quadFormCumulantVar {n T : ℕ}
    (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ)
    (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (qR : ℝ) : ℝ :=
  qR⁻¹ * (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
      fourthCumulant μ4 t s u v *
        (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v))
    + 2 * qR⁻¹ * (A * A).trace

/-- **Lemma A.4 (`lem:Fvar`) — algebraic equivalence**:
For symmetric `A` with `tr(A²) = q (1 + d_n)` (in particular `A = P*`),
`quadFormCumulantVar μ4 A q` equals the exact formula displayed in Theorem 4.1 & Lemma A.4. -/
theorem quadFormCumulantVar_eq_thm41_formula {n T : ℕ}
    (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ)
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A)
    {qR dn : ℝ} (hq : qR ≠ 0) (htr : (A * A).trace = qR * (1 + dn)) :
    quadFormCumulantVar μ4 A qR =
      qR⁻¹ * (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        μ4 t s u v * (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v))
      - qR⁻¹ * (∑ i : Fin n,
          ((∑ t : Fin T, ∑ s : Fin T, diagBlock A i t t * diagBlock A i s s) +
            2 * (∑ t : Fin T, ∑ s : Fin T, (diagBlock A i t s) ^ 2)))
      + 2 * (1 + dn) := by
  have hsymm : ∀ (i : Fin n) (t s : Fin T), A (i, s) (i, t) = A (i, t) (i, s) := fun i t s => by
    have := congr_fun (congr_fun hA (i, t)) (i, s)
    simpa [Matrix.transpose_apply] using this
  have hS1 :
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        ((if t = s then (1 : ℝ) else 0) * (if u = v then (1 : ℝ) else 0)) *
          (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v)) =
      ∑ i : Fin n, ∑ t : Fin T, ∑ u : Fin T, diagBlock A i t t * diagBlock A i u u := by
    have hinner : ∀ t s u v : Fin T,
        ((if t = s then (1 : ℝ) else 0) * (if u = v then (1 : ℝ) else 0)) *
          (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v) =
        ∑ i : Fin n,
          (if t = s then diagBlock A i t t else 0) *
          (if u = v then diagBlock A i u u else 0) := by
      intro t s u v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : t = s <;> by_cases h2 : u = v <;> simp [h1, h2]
    simp_rw [hinner]
    calc
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T, ∑ i : Fin n,
          (if t = s then diagBlock A i t t else 0) *
          (if u = v then diagBlock A i u u else 0))
        = ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ i : Fin n, ∑ v : Fin T,
            (if t = s then diagBlock A i t t else 0) *
            (if u = v then diagBlock A i u u else 0) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ i : Fin n,
            (if t = s then diagBlock A i t t else 0) * diagBlock A i u u := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]; simp
      _ = ∑ t : Fin T, ∑ s : Fin T, ∑ i : Fin n, ∑ u : Fin T,
            (if t = s then diagBlock A i t t else 0) * diagBlock A i u u := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : Fin T, ∑ i : Fin n, ∑ s : Fin T, ∑ u : Fin T,
            (if t = s then diagBlock A i t t else 0) * diagBlock A i u u := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T,
            (if t = s then diagBlock A i t t else 0) * diagBlock A i u u := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ t : Fin T, ∑ u : Fin T, diagBlock A i t t * diagBlock A i u u := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_mul]; simp
  have hS2 :
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        ((if t = u then (1 : ℝ) else 0) * (if s = v then (1 : ℝ) else 0)) *
          (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v)) =
      ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, (diagBlock A i t s) ^ 2 := by
    have hinner : ∀ t s u v : Fin T,
        ((if t = u then (1 : ℝ) else 0) * (if s = v then (1 : ℝ) else 0)) *
          (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v) =
        ∑ i : Fin n,
          if t = u ∧ s = v then (diagBlock A i t s) ^ 2 else 0 := by
      intro t s u v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : t = u <;> by_cases h2 : s = v <;> simp [h1, h2, sq]
    simp_rw [hinner]
    calc
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T, ∑ i : Fin n,
          if t = u ∧ s = v then (diagBlock A i t s) ^ 2 else 0)
        = ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ i : Fin n, ∑ v : Fin T,
            if t = u ∧ s = v then (diagBlock A i t s) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : Fin T, ∑ s : Fin T, ∑ i : Fin n, ∑ u : Fin T, ∑ v : Fin T,
            if t = u ∧ s = v then (diagBlock A i t s) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : Fin T, ∑ i : Fin n, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
            if t = u ∧ s = v then (diagBlock A i t s) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
            if t = u ∧ s = v then (diagBlock A i t s) ^ 2 else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, (diagBlock A i t s) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
            Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single t]
          · simp
          · intro u _ hne; refine Finset.sum_eq_zero fun v _ => by simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ t) h
  have hS3 :
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        ((if t = v then (1 : ℝ) else 0) * (if s = u then (1 : ℝ) else 0)) *
          (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v)) =
      ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, (diagBlock A i t s) ^ 2 := by
    have hinner : ∀ t s u v : Fin T,
        ((if t = v then (1 : ℝ) else 0) * (if s = u then (1 : ℝ) else 0)) *
          (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v) =
        ∑ i : Fin n,
          if t = v ∧ s = u then (diagBlock A i t s) ^ 2 else 0 := by
      intro t s u v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : t = v
      · by_cases h2 : s = u
        · subst h1; subst h2
          simp only [↓reduceIte, mul_one, one_mul, and_self, diagBlock, blockEntry, hsymm, sq]
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hinner]
    calc
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T, ∑ i : Fin n,
          if t = v ∧ s = u then (diagBlock A i t s) ^ 2 else 0)
        = ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ i : Fin n, ∑ v : Fin T,
            if t = v ∧ s = u then (diagBlock A i t s) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : Fin T, ∑ s : Fin T, ∑ i : Fin n, ∑ u : Fin T, ∑ v : Fin T,
            if t = v ∧ s = u then (diagBlock A i t s) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : Fin T, ∑ i : Fin n, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
            if t = v ∧ s = u then (diagBlock A i t s) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
            if t = v ∧ s = u then (diagBlock A i t s) ^ 2 else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, (diagBlock A i t s) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
            Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single s]
          · simp
          · intro u _ hne; refine Finset.sum_eq_zero fun v _ => by simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ s) h
  unfold quadFormCumulantVar fourthCumulant
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hS1, hS2, hS3, htr]
  have htr_simp : 2 * qR⁻¹ * (qR * (1 + dn)) = 2 * (1 + dn) := by
    field_simp [hq]
  rw [htr_simp]
  have hsum_add :
      (∑ i : Fin n, ((∑ t : Fin T, ∑ s : Fin T, diagBlock A i t t * diagBlock A i s s) +
        2 * ∑ t : Fin T, ∑ s : Fin T, (diagBlock A i t s) ^ 2)) =
      (∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, diagBlock A i t t * diagBlock A i s s) +
      2 * (∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, (diagBlock A i t s) ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_add]
  ring

/-- Index set of lower-triangular coordinates `{(t, s) : s ≤ t}` for `vech`. -/
abbrev VechIdx (T : ℕ) := { p : Fin T × Fin T // p.2 ≤ p.1 }

/-- Coefficient vector `b` representing a symmetric `T × T` matrix `B` in `vech` coordinates:
`b_{tt} = B_{tt}` and `b_{ts} = 2 B_{ts}` for `s < t`. -/
def symmVechCoeff {T : ℕ} (B : Matrix (Fin T) (Fin T) ℝ) (p : VechIdx T) : ℝ :=
  if p.1.1 = p.1.2 then B p.1.1 p.1.2 else 2 * B p.1.1 p.1.2

/-- Key norm inequality in Lemma A.5 (`lem:varlb`):
for any symmetric `B`, `‖b‖₂² = ∑_{t} B_{tt}² + 4 ∑_{s < t} B_{ts}² ≥ ‖B‖_F²`. -/
lemma frobNormSq_le_vechCoeff_normSq {T : ℕ}
    {B : Matrix (Fin T) (Fin T) ℝ} (hB : Bᵀ = B) :
    frobNormSq B ≤ ∑ p : VechIdx T, (symmVechCoeff B p) ^ 2 := by
  have hsymm : ∀ t s, B s t = B t s := fun t s => by
    have := congr_fun (congr_fun hB t) s
    simpa [Matrix.transpose_apply] using this
  have hrhs : (∑ p : VechIdx T, (symmVechCoeff B p) ^ 2) =
      ∑ p : Fin T × Fin T,
        if p.2 ≤ p.1 then (if p.1 = p.2 then (B p.1 p.2) ^ 2 else 4 * (B p.1 p.2) ^ 2) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
    · intro p _ q _ h; exact Subtype.ext h
    · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
    · intro p _
      unfold symmVechCoeff
      split_ifs <;> ring
  rw [hrhs]
  have hlhs : frobNormSq B =
      ∑ p : Fin T × Fin T,
        if p.2 ≤ p.1 then (if p.1 = p.2 then (B p.1 p.2) ^ 2 else 2 * (B p.1 p.2) ^ 2) else 0 := by
    have hfrob_prod : frobNormSq B = ∑ p : Fin T × Fin T, (B p.1 p.2) ^ 2 := by
      unfold frobNormSq
      exact (Fintype.sum_prod_type (fun p : Fin T × Fin T => (B p.1 p.2) ^ 2)).symm
    rw [hfrob_prod]
    have hsym_sum :
        (∑ p : Fin T × Fin T, if p.1 < p.2 then (B p.1 p.2) ^ 2 else 0) =
        (∑ p : Fin T × Fin T, if p.2 < p.1 then (B p.1 p.2) ^ 2 else 0) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p _ q _ h; exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
      · intro p _; exact ⟨(p.2, p.1), Finset.mem_univ _, rfl⟩
      · intro p _; simp [hsymm]
    have hsplit : (∑ p : Fin T × Fin T, (B p.1 p.2) ^ 2) =
        (∑ p : Fin T × Fin T, if p.1 = p.2 then (B p.1 p.2) ^ 2 else 0) +
        (∑ p : Fin T × Fin T, if p.2 < p.1 then (B p.1 p.2) ^ 2 else 0) +
        (∑ p : Fin T × Fin T, if p.1 < p.2 then (B p.1 p.2) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · have hne : p.1 ≠ p.2 := ne_of_lt hlt
        have hngt : ¬ p.2 < p.1 := not_lt.mpr hlt.le
        simp [hlt, hne, hngt]
      · simp [heq]
      · have hne : p.1 ≠ p.2 := ne_of_gt hgt
        have hnlt : ¬ p.1 < p.2 := not_lt.mpr hgt.le
        simp [hgt, hne, hnlt]
    rw [hsplit, hsym_sum, add_assoc, ← two_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · have hne : p.1 ≠ p.2 := ne_of_lt hlt
      have hnle : ¬ p.2 ≤ p.1 := not_le.mpr hlt
      have hngt : ¬ p.2 < p.1 := not_lt.mpr hlt.le
      simp [hne, hnle, hngt]
    · simp [heq]
    · have hne : p.1 ≠ p.2 := ne_of_gt hgt
      have hle : p.2 ≤ p.1 := hgt.le
      simp [hne, hle, hgt]
  rw [hlhs]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · nlinarith [sq_nonneg (B p.1 p.2)]
  · exact le_rfl

/-- **Lemma A.5 (`lem:varlb`) — Algebraic / Deterministic Core**:
`quadFormCumulantVar μ4 A qR ≥ min (c₀ / ‖L‖₂⁴) 2 * qR⁻¹ * tr(A²)`. -/
theorem quadFormCumulantVar_ge_min_mul_trace_sq {n T : ℕ}
    (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ)
    {L : Matrix (Fin T) (Fin T) ℝ} [Invertible L]
    (hL_norm_pos : 0 < spectralNorm L)
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A)
    {c₀ qR : ℝ} (hc₀ : 0 ≤ c₀) (hq : 0 < qR)
    (hdiag_lb : ∀ i : Fin n,
      let B_i := (⅟ L)ᵀ * diagBlock A i * (⅟ L)
      c₀ * (∑ p : VechIdx T, (symmVechCoeff B_i p) ^ 2) ≤
        ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
            (diagBlock A i t s * diagBlock A i u v)) :
    let c₁ := c₀ / (spectralNorm L) ^ 4
    min c₁ 2 * qR⁻¹ * (A * A).trace ≤ quadFormCumulantVar μ4 A qR := by
  intro c₁
  have hsymm : ∀ (i : Fin n) (t s : Fin T), A (i, s) (i, t) = A (i, t) (i, s) := fun i t s => by
    have := congr_fun (congr_fun hA (i, t)) (i, s)
    simpa [Matrix.transpose_apply] using this
  have hL4_pos : 0 < (spectralNorm L) ^ 4 := pow_pos hL_norm_pos 4
  have hblock_lb : ∀ i : Fin n,
      c₁ * frobNormSq (diagBlock A i) ≤
        ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
            (diagBlock A i t s * diagBlock A i u v) := by
    intro i
    let B_i : Matrix (Fin T) (Fin T) ℝ := (⅟ L)ᵀ * diagBlock A i * (⅟ L)
    have hBi_symm : B_iᵀ = B_i := by
      dsimp only [B_i]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hAi : (diagBlock A i)ᵀ = diagBlock A i := by
        ext t s; exact hsymm i t s
      rw [hAi]
    have hAi_eq : diagBlock A i = Lᵀ * B_i * L := by
      dsimp only [B_i]
      have hL_invT : Lᵀ * (⅟ L)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, invOf_mul_self, Matrix.transpose_one]
      calc
        diagBlock A i
          = 1 * diagBlock A i * 1 := by simp
        _ = (Lᵀ * (⅟ L)ᵀ) * diagBlock A i * (⅟ L * L) := by rw [hL_invT, invOf_mul_self]
        _ = Lᵀ * ((⅟ L)ᵀ * diagBlock A i * ⅟ L) * L := by simp only [Matrix.mul_assoc]
    have hFrob_le : frobNormSq (diagBlock A i) ≤ (spectralNorm L) ^ 4 * frobNormSq B_i := by
      rw [hAi_eq]
      exact frobNormSq_conj_le L B_i
    have hFrob_div : frobNormSq (diagBlock A i) / (spectralNorm L) ^ 4 ≤ frobNormSq B_i :=
      (div_le_iff₀ hL4_pos).mpr (by linarith)
    calc
      c₁ * frobNormSq (diagBlock A i)
        = c₀ * (frobNormSq (diagBlock A i) / (spectralNorm L) ^ 4) := by dsimp only [c₁]; ring
      _ ≤ c₀ * frobNormSq B_i := mul_le_mul_of_nonneg_left hFrob_div hc₀
      _ ≤ c₀ * (∑ p : VechIdx T, (symmVechCoeff B_i p) ^ 2) :=
          mul_le_mul_of_nonneg_left (frobNormSq_le_vechCoeff_normSq hBi_symm) hc₀
      _ ≤ _ := hdiag_lb i
  have htr_decomp : (A * A).trace =
      (∑ i : Fin n, frobNormSq (diagBlock A i)) +
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then frobNormSq (blockEntry A i j) else 0) := by
    rw [← frobNormSq_eq_trace_sq_of_symm hA, frobNormSq_block_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j = i)]
    have hdiag_only : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j = i),
        frobNormSq (blockEntry A i j)) = frobNormSq (diagBlock A i) := by
      rw [Finset.sum_eq_single i]
      · intro j hj hne; exact absurd (Finset.mem_filter.mp hj).2 hne
      · intro h; simp at h
    rw [hdiag_only]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by
      by_cases hij : i = j <;> simp [hij, eq_comm]
  have hcum_eq :
      (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        fourthCumulant μ4 t s u v * (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v)) =
      (∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
          (diagBlock A i t s * diagBlock A i u v)) -
      2 * (∑ i : Fin n, frobNormSq (diagBlock A i)) := by
    have hsplit : ∀ t s u v : Fin T,
        fourthCumulant μ4 t s u v * (∑ i : Fin n, diagBlock A i t s * diagBlock A i u v) =
        ∑ i : Fin n,
          ((μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
              (diagBlock A i t s * diagBlock A i u v) -
            ((if t = u then (1 : ℝ) else 0) * (if s = v then 1 else 0) +
             (if t = v then (1 : ℝ) else 0) * (if s = u then 1 else 0)) *
              (diagBlock A i t s * diagBlock A i u v)) := by
      intro t s u v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold fourthCumulant; ring
    simp_rw [hsplit]
    have hcomm : ∀ (f : Fin n → Fin T → Fin T → Fin T → Fin T → ℝ),
        (∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T, ∑ i : Fin n, f i t s u v) =
        ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T, f i t s u v := by
      intro f
      calc
        (∑ t, ∑ s, ∑ u, ∑ v, ∑ i, f i t s u v)
          = ∑ t, ∑ s, ∑ u, ∑ i, ∑ v, f i t s u v :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t, ∑ s, ∑ i, ∑ u, ∑ v, f i t s u v :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t, ∑ i, ∑ s, ∑ u, ∑ v, f i t s u v :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ t, ∑ s, ∑ u, ∑ v, f i t s u v := Finset.sum_comm
    rw [hcomm]
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold frobNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : (∑ u : Fin T, ∑ v : Fin T,
        ((if t = u then (1 : ℝ) else 0) * (if s = v then 1 else 0) +
         (if t = v then (1 : ℝ) else 0) * (if s = u then 1 else 0)) *
          (diagBlock A i t s * diagBlock A i u v)) =
        2 * (diagBlock A i t s) ^ 2 := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have ha : (∑ u : Fin T, ∑ v : Fin T,
          ((if t = u then (1 : ℝ) else 0) * (if s = v then 1 else 0)) *
            (diagBlock A i t s * diagBlock A i u v)) = (diagBlock A i t s) ^ 2 := by
        rw [Finset.sum_eq_single t]
        · rw [Finset.sum_eq_single s]
          · simp [sq]
          · intro v _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro u _ hne; refine Finset.sum_eq_zero fun v _ => by simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ t) h
      have hb : (∑ u : Fin T, ∑ v : Fin T,
          ((if t = v then (1 : ℝ) else 0) * (if s = u then 1 else 0)) *
            (diagBlock A i t s * diagBlock A i u v)) = (diagBlock A i t s) ^ 2 := by
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single t]
          · simp only [↓reduceIte, mul_one, one_mul, diagBlock, blockEntry, hsymm, sq]
          · intro v _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ t) h
        · intro u _ hne; refine Finset.sum_eq_zero fun v _ => by simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [ha, hb]; ring
    exact h1
  unfold quadFormCumulantVar
  rw [hcum_eq, htr_decomp]
  have hdiag_sum : c₁ * (∑ i : Fin n, frobNormSq (diagBlock A i)) ≤
      ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
          (diagBlock A i t s * diagBlock A i u v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hblock_lb i
  have hD_nonneg : 0 ≤ ∑ i : Fin n, frobNormSq (diagBlock A i) :=
    Finset.sum_nonneg fun i _ => frobNormSq_nonneg _
  have hO_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j then frobNormSq (blockEntry A i j) else 0 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact frobNormSq_nonneg _
      · exact le_rfl
  have hqinv : 0 < qR⁻¹ := inv_pos.mpr hq
  have hmin1 : min c₁ 2 ≤ c₁ := min_le_left _ _
  have hmin2 : min c₁ 2 ≤ 2 := min_le_right _ _
  have hmain :
      min c₁ 2 * ((∑ i : Fin n, frobNormSq (diagBlock A i)) +
        (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then frobNormSq (blockEntry A i j) else 0)) ≤
      (∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
          (diagBlock A i t s * diagBlock A i u v)) +
      2 * (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then frobNormSq (blockEntry A i j) else 0) := by
    have h1 : min c₁ 2 * (∑ i : Fin n, frobNormSq (diagBlock A i)) ≤
        c₁ * (∑ i : Fin n, frobNormSq (diagBlock A i)) :=
      mul_le_mul_of_nonneg_right hmin1 hD_nonneg
    have h2 : min c₁ 2 * (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then frobNormSq (blockEntry A i j) else 0) ≤
        2 * (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then frobNormSq (blockEntry A i j) else 0) :=
      mul_le_mul_of_nonneg_right hmin2 hO_nonneg
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hmain hqinv.le
  linarith

/-- **Lemma A.5 (`lem:varlb`) — Specialization to `A = P*`**:
`ν_F² ≥ min(c₁, 2) · (1 + d_n) ≥ min(c₁, 2) > 0` whenever `c₀ > 0` and `d_n ≥ 0`. -/
theorem glsPStar_varlb {n T p q : ℕ}
    (μ4 : Fin T → Fin T → Fin T → Fin T → ℝ)
    {L : Matrix (Fin T) (Fin T) ℝ} [Invertible L] (hL_norm_pos : 0 < spectralNorm L)
    (Wtilde : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)]
    (hq_pos : 0 < q) (hdf_pos : p < n * T)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdiag_lb : ∀ i : Fin n,
      let dn := (q : ℝ) / ((n * T : ℝ) - p)
      let Pstar := glsPStar Wtilde Rt dn
      let B_i := (⅟ L)ᵀ * diagBlock Pstar i * (⅟ L)
      c₀ * (∑ idx : VechIdx T, (symmVechCoeff B_i idx) ^ 2) ≤
        ∑ t : Fin T, ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          (μ4 t s u v - (if t = s then 1 else 0) * (if u = v then 1 else 0)) *
            (diagBlock Pstar i t s * diagBlock Pstar i u v)) :
    let dn := (q : ℝ) / ((n * T : ℝ) - p)
    let c₁ := c₀ / (spectralNorm L) ^ 4
    0 < min c₁ 2 ∧
    min c₁ 2 ≤ min c₁ 2 * (1 + dn) ∧
    min c₁ 2 * (1 + dn) ≤ quadFormCumulantVar μ4 (glsPStar Wtilde Rt dn) (q : ℝ) := by
  intro dn c₁
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hdfR : (0 : ℝ) < (n * T : ℝ) - p := by
    have hlt : (p : ℝ) < ((n * T : ℕ) : ℝ) := Nat.cast_lt.mpr hdf_pos
    simpa [Nat.cast_mul] using sub_pos.mpr hlt
  have hdn_nonneg : 0 ≤ dn := div_nonneg hqR.le hdfR.le
  have hc₁_pos : 0 < c₁ := div_pos hc₀ (pow_pos hL_norm_pos 4)
  have hmin_pos : 0 < min c₁ 2 := lt_min hc₁_pos two_pos
  have htr : (glsPStar Wtilde Rt dn * glsPStar Wtilde Rt dn).trace = (q : ℝ) * (1 + dn) := by
    have hcard : (Fintype.card (Fin n × Fin T) : ℝ) - (Fintype.card (Fin p) : ℝ) =
        (n * T : ℝ) - p := by
      simp [Fintype.card_prod, Nat.cast_mul]
    have hne : (Fintype.card (Fin n × Fin T) : ℝ) - (Fintype.card (Fin p) : ℝ) ≠ 0 := by
      rw [hcard]; exact hdfR.ne'
    have h0 := glsPStar_sq_trace Wtilde Rt hne
    simpa [hcard, dn] using h0
  refine ⟨hmin_pos, ?_, ?_⟩
  · nlinarith
  · have hlb := quadFormCumulantVar_ge_min_mul_trace_sq μ4 hL_norm_pos
      (glsPStar_transpose Wtilde Rt dn) hc₀.le hqR hdiag_lb
    rw [htr] at hlb
    have hcancel : min c₁ 2 * (q : ℝ)⁻¹ * ((q : ℝ) * (1 + dn)) = min c₁ 2 * (1 + dn) := by
      field_simp [hqR.ne']
    linarith

end QuadraticFormMoments

end FixedEffects
