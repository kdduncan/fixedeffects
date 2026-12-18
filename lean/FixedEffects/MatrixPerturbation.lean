import FixedEffects.QuadraticMoments
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Matrix Perturbation, Directional Derivatives, and Sensitivity Bounds for Theorem 4.2

Formalizes the deterministic matrix calculus and perturbation bounds in Steps 1, 3, and 4
of Theorem 4.2 (`thrm:FnormFeas`) of *Linear hypothesis tests over fixed effects with
serially correlated panels*:

* **Symmetric `vech` basis `E_ℓ`**: symmetry, decomposition of symmetric `T × T` matrices,
  and exact spectral-norm bound `‖E_ℓ‖₂ ≤ 1` (and `‖I_n ⊗ E_ℓ‖₂ ≤ 1`).
* **GLS matrices `A(Σ̃)`, `B(Σ̃)`, `J(Σ̃) = A(Σ̃) - d_n B(Σ̃)`**:
  - Exact trace identity `tr(Σ̃ J(Σ̃)) = 0`;
  - Exact scalar invariance `F_n(c Σ̃) = F_n(Σ̃)` for `c > 0` (Theorem 4.2(ii));
  - Exact first-order matrix directional derivatives `∂_ℓ B(Σ̃)` and `∂_ℓ A(Σ̃)`
    (Step 1 of Theorem 4.2);
  - Exact sensitivity weight identity `tr(Σ ∂_ℓ J(Σ)) = -tr((I_n ⊗ E_ℓ) J(Σ)) = -q b_{n,ℓ}`.
* **Uniform sensitivity & effective-matrix bounds (Step 3 & Part (iii))**:
  - Uniform bound `|b_{n,ℓ}| ≤ 2 ‖L⁻¹‖₂²` (`= 2 / λ_min(Ω)`);
  - Spectral-norm and Frobenius-norm bounds on `P*_{feas} = P* - (q/n) ∑_ℓ b_{n,ℓ} H_{n,ℓ}`;
  - Asymptotic negligibility bound `q⁻¹/² ‖P*_{feas} - P*‖_F ≤ C √(q/n)` (Part (iii));
  - Cauchy–Schwarz Frobenius-norm bounds for `|tr(A²) - tr(B²)|` and diagonal cumulant terms.
-/

open scoped Matrix BigOperators
open Matrix HansenEconometrics

namespace FixedEffects

/-! ### Symmetric `vech` basis matrices `E_ℓ` and spectral-norm bound -/

section VechBasis

/-- Symmetric `T × T` basis matrix `E_ℓ` indexed by `ℓ = (t, s)` with `s ≤ t`:
`E_{(t,t)} = e_t e_tᵀ` and `E_{(t,s)} = e_t e_sᵀ + e_s e_tᵀ` for `s < t`. -/
def vechBasis {T : ℕ} (ℓ : VechIdx T) : Matrix (Fin T) (Fin T) ℝ :=
  fun a b =>
    if ℓ.1.1 = ℓ.1.2 then
      if a = ℓ.1.1 ∧ b = ℓ.1.1 then 1 else 0
    else
      (if a = ℓ.1.1 ∧ b = ℓ.1.2 then 1 else 0) +
      (if a = ℓ.1.2 ∧ b = ℓ.1.1 then 1 else 0)

lemma vechBasis_transpose {T : ℕ} (ℓ : VechIdx T) : (vechBasis ℓ)ᵀ = vechBasis ℓ := by
  ext a b
  unfold vechBasis
  simp only [Matrix.transpose_apply]
  split_ifs <;> simp_all [and_comm, add_comm]

lemma vechBasis_eq_zero_of_ne_max_min {T : ℕ} (ℓ : VechIdx T) (a b : Fin T)
    (hne : ℓ.1 ≠ (max a b, min a b)) : vechBasis ℓ a b = 0 := by
  unfold vechBasis
  have h1 : ¬ (a = ℓ.1.1 ∧ b = ℓ.1.2) := by
    rintro ⟨rfl, rfl⟩
    exact hne (Prod.ext (max_eq_left ℓ.2).symm (min_eq_right ℓ.2).symm)
  have h2 : ¬ (a = ℓ.1.2 ∧ b = ℓ.1.1) := by
    rintro ⟨rfl, rfl⟩
    exact hne (Prod.ext (max_eq_right ℓ.2).symm (min_eq_left ℓ.2).symm)
  by_cases heq : ℓ.1.1 = ℓ.1.2
  · have h3 : ¬ (a = ℓ.1.2 ∧ b = ℓ.1.2) := by
      rintro ⟨ha, hb⟩; exact h1 ⟨ha.trans heq.symm, hb⟩
    simp [heq, h3]
  · simp [heq, h1, h2]

/-- Any symmetric `T × T` matrix decomposes as `Δ = ∑_ℓ Δ_{ℓ.1, ℓ.2} E_ℓ`. -/
theorem symm_eq_sum_vechBasis {T : ℕ} {Δ : Matrix (Fin T) (Fin T) ℝ} (hΔ : Δᵀ = Δ) :
    Δ = ∑ ℓ : VechIdx T, Δ ℓ.1.1 ℓ.1.2 • vechBasis ℓ := by
  have hsymm : ∀ a b, Δ b a = Δ a b := fun a b => by
    have := congr_fun (congr_fun hΔ a) b
    simpa [Matrix.transpose_apply] using this
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  let ℓ₀ : VechIdx T := ⟨(max a b, min a b), min_le_max⟩
  rw [Finset.sum_eq_single ℓ₀]
  · rcases lt_trichotomy a b with hab | rfl | hba
    · have hmax : max a b = b := max_eq_right hab.le
      have hmin : min a b = a := min_eq_left hab.le
      have hne : b ≠ a := ne_of_gt hab
      simp [ℓ₀, vechBasis, hmax, hmin, hne, hne.symm, hsymm]
    · simp [ℓ₀, vechBasis]
    · have hmax : max a b = a := max_eq_left hba.le
      have hmin : min a b = b := min_eq_right hba.le
      have hne : a ≠ b := ne_of_gt hba
      simp [ℓ₀, vechBasis, hmax, hmin, hne, hne.symm]
  · intro ℓ _ hne
    have hne' : ℓ.1 ≠ (max a b, min a b) := fun h => hne (Subtype.ext h)
    rw [vechBasis_eq_zero_of_ne_max_min ℓ a b hne', mul_zero]
  · intro h; exact absurd (Finset.mem_univ ℓ₀) h

/-- Exact spectral-norm bound: `‖E_ℓ‖₂ ≤ 1` for every symmetric `vech` basis matrix `E_ℓ`. -/
lemma spectralNorm_vechBasis_le_one {T : ℕ} (ℓ : VechIdx T) :
    spectralNorm (vechBasis ℓ) ≤ 1 := by
  refine spectralNorm_le_of_mulVec_le zero_le_one fun v => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), euclidean_norm_sq, euclidean_norm_sq]
  by_cases heq : ℓ.1.1 = ℓ.1.2
  · have hcoord : ∀ a : Fin T,
        ((Matrix.toEuclideanLin (vechBasis ℓ)) v).ofLp a =
          if a = ℓ.1.1 then v.ofLp ℓ.1.1 else 0 := by
      intro a
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        vechBasis, heq, ↓reduceIte]
      by_cases ha : a = ℓ.1.2
      · rw [ha]
        rw [Finset.sum_eq_single ℓ.1.2]
        · simp
        · intro b _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [ha]
    simp_rw [hcoord]
    have hsum : (∑ a : Fin T, (if a = ℓ.1.1 then v.ofLp ℓ.1.1 else 0) ^ 2) =
        (v.ofLp ℓ.1.1) ^ 2 := by
      rw [Finset.sum_eq_single ℓ.1.1]
      · simp
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact Finset.single_le_sum (f := fun a : Fin T => (v.ofLp a) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ℓ.1.1)
  · have hcoord : ∀ a : Fin T,
        ((Matrix.toEuclideanLin (vechBasis ℓ)) v).ofLp a =
          (if a = ℓ.1.1 then v.ofLp ℓ.1.2 else 0) +
          (if a = ℓ.1.2 then v.ofLp ℓ.1.1 else 0) := by
      intro a
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        vechBasis, heq, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      congr 1
      · by_cases ha : a = ℓ.1.1
        · rw [ha]
          rw [Finset.sum_eq_single ℓ.1.2]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [ha]
      · by_cases ha : a = ℓ.1.2
        · rw [ha]
          rw [Finset.sum_eq_single ℓ.1.1]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [ha]
    simp_rw [hcoord]
    have hsum : (∑ a : Fin T,
        ((if a = ℓ.1.1 then v.ofLp ℓ.1.2 else 0) +
         (if a = ℓ.1.2 then v.ofLp ℓ.1.1 else 0)) ^ 2) =
        (v.ofLp ℓ.1.2) ^ 2 + (v.ofLp ℓ.1.1) ^ 2 := by
      have hpair : ∀ a : Fin T,
          ((if a = ℓ.1.1 then v.ofLp ℓ.1.2 else 0) +
           (if a = ℓ.1.2 then v.ofLp ℓ.1.1 else 0)) ^ 2 =
          (if a = ℓ.1.1 then (v.ofLp ℓ.1.2) ^ 2 else 0) +
          (if a = ℓ.1.2 then (v.ofLp ℓ.1.1) ^ 2 else 0) := by
        intro a
        by_cases h1 : a = ℓ.1.1
        · simp [h1, heq]
        · by_cases h2 : a = ℓ.1.2
          · simp [h2, Ne.symm heq]
          · simp [h1, h2]
      simp_rw [hpair, Finset.sum_add_distrib]
      simp
    rw [hsum, add_comm]
    have hsub : ({ℓ.1.1, ℓ.1.2} : Finset (Fin T)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun a : Fin T => (v.ofLp a) ^ 2) (fun _ _ _ => sq_nonneg _)
    simpa [Finset.sum_pair heq] using hle

/-- Spectral norm of a block-diagonal Kronecker matrix `I_n ⊗ M` is bounded by `‖M‖₂`. -/
lemma spectralNorm_one_kronecker_le {n T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ) :
    spectralNorm (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) M) ≤
      spectralNorm M := by
  refine spectralNorm_le_of_mulVec_le (spectralNorm_nonneg M) fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (spectralNorm_nonneg M) (norm_nonneg _)),
    mul_pow, euclidean_norm_sq, euclidean_norm_sq]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let vi : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun t => v.ofLp (i, t))
  have hvi : ∑ t : Fin T, (v.ofLp (i, t)) ^ 2 = ‖vi‖ ^ 2 := by
    rw [euclidean_norm_sq]
  have hMvi : ∑ t : Fin T,
      (((Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·)
        (1 : Matrix (Fin n) (Fin n) ℝ) M)) v).ofLp (i, t)) ^ 2 =
      ‖(Matrix.toEuclideanLin M) vi‖ ^ 2 := by
    rw [euclidean_norm_sq]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp [vi]
    · intro j _ hne; refine Finset.sum_eq_zero fun s _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hvi, hMvi, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (euclidean_mulVec_norm_le M vi) 2

end VechBasis

/-! ### GLS Matrices `A(Σ̃)`, `B(Σ̃)`, `J(Σ̃)`, Scalar Invariance, and Bounds -/

section GLSMatrices

variable {n T p q : ℕ}

/-- Feasible GLS restriction matrix
`A(Σ̃) = Σ̃⁻¹ W (Wᵀ Σ̃⁻¹ W)⁻¹ Rᵀ (R (Wᵀ Σ̃⁻¹ W)⁻¹ Rᵀ)⁻¹ R (Wᵀ Σ̃⁻¹ W)⁻¹ Wᵀ Σ̃⁻¹`. -/
noncomputable def glsMatA
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    (SigmaInv : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    [Invertible (Wᵀ * SigmaInv * W)]
    [Invertible (Rtᵀ * ⅟(Wᵀ * SigmaInv * W) * Rt)] :
    Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ :=
  SigmaInv * W * ⅟(Wᵀ * SigmaInv * W) * Rt *
    ⅟(Rtᵀ * ⅟(Wᵀ * SigmaInv * W) * Rt) * Rtᵀ *
    ⅟(Wᵀ * SigmaInv * W) * Wᵀ * SigmaInv

/-- Feasible GLS residual-maker matrix
`B(Σ̃) = Σ̃⁻¹ - Σ̃⁻¹ W (Wᵀ Σ̃⁻¹ W)⁻¹ Wᵀ Σ̃⁻¹`. -/
noncomputable def glsMatB
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ)
    (SigmaInv : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    [Invertible (Wᵀ * SigmaInv * W)] :
    Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ :=
  SigmaInv - SigmaInv * W * ⅟(Wᵀ * SigmaInv * W) * Wᵀ * SigmaInv

/-- Feasible GLS centered matrix `J(Σ̃) = A(Σ̃) - d_n B(Σ̃)`. -/
noncomputable def glsMatJ
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    (SigmaInv : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (dn : ℝ)
    [Invertible (Wᵀ * SigmaInv * W)]
    [Invertible (Rtᵀ * ⅟(Wᵀ * SigmaInv * W) * Rt)] :
    Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ :=
  glsMatA W Rt SigmaInv - dn • glsMatB W SigmaInv

/-- Conjugation identities linking `A(Σ)`, `B(Σ)`, `J(Σ)` to `P*_{C⁻¹W}`, `I - P_{C⁻¹W}`, `P*`
when `Σ = C Cᵀ` and `Σ⁻¹ = C⁻¹ᵀ C⁻¹`. -/
theorem glsMatB_eq_conj_annihilator
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ)
    (Cinv : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (hG : Wᵀ * (Cinvᵀ * Cinv) * W = (Cinv * W)ᵀ * (Cinv * W))
    [Invertible (Wᵀ * (Cinvᵀ * Cinv) * W)]
    [Invertible ((Cinv * W)ᵀ * (Cinv * W))] :
    glsMatB W (Cinvᵀ * Cinv) = Cinvᵀ * annihilatorMatrix (Cinv * W) * Cinv := by
  have hinv : ⅟(Wᵀ * (Cinvᵀ * Cinv) * W) = ⅟((Cinv * W)ᵀ * (Cinv * W)) := by
    apply invOf_eq_right_inv
    rw [hG, mul_invOf_self]
  unfold glsMatB annihilatorMatrix hatMatrix
  rw [hinv]
  set Ginv := ⅟((Cinv * W)ᵀ * (Cinv * W))
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem glsMatA_eq_conj_glsRestrProj
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    (Cinv : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (hG : Wᵀ * (Cinvᵀ * Cinv) * W = (Cinv * W)ᵀ * (Cinv * W))
    [Invertible (Wᵀ * (Cinvᵀ * Cinv) * W)]
    [Invertible ((Cinv * W)ᵀ * (Cinv * W))]
    [Invertible (Rtᵀ * ⅟(Wᵀ * (Cinvᵀ * Cinv) * W) * Rt)]
    [Invertible (clsConstraintGram (Cinv * W) Rt)] :
    glsMatA W Rt (Cinvᵀ * Cinv) = Cinvᵀ * glsRestrProj (Cinv * W) Rt * Cinv := by
  have hinvG : ⅟(Wᵀ * (Cinvᵀ * Cinv) * W) = ⅟((Cinv * W)ᵀ * (Cinv * W)) := by
    apply invOf_eq_right_inv
    rw [hG, mul_invOf_self]
  have hH_eq : Rtᵀ * ⅟(Wᵀ * (Cinvᵀ * Cinv) * W) * Rt = clsConstraintGram (Cinv * W) Rt := by
    unfold clsConstraintGram
    rw [hinvG]
  have hinvH : ⅟(Rtᵀ * ⅟(Wᵀ * (Cinvᵀ * Cinv) * W) * Rt) =
      ⅟(clsConstraintGram (Cinv * W) Rt) := by
    apply invOf_eq_right_inv
    rw [hH_eq, mul_invOf_self]
  unfold glsMatA glsRestrProj clsCorrectionMatrix clsRestrictionAdjustmentMatrix
  rw [hinvH, hinvG]
  set Ginv := ⅟((Cinv * W)ᵀ * (Cinv * W))
  set Hinv := ⅟(clsConstraintGram (Cinv * W) Rt)
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem glsMatJ_eq_conj_glsPStar
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    (Cinv : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (dn : ℝ)
    (hG : Wᵀ * (Cinvᵀ * Cinv) * W = (Cinv * W)ᵀ * (Cinv * W))
    [Invertible (Wᵀ * (Cinvᵀ * Cinv) * W)]
    [Invertible ((Cinv * W)ᵀ * (Cinv * W))]
    [Invertible (Rtᵀ * ⅟(Wᵀ * (Cinvᵀ * Cinv) * W) * Rt)]
    [Invertible (clsConstraintGram (Cinv * W) Rt)] :
    glsMatJ W Rt (Cinvᵀ * Cinv) dn = Cinvᵀ * glsPStar (Cinv * W) Rt dn * Cinv := by
  unfold glsMatJ glsPStar
  rw [glsMatA_eq_conj_glsRestrProj W Rt Cinv hG,
    glsMatB_eq_conj_annihilator W Cinv hG,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Theorem 4.2(ii) — Exact scalar invariance of `F_n(c Σ̃) = F_n(Σ̃)`**:
scaling `Σ̃⁻¹` by `a ≠ 0` scales both `A` and `B` by `a`, so `F_n(c Σ̃) = F_n(Σ̃)`. -/
theorem glsMatA_smul
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    (SigmaInv : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) {a : ℝ} (ha : a ≠ 0)
    [Invertible (Wᵀ * SigmaInv * W)]
    [Invertible (Rtᵀ * ⅟(Wᵀ * SigmaInv * W) * Rt)]
    [Invertible (Wᵀ * (a • SigmaInv) * W)]
    [Invertible (Rtᵀ * ⅟(Wᵀ * (a • SigmaInv) * W) * Rt)] :
    glsMatA W Rt (a • SigmaInv) = a • glsMatA W Rt SigmaInv := by
  have h1 : Wᵀ * (a • SigmaInv) * W = a • (Wᵀ * SigmaInv * W) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hinv1 : ⅟(Wᵀ * (a • SigmaInv) * W) = a⁻¹ • ⅟(Wᵀ * SigmaInv * W) := by
    apply invOf_eq_right_inv
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul,
      mul_invOf_self]
  have h2 : Rtᵀ * ⅟(Wᵀ * (a • SigmaInv) * W) * Rt =
      a⁻¹ • (Rtᵀ * ⅟(Wᵀ * SigmaInv * W) * Rt) := by
    rw [hinv1, Matrix.mul_smul, Matrix.smul_mul]
  have hinv2 : ⅟(Rtᵀ * ⅟(Wᵀ * (a • SigmaInv) * W) * Rt) =
      a • ⅟(Rtᵀ * ⅟(Wᵀ * SigmaInv * W) * Rt) := by
    apply invOf_eq_right_inv
    rw [h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul,
      mul_invOf_self]
  unfold glsMatA
  rw [hinv2, hinv1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  field_simp [ha]

theorem glsMatB_smul
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ)
    (SigmaInv : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) {a : ℝ} (ha : a ≠ 0)
    [Invertible (Wᵀ * SigmaInv * W)]
    [Invertible (Wᵀ * (a • SigmaInv) * W)] :
    glsMatB W (a • SigmaInv) = a • glsMatB W SigmaInv := by
  have h1 : Wᵀ * (a • SigmaInv) * W = a • (Wᵀ * SigmaInv * W) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hinv1 : ⅟(Wᵀ * (a • SigmaInv) * W) = a⁻¹ • ⅟(Wᵀ * SigmaInv * W) := by
    apply invOf_eq_right_inv
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul,
      mul_invOf_self]
  unfold glsMatB
  rw [hinv1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  have ha1 : a * (a⁻¹ * a) = a := by field_simp [ha]
  rw [ha1]

/-- **Exact trace identity (Step 1 of Theorem 4.2)**:
`tr(Σ J(Σ)) = 0` when `Σ = C Cᵀ`, `Σ⁻¹ = C⁻¹ᵀ C⁻¹`, and `d_n = q / (nT - p)`. -/
theorem trace_sigma_mul_glsMatJ_eq_zero
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) [Invertible C]
    (hG : Wᵀ * ((⅟C)ᵀ * ⅟C) * W = (⅟C * W)ᵀ * (⅟C * W))
    [Invertible (Wᵀ * ((⅟C)ᵀ * ⅟C) * W)]
    [Invertible ((⅟C * W)ᵀ * (⅟C * W))]
    [Invertible (Rtᵀ * ⅟(Wᵀ * ((⅟C)ᵀ * ⅟C) * W) * Rt)]
    [Invertible (clsConstraintGram (⅟C * W) Rt)]
    (hdf : (Fintype.card (Fin n × Fin T) : ℝ) - Fintype.card (Fin p) ≠ 0) :
    let dn := (Fintype.card (Fin q) : ℝ) /
      ((Fintype.card (Fin n × Fin T) : ℝ) - Fintype.card (Fin p))
    ((C * Cᵀ) * glsMatJ W Rt ((⅟C)ᵀ * ⅟C) dn).trace = 0 := by
  intro dn
  rw [glsMatJ_eq_conj_glsPStar W Rt (⅟C) dn hG]
  have h1 : (C * Cᵀ) * ((⅟C)ᵀ * glsPStar (⅟C * W) Rt dn * ⅟C) =
      C * ((Cᵀ * (⅟C)ᵀ) * glsPStar (⅟C * W) Rt dn) * ⅟C := by
    simp only [Matrix.mul_assoc]
  have hCT : Cᵀ * (⅟C)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, invOf_mul_self, Matrix.transpose_one]
  rw [h1, hCT, Matrix.one_mul, Matrix.trace_mul_comm]
  have h2 : ⅟C * (C * glsPStar (⅟C * W) Rt dn) = glsPStar (⅟C * W) Rt dn := by
    rw [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
  rw [h2]
  exact glsPStar_trace (⅟C * W) Rt hdf

/-- **Exact first-order matrix directional derivative trace identity (Step 1 of Theorem 4.2)**:
For `dB = -B Δ B`, `dA = -B Δ A - A Δ B - A Δ A`, and `dJ = dA - d_n dB`,
`tr(Σ · dJ) = -tr(Δ · J(Σ))`. -/
theorem trace_sigma_mul_dJ_eq_neg_trace_delta_J
    (W : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) [Invertible C]
    (Δ : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (dn : ℝ)
    (hG : Wᵀ * ((⅟C)ᵀ * ⅟C) * W = (⅟C * W)ᵀ * (⅟C * W))
    [Invertible (Wᵀ * ((⅟C)ᵀ * ⅟C) * W)]
    [Invertible ((⅟C * W)ᵀ * (⅟C * W))]
    [Invertible (Rtᵀ * ⅟(Wᵀ * ((⅟C)ᵀ * ⅟C) * W) * Rt)]
    [Invertible (clsConstraintGram (⅟C * W) Rt)] :
    let SigmaInv := (⅟C)ᵀ * ⅟C
    let A := glsMatA W Rt SigmaInv
    let B := glsMatB W SigmaInv
    let dB := -(B * Δ * B)
    let dA := -(B * Δ * A) - A * Δ * B - A * Δ * A
    let dJ := dA - dn • dB
    ((C * Cᵀ) * dJ).trace = -(Δ * glsMatJ W Rt SigmaInv dn).trace := by
  intro SigmaInv A B dB dA dJ
  let PstarW := glsRestrProj (⅟C * W) Rt
  let MW := annihilatorMatrix (⅟C * W)
  have hA : A = (⅟C)ᵀ * PstarW * ⅟C := glsMatA_eq_conj_glsRestrProj W Rt (⅟C) hG
  have hB : B = (⅟C)ᵀ * MW * ⅟C := glsMatB_eq_conj_annihilator W (⅟C) hG
  have hCT : Cᵀ * (⅟C)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, invOf_mul_self, Matrix.transpose_one]
  have htr_prod : ∀ (PX PY : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ),
      ((C * Cᵀ) * (((⅟C)ᵀ * PX * ⅟C) * Δ * ((⅟C)ᵀ * PY * ⅟C))).trace =
      (Δ * ((⅟C)ᵀ * (PY * PX) * ⅟C)).trace := by
    intro PX PY
    have h1 : (C * Cᵀ) * (((⅟C)ᵀ * PX * ⅟C) * Δ * ((⅟C)ᵀ * PY * ⅟C)) =
        C * ((Cᵀ * (⅟C)ᵀ) * PX * ⅟C * Δ * (⅟C)ᵀ * PY) * ⅟C := by
      simp only [Matrix.mul_assoc]
    rw [h1, hCT, Matrix.one_mul, Matrix.trace_mul_comm]
    have h2 : ⅟C * (C * (PX * ⅟C * Δ * (⅟C)ᵀ * PY)) =
        (PX * ⅟C) * (Δ * ((⅟C)ᵀ * PY)) := by
      rw [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h1 : ((C * Cᵀ) * (B * Δ * A)).trace = 0 := by
    rw [hA, hB, htr_prod MW PstarW]
    have h0 : PstarW * MW = 0 := glsRestrProj_mul_annihilator (⅟C * W) Rt
    rw [h0]; simp
  have h2 : ((C * Cᵀ) * (A * Δ * B)).trace = 0 := by
    rw [hA, hB, htr_prod PstarW MW]
    have h0 : MW * PstarW = 0 := annihilator_mul_glsRestrProj (⅟C * W) Rt
    rw [h0]; simp
  have h3 : ((C * Cᵀ) * (A * Δ * A)).trace = (Δ * A).trace := by
    rw [hA, htr_prod PstarW PstarW]
    have h0 : PstarW * PstarW = PstarW := glsRestrProj_idempotent (⅟C * W) Rt
    rw [h0]
  have h4 : ((C * Cᵀ) * (B * Δ * B)).trace = (Δ * B).trace := by
    rw [hB, htr_prod MW MW]
    have h0 : MW * MW = MW := annihilatorMatrix_idempotent (⅟C * W)
    rw [h0]
  have hdJ_exp : (C * Cᵀ) * dJ =
      -((C * Cᵀ) * (B * Δ * A)) - (C * Cᵀ) * (A * Δ * B) - (C * Cᵀ) * (A * Δ * A) +
      dn • ((C * Cᵀ) * (B * Δ * B)) := by
    dsimp only [dJ, dA, dB]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_neg, smul_neg, sub_neg_eq_add]
  rw [hdJ_exp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_neg,
    Matrix.trace_smul, smul_eq_mul, h1, h2, h3, h4]
  unfold glsMatJ
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **Sensitivity weights `b_{n,ℓ}` (Theorem 4.2)**:
`b_{n,ℓ} = q⁻¹ ∑ᵢ tr(E_ℓ L⁻¹ᵀ P*_{ii} L⁻¹) = q⁻¹ tr((I_n ⊗ E_ℓ) J(Σ))`. -/
noncomputable def sensitivityWeight {n T : ℕ}
    (L : Matrix (Fin T) (Fin T) ℝ) [Invertible L]
    (Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (qR : ℝ)
    (ℓ : VechIdx T) : ℝ :=
  qR⁻¹ * ∑ i : Fin n, (vechBasis ℓ * (⅟L)ᵀ * diagBlock Pstar i * ⅟L).trace

/-- Exact identity `b_{n,ℓ} = q⁻¹ tr((I_n ⊗ E_ℓ) (C⁻¹ᵀ P* C⁻¹))` for `C⁻¹ = I_n ⊗ L⁻¹`. -/
theorem sensitivityWeight_eq_trace {n T : ℕ}
    (L : Matrix (Fin T) (Fin T) ℝ) [Invertible L]
    (Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (qR : ℝ) (ℓ : VechIdx T) :
    let Cinv := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (⅟L)
    let Ebig := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (vechBasis ℓ)
    sensitivityWeight L Pstar qR ℓ = qR⁻¹ * (Ebig * (Cinvᵀ * Pstar * Cinv)).trace := by
  intro Cinv Ebig
  unfold sensitivityWeight
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  have hCinvT : Cinvᵀ = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (⅟L)ᵀ := by
    dsimp only [Cinv]
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  rw [hCinvT]
  -- Simplify RHS `(Ebig * ((I ⊗ L⁻¹ᵀ) * Pstar * (I ⊗ L⁻¹))) (i, t) (i, t)`.
  have hrhs :
      (Ebig * (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (⅟L)ᵀ *
        Pstar * Cinv)) (i, t) (i, t) =
      ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
        vechBasis ℓ t s * (⅟L)ᵀ s v * Pstar (i, v) (i, u) * (⅟L) u t := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Ebig, Cinv, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
        · intro j _ hne; refine Finset.sum_eq_zero fun v _ => by simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro j _ hne; refine Finset.sum_eq_zero fun u _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro j _ hne; refine Finset.sum_eq_zero fun s _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hrhs]
  simp only [Matrix.mul_apply, diagBlock, blockEntry, Finset.sum_mul]
  calc
    ∑ u : Fin T, ∑ v : Fin T, ∑ s : Fin T,
        vechBasis ℓ t s * (⅟L)ᵀ s v * Pstar (i, v) (i, u) * (⅟L) u t
      = ∑ u : Fin T, ∑ s : Fin T, ∑ v : Fin T,
          vechBasis ℓ t s * (⅟L)ᵀ s v * Pstar (i, v) (i, u) * (⅟L) u t := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ s : Fin T, ∑ u : Fin T, ∑ v : Fin T,
          vechBasis ℓ t s * (⅟L)ᵀ s v * Pstar (i, v) (i, u) * (⅟L) u t :=
        Finset.sum_comm

/-- Elementary nuclear-trace bound without SVD:
if `P` is symmetric idempotent (`Pᵀ = P`, `P * P = P`), then for any matrix `M`,
`|tr(M * P)| ≤ ‖M‖₂ · tr(P)`. -/
lemma abs_trace_mul_proj_le {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hPT : Pᵀ = P) (hPI : P * P = P) (M : Matrix α α ℝ) :
    |(M * P).trace| ≤ spectralNorm M * P.trace := by
  have hsymm : ∀ a b, P a b = P b a := fun a b => by
    have := congr_fun (congr_fun hPT a) b
    simpa [Matrix.transpose_apply] using this.symm
  have htr : (M * P).trace = ∑ k : α,
      dotProduct (fun i => P i k)
        ((Matrix.toEuclideanLin M) (WithLp.toLp 2 (fun i => P i k))).ofLp := by
    have h1 : (M * P).trace = (P * (M * P)).trace := by
      rw [Matrix.trace_mul_comm P (M * P), Matrix.mul_assoc, hPI]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsymm k i]
  have hPnorm : ∀ k : α, ‖(WithLp.toLp 2 (fun i => P i k) : EuclideanSpace ℝ α)‖ ^ 2 = P k k := by
    intro k
    rw [euclidean_norm_sq]
    have hkk := congr_fun (congr_fun hPI k) k
    simp only [Matrix.mul_apply] at hkk
    rw [← hkk]
    refine Finset.sum_congr rfl fun i _ => by rw [hsymm k i, sq]
  rw [htr]
  calc
    |∑ k : α, dotProduct (fun i => P i k)
        ((Matrix.toEuclideanLin M) (WithLp.toLp 2 (fun i => P i k))).ofLp|
      ≤ ∑ k : α, |dotProduct (fun i => P i k)
          ((Matrix.toEuclideanLin M) (WithLp.toLp 2 (fun i => P i k))).ofLp| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : α, spectralNorm M * P k k := by
        refine Finset.sum_le_sum fun k _ => ?_
        set vk : EuclideanSpace ℝ α := WithLp.toLp 2 (fun i => P i k)
        have hcs : |dotProduct vk.ofLp ((Matrix.toEuclideanLin M) vk).ofLp| ≤
            ‖vk‖ * ‖(Matrix.toEuclideanLin M) vk‖ := by
          have hpos := dotProduct_le_euclidean_norm_mul vk ((Matrix.toEuclideanLin M) vk)
          have hneg := dotProduct_le_euclidean_norm_mul (-vk) ((Matrix.toEuclideanLin M) vk)
          have hdot_neg : dotProduct (-vk).ofLp ((Matrix.toEuclideanLin M) vk).ofLp =
              -dotProduct vk.ofLp ((Matrix.toEuclideanLin M) vk).ofLp := by
            simp [dotProduct]
          rw [hdot_neg, norm_neg] at hneg
          exact abs_le.mpr ⟨by linarith, hpos⟩
        calc
          |dotProduct vk.ofLp ((Matrix.toEuclideanLin M) vk).ofLp|
            ≤ ‖vk‖ * ‖(Matrix.toEuclideanLin M) vk‖ := hcs
          _ ≤ ‖vk‖ * (spectralNorm M * ‖vk‖) :=
              mul_le_mul_of_nonneg_left (euclidean_mulVec_norm_le M vk) (norm_nonneg vk)
          _ = spectralNorm M * ‖vk‖ ^ 2 := by ring
          _ = spectralNorm M * P k k := by rw [hPnorm k]
    _ = spectralNorm M * P.trace := by rw [← Finset.mul_sum]; rfl

/-- **Uniform sensitivity-weight bound (Step 3 of Theorem 4.2)**:
`|b_{n,ℓ}| ≤ 2 ‖L⁻¹‖₂²` (which equals `2 / λ_min(Ω)`), uniformly across all `n` and `ℓ`. -/
theorem abs_sensitivityWeight_le {n T p q : ℕ}
    (L : Matrix (Fin T) (Fin T) ℝ) [Invertible L]
    (Wtilde : Matrix (Fin n × Fin T) (Fin p) ℝ) (Rt : Matrix (Fin p) (Fin q) ℝ)
    [Invertible (Wtildeᵀ * Wtilde)] [Invertible (clsConstraintGram Wtilde Rt)]
    (hq : 0 < q) (hdf : p < n * T) (ℓ : VechIdx T) :
    let dn := (q : ℝ) / ((n * T : ℝ) - p)
    |sensitivityWeight L (glsPStar Wtilde Rt dn) (q : ℝ) ℓ| ≤
      2 * (spectralNorm (⅟ L)) ^ 2 := by
  intro dn
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdfR : (0 : ℝ) < (n * T : ℝ) - p := by
    have hlt : (p : ℝ) < ((n * T : ℕ) : ℝ) := Nat.cast_lt.mpr hdf
    simpa [Nat.cast_mul] using sub_pos.mpr hlt
  have hdn_nonneg : 0 ≤ dn := div_nonneg hqR.le hdfR.le
  rw [sensitivityWeight_eq_trace]
  set Cinv := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (⅟ L)
  set Ebig := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (vechBasis ℓ)
  set M := Cinv * Ebig * Cinvᵀ
  have htr_conj : (Ebig * (Cinvᵀ * glsPStar Wtilde Rt dn * Cinv)).trace =
      (M * glsPStar Wtilde Rt dn).trace := by
    have h1 : Ebig * (Cinvᵀ * glsPStar Wtilde Rt dn * Cinv) =
        (Ebig * Cinvᵀ * glsPStar Wtilde Rt dn) * Cinv := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    dsimp only [M]
    simp only [Matrix.mul_assoc]
  rw [htr_conj]
  have hM_norm : spectralNorm M ≤ (spectralNorm (⅟ L)) ^ 2 := by
    have hCinv_norm : spectralNorm Cinv ≤ spectralNorm (⅟ L) :=
      spectralNorm_one_kronecker_le (⅟ L)
    have hE_norm : spectralNorm Ebig ≤ 1 :=
      (spectralNorm_one_kronecker_le (vechBasis ℓ)).trans (spectralNorm_vechBasis_le_one ℓ)
    have hCE : spectralNorm Cinv * spectralNorm Ebig ≤ spectralNorm (⅟ L) * 1 :=
      mul_le_mul hCinv_norm hE_norm (spectralNorm_nonneg _) (spectralNorm_nonneg _)
    calc
      spectralNorm (Cinv * Ebig * Cinvᵀ)
        ≤ spectralNorm (Cinv * Ebig) * spectralNorm Cinvᵀ := spectralNorm_mul_le _ _
      _ ≤ (spectralNorm Cinv * spectralNorm Ebig) * spectralNorm Cinv := by
          rw [spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right (spectralNorm_mul_le Cinv Ebig) (spectralNorm_nonneg _)
      _ ≤ (spectralNorm (⅟ L) * 1) * spectralNorm (⅟ L) :=
          mul_le_mul hCE hCinv_norm (spectralNorm_nonneg _)
            (mul_nonneg (spectralNorm_nonneg _) zero_le_one)
      _ = (spectralNorm (⅟ L)) ^ 2 := by ring
  have hsplit : (M * glsPStar Wtilde Rt dn).trace =
      (M * glsRestrProj Wtilde Rt).trace - dn * (M * annihilatorMatrix Wtilde).trace := by
    unfold glsPStar
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [hsplit, abs_mul, abs_inv, abs_of_pos hqR]
  have hP1 := abs_trace_mul_proj_le (glsRestrProj_transpose Wtilde Rt)
    (glsRestrProj_idempotent Wtilde Rt) M
  have hP2 := abs_trace_mul_proj_le (annihilatorMatrix_transpose Wtilde)
    (annihilatorMatrix_idempotent Wtilde) M
  have htr1 : (glsRestrProj Wtilde Rt).trace = (q : ℝ) := by
    simpa using glsRestrProj_trace Wtilde Rt
  have htr2 : (annihilatorMatrix Wtilde).trace = (n * T : ℝ) - p := by
    simpa [Fintype.card_prod, Nat.cast_mul] using annihilatorMatrix_trace Wtilde
  rw [htr1] at hP1
  rw [htr2] at hP2
  have hdn_tr2 : dn * ((n * T : ℝ) - p) = (q : ℝ) := by
    dsimp only [dn]; exact div_mul_cancel₀ _ hdfR.ne'
  have htri : |(M * glsRestrProj Wtilde Rt).trace - dn * (M * annihilatorMatrix Wtilde).trace| ≤
      2 * (spectralNorm (⅟ L)) ^ 2 * (q : ℝ) := by
    calc
      |(M * glsRestrProj Wtilde Rt).trace - dn * (M * annihilatorMatrix Wtilde).trace|
        ≤ |(M * glsRestrProj Wtilde Rt).trace| + |dn * (M * annihilatorMatrix Wtilde).trace| :=
          abs_sub _ _
      _ = |(M * glsRestrProj Wtilde Rt).trace| + dn * |(M * annihilatorMatrix Wtilde).trace| := by
          rw [abs_mul, abs_of_nonneg hdn_nonneg]
      _ ≤ spectralNorm M * (q : ℝ) + dn * (spectralNorm M * ((n * T : ℝ) - p)) := by
          gcongr
      _ = 2 * spectralNorm M * (q : ℝ) := by
          calc
            spectralNorm M * (q : ℝ) + dn * (spectralNorm M * ((n * T : ℝ) - p))
              = spectralNorm M * (q : ℝ) + spectralNorm M * (dn * ((n * T : ℝ) - p)) := by ring
            _ = spectralNorm M * (q : ℝ) + spectralNorm M * (q : ℝ) := by rw [hdn_tr2]
            _ = 2 * spectralNorm M * (q : ℝ) := by ring
      _ ≤ 2 * (spectralNorm (⅟ L)) ^ 2 * (q : ℝ) := by gcongr
  calc
    (q : ℝ)⁻¹ * |(M * glsRestrProj Wtilde Rt).trace - dn * (M * annihilatorMatrix Wtilde).trace|
      ≤ (q : ℝ)⁻¹ * (2 * (spectralNorm (⅟ L)) ^ 2 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hqR.le)
    _ = 2 * (spectralNorm (⅟ L)) ^ 2 := by field_simp [hqR.ne']

/-- Effective feasible quadratic-form matrix (Theorem 4.2):
`P*_{feas} = P* - (q / n) ∑_ℓ b_{n,ℓ} H_{n,ℓ}`. -/
noncomputable def glsPStarFeas {n T : ℕ}
    (Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (b : VechIdx T → ℝ)
    (H : VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (qR nR : ℝ) : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ :=
  Pstar - (qR / nR) • ∑ ℓ : VechIdx T, b ℓ • H ℓ

/-- Symmetry of `P*_{feas}` when `P*` and each `H_{n,ℓ}` are symmetric. -/
lemma glsPStarFeas_transpose {n T : ℕ}
    {Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hP : Pstarᵀ = Pstar)
    (b : VechIdx T → ℝ)
    {H : VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ}
    (hH : ∀ ℓ, (H ℓ)ᵀ = H ℓ) (qR nR : ℝ) :
    (glsPStarFeas Pstar b H qR nR)ᵀ = glsPStarFeas Pstar b H qR nR := by
  unfold glsPStarFeas
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sum, hP]
  congr 2
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Matrix.transpose_smul, hH ℓ]

lemma spectralNorm_smul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (c : ℝ) (A : Matrix α β ℝ) :
    spectralNorm (c • A) = |c| * spectralNorm A := by
  unfold spectralNorm
  have h : (Matrix.toEuclideanLin (c • A)).toContinuousLinearMap =
      c • (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext v i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [h, norm_smul, Real.norm_eq_abs]

lemma spectralNorm_neg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) :
    spectralNorm (-A) = spectralNorm A := by
  simpa using spectralNorm_smul (-1 : ℝ) A

lemma spectralNorm_sub_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A B : Matrix α β ℝ) :
    spectralNorm (A - B) ≤ spectralNorm A + spectralNorm B := by
  rw [sub_eq_add_neg]
  exact (spectralNorm_add_le A (-B)).trans (by rw [spectralNorm_neg])

lemma spectralNorm_finset_sum_le {ι α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (s : Finset ι) (f : ι → Matrix α β ℝ) :
    spectralNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, spectralNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spectralNorm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (spectralNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Frobenius norm bounded by `√(card β) · ‖A‖₂`: `‖A‖_F² ≤ card β · ‖A‖₂²`. -/
lemma frobNormSq_le_card_mul_spectralNorm_sq {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) :
    frobNormSq A ≤ (Fintype.card β : ℝ) * (spectralNorm A) ^ 2 := by
  have h1 : frobNormSq A = frobNormSq (A * (1 : Matrix β β ℝ)) := by simp
  rw [h1]
  have h2 := frobNormSq_mul_le_spectralNorm_sq_mul A (1 : Matrix β β ℝ)
  have hI : frobNormSq (1 : Matrix β β ℝ) = (Fintype.card β : ℝ) := by
    rw [frobNormSq_eq_trace_transpose_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.trace_one]
  rw [hI, mul_comm] at h2
  exact h2

/-- **Step 3 of Theorem 4.2 — Spectral-norm bound on `P*_{feas}`**:
`‖P*_{feas}‖₂ ≤ ‖P*‖₂ + (q/n) · card(VechIdx T) · C_b · C_H`. -/
theorem glsPStarFeas_spectralNorm_le {n T : ℕ}
    (Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (b : VechIdx T → ℝ)
    (H : VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    {qR nR Cb CH : ℝ} (hq : 0 ≤ qR) (hn : 0 < nR) (hCb : 0 ≤ Cb)
    (hb : ∀ ℓ, |b ℓ| ≤ Cb) (hH : ∀ ℓ, spectralNorm (H ℓ) ≤ CH) :
    spectralNorm (glsPStarFeas Pstar b H qR nR) ≤
      spectralNorm Pstar + (qR / nR) * (Fintype.card (VechIdx T) : ℝ) * Cb * CH := by
  unfold glsPStarFeas
  refine (spectralNorm_sub_le _ _).trans ?_
  gcongr
  rw [spectralNorm_smul, abs_of_nonneg (div_nonneg hq hn.le)]
  calc
    (qR / nR) * spectralNorm (∑ ℓ : VechIdx T, b ℓ • H ℓ)
      ≤ (qR / nR) * ∑ ℓ : VechIdx T, spectralNorm (b ℓ • H ℓ) := by
        gcongr
        exact spectralNorm_finset_sum_le _ _
    _ ≤ (qR / nR) * ∑ _ℓ : VechIdx T, (Cb * CH) := by
        gcongr with ℓ
        rw [spectralNorm_smul]
        exact mul_le_mul (hb ℓ) (hH ℓ) (spectralNorm_nonneg _) hCb
    _ = (qR / nR) * (Fintype.card (VechIdx T) : ℝ) * Cb * CH := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Part (iii) of Theorem 4.2 — Frobenius-norm distance `‖P*_{feas} - P*‖_F`**:
`q⁻¹ ‖P*_{feas} - P*‖_F² ≤ (card(VechIdx T) · Cb · CH)² · T · (q / n)`.
Hence whenever `q / n → 0`, `q⁻¹/² ‖P*_{feas} - P*‖_F → 0`. -/
theorem glsPStarFeas_sub_PStar_frobNormSq_le {n T : ℕ}
    (Pstar : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (b : VechIdx T → ℝ)
    (H : VechIdx T → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    {qR Cb CH : ℝ} (hq : 0 < qR) (hn : 0 < n) (hCb : 0 ≤ Cb)
    (hb : ∀ ℓ, |b ℓ| ≤ Cb) (hH : ∀ ℓ, spectralNorm (H ℓ) ≤ CH) :
    qR⁻¹ * frobNormSq (glsPStarFeas Pstar b H qR (n : ℝ) - Pstar) ≤
      ((Fintype.card (VechIdx T) : ℝ) * Cb * CH) ^ 2 * (T : ℝ) * (qR / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set D := glsPStarFeas Pstar b H qR (n : ℝ) - Pstar
  have hD_eq : D = -((qR / (n : ℝ)) • ∑ ℓ : VechIdx T, b ℓ • H ℓ) := by
    dsimp only [D, glsPStarFeas]; abel
  have hD_spec : spectralNorm D ≤ (qR / (n : ℝ)) * ((Fintype.card (VechIdx T) : ℝ) * Cb * CH) := by
    rw [hD_eq, spectralNorm_neg, spectralNorm_smul, abs_of_nonneg (div_nonneg hq.le hnR.le)]
    calc
      (qR / (n : ℝ)) * spectralNorm (∑ ℓ : VechIdx T, b ℓ • H ℓ)
        ≤ (qR / (n : ℝ)) * ∑ ℓ : VechIdx T, spectralNorm (b ℓ • H ℓ) := by
          gcongr; exact spectralNorm_finset_sum_le _ _
      _ ≤ (qR / (n : ℝ)) * ∑ _ℓ : VechIdx T, (Cb * CH) := by
          gcongr with ℓ
          rw [spectralNorm_smul]
          exact mul_le_mul (hb ℓ) (hH ℓ) (spectralNorm_nonneg _) hCb
      _ = (qR / (n : ℝ)) * ((Fintype.card (VechIdx T) : ℝ) * Cb * CH) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hFrob := frobNormSq_le_card_mul_spectralNorm_sq D
  have hcard : (Fintype.card (Fin n × Fin T) : ℝ) = (n : ℝ) * (T : ℝ) := by
    simp [Fintype.card_prod, Nat.cast_mul]
  rw [hcard] at hFrob
  have hspec_sq : (spectralNorm D) ^ 2 ≤
      ((qR / (n : ℝ)) * ((Fintype.card (VechIdx T) : ℝ) * Cb * CH)) ^ 2 :=
    pow_le_pow_left₀ (spectralNorm_nonneg D) hD_spec 2
  calc
    qR⁻¹ * frobNormSq D
      ≤ qR⁻¹ * (((n : ℝ) * (T : ℝ)) *
          ((qR / (n : ℝ)) * ((Fintype.card (VechIdx T) : ℝ) * Cb * CH)) ^ 2) := by
        gcongr
        exact hFrob.trans (mul_le_mul_of_nonneg_left hspec_sq (by positivity))
    _ = ((Fintype.card (VechIdx T) : ℝ) * Cb * CH) ^ 2 * (T : ℝ) * (qR / (n : ℝ)) := by
        have hq_ne : qR ≠ 0 := hq.ne'
        have hn_ne : (n : ℝ) ≠ 0 := hnR.ne'
        field_simp [hq_ne, hn_ne]

/-- **Frobenius-norm variance perturbation bound (used in Step 3 & Part (iii) of Theorem 4.2)**:
`|tr(A²) - tr(B²)| ≤ √(‖A - B‖_F²) · (√(‖A‖_F²) + √(‖B‖_F²))`. -/
lemma abs_trace_sq_sub_le_frob {α : Type*} [Fintype α]
    {A B : Matrix α α ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    |(A * A).trace - (B * B).trace| ≤
      Real.sqrt (frobNormSq (A - B)) * (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) := by
  rw [← frobNormSq_eq_trace_sq_of_symm hA, ← frobNormSq_eq_trace_sq_of_symm hB]
  let vA : EuclideanSpace ℝ (α × α) := WithLp.toLp 2 (fun p => A p.1 p.2)
  let vB : EuclideanSpace ℝ (α × α) := WithLp.toLp 2 (fun p => B p.1 p.2)
  have hnormA : ‖vA‖ = Real.sqrt (frobNormSq A) := by
    have hsq : ‖vA‖ ^ 2 = frobNormSq A := by
      rw [euclidean_norm_sq]; unfold frobNormSq; rw [Fintype.sum_prod_type]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnormB : ‖vB‖ = Real.sqrt (frobNormSq B) := by
    have hsq : ‖vB‖ ^ 2 = frobNormSq B := by
      rw [euclidean_norm_sq]; unfold frobNormSq; rw [Fintype.sum_prod_type]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnormSub : ‖vA - vB‖ = Real.sqrt (frobNormSq (A - B)) := by
    have hsq : ‖vA - vB‖ ^ 2 = frobNormSq (A - B) := by
      rw [euclidean_norm_sq]; unfold frobNormSq; rw [Fintype.sum_prod_type]; rfl
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hnormA, ← hnormB, ← hnormSub]
  have hsqA : frobNormSq A = ‖vA‖ ^ 2 := by rw [hnormA, Real.sq_sqrt (frobNormSq_nonneg A)]
  have hsqB : frobNormSq B = ‖vB‖ ^ 2 := by rw [hnormB, Real.sq_sqrt (frobNormSq_nonneg B)]
  rw [hsqA, hsqB]
  have hdiff : ‖vA‖ ^ 2 - ‖vB‖ ^ 2 = (‖vA‖ - ‖vB‖) * (‖vA‖ + ‖vB‖) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le vA vB)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

lemma abs_diagBlock_prod_sub_le_frob {n T : ℕ}
    (A B : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (t s u v : Fin T) :
    |∑ i : Fin n, diagBlock A i t s * diagBlock A i u v -
     ∑ i : Fin n, diagBlock B i t s * diagBlock B i u v| ≤
      Real.sqrt (frobNormSq (A - B)) * (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) := by
  rw [← Finset.sum_sub_distrib]
  have hsplit : ∀ i : Fin n,
      diagBlock A i t s * diagBlock A i u v - diagBlock B i t s * diagBlock B i u v =
      (diagBlock A i t s - diagBlock B i t s) * diagBlock A i u v +
      diagBlock B i t s * (diagBlock A i u v - diagBlock B i u v) := fun i => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hcs : ∀ (f g : Fin n → ℝ),
      |∑ i : Fin n, f i * g i| ≤
        Real.sqrt (∑ i : Fin n, (f i) ^ 2) * Real.sqrt (∑ i : Fin n, (g i) ^ 2) := by
    intro f g
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) f g
    have h2 : |∑ i : Fin n, f i * g i| ^ 2 ≤
        (Real.sqrt (∑ i : Fin n, (f i) ^ 2) * Real.sqrt (∑ i : Fin n, (g i) ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact h1
    nlinarith [abs_nonneg (∑ i : Fin n, f i * g i),
      mul_nonneg (Real.sqrt_nonneg (∑ i : Fin n, (f i) ^ 2))
        (Real.sqrt_nonneg (∑ i : Fin n, (g i) ^ 2))]
  have hdiag_le : ∀ (M : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (a b : Fin T),
      ∑ i : Fin n, (diagBlock M i a b) ^ 2 ≤ frobNormSq M := by
    intro M a b
    rw [frobNormSq_block_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : frobNormSq (diagBlock M i) ≤ ∑ j : Fin n, frobNormSq (blockEntry M i j) :=
      Finset.single_le_sum (f := fun j : Fin n => frobNormSq (blockEntry M i j))
        (fun j _ => frobNormSq_nonneg _) (Finset.mem_univ i)
    refine le_trans ?_ h1
    unfold frobNormSq
    exact le_trans
      (Finset.single_le_sum (f := fun b' : Fin T => (diagBlock M i a b') ^ 2)
        (fun b' _ => sq_nonneg _) (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun a' : Fin T => ∑ b' : Fin T, (diagBlock M i a' b') ^ 2)
        (fun a' _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  have h1 := hcs (fun i => diagBlock A i t s - diagBlock B i t s) (fun i => diagBlock A i u v)
  have h2 := hcs (fun i => diagBlock B i t s) (fun i => diagBlock A i u v - diagBlock B i u v)
  have hsub_le1 : ∑ i : Fin n, (diagBlock A i t s - diagBlock B i t s) ^ 2 ≤ frobNormSq (A - B) :=
    hdiag_le (A - B) t s
  have hsub_le2 : ∑ i : Fin n, (diagBlock A i u v - diagBlock B i u v) ^ 2 ≤ frobNormSq (A - B) :=
    hdiag_le (A - B) u v
  calc
    |(∑ i : Fin n, (diagBlock A i t s - diagBlock B i t s) * diagBlock A i u v) +
     (∑ i : Fin n, diagBlock B i t s * (diagBlock A i u v - diagBlock B i u v))|
      ≤ |∑ i : Fin n, (diagBlock A i t s - diagBlock B i t s) * diagBlock A i u v| +
        |∑ i : Fin n, diagBlock B i t s * (diagBlock A i u v - diagBlock B i u v)| :=
          abs_add_le _ _
    _ ≤ Real.sqrt (frobNormSq (A - B)) * Real.sqrt (frobNormSq A) +
        Real.sqrt (frobNormSq B) * Real.sqrt (frobNormSq (A - B)) := by
          apply add_le_add
          · exact h1.trans (mul_le_mul (Real.sqrt_le_sqrt hsub_le1)
              (Real.sqrt_le_sqrt (hdiag_le A u v)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          · exact h2.trans (mul_le_mul (Real.sqrt_le_sqrt (hdiag_le B t s))
              (Real.sqrt_le_sqrt hsub_le2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = Real.sqrt (frobNormSq (A - B)) *
          (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) := by ring

end GLSMatrices

end FixedEffects
