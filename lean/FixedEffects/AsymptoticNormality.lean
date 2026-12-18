import FixedEffects.HallHeydeProof
import FixedEffects.QuadraticMoments
import HansenEconometrics.AsymptoticUtils

/-!
# Lemma A.7 (`lem:asymnorm`) and Theorem 4.1 (`thrm:Fnorm`)

Formalizes the martingale central limit theorem for general symmetric quadratic forms
and the asymptotic normality of the infeasible GLS `F`-test from
*Linear hypothesis tests over fixed effects with serially correlated panels*:

* **Exact martingale difference decomposition** (`quadForm_sub_trace_eq_sum_mda`):
  `ε*ᵀ A ε* - tr(A) = ∑ᵢ (aᵢ + bᵢ)` with `aᵢ = ε*ᵢᵀ Aᵢᵢ ε*ᵢ - tr(Aᵢᵢ)` and
  `bᵢ = 2 ε*ᵢᵀ hᵢ`, `hᵢ = ∑_{j < i} Aᵢⱼ ε*ⱼ`.
* **Exact matrix representations & `lem:triang` bounds** for `T_A = 4 ε*ᵀ U c` and
  `T_B = 4 ε*ᵀ (U Uᵀ) ε*` (`U = 𝒯₊(A)`):
  - `‖U c‖₂² ≤ ⌈log₂ n⌉² ‖A‖₂² ‖c‖₂²`,
  - `tr((U Uᵀ)²) ≤ (1/2) ⌈log₂ n⌉² ‖A‖₂² tr(A²)`.
* **Truncation + Markov convergence engine** for Conditions (a) and (b) of Hall–Heyde 3.1.
* **Lemma A.7 (`lem:asymnorm`)**:
  1. `quadratic_form_asymNorm`: `q_n⁻¹/² (ε*ᵀ A_n ε* - tr(A_n)) / ν_{A,n} ⇒ N(0, 1)`
     (unconditional via `hallHeydeCorollary31`).
  2. `glsDenominator_tendstoInMeasure_one`: `D_n →ᵖ 1`.
* **Theorem 4.1 (`thrm:Fnorm`)**:
  `theorem_4_1_infeasible_gls_F_asymNorm`:
  `q_n¹/² / ν_{F,n} · (F_n - 1) ⇒ N(0, 1)` (unconditional via `hallHeydeCorollary31`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix BigOperators Topology ENNReal
open Matrix HansenEconometrics

namespace FixedEffects

/-! ### Slutsky Helpers (Scalar Division & Event Agreement) -/

section SlutskyHelpers

/-- **Scalar Slutsky division**: if `X_n ⇒ Z` and `Y_n →ᵖ c` with `c > 0`,
then `X_n / Y_n ⇒ Z / c`. -/
theorem tendstoInDistribution_div_const_pos
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ} (hc : 0 < c)
    (hX : TendstoInDistribution X atTop Z (fun _ => μ) ν)
    (hY : TendstoInMeasure μ Y atTop (fun _ => c))
    (hY_meas : ∀ n, AEMeasurable (Y n) μ)
    (hdiv_meas : ∀ n, AEMeasurable (fun ω => X n ω / Y n ω) μ) :
    TendstoInDistribution (fun n ω => X n ω / Y n ω) atTop (fun ω => Z ω / c) (fun _ => μ) ν := by
  let c₂ : ℝ := c / 2
  have hc₂ : 0 < c₂ := by positivity
  have hmax_c : max c c₂ = c := max_eq_left (by dsimp [c₂]; linarith)
  have hg : Continuous (fun p : ℝ × ℝ => p.1 / max p.2 c₂) :=
    continuous_fst.div (continuous_snd.max continuous_const)
      fun p => ne_of_gt (lt_of_lt_of_le hc₂ (le_max_right p.2 c₂))
  have hclip : TendstoInDistribution (fun n ω => X n ω / max (Y n ω) c₂) atTop
      (fun ω => Z ω / c) (fun _ => μ) ν := by
    have hraw := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => p.1 / max p.2 c₂) hg hY hY_meas
    simpa [Function.comp_def, c₂, hmax_c] using hraw
  have hdiff : TendstoInMeasure μ
      (fun n ω => X n ω / Y n ω - X n ω / max (Y n ω) c₂) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hYdist := (tendstoInMeasure_iff_dist).mp hY c₂ hc₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hYdist
      (fun _ => zero_le _) (fun n => measure_mono fun ω hω => ?_)
    by_contra hnot
    have hdist_lt : |Y n ω - c| < c₂ := by
      simpa [Real.dist_eq] using not_le.mp hnot
    have hY_gt : c₂ < Y n ω := by
      have hb := abs_lt.mp hdist_lt
      dsimp [c₂] at hb ⊢
      linarith
    have hmax : max (Y n ω) c₂ = Y n ω := max_eq_left hY_gt.le
    have hzero : X n ω / Y n ω - X n ω / max (Y n ω) c₂ = 0 := by simp [hmax]
    have hε_le : ε ≤ 0 := by simpa [Real.dist_eq, hzero] using hω
    exact (not_le_of_gt hε) hε_le
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun n ω => X n ω / max (Y n ω) c₂)
    (Y := fun n ω => X n ω / Y n ω)
    (Z := fun ω => Z ω / c) hclip hdiff hdiv_meas

/-- Scalar Slutsky division with `Y_n →ᵖ 1`: if `X_n ⇒ N(0, 1)` and `Y_n →ᵖ 1`,
then `X_n / Y_n ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_div_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1))
    (hY : TendstoInMeasure μ Y atTop (fun _ => (1 : ℝ)))
    (hY_meas : ∀ n, AEMeasurable (Y n) μ)
    (hdiv_meas : ∀ n, AEMeasurable (fun ω => X n ω / Y n ω) μ) :
    TendstoInDistribution (fun n ω => X n ω / Y n ω) atTop (id : ℝ → ℝ)
      (fun _ => μ) (gaussianReal 0 1) := by
  have h := tendstoInDistribution_div_const_pos one_pos hX hY hY_meas hdiv_meas
  simpa [div_one] using h

/-- If `X_n` and `Y_n` agree on events `E_n` with `μ(E_nᶜ) → 0`, then `Y_n - X_n →ᵖ 0`. -/
lemma tendstoInMeasure_sub_of_agree_on_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    (hE : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hagree : ∀ n, ∀ ω ∈ E n, Y n ω = X n ω) :
    TendstoInMeasure μ (fun n ω => Y n ω - X n ω) atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
    (fun _ => zero_le _) (fun n => measure_mono fun ω hω => ?_)
  intro hmem
  have h0 : Y n ω - X n ω = 0 := sub_eq_zero.mpr (hagree n ω hmem)
  have hle : ε ≤ 0 := by simpa [Real.dist_eq, h0] using hω
  exact (not_le_of_gt hε) hle

/-- If `X_n ⇒ Z` and `Y_n` agrees with `X_n` on events `E_n` with `μ(E_nᶜ) → 0`, then `Y_n ⇒ Z`. -/
theorem tendstoInDistribution_of_agree_on_event
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {E : ℕ → Set Ω}
    (hX : TendstoInDistribution X atTop Z (fun _ => μ) ν)
    (hE : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hagree : ∀ n, ∀ ω ∈ E n, Y n ω = X n ω)
    (hY_meas : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInDistribution Y atTop Z (fun _ => μ) ν :=
  tendstoInDistribution_of_tendstoInMeasure_sub (X := X) (Y := Y) (Z := Z) hX
    (tendstoInMeasure_sub_of_agree_on_event hE hagree) hY_meas

end SlutskyHelpers

/-! ### Exact Martingale Difference Decomposition & `lem:triang` Bounds -/

section MartingaleDecomposition

variable {n T : ℕ}

/-- Stack block-indexed vectors `e : Fin n → Fin T → ℝ` into `Fin n × Fin T → ℝ`. -/
def stackVec (e : Fin n → Fin T → ℝ) : Fin n × Fin T → ℝ :=
  fun p => e p.1 p.2

/-- Diagonal quadratic block term `a_i = ε*ᵢᵀ Aᵢᵢ ε*ᵢ - tr(Aᵢᵢ)`. -/
def mdaDiagTerm (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (e : Fin n → Fin T → ℝ) (i : Fin n) : ℝ :=
  quadForm (diagBlock A i) (e i) - (diagBlock A i).trace

/-- Past linear combination `h_i = ∑_{j < i} Aᵢⱼ ε*ⱼ ∈ ℝᵀ`. -/
def mdaPastVec (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (e : Fin n → Fin T → ℝ) (i : Fin n) : Fin T → ℝ :=
  fun t => ∑ j ∈ Finset.univ.filter (· < i), ∑ s : Fin T, A (i, t) (j, s) * e j s

/-- Cross-block martingale term `b_i = 2 ε*ᵢᵀ h_i`. -/
def mdaCrossTerm (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (e : Fin n → Fin T → ℝ) (i : Fin n) : ℝ :=
  2 * dotProduct (e i) (mdaPastVec A e i)

/-- **Exact algebraic martingale difference decomposition** (Lemma A.7, Proof Part 1):
for any symmetric `(nT) × (nT)` matrix `A`,
`ε*ᵀ A ε* - tr(A) = ∑ᵢ (aᵢ + bᵢ)`. -/
theorem quadForm_sub_trace_eq_sum_mda
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A)
    (e : Fin n → Fin T → ℝ) :
    quadForm A (stackVec e) - A.trace =
      ∑ i : Fin n, (mdaDiagTerm A e i + mdaCrossTerm A e i) := by
  have hsymm : ∀ p q, A q p = A p q := fun p q => by
    have := congr_fun (congr_fun hA p) q
    simpa [Matrix.transpose_apply] using this
  have htr : A.trace = ∑ i : Fin n, (diagBlock A i).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, diagBlock, blockEntry]
  have hQ : quadForm A (stackVec e) =
      (∑ i : Fin n, quadForm (diagBlock A i) (e i)) +
      2 * ∑ i : Fin n, dotProduct (e i) (mdaPastVec A e i) := by
    rw [quadForm_eq_sum]
    simp_rw [Fintype.sum_prod_type, stackVec]
    have hblock :
        (∑ i : Fin n, ∑ t : Fin T, ∑ j : Fin n, ∑ s : Fin T,
          A (i, t) (j, s) * (e i t * e j s)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, ∑ s : Fin T,
          A (i, t) (j, s) * (e i t * e j s) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [hblock]
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin n, ∑ t : Fin T, ∑ s : Fin T, A (i, t) (j, s) * (e i t * e j s)) =
        quadForm (diagBlock A i) (e i) +
        (∑ j ∈ Finset.univ.filter (· < i), ∑ t : Fin T, ∑ s : Fin T,
          A (i, t) (j, s) * (e i t * e j s)) +
        (∑ j ∈ Finset.univ.filter (i < ·), ∑ t : Fin T, ∑ s : Fin T,
          A (i, t) (j, s) * (e i t * e j s)) := by
      intro i
      rw [quadForm_eq_sum]
      have h1 : ∀ j : Fin n,
          (∑ t : Fin T, ∑ s : Fin T, A (i, t) (j, s) * (e i t * e j s)) =
          (if j = i then ∑ t : Fin T, ∑ s : Fin T, A (i, t) (j, s) * (e i t * e j s) else 0) +
          (if j < i then ∑ t : Fin T, ∑ s : Fin T, A (i, t) (j, s) * (e i t * e j s) else 0) +
          (if i < j then ∑ t : Fin T, ∑ s : Fin T, A (i, t) (j, s) * (e i t * e j s) else 0) := by
        intro j
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · have hne : j ≠ i := ne_of_lt hlt
          have hngt : ¬ i < j := not_lt.mpr hlt.le
          simp [hlt, hne, hngt]
        · simp
        · have hne : j ≠ i := ne_of_gt hgt
          have hnlt : ¬ j < i := not_lt.mpr hgt.le
          simp [hgt, hne, hnlt]
      have h1_sum :
          (∑ j : Fin n, ∑ t : Fin T, ∑ s : Fin T, A (i, t) (j, s) * (e i t * e j s)) =
          ∑ j : Fin n,
            ((if j = i then ∑ t : Fin T, ∑ s : Fin T, A (i, t) (j, s) * (e i t * e j s) else 0) +
             (if j < i then ∑ t : Fin T, ∑ s : Fin T, A (i, t) (j, s) * (e i t * e j s) else 0) +
             (if i < j then ∑ t : Fin T, ∑ s : Fin T, A (i, t) (j, s) * (e i t * e j s) else 0)) :=
        Finset.sum_congr rfl fun j _ => h1 j
      rw [h1_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter]
      rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hupper_eq_lower :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ∑ t : Fin T, ∑ s : Fin T,
          A (i, t) (j, s) * (e i t * e j s)) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), ∑ t : Fin T, ∑ s : Fin T,
          A (i, t) (j, s) * (e i t * e j s)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j < i
      · simp only [hji, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hsymm (i, t) (j, s)]; ring
      · simp [hji]
    have hlower_eq_dot : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.filter (· < i), ∑ t : Fin T, ∑ s : Fin T,
          A (i, t) (j, s) * (e i t * e j s)) =
        dotProduct (e i) (mdaPastVec A e i) := by
      intro i
      unfold dotProduct mdaPastVec
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun s _ => by ring
    rw [hupper_eq_lower]
    simp_rw [hlower_eq_dot]
    ring
  rw [hQ, htr]
  unfold mdaDiagTerm mdaCrossTerm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- Exact matrix representation of `T_A = 4 ∑ᵢ cᵢᵀ hᵢ = 4 ε*ᵀ (U c)` where `U = 𝒯₊(A)`. -/
theorem mda_TA_eq_upperBlockTriang_mulVec
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A)
    (e c : Fin n → Fin T → ℝ) :
    ∑ i : Fin n, dotProduct (c i) (mdaPastVec A e i) =
      dotProduct (stackVec e) (upperBlockTriang A *ᵥ stackVec c) := by
  have hsymm : ∀ p q, A q p = A p q := fun p q => by
    have := congr_fun (congr_fun hA p) q
    simpa [Matrix.transpose_apply] using this
  unfold dotProduct mdaPastVec
  simp_rw [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    upperBlockTriang_apply, stackVec, Finset.sum_filter, Finset.mul_sum]
  calc
    (∑ i : Fin n, ∑ t : Fin T, ∑ j : Fin n,
        c i t * if j < i then ∑ s : Fin T, A (i, t) (j, s) * e j s else 0)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T,
          c i t * if j < i then ∑ s : Fin T, A (i, t) (j, s) * e j s else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ t : Fin T,
          c i t * if j < i then ∑ s : Fin T, A (i, t) (j, s) * e j s else 0 := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ s : Fin T, ∑ i : Fin n, ∑ t : Fin T,
          e j s * ((if j < i then A (j, s) (i, t) else 0) * c i t) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        calc
          (∑ i : Fin n, ∑ t : Fin T,
              c i t * if j < i then ∑ s : Fin T, A (i, t) (j, s) * e j s else 0)
            = ∑ i : Fin n, ∑ t : Fin T, ∑ s : Fin T,
                e j s * ((if j < i then A (j, s) (i, t) else 0) * c i t) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
              by_cases hji : j < i
              · simp only [hji, ↓reduceIte, Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [hsymm (i, t) (j, s)]; ring
              · simp [hji]
          _ = ∑ i : Fin n, ∑ s : Fin T, ∑ t : Fin T,
                e j s * ((if j < i then A (j, s) (i, t) else 0) * c i t) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s : Fin T, ∑ i : Fin n, ∑ t : Fin T,
                e j s * ((if j < i then A (j, s) (i, t) else 0) * c i t) := Finset.sum_comm

/-- Exact matrix representation of `T_B = 4 ∑ᵢ ‖hᵢ‖₂² = 4 ε*ᵀ (U Uᵀ) ε*` where `U = 𝒯₊(A)`. -/
theorem mda_TB_eq_quadForm_upperBlockTriang
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A)
    (e : Fin n → Fin T → ℝ) :
    (∑ i : Fin n, ∑ t : Fin T, (mdaPastVec A e i t) ^ 2) =
      quadForm (upperBlockTriang A * (upperBlockTriang A)ᵀ) (stackVec e) := by
  have hsymm : ∀ p q, A q p = A p q := fun p q => by
    have := congr_fun (congr_fun hA p) q
    simpa [Matrix.transpose_apply] using this
  have hUt : ∀ p : Fin n × Fin T,
      ((upperBlockTriang A)ᵀ *ᵥ stackVec e) p = mdaPastVec A e p.1 p.2 := by
    intro ⟨i, t⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, upperBlockTriang_apply,
      Fintype.sum_prod_type, stackVec, mdaPastVec]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j < i
    · simp only [hji, ↓reduceIte]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hsymm (i, t) (j, s)]
    · simp [hji]
  have hnorm : (∑ i : Fin n, ∑ t : Fin T, (mdaPastVec A e i t) ^ 2) =
      dotProduct ((upperBlockTriang A)ᵀ *ᵥ stackVec e)
        ((upperBlockTriang A)ᵀ *ᵥ stackVec e) := by
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hUt (i, t), sq]
  rw [hnorm, dotProduct_mulVec_self_eq, Matrix.transpose_transpose]
  rfl

/-- **`lem:triang` bound for `T_A` (Lemma A.7, Proof Step (a))**:
`‖U c‖₂² ≤ ⌈log₂ n⌉² · ‖A‖₂² · ‖c‖₂²`. -/
theorem upperBlockTriang_mulVec_normSq_le
    (A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ) (c : Fin n × Fin T → ℝ) :
    dotProduct (upperBlockTriang A *ᵥ c) (upperBlockTriang A *ᵥ c) ≤
      (Nat.clog 2 n : ℝ) ^ 2 * (spectralNorm A) ^ 2 * dotProduct c c := by
  let vc : EuclideanSpace ℝ (Fin n × Fin T) := WithLp.toLp 2 c
  have hvc : ‖vc‖ ^ 2 = dotProduct c c := by
    rw [euclidean_norm_sq]; simp [dotProduct, vc, sq]
  have hUvc : ‖(Matrix.toEuclideanLin (upperBlockTriang A)) vc‖ ^ 2 =
      dotProduct (upperBlockTriang A *ᵥ c) (upperBlockTriang A *ᵥ c) := by
    rw [euclidean_norm_sq]
    simp [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, vc, sq]
  rw [← hvc, ← hUvc]
  have h1 := euclidean_mulVec_norm_le (upperBlockTriang A) vc
  have h2 := upperBlockTriang_spectralNorm_le n A
  have h3 : ‖(Matrix.toEuclideanLin (upperBlockTriang A)) vc‖ ≤
      ((Nat.clog 2 n : ℝ) * spectralNorm A) * ‖vc‖ :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg vc))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
  calc
    ‖(Matrix.toEuclideanLin (upperBlockTriang A)) vc‖ ^ 2
      ≤ (((Nat.clog 2 n : ℝ) * spectralNorm A) * ‖vc‖) ^ 2 := hsq
    _ = (Nat.clog 2 n : ℝ) ^ 2 * (spectralNorm A) ^ 2 * ‖vc‖ ^ 2 := by ring

/-- **`lem:triang` bound for `T_B` (Lemma A.7, Proof Step (a))**:
for `Q = U Uᵀ` (`U = 𝒯₊(A)`), `tr(Q²) ≤ (1/2) · ⌈log₂ n⌉² · ‖A‖₂² · tr(A²)`. -/
theorem trace_sq_upperBlockTriang_mul_transpose_le
    {A : Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ} (hA : Aᵀ = A) :
    let U := upperBlockTriang A
    let Q := U * Uᵀ
    (Q * Q).trace ≤
      (1 / 2 : ℝ) * (Nat.clog 2 n : ℝ) ^ 2 * (spectralNorm A) ^ 2 * (A * A).trace := by
  intro U Q
  have hQ_symm : Qᵀ = Q := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← frobNormSq_eq_trace_sq_of_symm hQ_symm, ← frobNormSq_eq_trace_sq_of_symm hA]
  have h1 : frobNormSq Q ≤ (spectralNorm U) ^ 2 * frobNormSq U := by
    dsimp only [Q]
    simpa [frobNormSq_transpose] using frobNormSq_mul_le_spectralNorm_sq_mul U Uᵀ
  have h2 : (spectralNorm U) ^ 2 ≤ (Nat.clog 2 n : ℝ) ^ 2 * (spectralNorm A) ^ 2 := by
    have htri := upperBlockTriang_spectralNorm_le n A
    have hsq := pow_le_pow_left₀ (spectralNorm_nonneg U) htri 2
    simpa [mul_pow] using hsq
  have h3 : frobNormSq U ≤ (1 / 2 : ℝ) * frobNormSq A :=
    frobNormSq_upperBlockTriang_le_half_of_symm hA
  calc
    frobNormSq Q
      ≤ (spectralNorm U) ^ 2 * frobNormSq U := h1
    _ ≤ ((Nat.clog 2 n : ℝ) ^ 2 * (spectralNorm A) ^ 2) * ((1 / 2 : ℝ) * frobNormSq A) :=
        mul_le_mul h2 h3 (frobNormSq_nonneg U) (by positivity)
    _ = (1 / 2 : ℝ) * (Nat.clog 2 n : ℝ) ^ 2 * (spectralNorm A) ^ 2 * frobNormSq A := by ring

end MartingaleDecomposition

/-! ### Truncation + Markov Convergence Engine (Conditions (a) & (b) of Lemma A.7) -/

section MarkovTruncation

lemma eventually_le_of_tendsto_zero_ennreal {f : ℕ → ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 0)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, f n ≤ δ :=
  Filter.eventually_atTop.mpr (ENNReal.tendsto_atTop_zero.mp hf δ hδ)

/-- Clean finite-measure version of Markov's inequality on a measurable set `S`. -/
lemma measure_inter_ge_le_ofReal_div_of_isFinite
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {S : Set Ω} {t r : ℝ} (ht : 0 < t)
    (hS : MeasurableSet S)
    (hf_nonneg : ∀ᵐ ω ∂(μ.restrict S), 0 ≤ f ω)
    (hf_int : IntegrableOn f S μ)
    (hbound : ∫ ω in S, f ω ∂μ ≤ r) :
    μ (S ∩ {ω | t ≤ f ω}) ≤ ENNReal.ofReal (r / t) := by
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict S) hf_nonneg hf_int t
  have hmeas_eq : μ (S ∩ {ω | t ≤ f ω}) = (μ.restrict S) {ω | t ≤ f ω} := by
    rw [Measure.restrict_apply' hS, Set.inter_comm]
  rw [hmeas_eq]
  have hfin : (μ.restrict S) {ω | t ≤ f ω} ≠ ⊤ := measure_ne_top _ _
  have hreal_le : ((μ.restrict S) {ω | t ≤ f ω}).toReal ≤ r / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact hmark.trans hbound
  exact (ENNReal.le_ofReal_iff_toReal_le hfin
    (le_trans ENNReal.toReal_nonneg hreal_le)).mpr hreal_le

/-- **Truncated L²-to-probability convergence (used for Condition (a) of Lemma A.7)**:
If `μ(E_nᶜ) → 0`, `νsq_n` is bounded away from `0` in probability, and on `E_n ∩ {νsq_n ≥ c}`
the L² distance `∫ (X_n - a)² dμ` vanishes for each `c > 0`, then `X_n →ᵖ a`. -/
theorem tendstoInMeasure_of_truncated_L2_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X νsq : ℕ → Ω → ℝ} {a : ℝ} {E : ℕ → Set Ω}
    (hE_meas : ∀ n, MeasurableSet (E n))
    (hν_meas : ∀ n, Measurable (νsq n))
    (hE : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hν_pos_prob : ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ {ω | νsq n ω < c} ≤ δ)
    (hX_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn (fun ω => (X n ω - a) ^ 2) (E n ∩ {ω | c ≤ νsq n ω}) μ)
    (hL2 : ∀ c : ℝ, 0 < c → ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∫ ω in (E n ∩ {ω | c ≤ νsq n ω}), (X n ω - a) ^ 2 ∂μ ≤ r n) :
    TendstoInMeasure μ X atTop (fun _ => a) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rw [← Filter.eventually_atTop]
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨c, hc_pos, hc_ev⟩ := hν_pos_prob (δ / 3) hδ3
  obtain ⟨r, hr_tendsto, hr_bound⟩ := hL2 c hc_pos
  have hE_ev : ∀ᶠ n in atTop, μ (E n)ᶜ ≤ δ / 3 :=
    eventually_le_of_tendsto_zero_ennreal hE hδ3
  have hr_ev : ∀ᶠ n in atTop, ENNReal.ofReal (r n / ε ^ 2) ≤ δ / 3 := by
    have hdiv : Tendsto (fun n => r n / ε ^ 2) atTop (𝓝 0) := by
      simpa using hr_tendsto.div_const (ε ^ 2)
    have hofReal : Tendsto (fun n => ENNReal.ofReal (r n / ε ^ 2)) atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
    exact eventually_le_of_tendsto_zero_ennreal hofReal hδ3
  filter_upwards [hE_ev, hc_ev, hr_ev] with n hEn hcn hrn
  set S := E n ∩ {ω | c ≤ νsq n ω}
  have hS_meas : MeasurableSet S :=
    (hE_meas n).inter (measurableSet_le measurable_const (hν_meas n))
  have hsub : {ω | ε ≤ dist (X n ω) a} ⊆
      (E n)ᶜ ∪ {ω | νsq n ω < c} ∪ (S ∩ {ω | ε ^ 2 ≤ (X n ω - a) ^ 2}) := by
    intro ω hω
    by_cases h1 : ω ∈ E n
    · by_cases h2 : c ≤ νsq n ω
      · right
        refine ⟨⟨h1, h2⟩, ?_⟩
        have habs : ε ≤ |X n ω - a| := by simpa [Real.dist_eq] using hω
        have hsq := pow_le_pow_left₀ hε.le habs 2
        simpa [sq_abs] using hsq
      · left; right; exact lt_of_not_ge h2
    · left; left; exact h1
  have hmarkov : μ (S ∩ {ω | ε ^ 2 ≤ (X n ω - a) ^ 2}) ≤ ENNReal.ofReal (r n / ε ^ 2) :=
    measure_inter_ge_le_ofReal_div_of_isFinite (sq_pos_of_pos hε) hS_meas
      (ae_of_all _ fun _ => sq_nonneg _) (hX_int n c hc_pos) (hr_bound n)
  calc
    μ {ω | ε ≤ dist (X n ω) a}
      ≤ μ ((E n)ᶜ ∪ {ω | νsq n ω < c} ∪ (S ∩ {ω | ε ^ 2 ≤ (X n ω - a) ^ 2})) := measure_mono hsub
    _ ≤ μ ((E n)ᶜ ∪ {ω | νsq n ω < c}) + μ (S ∩ {ω | ε ^ 2 ≤ (X n ω - a) ^ 2}) :=
        measure_union_le _ _
    _ ≤ μ (E n)ᶜ + μ {ω | νsq n ω < c} + μ (S ∩ {ω | ε ^ 2 ≤ (X n ω - a) ^ 2}) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add hEn hcn) (hmarkov.trans hrn)
    _ = δ := by
        rw [ENNReal.div_eq_inv_mul, ← add_mul, ← add_mul]
        have h3 : (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ := by ring
        rw [h3, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- **Truncated L¹-to-probability convergence (used for Condition (b) of Lemma A.7)**:
If `L_n ≥ 0` a.e., `μ(E_nᶜ) → 0`, `νsq_n` is bounded away from `0` in probability, and on
`E_n ∩ {νsq_n ≥ c}` the L¹ integral `∫ L_n dμ` vanishes for each `c > 0`, then `L_n →ᵖ 0`. -/
theorem tendstoInMeasure_of_truncated_L1_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L νsq : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    (hE_meas : ∀ n, MeasurableSet (E n))
    (hν_meas : ∀ n, Measurable (νsq n))
    (hE : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hν_pos_prob : ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ {ω | νsq n ω < c} ≤ δ)
    (hL_nonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω)
    (hL_int : ∀ n (c : ℝ), 0 < c → IntegrableOn (L n) (E n ∩ {ω | c ≤ νsq n ω}) μ)
    (hL1 : ∀ c : ℝ, 0 < c → ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∫ ω in (E n ∩ {ω | c ≤ νsq n ω}), L n ω ∂μ ≤ r n) :
    TendstoInMeasure μ L atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rw [← Filter.eventually_atTop]
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨c, hc_pos, hc_ev⟩ := hν_pos_prob (δ / 3) hδ3
  obtain ⟨r, hr_tendsto, hr_bound⟩ := hL1 c hc_pos
  have hE_ev : ∀ᶠ n in atTop, μ (E n)ᶜ ≤ δ / 3 :=
    eventually_le_of_tendsto_zero_ennreal hE hδ3
  have hr_ev : ∀ᶠ n in atTop, ENNReal.ofReal (r n / ε) ≤ δ / 3 := by
    have hdiv : Tendsto (fun n => r n / ε) atTop (𝓝 0) := by
      simpa using hr_tendsto.div_const ε
    have hofReal : Tendsto (fun n => ENNReal.ofReal (r n / ε)) atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
    exact eventually_le_of_tendsto_zero_ennreal hofReal hδ3
  filter_upwards [hE_ev, hc_ev, hr_ev] with n hEn hcn hrn
  set S := E n ∩ {ω | c ≤ νsq n ω}
  have hS_meas : MeasurableSet S :=
    (hE_meas n).inter (measurableSet_le measurable_const (hν_meas n))
  have hnull : μ {ω | ¬ (0 ≤ L n ω)} = 0 := ae_iff.mp (hL_nonneg n)
  have hsub : {ω | ε ≤ dist (L n ω) 0} ⊆
      (E n)ᶜ ∪ {ω | νsq n ω < c} ∪ {ω | ¬ (0 ≤ L n ω)} ∪ (S ∩ {ω | ε ≤ L n ω}) := by
    intro ω hω
    by_cases h1 : ω ∈ E n
    · by_cases h2 : c ≤ νsq n ω
      · by_cases h3 : 0 ≤ L n ω
        · right
          refine ⟨⟨h1, h2⟩, ?_⟩
          have habs : ε ≤ |L n ω| := by simpa [Real.dist_eq] using hω
          rwa [abs_of_nonneg h3] at habs
        · left; right; exact h3
      · left; left; right; exact lt_of_not_ge h2
    · left; left; left; exact h1
  have hmarkov : μ (S ∩ {ω | ε ≤ L n ω}) ≤ ENNReal.ofReal (r n / ε) :=
    measure_inter_ge_le_ofReal_div_of_isFinite hε hS_meas
      (ae_restrict_of_ae (hL_nonneg n)) (hL_int n c hc_pos) (hr_bound n)
  calc
    μ {ω | ε ≤ dist (L n ω) 0}
      ≤ μ ((E n)ᶜ ∪ {ω | νsq n ω < c} ∪ {ω | ¬ (0 ≤ L n ω)} ∪ (S ∩ {ω | ε ≤ L n ω})) :=
        measure_mono hsub
    _ ≤ μ ((E n)ᶜ ∪ {ω | νsq n ω < c} ∪ {ω | ¬ (0 ≤ L n ω)}) + μ (S ∩ {ω | ε ≤ L n ω}) :=
        measure_union_le _ _
    _ ≤ μ ((E n)ᶜ ∪ {ω | νsq n ω < c}) + μ {ω | ¬ (0 ≤ L n ω)} + μ (S ∩ {ω | ε ≤ L n ω}) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ μ (E n)ᶜ + μ {ω | νsq n ω < c} + μ {ω | ¬ (0 ≤ L n ω)} + μ (S ∩ {ω | ε ≤ L n ω}) :=
        add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ = μ (E n)ᶜ + μ {ω | νsq n ω < c} + μ (S ∩ {ω | ε ≤ L n ω}) := by rw [hnull, add_zero]
    _ ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add hEn hcn) (hmarkov.trans hrn)
    _ = δ := by
        rw [ENNReal.div_eq_inv_mul, ← add_mul, ← add_mul]
        have h3 : (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ := by ring
        rw [h3, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- **Lemma A.7 Part 2 (`lem:asymnorm` denominator convergence)**:
If `μ(E_nᶜ) → 0` and `∫_{E_n} (D_n - 1)² dμ ≤ C / m_n` with `m_n → ∞`, then `D_n →ᵖ 1`. -/
theorem glsDenominator_tendstoInMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ℕ → Ω → ℝ} {E : ℕ → Set Ω} {m : ℕ → ℝ} {C : ℝ}
    (hE_meas : ∀ n, MeasurableSet (E n))
    (hE : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hm : Tendsto m atTop atTop)
    (hD_int : ∀ n, IntegrableOn (fun ω => (D n ω - 1) ^ 2) (E n) μ)
    (hCheb : ∀ n, ∫ ω in E n, (D n ω - 1) ^ 2 ∂μ ≤ C / m n) :
    TendstoInMeasure μ D atTop (fun _ => (1 : ℝ)) := by
  refine tendstoInMeasure_of_truncated_L2_bound
    (νsq := fun _ _ => (1 : ℝ)) hE_meas (fun _ => measurable_const) hE
    (fun δ _ => ⟨(1 / 2 : ℝ), by positivity, Eventually.of_forall fun n => by
      have hempty : {ω : Ω | (1 : ℝ) < (1 / 2 : ℝ)} = ∅ := by ext; norm_num
      rw [hempty, measure_empty]; exact zero_le _⟩)
    (fun n c _ => (hD_int n).mono_set Set.inter_subset_left)
    (fun c _ => ⟨fun n => C / m n, tendsto_const_nhds.div_atTop hm, fun n =>
      (setIntegral_mono_set (hD_int n) (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall Set.inter_subset_left)).trans (hCheb n)⟩)

end MarkovTruncation

/-! ### Lemma A.7 Part 1 (`lem:asymnorm`) and Theorem 4.1 (`thrm:Fnorm`) -/

section MainTheorems

/-- **Lemma A.7 Part 1 (`lem:asymnorm`)**:
Given a sequence of symmetric `(nT) × (nT)` random matrices `A_n` and standardized error blocks
`ε*_{n,i}` forming a truncated martingale difference array `M` with
`∑ᵢ M.ξ n i = 1_{E_n} · q_n⁻¹/² (ε*ᵀ A_n ε* - tr(A_n)) / ν_{A,n}`,
under `q_n / (⌈log₂ n⌉)² → ∞`, `μ(E_nᶜ) → 0`, `ν_{A,n}⁻² = O_p(1)`, the `lem:triang`
conditional variance L² bound, and the conditional Lyapunov L¹ bound,
Hall–Heyde Corollary 3.1 (`hallHeydeCorollary31`) unconditionally yields
`q_n⁻¹/² (ε*ᵀ A_n ε* - tr(A_n)) / ν_{A,n} ⇒ N(0, 1)`. -/
theorem quadratic_form_asymNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ}
    (qR : ℕ → ℝ)
    (A : (n : ℕ) → Ω → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (e : (n : ℕ) → Ω → Fin n → Fin T → ℝ)
    (νsq : ℕ → Ω → ℝ)
    (E : ℕ → Set Ω)
    (M : MartingaleDifferenceArray μ)
    (hA_symm : ∀ n ω, (A n ω)ᵀ = A n ω)
    (hE_meas : ∀ n, MeasurableSet (E n))
    (hν_meas : ∀ n, Measurable (νsq n))
    (hE_prob : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hq_growth : Tendsto (fun n => ((Nat.clog 2 n : ℝ) ^ 2) / qR n) atTop (𝓝 0))
    (hq_atTop : Tendsto qR atTop atTop)
    (hν_pos_prob : ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ {ω | νsq n ω < c} ≤ δ)
    (hM_eq : ∀ n, ∀ ω ∈ E n,
      ∀ i : Fin n,
        M.ξ n i ω =
          (mdaDiagTerm (A n ω) (e n ω) i + mdaCrossTerm (A n ω) (e n ω) i) /
            (Real.sqrt (qR n) * Real.sqrt (νsq n ω)))
    (hCondVar_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn
        (fun ω => ((∑ i : Fin n,
          (μ[fun ω' => (M.ξ n i ω') ^ 2 | M.ℱ n i.castSucc] ω)) - 1) ^ 2)
        (E n ∩ {ω | c ≤ νsq n ω}) μ)
    (hCondVar_bound : ∃ C₃ : ℝ, ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νsq n ω}),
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
        (E n ∩ {ω | c ≤ νsq n ω}) μ)
    (hLind_bound : ∃ (C₇ δ : ℝ), 0 < δ ∧ ∀ (ε : ℝ), 0 < ε → ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νsq n ω}),
        (∑ i : Fin n,
          (μ[fun ω' => if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
            M.ℱ n i.castSucc] ω)) ∂μ
        ≤ C₇ / (ε ^ δ * (qR n) ^ (δ / 2) * c ^ (1 + δ / 2)))
    (hStat_meas : ∀ n, AEMeasurable
      (fun ω => (quadForm (A n ω) (stackVec (e n ω)) - (A n ω).trace) /
        (Real.sqrt (qR n) * Real.sqrt (νsq n ω))) μ) :
    TendstoInDistribution
      (fun n ω => (quadForm (A n ω) (stackVec (e n ω)) - (A n ω).trace) /
        (Real.sqrt (qR n) * Real.sqrt (νsq n ω)))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  -- Step 1: Verify Condition (a) of Hall–Heyde Cor. 3.1 via L² truncation.
  have hCondA : TendstoInMeasure μ
      (fun n ω => ∑ i : Fin n,
        (μ[fun ω' => (M.ξ n i ω') ^ 2 | M.ℱ n i.castSucc] ω))
      atTop (fun _ => (1 : ℝ)) := by
    obtain ⟨C₃, hC₃⟩ := hCondVar_bound
    refine tendstoInMeasure_of_truncated_L2_bound hE_meas hν_meas hE_prob hν_pos_prob
      hCondVar_int fun c hc => ⟨fun n => C₃ * ((Nat.clog 2 n : ℝ) ^ 2 / qR n) / c ^ 2, ?_,
        fun n => hC₃ n c hc⟩
    have h1 := hq_growth.const_mul C₃
    have h2 := h1.div_const (c ^ 2)
    simpa using h2
  -- Step 2: Verify Condition (b) of Hall–Heyde Cor. 3.1 via L¹ truncation.
  have hCondB : ∀ ε : ℝ, 0 < ε →
      TendstoInMeasure μ
        (fun n ω => ∑ i : Fin n,
          (μ[fun ω' => if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
            M.ℱ n i.castSucc] ω))
        atTop (fun _ => (0 : ℝ)) := by
    intro ε hε
    obtain ⟨C₇, δ, hδ_pos, hC₇⟩ := hLind_bound
    refine tendstoInMeasure_of_truncated_L1_bound hE_meas hν_meas hE_prob hν_pos_prob
      (hLind_nonneg ε hε) (hLind_int ε hε) fun c hc =>
      ⟨fun n => C₇ / (ε ^ δ * (qR n) ^ (δ / 2) * c ^ (1 + δ / 2)), ?_,
        fun n => hC₇ ε hε n c hc⟩
    have hδ2 : 0 < δ / 2 := half_pos hδ_pos
    have hq_rpow : Tendsto (fun n => (qR n) ^ (δ / 2)) atTop atTop :=
      (tendsto_rpow_atTop hδ2).comp hq_atTop
    have hden_atTop : Tendsto (fun n => ε ^ δ * (qR n) ^ (δ / 2) * c ^ (1 + δ / 2))
        atTop atTop := by
      have hpos1 : 0 < ε ^ δ := Real.rpow_pos_of_pos hε δ
      have hpos2 : 0 < c ^ (1 + δ / 2) := Real.rpow_pos_of_pos hc (1 + δ / 2)
      have h1 : Tendsto (fun n => (ε ^ δ * c ^ (1 + δ / 2)) * (qR n) ^ (δ / 2)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (mul_pos hpos1 hpos2) hq_rpow
      refine h1.congr fun n => by ring
    exact tendsto_const_nhds.div_atTop hden_atTop
  -- Step 3: Apply the unconditionally proved Hall–Heyde Corollary 3.1 (`hallHeydeCorollary31`).
  have hSum_norm : TendstoInDistribution (fun n ω => ∑ i : Fin n, M.ξ n i ω)
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) :=
    hallHeydeCorollary31 μ M hCondA hCondB
  -- Step 4: On `E n`, `∑ i, M.ξ n i` agrees with `(quadForm (A n) e - tr(A n)) / (√q_n √νsq_n)`.
  refine tendstoInDistribution_of_agree_on_event hSum_norm hE_prob ?_ hStat_meas
  intro n ω hω
  have hsum : (∑ i : Fin n, M.ξ n i ω) =
      (∑ i : Fin n, (mdaDiagTerm (A n ω) (e n ω) i + mdaCrossTerm (A n ω) (e n ω) i)) /
        (Real.sqrt (qR n) * Real.sqrt (νsq n ω)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => hM_eq n ω hω i
  rw [hsum, ← quadForm_sub_trace_eq_sum_mda (hA_symm n ω) (e n ω)]

/-- **Theorem 4.1 (`thrm:Fnorm`) — Asymptotic Normality of the Infeasible GLS `F`-Test**:
Under the null hypothesis, `q_n / (⌈log₂ n⌉)² → ∞`, deterministic variance lower bound
`ν_{F,n}² ≥ c_* > 0` (from Lemma A.5 / `glsPStar_varlb`), `tr(P*_n) = 0` (from Lemma A.3 /
`glsPStar_trace`), and denominator convergence `D_n →ᵖ 1` (from Lemma A.7 Part 2),
`(q_n¹/² / ν_{F,n}) · (F_n - 1) ⇒ N(0, 1)` unconditionally. -/
theorem theorem_4_1_infeasible_gls_F_asymNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ}
    (qR : ℕ → ℝ)
    (Pstar : (n : ℕ) → Ω → Matrix (Fin n × Fin T) (Fin n × Fin T) ℝ)
    (e : (n : ℕ) → Ω → Fin n → Fin T → ℝ)
    (Fstat Dn νFsq : ℕ → Ω → ℝ)
    (E : ℕ → Set Ω)
    (M : MartingaleDifferenceArray μ)
    (hP_symm : ∀ n ω, (Pstar n ω)ᵀ = Pstar n ω)
    (hP_trace : ∀ n, ∀ ω ∈ E n, (Pstar n ω).trace = 0)
    (hE_meas : ∀ n, MeasurableSet (E n))
    (hν_meas : ∀ n, Measurable (νFsq n))
    (hE_prob : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0))
    (hq_pos : ∀ n, 0 < qR n)
    (hq_growth : Tendsto (fun n => ((Nat.clog 2 n : ℝ) ^ 2) / qR n) atTop (𝓝 0))
    (hq_atTop : Tendsto qR atTop atTop)
    -- Deterministic lower bound from Lemma A.5 (`glsPStar_varlb`): `ν_F² ≥ c_* > 0` on `E_n`.
    (hν_lb : ∃ c_star : ℝ, 0 < c_star ∧ ∀ n, ∀ ω ∈ E n, c_star ≤ νFsq n ω)
    -- Exact algebraic F-statistic identity from Lemma A.3(ii) (`glsFStat_sub_one_eq`) on `E_n`:
    (hF_id : ∀ n, ∀ ω ∈ E n, Dn n ω ≠ 0 →
      Fstat n ω - 1 = (quadForm (Pstar n ω) (stackVec (e n ω)) / qR n) / Dn n ω)
    -- Martingale difference array matching `P*`:
    (hM_eq : ∀ n, ∀ ω ∈ E n,
      ∀ i : Fin n,
        M.ξ n i ω =
          (mdaDiagTerm (Pstar n ω) (e n ω) i + mdaCrossTerm (Pstar n ω) (e n ω) i) /
            (Real.sqrt (qR n) * Real.sqrt (νFsq n ω)))
    (hCondVar_int : ∀ n (c : ℝ), 0 < c →
      IntegrableOn
        (fun ω => ((∑ i : Fin n,
          (μ[fun ω' => (M.ξ n i ω') ^ 2 | M.ℱ n i.castSucc] ω)) - 1) ^ 2)
        (E n ∩ {ω | c ≤ νFsq n ω}) μ)
    (hCondVar_bound : ∃ C₃ : ℝ, ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νFsq n ω}),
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
        (E n ∩ {ω | c ≤ νFsq n ω}) μ)
    (hLind_bound : ∃ (C₇ δ : ℝ), 0 < δ ∧ ∀ (ε : ℝ), 0 < ε → ∀ n (c : ℝ), 0 < c →
      ∫ ω in (E n ∩ {ω | c ≤ νFsq n ω}),
        (∑ i : Fin n,
          (μ[fun ω' => if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
            M.ℱ n i.castSucc] ω)) ∂μ
        ≤ C₇ / (ε ^ δ * (qR n) ^ (δ / 2) * c ^ (1 + δ / 2)))
    -- Denominator convergence `D_n →ᵖ 1` (from Lemma A.7 Part 2):
    (hDn_conv : TendstoInMeasure μ Dn atTop (fun _ => (1 : ℝ)))
    (hDn_meas : ∀ n, AEMeasurable (Dn n) μ)
    (hNum_meas : ∀ n, AEMeasurable
      (fun ω => (quadForm (Pstar n ω) (stackVec (e n ω)) - (Pstar n ω).trace) /
        (Real.sqrt (qR n) * Real.sqrt (νFsq n ω))) μ)
    (hFstat_meas : ∀ n, AEMeasurable
      (fun ω => (Real.sqrt (qR n) / Real.sqrt (νFsq n ω)) * (Fstat n ω - 1)) μ) :
    TendstoInDistribution
      (fun n ω => (Real.sqrt (qR n) / Real.sqrt (νFsq n ω)) * (Fstat n ω - 1))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  -- Deterministic lower bound `νFsq ≥ c_* > 0` on `E_n` immediately implies `νFsq⁻² = O_p(1)`.
  have hν_pos_prob : ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ {ω | νFsq n ω < c} ≤ δ := by
    obtain ⟨c_star, hc_pos, hc_lb⟩ := hν_lb
    intro δ hδ
    refine ⟨c_star, hc_pos, ?_⟩
    have hE_ev := eventually_le_of_tendsto_zero_ennreal hE_prob hδ
    filter_upwards [hE_ev] with n hEn
    refine (measure_mono fun ω hω => ?_).trans hEn
    intro hmem
    exact not_lt_of_ge (hc_lb n ω hmem) hω
  -- Step 1: Apply Lemma A.7 Part 1 to `A_n = P*_n`.
  have hNum : TendstoInDistribution
      (fun n ω => (quadForm (Pstar n ω) (stackVec (e n ω)) - (Pstar n ω).trace) /
        (Real.sqrt (qR n) * Real.sqrt (νFsq n ω)))
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) :=
    quadratic_form_asymNorm qR Pstar e νFsq E M hP_symm hE_meas hν_meas hE_prob
      hq_growth hq_atTop hν_pos_prob hM_eq hCondVar_int hCondVar_bound
      hLind_nonneg hLind_int hLind_bound hNum_meas
  -- Step 2: Apply Slutsky division by `D_n →ᵖ 1`.
  have hRatio : TendstoInDistribution
      (fun n ω => ((quadForm (Pstar n ω) (stackVec (e n ω)) - (Pstar n ω).trace) /
        (Real.sqrt (qR n) * Real.sqrt (νFsq n ω))) / Dn n ω)
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) :=
    tendstoInDistribution_div_one hNum hDn_conv hDn_meas (fun n => (hNum_meas n).div (hDn_meas n))
  -- Step 3: On `E_n ∩ {Dn ≠ 0}` (whose complement has vanishing probability),
  -- the ratio equals `(√q_n / ν_F) * (F_n - 1)` by `hF_id` and `tr(P*) = 0`.
  set E' : ℕ → Set Ω := fun n => E n ∩ {ω | Dn n ω ≠ 0}
  have hE'_prob : Tendsto (fun n => μ (E' n)ᶜ) atTop (𝓝 0) := by
    have hDn_zero : Tendsto (fun n => μ {ω | Dn n ω = 0}) atTop (𝓝 0) := by
      have hdist := (tendstoInMeasure_iff_dist).mp hDn_conv (1 / 2) (by norm_num)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
        (fun _ => zero_le _) (fun n => measure_mono fun ω hω => ?_)
      have h0 : Dn n ω = 0 := hω
      simp [Real.dist_eq, h0]
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hE_prob.add hDn_zero) (fun _ => zero_le _) (fun n => ?_)
    have hsub : (E' n)ᶜ ⊆ (E n)ᶜ ∪ {ω | Dn n ω = 0} := by
      intro ω hω
      by_cases h1 : ω ∈ E n
      · right; by_contra hne; exact hω ⟨h1, hne⟩
      · left; exact h1
    exact (measure_mono hsub).trans (measure_union_le _ _)
  refine tendstoInDistribution_of_agree_on_event hRatio hE'_prob ?_ hFstat_meas
  intro n ω ⟨hωE, hDn_ne⟩
  rw [hF_id n ω hωE hDn_ne, hP_trace n ω hωE, sub_zero]
  set s := Real.sqrt (qR n)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (hq_pos n)).ne'
  have hs_sq : qR n = s * s := (Real.mul_self_sqrt (hq_pos n).le).symm
  rw [hs_sq]
  field_simp [hs_ne, hDn_ne]

end MainTheorems

end FixedEffects
