import HansenEconometrics.AsymptoticUtils
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ConditionalExpectation

/-!
# Explicit Hypothesis: Martingale Difference Array CLT (Hall–Heyde Cor. 3.1)

This module states the scalar martingale difference array Central Limit Theorem
(Dvoretzky 1972, Theorem 2.2; Hall and Heyde 1980, Corollary 3.1) as an explicit,
clearly marked `Prop`-valued hypothesis (`HallHeydeCorollary31`), rather than an
unchecked global `axiom` or `sorry`.

Every asymptotic normality theorem in this formalization (`lem:asymnorm`,
`thrm:Fnorm`, `thrm:FnormFeas`, `cor:WolsFeas`) takes an explicit hypothesis
`hHH : HallHeydeCorollary31 μ` so that:
1. `#print axioms` stays completely free of custom axioms;
2. The exact boundary between the paper's verified proofs and the external textbook
   martingale CLT is machine-checked and transparent;
3. Discharging `HallHeydeCorollary31` later (e.g., via Dvoretzky's characteristic-function
   proof on top of `MetricsLib`'s Lévy continuity theorem
   `TendstoInDistribution.of_tendsto_charFun`) immediately eliminates the hypothesis
   without changing any downstream proofs.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace FixedEffects

/-- A triangular array `{ξ_{n,i}, ℱ_{n,i}}` of square-integrable scalar martingale differences
on a probability space `(Ω, m₀, μ)`. Note that no nesting of `ℱ_{n,i}` across `n` is assumed,
matching Dvoretzky (1972, Theorem 2.2) and Hall–Heyde (1980, Corollary 3.1) when the limiting
conditional variance is a constant. -/
structure MartingaleDifferenceArray {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Row-wise filtration `ℱ_{n,0} ≤ ℱ_{n,1} ≤ ⋯ ≤ ℱ_{n,n} ≤ m₀`. -/
  ℱ : (n : ℕ) → Fin (n + 1) → MeasurableSpace Ω
  /-- Each sub-σ-algebra is contained in the ambient σ-algebra `m₀`. -/
  le_ambient : ∀ n k, ℱ n k ≤ m₀
  /-- Monotonicity of the filtration within each row `n`. -/
  mono : ∀ n, Monotone (ℱ n)
  /-- The martingale difference terms `ξ_{n,i}` for `i ∈ Fin n` (`1, …, n` in the paper). -/
  ξ : (n : ℕ) → Fin n → Ω → ℝ
  /-- Each `ξ_{n,i}` is `ℱ_{n,i+1}`-strongly measurable (adapted). -/
  adapted : ∀ n (i : Fin n), StronglyMeasurable[ℱ n i.succ] (ξ n i)
  /-- Each `ξ_{n,i}` is square-integrable (`L²(μ)`). -/
  memLp_two : ∀ n (i : Fin n), MemLp (ξ n i) 2 μ
  /-- Martingale difference property: `E[ξ_{n,i} | ℱ_{n,i}] = 0` a.s. -/
  condExp_zero : ∀ n (i : Fin n), μ[ξ n i | ℱ n i.castSucc] =ᵐ[μ] 0

/-- **Explicit External Hypothesis — Hall–Heyde (1980, Cor. 3.1) / Dvoretzky (1972, Thm. 2.2)**:

If `{ξ_{n,i}, ℱ_{n,i}}` is a square-integrable scalar martingale difference array satisfying:
- **(a)** Conditional variance convergence:
  `∑ᵢ E[ξ_{n,i}² | ℱ_{n,i-1}] →ᵖ 1`, and
- **(b)** Conditional Lindeberg condition:
  `∀ ε > 0, ∑ᵢ E[ξ_{n,i}² · 1_{|ξ_{n,i}| > ε} | ℱ_{n,i-1}] →ᵖ 0`,

then the row sums converge in distribution to a standard normal law `N(0, 1)`:
`∑ᵢ ξ_{n,i} ⇒ N(0, 1)`. -/
def HallHeydeCorollary31 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Prop :=
  ∀ (M : MartingaleDifferenceArray μ),
    TendstoInMeasure μ
      (fun n ω => ∑ i : Fin n,
        (μ[fun ω' => (M.ξ n i ω') ^ 2 | M.ℱ n i.castSucc] ω))
      atTop (fun _ => (1 : ℝ)) →
    (∀ ε : ℝ, 0 < ε →
      TendstoInMeasure μ
        (fun n ω => ∑ i : Fin n,
          (μ[fun ω' =>
              if ε < |M.ξ n i ω'| then (M.ξ n i ω') ^ 2 else 0 |
            M.ℱ n i.castSucc] ω))
        atTop (fun _ => (0 : ℝ))) →
    TendstoInDistribution
      (fun n ω => ∑ i : Fin n, M.ξ n i ω)
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1)

end FixedEffects
