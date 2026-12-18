import FixedEffects.HallHeyde
import FixedEffects.HallHeydeProof
import FixedEffects.BlockLinearAlgebra
import FixedEffects.QuadraticMoments
import FixedEffects.MatrixPerturbation
import FixedEffects.AsymptoticNormality
import FixedEffects.FeasibleGLS
import FixedEffects.MartingaleBounds
import FixedEffects.TaylorExpansion
import FixedEffects.Corollary41

/-!
# Formalization of "Linear hypothesis tests over fixed effects with serially correlated panels"

Root library module for the Lean 4 formalization of Kevin D. Duncan's fixed-effects joint
hypothesis testing theory, covering:
- **Hall–Heyde (1980, Corollary 3.1) / Dvoretzky (1972, Theorem 2.2)** proved unconditionally
  via predictable variance truncation, complex characteristic-function telescoping, and Lévy's
  continuity theorem (`FixedEffects.HallHeyde`, `FixedEffects.HallHeydeProof`),
- **Lemmas A.1–A.7** (including the conditional variance L² and Lyapunov (2+δ) bounds of
  Lemma A.7 in `FixedEffects.MartingaleBounds`),
- **Theorem 4.1 (`thrm:Fnorm`)**: Infeasible GLS `F`-test (`FixedEffects.AsymptoticNormality`),
- **Theorem 4.2 (`thrm:FnormFeas`)**: Feasible GLS `F`-test, analytic matrix calculus,
  1D Lagrange Taylor remainder, and plug-in variance consistency under the weakened
  `‖Ĥ_{n,ℓ} - H_{n,ℓ}‖₂ = o_p(1)` condition (`FixedEffects.MatrixPerturbation`,
  `FixedEffects.TaylorExpansion`, `FixedEffects.FeasibleGLS`),
- **Corollary 4.1 (`cor:WolsFeas`)**: Feasible centered OLS Wald test and ratio statistic
  `Ĝ_n` (`FixedEffects.Corollary41`).

All theorems are proved unconditionally with zero `sorry`s, zero custom `axiom`s, and zero
external CLT hypotheses.
-/
