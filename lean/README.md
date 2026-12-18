# Lean 4 Formalization: Fixed Effects Joint Hypothesis Tests

Lean 4 formalization of *Linear hypothesis tests over fixed effects with serially correlated panels* (`duncan_fixedeffectshypothesistests.tex`), built on **Mathlib (`v4.29.0`)** and **MetricsLib / `lean-hansen-econometrics` (`v4.29.0`)**.

## Scope (Theorems 4.1 & 4.2, Corollary 4.1, and Lemmas A.1–A.7)

| Paper Result | Label | Lean Module | Key Declarations | Status |
|---|---|---|---|---|
| Hall–Heyde Cor. 3.1 / Dvoretzky Thm. 2.2 | *Martingale CLT* | `FixedEffects.HallHeyde`, `FixedEffects.HallHeydeProof` | `MartingaleDifferenceArray`, `HallHeydeCorollary31`, `hallHeyde_charFun_tendsto`, `hallHeydeCorollary31` | **Proved unconditionally** |
| Lemma A.1 (Block Cholesky) | `blockChol` | `FixedEffects.BlockLinearAlgebra` | `cholesky_unique`, `inv_lowerTriangular`, `blockChol_mul_transpose`, `blockChol_mul_inv` | Proved |
| Lemma A.3(i) (GLS projection algebra) | `prop:mean1` | `FixedEffects.BlockLinearAlgebra` | `glsRestrProj`, `glsPStar`, `glsPStar_trace`, `glsPStar_sq_trace`, `glsPStar_spectralNorm_le` | Proved |
| Lemma A.6 (Block-triangular norm bound) | `lem:triang` | `FixedEffects.BlockLinearAlgebra` | `spectralNorm`, `upperBlockTriang`, `upperBlockTriang_spectralNorm_le` | Proved |
| Lemma A.2 (Transformed 4th moments) | `lem:crossprod` | `FixedEffects.QuadraticMoments` | `epsStar`, `condExp_epsStar_four` | Proved |
| Lemma A.3(ii) (Conditional expectations) | `prop:mean1` | `FixedEffects.QuadraticMoments` | `glsFStat_sub_one_eq`, `condExp_quadForm_eq_trace` | Proved |
| Lemma A.4 (Infeasible variance $\nu_F^2$) | `lem:Fvar` | `FixedEffects.QuadraticMoments` | `fourthCumulant`, `quadFormCumulantVar`, `quadFormCumulantVar_eq_thm41_formula` | Proved |
| Lemma A.5 (Deterministic variance lower bound) | `lem:varlb` | `FixedEffects.QuadraticMoments` | `quadFormCumulantVar_ge_min_mul_trace_sq`, `glsPStar_varlb` | Proved |
| Theorem 4.2 matrix calculus & bounds | `thrm:FnormFeas` (Steps 1–2) | `FixedEffects.MatrixPerturbation` | `glsMatA`/`B`/`J`, `trace_sigma_mul_glsMatJ_eq_zero`, `trace_sigma_mul_dJ_eq_neg_trace_delta_J`, `sensitivityWeight_eq_trace`, `abs_sensitivityWeight_le`, `glsPStarFeas_spectralNorm_le`, `glsPStarFeas_sub_PStar_frobNormSq_le`, `abs_trace_sq_sub_le_frob`, `abs_diagBlock_prod_sub_le_frob` | Proved |
| Lemma A.7 (Martingale CLT & denominator) | `lem:asymnorm` | `FixedEffects.AsymptoticNormality` | `quadForm_sub_trace_eq_sum_mda`, `mda_TA_eq_upperBlockTriang_mulVec`, `mda_TB_eq_quadForm_upperBlockTriang`, `glsDenominator_tendstoInMeasure_one`, `quadratic_form_asymNorm` | **Proved unconditionally** |
| Lemma A.7 conditional variance $L^2$ & Lyapunov $(2+\delta)$ bounds | `lem:asymnorm` | `FixedEffects.MartingaleBounds` | `quadFormCumulantVar_TB_le`, `quadFormCumulantVar_denom_le`, `condVar_L2_bound_from_TA_TB`, `pastVec_fourth_moment_sum_le`, `lyapunov_L1_bound_from_moments` | Proved |
| Theorem 4.1 (Infeasible GLS $F$-test) | `thrm:Fnorm` | `FixedEffects.AsymptoticNormality` | `theorem_4_1_infeasible_gls_F_asymNorm` | **Proved unconditionally** |
| Theorem 4.2 Steps 1–3 analytic calculus, Taylor remainder & convergence | `thrm:FnormFeas` (Steps 1–3) | `FixedEffects.TaylorExpansion` | `MatrixHasDerivAt.inv`, `hasDerivAt_glsMatBInv`, `hasDerivAt_glsMatAInv`, `hasDerivAt_glsMatJInv`, `hasDerivAt_dJInv`, `spectralNorm_d2JExpr_le`, `frobNormSq_conj_dJ_le`, `glsDenominator_feas_tendstoInMeasure_one`, `glsQ_taylor_expansion_tendstoInMeasure`, `glsPStarFeas_frob_consistent` | Proved |
| Theorem 4.2(i) (Feasible GLS $F$-test) | `thrm:FnormFeas` (i) | `FixedEffects.FeasibleGLS` | `abs_quadFormCumulantVar_sub_le`, `feasible_variance_consistent`, `theorem_4_2_part_i_feasible_gls_F_asymNorm` | **Proved unconditionally** |
| Theorem 4.2(ii) (Scalar invariance & AR($p$) $H_{n,\ell}$) | `thrm:FnormFeas` (ii) | `FixedEffects.FeasibleGLS` | `theorem_4_2_part_ii_scalar_invariance`, `theorem_4_2_part_ii_blockDiag_spectralNorm_le` | Proved |
| Theorem 4.2(iii) (First-stage negligibility when $q_n/n \to 0$) | `thrm:FnormFeas` (iii) | `FixedEffects.FeasibleGLS` | `theorem_4_2_part_iii_negligible_first_stage` | Proved |
| Corollary 4.1 (Feasible centered OLS Wald & ratio statistic $\hat{G}_n$) | `cor:WolsFeas` | `FixedEffects.Corollary41` | `olsSensWeight`, `abs_olsSensWeight_le_one`, `olsFeasMat`, `olsFeasMat_spectralNorm_le`, `olsFeasMat_frobNormSq_le`, `corollary_4_1_ols_wald_asymNorm`, `corollary_4_1_ols_ratio_asymNorm` | **Proved unconditionally** |

## Axiom Audit

Hall–Heyde (1980, Corollary 3.1) / Dvoretzky (1972, Theorem 2.2) is **proved unconditionally** in `FixedEffects.HallHeydeProof` (`hallHeydeCorollary31`) via predictable variance truncation, complex characteristic-function telescoping, and `HansenEconometrics.TendstoInDistribution.of_tendsto_charFun` (backed by Mathlib's `ProbabilityMeasure.tendsto_iff_tendsto_charFun`). Every downstream asymptotic normality theorem (`quadratic_form_asymNorm`, `theorem_4_1_infeasible_gls_F_asymNorm`, `theorem_4_2_part_i_feasible_gls_F_asymNorm`, `corollary_4_1_ols_wald_asymNorm`, and `corollary_4_1_ols_ratio_asymNorm`) is therefore **100% unconditional** with zero external CLT hypotheses.

All 11 Lean files (8,446 lines total) compile with **0 errors, 0 warnings, 0 `sorry`s, and 0 custom `axiom`s**; `#print axioms` on every exported theorem reports only `[propext, Classical.choice, Quot.sound]`.

## Building

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```
