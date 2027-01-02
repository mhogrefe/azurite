# DLMF formalization ledger

Discrepancies with the DLMF found along the way are collected in `docs/dlmf_errata.md`.

A walk through the NIST Digital Library of Mathematical Functions (<https://dlmf.nist.gov>),
one Lean theorem per equation, in `Azurite/Texts/DLMF/ChapterC/SectionS.lean` with the theorem
`dlmf_C_S_N` for equation C.S.N (suffixes for the several equalities of one equation).  Each
theorem is either a thin restatement of a Mathlib lemma, named in its docstring and here, or a
proof of its own.  Statements follow the DLMF text (variables, hypotheses, ranges); where the
DLMF leaves a type implicit (for example the ring of the binomial theorem) the theorem is stated
at the natural generality.

## Chapter 1: Algebraic and Analytic Methods

### §1.2 Elementary Algebra (`Azurite/Texts/DLMF/Chapter1/Section2.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.2.1 | `dlmf_1_2_1` (in `ℕ`, exact division), `dlmf_1_2_1_cast` (in `ℂ`), `dlmf_1_2_1_symm` | `Nat.choose_eq_factorial_div_factorial`, `Nat.cast_choose`, `Nat.choose_symm` |
| 1.2.2 | `dlmf_1_2_2` (any commutative semiring) | `add_pow` |
| 1.2.3 | `dlmf_1_2_3` | `Nat.sum_range_choose` |
| 1.2.4 | `dlmf_1_2_4` (`n ≥ 1`) | `Int.alternating_sum_range_choose_of_ne` |
| 1.2.5 | `dlmf_1_2_5` (`n ≥ 1`; the sum over even `k ≤ n`) | proven from 1.2.3 and 1.2.4 |
| 1.2.6 | `dlmf_1_2_6` (falling product), `dlmf_1_2_6_asc` (`(−1)^k (−z)_k / k!`), `dlmf_1_2_6_neg` (`(−1)^k C(k − z − 1, k)`), for `z : ℂ` with `Ring.choose` | `Ring.descPochhammer_eq_factorial_smul_choose`, `descPochhammer_eval_eq_prod_range`, `ascPochhammer_eval_neg_eq_descPochhammer`; helper `descPochhammer_smeval_eq_prod` |
| 1.2.7 | `dlmf_1_2_7` (with `k + 1`) | `Ring.choose_succ_succ` |
| 1.2.8 | `dlmf_1_2_8` | proven (induction with 1.2.7) |
| 1.2.9 | `dlmf_1_2_9` | proven (induction with 1.2.7) |
| 1.2.10 | `dlmf_1_2_10_two_mul` (any commutative ring, `2 ∑ = 2na + n(n−1)d`), `dlmf_1_2_10` and `dlmf_1_2_10_last` (`n a + n(n−1)d/2 = n(a + ℓ)/2`, field of characteristic zero) | proven (induction) |
| 1.2.11 | `dlmf_1_2_11` (`x ≠ 1`, division ring) | `geom_sum_eq` |
| 1.2.12 | `dlmf_1_2_12` (existence of the `Aⱼ`; `α : Fin n → K` injective, `deg f < n`, `x` not a pole, any field `K`) | proven: `partialFractions_poly` (the polynomial identity `f = ∑ Aⱼ ∏_{k≠j} (X − αₖ)` by `eq_zero_of_natDegree_lt_card_of_eval_eq_zero`) |
| 1.2.13 | `dlmf_1_2_13` (`Aⱼ = f(αⱼ) / ∏_{k≠j} (αⱼ − αₖ)`) | proven (same) |
| 1.2.14 | `dlmf_1_2_14` (existence of the `Bⱼ`, field of characteristic zero) | proven |
| 1.2.15 | `dlmf_1_2_15` (`Bⱼ = f^{(n−j)}(α) / (n − j)!`, indexed `j = i + 1`) | `sum_taylor_eq`, `taylor_coeff`, `factorial_smul_hasseDeriv` (helper `eval_iterate_derivative_eq_factorial_mul`) |
| 1.2.16 | `dlmf_1_2_16` (polynomials `fⱼ`, `deg fⱼ < mⱼ`, for positive `mⱼ` and `deg f < ∑ mⱼ`) | `eq_quo_mul_prod_add_sum_rem_mul_prod` (`pairwise_coprime_X_sub_C`; the quotient vanishes by a `natDegree` count) |
| 1.2.17 | `arithMean`, `dlmf_1_2_17` | definition |
| 1.2.18 | `geomMean` (`(∏ aⱼ)^(1/n)`, `Real.rpow`), `dlmf_1_2_18` | definition |
| 1.2.19 | `harmMean`, `dlmf_1_2_19` (`1/H = (1/n) ∑ 1/aⱼ`) | definition |
| 1.2.20 | `IsWeights p` (`pⱼ > 0`, `∑ pⱼ = 1`), `dlmf_1_2_20`; `isWeights_const` for `pⱼ = 1/n` | definition |
| 1.2.21 | `weightedMean p a r`, `dlmf_1_2_21` (`r ≠ 0`, outside the case of 1.2.22) | definition |
| 1.2.22 | `dlmf_1_2_22` (`M(r) = 0` for `r < 0` and `∏ aⱼ = 0`, built into the definition) | definition |
| 1.2.23 | `dlmf_1_2_23` (`M(r) → max` as `r → ∞`; `n ≥ 1`, `aⱼ ≥ 0`, weights) | proven (squeeze `pⱼ₀^(1/r) max ≤ M(r) ≤ max`, `Real.continuousAt_const_rpow`) |
| 1.2.24 | `dlmf_1_2_24` (`M(r) → min` as `r → −∞`) | proven (1.2.22 when some `aⱼ = 0`; else `M(r) = 1/M'(−r)` for the reciprocals and 1.2.23; `sup'_inv_eq_inv_inf'`) |
| 1.2.25 | `dlmf_1_2_25_arith` (`M(1) = A`), `dlmf_1_2_25_harm` (`M(−1) = H`, `aⱼ > 0`), for `pⱼ = 1/n` | proven |
| 1.2.26 | `dlmf_1_2_26` (`M(r) → G` as `r → 0` in `𝓝[≠] 0`, `pⱼ = 1/n`, `aⱼ > 0`) | proven (`log M(r) = log S(r)/r`, `S(0) = 1`, `HasDerivAt.log`, `hasDerivAt_iff_tendsto_slope_zero`) |
| 1.2.27 | `dlmf_1_2_27` (`Matrix (Fin m) (Fin n) ℂ`, `Matrix.of`) | `Matrix.of_apply` |
| 1.2.28 | `dlmf_1_2_28` (`Aᵀ i j = A j i`) | `Matrix.transpose_apply` |
| 1.2.29 | `dlmf_1_2_29` (entrywise conjugate as `A.map (starRingEnd ℂ)`) | `Matrix.map_apply` |
| 1.2.30 | `dlmf_1_2_30` (`Aᴴ`, `conjTranspose`) | `Matrix.conjTranspose_apply` |
| 1.2.31 | `dlmf_1_2_31` (`(α • A) i j = α aᵢⱼ = aᵢⱼ α`) | `Matrix.smul_apply` |
| 1.2.32 | `dlmf_1_2_32` | `add_comm`, `Matrix.add_apply` |
| 1.2.33 | `dlmf_1_2_33` | `add_assoc`, `Matrix.add_apply` |
| 1.2.34 | `dlmf_1_2_34` (`m × n` times `n × p`) | `Matrix.mul_apply` |
| 1.2.35 | `dlmf_1_2_35` | `Matrix.mul_assoc` |
| 1.2.36 | `dlmf_1_2_36` | `Matrix.mul_add` |
| 1.2.37 | `dlmf_1_2_37` | `Matrix.transpose_mul` |
| 1.2.38 | `dlmf_1_2_38` (column vector `replicateCol (Fin 1) v`) | `Matrix.replicateCol_apply` |
| 1.2.39 | `dlmf_1_2_39` (row vector) | `Matrix.transpose_replicateCol`, `replicateRow_apply` |
| 1.2.40 | `scalarProduct u v = ∑ uᵢ v̅ᵢ`, `dlmf_1_2_40` (`= vᴴ u`); bridge `scalarProduct_eq_inner` (`= inner ℂ (toE v) (toE u)`) | `EuclideanSpace.inner_eq_star_dotProduct` |
| 1.2.41 | `dlmf_1_2_41` | proven |
| 1.2.42 | `dlmf_1_2_42` | proven |
| 1.2.43 | `dlmf_1_2_43` | `inner_self_eq_zero` |
| 1.2.44 | `Orthogonal`, `dlmf_1_2_44` | definition |
| 1.2.45 | `lpNorm p v`, `dlmf_1_2_45` | definition |
| 1.2.46 | `dlmf_1_2_46` (`‖v‖₂ = √⟨v, v⟩`, `⟨v, v⟩ = ∑ \|vᵢ\|²`); bridge `lpNorm_two_eq_norm` | `EuclideanSpace.norm_eq`, `Complex.mul_conj` |
| 1.2.47 | `dlmf_1_2_47` | proven |
| 1.2.48 | `linfNorm`, `dlmf_1_2_48` (`n ≥ 1`) | definition |
| 1.2.49 | `dlmf_1_2_49` (`p > 1`) | `Real.holderConjugate_iff` |
| 1.2.50 | `dlmf_1_2_50` (Hölder) | `Real.inner_le_Lp_mul_Lq_of_nonneg` |
| 1.2.51 | `dlmf_1_2_51` (Cauchy–Schwarz, Hölder at `2, 2`), `dlmf_1_2_51_eq` (equality iff `v = c • u`, both nonzero) | `Real.HolderConjugate.two_two`, `norm_inner_eq_norm_iff` |
| 1.2.52 | `dlmf_1_2_52` (triangle inequality, `ℓ²`) | `norm_add_le` |
| 1.2.53 | `dlmf_1_2_53` (identity `I = [δᵢⱼ]`) | `Matrix.one_apply` |
| 1.2.54 | `dlmf_1_2_54` (diagonal: `aᵢⱼ = 0` for `i ≠ j`) | `Matrix.IsDiag` |
| 1.2.55 | `dlmf_1_2_55` (real symmetric: `aⱼᵢ = aᵢⱼ`) | `Matrix.IsSymm.ext_iff` |
| 1.2.56 | `dlmf_1_2_56` (Hermitian: `aⱼᵢ = conj aᵢⱼ`) | `Matrix.IsHermitian.ext_iff` |
| 1.2.57 | `IsTridiagonal`, `dlmf_1_2_57` (`aᵢⱼ = 0` for `|i − j| > 1`) | — |
| 1.2.58 | `dlmf_1_2_58` (`|A| = det A` in index form, orders 1–3) | `Matrix.det`, `det_fin_one_of`, `det_fin_two_of`, `det_fin_three` |
| 1.2.59 | `dlmf_1_2_59` (Leibniz formula `∑_σ sign σ ∏ a_{i,σ(i)}`) | `Matrix.det_apply'`, `det_transpose` |
| 1.2.60 | `dlmf_1_2_60` (`A A⁻¹ = A⁻¹ A = I` for `det A ≠ 0`), `dlmf_1_2_60_unique` (`AB = I` or `BA = I` ⇒ `B = A⁻¹`), `dlmf_1_2_60_cancel` (`AB = AC` ⇒ `B = C`), `dlmf_1_2_60_singular` (fails for `det A = 0`) | `Matrix.mul_nonsing_inv`, `nonsing_inv_mul`, `inv_eq_right_inv`, `inv_eq_left_inv`, `nonsing_inv_mul_cancel_left` |
| 1.2.61 | `dlmf_1_2_61`, `dlmf_1_2_61_unique` (`A b = c ↔ b = A⁻¹ c`, unique solution), `dlmf_1_2_61_singular` (`det A = 0`: no solution or infinitely many), `dlmf_1_2_61_particular` (particular solution plus solutions of `A b = 0`) | `Matrix.mulVec_mulVec`, `one_mulVec`, `exists_mulVec_eq_zero_iff` |
| 1.2.62 | `dlmf_1_2_62` (`tr A = ∑ aᵢᵢ`) | `Matrix.trace` |
| 1.2.63 | `dlmf_1_2_63` (`tr(αA) = α tr A`) | `Matrix.trace_smul` |
| 1.2.64 | `dlmf_1_2_64` (`tr(A + B) = tr A + tr B`) | `Matrix.trace_add` |
| 1.2.65 | `dlmf_1_2_65` (`tr(AB) = tr(BA)`) | `Matrix.trace_mul_comm` |
| 1.2.66 | `dlmf_1_2_66` (`[A, B] = −[B, A] = AB − BA`) | `Ring.lie_def` |
| 1.2.67 | `dlmf_1_2_67` (`‖A‖ = max_{x ≠ 0} ‖Ax‖/‖x‖ = max_{‖x‖ = 1} ‖Ax‖`, `ℓ²`, as `IsGreatest`; helpers `toCLM`, `lpNorm_mulVec_le`, `exists_lpNorm_eq_one_norm_mulVec_eq`) | `Matrix.l2_opNorm_def` (scoped `Matrix.Norms.L2Operator`), `ContinuousLinearMap.le_opNorm`, `opNorm_le_bound`, `isCompact_sphere`, `IsCompact.exists_isMaxOn`, `norm_smul_inv_norm` |
| 1.2.68 | `dlmf_1_2_68` (`‖AB‖ ≤ ‖A‖ ‖B‖`) | `Matrix.l2_opNorm_mul` |
| 1.2.69 | `dlmf_1_2_69` (`‖A + B‖ ≤ ‖A‖ + ‖B‖`) | `norm_add_le` |
| 1.2.70 | `dlmf_1_2_70` (eigenpair: `a ≠ 0`, `A a = λ a`), `dlmf_1_2_70_real` (remark: real `!![0, −1; 1, 0]` has no real eigenvalue, complex eigenpair `(i, (1, −i))`) | `Module.End.HasEigenvector (toLin' A)`, `hasEigenvector_iff`, `mem_eigenspace_iff`; `Matrix.charpoly_fin_two` |
| 1.2.71 | `dlmf_1_2_71` (eigenvalues are the roots of `det(A − λI) = 0`), `dlmf_1_2_71_charpoly` (roots of the characteristic polynomial) | `Matrix.exists_mulVec_eq_zero_iff`; `Module.End.hasEigenvalue_iff_isRoot_charpoly`, `Matrix.charpoly_toLin'` |
| 1.2.72 | `dlmf_1_2_72` (`(A − λI) a = 0`), helper `mulVec_eq_smul_iff` | `Matrix.sub_mulVec`, `smul_mulVec`, `one_mulVec` |
| 1.2.73 | `dlmf_1_2_73_linearIndependent` (prose definition), `IsNonDefective`, `dlmf_1_2_73` (non-defective ⇔ `Λ = S⁻¹ A S` with `S` invertible, `Λ` diagonal), `dlmf_1_2_73_columns` (columns of `S` are eigenvectors for the diagonal entries), `dlmf_1_2_73_multiplicity` (number of equal diagonal entries = root multiplicity in the characteristic polynomial), `dlmf_1_2_73_sum_multiplicity` (multiplicities sum to `n`, every `A`) | `Fintype.linearIndependent_iff`, `Matrix.linearIndependent_cols_iff_isUnit`, `IsDiag.diagonal_diag`, `charpoly_units_conj'`, `charpoly_diagonal`, `Polynomial.roots_multiset_prod_X_sub_C`, `count_roots`, `Splits.natDegree_eq_card_roots`, `charpoly_natDegree_eq_dim` |
| 1.2.74 | `dlmf_1_2_74` (`det A = det(S S⁻¹ A) = det(S⁻¹ A S) = ∏ λᵢ`), `dlmf_1_2_74_roots` (remark: product of the eigenvalues with multiplicity, every `A`) | `Matrix.det_mul`, `det_diagonal`; `Matrix.det_eq_prod_roots_charpoly` |
| 1.2.75 | `dlmf_1_2_75` (`tr A = tr(S S⁻¹ A) = tr(S⁻¹ A S) = ∑ λᵢ`), `dlmf_1_2_75_roots` (remark: sum of the eigenvalues with multiplicity, every `A`) | `Matrix.trace_mul_comm`, `trace_diagonal`; `Matrix.trace_eq_sum_roots_charpoly` |
| 1.2.76 | `dlmf_1_2_76` (`exp A = ∑ Aⁿ/n!` as a `HasSum`, in norm), `dlmf_1_2_76_apply` (entrywise) | `NormedSpace.exp_series_hasSum_exp'` (scoped `Matrix.Norms.L2Operator`), `Pi.hasSum` |
| 1.2.77 | `etr`, `dlmf_1_2_77` (`det(exp A) = exp(tr A) = etr(A)` for non-defective `A`, via the diagonalization), `dlmf_1_2_77_general` (the remark: for every square matrix (Hall 2015, Thm 2.12), a Mathlib TODO; proven by Jacobi's formula: `detCML` (det as a continuous multilinear map of the rows), `hasDerivAt_det_of_hasDerivAt` (`d/dt det M = tr(A) det M` when `M' = A M`), `hasDerivAt_exp_smul_pi` (`d/dt exp(tA) = A exp(tA)` entrywise), `hasDerivAt_det_exp_smul`; then `det(exp(tA)) exp(−t tr A)` is constant) | `Matrix.exp_conj`, `exp_diagonal`, `det_conj`, `trace_mul_cycle`, `Pi.coe_exp`, `Complex.exp_eq_exp_ℂ`, `Complex.exp_sum`; `ContinuousMultilinearMap.hasFDerivAt`, `linearDeriv_apply`, `Matrix.det_updateRow_sum`, `hasDerivAt_exp_smul_const'`, `hasDerivAt_pi`, `is_const_of_deriv_eq_zero` |

Conventions: the partial-fraction identities (§1.2(iii)) are stated between elements of a field `K` (the DLMF has complex constants) at points `x` different from the poles, with `Polynomial.eval` for `f(x)`, `Fin n`-indexed poles and `Finset.univ` sums/products; `Fⱼ^{(k)}` is `derivative^[k]`.  Vectors (§1.2(v)) are `Fin n → ℂ`; the DLMF scalar product is linear in the first argument, the opposite of Mathlib's `inner`, hence `scalarProduct u v = inner ℂ (toE v) (toE u)`.  Matrices (§1.2(v)) are `Matrix (Fin m) (Fin n) ℂ` with `Aᵀ`, `Aᴴ` (`Matrix.conjTranspose`) and the entrywise conjugate `A.map (starRingEnd ℂ)`.  The means (§1.2(iv)) are real-valued functions of `a : Fin n → ℝ` (`n ≥ 1` as `[NeZero n]` where a maximum, minimum or `1/n` is involved); the limit `r → 0` of 1.2.26 is along `𝓝[≠] 0` since `M(0)` is undefined.  The generalized binomial coefficient `C(z, k)` of the DLMF is Mathlib's
`Ring.choose z k` (`BinomialRing`), which agrees with `Nat.choose` on the natural numbers
(`Ring.choose_natCast`); the rising factorial `(z)_k` is `(ascPochhammer ℂ k).eval z`.

### §1.3 Determinants, Linear Operators, and Spectral Expansions (`Azurite/Texts/DLMF/Chapter1/Section3.lean`)

Prose statements (no equation number) are named `dlmf_1_3_i_<topic>` after their subsection.

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.3.1 | `dlmf_1_3_1` (`2 × 2`) | `Matrix.det_fin_two` |
| 1.3.2 | `dlmf_1_3_2` (`3 × 3`: first-row expansion in `2 × 2` minors, and the full expansion) | `Matrix.det_fin_three`, `det_fin_two_of` |
| 1.3.3 | `minor` (delete row `j`, column `k`: `submatrix` along `Fin.succAbove`), `cofactor`, `dlmf_1_3_3`, `dlmf_1_3_3_adjugate` (`adjugate A k j = cofactor A j k`) | `Matrix.adjugate_fin_succ_eq_det_submatrix` |
| 1.3.4 | `dlmf_1_3_4` (expansion by the `j`-th row) | `Matrix.det_succ_row` |
| §1.3(i) prose | `dlmf_1_3_i_swap_rows`, `dlmf_1_3_i_swap_cols` (interchange changes sign), `dlmf_1_3_i_row_eq`, `dlmf_1_3_i_col_eq` (identical rows/columns give `0`), `dlmf_1_3_i_smul_row`, `dlmf_1_3_i_smul_col` (factor `μ`), `dlmf_1_3_i_add_smul_row`, `dlmf_1_3_i_add_smul_col` (adding `μ` times another row/column) | `Matrix.det_permute`, `det_permute'`, `Equiv.Perm.sign_swap`, `det_zero_of_row_eq`, `det_zero_of_column_eq`, `det_updateRow_smul`, `det_updateCol_smul`, `det_updateRow_add_smul_self`, `det_updateCol_add_smul_self` |
| 1.3.5 | `dlmf_1_3_5` | `Matrix.det_transpose` |
| 1.3.6 | `dlmf_1_3_6` (`det A⁻¹ = 1 / det A`, every `A` with Mathlib's inverse) | `Matrix.det_nonsing_inv`, `Ring.inverse_eq_inv'` |
| 1.3.7 | `dlmf_1_3_7` | `Matrix.det_mul` |
| §1.3(i) prose | `dlmf_1_3_i_isUpperTriangular`, `dlmf_1_3_i_isLowerTriangular` (definitions), `dlmf_1_3_i_det_upperTriangular`, `dlmf_1_3_i_det_lowerTriangular`, `dlmf_1_3_i_det_diagonal` (`det A = ∏ aᵢᵢ`) | `Matrix.IsUpperTriangular`, `IsLowerTriangular`, `det_of_isUpperTriangular`, `det_of_isLowerTriangular`, `IsDiag.diagonal_diag`, `det_diagonal` |
| 1.3.8 | `dlmf_1_3_8` (Hadamard, `n = 2`, real entries) | — (Lagrange's identity, `nlinarith`) |
| 1.3.9 | `dlmf_1_3_9` (Hadamard's inequality `det A² ≤ ∏ⱼ ∑ₖ aⱼₖ²`, real entries; helpers `rowE`, `det_eq_basisFun_det`, `exists_det_eq_prod_inner` (`det A = ± ∏ ⟪eᵢ, aᵢ⟫` for the Gram–Schmidt orthonormal basis), `inner_sq_le_sum_sq`, `det_sq_eq_prod_inner_sq`) | `InnerProductSpace.gramSchmidtOrthonormalBasis_det`, `gramSchmidtOrthonormalBasis_inv_triangular`, `OrthonormalBasis.det_to_matrix_orthonormalBasis_real`, `Module.Basis.toMatrix_mul_toMatrix`, `abs_real_inner_le_norm`, `Finset.prod_le_prod₀` |
| 1.3.10 | `dlmf_1_3_10` (equality iff `∑ₗ aⱼₗ aₖₗ = 0` for all `j ≠ k`, or some `∑ₖ aⱼₖ² = 0`) | `norm_inner_eq_norm_iff`, `Finset.mul_prod_erase`, `Matrix.det_eq_zero_of_row_eq_zero` |
| 1.3.11 | `dlmf_1_3_11` (`det [fₖ(xⱼ)]` changes sign under `xᵢ ↔ xᵢ'`) | `dlmf_1_3_i_swap_rows` |
| 1.3.12 | `dlmf_1_3_12` (`det [f(xⱼ, yₖ)]` alternating in `x` and in `y`) | `dlmf_1_3_i_swap_rows`, `dlmf_1_3_i_swap_cols` |
| 1.3.13 | `dlmf_1_3_13` (Vandermonde `det [xⱼ^(k−1)] = ∏_{j<k} (xₖ − xⱼ)`) | `Matrix.det_vandermonde` |
| 1.3.14 | `dlmf_1_3_14` (Cauchy `det [1/(aⱼ − bₖ)] = (−1)^(n(n−1)/2) ∏_{j<k} (aₖ − aⱼ)(bₖ − bⱼ) / ∏_{j,k} (aⱼ − bₖ)` for `aⱼ ≠ bₖ`; `cauchyMatrix`, `det_cauchyMatrix_succ` (peel the first row and column by row/column operations and `det_succ_column_zero`), `det_cauchyMatrix_mul` (induction)) | `Matrix.det_eq_of_forall_row_eq_smul_add_const` (+ column version `det_eq_of_forall_col_eq_smul_add_const`), `det_succ_column_zero`, `Fin.prod_Ioi_zero`, `Fin.prod_Ioi_succ`, `Nat.triangle_succ` |
| 1.3.15 | `dlmf_1_3_15` (circulant `= ∏ₖ (a₁ + a₂ωₖ + ⋯ + aₙωₖ^(n−1))`, `ωₖ = exp(2πik/n)`; `circ` (entry `(j, k) = a (k − j)`), `circ_mul_eq` (`C F = F diag(λ)`, columns of `F` the eigenvectors `(ωₖ^i)ᵢ`), `det_circ_of_isPrimitiveRoot` (any primitive root)) | `Complex.isPrimitiveRoot_exp`, `IsPrimitiveRoot.pow_inj`, `Matrix.det_vandermonde_ne_zero_iff`, `Fin.val_add` |
| 1.3.16 | `krat`, `dlmf_1_3_16` (`tⱼₖ`, indices shifted to start at `0`) | — |
| 1.3.17 | `dlmf_1_3_17` (Krattenthaler's formula; `det_krat` by induction: `det_krat_succ` (polynomial of degree `n` in `xₙ` vanishing at `x₀, …, xₙ₋₁`: `kratPoly`, `det_kratPoly_expand`, `det_kratPoly_coeff`, `det_kratPoly_natDegree_le`), `det_kratOnes` (leading coefficient by column operations), helpers `prod_Ioi_castSucc_eq`, `prod_Iio_succ_eq`, `prod_Ioi_castSucc_eq'`) | `Matrix.det_eq_of_forall_col_eq_smul_add_pred`, `det_succ_row`, `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`, `RingHom.map_det`, `Fin.snoc_init_self` |
| 1.3.18 | `infDet`, `dlmf_1_3_18` (`Dₙ[a]`), `InfDetConverges` (`D_∞[a] = L`) | — |
| 1.3.19 | `IsHillType`, `dlmf_1_3_19` (`∑ |a_{j,k} − δ_{j,k}| < ∞`); `dlmf_1_3_iii_hill_converges` (Hill-type determinants always converge, von Koch's theorem: `hillMinor`, `det_eq_det_submatrix_compl` (unit rows collapse, block triangularity), `det_one_add_eq_sum_compl` (principal-minor expansion), `norm_det_le_prod_sum` (`|det M| ≤ ∏ⱼ ∑ᵢ |Mᵢⱼ|`), `norm_hillMinor_le`, `summable_prod_finset` (`∑_S ∏_{j∈S} rⱼ ≤ exp ∑ rⱼ`), `infDet_eq_sum_hillMinor` (`shiftZ` reindexing), `tendsto_powerset_Icc`) | `Matrix.BlockTriangular.det_fintype`, `MultilinearMap.map_add_univ`, `Finset.prod_univ_sum`, `Finset.prod_add`, `summable_of_sum_le`, `Summable.of_norm_bounded`, `HasSum.prod_fiberwise`, `Summable.prod_factor`, `Finset.sum_nbij'`, `Matrix.det_submatrix_equiv_self` |
| §1.3(iv) prose | `dlmf_1_3_iv_linear` (`A(αa + βb) = αAa + βAb`), `dlmf_1_3_iv_adjoint` (`⟨Aa, b⟩ = ⟨a, Aᴴb⟩`), `dlmf_1_3_iv_adjoint_unique` (`A* = Aᴴ` is the only adjoint), `dlmf_1_3_iv_adjoint_real` (`A* = Aᵀ`), `dlmf_1_3_iv_selfAdjoint`, `dlmf_1_3_iv_selfAdjoint_real`, `dlmf_1_3_iv_eigenvalue_real`, `dlmf_1_3_iv_spectrum` (spectrum = the `n` real eigenvalues), `dlmf_1_3_iv_spectral` (orthonormal eigenvector columns, `S` unitary, `S⁻¹ = Sᴴ`, `SᴴAS = [λᵢδᵢⱼ]`), `dlmf_1_3_iv_spectral_real` (`S` orthogonal), `dlmf_1_3_iv_simultaneous` (`[A, B] = 0` ⇒ orthonormal basis of simultaneous eigenvectors); helpers `exists_unitary_diagonalization`, `scalarProduct_col`, `scalarProduct_single`, `single_scalarProduct`, `scalarProduct_orthonormalBasis`, `toEuclideanLin_apply_eq`, `exists_orthonormalBasis_subordinate` | `Matrix.mulVec_single_one`, `dotProduct_mulVec`, `vecMul_transpose`, `IsHermitian.spectrum_eq_image_range`, `IsHermitian.eigenvectorUnitary`, `mulVec_eigenvectorBasis`, `conjStarAlgAut_star_eigenvectorUnitary`, `mem_unitaryGroup_iff'`, `mem_orthogonalGroup_iff'`, `conjTranspose_eq_transpose_of_trivial`, `isSymmetric_toEuclideanLin_iff`, `LinearMap.IsSymmetric.directSum_isInternal_of_commute`, `orthogonalFamily_eigenspace_inf_eigenspace`, `DirectSum.isInternal_ne_bot_iff`, `iSupIndep.fintypeNeBotOfFiniteDimensional`, `DirectSum.IsInternal.subordinateOrthonormalBasis` |
| 1.3.20 | `dlmf_1_3_20` (`u = ∑ cᵢ aᵢ`, `cᵢ = ⟨u, aᵢ⟩`, for `aᵢ` orthonormal in the DLMF scalar product); `orthonormalBasisOf` | `OrthonormalBasis.mk`, `LinearIndependent.span_eq_top_of_card_eq_finrank'`, `OrthonormalBasis.sum_repr'` |
| 1.3.21 | `dlmf_1_3_21` (Parseval `‖u‖² = ∑ |cᵢ|²`) | `OrthonormalBasis.repr` (isometry), `EuclideanSpace.norm_sq_eq`, `repr_apply_apply` |

§1.3 is complete.

### §1.4 Calculus of One Variable (`Azurite/Texts/DLMF/Chapter1/Section4.lean`)

Prose statements (no equation number) are named `dlmf_1_4_i_<topic>`, `dlmf_1_4_ii_<topic>`, …
after their subsection.

| Equation | Theorem | Mathlib |
|---|---|---|
| §1.4(i) prose | `dlmf_1_4_i_nondecreasing`, `dlmf_1_4_i_increasing`, `dlmf_1_4_i_nonincreasing`, `dlmf_1_4_i_decreasing` (the four cases with `x₁ < x₂`), `IsMonotonic`, `IsStrictlyMonotonic`, `isMonotonic_iff`, `IsStrictlyMonotonic.isMonotonic` | `MonotoneOn`, `StrictMonoOn`, `AntitoneOn`, `StrictAntiOn`, `StrictMonoOn.monotoneOn` |
| 1.4.1 | `dlmf_1_4_1` (continuous on the right iff `f(c+) = f(c)`) | `ContinuousWithinAt`, `continuousWithinAt_Ioi_iff_Ici` |
| 1.4.2 | `dlmf_1_4_2` (`ε`–`δ`: `|f(c + α) − f(c)| < ε` for `0 ≤ α < δ`) | `Metric.continuousWithinAt_iff` |
| 1.4.3 | `dlmf_1_4_3` (continuous on the left iff `f(c−) = f(c)`), `dlmf_1_4_3_eps` (`ε`–`δ`) | `continuousWithinAt_Iio_iff_Iic`, `Metric.continuousWithinAt_iff` |
| §1.4(ii) prose | `dlmf_1_4_ii_continuousAt` (both sides), `dlmf_1_4_ii_C_open` (`C(a, b)`), `dlmf_1_4_ii_C_closed` (`C[a, b]` for `a < b`), `HasRemovableSingularity` (+ `.continuousAt_update`), `dlmf_1_4_ii_sin_div_removable` (`(sin x)/x` at `0`), `HasSimpleDiscontinuity`, `IsPiecewiseContinuous` (+ `ContinuousOn.isPiecewiseContinuous`), `dlmf_1_4_ii_step_piecewiseContinuous` (unit step, cf. Figure 1.4.1) | `continuousAt_iff_continuous_left_right`, `IsOpen.continuousOn_iff`, `Icc_mem_nhdsGE`, `Icc_mem_nhdsLE`, `Real.continuous_sinc`, `Real.sinc_of_ne_zero` |
| 1.4.4 | `dlmf_1_4_4` (`HasDerivAt f f' x` iff the difference quotient tends to `f'`), `dlmf_1_4_4_differentiable` (differentiable iff the limit exists) | `hasDerivAt_iff_tendsto_slope_zero` |
| 1.4.5 | `dlmf_1_4_5` | `deriv_add` |
| 1.4.6 | `dlmf_1_4_6` | `deriv_mul` |
| 1.4.7 | `dlmf_1_4_7` (`g(x) ≠ 0`) | `deriv_div` |
| 1.4.8 | `dlmf_1_4_8` (`f⁽²⁾ = (f')'`) | `iteratedDeriv_succ`, `iteratedDeriv_one` |
| 1.4.9 | `dlmf_1_4_9` | `iteratedDeriv_succ` |
| §1.4(iii) prose | `dlmf_1_4_iii_Cn` (`Cⁿ(I)` iff `f, …, f⁽ⁿ⁾` exist and are continuous, `UniqueDiffOn I`), `dlmf_1_4_iii_Cinfty` | `contDiffOn_nat_iff_continuousOn_differentiableOn_deriv`, `contDiffOn_infty` |
| 1.4.10 | `dlmf_1_4_10` (chain rule) | `deriv_comp` |
| §1.4(iii) prose | `dlmf_1_4_iii_max`, `dlmf_1_4_iii_min` (`f ≤ f(c)` / `f ≥ f(c)` on `[c − δ, c + δ]` ⇒ `f'(c) = 0`) | `IsLocalMax.deriv_eq_zero`, `IsLocalMin.deriv_eq_zero` |
| 1.4.11 | `dlmf_1_4_11` (mean value theorem) | `exists_deriv_eq_slope` |
| §1.4(iii) prose | `dlmf_1_4_iii_monotone` (`f' ≥ 0`), `dlmf_1_4_iii_antitone` (`f' ≤ 0`), `dlmf_1_4_iii_const` (`f' = 0`) on `(a, b)` | `monotoneOn_of_deriv_nonneg`, `antitoneOn_of_deriv_nonpos` |
| 1.4.12 | `dlmf_1_4_12` (Leibniz, `∑ C(n, k) f⁽ⁿ⁻ᵏ⁾ g⁽ᵏ⁾`) | `iteratedDeriv_mul`, `Finset.sum_range_reflect`, `Nat.choose_symm` |
| 1.4.13 | `dlmf_1_4_13` (DLMF's multiplicity form `∑_{m₁+2m₂+⋯+nmₙ=n} n!/(m₁!⋯mₙ!) f⁽ᵏ⁾(g) ∏ (g⁽ʲ⁾/j!)^{mⱼ}`, the solutions indexed by `Nat.Partition n` with `mⱼ = count j`), `dlmf_1_4_13_tuples` (literally over the tuples `multiplicityVectors n`; bijection `multiplicities`/`partitionOfMultiplicities`), `dlmf_1_4_13_partitions` (Mathlib's ordered-set-partition form), `dlmf_1_4_13_two`, `dlmf_1_4_13_three`. The bridge is `Azurite/Texts/DLMF/Chapter1/SetPartitionCount.lean`: `cnt_eq_bell` (the number of ordered finpartitions of `Fin n` with block sizes `s` is `Multiset.bell s` — Mathlib's TODO), by induction via `OrderedFinpartition.extendEquiv` (`sizes_extendLeft`, `sizes_extendMiddle`, `cnt_succ`) with the weight `wt` (`wt_erase_one`, `wt_grow`, `cnt_mul_wt`, `bell_mul_wt`); then `iteratedDeriv_comp_eq_sum_partition` (regrouping by `Finset.sum_comp`) and `bell_cast_eq` | `iteratedDeriv_comp_eq_sum_orderedFinpartition`, `OrderedFinpartition.extendEquiv`, `Multiset.bell_mul_eq`, `Finset.prod_multiset_map_count`, `Finset.sum_comp`, `Nat.Partition`, `iteratedDeriv_comp_two`, `iteratedDeriv_comp_three` |
| 1.4.14–1.4.15 | `dlmf_1_4_15` (L'Hôpital `0/0`), `dlmf_1_4_15_atTop` (`∞/∞`, proven here: `lhopital_atTop_estimate`, `lhopital_atTop_right_on_Ioo` via Cauchy's MVT on `[x, y]`, `lhopital_atTop_left_on_Ioo` by reflection) | `deriv.lhopital_zero_nhdsNE`, `exists_ratio_hasDerivAt_eq_ratio_slope`, `exists_hasDerivAt_eq_slope`, `differentiableAt_of_deriv_ne_zero`, `tendsto_neg_nhdsGT_neg` |
| §1.4(iv) prose | `IsAntiderivOn`, `IsAntiderivOn.add_const`, `dlmf_1_4_iv_antideriv` (`∫ f dx = F(x) + C`: two indefinite integrals on an open preconnected set differ by a constant) | `IsOpen.is_const_of_deriv_eq_zero` |
| 1.4.16 | `dlmf_1_4_16` (`F g − H` is an indefinite integral of `f g` when `F' = f`, `H' = F g'`), `dlmf_1_4_16_definite` | `HasDerivAt.mul`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul` |
| 1.4.17 | `dlmf_1_4_17` (`xⁿ⁺¹/(n + 1)`, `n : ℤ`, `n ≠ −1`, `x ≠ 0` or `n ≥ 0`), `dlmf_1_4_17_neg_one` (`ln|x|`, `x ≠ 0`), `dlmf_1_4_17_rpow` (real `n ≠ −1`, `x > 0`) | `hasDerivAt_zpow`, `Real.hasDerivAt_log`, `Real.log_abs`, `Real.hasDerivAt_rpow_const` |
| 1.4.18 | `TaggedPartition`, `TaggedPartition.riemannSum`, `HasRiemannIntegral`, `RiemannIntegrable`, `HasRiemannIntegral.unique` (via `uniformPartition`); `dlmf_1_4_18` (continuous `f`: Riemann sums → `∫ x in a..b, f x`), from `hasRiemannIntegral_of_bounded` (bounded and continuous off a finite set: uniform continuity away from `η`-windows, `sum_lengths_le` by Lebesgue measure, `sum_biUnion_le_of_nonneg`, `riemannSum_sub_integral`, `abs_error_term_le`) and `intervalIntegrable_of_bounded` | `intervalIntegral.sum_integral_adjacent_intervals`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `IsCompact.uniformContinuousOn_of_continuous`, `IsCompact.exists_bound_of_continuousOn`, `measure_biUnion_finset`, `IntegrableOn.of_bound`, `sdiff_null_ae_eq_self` |
| §1.4(v) prose | `dlmf_1_4_v_piecewise` (piecewise continuity suffices; `IsPiecewiseContinuous.exists_bound` by local boundedness and compactness) | `IsCompact.elim_nhds_subcover'`, `nhdsLT_sup_nhdsGT` |
| 1.4.19 | `dlmf_1_4_19` (`∫(cf + dg) = c∫f + d∫g`), `HasRiemannIntegral.linear` (for the Riemann sums) | `intervalIntegral.integral_add`, `integral_const_mul` |
| 1.4.20 | `dlmf_1_4_20` | `intervalIntegral.integral_symm` |
| 1.4.21 | `dlmf_1_4_21` | `intervalIntegral.integral_add_adjacent_intervals` |
| 1.4.22 | `ConvergesAtTop`, `ConvergesAtBot` (the improper integrals as limits), `dlmf_1_4_22`, `dlmf_1_4_22_Iic` (for integrable `f` the limits are `∫_{(a,∞)} f`, `∫_{(−∞,a]} f`) | `intervalIntegral_tendsto_integral_Ioi`, `intervalIntegral_tendsto_integral_Iic` |
| 1.4.23 | `ConvergesLeft`, `ConvergesRight` (singular endpoint), `dlmf_1_4_23`, `dlmf_1_4_23_right` | `intervalIntegral.continuousOn_primitive_interval`, `integral_interval_sub_left` |
| §1.4(v) prose | `dlmf_1_4_v_abs_atTop`, `dlmf_1_4_v_abs_left` (absolute convergence implies convergence, and integrability) | `integrableOn_Ioi_of_intervalIntegral_norm_tendsto`, `integrableOn_Ioc_of_intervalIntegral_norm_bounded_right` |
| §1.4(v) prose (Stieltjes, Lebesgue, Lebesgue–Stieltjes) | `dlmf_1_4_v_stieltjes_measure` (`dα((c, d]) = α(d) − α(c)`; Mathlib's `StieltjesFunction` is nondecreasing and right-continuous, `Monotone.stieltjesFunction` regularizes), `dlmf_1_4_v_lebesgue` (`volume = dα` for `α(x) = x`), `TaggedPartition.stieltjesSum`, `HasStieltjesIntegral` (Riemann–Stieltjes sums), `hasStieltjesIntegral_of_deriv` (differentiable `α` with continuous `α' = w`, continuous `f`: limit `∫ f w`, via the mean value theorem and `dlmf_1_4_18`) | `StieltjesFunction.measure_Ioc`, `Real.volume_eq_stieltjes_id`, `exists_hasDerivAt_eq_slope` |
| 1.4.23_1 | `dlmf_1_4_23_1` (`α(d) − α(c) = ∫_c^d w`, `w ≥ 0` locally integrable ⇒ `dα = volume.withDensity w`); `dlmf_1_4_v_absCont_of_deriv`, `stieltjesOfDeriv`, `stieltjesOfDeriv_measure` (`α' = w` continuous) | `Measure.ext_of_Ioc'`, `withDensity_apply`, `ofReal_integral_eq_lintegral_ofReal`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `monotone_of_deriv_nonneg` |
| 1.4.23_2 | `dlmf_1_4_23_2` (`∫_{(a,b)} f dα = ∫_a^b f w`) | `restrict_withDensity`, `integral_withDensity_eq_integral_toReal_smul₀`, `integral_Ioc_eq_integral_Ioo` |
| §1.4(v) prose (discontinuous `α`) | `heaviside` (`H(x − x₀)`, right-continuous), `heaviside_measure` (`dα = δ(x − x₀) dx`, the Dirac measure), `dlmf_1_4_v_heaviside` (`∫_{(a,b)} f dα = f(xₙ)` if `xₙ ∈ (a, b)`, else `0`) | `Measure.dirac_apply'`, `setIntegral_dirac` |
| 1.4.23_3 | `dlmf_1_4_23_3` (`α = α_w + ∑ wₙ H(x − xₙ)`, `f` continuous, `xₙ ∈ (a, b)`: `∫ f dα = ∫ w f + ∑ wₙ f(xₙ)`); `measure_sum_smul`, `integrable_sum_dirac`, `integral_sum_dirac` | `StieltjesFunction.measure_add`, `measure_smul`, `integral_add_measure`, `integral_smul_nnreal_measure`, `integrable_dirac`, `ContinuousOn.integrableOn_compact` |
| 1.4.24 | `HasPrincipalValue` (`lim_{ε→0+} (∫_a^{c−ε} f + ∫_{c+ε}^b f)`), `dlmf_1_4_24` (equals `∫_a^b f` when that exists; `tendsto_sub_nhdsGT`, `tendsto_add_nhdsGT`), `dlmf_1_4_24_inv` (`⨍_{−1}^1 dx/x = 0`) | `intervalIntegral.continuousOn_primitive_interval`, `integral_interval_sub_left`, `integral_inv` |
| 1.4.25 | `HasPrincipalValueInfty` (`lim_{b→∞} ∫_{−b}^b f`), `dlmf_1_4_25` (equals `∫ f` for integrable `f`), `dlmf_1_4_25_id` (`⨍ x dx = 0`) | `intervalIntegral_tendsto_integral`, `integral_id` |
| 1.4.26 | `dlmf_1_4_26` (`F' = f` continuous) | `intervalIntegral.integral_eq_sub_of_hasDerivAt` |
| 1.4.27 | `dlmf_1_4_27` (`f` continuous) | `Continuous.integral_hasStrictDerivAt` |
| 1.4.28 | `dlmf_1_4_28` (`φ'` continuous, `f` continuous on `φ([a, b])`), `dlmf_1_4_28_piecewise` (right derivative, integrable) | `intervalIntegral.integral_comp_mul_deriv'`, `integral_comp_mul_deriv'''` |
| 1.4.29 | `dlmf_1_4_29` (first mean value theorem, `c ∈ [a, b]`) | `exists_eq_const_mul_intervalIntegral_of_nonneg` |
| 1.4.30 | `dlmf_1_4_30` (`f` monotonic: nondecreasing or nonincreasing), `dlmf_1_4_30_monotone`, `intervalIntegrable_mul_of_monotoneOn` | `exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn` (applied to `f − f(a)`), `MonotoneOn.intervalIntegrable`, `Integrable.bdd_mul` |
| 1.4.31 | `primitive`, `repeatedIntegral` (`(n + 1)`-fold primitive), `dlmf_1_4_31` (Cauchy's formula `(1/n!) ∫_a^b (b − x)^n f`, `f` continuous; induction with `integral_pow_mul_eq_succ_mul_primitive`) | `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `intervalIntegral.continuous_primitive` |
| 1.4.32 | `l2NormSq` (`‖f‖₂² = ∫_a^b |f|²`), `dlmf_1_4_32` (square-integrable iff `MemLp f 2`) | `memLp_two_iff_integrable_sq` |
| 1.4.33 | `dlmf_1_4_33` (`𝒱_{a,b}(f) = eVariationOn f s`, supremum over point sets `x₀ < ⋯ < xₙ` of the closure `s`), `dlmf_1_4_v_variation_closure`, `dlmf_1_4_v_boundedVariationOn_iff`, `dlmf_1_4_v_boundedVariationOn_iff_bdd`, `leftVariation`, `leftVariation_eq_variationOnFromTo`, `dlmf_1_4_v_jordan` (`g = 𝒱_{a,x}(f)`, `h = g − f` nondecreasing bounded, `f = g − h`) | `eVariationOn`, `eVariationOn.eVariationOn_eq_strictMonoOn`, `BoundedVariationOn`, `eVariationOn.add_le_union`, `eVariationOn.edist_le` |
| Olver §11.3 | `olver_11_3` (`𝒱 ≥ ‖f(b) − f(a)‖`), `olver_11_01` (monotonic `f`: `𝒱 = |f(b) − f(a)|`), `olver_11_3_subdivision` (subdivision at the extrema), `eVariationOn_neg` | `MonotoneOn.eVariationOn_eq`, `eVariationOn.sum` |
| 1.4.34 | `olver_11_02` (`𝒱_{a,b}(f) = ∫_a^b ‖f'‖`, `f'` continuous on `[a, b]`, `E`-valued; `≤` by FTC, `≥` by Riemann sums of `‖f'‖` + uniform continuity, `sum_norm_sub_le_integral`), `exists_Icc_exhaustion`, `eVariationOn_eq_integral_of_isOpen` (open interval, Olver §11.4 incl. (11.03)), `dlmf_1_4_34` (`f` continuous on `[a, b]`, `f'` on `(a, b)`), `dlmf_1_4_34_Ioi`, `dlmf_1_4_34_Iio`, `dlmf_1_4_34_univ`, `dlmf_1_4_34_real`, `olver_11_5` (complex `f`), `variationIntegral`, `variationIntegral_symm`, `variationIntegral_eq_toReal` (DLMF's extension to arbitrary `a, b`) | `dlmf_1_4_18`, `eVariationOn.sum_le`, `tendsto_setIntegral_of_monotone`, `eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt` and the `inter_Iio/Ioi` endpoint lemmas |
| Olver Ex. 11.1 | `olver_ex_11_1_add` (`𝒱(f + g) ≤ 𝒱(f) + 𝒱(g)`), `olver_ex_11_1_norm`, `olver_ex_11_1_abs` (`𝒱(|f|) ≤ 𝒱(f)`), `olver_ex_11_1_abs_eq` (equality for continuous real `f` on an interval: refine by zeros of `f`) | `edist_add_add_le`, `LipschitzOnWith.comp_eVariationOn_le`, `intermediate_value_Icc` |
| Olver Ex. 11.2 | (ii) `olver_ex_11_2_ii` (step function, `𝒱_{−1,1} = 1`), (iii) `olver_ex_11_2_iii` (`𝒱_{−∞,∞}(sech) = 2`; `eVariationOn_Iic_of_monotoneOn`, `eVariationOn_Ici_of_antitoneOn`); (i) `olver_ex_11_2_i` (`𝒱_{0,1}{sin²(nπx)} = 2|n|`), (iv) `olver_ex_11_2_iv` (`= 2/e`) (`Section4Olver.lean`) | `eVariationOn.union`, `eVariationOn.eq_biSup_inter_Icc` |
| Olver §11.5 (paths), Ex. 11.3–11.4 | `pathVariation` (`𝒱_𝒫(f) = ∑ ∫ |f′(z(τ)) z′(τ)| dτ`), `olver_ex_11_4` (= sup over ordered points of the path, the variation of `f ∘ Γ`), `olver_ex_11_3_i` (`= 2`), `olver_ex_11_3_ii` (`= 2`), `olver_ex_11_3_iii` (`= 4e² − 2`), `sqPath`, `eVariationOn_sqPath` (`Section4Olver.lean`) | `eVariationOn.sum'`, `DifferentiableOn.deriv` |
| 1.4.35–1.4.36 | `taylorSum`, `iteratedDerivWithin_Icc_left`, `taylorWithinEval_eq_taylorSum`, `dlmf_1_4_35_36` (`f ∈ C^{n+1}[a, b]`, `a < x ≤ b`: `f(x) = ∑ f^{(k)}(a)/k! (x − a)^k + f^{(n+1)}(c)/(n+1)! (x − a)^{n+1}`, `a < c < x`; one-sided derivatives within `[a, b]`) | `taylor_mean_remainder_lagrange_iteratedDeriv`, `taylor_within_apply`, `iteratedFDerivWithin_inter'`, `iteratedDerivWithin_eq_iteratedDeriv` |
| 1.4.37 | `dlmf_1_4_37` (`R_n = (1/n!) ∫_a^x (x − t)^n f^{(n+1)}(t) dt`, `a ≤ x ≤ b`) | `taylor_integral_remainder`, `intervalIntegral.integral_congr_ae` |
| §1.4(vii) prose | `dlmf_1_4_vii_localMax`, `dlmf_1_4_vii_localMin` (`f'(x₀) = 0`, `f''(x₀) < 0` (`> 0`); only differentiability at `x₀` assumed), `dlmf_1_4_vii_isMaxOn`, `dlmf_1_4_vii_isMinOn` (overall extremum on `[a, b]` is a local extremum or an end point), `dlmf_1_4_vii_exists_max`, `dlmf_1_4_vii_exists_min` (continuous `f` attains them) | `isLocalMax_of_deriv_deriv_neg`, `isLocalMin_of_deriv_deriv_pos`, `IsMaxOn.isLocalMax`, `IsCompact.exists_isMaxOn` |
| 1.4.38 | `convexOn_iff_dlmf` (any interval), `dlmf_1_4_38` (`(a, b)`), `dlmf_1_4_38_Icc` (closed intervals); Figure 1.4.2 (`g(t) ≤ l(t)`) is the same inequality | `ConvexOn` |
| §1.4(viii) prose | `dlmf_1_4_viii_deriv2` (twice differentiable: convex iff `f'' ≥ 0` on `(a, b)`), `convexOn_iff_tangent_le`, `dlmf_1_4_viii_tangent` (convex iff the curve does not lie below its tangent; differentiability suffices) | `convexOn_of_deriv2_nonneg'`, `ConvexOn.monotoneOn_deriv`, `MonotoneOn.derivWithin_nonneg`, `ConvexOn.deriv_le_slope`, `ConvexOn.slope_le_deriv` |

§1.4 is complete.

### §1.5 Calculus of Two or More Variables (`Azurite/Texts/DLMF/Chapter1/Section5.lean`)

`f(x, y)` is a curried `f : ℝ → ℝ → ℝ`; plane continuity/differentiability is that of
`Function.uncurry f` (the max metric on `ℝ × ℝ` matches `|α|, |β| < δ`).

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.5.1 | `dlmf_1_5_1` (continuity at `(a, b)` as a limit) | `ContinuousAt` |
| 1.5.2 | `dlmf_1_5_2` (`ε`–`δ` with `|α|, |β| < δ`) | `Metric.continuousAt_iff`, `Prod.dist_eq` |
| §1.5(i) prose | `dlmf_1_5_i_continuousOn` (continuous on an open `D` iff at all its points), `IsPiecewiseContinuous₂` (piecewise continuous in each variable) | `IsOpen.continuousOn_iff` |
| 1.5.3–1.5.4 | `partialX`, `iterPartialY`, `dlmf_1_5_3`, `dlmf_1_5_4` (difference-quotient limits ↔ `HasDerivAt`), `partialX_eq_of_tendsto`, `partialY_eq_of_tendsto` | `hasDerivAt_iff_tendsto_slope_zero` |
| 1.5.5 | `iterPartialXY`, `partialYX`, `partialXX`, `partialYY`, `dlmf_1_5_5` | — |
| §1.5(i) prose | `IsContinuouslyDifferentiable` (`f, f_x, f_y` exist and are continuous), `isContinuouslyDifferentiable_iff` (iff `C¹`), `IsContinuouslyDifferentiable.hasStrictFDerivAt`, `fderiv_uncurry_eq`, `IsTwiceContinuouslyDifferentiable`, `isTwiceContinuouslyDifferentiable_iff` (iff `C²`); helpers `hasDerivAt_partialX/Y`, `partialX/Y_of_hasFDerivAt`, `clm_apply_pair`, `fderiv_uncurry_apply` | `hasStrictFDerivAt_uncurry_coprod`, `contDiff_one_iff_fderiv`, `contDiff_succ_iff_fderiv` |
| 1.5.6 | `dlmf_1_5_6` (`∂²f/∂x∂y = ∂²f/∂y∂x` for twice-continuously differentiable `f`) | `ContDiffAt.isSymmSndFDerivAt`, `HasFDerivAt.clm_apply` |
| 1.5.7 | `dlmf_1_5_7` (`f` differentiable at `(x(t), y(t))`) | `HasFDerivAt.comp_hasDerivAt` |
| 1.5.8 | `dlmf_1_5_8` | — |
| 1.5.9 | `dlmf_1_5_9` (three intermediate variables; `clm_apply_triple`) | `HasFDerivAt.comp_hasDerivAt` |
| §1.5(i) prose (implicit function theorem) | `dlmf_1_5_i_implicit` (`F` continuously differentiable, `F(a, b) = 0`, `F_y(a, b) ≠ 0`: `g` with `g(a) = b`, `F(x, g x) = 0` near `a`, zeros of `F` near `(a, b)` = graph of `g`, `g` `C¹` near `a`, `g' = −F_x/F_y` near `a`) | `ContDiffAt.implicitFunction`, `ContDiffAt.contDiffAt_implicitFunction`, `ContDiffAt.eventually` |
| §1.5(ii) prose (notations) | module doc: physicists' `θ` (polar angle) and `φ` (azimuth) | — |
| 1.5.10 | `dlmf_1_5_10` (`(x, y) = (r cos φ, r sin φ)`, `0 ≤ r`, `0 ≤ φ < 2π`), `polarPullback` | `Complex.norm_mul_cos_arg`, `Complex.norm_mul_sin_arg`, `Complex.arg` bounds |
| 1.5.11–1.5.12 | `dlmf_1_5_11`, `dlmf_1_5_12` (`r ≠ 0`, `f` differentiable at the point; `hasDerivAt_polar_r`, `hasDerivAt_polar_φ`) | — (chain rule `dlmf_1_5_7`) |
| 1.5.13 | `dlmf_1_5_13` (`f_xx + f_yy = f_rr + f_r/r + f_φφ/r²`, twice-continuously differentiable `f`, `r ≠ 0`; `hasDerivAt_polar_rr`, `hasDerivAt_polar_φφ`, `IsTwiceContinuouslyDifferentiable.differentiable`) | — |
| 1.5.14 | `dlmf_1_5_14` (cylindrical representation), `dlmf_1_5_14_partial` (1.5.11–1.5.12 still apply) | — |
| 1.5.15 | `laplacian3`, `dlmf_1_5_15` (`∇²f = f_rr + f_r/r + f_φφ/r² + f_zz`) | — |
| 1.5.16 | `dlmf_1_5_16` (spherical representation, `0 ≤ θ ≤ π`; `exists_polar_of_nonneg`), `sphericalPullback` | `Complex.arg_nonneg_iff` |
| 1.5.17 | `dlmf_1_5_17` (`f` `C²` on `ℝ³`, `ρ ≠ 0`, `sin θ ≠ 0`; cylindrical Laplacian + polar coordinates in the `(z, r)` half-plane) | `ContDiff.comp` |
| 1.5.18 | `dirDeriv` (`λ ∂/∂x + μ ∂/∂y`), `iterate_dirDeriv` (`(λ∂x + μ∂y)^k f = D^k f((λ, μ), …)`), `taylor_remainder_le` (`Cⁿ` on a normed space: remainder `≤ ε‖y‖ⁿ`), `norm_le_sqrt_sq_add_sq`, `dlmf_1_5_18` (`f` `C^{n+1}`: `R_n/(λ² + μ²)^{n/2} → 0` as `(λ, μ) → 0`) | `map_add_eq_sum_add_integral_iteratedFDeriv`, `iteratedFDeriv_succ_apply_left`, `HasFDerivAt.continuousMultilinear_apply_const` |
| 1.5.19–1.5.21 | `taylor_two`, `quadratic_lower_bound`, `isLocalMin_of_quadratic`, `dlmf_1_5_19_min`, `dlmf_1_5_19_max` (`C²` `f`: `f_x = f_y = 0`, `f_xx > 0` (`< 0`), `f_xx f_yy − f_xy² > 0` ⇒ local min (max)), `dlmf_1_5_20_21` (second-order term positive definite iff 1.5.20–1.5.21) | `dlmf_1_5_6` |
| 1.5.22 | `hasDerivAt_integral_param` (fixed limits), `hasDerivAt_integral_variable` (`f`, `f_x` continuous on the plane), `dlmf_1_5_22` (DLMF conditions (a)–(b) on `[a, b] × [c, d]`, at `a < x₀ < b`; clamping), `hasDerivAt_integral_Icc` | `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `intervalIntegral.integral_hasStrictFDerivAt`, `hasStrictFDerivAt_uncurry_coprod`, `continuous_parametric_intervalIntegral_of_continuous` |
| 1.5.23–1.5.24 | `dlmf_1_5_24` (`d` finite, `[a, b] × [c, d)`, `ConvergesLeft`), `dlmf_1_5_24_atTop` (`d = ∞`, `ConvergesAtTop`); 1.5.23 stated as `|G(x) − ∫_c^{c₁} ∂f/∂x| < ε`, `G` the value of `∫_c^d ∂f/∂x` | `hasDerivAt_of_tendstoUniformlyOn`, `Metric.tendstoUniformlyOn_iff` |
| 1.5.25–1.5.27 | `doubleRiemannSum` (grid of two `TaggedPartition`s, a point `τ j k` of each cell), `HasDoubleRiemannIntegral` (limit as `max((xⱼ₊₁ − xⱼ) + (yₖ₊₁ − yₖ)) → 0`), `hasDoubleRiemannIntegral_of_continuous`, `exists_continuous_extension_rect`, `dlmf_1_5_27` (`f` continuous on `R`: the limit exists and equals the Lebesgue double integral) | `Metric.uniformContinuousOn_iff`, `IsCompact.uniformContinuousOn_of_continuous`, `intervalIntegral.sum_integral_adjacent_intervals`, `intervalIntegral.integral_finsetSum` |
| 1.5.27 (piecewise continuous) | `IsPiecewiseContinuousRect` (bounded, continuous off finitely many continuous curves `y = φᵢ(x)`, `x = ψⱼ(y)`), `ContinuousOn.isPiecewiseContinuousRect`, `stripY`, `stripX`, `volume_stripY_le`, `volume_stripX_le` (area `≤ 2r(b − a)`), `IsPiecewiseContinuousRect.integrableOn`, `exists_continuous_extension_of_isClosed` (Tietze + clamping), `TaggedPartition.sum_lengths_le_of_near`, `hasDoubleRiemannIntegral_of_degenerate`, `dlmf_1_5_27_piecewise` (Riemann sums → Lebesgue integral; `f` replaced by a continuous `g` off `η`-strips, errors `O(Mη)`) | `Measure.prod_apply`, `Measure.measurePreserving_swap`, `ContinuousMap.exists_restrict_eq`, `Integrable.of_bound`, `norm_setIntegral_le_of_norm_le_const`, `setIntegral_eq_of_subset_of_forall_sdiff_eq_zero` |
| 1.5.28–1.5.29 | `extendByZero` (`f*`), `HasDoubleRiemannIntegralOn` (Riemann form of 1.5.29), `dlmf_1_5_29` (Lebesgue form, `D ⊆ R` measurable) | `setIntegral_indicator` |
| 1.5.29–1.5.31, 1.5.34 (Riemann form) | `isPiecewiseContinuousRect_extendByZero_regionX`, `isPiecewiseContinuousRect_extendByZero_regionY` (`f*` is piecewise continuous: discontinuities along the bounding curves and the sides), `dlmf_1_5_31_riemann`, `dlmf_1_5_34_riemann` (`∬_R f* dA` exists as a Riemann limit, `= ∬_D f dA =` repeated integral) | `isOpen_lt`, `ContinuousAt.congr_of_eventuallyEq` |
| 1.5.30–1.5.32 | `regionX`, `isCompact_regionX`, `dlmf_1_5_31` (`f` continuous on `D`, `φ₁ ≤ φ₂` continuous: `∬_D f dA = ∫_a^b ∫_{φ₁}^{φ₂} f dy dx`) | `integral_prod`, `integral_indicator`, `ContinuousOn.integrableOn_compact` |
| 1.5.33–1.5.34 | `regionY`, `isCompact_regionY`, `dlmf_1_5_34` | `integral_prod_symm` |
| 1.5.35 | `dlmf_1_5_35` (change of order of integration) | — |
| 1.5.36 | `dlmf_1_5_36` (arbitrary intervals `s`, `t`; `f` measurable on `s × t`; one repeated integral absolutely convergent) | `integral_integral_swap`, `integrable_prod_iff`, `integrable_prod_iff'` |
| 1.5.37 | `regionXYZ`, `dlmf_1_5_37` (triple integral over `a ≤ x ≤ b`, `φ₁ ≤ y ≤ φ₂`, `ψ₁ ≤ z ≤ ψ₂` as a repeated integral, via `dlmf_1_5_31` on each slice) | `integral_prod` |
| §1.5(v) prose (Lebesgue) | the double/triple integrals over `D` are Lebesgue integrals throughout; `dlmf_1_5_27`/`dlmf_1_5_27_piecewise` identify the Riemann limit with them | — |
| 1.5.38 | `jacobian2` (`det` of the matrix of partials), `dlmf_1_5_38` (`f_x g_y − f_y g_x`) | `Matrix.det_fin_two_of` |
| 1.5.39 | `dlmf_1_5_39` (`∂(x, y)/∂(r, φ) = r`) | — |
| 1.5.40 | `partialX3`, `partialY3`, `partialZ3`, `jacobian3` | `Matrix.det_fin_three` |
| 1.5.41 | `dlmf_1_5_41` (`∂(x, y, z)/∂(ρ, θ, φ) = ρ² sin θ`) | — |
| §1.5(vi) bridge | `ContinuousLinearMap.det_prod_two`, `ContinuousLinearMap.det_prod_three` (`finThreeEquivProd`), `det_fderiv_eq_jacobian2`, `det_fderiv_eq_jacobian3`, `partialX3_of_hasFDerivAt` (and `Y3`, `Z3`) | `LinearMap.det_toMatrix`, `Module.Basis.finTwoProd`, `LinearMap.det_conj`, `LinearMap.det_toMatrix'`, `Fin.consLinearEquiv` |
| 1.5.42 | `dlmf_1_5_42` (`D = F(D*)`, `F` differentiable on `D*`, one-to-one off a null set `N`) | `integral_image_eq_integral_abs_det_fderiv_smul`, `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` |
| 1.5.43 | `dlmf_1_5_43` (triple integrals, likewise) | same |

§1.5 is complete.

### §1.6 Vectors and Vector-Valued Functions (`Azurite/Texts/DLMF/Chapter1/Section6.lean`)

Vectors are `a : Fin 3 → ℝ` (components `a 0, a 1, a 2`), with Mathlib's dot product `⬝ᵥ` and
cross product `⨯₃`; the Euclidean magnitude is `vnorm` (Lean's norm on `Fin 3 → ℝ` is the sup norm).

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.6.1 | `dlmf_1_6_1` | — |
| 1.6.2 | `dlmf_1_6_2` (`a · b = a₁b₁ + a₂b₂ + a₃b₃`) | `dotProduct` |
| 1.6.3 | `vnorm` (`√(a · a)`), `dlmf_1_6_3` (= norm in `EuclideanSpace ℝ (Fin 3)`), `inner_toLp` | `EuclideanSpace.norm_eq`, `EuclideanSpace.inner_eq_star_dotProduct` |
| 1.6.4 | `vangle`, `vangle_mem_Icc`, `dlmf_1_6_4` (`cos θ = a · b/(‖a‖ ‖b‖)`) | `InnerProductGeometry.angle`, `InnerProductGeometry.cos_angle` |
| 1.6.5–1.6.6 | `unitI`, `unitJ`, `unitK`, `dlmf_1_6_6` | — |
| 1.6.7–1.6.8 | `dlmf_1_6_7`, `dlmf_1_6_8` | `cross_apply` |
| 1.6.9 | `dlmf_1_6_9_det` (formal determinant expanded along the first row), `dlmf_1_6_9` (components), `dot_cross_self_eq` (Lagrange's identity), `vnorm_cross` (`‖a × b‖ = ‖a‖ ‖b‖ sin θ`), `dlmf_1_6_9_normal` (`a × b = ‖a‖ ‖b‖ (sin θ) n`, `n` unit, normal, `det [a, b, n] > 0`) | `triple_product_eq_det`, `triple_product_permutation`, `InnerProductGeometry.sin_angle_mul_norm_mul_norm` |
| §1.6(i) prose | `dlmf_1_6_i_area` (base `‖a‖` × height `= ‖a × b‖`), `dlmf_1_6_i_volume` (Lebesgue volume of the parallelepiped `= |a · (b × c)|`) | `Measure.addHaar_parallelepiped`, `addHaarMeasure_eq_volume_pi` |
| 1.6.10 | `dlmf_1_6_10` | — |
| 1.6.11 | `dlmf_1_6_11` | — |
| 1.6.12 | `dlmf_1_6_12` (summation convention as an explicit sum) | `dotProduct` |
| 1.6.13 | `unitE`, `unitE_eq`, `dlmf_1_6_13` (`aⱼ eⱼ = a`) | `Pi.single` |
| 1.6.14 | `leviCivita`, `dlmf_1_6_14` (`ε_{σ(1)σ(2)σ(3)} = sign σ`; `0` if not a permutation; kernel `decide`) | `Equiv.Perm.sign` |
| 1.6.15 | `dlmf_1_6_15` | — |
| 1.6.16 | `dlmf_1_6_16` (`ε_{jkℓ}ε_{ℓmn} = δδ − δδ`, kernel `decide`) | — |
| 1.6.17 | `dlmf_1_6_17` (`eⱼ × eₖ = ε_{jkℓ} eℓ`) | `cross_apply` |
| 1.6.18 | `dlmf_1_6_18` | — |
| §1.6(ii) prose | `sum_leviCivita_eq_triple`, `dlmf_1_6_ii_volume` (volume `= |ε_{jkℓ} aⱼ bₖ cℓ|`) | — |
| 1.6.19 | `pd` (`∂f/∂xᵢ = Df(p) eᵢ`), `hasDerivAt_pd`, `dlmf_1_6_19` (= derivative of `t ↦ f(p + t eᵢ)`) | `HasFDerivAt.comp_hasDerivAt` |
| 1.6.20 | `grad3`, `dlmf_1_6_20` | — |
| 1.6.21 | `div3`, `dlmf_1_6_21` | — |
| 1.6.22 | `curl3` (components), `dlmf_1_6_22` (formal determinant as `(∇ × F)ℓ = ε_{ℓjk} ∂ⱼFₖ`) | — |
| 1.6.23–1.6.24 | `pd_add`, `pd_sub`, `pd_mul`, `pd_div`, `dlmf_1_6_23`, `dlmf_1_6_24` (differentiable at `p`, `g(p) ≠ 0`) | `fderiv_mul`, `fderiv_add`, `fderiv_sub`, `HasDerivAt.div` |
| 1.6.25–1.6.26 | `dlmf_1_6_25`, `dlmf_1_6_26` | `differentiableAt_pi` |
| 1.6.27 | `dlmf_1_6_27` (`div curl F = 0`, `C²`); `pd_pd_eq`, `pd_comm`, `contDiff_pd`, `differentiable_pd` | `ContDiffAt.isSymmSndFDerivAt`, `HasFDerivAt.clm_apply`, `contDiff_pi` |
| 1.6.28 | `dlmf_1_6_28` | — |
| 1.6.29 | `dlmf_1_6_29` (`curl grad f = 0`) | — |
| 1.6.30 | `lap3`, `dlmf_1_6_30` (`∇²f = ∇ · ∇f = ∑ ∂ᵢ²f`) | — |
| 1.6.31 | `pd_mul_fun`, `dlmf_1_6_31` | — |
| 1.6.32 | `dlmf_1_6_32` (via 1.6.26 and 1.6.29) | — |
| 1.6.33 | `dlmf_1_6_33` | — |
| 1.6.34 | `vlap3`, `pd_sum`, `dlmf_1_6_34` (`curl curl F = ∇(∇ · F) − ∇²F`) | `fderiv_fun_sum` |
| 1.6.35 | `dlmf_1_6_35` (`c' = (x', y', z')`) | `deriv_pi` |
| 1.6.36 | `pathLength`, `dlmf_1_6_36` (length = total variation of the path, `C¹` paths) | `EuclideanSpace.equiv`; `olver_11_02` (§1.4) |
| 1.6.37 | `pathIntegral`, `dlmf_1_6_37`, `continuous_vnorm`, `vnorm_smul` | — |
| 1.6.38 | `lineIntegral`, `dlmf_1_6_38` (`∫ F₁ dx + F₂ dy + F₃ dz`) | — |
| 1.6.39–1.6.40 | `deriv_comp_reparam`, `lineIntegral_comp`, `dlmf_1_6_39`, `dlmf_1_6_40` (`C¹` reparametrizations; monotonicity not needed) | `intervalIntegral.integral_comp_mul_deriv`, `HasDerivAt.scomp` |
| 1.6.41 | `dlmf_1_6_41` (monotone `h`), `dlmf_1_6_41_antitone` | `HasDerivWithinAt.nonneg_of_monotoneOn`, `uniqueDiffWithinAt_iff_accPt`, `uniqueDiffOn_Icc` |
| 1.6.42 | `fderiv_apply_eq_grad`, `dlmf_1_6_42` | `intervalIntegral.integral_eq_sub_of_hasDerivAt` |
| §1.6(iv) prose | `IsSimpleClosedPath`, `IsPiecewiseDifferentiablePath` | — |
| 1.6.43–1.6.44 | `lineIntegral2`, `rectBoundaryIntegral`, `rectBoundaryIntegral_eq`, `dlmf_1_6_44_rect` (Green's theorem for rectangles), `dlmf_1_6_iv_area` (area via `−y i`, `x j`, `−½y i + ½x j`); general regions: see the next rows | `MeasureTheory.integral2_divergence_prod_of_hasFDerivAt`; `partialX_of_hasFDerivAt` (§1.5) |
| 1.6.44 (regions between graphs) | `lineIntegral2_graph`, `lineIntegral2_vertical`, `regionXBoundaryIntegral`, `dlmf_1_6_44_regionX` (`S = {a ≤ x ≤ b, φ₁(x) ≤ y ≤ φ₂(x)}`, `φᵢ` `C¹`: `F₁ dx` part by Fubini + FTC, `F₂ dy` part by Leibniz 1.5.22 for `H(x) = ∫_{φ₁}^{φ₂} F₂ dy`), `dlmf_1_6_iv_area_regionX` | `dlmf_1_5_31`, `hasDerivAt_integral_variable` (§1.5), `continuous_parametric_intervalIntegral_of_continuous` |
| 1.6.44 (general closed curves) | `toComplexPath`, `IsSimpleClosedPlanePath`, `planeInterior` (`S` = union of the bounded components of the complement of the curve), `preimage_planeInterior`/`planeInterior_eq_image` (= `JordanCurve.jordanInterior` in `ℂ`), `fderiv_comp_equivRealProd`, **`dlmf_1_6_44`** (closed piecewise-`C¹` curve `JordanCurve.ClosedPiecewiseC1 (toComplexPath c) a b`, positively oriented = winding number `1` on `S`, `F₁ F₂` `C¹`), `lineIntegral2_eq_mul_setIntegral` (constant winding number `w` on `S`), `dlmf_1_6_44_nhds` + `lineIntegral2_eq_mul_setIntegral_of_contDiffOn` (fields `C¹` on an open `U ⊇ S ∪ C`, via `isCompact_closure_planeInterior_union` and the smooth cutoff `exists_contDiff_eqOn_nhds`), `dlmf_1_6_44_simple` (simple closed curve, no orientation hypothesis: positively oriented with Green's formula or negatively oriented with a minus sign), `lineIntegral2_reverse`, `planeInterior_reverse`, `dlmf_1_6_44_simple_or_reverse`, `planeInterior_nonempty_isConnected`, `dlmf_1_6_iv_area_general`. Engine in `Azurite/Theory/JordanCurve/`: `WindingNumber` (contour integral, integer-valued locally constant winding number, `= 0` on unbounded components), `CauchyPompeiu` (`∫ ∂̄g/(p − z) = −π g(z)` for compactly supported `C¹` `g`, via polar coordinates), `Green` (`∮ g dz = 2i ∫ ∂̄g · W` by Fubini + the null curve; bump cutoff; real form; `lineIntegralRe_eq_setIntegral_jordanInterior`), `Interior` (`jordanInterior`/`jordanExterior`; Jordan curve theorem transported from the vendored `jordan_curve` via `AddCircle.liftIco`: unique bounded and unbounded components, winding number constant on the interior, `IsPositivelyOriented`), `Orientation` (`W = ±1` on the interior of a Jordan curve: jump of the winding number across a regular arc, by rescaling + dominated convergence; `ClosedPiecewiseC1.reverse`) | `integral_univ_inv_one_add_sq`, `exists_contDiff_support_eq_eq_one_iff`, `exists_open_between_and_isCompact_closure`, `integrableOn_ball_of_norm_le_rpow`, `integral_integral_swap`, `Complex.integral_comp_polarCoord_symm`, `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`, `ContDiffBump`, `Complex.volume_preserving_equiv_real_prod`, `AddCircle.liftIco_continuous`, `AddCircle.homeomorphCircle`, `Homeomorph.image_connectedComponentIn`; vendored `step_A_exists_bounded`, `step_B_bounded_unique`, `exists_unbounded_component`, `unbounded_component_unique` |
| §1.6(v) | Surfaces and integrals over surfaces, in `Azurite/Texts/DLMF/Chapter1/Section6Surfaces.lean` | |
| 1.6.45 | `surfaceParam` (`Φ : ℝ × ℝ → ℝ³` on an open `D`) | |
| 1.6.46–1.6.47 | `tangentU`, `tangentV` (`DΦ` applied to the coordinate directions), `tangentU_surfaceParam`, `tangentV_surfaceParam`, `dlmf_1_6_46`, `dlmf_1_6_47`, tangency `hasDerivAt_tangentU`/`hasDerivAt_tangentV` | `hasFDerivAt_pi'`, `partialX_of_hasFDerivAt` (§1.5) |
| §1.6(v) prose | `IsSmoothAt`, `IsSmoothSurface`, normal `dlmf_1_6_v_normal`; area independent of the parametrization `cross_tangent_comp` (`T_u × T_v` scales by `det Dψ`), `surfaceIntegral_comp`, `dlmf_1_6_v_area_reparam`; orientation `IsOrientationPreserving`, `IsOrientationReversing`, `IsOrientable`, `det_pos_or_neg` | `integral_image_eq_integral_abs_det_fderiv_smul`, `ContinuousLinearMap.det_prod_two` (§1.5) |
| 1.6.48–1.6.49 | `surfaceArea`, `dlmf_1_6_48`, `dlmf_1_6_49` (`‖T_u × T_v‖` via the Jacobians `jacobian2`) | |
| 1.6.50 | `sphereParam`, `dlmf_1_6_50` (`ρ² |sin θ|`) | |
| 1.6.51 | `graphParam`, `vnorm_cross_graphParam`, `dlmf_1_6_51` | |
| 1.6.52–1.6.53 | `revolutionXParam`, `revolutionYParam`, `vnorm_cross_revolutionXParam`, `vnorm_cross_revolutionYParam`, `setIntegral_Ioo_prod_angle`, `dlmf_1_6_52`, `dlmf_1_6_53` (parameters `(a, b) × (0, 2π)`) | `integral_prod_mul`, `Measure.prod_restrict` |
| 1.6.54–1.6.55 | `surfaceIntegral`, `fluxIntegral`, `dlmf_1_6_54`, `dlmf_1_6_55`, `fluxIntegral_comp` | |
| 1.6.56 | `dlmf_1_6_56` (both preserving or both reversing: equal), `dlmf_1_6_56_neg` (otherwise: negatives); second parametrization `Φ ∘ ψ` for a one-to-one differentiable change of parameters `ψ` | |
| 1.6.57 | `dlmf_1_6_57` (Stokes for `S = Φ(D)`, `D` bounded by a positively oriented closed piecewise-`C¹` curve `γ`, `Φ` `C²` near `D ∪ γ`, boundary `Φ ∘ γ`; pull-back to Green 1.6.44: `partialX_sub_partialY_pullback`, `lineIntegral2_pullback`, `hasDerivAt_dotProduct`, `dot_fderiv_sub`). Single-chart surfaces only (no gluing of several parametrizations) | `dlmf_1_6_44_nhds` (§1.6(iv)), `ContDiffAt.isSymmSndFDerivAt` |
| 1.6.58 | `boxFace`, `boxFlux`, `dlmf_1_6_58` (divergence theorem for boxes `[a, b] ⊂ ℝ³`, outward normals `±eᵢ`) | `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` |
| 1.6.59–1.6.60 | `boxNormalDerivIntegral` (`∬ f ∂g/∂n dA`), `dlmf_1_6_59`, `dlmf_1_6_60` (boxes) | `dlmf_1_6_25` |
| 1.6.58–1.6.60 (general regions) | In `Azurite/Texts/DLMF/Chapter1/Section6Gauss.lean`: `SurfacePiece`, `ClosedSurface` (pieces with cancelling boundary curves), solid angle `ClosedSurface.windingNumber`, `ClosedSurface.flux_eq_integral` (`∬_S F · dS = ∭ (∇ · F) W` for `F ∈ C¹_c`: Newton kernel identity in polar coordinates `integral_newton`, Newton field `div3_newtonField`, Poincaré lemma `curl3_vectorPotential`, Stokes 1.6.57 on each piece, Fubini `SurfacePiece.flux_newtonField`, mollification), `ClosedSurface.BoundsOutward` (`W = 1_V` a.e.), **`dlmf_1_6_58_general`**, **`dlmf_1_6_59_general`**, **`dlmf_1_6_60_general`** (fields `C¹`/`C²` on an open set containing `V̄ ∪ S`). Geometric outward normal ⇒ `BoundsOutward`: see the orientation row | `homeomorphUnitSphereProd`, `Measure.toSphere_apply_univ`, `EuclideanSpace.volume_ball_fin_three`, `HasCompactSupport.hasFDerivAt_convolution_right`, `hasFDerivAt_integral_of_dominated_of_fderiv_le''`, `ContDiffBump.convolution_tendsto_right_of_continuous`, `exists_contDiff_support_eq_eq_one_iff` |
| 1.6.58–1.6.60 (outward orientation) | In `Azurite/Texts/DLMF/Chapter1/Section6GaussOrientation.lean`: `ClosedSurface.OutwardBoundary S V` (`V` bounded, `frontier V = S`, connected interior and exterior, one exterior-to-interior segment crossing `S` once at an interior parameter point against the normal) ⇒ `ClosedSurface.BoundsOutward` (`boundsOutward_of_crossing`). Crossing map `Ψ(τ, p) = Φ(p) − y₀ − τ v` with Jacobian `−v · (T_u × T_v)` (`det_crossDeriv`, `det_eq_triple`), Fubini `SurfacePiece.flux_segField_eq`, inverse function theorem + change of variables ⇒ segment-field flux `−1` (`exists_flux_segField_eq_neg_one`) ⇒ jump `W(y₀ + v) = W(y₀) + 1` (`windingNumber_add_eq_add_one`); surface null (`volume_image`); `W = 0` outside by constancy + decay. **`dlmf_1_6_58_outward`**, **`dlmf_1_6_59_outward`**, **`dlmf_1_6_60_outward`**. Connectedness of interior/exterior is a hypothesis there; `Section6GaussSeparation.lean` derives it via Jordan–Brouwer | `ContDiffAt.toOpenPartialHomeomorph`, `ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero`, `integral_image_eq_integral_abs_det_fderiv_smul`, `setIntegral_prod_swap`, `volume_preserving_piFinSuccAbove`, `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`, `Measure.addHaar_submodule` |
| 1.6.58–1.6.60 (Jordan–Brouwer) | `Section6JordanBrouwer.lean`: `LocallyTwoSided`, `subset_closure_connectedComponentIn` (Lima), `connectedComponentIn_two`, `frontier_connectedComponentIn`, `isPreconnected_of_compl_eq_union`, `IsLocallyGraphAt`/`IsLocallyGraph`, `jordanBrouwer_le_two` (ℝⁿ, n ≥ 2: at most two components, unique unbounded one), `isLocallyGraphAt_of_hasStrictFDerivAt` (regular level sets); `Section6GaussSeparation.lean`: **`ClosedSurface.jordanBrouwer`** (exactly two components, `W = 0` / `±1`), `outwardBoundary_of_isLocallyGraph`, `dlmf_1_6_58_jordanBrouwer`, example `Sphere3.jordanBrouwer` (ledger `docs/jordan_brouwer_plan.md`) | `IsOpen.connectedComponentIn`, `isPreconnected_iff_subset_of_disjoint`, `HasStrictFDerivAt.implicitToOpenPartialHomeomorph`, `isConnected_compl_singleton_of_one_lt_rank`, `Real.injOn_cos`, `Complex.cos_arg` |
| 1.6.58 (examples) | In `Azurite/Texts/DLMF/Chapter1/Section6GaussExamples.lean`: rectangles as Green regions (`Rect`, `Rect.planeInterior_eq`, `Rect.isPositivelyOriented`, `SurfacePiece.ofRect`); the box `Box3.surface` (six affine faces, edges cancel: `Box3.face_closed`; flux = Mathlib's box flux `Box3.surface_flux`; solid angle `1`/`0` via the cut-off point source `cutSource` and Mathlib's box divergence theorem; `Box3.boundsOutward`, `Box3.gauss`); general properties of the solid angle (continuity, local constancy `ClosedSurface.eventually_windingNumber_eq`, constancy on connected sets, decay `exists_abs_windingNumber_le`); the sphere `Sphere3.surface` (one chart, poles and a doubled meridian: `Sphere3.boundaryIntegral_piece`; `W = 1` at the centre, `1` on the ball, `0` outside; `Sphere3.boundsOutward`, `Sphere3.gauss`) | `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`, `Measure.univ_pi_Ioo_ae_eq_Icc`, `volume_preserving_finTwoArrow`, `setIntegral_prod_swap`, `Measure.addHaar_sphere`, `continuousAt_of_dominated` |

### §1.7 Inequalities (`Azurite/Texts/DLMF/Chapter1/Section7.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.7.1 | `dlmf_1_7_1` (Cauchy–Schwarz for finite sums), via `lagrange_identity` (`∑ᵢ∑ⱼ (aᵢbⱼ − aⱼbᵢ)² = 2((∑a²)(∑b²) − (∑ab)²)`) | `Finset.sum_mul_sum` |
| §1.7(i) prose (Cauchy–Schwarz equality) | `dlmf_1_7_1_eq_iff` (equality iff `aⱼ = c bⱼ` for all `j`, **or `b = 0`**: DLMF's wording omits the degenerate case), `dlmf_1_7_1_eq_iff_of_ne` (DLMF's wording, `b ≠ 0`) | |
| §1.7(i) prose (Cauchy–Schwarz converse) | `dlmf_1_7_1_converse` (test `b = √(B/∑a²) a`) | |
| 1.7.2 | `dlmf_1_7_2` (Hölder, `p > 1`, `1/p + 1/q = 1`, `aⱼ, bⱼ ≥ 0`), `holderConjugate_of_one_div` | `Real.inner_le_Lp_mul_Lq_of_nonneg` |
| §1.7(i) prose (Hölder equality) | `dlmf_1_7_2_eq_iff` (iff `aⱼᵖ = c bⱼ^q` for all `j`, or `b = 0`; normalized sequences + equality case of weighted AM–GM), `dlmf_1_7_2_eq_iff_of_ne` | `Real.geom_mean_le_arith_mean2_weighted`, `Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos` |
| §1.7(i) prose (Hölder converse) | `dlmf_1_7_2_converse` (test `bⱼ = (B/∑aᵖ)^{1/q} aⱼ^{p−1}`) | `Real.HolderConjugate.sub_one_mul_conj` |
| 1.7.3 | `dlmf_1_7_3` (Minkowski, `p > 1`) | `Real.Lp_add_le_of_nonneg` |
| §1.7(i) prose (Minkowski equality, reverse for `0 < p < 1`) | `dlmf_1_7_3_eq_iff`, `dlmf_1_7_3_eq_iff_of_ne`, `dlmf_1_7_3_reverse`, `dlmf_1_7_3_reverse_eq_iff`, `dlmf_1_7_3_reverse_eq_iff_of_ne`; one argument for both: `lpSum`, `sum_strictConvexOn` (termwise Jensen with equality case), `minkowski_aux` (`a + b = (α + β)(λ a/α + μ b/β)`, `σ tᵖ` strictly convex with `σ = ±1`), `lpSum_add_eq_iff` | `strictConvexOn_rpow`, `Real.strictConcaveOn_rpow`, `Finset.sum_eq_sum_iff_of_le` |
| 1.7.4 | `eIoo` (interval with endpoints in `[−∞, +∞]`), `dlmf_1_7_4`; general measure: `sq_integral_mul_le` (`∫ (f − t g)² ≥ 0`, `integral_sub_mul_sq`) | |
| §1.7(ii) prose (Cauchy–Schwarz equality) | `dlmf_1_7_4_eq_iff` (`A f = B g` a.e., `A`, `B` not both zero; general `sq_integral_mul_eq_iff`), `dlmf_1_7_4_eq_iff_of_continuousOn` (for every `x` in `(a, b)`: `ae_eIoo_iff_forall`) | `Measure.eqOn_open_of_ae_eq` |
| 1.7.5 | `dlmf_1_7_5`; general: `integral_mul_le_and_eq_iff` (normalized Young `young_rpow`, integrated) | `Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos`, `integral_eq_zero_iff_of_nonneg_ae` |
| §1.7(ii) prose (Hölder equality) | `dlmf_1_7_5_eq_iff` (`A fᵖ = B g^q` a.e.), `dlmf_1_7_5_eq_iff_of_continuousOn` | |
| 1.7.6 | `dlmf_1_7_6`; general: `lpInt`, `lpInt_add_le`, `minkowski_integral_aux` (pointwise strict convexity integrated), `integrable_rpow_add` (`(x + y)ᵖ ≤ 2ᵖ(xᵖ + yᵖ)`) | `strictConvexOn_rpow` |
| §1.7(ii) prose (Minkowski equality, reverse for `0 < p < 1`) | `dlmf_1_7_6_eq_iff`, `dlmf_1_7_6_eq_iff_of_continuousOn`, `dlmf_1_7_6_reverse` (general `lpInt_add_ge`), `dlmf_1_7_6_reverse_eq_iff`, `dlmf_1_7_6_reverse_eq_iff_of_continuousOn`; general `lpInt_add_eq_iff` | `Real.strictConcaveOn_rpow` |
| 1.7.7 | `dlmf_1_7_7` (`H ≤ G ≤ A`, positive `aⱼ`), `dlmf_1_7_7_harmMean_eq_iff`, `dlmf_1_7_7_geomMean_eq_iff` (equality iff all equal); from 1.7.9 at `r = −1, 0, 1` with equal weights, `powerMean_uniform_zero` | `Real.finsetProd_rpow` |
| 1.7.8 | `dlmf_1_7_8` (`min ≤ M(r) ≤ max`, `r ≠ 0`), `dlmf_1_7_8_eq_sup'_iff`, `dlmf_1_7_8_eq_inf'_iff`, `dlmf_1_7_8_eq_iff` (DLMF's combined equality case); via `powerMean_le_sup'`, `inf'_le_powerMean` (monotonicity + limits 1.2.23–1.2.24) | |
| 1.7.9 | `powerMean` (`M(r)` for all real `r`, `M(0) = ∏ aⱼ^{pⱼ}`), `dlmf_1_7_9`, `dlmf_1_7_9_eq_iff` (equality iff all equal, or `s ≤ 0` and some `aⱼ = 0`); `powerMean_mono` from `powerMean_le_of_pos` (strict Jensen for `x^{s/r}`), `powerMean_zero_le` (weighted AM–GM), `powerMean_neg` (reciprocals), `powerMean_eq_zero_of_nonpos` | `StrictConvexOn.map_sum_eq_iff`, `ConvexOn.map_sum_le`, `Real.geom_mean_eq_arith_mean_weighted_iff_of_pos` |
| 1.7.10 | `dlmf_1_7_10` (`φ` convex on `(a, b)`, endpoints in `[−∞, +∞]`, `φ ∘ f` integrable); general `convexOn_intervalIntegral_le` (open convex set), `exists_affine_le_of_convexOn` (supporting line), `exists_mem_Icc_le_intervalIntegral` | `ConvexOn.slope_mono_adjacent`, `intervalIntegral.intervalIntegral_pos_of_pos_on` |
| 1.7.11 | `dlmf_1_7_11` (`≤`), `dlmf_1_7_11_lt` (strict unless `f` a.e. constant; **DLMF prints `<` unconditionally, false for constant `f`**), `dlmf_1_7_11_eq_iff` | `StrictConvexOn.ae_eq_const_or_map_average_lt`, `strictConvexOn_exp` |

### §1.8 Fourier Series (`Azurite/Texts/DLMF/Chapter1/Section8.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.8.1 | `dlmf_1_8_1` (continuous `2π`-periodic `f` with summable `cₙ`: pointwise `HasSum` of `aₙ cos nx + bₙ sin nx` to `f(x) − ½a₀`; DLMF's series is formal) | `HasSum.nat_add_neg`, `hasSum_nat_add_iff'` |
| 1.8.2 | `fourierA`, `fourierB`, `dlmf_1_8_2_a`, `dlmf_1_8_2_b` | |
| §1.8(i) prose (even/odd) | `dlmf_1_8_i_even` (`bₙ = 0`), `dlmf_1_8_i_odd` (`aₙ = 0`) | `intervalIntegral.integral_comp_neg` |
| 1.8.3 | `dlmf_1_8_3` (pointwise `HasSum` of `cₙ e^{inx}`), `fourierCoeff_lift_eq` | `has_pointwise_sum_fourier_series_of_summable`, `Continuous.quotient_liftOn'` |
| 1.8.4 | `fourierC`, `dlmf_1_8_4`, `fourierC_eq_fourierCoeffOn`; relations `fourierC_natCast`, `fourierC_neg_natCast`, `fourierC_zero` | `fourierCoeffOn_eq_integral`, `fourier_coe_apply` |
| 1.8.5 | `dlmf_1_8_5` (from 1.8.6_1 with `g = f`) | `Complex.hasSum_ofReal` |
| 1.8.6 | `dlmf_1_8_6` | `hasSum_sq_fourierCoeffOn` |
| 1.8.6_1 | `dlmf_1_8_6_1`, `fourier_pair_mul_conj` | |
| 1.8.6_2 | `dlmf_1_8_6_2` (polarization `four_mul_mul_conj`, linearity `fourierC_add_mul`) | |
| 1.8.7 | `dlmf_1_8_7` (`aₙ, bₙ, c±ₙ = o(n⁻ᵐ)` for a chain of right derivatives ending in an integrable `f⁽ᵐ⁾`), `fourierC_eq_div_of_hasDerivWithinAt`, `fourierC_iterate`, `isLittleO_of_tendsto_pow_mul` | `fourierCoeffOn_of_hasDeriv_right` |
| §1.8(i) prose (uniqueness) | `dlmf_1_8_i_uniqueness`, `dlmf_1_8_i_uniqueness_ab`, `eq_zero_of_fourierC_eq_zero`, `memLp_of_continuous` | `Measure.eqOn_open_of_ae_eq`, `toIocMod_mem_Ioc` |
| 1.8.8 | `lebesgueConst`, `dlmf_1_8_8` | |
| 1.8.9 | `dlmf_1_8_9` (`IsEquivalent`); `lebesgueConst_bounds`, `inv_sin_sub_inv_le_one`, `sincAbs_bounds`, `piece_lower`, `piece_upper`, `integral_abs_sin_period` | `Real.sin_ge_sub_cube`, `Real.mul_le_sin`, `log_add_one_le_harmonic`, `harmonic_le_one_add_log`, `Real.isLittleO_const_log_atTop` |
| 1.8.10 | `dlmf_1_8_10`, `dlmf_1_8_10_atBot`, `tendsto_intervalIntegral_mul_exp_cocompact` | `Real.tendsto_integral_exp_smul_cocompact` |
| 1.8.11 | `fourierPartialSum`, `dlmf_1_8_11` (Dirichlet: partial sums → `½f(x−) + ½f(x+)` for `f` periodic, integrable on a period, with one-sided derivatives at `x` based at `f(x±)`; no finiteness of discontinuities needed); `halfDirichlet`, `two_mul_halfDirichlet_mul_sin`, `integral_halfDirichlet`, `fourierPartialSum_eq_integral`, `fourierPartialSum_eq_fold`, `intervalIntegrable_dirichlet_quotient`, `tendsto_integral_mul_sin` | `intervalIntegral.integral_comp_add_right`, `Function.Periodic.intervalIntegral_add_eq`, `mem_nhdsGT_iff_exists_Ioo_subset` |
| §1.8(ii) prose (non-uniform at jumps) | `dlmf_1_8_ii_nonuniform` (uniform convergence near `x` to a limit equal to `f` off `x` forces `f(x−) = f(x+)`) | `TendstoUniformlyOn.continuousOn` |
| 1.8.12 | `dlmf_1_8_12` (all real `x`; `f` periodic and square-integrable on a period), `hasSum_integral_of_mem` (Parseval 1.8.6_1 against `orientedIndicator`), `fourierA_orientedIndicator`, `fourierB_orientedIndicator` | `setIntegral_indicator` |
| §1.8(iii) prose (termwise differentiation) | `dlmf_1_8_iii_deriv` (`f ∈ C²` periodic: `f′(x) = ∑ n (bₙ cos nx − aₙ sin nx)`); `fourierC_deriv`, `fourierA_deriv`, `fourierB_deriv`, `periodic_deriv` | `Summable.of_norm_bounded_eventually`, `Real.summable_one_div_int_pow`, `intervalIntegral.integral_deriv_eq_sub` |
| 1.8.13 | moved by DLMF to 1.8.6_1 (`dlmf_1_8_6_1`) | |
| 1.8.14 | In `Azurite/Texts/DLMF/Chapter1/Section8Poisson.lean`: `dlmf_1_8_14` (DLMF hypotheses `f ∈ C²`, `f`, `f″` integrable; both series converge); `norm_le_integral_add`, `norm_deriv_le_integral` (weight `6(t−a)(a+1−t)`), `poisson_aux` (`f′` integrable, translates summable on compacts), `summable_integral_norm_Ioc`, `norm_fourier_le` | `Real.tsum_eq_tsum_fourier`, `Real.fourier_deriv`, `Real.integrable_of_summable_norm_Icc`, `hasSum_integral_iUnion` |
| §1.8(iv) prose (1.14.1 form) | `dlmf_1_8_iv_fourier` (integral `= √(2π) 𝓕(f)(−2πn)`) | |
| 1.8.15 | `dlmf_1_8_15` (continuous, bounded variation, integrable on `[0, ∞)`; right series via partial sums); Jordan's test: `dirichlet1`, `abs_integral_dirichlet1_le`, `tendsto_integral_mul_sin_real`, `tendsto_integral_monotone_mul_dirichlet1`, `tendsto_integral_bv_mul_dirichlet1`, `abs_integral_bv_mul_dirichlet1_le`; pieces `integral_piece_eq`, `tendsto_piece`, `abs_piece_le`, `hasSum_pieces`, `integral_mul_dirichlet1_eq` | `exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn` (second mean value theorem), `variationOnFromTo.monotoneOn`, `variationOnFromTo.sub_self_monotoneOn`, `eVariationOn.comp_le_of_monotoneOn`, `tendsto_tsum_of_dominated_convergence`, `intervalIntegral_tendsto_integral_Ioi` |
| 1.8.16 | `dlmf_1_8_16` (`ℜω > 0`, complex `x`) | `Complex.tsum_exp_neg_quadratic`, `summable_jacobiTheta₂_term_iff`, `Complex.inv_cpow` |

### §1.9 Calculus of a Complex Variable (`Azurite/Texts/DLMF/Chapter1/Section9.lean`, `Section9Integration.lean`, `Section9CauchyJordan.lean`, `Section9Conformal.lean`, `Section9Series.lean`, `Section9Limits.lean`, `Section9PowerSeries.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.9.1–1.9.2 | `dlmf_1_9_1` (`z = ℜz + iℑz`, `i² = −1`), `dlmf_1_9_2` | `Complex.re_add_im`, `Complex.I_sq` |
| 1.9.3–1.9.4 | `dlmf_1_9_3`, `dlmf_1_9_4` | `Complex.norm_mul_cos_arg`, `Complex.norm_add_mul_I` |
| 1.9.5–1.9.6 | `dlmf_1_9_5_first`/`_second`/`_third`/`_fourth` (quadrants; real axis included in the 1st/2nd, imaginary axis excluded), `dlmf_1_9_6`; `arg_eq_arctan_of_re_pos`, `arcsin_div_sqrt_eq_arctan` | `Complex.tan_arg`, `Real.arctan_tan`, `Complex.arg_of_re_neg_of_im_nonneg` |
| 1.9.7 | `IsPhase`, `dlmf_1_9_7` (phases `= ph z + 2nπ`), `dlmf_1_9_7_principal_isPhase`, `dlmf_1_9_7_principal_range`, `dlmf_1_9_7_principal_unique`, `dlmf_1_9_7_continuousAt`, `dlmf_1_9_7_negative_axis` (value `π`, limit `−π` from below) | `Complex.exp_eq_exp_iff_exists_int`, `Complex.continuousAt_arg`, `Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero` |
| 1.9.8–1.9.12 | `dlmf_1_9_8` … `dlmf_1_9_12` | `Complex.abs_re_le_norm`, `Complex.exp_mul_I`, `Complex.norm_conj` |
| 1.9.13 | `dlmf_1_9_13` (general phases), `dlmf_1_9_13_principal` (`ph z ≠ π`) | `Complex.arg_conj`, `Complex.exp_conj` |
| 1.9.14–1.9.17, 1.9.19 | `dlmf_1_9_14` … `dlmf_1_9_17`, `dlmf_1_9_19` | `norm_mul`, `norm_div` |
| 1.9.18, 1.9.20 | `dlmf_1_9_18`, `dlmf_1_9_20` (general phases); `_principal` (up to `2nπ`), `_principal_counterexample` | |
| 1.9.21 | `dlmf_1_9_21` (even/odd binomial sums with sign `(−1)^⌊k/2⌋`), `re_I_pow`, `im_I_pow` | `add_pow` |
| 1.9.22 | `dlmf_1_9_22` (De Moivre, `n ∈ ℤ`) | `Complex.exp_int_mul` |
| 1.9.23 | `dlmf_1_9_23` | `abs_norm_sub_norm_le`, `norm_add_le` |
| §1.9(ii) prose (continuity) | `dlmf_1_9_ii_continuousAt`, `dlmf_1_9_ii_continuousAt₂` (two variables), `dlmf_1_9_ii_continuousOn` (on a region) | `Metric.continuousAt_iff`, `Metric.continuousOn_iff` |
| §1.9(ii) prose (point sets) | `dlmf_1_9_ii_isOpen`, `IsLimitPoint`, `isLimitPoint_iff_accPt`, `dlmf_1_9_ii_limitPoint_infinite`, `dlmf_1_9_ii_closure`; `PolygonallyJoined` (chain of segments), `dlmf_1_9_ii_domain` (open: connected ⇔ polygonally connected); `dlmf_1_9_ii_boundary`, `dlmf_1_9_ii_closed_domain`, `IsRegion`, `dlmf_1_9_ii_interior_points` | `closure_eq_self_union_derivedSet`, `IsPreconnected.induction₂'`, `Convex.isPathConnected`, `frontier_eq_closure_inter_closure` |
| 1.9.24 | `dlmf_1_9_24`, `dlmf_1_9_ii_continuousAt_of_differentiableAt` | `hasDerivAt_iff_tendsto_slope_zero` |
| 1.9.25 | `dlmf_1_9_25`, `hasDerivAt_partials`, `hasDerivAt_horizontal`, `hasDerivAt_vertical`; converse `dlmf_1_9_25_converse` (needs only `∂u/∂x`, `∂v/∂x` continuous) | `HasDerivAt.comp_ofReal`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `hasDerivAt_iff_isLittleO_nhds_zero` |
| §1.9(ii) prose (analyticity) | `dlmf_1_9_ii_analyticAt`, `dlmf_1_9_ii_entire`, `dlmf_1_9_ii_iterate_deriv` | `analyticAt_iff_eventually_differentiableAt`, `DifferentiableOn.deriv` |
| 1.9.26 | `dlmf_1_9_26` (`u` and `v`), `laplace_re` | `Filter.EventuallyEq.deriv_eq` |
| 1.9.27 | `dlmf_1_9_27` (`u` and `v`, `r > 0`), `laplace_polar_re` | |
| §1.9(iii) arcs and contours | `IsArc`, `IsContour`, `IsSimpleContour`, `IsSimpleClosedContour` (`Section9Integration.lean`); `IsArc.isContour`, `IsContour.nonempty_closedPiecewiseC1`, `IsSimpleClosedContour.isJordanCurve` | `JordanCurve.ClosedPiecewiseC1`, `JordanCurve.IsJordanCurve` |
| 1.9.28 | `contourIntegral`, `dlmf_1_9_28` (`z` differentiable off a countable set), `ClosedPiecewiseC1.contourIntegral_eq` (piecewise = single integral); infinite-integral remark: `ContourConvergesAtTop`/`AtBot`/`Left`/`Right`, `contourConvergesAtTop_of_integrableOn`, `contourConvergesAtBot_of_integrableOn`, `contourConvergesLeft_of_intervalIntegrable`, `contourConvergesRight_of_intervalIntegrable`, `contourConvergesAtTop_exp_neg` | `intervalIntegral.sum_integral_adjacent_intervals` |
| §1.9(iii) Jordan curve theorem | `dlmf_1_9_iii_jordan` (interior/exterior open, connected, disjoint, cover the complement, bounded/unbounded, frontier = `C`; continuity suffices), `frontier_connectedComponentIn_jordan` | vendored `JordanCurve.component_boundary_eq` |
| 1.9.29 | `dlmf_1_9_29_jordan` (DLMF's hypotheses: simple closed contour, `f` continuous on interior ∪ `C`, analytic inside; `Section9CauchyJordan.lean` — smooth approximation + Lipschitz cutoff + Green + Minkowski bound `exists_volume_thickening_le`); `dlmf_1_9_29` (any closed piecewise-`C¹` curve, `f` analytic on an open set ⊇ interior ∪ `C`); homology form `ClosedPiecewiseC1.contourIntegral_eq_zero` (`windingSupport`) | `JordanCurve.contourIntegral_eq_integral_dbar'`, `exists_contDiff_support_eq_eq_one_iff` |
| 1.9.30 | `dlmf_1_9_30_jordan` (DLMF's hypotheses), `dlmf_1_9_30` (positively oriented, analytic neighbourhood); homology form `contourIntegral_div_sub` | `differentiableOn_dslope`, `JordanCurve.contourIntegral_inv_eq` |
| 1.9.31 | `dlmf_1_9_31_jordan` (DLMF's hypotheses), `dlmf_1_9_31` (all `n ≥ 0`, analytic neighbourhood); homology form `contourIntegral_div_sub_pow`, `iteratedDeriv_succ_eq_dslope`, `contourIntegral_inv_pow_eq_zero` | `iteratedDeriv_fun_mul`, `sub_smul_dslope` |
| §1.9(iii) Liouville | `dlmf_1_9_iii_liouville` | `Differentiable.exists_const_forall_eq_of_bounded` |
| 1.9.32 | `dlmf_1_9_32` (`𝒩(C, z₀) = windingNumber ∈ ℤ`), `dlmf_1_9_32_simple` (1 inside, 0 outside), `dlmf_1_9_iii_orientation` | `JordanCurve.isPositivelyOriented_or_isNegativelyOriented` |
| 1.9.33 | `dlmf_1_9_33` | `InnerProductSpace.HarmonicOnNhd.circleAverage_eq` |
| 1.9.34 | `poissonIntegral`, `dlmf_1_9_34` (polar form), `dlmf_1_9_34_harmonic`, `dlmf_1_9_34_tendsto` (boundary values) | `poissonKernel`, `analyticOnNhd_circleAverage_herglotzRieszKernel_smul`, `HarmonicOnNhd.circleAverage_poissonKernel_smul`, `AnalyticAt.harmonicAt_re` |
| 1.9.35 | `diskAtInfty`, `dlmf_1_9_35` (neighbourhood basis of `∞` in `OnePoint ℂ`), `diskAtInfty_mem_nhds` (`Section9Conformal.lean`) | `OnePoint.hasBasis_nhds_infty` |
| 1.9.36 | `dlmf_1_9_36` (as limits `w → ∞`, `cobounded ℂ`), `tendsto_coe_nhds_infty_iff` | `tendsto_add_const_cobounded` |
| 1.9.37 | `dlmf_1_9_37` (`z ≠ 0`), `dlmf_1_9_37_infty` (`∞·∞`) | `tendsto_mul_left_cobounded`, `Tendsto.atTop_mul_atTop₀` |
| 1.9.38 | `dlmf_1_9_38` | `tendsto_inv₀_cobounded` |
| 1.9.39 | `dlmf_1_9_39` | `tendsto_inv₀_nhdsNE_zero` |
| §1.9(iv) analytic at `∞` | `invChart`, `AnalyticAtInfty`, `derivInfty`, `AnalyticAtInfty.tendsto` | |
| §1.9(iv) conformal transformation | `tangentAngle`, `dlmf_1_9_iv_conformal` (signed tangent angle preserved), `dlmf_1_9_iv_conformalAt`, `dlmf_1_9_iv_linear` | `Complex.arg_mul_coe_angle`, `DifferentiableAt.conformalAt` |
| 1.9.40 | `mobius`, `mobiusExt` (on `OnePoint ℂ`) | `OnePoint.elim` |
| 1.9.41 | `dlmf_1_9_41` (values and limits), `tendsto_mobius_pole`, `tendsto_mobius_infty` | `Tendsto.pos_mul_atTop` |
| 1.9.42 | `dlmf_1_9_42` | `HasDerivAt.div` |
| 1.9.43 | `dlmf_1_9_43` (+ analytic at `∞`), `invChart_mobius` | |
| 1.9.44 | `dlmf_1_9_44`, `dlmf_1_9_44_left`, `mobiusExt_leftInverse` | |
| §1.9(iv) bilinear prose | `dlmf_1_9_iv_bilinear` (bijective, continuous both ways on `ℂ ∪ {∞}`, conformal at finite points, `∞`, and the pole), `continuous_mobiusExt` | `OnePoint.continuous_iff`, `continuousAt_iff_punctured_nhds` |
| 1.9.45 | `crossRatio`, `dlmf_1_9_45` (invariance, finite points), `dlmf_1_9_45_infty` (limiting form `z₄ → ∞`), `mobius_sub_mobius`; on `ℂ ∪ {∞}`: `crossRatioExt` (homogeneous coordinates), `crossRatioExt_coe`, `crossRatioExt_infty₁`–`₄`, `dlmf_1_9_45_limits`, `dlmf_1_9_45_ext` (invariance for all points incl. the pole and `∞`) | |
| §1.9(v) sequences | `dlmf_1_9_v_tendsto_iff`, `dlmf_1_9_v_converges_iff` (`Section9Series.lean`) | `Complex.re_add_im` |
| §1.9(v) series | `partialSum`, `SeriesConverges` (DLMF: partial sums, not Mathlib's unconditional `Summable`), `SeriesDiverges`, `SeriesConvergesAbsolutely` (`seriesConvergesAbsolutely_iff`: = `Summable ‖zₙ‖`), `dlmf_1_9_v_absolutely`, `SeriesConverges.tendsto_zero` | `hasSum_iff_tendsto_nat_of_nonneg`, `Summable.of_norm` |
| §1.9(v) root and ratio tests | `dlmf_1_9_v_root_lt`, `dlmf_1_9_v_root_gt`, `dlmf_1_9_v_ratio_lt` (`zₙ ≠ 0` eventually), `dlmf_1_9_v_ratio_gt` (divergence absolute and outright) | `summable_of_ratio_test_tendsto_lt_one`, `summable_geometric_of_lt_one` |
| 1.9.46 | `ConvergesPointwiseOn`, `dlmf_1_9_46_of_uniform` | `TendstoUniformlyOn.tendsto_at` |
| 1.9.47 | `dlmf_1_9_47`, `SeriesConvergesUniformlyOn` | `Metric.tendstoUniformlyOn_iff` |
| §1.9(v) Weierstrass `M`-test | `dlmf_1_9_v_Mtest` | `tendstoUniformlyOn_tsum_nat` |
| §1.9(v) doubly-infinite series | `doublePartialSum`, `DoubleSeriesConverges`, `DoubleSeriesConvergesUniformlyOn`, `dlmf_1_9_v_doubly`, `dlmf_1_9_v_doubly_uniform`, `doublePartialSum_eq`, `uniformCauchySeqOn_of_split` | `UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto` |
| §1.9(vi) circle of convergence | `psum`, `pradius` (`Section9PowerSeries.lean`), `dlmf_1_9_vi_converges`, `dlmf_1_9_vi_diverges`, `dlmf_1_9_vi_uniform`, `dlmf_1_9_vi_analytic` | `FormalMultilinearSeries.ofScalars`, `summable_norm_mul_pow`, `le_radius_of_tendsto` |
| 1.9.48 | `dlmf_1_9_48` | |
| 1.9.49 | `dlmf_1_9_49` (Cauchy–Hadamard) | `FormalMultilinearSeries.radius_eq_liminf` |
| 1.9.50 | `dlmf_1_9_50` | |
| 1.9.51 | `dlmf_1_9_51` (absolutely convergent), `dlmf_1_9_51_psum` (inside both circles) | `tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm` |
| 1.9.52 | `cauchyCoeff` | |
| 1.9.53–1.9.54 | `dlmf_1_9_54` (`a₀ ≠ 0`, small `|z|`), `pradius_recipCoeff_pos`, `cauchyCoeff_recipCoeff` | |
| 1.9.55 | `dlmf_1_9_55` | |
| 1.9.56 | `recipCoeff`, `dlmf_1_9_56` | |
| 1.9.57 | `dlmf_1_9_57` (`a₀ = 1`, principal log), `exists_ball_slitPlane`, `cauchyCoeff_logCoeff` | `Complex.hasDerivAt_log`, `IsOpen.eqOn_of_deriv_eq` |
| 1.9.58 | `dlmf_1_9_58` | |
| 1.9.59 | `logCoeff`, `dlmf_1_9_59` (all `n ≥ 1`) | |
| 1.9.60 | `dlmf_1_9_60` (principal power), `cauchyCoeff_powCoeff` | `IsOpen.is_const_of_deriv_eq_zero`, `cpow_def_of_ne_zero` |
| 1.9.61 | `dlmf_1_9_61` | |
| 1.9.62 | `powCoeff`, `dlmf_1_9_62` | |
| 1.9.63 | `dlmf_1_9_63` (`Nat.ascFactorial` for `(n+1)_m`), `hasDerivAt_psum`, `dcoeff`, `le_pradius_dcoeff`, `iterate_dcoeff_apply` | `hasDerivAt_tsum_of_isPreconnected` |
| §1.9(vi) coefficient growth | `norm_le_of_recursion`, `pradius_pos_of_bound`, `exists_coeff_bound` | |
| 1.9.64 | `DoubleSeqConverges`, `doubleSeqConverges_iff` (`Section9Limits.lean`) | `Metric.tendsto_atTop` |
| 1.9.65 | `dlmf_1_9_65`, `dlmf_1_9_65_swap` (inner limits exist ⇒ repeated limits exist and equal) | `le_of_tendsto` |
| 1.9.66 | `doubleSeriesPartial`, `DoubleSeriesConvergesTo`, `DoubleSeriesConvergesAbsolutely` | |
| 1.9.67 | `dlmf_1_9_67`, `summable_norm_of_doubleSeriesConvergesAbsolutely`, `tendsto_range_product` | `summable_of_sum_le`, `HasSum.prod_fiberwise`, `Summable.prod_factor` |
| 1.9.68 | `dlmf_1_9_68` (finite contour `z : [a, b] → D`, continuous, integrable `z′`) | `TendstoUniformlyOn.continuousOn`, `intervalIntegral.integral_finsetSum` |
| 1.9.69–1.9.70 | `dlmf_1_9_69_iff_70` (the conditions coincide) | `lintegral_tsum` |
| 1.9.71 | `dlmf_1_9_71` (`eIoo a b`, `EReal` endpoints) | `integral_tsum`, `ae_lt_top'` |

### §1.10 Functions of a Complex Variable (`Azurite/Texts/DLMF/Chapter1/Section10.lean`, `Section10Continuation.lean`, `Section10Laurent.lean`, `Section10Bloch.lean`, `Section10Schottky.lean`, `Section10Picard.lean`, `Section10Residue.lean`, `Section10MaxModulus.lean`, `Section10Multivalued.lean`, `Section10Inverse.lean`, `Section10ContourIntegrals.lean`, `Section10Products.lean`, `Section10PartialFractions.lean`, `Section10Generating.lean`)

| DLMF | Azurite | Mathlib |
|---|---|---|
| 1.10.1 | `dlmf_1_10_1`, `dlmf_1_10_1_radius` (radius `≥ R`) | `Complex.hasSum_taylorSeries_on_eball` |
| 1.10.2 | `dlmf_1_10_2` | `NormedSpace.expSeries_div_hasSum_exp` |
| 1.10.3 | `dlmf_1_10_3` | `Complex.hasSum_taylorSeries_log` |
| 1.10.4 | `dlmf_1_10_4`, `ringChoose_eq_ascPochhammer` | `one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero` |
| §1.10(i) zeros | `IsZeroOfOrder`, `IsSimpleZero`, `isZeroOfOrder_iff_analyticOrderAt`, `isZeroOfOrder_iff_exists`, `isSimpleZero_iff` | `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`, `AnalyticAt.analyticOrderAt_eq_natCast` |
| §1.10(ii) identity theorem | `dlmf_1_10_ii_identity` (limit point), `dlmf_1_10_ii_identity_arc` (arc), `accPt_arc` (`Section10Continuation.lean`) | `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` |
| §1.10(ii) continuation | `IsAnalyticContinuation`, `IsAnalyticContinuation.unique`, `IsContinuationAlong` | |
| §1.10(ii) functional equations | `dlmf_1_10_ii_functional` (real-segment identity ⇒ identity on a connected domain), `dlmf_1_10_ii_functional₂` (two variables), `exp_add_of_real` | `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` |
| 1.10.5 | `dlmf_1_10_5` (Schwarz reflection; `Ω ∪ L ∪ conj Ω` open), `schwarzReflection`, `rectBoundary_split` | `isConservativeOn_and_continuousOn_iff_isDifferentiableOn` (Morera), `integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`, `HasDerivAt.conj_conj` |
| 1.10.6 | `annulus`, `dlmf_1_10_6` (doubly-infinite series), `hasSum_laurent`, `two_pi_I_mul_eq_annulus`, `hasSum_inner_laurent`; `dlmf_1_10_6_uniform`, `dlmf_1_10_6_compact` (uniform/absolute on compacts) (`Section10Laurent.lean`) | `circleIntegral_eq_of_differentiable_on_annulus_off_countable`, `hasSum_two_pi_I_cauchyPowerSeries_integral` |
| 1.10.7 | `laurentCoeff`, `laurentCoeff_eq` (independent of `r`), `norm_laurentCoeff_le` | `circleIntegral.norm_integral_le_of_norm_le_const` |
| §1.10(iii) singularities | `IsIsolatedSingularity`, `IsRemovableSingularity`, `IsPoleOfOrder`, `IsPole`, `IsEssentialSingularity`, `isPole_iff`, `singularity_trichotomy`, `IsRemovableSingularity.hasSum`, `isRemovableSingularity_of_tendsto`, `sin_div_removable`, `residue`, `residue_eq`, `IsMeromorphicDLMF`, `…AtInfty` | `hasDerivAt_iff_tendsto_slope` |
| §1.10(iii) Picard's theorem | `dlmf_1_10_iii_picard` (at most one omitted value near an isolated essential singularity), `dlmf_1_10_iii_picard_infinite` (every other value taken infinitely often), `little_picard`; via `bloch` (`Section10Bloch.lean`), `schottky` (`Section10Schottky.lean`), `norm_le_chainBound`, `bdd_or_inv_bdd`, `not_essential_of_omits` (`Section10Picard.lean`) | `Complex.norm_le_of_forall_mem_frontier_norm_le`, `Complex.differentiableOn_update_limUnder_of_bddAbove`, `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`, `Differentiable.apply_eq_apply_of_bounded` |
| §1.10(iii) infinitely many poles | `IsEssentialSingularityAtInftyOfPoles`, `IsMeromorphicDLMF.finite_poles`, `exists_pole_norm_gt`, `not_differentiableOn_inv_of_poles` (`Section10Picard.lean`) | `IsCompact.elim_nhds_subcover` |
| 1.10.8 | `dlmf_1_10_8`, `ClosedPiecewiseC1.contourIntegral_eq_sum_residues` (DLMF's hypotheses: boundary continuity, finitely many singularities); `principalPart`, `differentiableOn_principalPart`, `norm_sub_principalPart_le`, `ClosedPiecewiseC1.contourIntegral_principalPart` (`Section10Residue.lean`) | `differentiableOn_update_limUnder_of_bddAbove`, `Complex.differentiableOn_tsum_of_summable_norm` |
| 1.10.9 | `dlmf_1_10_9` (integral form), `dlmf_1_10_9_phase` (`(2π)⁻¹ Δ_C ph f`, any continuous branch), `residue_mul_logDeriv`, `ClosedPiecewiseC1.contourIntegral_mul_logDeriv`, `eq_exp_primitive_mul`, `contourIntegral_logDeriv_eq_phase` | `circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`, `intervalIntegral.integral_hasDerivAt_right`, `intermediate_value_Icc` |
| 1.10.10 | `dlmf_1_10_10` | |
| §1.10(iv) Rouché | `dlmf_1_10_iv_rouche`, `exists_zeros_finset`, `exists_factor_of_analyticOrderAt`, `contourIntegral_logDeriv_eq_card` | `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`, `Set.Infinite.exists_accPt_of_subset_isCompact`, `HasDerivAt.clog` |
| §1.10(v) analytic functions | `dlmf_1_10_v_maxModulus`, `dlmf_1_10_v_boundary` (`Section10MaxModulus.lean`) | `Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`, `Complex.exists_mem_frontier_isMaxOn_norm` |
| §1.10(v) harmonic functions | `dlmf_1_10_v_harmonic`, `dlmf_1_10_v_harmonic_boundary`, `harmonic_eventually_eq_of_isMax` | `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` |
| 1.10.11 | `dlmf_1_10_11`, `dlmf_1_10_11_eq_iff` (equality case) | `Complex.dist_le_div_mul_dist_of_mapsTo_ball`, `Complex.norm_deriv_le_div_of_mapsTo_ball`, `Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'` |
| §1.10(vi) branches, `√z` | `IsBranch`, `sqrtMV`, `sqrtMV_eq`, `dlmf_1_10_vi_sqrt_slit`, `dlmf_1_10_vi_sqrt_upper` (`Section10Multivalued.lean`) | `Complex.cpow`, `Complex.slitPlane` |
| §1.10(vi) branch points | `IsBranchPoint`, `cutNbhd`, `dlmf_1_10_vi_branchPoint_sqrt`, `dlmf_1_10_vi_branchPoints_powPair` | `Complex.exp_eq_one_iff` |
| §1.10(vi) `(1 − z)^α (1 + z)^β` | `powPairMV`, `powPairPrin`, `cutPlanePM1`, `dlmf_1_10_vi_powPair_branch`, `dlmf_1_10_vi_powPair_real` | `starConvex_one_slitPlane` |
| §1.10(vi) continuation | `ClosedPiecewiseC1.dlmf_1_10_vi_continuation`, `…_continuation_mn`, `exists_log_lift`, `log_lift_sub_eq`, `eq_of_mapsTo_countable` | `Cardinal.Real.Icc_countable_iff` |
| 1.10.12 | `dlmf_1_10_12`, `dlmf_1_10_12_unique` (`Section10Inverse.lean`) | `HasStrictFDerivAt.toOpenPartialHomeomorph`, `OpenPartialHomeomorph.hasDerivAt_symm` |
| 1.10.13 | `dlmf_1_10_13`, `inversionCoeff` | `two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable` |
| 1.10.14 | `dlmf_1_10_14`, `lagrangeCoeff`, `hasSum_lagrange` | `circleIntegral.integral_eq_zero_of_hasDerivWithinAt` |
| 1.10.15 | `extPowMV`, `extBranch`, `extBranch_mem_rootMV`, `dlmf_1_10_15_integer` | `AnalyticAt.analyticOrderAt_eq_natCast` |
| 1.10.16–1.10.17 | `dlmf_1_10_16` (all branches of `(w − w₀)^{1/μ}` via `rootMV`) | — |
| 1.10.18 | `dlmf_1_10_18`, `continuousOn_deriv_param`, `hasDerivAt_integral_param_complex` (`Section10ContourIntegrals.lean`) | `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` |
| §1.10(viii) infinite/singular endpoint | `dlmf_1_10_viii_improper`, `IntegralConvergesUniformlyOn`, `upperLimit_atTop`, `upperLimit_nhdsLT` | `TendstoLocallyUniformlyOn.differentiableOn`, `TendstoLocallyUniformlyOn.deriv` |
| 1.10.19 | `dlmf_1_10_19_atTop`, `dlmf_1_10_19_nhdsLT` | `Metric.tendstoUniformlyOn_iff` |
| §1.10(viii) M-test | `dlmf_1_10_viii_Mtest` | `tendsto_integral_filter_of_dominated_convergence` |
| §1.10(ix) convergence | `partialProd`, `InfProdConverges`, `InfProdConvergesAbsolutely`, `InfProdConvergesUniformlyOn`, `InfProdConverges.exists_tendsto`, `dlmf_1_10_ix_log`, `dlmf_1_10_ix_abs`, `InfProdConvergesAbsolutely.infProdConverges` (`Section10Products.lean`) | `Complex.exp_eq_one_iff`, `tendsto_atTop_ciSup` |
| 1.10.20–1.10.21 | `dlmf_1_10_20` (explicit `1 + aₙ ≠ 0`), `dlmf_1_10_ix_Mtest` | `tendstoUniformlyOn_tsum_nat`, `TendstoLocallyUniformlyOn.differentiableOn`, `Complex.norm_log_one_add_half_le_self` |
| 1.10.22 | `dlmf_1_10_22`, `weierstrassProduct`, `weierstrassE`, `norm_weierstrassE_sub_one_le` | `Complex.norm_exp_sub_one_sub_id_le`, `Complex.norm_exp_sub_one_le` |
| 1.10.23 | `dlmf_1_10_23` (`Section10PartialFractions.lean`) | `TendstoLocallyUniformlyOn.differentiableOn` |
| 1.10.24 | `dlmf_1_10_24` | `logDeriv_fun_prod`, `TendstoLocallyUniformlyOn.deriv` |
| 1.10.25 | `dlmf_1_10_25` (extra `‖zₙ‖ → ∞`), `mittagLeffler`, `mittagLeffler_split`, `norm_mlTerm_le` | `differentiableOn_tsum_of_summable_norm`, `circleIntegral.integral_sub_center_inv` |
| 1.10.26–1.10.27 | `dlmf_1_10_27`, `circleIntegral_pow_div_pow` (`Section10Generating.lean`) | `intervalIntegral.hasSum_integral_of_dominated_convergence`, `circleIntegral.integral_sub_zpow_of_ne` |

### §1.11 Zeros of Polynomials (`Azurite/Texts/DLMF/Chapter1/Section11.lean`, `Section11Division.lean`, `Section11LowDegree.lean`, `Section11Roots.lean`, `Section11Stable.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.11.1–1.11.3 | `horner`, `hornerStep`, `horner_top`, `horner_succ`, `dlmf_1_11_2`, `dlmf_1_11_2_poly` (`Section11Division.lean`) | `Finset.sum_range_sub`, `Polynomial.as_sum_range_C_mul_X_pow` |
| 1.11.4 | `dlmf_1_11_4`, `dlmf_1_11_4_poly` | `Polynomial.eval_eq_sum_range` |
| 1.11.5–1.11.6 | `dlmf_1_11_5`, `dlmf_1_11_6`, `horner_shift`, `horner_map` | `Polynomial.derivative_mul` |
| 1.11.7 | `dlmf_1_11_7` (existence and uniqueness) | `EuclideanDomain.div_add_mod`, `Polynomial.degree_mod_lt`, `Polynomial.degree_le_mul_left` |
| §1.11(ii) prose (number of zeros) | `dlmf_1_11_ii_card_roots` (complex coefficients), `dlmf_1_11_ii_card_roots_real` (real coefficients, zeros in `ℂ`) | `IsAlgClosed.card_roots_eq_natDegree`, `IsAlgClosed.card_roots_map_eq_natDegree_of_injective` |
| §1.11(ii) prose (odd/even degree) | `dlmf_1_11_ii_odd`, `dlmf_1_11_ii_even`, `monic_tendsto_atTop`, `exists_root_Ioo_of_mul_neg`, `monic_exists_pos_root` | `tendsto_atTop_of_leadingCoeff_nonneg`, `intermediate_value_Icc`, `comp_neg_X_leadingCoeff_eq` |
| §1.11(ii) prose (Descartes' rule of signs) | `dlmf_1_11_ii_descartes` (bound and **parity**), `dlmf_1_11_ii_descartes_neg` (`f(−z)`, negative zeros); parity proof: `neg_one_pow_signVariations` (lists), `coeffList_head`, `coeffList_getLast`, `neg_one_pow_signVariations_poly`, `sign_eval_zero_eq_sign_leadingCoeff` (IVT), `neg_one_pow_countP_roots_pos`, `signVariations_X_pow_mul`, `nat_mod_two_eq_of_neg_one_pow_eq` | `roots_countP_pos_le_signVariations` (bound only), `List.signVariations_cons_cons_of_ne_zero`, `roots_comp_neg_X`, `Multiset.prod_X_sub_C_dvd_iff_le_roots` |
| 1.11.8 | `tlogF`, `dlmf_1_11_8` (`f(−z)`), `exampleF_coeffList`, `exampleF_neg_coeffList`, `dlmf_1_11_ii_example` (one sign change each; one positive, one negative, six non-real zeros) | `filter_roots_map_range_eq_map_roots` |
| 1.11.11 | `dlmf_1_11_11` (roots, sum, product) (`Section11LowDegree.lean`) | — |
| §1.11(iii) cubic reduction | `cubicP`, `cubicQ`, `dlmf_1_11_iii_cubic_reduce`, `cubic_coeffs_eq_zero` | — |
| 1.11.12 | `cubicD`, `dlmf_1_11_12` (`D = ∏ (wᵢ − wⱼ)²`) | — |
| 1.11.13–1.11.15 | `dlmf_1_11_14`, `cubic_factor`, `dlmf_1_11_15` (`ρ`), `dlmf_1_11_iii_cubic_roots`, `dlmf_1_11_iii_cubic_example` | `Real.cos_pi_div_three`, `Real.sin_pi_div_three`, `Real.rpow_inv_natCast_pow` |
| 1.11.16–1.11.17 | `quarticP`, `quarticQ`, `quarticR`, `dlmf_1_11_16`, `quarticD`, `dlmf_1_11_17` | — |
| 1.11.18–1.11.20 | `dlmf_1_11_19` (resolvent cubic), `dlmf_1_11_20` (sign choice exists), `dlmf_1_11_iii_quartic_example` | — |
| 1.11.21 | `dlmf_1_11_21`, `pow_sub_eq_prod`, `roots_injOn`, `pow_eq_iff_of_prod` (`Section11Roots.lean`) | `X_pow_sub_C_eq_prod`, `Complex.isPrimitiveRoot_exp`, `mul_geom_sum` |
| §1.11(iv) `zⁿ + 1 = 0` | `dlmf_1_11_iv_neg_one` | `Complex.exp_pi_mul_I` |
| 1.11.22–1.11.23 | `dlmf_1_11_23` | `Complex.norm_mul_exp_arg_mul_I`, `Real.rpow_inv_natCast_pow` |
| 1.11.24 | `IsStable` (`Section11Stable.lean`) | — |
| 1.11.25–1.11.26 | `hurwitzD`, `hdet`, `dlmf_1_11_25_one`, `dlmf_1_11_25_two`, `dlmf_1_11_25_three` | `Matrix.det_fin_two`, `Matrix.det_fin_three` |
| §1.11(v) Hurwitz criterion | `dlmf_1_11_v_hurwitz` (full proof): `hurwitz_criterion`, `hStable_routh_iff`, `hdet_succ`, `hpoly_routh`, `exists_rhp_root_iff_of_homotopy`, `exists_root_within`, `norm_le_of_root`, `div_pos_of_hStable`, `isStable_iff_hStable` | `C_leadingCoeff_mul_prod_multiset_X_sub_C`, `Splits.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff`, `Matrix.det_succ_column_zero`, `isClopen_iff` (`ConnectedSpace unitInterval`) |
| §1.11(ii) prose (reciprocals) | `dlmf_1_11_ii_reverse_coeff` (`zⁿ f(1/z)` is `reverse`), `dlmf_1_11_ii_reverse` | `eval₂_reverse_eq_zero_iff`, `coeff_reverse` |
| 1.11.9 | `discriminantOfZeros`, `dlmf_1_11_9` (Mathlib's `discr` = `aₙ^{2n−2} ∏_{j<k}(zⱼ − zₖ)²`), `prod_prod_erase_sub`, `sum_card_Ioi`, `dlmf_1_11_9_complex` | `resultant_deriv`, `resultant_eq_prod_eval`, `eval_multiset_prod_X_sub_C_derivative`, `discr_C` |
| 1.11.10 | `dlmf_1_11_10` (general `k`), `dlmf_1_11_10_sum`, `dlmf_1_11_10_pairs`, `dlmf_1_11_10_prod` | `coeff_eq_esymm_roots_of_card` |

### §1.12 Continued Fractions (`Azurite/Texts/DLMF/Chapter1/Section12.lean`, `Section12Contraction.lean`, `Section12Convergence.lean`, `Section12VanVleck.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.12.1–1.12.3 | `cfw`, `cfConv`, `CfConverges` (notation, approximants, convergence) | — |
| 1.12.4 | `dlmf_1_12_4` (`Cₙ = Aₙ/Bₙ`, under `CfNonzero`), `cfA`, `cfB`, `cfP`, `cfQ` | — |
| 1.12.5–1.12.6 | `dlmf_1_12_5`, `dlmf_1_12_6` | — |
| 1.12.7 | `dlmf_1_12_7` (determinant formula) | `Finset.prod_Icc_succ_top` |
| 1.12.8–1.12.9 | `dlmf_1_12_8`, `dlmf_1_12_9` | — |
| 1.12.10–1.12.14 | `dlmf_1_12_10`, `dlmf_1_12_11`, `dlmf_1_12_12`, `dlmf_1_12_13`, `dlmf_1_12_14` | — |
| 1.12.15–1.12.16 | `dlmf_1_12_15` (`A′ₙ = (∏ d_k)Aₙ`), `dlmf_1_12_16` (same convergents) | — |
| 1.12.17 | `dlmf_1_12_17_one`, `dlmf_1_12_17_two`, `cfD`, `cfD_values` | — |
| 1.12.18–1.12.19 | `dlmf_1_12_18` (`Bₙ = 1`, `Aₙ` = partial sum), `dlmf_1_12_19` | — |
| 1.12.20–1.12.21 | `cfw`, `CfNonzero`, `dlmf_1_12_21`, `dlmf_1_12_21_limits` (`Cₙ(0)`, `Cₙ(∞)` as a limit over `ℂ`) | `tendsto_inv₀_cobounded` |
| 1.12.22 | `dlmf_1_12_22`, `cfPoint`, `convPt`, `cfPoint_eq_iff`, `cramer` (`Section12Contraction.lean`) | `OnePoint` |
| §1.12(iv) contraction/extension | `IsContraction`, `IsExtension`, `dlmf_1_12_iv_even_exists`, `dlmf_1_12_iv_odd_exists`, `convPt_add_two_eq_iff` | — |
| 1.12.23 | `evenA`, `evenB`, `evenScale`, `dlmf_1_12_23_numer`, `dlmf_1_12_23`, `cf_two_step` | — |
| 1.12.24 | `oddA`, `oddB`, `oddScale`, `dlmf_1_12_24_numer`, `dlmf_1_12_24` | — |
| §1.12(v) convergence | `CfConvergent` (`Section12Convergence.lean`) | — |
| 1.12.25 | `dlmf_1_12_25` (Pringsheim), `pringsheim_denom`, `cfNonzero_of_pringsheim` | `summable_of_sum_range_le` |
| 1.12.26–1.12.27 | `dlmf_1_12_27` (sector of the convergents), `VVSector`, `arg_sector_iff`, `vanVleck_tails`; `dlmf_1_12_v_vanVleck_ph` (`|ph C| ≤ π/2`) | `Complex.arg_of_re_nonneg`, `Real.arcsin_lt_arcsin` |
| 1.12.28 (+ even/odd convergence) | `dlmf_1_12_28` (Van Vleck, full proof, `Section12VanVleck.lean`): `posC_even_tendsto`, `posC_odd_tendsto`, `posC_tendsto` (Seidel–Stern), `stern_stolz`, `coeff_tendsto_of_bounded`, `tendsto_of_bounded_power_series` (Vitali, power-series form), `vvFamily`, `vvFamily_sector`, `cfConv_differentiableOn`, `norm_cfConv_le` | `Complex.hasSum_taylorSeries_on_ball`, `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, `tendsto_tsum_of_dominated_convergence`, `tendsto_atTop_ciSup` |

### §1.13 Differential Equations (`Azurite/Texts/DLMF/Chapter1/Section13.lean`, `Section13Primitive.lean`, `Section13Parameter.lean`, `Section13Inhomogeneous.lean`, `Section13Change.lean`, `Section13Products.lean`, `Section13SturmLiouville.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| §1.13(i) simply-connected | `IsSimplyConnectedDLMF` (complement in `OnePoint ℂ` connected), `IsSCDomain`; `windingNumber_eq_zero_of_simplyConnected`, `contourIntegral_eq_zero_of_simplyConnected`, `exists_primitive_of_simplyConnected` (`Section13Primitive.lean`, via polygonal chains: `polygon`, `chainInt_eq_zero_of_closed`, `chainInt_add_segInt`) | `DifferentiableOn.isExactOn_ball`, `IsPreconnected.constant` |
| 1.13.1 | `IsODESolution`, `IsODESolution.analyticOnNhd`, `IsODESolution.linearCombo` | `DifferentiableOn.analyticOnNhd` |
| §1.13(i) existence, uniqueness | `dlmf_1_13_i_exists` (Picard iteration `picard` along chains, `norm_iter_le`, `picardLim_hasDerivAt`), `dlmf_1_13_i_eq_zero`, `dlmf_1_13_i_unique`, `dlmf_1_13_i_infinite` | `image_norm_le_of_norm_deriv_right_le_deriv_boundary`, `hasDerivAt_of_tendstoLocallyUniformlyOn`, `tendstoUniformlyOn_tsum_nat` |
| 1.13.2 | `IsFundamentalPair`, `dlmf_1_13_2` | — |
| 1.13.3 | `dlmf_1_13_3`, `isFundamentalPair_of_wronskian_ne_zero` | — |
| 1.13.4 | `wronskian`, `dlmf_1_13_4` (determinant form); `wronskianN` (`n` arguments), `wronskianN_two` | `Matrix.det_fin_two_of` |
| 1.13.5 | `dlmf_1_13_5` (any primitive), `dlmf_1_13_5_primitive` (normalized at `z₀`), `wronskian_eq_zero_or_ne_zero`, `dlmf_1_13_i_wronskian_const` (`f = 0`); `n`th order: `hasDerivAt_det` (Jacobi), `IsODESolutionN`, `dlmf_1_13_5_orderN`, `dlmf_1_13_5_orderN_general` | `IsOpen.exists_is_const_of_deriv_eq_zero`, `ContinuousMultilinearMap.hasFDerivAt`, `Matrix.det_updateRow_sum` |
| 1.13.6 | `dlmf_1_13_6` (TFAE: fundamental pair, `𝒲 ≠ 0` in `D`, linear independence) | — |
| 1.13.7 | `dlmf_1_13_ii` (`Section13Parameter.lean`; `D` open and connected; analyticity in `z` not needed): `exists_hasDerivAt_param`, `param_bounds`, `param_quot_bounds`, `odeC`, `odeC_quot_sub`, `exists_tendsto_of_dist_le`, `norm_le_along_chain_gronwall` | `norm_le_gronwallBound_of_norm_deriv_right_le`, `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `hasDerivAt_iff_tendsto_slope_zero` |
| 1.13.8 | `IsInhomSolution` (`Section13Inhomogeneous.lean`), `IsInhomSolution.sub`, `IsInhomSolution.add_hom`, `dlmf_1_13_iii_exists_particular`, `dlmf_1_13_iii_exists`, `dlmf_1_13_iii_infinite` | — |
| 1.13.9 | `dlmf_1_13_9`, `dlmf_1_13_9_converse` | — |
| 1.13.10 | `dlmf_1_13_10` (variation of parameters, any primitives) | — |
| 1.13.11–1.13.12 | `dlmf_1_13_11` (`Section13Change.lean`; `ξ = 1/z`) | `hasDerivAt_inv` |
| 1.13.13–1.13.15 | `dlmfH`, `dlmf_1_13_14` (iff, `P′ = f`) | — |
| 1.13.16–1.13.17 | `dlmf_1_13_17_identity`, `dlmf_1_13_17` (iff, `η′ = e^{−P}`) | — |
| 1.13.18–1.13.20 | `schwarzian`, `dlmf_1_13_20` (first form, `q² ż = 1`), `dlmf_1_13_19` (Liouville), `schwarzian_alg`, `sq_mul_deriv_relations` | — |
| 1.13.21–1.13.22 | `dlmf_1_13_21` (Cayley), `dlmf_1_13_22` (inverse), `deriv_comp_three` | `Filter.EventuallyEq.deriv` |
| 1.13.23 | `dlmf_1_13_23` (`Section13Products.lean`), `deriv_three_mul` | — |
| 1.13.24–1.13.25 | `dlmf_1_13_25` (`I ≠ J` in `D`), `dlmf_1_13_25_quotient` (the quotient is `U′V − UV′`) | — |
| §1.13(vi)–(vii) | references only (singularities, closed-form solutions): not formalized | — |
| 1.13.26–1.13.28 | `IsSLSolution`, `UnmixedBC`, `PeriodicBC`, `IsRegularUnmixed`, `IsSLEigenvalue`, `IsSLEigenfunction` (`Section13SturmLiouville.lean`; `p`, `ρ` `C²` and positive on `ℝ`) | — |
| 1.13.29–1.13.31 | `lvT`, `lvX`, `lvW`, `lvU`, `lvQhat`, `lv_identity`, `dlmf_1_13_29`, `isLiouvilleSolution_lvW`, `isSLSolution_lvU`, `IsLiouvilleEigenvalue` | `HasDerivAt.of_local_left_inverse`, `continuousAt_of_monotoneOn_of_image_mem_nhds`, `Continuous.integral_hasStrictDerivAt` |
| §1.13(viii) (i)–(iii) | `dlmf_1_13_viii_eigenvalues_unmixed` (+ `lvBC₁`, `lvBC₂`, `lvBC_ne`, `lv_bc_eq`), `dlmf_1_13_viii_zeros`, `dlmf_1_13_viii_zeros'`, `lv_periodic_iff`, `dlmf_1_13_viii_eigenvalues_periodic` (periodic case needs `p, ρ, p′, ρ′` equal at `a`, `b`) | `Function.Injective.encard_image` |

### §1.14 Integral Transforms (`Azurite/Texts/DLMF/Chapter1/Section14.lean`, `Section14Parseval.lean`, `Section14Inversion.lean`, `Section14CosSin.lean`, `Section14Laplace.lean`, `Section14LaplaceInversion.lean`, `Section14Mellin.lean`, `Section14Hilbert*.lean`, `Section14Stieltjes*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.14.1 | `dlmfFourier`, `dlmfFourier_eq_fourier`, `fourier_eq_dlmfFourier` | `Real.fourier_real_eq_integral_exp_smul` |
| 1.14.2 (+ continuity, decay) | `dlmf_1_14_2`, `dlmf_1_14_i_continuous`, `dlmf_1_14_i_tendsto_zero`, `dlmf_1_14_i_tendsto_atTop`, `dlmf_1_14_i_tendsto_atBot` | `Real.zero_at_infty_fourier`, `continuous_of_dominated` |
| 1.14.3 | `dlmf_1_14_3`, `dlmf_1_14_3'` (`Section14Inversion.lean`; principal value as a limit over `[−R, R]`; `f(u±)` exist by `exists_tendsto_of_bv`): Dirichlet integral `tendsto_sinInt`, Jordan `tendsto_integral_bv_mul_sinc_complex`, `partial_inverse_eq` | `integral_integral_swap`, `exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn`, `variationOnFromTo.monotoneOn` |
| 1.14.4 | `dlmf_1_14_4` (principal value; `C¹` ⇒ locally Lipschitz ⇒ BV) | `ContDiffOn.exists_lipschitzOnWith`, `LipschitzOnWith.locallyBoundedVariationOn` |
| 1.14.5 | `dlmfConv`, `dlmf_1_14_5_integrable`, `dlmf_1_14_5` | `Real.fourier_mul_convolution_eq`, `Integrable.integrable_convolution` |
| 1.14.6 | `dlmf_1_14_6` (`Section14Parseval.lean`), `dlmf_inversion`, `continuous_dlmfConv`, `integrable_dlmfFourier_mul` | `Integrable.fourierInv_fourier_eq` |
| 1.14.7 | `dlmf_1_14_7` | — |
| 1.14.7_5 | `dlmf_1_14_7_5` (polarization) | — |
| 1.14.8 | `dlmf_1_14_8`, `plancherel`, `integrable_and_integral_fourier_of_nonneg`, `continuous_integral_mul_add` | `Real.tendsto_integral_gaussian_smul'`, `VectorFourier.integral_fourierIntegral_smul_eq_flip`, `Lp.instContinuousVAddDomAddAct`, `lintegral_tendsto_of_tendsto_of_monotone` |
| §1.14(i) Poisson | see `dlmf_1_8_14`, `dlmf_1_8_iv_fourier` (§1.8(iv)) | — |
| §1.14(i) uniqueness | `dlmf_1_14_i_unique` | `Continuous.fourierInv_fourier_eq` |
| 1.14.9–1.14.10 | `dlmfFourierCos`, `dlmfFourierSin` (`Section14CosSin.lean`), `evenExt`, `oddExt`, `dlmfFourier_evenExt`, `dlmfFourier_oddExt` | `integral_comp_neg_Ioi` |
| 1.14.11–1.14.12 | `dlmf_1_14_11`, `dlmf_1_14_12` (`u > 0`; limits of `∫₀^R`; from `dlmf_1_14_3`) | — |
| 1.14.13–1.14.16 | `dlmf_1_14_13`, `dlmf_1_14_14`, `dlmf_1_14_15`, `dlmf_1_14_16` (from `dlmf_1_14_7`) | `memLp_two_iff_integrable_sq_norm` |
| 1.14.17–1.14.18 | `laplace`, `ExpGrowth` (`Section14Laplace.lean`; measurable + growth replaces piecewise continuity), `integrableOn_laplace`, `norm_laplace_le`, `analyticOnNhd_laplace`, `hasDerivAt_laplace` | `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `exp_neg_integrableOn_Ioi` |
| 1.14.19 | `dlmf_1_14_19` (filter `comap re atTop`) | — |
| 1.14.20 | `dlmf_1_14_20`, `dlmf_1_14_20_bv`, `dlmf_1_14_20_shift` (`Section14LaplaceInversion.lean`), `laplace_eq_dlmfFourier`, `boundedVariationOn_mul` | `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` |
| 1.14.21–1.14.22 | `dlmf_1_14_21`, `dlmf_1_14_22`, `setIntegral_Ioi_shift` | `integral_add_right_eq_self` |
| 1.14.23 | `dlmf_1_14_23`, `iteratedDeriv_laplace`, `ExpGrowth.pow_mul` | `Real.pow_div_factorial_le_exp` |
| 1.14.24 | `dlmf_1_14_24`, `integrableOn_laplace_div` | `integral_integral_swap`, `integrable_prod_iff'` |
| 1.14.25–1.14.26 | `dlmf_1_14_25`, `dlmf_1_14_26`, `laplace_split` | — |
| 1.14.27–1.14.29 | `dlmf_1_14_27`, `dlmf_1_14_28`, `dlmf_1_14_29`, `ibp_piece`, `ibp_tail` | `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right`, `intervalIntegral_tendsto_integral_Ioi` |
| 1.14.30–1.14.31 | `laplaceConv`, `dlmf_1_14_31` | `integral_convolution` |
| §1.14(iii) uniqueness | `dlmf_1_14_iii_unique`, `eq_zero_of_fourier_eq_zero` | — |
| 1.14.32 | Mathlib `mellin` (`Section14Mellin.lean`), `mellin_eq_integral_exp`, `mellinConvergent_iff_exp`, `mellinLine`, `mellin_eq_dlmfFourier`, `setIntegral_Ioi_zero_eq_exp` | `mellin`, `MellinConvergent`, `integral_image_eq_integral_abs_deriv_smul` |
| §1.14(iv) strip | `dlmf_1_14_iv_analytic`, `hasDerivAt_mellin`, `mellinConvergent_of_re`, `abs_mul_exp_le` (integrability on `(a, b)`, not `O`-bounds) | `hasDerivAt_integral_of_dominated_loc_of_deriv_le` |
| 1.14.33 | `dlmf_1_14_33_atTop`, `dlmf_1_14_33_atBot` | — |
| §1.14(iv) Note | `dlmf_1_14_iv_note` | `mellinConvergent_of_isBigO_rpow` |
| 1.14.34 | `dlmf_1_14_34`, `dlmf_1_14_34'` (from `dlmf_1_14_3`) | `eVariationOn.comp_le_of_antitoneOn` |
| 1.14.35 | `dlmf_1_14_35` | `mellinInv_mellin_eq` |
| a.e. inversion | `fourierInv_fourier_ae`, `mellinInv_mellin_ae`, `mellinInv_mellin_ae_mul`, `integral_fourier_mul` (not in Mathlib) | `ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `HasCompactSupport.toSchwartzMap`, `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` |
| 1.14.36–1.14.37 | `dlmf_1_14_36` (either hypothesis), `dlmf_1_14_36_of_right`, `dlmf_1_14_37` | `integral_integral_swap`, `Integrable.mul_prod`, `integral_comp_mul_left_Ioi` |
| 1.14.38 | `dlmf_1_14_38`, `mellin_conj_of_real` | `Complex.conj_mul'` |
| 1.14.39–1.14.40 | `mellinConv`, `dlmf_1_14_40`, `mellinConv_exp`, `mellinConvergent_mellinConv` | `integral_convolution` |
| 1.14.41 | `HasHilbert`, `hilbert`, `hilbertTrunc`, `hilbertTrunc_eq_pv` (`Section14Hilbert.lean`; PV at `x` and `∞`) | `intervalIntegral.integral_comp_add_left` |
| 1.14.42 | `dlmf_1_14_42` (`f` integrable, continuous at `x`), `tendsto_conjPoisson_sub`, `conjPoisson_eq` | `integrableOn_Ioi_rpow_of_lt` |
| 1.14.43 | `dlmf_1_14_43` (`f` integrable), `tendsto_hilbertTrunc` | `intervalIntegral_tendsto_integral_Ioi` |
| §1.14(v) multiplier | `hasHilbert_dlmfFourier`, `hasHilbert_of_fourier`, `hilbertMultiplier`, `integral_sin_mul_div_eq`, `tendsto_sinInt_mul` | `integral_integral_swap`, `tendsto_integral_filter_of_dominated_convergence` |
| 1.14.44 | `dlmf_1_14_44`, `hasHilbert_hilbert`, `integrable_dlmfFourier_of_contDiff` | `Real.fourier_deriv` |
| 1.14.45 | `dlmf_1_14_45` (`Section14HilbertLp.lean`; all `p > 1`, sharp constant, a.e. existence; DLMF's constant should be `A_p^p`), `dlmf_1_14_45_two`; arc ledger `docs/hilbert_lp_plan.md` | `integral2_divergence_prod_of_hasFDerivAt`, `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`, `Lp.cauchy_complete_eLpNorm`, `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` |
| 1.14.46 | `dlmf_1_14_46`, `dlmf_1_14_46_of_bv`, `lipschitzWith_dlmfFourier` (limit of `∫_{−R}^R`) | `LipschitzOnWith.comp_eVariationOn_le` |
| 1.14.47 | `stieltjesPartial`, `StieltjesConverges`, `stieltjes` (improper at `∞`; `Section14Stieltjes.lean`) | — |
| §1.14(vi) convergence | `dlmf_1_14_vi_converges` (`s > 0`, `f = O(t^{−δ})`), `dlmf_1_14_vi_uniform` (convergence at one `s₀ ∈ ℂ \ (−∞, 0]` ⇒ uniform on compacts of the cut plane, via Abel/Dirichlet with the primitive: `integral_mul_eq_primitive`, `norm_integral_mul_le_abel` in `Section14StieltjesAbel.lean`), `tendsto_stieltjesPartial`, `exists_mul_one_add_le_norm`, `dlmf_1_14_vi_analytic` | `integral_integral_swap`, `UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto`, `Complex.slitPlane`, `TendstoLocallyUniformlyOn.differentiableOn` |
| 1.14.48 | `dlmf_1_14_48` (all `m`, the integral converging at every `s` off the cut), `stieltjesPow`, `hasDerivAt_stieltjesPow`, `tendstoLocallyUniformlyOn_iteratedDeriv` | `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `TendstoLocallyUniformlyOn.deriv` |
| 1.14.49 | `dlmf_1_14_49` (one-sided limits `f(σ±)`, `σ > 0`; `Section14StieltjesInversion.lean`): Poisson kernel `poissonK`, `stieltjesPartial_sub`, `abs_integral_near_le` (near `σ`, arctan), `exists_norm_tail_le` (Abel with the decreasing multiplier `(1 + t)·kernel`) | `Real.hasDerivAt_arctan`, `Real.tendsto_arctan_atTop` |
| 1.14.50 | `dlmf_1_14_50` (`Section14StieltjesLaplace.lean`; `f` integrable on every `[0, R]`, so in particular piecewise continuous; `ℜs > 0`): the inner `ℒf(x)` (`laplaceImp`, improper) converges for `x > 0` and `ℒ(ℒf)(s) = 𝒮f(s)` with the outer integral improper at `0+` and `∞` (conditional convergence allowed); `integral_box` (Fubini on `[ε, X] × [0, R]`), `stieltjesPhi`, `tendsto_stieltjesPhi_zero` (Abelian theorem), `tendsto_stieltjesPhi_atTop` | `integral_exp_mul_complex`, `Complex.norm_exp_sub_one_le`, `intervalIntegral.continuousAt_of_dominated_interval` |
| Table 1.14.1 (Fourier transforms) | rows `dlmf_table_1_14_1_r1` … `_r10` (`r1_zero` at `x = 0`): elementary rows in `Section14TableFourier.lean` (half-line integrals, `t = u²` + complex Gaussian, principal square roots), `sinh/sinh` and `cosh/cosh` in `Section14TableHyperbolic.lean` (geometric series + tangent partial fractions from `cot_series_rep'`; row 7 from row 6), `sin(at²)`, `cos(at²)` in `Section14TableFresnel.lean` (improper `∫_{−R}^{R}`; Abel convergence + Abelian theorem with `e^{−εt²}`); ledger `docs/dlmf_table_1_14_1_plan.md` | `fourierIntegral_gaussian`, `integral_gaussian_complex_Ioi`, `integral_comp_rpow_Ioi`, `cot_series_rep'`, `hasSum_integral_of_summable_integral_norm`, `continuousAt_cpow_const` |
| Table 1.14.2 (Fourier cosine transforms) | rows `dlmf_table_1_14_2_r1` … `_r10` in `Section14TableCos.lean` (box, `e^{−at}`, `e^{−at²}`; `1/(a²+t²)`, `1/(a²+t²)²`, `4a³/(4a⁴+t⁴)` by cosine inversion `dlmfFourierCos_dlmfFourierCos`; `sin(at²)`, `cos(at²)` as improper limits from Table 1.14.1) and `Section14TableCosLog.lean` (logarithms via `ln(1+a²/t²) = ∫_0^1 2sa²/(t²+(sa)²) ds` + Fubini). **Errata:** row 4 needs `|ph a| < π/4` (stated `|ℑa| < ℜa`; `ℜa > 0` lets `4a⁴+t⁴` vanish); row 10's literal `ln(quotient)` needs `|ph a|, |ph b| < π/4` (`_r10`), the general `ℜa, ℜb > 0` form is `ln(a²+t²) − ln(b²+t²)` (`_r10_sub`) | `dlmf_1_14_11`, `integral_integral_swap`, `integrable_prod_iff`, `HasDerivAt.clog_real`, `log_exp`, `abs_arg_lt_pi_div_two_iff` |
| Table 1.14.3 (Fourier sine transforms) | rows `dlmf_table_1_14_3_r1` … `_r13`: Lebesgue rows 5–10 in `Section14TableSin.lean` (exponentials; by parts `dlmfFourierSin_deriv` from Table 1.14.2 rows 2, 6; Fubini `dlmfFourierSin_div` for `g(t)/t`, row 7 with principal complex `arctan`); improper rows 1, 2, 4, 11 and row 3 in `Section14TableSinImproper.lean` (Dirichlet, `t = u²` + Fresnel from Table 1.14.2 rows 7–8, Frullani for row 11); row 13 in `Section14TableSinLog.lean` (by parts across the log singularity + `∫_0^∞ (cos ax − cos xt)/(t² − a²) dt` as the limit `b → ia`); row 12 in `Section14TableSinArctan.lean`. **Discrepancy:** row 12's integral diverges even as an improper integral (`_r12_not_tendsto`); DLMF's value holds as the Abel limit `ε → 0+` of `∫ e^{−εt} …` (`_r12`) | `integral_comp_mul_deriv'''`, `integral_eq_of_hasDerivAt_off_countable_of_le`, `integral_Ioi_mul_deriv_eq_deriv_mul`, `tendsto_integral_filter_of_dominated_convergence`, `Complex.arctan`, `Real.continuous_mul_log` |
| Table 1.14.4 (Laplace transforms) | rows `dlmf_table_1_14_4_r1` … `_r16`: rows 1–12 in `Section14TableLaplace.lean` (`∫_0^∞ tⁿ e^{−ct} = n!/c^{n+1}` by induction, `laplace_two_exp`; row 3 from the half-integer Gamma integral); rows 13–16 in `Section14TableLaplaceLog.lean` (Fubini over a segment parameter; principal-log identities; row 16 via `arctan(va/s)`). **Discrepancy:** row 14's printed condition `ℜ(s + a) > 0` is insufficient (`_r14_condition`, `a = 1`, `s = 1/2`); proved for `ℜs > |ℜa|`. Row 15 for `ℜs > |ℑa|` (DLMF's `ℜs > 0` for real `a`); row 16 for real `a` | `integral_Ioi_mul_deriv_eq_deriv_mul`, `integral_integral_swap`, `HasDerivAt.clog_real`, `log_exp`, `Complex.cosh_mul_I`, `integrableOn_const_iff` |
| Table 1.14.5 (Mellin transforms) | rows `dlmf_table_1_14_5_r1` … `_r11`: `Section14TableMellin.lean` (rows 1, 2 via `x = e^{−u}` and Table 1.14.4; core `∫_0^∞ x^{s−1}/(1 + ax) dx = a^{−s}π/sin(πs)` by Fubini + Gamma for `a = 1`, scaling, continuation in `a` over the slit plane; rows 4, 10, 11), `Section14TableMellinLog.lean` (`mellin_by_parts`; rows 5, 7, 8, 9), `Section14TableMellinPV.lean` (`𝓜[ln|1 − x|] = π cot(sπ)/s` as `θ → π`; row 6 by the identity theorem in `s`, for `s ≠ 0`; row 3 as an explicit principal value). Row 2 for `ℜs > 0` (DLMF: `ℜs > 1`); row 9 with `arccot x = arctan(1/x)` | `mellin_comp_mul_left`, `mellin_comp_rpow`, `mellin_comp_inv`, `Complex.Gamma_mul_Gamma_one_sub`, `integral_cpow_mul_exp_neg_mul_Ioi`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` |

### §1.15 Summability Methods (`Azurite/Texts/DLMF/Chapter1/Section15.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.15.1 | `dlmf_1_15_1` (`partialSum` of §1.9(v)) | — |
| 1.15.2–1.15.3 | `AbelSum` (series convergent for `0 < x < 1`) | — |
| 1.15.4–1.15.5 | `CesaroSum`; `cesaroSum_iff_cesaroGenSum_one` | — |
| 1.15.6–1.15.7 | `CesaroGenSum` (literal, `ascPochhammer`), `cesaroCoeff`, `cesaroGen_eq`, `cesaroCoeff_eq_sum` (Pascal), `sum_cesaroCoeff_mul` (summation by parts via power series) | `ascPochhammer_succ_eval`, `PowerSeries.coeff_mul` |
| 1.15.8–1.15.9 | `BorelSum` (series convergent for all `t`) | — |
| §1.15(ii), 1.15.10–1.15.11 | `IsRegularMethod`; `dlmf_1_15_11` (Abel), `dlmf_1_15_ii_cesaro`, `dlmf_1_15_ii_borel`, `dlmf_1_15_ii_cesaroGen` (`α ≥ 0`), all via the Toeplitz lemma `tendsto_tsum_weights`; `dlmf_1_15_ii` collects them. **Discrepancy:** `(C,α)` is not regular for `−1 < α < 0` (`dlmf_1_15_ii_cesaroGen_not_regular`; `(α+1)ₙ/n! → 0`, sparse positive counterexample), contrary to DLMF's "all of the methods … are regular" | `Complex.tendsto_tsum_powerSeries_nhdsWithin_lt`, `Filter.Tendsto.cesaro_smul`, `NormedSpace.expSeries_div_hasSum_exp` |
| 1.15.12–1.15.14 | `diskPoisson`, `dlmf_1_15_12` (`Section15Fourier.lean`), `dlmf_1_15_13`, `dlmf_1_15_14` (uniform on `[δ, 2π − δ]`) | `HasSum.of_nat_of_neg_add_one`, `hasSum_geometric_of_norm_lt_one` |
| 1.15.15–1.15.17 | `fejerK`, `dlmf_1_15_15`, `fejerK_eq_sum` (average of §1.8 Dirichlet kernels), `dlmf_1_15_16`, `dlmf_1_15_17` | `Real.cos_sub_cos`, `Set.Countable.ae_notMem` |
| 1.15.18–1.15.20 | `abelMean`, `fourierF`, `dlmf_1_15_18`, `dlmf_1_15_19`, `dlmf_1_15_20` (termwise integration) | `integral_tsum_of_summable_integral_norm` |
| 1.15.21–1.15.23 | `cesaroMeanF`, `fourierSym`, `dlmf_1_15_21`, `dlmf_1_15_22`, `dlmf_1_15_23` | — |
| 1.15.24 | `dlmf_1_15_24_abel` (`r → 1−`), `dlmf_1_15_24_cesaro`, `_abel_uniform`, `_cesaro_uniform` (continuous `f`); general approximate identity `tendsto_kernel_mean`, `tendstoUniformly_kernel_mean` | `Function.Periodic.intervalIntegral_add_eq`, `IsCompact.uniformContinuousOn_of_continuous` |
| 1.15.25–1.15.28 | `fourierG`, `dlmf_1_15_26`, `dlmf_1_15_27` (analytic in the disk), `dlmf_1_15_iii_re` (`u = A`), `dlmf_1_15_28` (`v`), `dlmf_1_15_iii_harmonic` (`A` harmonic, via `dlmf_1_9_27`) | `Complex.differentiableOn_tsum_of_summable_norm`, `tsum_of_nat_of_neg_add_one`, `conj_tsum` |
| 1.15.29–1.15.32, §1.15(iv) | `IntegralConverges` (1.4.22 sense), `IntegralAbelSum` (improper Abel integrals), `IntegralCesaroSum`, `dlmf_1_15_30` (Lebesgue case), `dlmf_1_15_32`; regularity `dlmf_1_15_iv`, `dlmf_1_15_iv_of_integrable` (`Section15Integrals.lean`; by parts against the primitive on each half line) | `intervalIntegral_tendsto_integral_Ioi`, `integral_exp_mul_Ioi`, `IntervalIntegrable.iff_comp_neg` |
| 1.15.33–1.15.38, §1.15(v) | `halfPlanePoisson` (`Section15FourierIntegrals.lean`), `dlmf_1_15_34`, `dlmf_1_15_35`; `poissonMean` (1.15.36, Fourier form), `dlmf_1_15_37`, `dlmf_1_15_38` (`L¹` convergence + integrability); general `L¹` approximate identity `tendsto_integral_kernel_conv_sub` from continuity of translation `tendsto_integral_translate_sub` (density of `C_c`); `tendsto_tail_dilate` | `Integrable.exists_hasCompactSupport_integral_sub_le`, `integral_integral_swap`, `integrable_prod_iff`, `Measure.integral_comp_mul_left` |
| 1.15.39–1.15.40 | `fourierPhi`, `dlmf_1_15_39_analytic` (via `cauchyExt` of §1.14), `dlmf_1_15_39` (`ℜΦ = h`), `dlmf_1_15_40` (`ℑΦ`), `dlmf_1_15_40_hilbert`. **Discrepancy:** at continuity points `ℑΦ(x+iy) → −ℋf(x)`, not `ℋf(x)`: 1.15.40's kernel is `(x−t)/…` while DLMF's own 1.14.41–1.14.42 use `(t−x)/…` | `dlmf_1_14_42`, `integral_re` |
| 1.15.41–1.15.46 | `fejerKernel`, `dlmf_1_15_42` (from `integral_one_sub_cos_div_sq`: `∫ (1−cos s)/s² = π` by parts against `sinInt`), `dlmf_1_15_43`; `fejerMean` (1.15.44), `dlmf_1_15_45` (Fubini + `integral_triangle_cexp`), `dlmf_1_15_46` (`L¹` convergence + integrability) | `intervalIntegral_integral_swap`, `integral_comp_abs`, `Complex.two_cos`, `intervalIntegral_tendsto_integral_Ioi` |
| 1.15.47–1.15.48, §1.15(vi) | `fracIntegral` (`Section15Fractional.lean`), `fracIntegralFrom` (lower limit `a`), `dlmf_1_15_47`; `dlmf_1_15_48` (`f` continuous on `[0, ∞)`), general `fracIntegralFrom_add` (only `∫ \|f\|(x−t)^{ℜα+ℜβ−1} < ∞`; Fubini on the triangle + `integral_beta_shift`); 1.4.31 link `fracIntegralFrom_natCast` (= `repeatedIntegral`) | `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `Complex.betaIntegral_convergent`, `integral_integral_swap`, `integrable_prod_iff'`, `Complex.mul_cpow_ofReal_nonneg` |
| 1.15.49–1.15.50 | `fracIntegral_pow`, `dlmf_1_15_50` (`HasSum`, assuming `∑ \|aₖ\| xᵏ < ∞`) | `intervalIntegral.hasSum_integral_of_dominated_convergence`, `Complex.Gamma_nat_eq_factorial` |
| §1.15(vi) closing remarks | upper limit `fracIntegralTo`, reflection `fracIntegralTo_eq`, semigroup `fracIntegralTo_add`; `a = ∞`: `fracIntegralWeyl`, `tendsto_fracIntegralTo_atTop` | `intervalIntegral.integral_comp_neg`, `intervalIntegral_tendsto_integral_Ioi` |
| 1.15.51, §1.15(vii) | `fracDeriv` (`Section15FractionalDeriv.lean`, `n = ⌊ℜα⌋+1`), `dlmf_1_15_51` (every integer `n > ℜα`, `x > 0`, `f` continuous on `[0,∞)`); `continuousOn_fracIntegral`, `iteratedDeriv_fracIntegral_nat`, `iteratedDeriv_fracIntegral_add`, `fracDeriv_natCast`, `fracDeriv_fracIntegral`, `fracDeriv_fracIntegral_self` | `continuousWithinAt_of_dominated`, `intervalIntegral.integral_hasDerivAt_right`, `EventuallyEq.iteratedDeriv_eq` |
| 1.15.52 | `dlmf_1_15_52` (ordinary `D^k`, `Dⁿ`), `dlmf_1_15_52_fracDeriv` | `iteratedDeriv_eq_iterate` |
| 1.15.53 | `dlmf_1_15_53` (`f = I^γ g`, `ℜγ > ℜ(α+β)`), `dlmf_1_15_53_self` (`γ = α+β`); `fracDeriv_cpow`, `dlmf_1_15_vii_half_deriv` (`D^{1/2}D ≠ D^{3/2}`). **Discrepancy:** false under DLMF's proviso alone (`dlmf_1_15_53_counterexample`: `α = 1/3`, `β = 3/2`, `f = t^{1/2}`; `D^β f = 0` but `D^{11/6} f ≠ 0`) | `Complex.hasStrictDerivAt_cpow_const`, `Complex.Gamma_ne_zero_of_re_pos` |
| 1.15.54–1.15.55, §1.15(viii) | `littlewood` (`Section15Tauberian.lean`; Karamata–Wielandt: step `1_{[e^{−1},1]} = t + t(1−t)h(t)`, polynomial sandwich, samples `x_N = e^{−1/(N+1/2)}`), `dlmf_1_15_55` (`AbelSum` of a real series + `aₙ > −K/n` ⇒ `SeriesConverges`); tools `karamata_poly`, `abel_poly`, `exists_poly_sandwich`, `tauberPoint` | `exists_polynomial_near_of_continuousOn`, `Polynomial.induction_on'`, `integral_pow`, `Real.add_one_le_exp` |
| 1.15.56–1.15.57 | `hardy_littlewood_nonneg`, `dlmf_1_15_57_nonneg` (`aₙ ≥ 0`; summability on `(0,1)` assumed), `dlmf_1_15_57_bounded` (complex `aₙ`, `\|aₙ\| ≤ K`, via `aₙ + K` on real and imaginary parts) | `Complex.hasSum_iff`, `tsum_geometric_of_lt_one` |

### §1.16 Distributions (`Azurite/Texts/DLMF/Chapter1/Section16*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| §1.16(i) definitions | `dlmf_1_16_i_support`, `dlmf_1_16_i_compact_support`, `IsTestFunction`, `testSpace` (`𝒟(I)`, `I` any open set), `isTestFunction_iff_testFunction` (= Mathlib `𝓓(Ω, ℂ)`), `TestConvergesDLMF` (literal), `TestConverges` (corrected), `TestConverges.unique` | `TestFunction`, `tsupport`, `HasCompactSupport` |
| 1.16.1–1.16.2 | `dlmf_1_16_1`, `IsDistribution`, `distributionSpace` (`𝒟*(I)`). **Discrepancy:** with DLMF's literal convergence (no condition on `supp φ`), `0 → φ` for every `φ` (`testConvergesDLMF_zero`), so every "distribution" is `0` (`dlmf_1_16_2_literal`); the standard definition adds `supp φ ⊆ K` | `isClopen_iff`, `noncompact_univ` |
| 1.16.3, 1.16.3_5 | `regularDist`, `dlmf_1_16_3`, `isDistribution_regularDist`, `IsRegularDist`, `regularDist_ae_eq`; `stieltjesDist`, `dlmf_1_16_3_5`, `isDistribution_stieltjesDist`; generic `weightedDist` | `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `LocallyIntegrableOn.integrableOn_compact_subset`, `StieltjesFunction.measure` |
| 1.16.4–1.16.5 | `dlmf_1_16_4`, `dlmf_1_16_5` | — |
| 1.16.6 | `mulTest`, `mulDist`, `dlmf_1_16_6`, `isDistribution_mulDist` (`α` smooth on `I`), via `TestConverges.mul` and the Leibniz bound `norm_iteratedDeriv_mul_le` | `norm_iteratedFDerivWithin_mul_le`, `iteratedFDerivWithin_of_isOpen` |
| 1.16.7 | `DistConverges`, `dlmf_1_16_7`, example `distConverges_regularDist` | — |
| 1.16.8–1.16.9, §1.16(ii) | `derivTest`, `TestConverges.deriv`, `derivDist`, `dlmf_1_16_8`, `dlmf_1_16_9`, `isDistribution_derivDist(_iterate)` (`Section16Derivatives.lean`); `distDeriv` (`Df = Λ_f'`), `distDeriv_of_contDiffOn` (`C¹` ⇒ `Λ_{f'}`) | `contDiff_infty_iff_deriv`, `tsupport_deriv_subset`, `HasCompactSupport.deriv` |
| 1.16.9_5 | `dlmf_1_16_9_5` (`μ_α = Dα`) via `integral_stieltjes_eq_neg` (`∫ φ dα = −∫ α φ'`, Fubini); absolutely continuous case `distDeriv_stieltjes_of_density` (`Dα = Λ_w`, from `dlmf_1_4_23_1`) | `integral_integral_swap`, `StieltjesFunction.measure_Ioc`, `Monotone.locallyIntegrable`, `integral_withDensity_eq_integral_toReal_smul₀` |
| 1.16.10–1.16.12, §1.16(iii) | `diracDist`, `dlmf_1_16_10`, `dlmf_1_16_11`, `isDistribution_diracDist`, `dlmf_1_16_12`; singular: `diracDist_not_isRegular` (bump functions + `tendsto_setIntegral_of_antitone`) | `ContDiffBump`, `tendsto_setIntegral_of_antitone`, `Real.volume_singleton` |
| 1.16.13–1.16.16, §1.16(iv) | `heavisideH` (`Section16Heaviside.lean`, `H(0) = 0`), `dlmf_1_16_14`, `dlmf_1_16_15`, `dlmf_1_16_16` (`DH(x−x₀) = δ_{x₀}`); `δ_{x₀} = μ_α` for `α = H(·−x₀)` (`stieltjesFunction_heavisideH` = §1.4(v) `heaviside x₀`, `diracDist_eq_stieltjesDist`), `dlmf_1_16_16_stieltjes` | `rightLim_eq_of_tendsto`, `Monotone.stieltjesFunction`, `integral_dirac` |
| 1.16.17–1.16.18 | `IsPiecewiseSmooth` (smooth one-sided pieces), `jump` (`σₙ`), `tendsto_iteratedDeriv` (one-sided limits), `distDeriv_piecewise` (`m = 1`), `dlmf_1_16_18` (induction; `derivDistₗ`) | `integral_add_compl`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul` |
| 1.16.19–1.16.20 | `posPart`, `posPow`, `dlmf_1_16_19`, `locallyIntegrable_posPow` (`α > −1`), `dlmf_1_16_20` (`α > 0`) | `intervalIntegral.intervalIntegrable_rpow'`, `integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`, `Real.hasDerivAt_rpow_const` |
| 1.16.21 | `posPowDist`, `posPowDist_zero`, `posPowDist_succ`, `posPowDist_indep` (independent of `n`, non-integer `α`), `derivDist_posPowDist` (power rule) | `ascPochhammer_succ_eval`, `ascPochhammer_succ_left` |
| 1.16.22–1.16.23 | `lnPos`, `dlmf_1_16_22`, `negPowDist`, `dlmf_1_16_23`, `derivDist_negPowDist` (power rule), `negPowDist_zero_apply_of_pos` (`x₊^{−1}` acts as `1/x` on `(0,∞)`) | `intervalIntegral.intervalIntegrable_log'`, `Real.contDiffOn_log` |
| §1.16(v) definitions | `IsTempTest` (`Section16Tempered.lean`, DLMF's `O(\|x\|^{−N})`), `isTempTest_iff_bound` (1.16.24 bounds), `tempSpace`, `isTempTest_iff_schwartz`, `tempEquiv` (`𝒯 ≃ 𝓢(ℝ, ℂ)`) | `SchwartzMap`, `norm_iteratedFDeriv_eq_norm_iteratedDeriv`, `cocompact_eq_atBot_atTop` |
| 1.16.24 | `TempConverges`, `WeightedConverges`, `tempConverges_iff` (DLMF ⇔ weighted uniform), `tempConverges_iff_tendsto` (⇔ topology of `𝓢`) | `schwartz_withSeminorms`, `SchwartzMap.seminorm_le_bound`, `SchwartzMap.le_seminorm` |
| §1.16(v) tempered distributions | `IsTempDist`, `temperedSpace` (`𝒯*`), `isTempDist_iff_continuous`, `isTempDist_iff_exists_clm` (= Mathlib `𝓢'(ℝ, ℂ)`); `tempDeriv`, `isTempDist_tempDeriv`, `tempDeriv_iterate_apply`; examples `tempDirac`, `isTempTest_of_isTestFunction`, `TestConverges.tempConverges`, `IsTempDist.isDistribution` (`𝒯* ⊆ 𝒟*`), `tempRegular` (polynomially bounded `f`), `tempRegular_comp_testToTemp` | `continuous_iff_seqContinuous`, `SchwartzMap.instFirstCountableTopology`, `integrable_inv_one_add_sq` |
| 1.16.25 | `TempDistConverges`, `dlmf_1_16_25` | — |
| §1.16(vi) setup | `partialDeriv`, `partialDeriv_comm` (Schwarz), `partialWord`, `partialWord_perm`, `wordOf`, `mDeriv` (`φ⁽ᵏ⁾`), `partialWord_eq_mDeriv` (`Section16Several.lean`, `ℝⁿ = Fin n → ℝ`) | `ContDiffAt.isSymmSndFDerivAt`, `List.Perm.foldr_eq`, `List.perm_iff_count` |
| §1.16(vi) `𝒟ₙ`, distributions | `IsTestFunctionN`, `testSpaceN`, `isTestFunctionN_iff_testFunction` (= Mathlib `𝓓`), `TestConvergesNDLMF`, `TestConvergesN`, `TestConvergesN.unique`, `IsDistributionN`, `distSpaceN`, `partialDist`, `mDerivDist_apply`. **Discrepancy** (as in §1.16(i)): literal convergence gives `0 → φ` for all `φ` (`testConvergesNDLMF_zero`, `n ≥ 1`), so only `Λ = 0` (`dlmf_1_16_vi_literal`) | `noncompact_univ`, `Filter.EventuallyEq.fderiv_eq` |
| 1.16.26–1.16.27 | `regularDistN`, `dlmf_1_16_26`, `isDistributionN_regularDistN`, `distDerivN`, `dlmf_1_16_27` | `LocallyIntegrable.integrableOn_isCompact` |
| 1.16.28, `𝒯*ₙ` | `monomialN`, `IsTempTestN`, `isTempTestN_iff_schwartz` (= Mathlib `𝓢(ℝⁿ, ℂ)`, via `iteratedFDeriv_unitVec`, `norm_multilinear_le_sum`, `norm_pow_le_one_add_sum`), `isTempTestN_of_isTestFunctionN`, `tempSpaceN`, `tempEquivN`, `IsTempDistN`, `temperedSpaceN`, `isTempDistN_iff_exists_clm` | `iteratedFDeriv_succ_apply_left`, `fderiv_continuousMultilinear_apply_const_apply`, `ContinuousMultilinearMap.map_sum`, `map_smul_univ` |
| 1.16.29, §1.16(vii) | `dotL` (`−x·t/(2π)`), `fourierN`, `dlmf_1_16_29` (`Section16Fourier.lean`); `fourierIntegralCLM`/`fourierCLM` (`𝓕` continuous on `𝓢(ℝⁿ, ℂ)`, Mathlib's estimate rerun for `L`), `isTempTestN_fourierN` (`𝓕φ ∈ 𝒯ₙ`), `fourierTest`; `fourierN_partialDeriv` (`𝓕(∂ⱼφ) = −i xⱼ𝓕φ`), `partialDeriv_fourierN` (`∂ⱼ𝓕φ = 𝓕(i tⱼφ)`) | `VectorFourier.fourierIntegral`, `VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le`, `VectorFourier.contDiff_fourierIntegral`, `VectorFourier.fourierIntegral_fderiv`, `VectorFourier.hasFDerivAt_fourierIntegral`, `SchwartzMap.mkCLM` |
| 1.16.30–1.16.34 | `DT` (`Dⱼ`), `XT`, `DW`, `XW`, `polyEvalN` (`P`), `PD` (`P(D)`), `PX`, `PXneg` (`P₋`), `coe_PD`; `dlmf_1_16_33`, `dlmf_1_16_34` | `SchwartzMap.smulLeftCLM`, `ContinuousLinearMap.hasTemperateGrowth` |
| 1.16.35–1.16.37 | `fourierDist`, `dlmf_1_16_35`, `isTempDistN_fourierDist` (`𝓕(u)` tempered), `DD`, `DDW`, `PDD`, `dlmf_1_16_36`, `dlmf_1_16_37` | — |
| §1.16(viii) setup | `fourier1CLM` (DLMF `𝓕` on `𝓢(ℝ, ℂ)`), `coe_fourier1CLM` (= `dlmfFourier`), `fourierTest1`, `fourierTest1_fourierTest1` (`𝓕𝓕φ = φ₋`), `fourierDist1`, `isTempDist_fourierDist1`; `boundedTemp`, `tempOne`, `tempSign`, `tempH` (`Section16FourierSpecial.lean`) | `SchwartzMap.fourierTransformCLM`, `SchwartzMap.compCLMOfContinuousLinearEquiv`, `ContinuousLinearEquiv.unitsEquivAut` |
| 1.16.38–1.16.43 | `dlmf_1_16_38`, `dlmf_1_16_39` (`𝓕(δ) = 1/√(2π)`), `dlmf_1_16_40` (`√(2π) 𝓕(δ) = 1`), `dlmf_1_16_41`, `dlmf_1_16_42` (`𝓕(1) = √(2π) δ`), `dlmf_1_16_43` (`𝓕(1)/√(2π) = δ`) | — |
| 1.16.44–1.16.47 | `dlmf_1_16_44`, `integral_Ioi_deriv_temp`, `dlmf_1_16_45_sign`, `dlmf_1_16_45_heaviside`, `dlmf_1_16_46`; `tempX`, `hasDerivAt_dlmfFourier_temp`, `derivTempTest_fourierTest1`, `fourierDist1_tempDeriv` (`𝓕(u′) = (x/i)𝓕(u)`), `dlmf_1_16_47` | `hasDerivAt_integral_of_dominated_loc_of_deriv_le` |
| 1.16.48–1.16.51 | `pvInvX`, `integrableOn_pvInvX`, `tendsto_pvInvX` (PV limit), `pvDist`; `tendsto_conjPoissonInt_zero`, `dlmf_1_16_49` (via damping `e^{−ε|x|}` and §1.14's conjugate Poisson integral), `dlmf_1_16_48`, `tempH_eq`, `dlmf_1_16_50`, `dlmf_1_16_51` | `norm_image_sub_le_of_norm_deriv_le_segment'`, `tendsto_integral_filter_of_dominated_convergence`, `integral_comp_neg_Ioi` |

### §1.17 Integral and Series Representations of the Dirac Delta (`Azurite/Texts/DLMF/Chapter1/Section17*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 1.17.1–1.17.2 | `dlmf_1_17_1_2_not_function` (no function vanishing off `0` satisfies 1.17.2 for all test functions; `exists_testFunction_one`), `dlmf_1_17_2` (Dirac distribution), `dlmf_1_17_2_measure` (`Measure.dirac`) (`Section17.lean`) | `ContDiffBump`, `integral_dirac` |
| 1.17.3–1.17.4 | `IsDeltaSequence`, `dlmf_1_17_4` (delta sequence ⇔ regular distributions converge to `δ_a`) | — |
| 1.17.5 | `gaussDelta`, `dlmf_1_17_5`, `integral_gaussDelta`, `integral_Ioi_gaussDelta`, `isDeltaSequence_gaussDelta`, `dlmf_1_17_4_gaussDelta` | `integral_gaussian`, `integral_gaussian_Ioi` |
| 1.17.6–1.17.7 | `gaussPeak` (`2√(n/π) e^{−(n−N)t²}`), `tendstoUniformlyOn_gaussPeak`, `tendsto_setIntegral_Ioi_gaussDelta`, `tendsto_integral_gaussDelta` (`→ ½φ(a−) + ½φ(a+)`), `dlmf_1_17_6`, `dlmf_1_17_6_growth` (`φ = O(e^{αx²})`), `dlmf_1_17_7` (piecewise continuous) | `tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto_aux`, `integrableOn_peak_smul_of_integrableOn_of_tendsto`, `LocallyIntegrable.integrable_of_isBigO_cocompact`, `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` |
| 1.17.8 | `dlmf_1_17_8` (Fourier inversion, `Section17Integral.lean`) | — (§1.14 `dlmf_inversion`) |
| 1.17.9–1.17.11 | `dlmf_1_17_9_not_integrable` (inner integral diverges), `dlmf_1_17_10`, `fourierGaussDelta`, `dlmf_1_17_11` (= `gaussDelta`, all `n`), `dlmf_1_17_9` (generalized integral under 1.17.6 hypotheses) | `fourierIntegral_gaussian`, `Complex.ofReal_cpow` |
| 1.17.12 | `dlmf_1_17_12` (distributional limit of 1.17.11), `dlmf_1_17_12_tempered` (= 1.16.43) | — |
| 1.17.12_1–1.17.12_2 | `dlmf_1_17_12_1`, `dlmf_1_17_12_2` (cosine/sine inversion 1.14.11, 1.14.12) | — |
| 1.17.14 (`ℓ = 0`) | `mul_sinc`, `dlmf_1_17_14_zero_integrand`, `dlmf_1_17_14_zero` (`𝗃₀ = sinc`, reduces to 1.17.12_2) | `Real.sinc` |
| 1.17.13 | **`dlmf_1_17_13`** (`Section17Bessel.lean`, 2026-12-28), real `ν > −1` (DLMF: `ℜν > −1`; 10.22.77 is for real `ν`) | — (10.22.77) |
| 1.17.14 (every `ℓ`) | **`dlmf_1_17_14`** (`Section17Bessel.lean`, 2026-12-28) | — (10.22.77, 10.47.3) |
| 1.17.15 | **Deferred**: Coulomb functions (Ch. 33) | — |
| 1.17.16 | **`dlmf_1_17_16`**, `dlmf_1_17_16_limits` (`Section17Airy.lean`, 2026-12-28): `φ` integrable, of bounded variation near `a`; kernel `airyCD/(x − a)`, compared with `sin(√S(x − a))/(π(x − a))` (`airyCD_near`, `airyCD_far`, `tendsto_airyCD`), then 1.14.3 | — (9.7.9, 9.7.10) |
| 1.17.17 | `dlmf_1_17_17` (Fourier summation formula, `Section17Series.lean`) | — (§1.8 `dlmf_1_8_3`) |
| 1.17.18 | `dlmf_1_17_18_not_summable`, `dlmf_1_17_18_not_tendsto` (series and symmetric partial sums diverge) | `Summable.tendsto_cofinite_zero` |
| 1.17.19–1.17.20 | `dirichletDelta`, `sum_Icc_cexp_eq_halfDirichlet`, `dirichletDelta_eq`, `dlmf_1_17_20`, `integral_dirichletDelta_mul` (= Fourier partial sum), `dlmf_1_17_19_dirichlet` (1.8.11 conditions), `dlmf_1_17_19` (differentiable at `a`). **Discrepancy:** false for merely continuous periodic `φ`: `dlmf_1_17_19_counterexample` (`dirichletFunctional`, `le_norm_dirichletFunctional` ≥ `Lₙ/2 − 1`, `tendsto_lebesgueConst_atTop`, Banach–Steinhaus) | `banach_steinhaus`, `ContinuousLinearMap.le_opNorm` |
| 1.17.21 | `dlmf_1_17_21` (Dirac comb: `∫ δₙ(x−a)φ → ∑ₘ φ(a+2πm)` for test functions, via Poisson 1.8.14) | `tendsto_atTop_finset_of_monotone` |
| 1.17.22–1.17.25 | **Deferred**: Legendre, Laguerre, Hermite, spherical-harmonic completeness (Chs. 14, 18) | — |

### §1.18 Linear Second Order Differential Operators and Eigenfunction Expansions (`Azurite/Texts/DLMF/Chapter1/Section18*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| §1.18(i) axioms, 1.18.1 | `dlmfInner` (`⟨u, v⟩ = ⟪v, u⟫`), `dlmf_1_18_i_linear`, `dlmf_1_18_i_conj`, `dlmf_1_18_i_nonneg`, `dlmf_1_18_i_definite`, `dlmfInnerCore` (DLMF axioms ⇒ `InnerProductSpace.Core`), `dlmf_1_18_1` (`Section18.lean`) | `InnerProductSpace.Core`, `inner_self_eq_norm_sq_to_K` |
| §1.18(i) definitions | `IsNormalized`, `IsOrthogonalDLMF`, `IsOrthonormalSet` (↔ `Orthonormal`), `IsHilbertSpace` (↔ `CompleteSpace`) | `Metric.complete_of_cauchySeq_tendsto`, `cauchySeq_iff_tendsto_dist_atTop_0` |
| 1.18.2–1.18.5 | `dlmf_1_18_2` (Bessel), `IsCompleteOrthonormal`, `isCompleteOrthonormal_iff` (= `HilbertBasis`), `tsum_norm_sq_hilbertBasis`, `dlmf_1_18_4`; `IsSeparableDLMF`, `countable_of_orthonormal_subtype`, `isSeparableDLMF_iff` (↔ `SeparableSpace`) | `Orthonormal.tsum_inner_products_le`, `HilbertBasis.mkOfOrthogonalEqBot`, `exists_hilbertBasis`, `Set.PairwiseDisjoint.countable_of_isOpen`, `TopologicalSpace.IsSeparable.span` |
| 1.18.6–1.18.7 | `dlmf_1_18_6` (unique `v = ∑ cₙvₙ`, norm convergence) | `HilbertBasis.hasSum_repr_symm`, `memℓp_gen` |
| 1.18.8–1.18.10 | `dlmf_1_18_8`, `dlmf_1_18_9`, `dlmf_1_18_10` (`V ≃ₗᵢ ℓ²`) | `lp.norm_rpow_eq_tsum`, `lp.inner_eq_tsum`, `HilbertBasis.mk`, `nonempty_denumerable` |
| 1.18.11–1.18.12, §1.18(ii) | `dlmf_1_18_11`, `dlmf_1_18_ii_identify`, `dlmf_1_18_ii_identify_Lp`, `dlmf_1_18_ii_separable`, `dlmfInner_Lp_eq`, `dlmf_1_18_12`, `dlmf_1_18_ii_dx` (`Section18L2.lean`; `L²(X, dα) = Lp ℂ 2 (α.measure.restrict X)`) | `memLp_two_iff_integrable_sq_norm`, `L2.inner_def`, `Lp.SecondCountableTopology`, `Real.volume_eq_stieltjes_id` |
| 1.18.13–1.18.16 | `dlmf_1_18_13`, `integral_norm_sq_Lp`, `dlmf_1_18_14`, `coeFn_finsetSum_Lp`, `dlmf_1_18_16` (mean convergence) | `HilbertBasis.hasSum_repr`, `Lp.coeFn_smul` |
| 1.18.17–1.18.20 | `kernelPartial`, `dlmf_1_18_17_partial`, `dlmf_1_18_17` (partial-kernel form), `dlmf_1_18_19` (weak completeness relation), `dlmf_1_18_20` | `HilbertBasis.hasSum_inner_mul_inner`, `L2.integrable_inner`, `orthonormal_iff_ite` |
| 1.18.21–1.18.22, §1.18(iii) | `IsLinearOperator` (↔ `LinearMap`), `opNormDLMF`, `IsBoundedOperator`, `norm_le_of_bddAbove_sphere`, `isBoundedOperator_iff` (↔ continuous), `opNormDLMF_eq`, `dense_iff_seq`, `IsBoundedOn`, `existsUnique_extension` (`Section18Operators.lean`) | `ContinuousLinearMap.sSup_sphere_eq_norm`, `ContinuousLinearMap.extend`, `Continuous.ext_on` |
| 1.18.23–1.18.24 | `dlmf_1_18_23`, `eq_adjoint_of_dlmf`, `isSelfAdjoint_iff_dlmf`, `IsSymmetricOn`, `IsSymmetricOn.eigenvalue_real`, `dlmf_1_18_24`, `eigenSubmodule`, `orthogonalize_eigenfunctions` (Gram–Schmidt) | `ContinuousLinearMap.eq_adjoint_iff`, `gramSchmidtNormed_orthonormal`, `span_gramSchmidtNormed_range` |
| 1.18.25–1.18.27 | `dlmf_1_18_26` (IBP twice), `dlmf_1_18_27` (Dirichlet), `IsDirichletC2`, `dlmf_1_18_iii_symmetric` (`Section18DiffOp.lean`). **Discrepancy:** `𝒟(T*) ≠ 𝒟(T)`, `T` not self-adjoint: `InAdjointDomainDirichlet`, `dlmf_1_18_iii_not_selfAdjoint` (`g = ((x−c)|x−c| − d(x−c))/2`) | `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `Measure.eqOn_of_ae_eq`, `Filter.EventuallyEq.deriv` |
| 1.18.28, §1.18(iv) | `schrodingerOp`, `wronskianConj`, `schrodinger_lagrange_identity`, `hasDerivAt_wronskianConj`, `dlmf_1_18_iv_green` (Green's formula), `IsC2c`, `dlmf_1_18_iv_symmetric` (symmetric on `C²_c(X)`), `c2cSubmodule`, `dlmf_1_18_iv_dense` (dense in `L²(X)`), `schrodinger_eigen_relation`, `wronskianConj_dirichlet`, `schrodinger_eigenvalue_real`, `schrodinger_eigen_orthogonal` (`Section18Schrodinger.lean`) | `integral_eq_zero_of_hasDerivAt_of_integrable`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Submodule.topologicalClosure_eq_top_iff`, `HasDerivAt.star` |
| 1.18.29–1.18.33, §1.18(v) general | `eigenCoeff` (`f̂(λₙ)`), `eigenCoeff_eq_repr`, `dlmf_1_18_29`, `dlmf_1_18_30` (weak completeness), `dlmf_1_18_31`, `dlmf_1_18_33` (`Section18Spectral.lean`) | `HilbertBasis.hasSum_repr`, `HilbertBasis.hasSum_inner_mul_inner` |
| 1.18.34–1.18.35 | `dlmf_1_18_34` (`Tf = ∑ λₙ f̂ₙ φₙ`, symmetric `T`), `memℓp_mul_of_bound`, `norm_mul_lp_le`, `multLp`, `spectralCalculus` (`F(T)`, bounded `F`), `eigenCoeff_spectralCalculus`, `dlmf_1_18_35`, `spectralCalculus_basis`, `norm_spectralCalculus_le`; kernel forms `tendsto_integral_sub_partialSum`, `kernelWeighted`, `sum_eq_integral_kernelWeighted`, `dlmf_1_18_34_kernel`, `dlmf_1_18_35_kernel` | `LinearMap.mkContinuous`, `lp.norm_rpow_eq_tsum` |
| 1.18.36–1.18.38, Example 1 | `L2pi`, `sinFun`, `cosNorm`, `cosFun`, `expFun`, `dlmf_1_18_36`, `dlmf_1_18_37`, `dlmf_1_18_37_eigen`, `dlmf_1_18_38` (eigen + boundary conditions), `dlmf_1_18_38_multiplicity`; trig integrals `integral_sin_mul_sin_pi`, `integral_cos_mul_cos_pi`, `integral_exp_mul_conj_pi`; `orthonormal_sinVec/cosVec/expVec`; completeness `hasSum_norm_sq_expVec` (period-π Fourier), `hasSum_norm_sq_sinVec`/`cosVec` (odd/even extension + 1.8.5), `exists_hilbertBasis_sinVec/cosVec/expVec` (`Section18Example1.lean`) | `hasSum_sq_fourierCoeffOn`, `fourierCoeffOn_eq_integral`, `integral_exp_mul_complex`, `IntervalIntegrable.iff_comp_neg`, `Lp.stronglyMeasurable` |
| 1.18.39–1.18.40 | `dlmf_1_18_39` (weak completeness relation), `dlmf_1_18_40_coeff`, `dlmfInner_expVec_eq_fourierCoeffOn` (= 1.8.4, period π), `dlmf_1_18_40`; `hasSum_sinVec`, `hasSum_cosVec` (1.8.1–1.8.2 from Cases 1–2) | `HilbertBasis.hasSum_repr` |
| 1.18.41, Hermite | `physHermite` (physicists' `Hₙ`), `derivative_physHermite_succ`, `physHermite_ode`, `natDegree_leadingCoeff_physHermite`, `gaussFun`, `hasDerivAt_gaussFun`, `dlmf_1_18_41` (eigenvalue `2n+1`) (`Section18Hermite.lean`) | `Polynomial.degree_sub_lt_left`, `Polynomial.leadingCoeff_sub_of_degree_lt` |
| 1.18.42 | polynomial×Gaussian lemmas (`integrable_poly_gauss`, `tendsto_poly_gauss`), `integral_mul_physHermite_succ` (IBP on ℝ), `integral_physHermite_mul` (`√π 2ⁿ n! δ`), `L2R`, `gaussVec`, `hermiteNorm`, `hermitePhi`, `hermiteVec`, `orthonormal_hermiteVec`; completeness `dlmfInner_gaussVec_eq_zero` (moments), `memLp_exp_abs`, `eq_zero_of_forall_dlmfInner_hermiteVec` (exp series + Fourier uniqueness), `exists_hilbertBasis_hermiteVec` | `integral_mul_deriv_eq_deriv_mul`, `integrable_rpow_mul_exp_neg_mul_sq`, `integral_gaussian`, `integral_tsum_of_summable_integral_norm`, `NormedSpace.expSeries_div_hasSum_exp`, `integrable_cexp_quadratic'`; §1.14 `fourierInv_fourier_ae` |
| 1.18.43 | `hermiteKernel`, `hermiteKernel_eq`, `tendsto_integral_sub_partialSum_L2R`, `dlmf_1_18_43` (mean convergence); boundary conditions `dlmf_1_18_v_hermite_boundary` | — |
| 1.18.44–1.18.48, §1.18(vi) general | `L2sigma`, `contCoeff` (`f̂ = U f`, 1.18.47), `dlmfInner_map`, `dlmf_1_18_44`, `dlmf_1_18_45` (weak), `dlmf_1_18_46`, `dlmf_1_18_48`, `dlmf_1_18_48_L2` (`Section18Continuous.lean`) | `LinearIsometry.inner_map_map` |
| 1.18.49–1.18.52 | `InDomT`, `opT`, `dlmf_1_18_49`, `opT_symmetric`, `opT_no_eigenvalue`; `truncMul`, `multOp`, `coeFn_multOp`, `spectralOp` (`F(T)`), `dlmf_1_18_50`, `dlmf_1_18_51`; `resDist`, `resolvent`, `dlmf_1_18_52`, `resolvent_sub_opT`, `inDomT_resolvent` | `MemLp.of_le_mul`, `Lp.norm_le_mul_norm_of_ae_le_mul` |
| 1.18.53 | `sub_resolventFun`, `dlmf_1_18_53` (Stieltjes inversion a.e., Poisson integral of `|f̂|²`) | — (§1.14 `ae_tendsto_poissonKernel`) |
| 1.18.54 | `tendsto_tail_pK`, `tendsto_poissonInt_of_continuousAt`, `one_div_sokhotski`, `dlmf_1_18_54` (Sokhotski–Plemelj, integrable `f`, continuous at `x`, `ℋf(x)` exists) (`Section18Plemelj.lean`). **Discrepancy:** `f ∈ C(X)` insufficient: `dlmf_1_18_54_counterexample` (`f = 1` on `[0,∞)`) | `tendsto_integral_peak_smul_of_integrable_of_tendsto`, `not_integrableOn_Ioi_inv`; §1.14 `dlmf_1_14_42` |
| 1.18.55–1.18.58, §1.18(vi) Example 1 | **`dlmf_1_18_55`** (`λ > 0`), **`dlmf_1_18_56`**, **`dlmf_1_18_57`** under the conditions 1.18.58, which are weaker than those of 10.22.77 (`exists_htK_le`: the kernel is `O(1/y)`, uniformly in `R`) (`Section18Bessel.lean`, 2026-12-28); real `ν > −1`; `f` of bounded variation near `x` instead of piecewise `C¹` | — (10.13.1, 10.22.77) |
| 1.18.59, Example 2 | `cosMoment`, `sinMoment`, `dlmfFourier_eq_moments`, `dlmf_1_18_59_partial` (= symmetric Fourier inversion), `dlmf_1_18_59` (BV, via 1.14.3), `dlmf_1_18_59_smooth` (C¹, via 1.14.4), `dlmf_1_18_59_even`/`_odd` (cosine/sine pairs) (`Section18SinCos.lean`) | `integral_neg_eq_self`, `integral_comp_neg_Ioi` |
| §1.18(vii) | **Descriptive (references only)**: band spectra for periodic `q`, Anderson localization, the almost Mathieu equation; no equations. Not formalized | — |
| 1.18.60–1.18.65, §1.18(viii) | `hatC`, `hatP`, `pointFun`, `contSuper`, `dlmfInner_U`, `dlmfInner_withLp`, `dlmfInner_lp`, `hatP_eq`, `dlmf_1_18_60` (weak), `dlmf_1_18_61`, `dlmf_1_18_62` (weak), `dlmf_1_18_63` (weak), `dlmf_1_18_64`, `dlmf_1_18_65` (`Section18Mixed.lean`; `U : V ≃ₗᵢ WithLp 2 (L²σ_c × ℓ²(ι))`) | `WithLp.prod_inner_apply`, `WithLp.prod_norm_sq_eq_of_L2`, `lp.inner_single_left`, `lp.hasSum_single`, `prodContinuousLinearEquiv` |
| 1.18.66 | `truncW`, `diagOp`, `diagOp_apply`, `mixedSpectralOp`, `dlmfInner_mixedSpectralOp` (analog of 1.18.51), `mixedResolvent`, `dlmf_1_18_66`; poles `norm_sub_ofReal_ge`, `tendsto_sub_ofReal_nhdsNE`, `dlmf_1_18_66_residue` (residue `|f̂(λₘ)|²` at isolated `λₘ < 0`); resonances/dilatation descriptive | `tendsto_tsum_of_dominated_convergence` (Tannery), `tendsto_integral_filter_of_dominated_convergence` |
| §1.18(viii) Example 1 | `wellFun`, `expShift`, `integral_expShift_mul_deriv_deriv`, `exists_radius_testFunction`, `dlmf_1_18_viii_delta_well` (δ-well eigenfunction `e^{−α\|x−a\|/2}`, eigenvalue `−α²/4`, distributional), `memLp_wellFun`, `delta_well_eigenvalue_neg`; `trialFun`, `kinetic_trialFun`, `tendsto_kinetic_trialFun`, `tendsto_potential_trialFun`, `dlmf_1_18_viii_trial` (`∫q < 0` ⇒ negative energy) (`Section18BoundState.lean`); **Simon's theorem** `dlmf_1_18_viii_simon` (continuous `q` supported in `[−R, R]`, `∫q ≤ 0`, `q < 0` somewhere ⇒ `κ > 0`, nonzero `ψ ∈ L²`, `−ψ″ + qψ = −κ²ψ`) by shooting: `simonU`, `simonG`, `simonG_k0_pos`, `simonG_zero_neg` (Jacobi identity), `exists_simonG_eq_zero`, `simonU_left`/`simonU_right` (exponential tails) (`Section18Simon.lean`), on linear-ODE infrastructure `volterraIter`, `odeSol`, `odeSolD`, `continuous_odeSol` (joint in parameter), `hasDerivAt_odeSol(D)`, `ode2_eq_zero(_left/_right)` (Grönwall uniqueness) (`Section18ODE.lean`). 2D analog not formalized; DLMF omits Simon's decay hypothesis (compact support used) | `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `Measure.integral_comp_mul_left`, `continuousOn_tsum`, `Continuous.integral_hasStrictDerivAt`, `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`, `intermediate_value_Icc`, `IsLocalMin.hasDerivAt_eq_zero` |
| 1.18.67, §1.18(viii) Example 2 | `radialOp` (`ℒ_ℓ`); `laplacianXYZ`, `deriv_deriv_line`, `laplacianXYZ_radial` (`Δ(g(r)(x+iy)^ℓ) = (g″ + 2(ℓ+1)g′/r)(x+iy)^ℓ`), `dlmf_1_18_67` (`−½Δψ + Vψ = (ℒ_ℓ u)/r^{ℓ+1} · (x+iy)^ℓ` for `ψ = u/r^{ℓ+1} · (x+iy)^ℓ`), `dlmf_1_18_67_eigen` (`Section18Radial3D.lean`); `radialBoundary`, `hasDerivAt_radialBoundary` (Hardy-type identity), `radial_energy_le`, `radial_eigen_eq_zero` (`V ≥ −1/(8r²)` ⇒ no negative eigenvalue), `tendsto_radialBoundaryForm_of_hasDerivAt`, `shallowWell`, `dlmf_1_18_viii_shallow_well` (a well with no bound state for any `ℓ`), `radial_L2_weight` (`Section18Radial.lean`); Coulomb `V = −1/r`: `coulombCoeff`, `coulombPoly`, `coulombResidual_eq_zero`, `coulombFun`, `radialOp_coulombFun`, `memLp_coulombFun`, `coulombEigenvalue`, `dlmf_1_18_viii_coulomb` (eigenvalues `−1/(2n²)`, `n ≥ ℓ+1`, accumulating at `0`), `integral_coulombFun_mul` (orthogonality) (`Section18Coulomb.lean`). Only `Y_ℓ^ℓ` (`(x+iy)^ℓ`) in the reduction; deep-well existence and the Bethe–Salpeter transform pair not formalized. DLMF imprecision: the measure `r² dr` belongs to `R = u/r`, not to the `u` of 1.18.67 (measure `dr`) | `Polynomial.coeff_X_pow_mul'`, `Polynomial.coeff_derivative`, `integrable_of_isBigO_exp_neg`, `intervalIntegral_tendsto_integral_Ioi`, `HasDerivAt.ofReal_comp`, `HasDerivAt.comp_ofReal` |
| 1.18.68–1.18.70, §1.18(ix) Self-Adjoint Operators | `dlmf_1_18_68` (adjoint domain = bounded `sup |⟨Tv,w⟩|`), `dlmf_1_18_69`, `IsSymmetricDLMF` (1.18.70), `IsSymmetricDLMF.le_adjoint` (`T ⊂ T*`), `le_adjoint_adjoint` (`T ⊂ T** ⊂ T*`), `adjoint_antitone`, `adjoint_adjoint_adjoint`, `IsEssentiallySelfAdjointDLMF`, `isEssentiallySelfAdjoint_iff` (`Section18Unbounded.lean`) | `LinearPMap.adjoint`, `LinearPMap.adjoint_isFormalAdjoint`, `IsFormalAdjoint.le_adjoint`, `LinearPMap.isSelfAdjoint_def` |
| §1.18(ix) Spectrum of an Operator | `shiftOp`, `ResolventBounded`, `resolventSetDLMF`, `spectrumDLMF`, point/continuous/residual parts, `mem_pointSpectrumDLMF_iff`, `spectrumDLMF_eq_union`, `spectrumDLMF_disjoint`, `spectrumDLMF_toPMap` (= Banach-algebra spectrum), `spectrumDLMF_bounded`, `IsSelfAdjoint.mem_resolventSetDLMF_iff`, `IsSelfAdjoint.spectrumDLMF_real` (real, closed, no residual), `IsSymmetricDLMF.inner_eq_zero_of_eigen`, `eigenspaceDLMF`, `IsSelfAdjoint.exists_hilbertBasis_eigenspace` (`Section18OpSpectrum.lean`) | `spectrum.isCompact`, `ContinuousLinearMap.isUnit_iff_bijective`, `AntilipschitzWith.isClosed_range`, `Submodule.topologicalClosure_eq_top_iff`, `exists_hilbertBasis` |
| §1.18(ix) Self-adjoint extensions of a symmetric Operator | `deficiencySpace` (`N_z`), `deficiencySpace_eq_orthogonal`, `dlmf_1_18_ix_deficiency_const` (`dim N_z` constant per half-plane), `deficiencyIndices` (`Section18Deficiency.lean`); `isClosed_range_shiftOp`, `vonNeumann_decomp`/`vonNeumann_unique` (`D(T*) = D(T**) ⊕ N_i ⊕ N_{−i}`), `boundaryForm`, `vonNeumannExt`, `vonNeumannExt_isSelfAdjoint_iff`, `eq_vonNeumannExt_of_selfAdjoint` (Cayley map), `exists_selfAdjoint_ext_iff` (`⇔ N_i ≅ N_{−i}`), `exists_selfAdjoint_ext_iff_finrank`, `rank_eq_of_selfAdjoint_ext` (`Section18VonNeumann.lean`). DLMF imprecisions: `U` must be onto; `n₊ = n₋` must mean Hilbert dimension | `Submodule.orthogonal_orthogonal_eq_closure`, `Submodule.exists_add_mem_mem_orthogonal`, `LinearPMap.adjoint_isClosed`, `IsLocallyConstant.apply_eq_of_preconnectedSpace`, `stdOrthonormalBasis` |
| §1.18(ix) Self-adjoint extensions of (1.18.28) and the Weyl alternative | `minOp` (ℒ on `C²_c(X)` ⊂ `L²(X)`), `isSymmetricDLMF_minOp`, `dlmf_1_18_ix_maxDomain` (`𝒟(ℒ*)` = distributions `ℒw ∈ L²`) (`Section18WeylMin.lean`); `integral_primitive_mul_deriv` (Fubini IBP), `ae_eq_affine_of_integral_deriv_deriv` (2nd-order du Bois-Reymond), `weak_regularity` (`Section18WeylReg.lean`); `dlmf_1_18_ix_deficiency_iff` (`N_z` = ordinary `L²` solutions), `dlmf_1_18_ix_finrank_le` (`dim ∈ {0,1,2}`), `dlmf_1_18_ix_conj_iff`, `dlmf_1_18_ix_deficiency_eq`, `dlmf_1_18_ix_exists_selfAdjoint` (`Section18WeylDef.lean`); complex ODE existence `exists_solution_on` (`Section18WeylODE.lean`); `dlmf_1_18_ix_weyl_alternative` (`n₁, n₂ ∈ {1,2}`) (`Section18WeylEnd.lean`); `finrank_eq_two_iff` (limit circle ⇔ all solutions `L²`), `dlmf_1_18_ix_index_indep` (independent of `c`, `z`), `exists_decomp_of_finrank_one`, `side_identity`, `dlmf_1_18_ix_index_formula` (`n = n₁ + n₂ − 2`) (`Section18WeylLP.lean`). Boundary values (1.18.71): `IsBoundaryValue`, `maxRep` (`C¹` representative), `graphBounded_of_tendsto` (Banach–Steinhaus), `dlmf_1_18_71_left`/`_right` (limits `α f + β f′` are boundary values at `a`/`b`) (`Section18WeylBV.lean`); cut-offs `mem_adjoint_cutoff`, `dlmf_1_18_ix_boundary_values_LP_left`/`_right` (`n₁ = 1` ⇒ no nonzero boundary values at `a`) (`Section18WeylBV2.lean`); Lagrange identity, `wronskianBV`, Plücker identity, `boundaryValuesLeft`/`Right`, `dlmf_1_18_ix_boundaryValuesLeft_LC` (`n₁ = 2` ⇒ two-dimensional class) (`Section18WeylLC.lean`); `dlmf_1_18_ix_ext_LP_LP` (`ℒ*` unique s.a. extension), `dlmf_1_18_ix_ext_LC_LP`/`_LP_LC` (s.a. extensions = `ker B₁` resp. `ker B₂`) (`Section18WeylExt.lean`). DLMF error: with limit circle at both ends not every s.a. extension is given by separated conditions `B₁ = 0, B₂ = 0` (D–S Cor. XIII.2.31 requires separated conditions); counterexample `dlmf_1_18_ix_ext_LC_LC_counterexample` (`q = 0` on `(0,1)`, extension through `e^{2πix}`) (`Section18WeylCounter.lean`) | `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `ContDiffBump.normed`, `integral_integral_swap`, `Submodule.mkQ`, `rank_eq_of_equiv_equiv`, `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right` |

## Chapter 2: Asymptotic Approximations

### §2.1 Definitions and Elementary Properties (`Azurite/Texts/DLMF/Chapter2/Section1*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| §2.1(i) setting | `approachIn` (`x → c` in `𝐗` as `𝓝[𝐗 ∖ {c}] c`), `approachIn_neBot_iff` (proper iff `c` is a limit point), `approachIn_univ` | `AccPt`, `nhdsWithin` |
| 2.1.1–2.1.3 | `AsympEqDLMF`, `IsLittleODLMF`, `IsBigODLMF` (literal ratio definitions along any filter), `IsBigOOnDLMF` (`O` on a whole set); `dlmf_2_1_1`, `dlmf_2_1_2`, `dlmf_2_1_3`, `dlmf_2_1_3_on` (= Mathlib's when `φ` is eventually nonzero) | `isEquivalent_iff_tendsto_one`, `isLittleO_iff_tendsto'`, `isBigO_iff_div_isBoundedUnder` |
| 2.1.4–2.1.7 | `dlmf_2_1_4` (`tanh x ∼ x`), `dlmf_2_1_5`, `dlmf_2_1_5_sector` (`\|ph x\| ≤ ½π − δ`), `dlmf_2_1_5_ray`, `dlmf_2_1_5_not_halfPlane` (fails in `\|ph x\| < ½π`, along `1 + it`), `dlmf_2_1_6` (bound `1` on all of `ℤ`), `dlmf_2_1_7` | `hasDerivAt_iff_tendsto_slope`, `Complex.cos_arg`, `tendsto_norm_atTop_iff_cobounded`, `Real.sin_add_int_mul_pi`, `Real.abs_sin_le_abs` |
| 2.1.8–2.1.9 | `dlmf_2_1_8` (DLMF's partial-sum convergence near `0`; bounded terms at one point + geometric domination), `dlmf_2_1_9` | `Filter.Tendsto.bddAbove_range`, `tsum_of_norm_bounded`, `Complex.norm_exp_sub_one_sub_id_le` |
| 2.1.10 | `littleOSet`, `bigOSet`; `dlmf_2_1_10_1` (`o ⊆ O`), `dlmf_2_1_10_2` (`o + o ⊆ o`), `dlmf_2_1_10_1_not_reversible`. DLMF imprecision: the second relation is reversible (`dlmf_2_1_10_2_reverse`, `dlmf_2_1_10_2_eq`) | `Set.mem_add` |
| 2.1.11 | `dlmf_2_1_11` (`f` continuous on `[a, ∞)`, complex `ν`); `isLittleO_integral_Ioi` (integrating `o` over tails) (`Section1Integration.lean`) | `integral_Ioi_cpow_of_lt`, `integral_Ioi_rpow_of_lt`, `integrableOn_Ioi_cpow_of_lt` |
| 2.1.12 | `dlmf_2_1_12_const` (`ℜν < −1`: tends to a constant `L`, `∼ L` if `L ≠ 0`), `dlmf_2_1_12_log` (`ν = −1`), `dlmf_2_1_12_pow` (`ℜν > −1`); `isLittleO_intervalIntegral` (integrating `o` over divergent integrals) | `integral_cpow`, `integral_rpow`, `integral_inv_of_pos`, `intervalIntegral_tendsto_integral_Ioi` |
| §2.1(ii) Ritt's theorem | `sectorDLMF`, `closedSectorDLMF`, `closedBall_subset_sectorDLMF`, `ritt_bound` (Cauchy estimate), `dlmf_2_1_ii_ritt` (`O`), `dlmf_2_1_ii_ritt_littleO` (`o`) (`Section1Ritt.lean`) | `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `Complex.arg_mul`, `DifferentiableOn.diffContOnCl_ball` |
| 2.1.13–2.1.15 | `IsAsympExpansionDLMF` (literal), `HasPowExpansion` (expansion in powers of any `y → 0`, via `PowerSeries.trunc`), `isAsympExpansionDLMF_iff`, `dlmf_2_1_15`, `dlmf_2_1_iii_unique` (`Section1Expansion.lean`) | `PowerSeries.trunc_trunc_mul_trunc`, `Polynomial.X_pow_dvd_iff`, `tendsto_inv₀_cobounded` |
| 2.1.16 | `IsAsympExpansionAtDLMF`, `isAsympExpansionAtDLMF_iff`, `dlmf_2_1_16_iff_tendsto`, `dlmf_2_1_iii_unique_at` | |
| §2.1(iii) prose | `dlmf_2_1_iii_convergent` (convergent series), `dlmf_2_1_iii_add`/`_sub`/`_const_mul`/`_mul` (Cauchy product)/`_div` (`b₀ ≠ 0`); `dlmf_2_1_iii_deriv` (termwise differentiation in properly interior closed sectors, via Ritt) and `dlmf_2_1_iii_deriv_counterexample` (`e^{−x} sin(eˣ)`: null expansion, derivative has none). Substitution, logarithms and powers ("compare Olver") and the remark on several expansions are not formalized | `PowerSeries.mul_inv_cancel`, `Summable.sum_add_tsum_nat_add` |
| 2.1.17 | `dlmf_2_1_17` (`0`, `e^{−z}`, `e^{−√z}` in `\|ph z\| ≤ ½π − δ`) | `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` |
| §2.1(iii) existence | `dlmf_2_1_iii_exists_sector` (any sector `\|ph(ze^{−iθ})\| < ω ≤ π`), `dlmf_2_1_iii_exists_real` (positive real axis, real analytic), `dlmf_2_1_iii_exists_at` (2.1.16, sector with vertex `c`): infinitely many analytic functions with given coefficients (Ritt's construction `∑ aₛz^{−s}(1 − e^{−βₛ(ze^{−iθ})^{1/4}})` + null functions `e^{−(ze^{−iθ})^{1/4}}`) (`Section1BorelRitt.lean`) | `differentiableOn_tsum_of_summable_norm`, `norm_image_sub_le_of_norm_deriv_le_segment_01'`, `AnalyticAt.restrictScalars`, `Set.infinite_of_injective_forall_mem` |
| §2.1(iv) sectors | `dlmf_2_1_iv_sector` (closed sector `α ≤ ph x ≤ β`: 2.1.13 uniform in `ph x`) (`Section1Uniform.lean`) | `Complex.norm_mul_exp_arg_mul_I`, `Complex.arg_real_mul` |
| 2.1.18 | `IsUnifAsympExpansionDLMF`, `IsUnifAsympExpansionAtDLMF` (finite `c`), `.isAsympExpansion`, `.isAsympExpansionAt`; `dlmf_2_1_iv_not_uniform` (`e^{−x/u}`) | |
| 2.1.19–2.1.21 | `IsAsympScaleDLMF`, `IsGenAsympExpansionDLMF`, `IsUnifGenAsympExpansionDLMF`; `isAsympExpansionDLMF_iff_gen` (Poincaré = scale `x^{−s}`), `term_isBigO`, `remainder_isLittleO`, `isGenAsympExpansion_trivial` (non-uniqueness) (`Section1Generalized.lean`) | |
| §2.1(v) prose | `dlmf_2_1_v_mul_counterexample` (multiplication fails: scale `1, x⁻¹, x⁻³, x⁻⁴, …`), `dlmf_2_1_v_convergent_wrong_sum` (`e^{−x} ∼ 0`, series converges to `0`) | |

### §2.2 Transcendental Equations (`Azurite/Texts/DLMF/Chapter2/Section2*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 2.2.1–2.2.2 | `rootDLMF`, `rootDLMF_spec` (unique root for `y > f(a)`), `tendsto_rootDLMF`, `dlmf_2_2_2` (`x(y) ∼ y`). DLMF imprecision: continuity on `(a, ∞)` alone is not enough, `f` must be continuous at `a` (`dlmf_2_2_1_counterexample`) (`Section2.lean`) | `intermediate_value_Ioo`, `StrictMonoOn.injOn` |
| 2.2.3–2.2.6 | `tlogF`, `tlogT`, `dlmf_2_2_3`, `dlmf_2_2_4`, `dlmf_2_2_5`, `dlmf_2_2_6` (via `\|√(1+u) − 1 − u/2\| ≤ u²/2`) | `strictMonoOn_of_deriv_pos`, `Real.tendsto_pow_log_div_mul_add_atTop` |
| Lagrange's formula | `lagrange_inversion` (formal, `n[wⁿ]H(Ψ) = [v^{n−1}]H′φⁿ`, not in Mathlib), `lagrangeF`, `inv_subst_eq_lagrangeF` (`Section2Lagrange.lean`) | `PowerSeries.derivative_subst`, `PowerSeries.derivative_inv'`, `PowerSeries.eq_X_pow_mul_shift_add_trunc` |
| 2.2.7–2.2.8 | `dlmf_2_2_8` (reversion: `x − y ∼ −F₀ − F₁y⁻¹ − ⋯`), `dlmf_2_2_8_coeff` (`sFₛ` is the `x⁻¹` coefficient of `f(x)ˢ`); `exists_reversion_series`, `HasPowExpansion.div_var`, `.pow`, `isBigO_eval_sub_eval`, `coeff_mul_subst_trunc` (`Section2Reversion.lean`). Validity in `ℂ` and the Airy applications are references only | `PowerSeries.substInvOfIsUnit`, `PowerSeries.subst_substInvOfIsUnit_right`, `Polynomial.sub_dvd_eval_sub`, `geom_sum₂_mul` |

### §2.3 Integrals of a Real Variable (`Azurite/Texts/DLMF/Chapter2/Section3*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 2.3.1–2.3.2 | `laplaceIntegral` (improper `lim ∫₀^R`), `laplaceTerm`, `dlmf_2_3_2` (convergence for large `x`, `q` smooth on `(−δ, δ)`, `q` integrable on each `[0, R]`); `laplaceFin_iter` (parts on `[0, δ/2]`), `laplace_tail_le` (tail `O(e^{−(x−x₀)b})` by parts against the primitive of `e^{−x₀t}q`) (`Section3Laplace.lean`) | `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `intervalIntegral.continuousOn_primitive_interval'` |
| 2.3.3 | `sigmaDLMF`, `dlmf_2_3_3` (error `≤ \|q⁽ⁿ⁾(0)\|/(xⁿ(x − σₙ))`, needs `q⁽ⁿ⁾(0) ≠ 0`); `laplace_error_le` (any `σ` with `\|q⁽ⁿ⁾(t)\| ≤ \|q⁽ⁿ⁾(0)\|e^{σt}`), `iteratedDeriv_growth`, `laplaceIntegral_eq_integral`, `dlmf_2_3_2_of_sigma` | `integral_Ioi_mul_deriv_eq_deriv_mul`, `integral_exp_mul_Ioi`, `integrable_of_isBigO_exp_neg` |
| 2.3.4 | `fourierTerm`, `invPowScale`, `dlmf_2_3_4` (generalized expansion, scale `x^{−(s+1)}`), `dlmf_2_3_4_error` (`≤ x⁻ⁿ 𝒱_{a,b}(q⁽ⁿ⁻¹⁾)`); `fourier_ibp_iter` (`Section3Fourier.lean`) | `intervalIntegral.integral_mul_deriv_eq_deriv_mul` |
| 2.3.5 | `fourierIoiIntegral`, `fourierTermIoi`, `dlmf_2_3_5` (uniform convergence as `TendstoUniformlyOn` of the partial integrals), `dlmf_2_3_5_error`; `not_tendsto_exp_I_mul` (boundary terms at `∞` vanish) | `TendstoUniformlyOn`, `tendsto_nhds_unique` |
| 2.3.6 | `dlmf_2_3_6` (= `dlmf_1_4_34`) | |
| 2.3.7–2.3.8 | `watsonExp` (`αₛ = (s+λ)/μ`), `dlmf_2_3_8` (Watson's lemma for the improper `laplaceIntegral`; `q` measurable, integrable on each `[c, R]`, `c > 0`), `watson_bound`, `watson_near_zero` (general kernel `f(xt)` on `(0, b]`), `intervalIntegrable_zero_of_bound`, `laplace_tail_exists` (`Section3Watson.lean`) | `Real.Gamma_eq_integral`, `Real.GammaIntegral_convergent`, `integral_comp_mul_left_Ioi` |
| 2.3.9 | `dlmf_2_3_9` (scale `x^{−αₛ} ln x`, via `ln t = ln(xt) − ln x`), `hasDerivAt_Gamma_integral` (`Γ′(α) = ∫ u^{α−1} ln u e^{−u}`), `abs_log_le_rpow_add_rpow_neg` | `Complex.hasDerivAt_GammaIntegral`, `HasDerivAt.real_of_complex`, `Real.abs_log_mul_self_rpow_lt` |
| 2.3.10–2.3.12 | `dlmf_2_3_12` (`𝓜f` = Mathlib `mellin`; piecewise continuity weakened to measurability + local integrability), `mellin_ofReal_eq`, `eventually_exp_neg_mul_rpow_le_rpow_neg` (`Section3WatsonGeneral.lean`) | `mellin`, `integrableOn_rpow_mul_exp_neg_mul_rpow`, `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` |
| 2.3.13–2.3.15 | `dlmf_2_3_15` (conditions (a)–(c) on a range `S ⊆ (a, ∞)` containing some `(a, a + δ)`); `laplace_method_core` (`Section3LaplaceMethod.lean`: substitution `w = p(t) − p(a)` near `a` + `watson_near_zero`, exponentially small remainder); `laplace_p'_eventually_pos`, `laplace_p_tendsto` | `integral_image_eq_integral_abs_deriv_smul`, `integrableOn_image_iff_integrableOn_abs_deriv_smul`, `strictMonoOn_of_deriv_pos`, `intermediate_value_Icc` |
| 2.3.16 | `dlmf_2_3_16` (as `t → a+`, equivalent to `v → 0+`); `laplaceMethod_formal` (`Q(μP + XP′)⁻¹P^{(μ−λ)/μ} = B(XP^{1/μ})`), `HasPowExpansion.change_var`, `rpowPS` + laws, `HasPowExpansion.rpow`, `HasPowExpansion.subst`, `lagrange_inversion_second` (`Section3LaplaceSeries.lean`, `Section3LaplaceCoeff.lean`) | `Real.one_add_rpow_hasFPowerSeriesAt_zero`, `PowerSeries.binomialSeries_add`, `PowerSeries.derivative_subst`, `PowerSeries.substInvOfIsUnit` |
| 2.3.17 | `dlmf_2_3_17` (`b₀, b₁, b₂` in DLMF's closed forms), via `coeff_rpowPS_one_two` | |
| 2.3.18 | `laplaceMethodCoeff` (`bₛ = (1/μ)[tˢ]QP^{−(λ+s)/μ}`), `dlmf_2_3_18` (the expansion of `q/v^{(λ+s)/μ}` in `(t − a)^{k−s−1}`; residue = coefficient of `(t − a)^{−1}`) | |
| 2.3.19–2.3.20 | `dlmf_2_3_20` (`∫₀^∞ e^{ixt}q(t) dt ∼ ∑ e^{(s+λ)πi/(2μ)} Γ((s+λ)/μ) aₛ x^{−(s+λ)/μ}`; `q` smooth on `(0, ∞)`, differentiated expansions at `0+`, uniform convergence with base point `1`); `spCutoff`, `spTail`, `spTail_ibp_iter`, `fourier_cutoff_model` (contour rotation `∫₀^∞ t^{α−1}e^{ixt}φ`), `fourier_remainder`, `powSumDeriv`, `integral_rpow_mul_cexp_neg_complex` (`Section3StationaryPhase.lean`) | `Real.smoothTransition`, `Complex.GammaIntegral`, `integral_comp_mul_left_Ioi` |
| 2.3.21 | `dopF` (`F ↦ F′/p′`), `statP` (`P₀ = q`, `Pₛ₊₁ = −(Pₛ/p′)′`... as DLMF's recursion), `DExp` (differentiated power expansions), `lopPS`, `statP_sub_bound` (`Section3StationaryExp.lean`); `exists_smooth_inverse`, `contDiffOn_statP_comp`, `iteratedDeriv_statP_comp` (`Section3StationaryInv.lean`) | `HasStrictDerivAt.to_local_left_inverse`, `contDiffOn_of_locally_contDiffOn` |
| 2.3.22–2.3.23 | `dlmf_2_3_23_d` (case `p(b) = ∞`: expansion with scale `e^{ixp(a)}x^{−αₛ}` of the improper integral, `upperEnd S` = filter `t → b−`), `dlmf_2_3_23` (case `p(b)` finite: two-index error bound `C(x^{−α_N} + x^{−(M+1)})` for the difference from both series), `statP_comp_expansion`, `fourier_endpoint_iter` (`Section3StationaryGeneral.lean`) | `intervalIntegral.integral_deriv_smul_comp'` |
| 2.3.24–2.3.28 | `BleisteinPhase` (`p` `C²` on an open interval `J ∋ 0, α`, `p′(α) = 0`, `p″(α) ≠ 0`, `(t − α)p′(t) > 0`), `bleisteinA` (`a` with the sign of `α`), `bleisteinW`, `dlmf_2_3_25`, `dlmf_2_3_26`, `dlmf_2_3_27`, `dlmf_2_3_27_unsigned_ne` (DLMF's unsigned `a` fails for `α < 0`), `dlmf_2_3_28` (`bleisteinDeriv`; `p″(α)^{1/2}` at `α` by L'Hôpital), `tendsto_bleisteinDeriv`, `strictMonoOn_W` (`Section3BleisteinChange.lean`) | `HasDerivAt.lhopital_zero_nhdsNE`, `strictMonoOn_of_deriv_pos`, `HasDerivAt.sqrt` |
| 2.3.29–2.3.31 | `bleisteinAmp` (`f` of 2.3.30), `dlmf_2_3_29` (any measurable `t`-range `S ⊆ J ∩ (0, ∞)`), `dlmf_2_3_29_Ioo` (`κ = w(k)`, `image_Ioo`), `integrableOn_iff`; 2.3.31 enters as a uniform Taylor remainder bound | `integral_image_eq_integral_abs_deriv_smul`, `integrableOn_image_iff_integrableOn_abs_deriv_smul`, `measurable_image_of_fderivWithin` |
| 2.3.32–2.3.33 | `bleisteinF` (`Fₛ`), `bleisteinG` (`\|τ − y\|ˢ` majorant), `dlmf_2_3_33` (term-by-term integral `= x^{−(λ+s)/2}Fₛ(a√x)`), `dlmf_2_3_32` (uniform in `α`: error after `n` terms `≤ K x^{−(λ+n)/2}Gₙ(a√x)`, given a uniform Taylor remainder bound and `κ ≥ a + δ`), `dlmf_2_3_32_even` (`Gₙ = Fₙ`), `dlmf_2_3_32_integral` (for `I(α, x)` via 2.3.29), `bleisteinF_zero` (`Fₛ(0) = 2^{(λ+s)/2−1}Γ((λ+s)/2)`) (`Section3Bleistein.lean`) | `integral_comp_mul_left_Ioi`, `integrableOn_rpow_mul_exp_neg_mul_sq`, `integral_rpow_mul_exp_neg_mul_rpow` |

### §2.4 Contour Integrals (`Azurite/Texts/DLMF/Chapter2/Section4*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 2.4.1 | `laplaceIntegralC` (improper `lim ∫₀^R e^{−zt}q`, complex `z`), `watsonExpC`, `watsonSector δ` (`\|ph z\| ≤ π/2 − δ`), `dlmf_2_4_1` (`λ` complex with `ℜλ > 0`; expansion along `cobounded ℂ ⊓ 𝓟 (watsonSector δ)`, principal powers); `integral_cexp_mul_cpow` (`∫₀^∞ e^{−zt}t^{a−1} = Γ(a)z^{−a}`, `ℜa, ℜz > 0`, by analytic continuation in `z`), `watsonC_near_zero`, `laplace_tail_le_complex`, `laplace_tail_exists_complex` (tail `≤ B(1 + \|z − x₀\|/(ℜz − x₀))e^{−(ℜz−x₀)b}`), `norm_cpow_neg_ge` (`Section4Watson.lean`) | `integral_cpow_mul_exp_neg_mul_Ioi`, `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, `norm_cpow_of_ne_zero`, `norm_mul_cos_arg` |
| 2.4.1 (rotation) | `WatsonSector` (`q` analytic in `α₁ < ph t < α₂`, 2.3.7 and `O(e^{σ\|t\|})` on closed subsectors), `laplaceRay q θ z` (transform along `ph t = θ`), `WatsonSector.dlmf_2_4_1_ray` (branch `e^{iθαₛ}(ze^{iθ})^{−αₛ}`), `dlmf_2_4_1_ray'` (principal powers for `\|ph z + θ\| ≤ π/2 − δ`), `laplaceRay_eq` (rotation of the path by Cauchy on the `exp`-image of a rectangle), `laplaceRay_zero`, `laplaceCont` (continuation along the ray adapted to `ph z`), `dlmf_2_4_1_sector` (2.4.1 in any closed sector inside `−α₂ − π/2 < ph z < −α₁ + π/2`, via a finite grid of rays), `laplaceCont_eq_laplaceIntegralC`; `WatsonSector.bound`, `cpow_polar`, `branch_eq`, `IsGenAsympExpansionDLMF.comp_tendsto'`/`scale_const_mul` (`Section4WatsonRotation.lean`) | `integral_boundary_rect_eq_zero_of_differentiableOn`, `intervalIntegral.integral_deriv_smul_comp'`, `arg_mul_cos_add_sin_mul_I`, `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` |
| 2.4.2–2.4.3 | `dlmf_2_4_2_continuousOn` (`Q = ℒq` continuous in `ℜz ≥ c` for `e^{−ct}q` integrable), `dlmf_2_4_2_analyticOnNhd` (analytic in `ℜz > c`), `dlmf_2_4_3` (inversion for `q` with continuous derivative on `(0, ∞)`, any `σ ≥ c`; via `dlmf_1_14_20_bv'`, the §1.14(iii) inversion under integrability of `e^{−σt}q` instead of exponential growth), `bromwichPartial`/`bromwich` (`(2πi)^{−1}∫_{σ−iη}^{σ+iη}` with `z = σ + iy`), `boundedVariationOn_Icc_of_deriv`, `bromwich_Gamma_cpow` (`ℒ^{−1}(Γ(α)z^{−α}) = t^{α−1}`) (`Section4Inverse.lean`) | `continuousOn_of_dominated`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `ContDiffOn.exists_lipschitzOnWith`, `LipschitzOnWith.locallyBoundedVariationOn` |
| 2.4.4–2.4.5 | `dlmf_2_4_5` (`Q` analytic in `ℜz > c₀`, `0 ≤ c₀ < c`, with 2.4.4 and its differentiated form as `z → ∞` in `ℜz ≥ c`: the inverse integral converges for every `σ ≥ c`, is independent of `σ`, and `q = bromwich Q c` has the expansion 2.3.7 as `t → 0+`); `DecayHalfPlane` (power bounds on `G`, `G′`), `bound_of_isBigO_halfPlane`, `bromwichPartial_ibp` (one integration by parts), `DecayHalfPlane.tendsto_bromwichPartial`, `bromwich_shift_le` (Cauchy on rectangles), `norm_bromwich_le` (`≤ (2πt)^{−1}e^{σt}K′σ^{−p}J(p+1)`, used with `σ = 1/t`), `integral_line_rpow`; `dlmf_2_4_5_not_absolutely` (DLMF's "converges absolutely" fails for `Γ(λ)z^{−λ}`, `λ ≤ 1`) | `integral_boundary_rect_eq_zero_of_differentiableOn`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `integrable_rpow_neg_one_add_norm_sq`, `integrableOn_Ioi_rpow_iff` |
| 2.4.6–2.4.9 | `fourierPartial`/`fourierLim` (`lim ∫_{−η}^{η} g e^{itτ}`), `UnifConvTails T g` (uniform convergence at each limit for `t ≥ T`), `dlmf_2_4_7`, `fourierLim_exists`, `tendsto_fourierLim_zero` (Riemann–Lebesgue + uniform tails), `dlmf_2_4_8` (`q = f + o(e^{ct})`), `tendsto_zero_of_tail_cauchy` (boundary terms vanish: `|g(η)| → L ≠ 0` would make `e^{iη}` converge), `fourierLim_ibp`, `fourierLim_ibp_iter`, `iteratedDeriv_comp_line`, `dlmf_2_4_9` (`q = f + o(t^{−m}e^{ct})`) (`Section4Haar.lean`) | `dlmf_1_8_10`, `cauchySeq_tendsto_of_complete`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `exp_nat_mul_two_pi_mul_I`, `AnalyticOnNhd.iterated_deriv` |
| 2.4.10–2.4.11 | `logBr ω z` (branch of `log` with `ℑ ∈ (ω − π, ω + π]`), `brPow ω c z` (`(t−a)^c` with `ph(t−a)` near `ω`), `sectorBr ω α` (`\|ph z − ω\| < α`), `brPow_polar`, `norm_brPow_le`, `hasDerivAt_brPow`, `mem_slitPlane_of_mem_sectorBr` (`Section4LaplaceBranch.lean`); `UnifSetup` (`P = p₀ + p₁(t−a) + ⋯` analytic, `P(a) ≠ 0`, `ph p₀ = φ₀`), `LogP`, `unif` (`w = (t−a)P(t)^{1/μ}`, the §2.3(iii) substitution), `unifInv` (analytic local inverse, `AnalyticAt.analyticAt_localInverse`), `laplaceG` (`G(w) = e^{−((λ−1)/μ)log P} Q dt/dw`, the function whose Taylor coefficients give `bₛ`), `analyticAt_laplaceG`, `brPow_unif_mu` (`p(t) − p(a) = w^μ`), `brPow_unif`, `unif_mem_sectorBr` (`Section4LaplaceUnif.lean`) | `AnalyticAt.analyticAt_localInverse`, `HasStrictDerivAt.localInverse`, `HasStrictDerivAt.eventually_right_inverse` |
| 2.4.12–2.4.13 | `laplaceContour` (`∫₀^B e^{−zp(γ(u))}q(γ(u))γ′(u) du`), `LaplaceContour` (DLMF (a)–(c) with `θ₂ − θ₁ < π`, `\|θᵢ + μω + ph p₀\| < π/2`), `laplaceCoeff` (`bₛ = gₛ/μ`), `LaplaceContour.dlmf_2_4_12` (`e^{zp(a)}I(z) ∼ Σ Γ((s+λ)/μ) bₛ z^{−(s+λ)/μ}` along `cobounded ℂ ⊓ 𝓟 {θ₁ ≤ ph z ≤ θ₂}`, principal powers); `LaplaceContour.exists_local` (local normal form on the path), `laplaceF`, `norm_laplaceF_le`, `watsonQ` (`v^{(λ−μ)/μ}G(v^{1/μ}e^{iω′})`, `v = \|w\|^μ`), `integral_ray_eq_laplace`, `watsonQ_laplace_expansion` (Watson's lemma 2.4.1 on the ray, parameter `ze^{iμω′}`), `norm_arc_le`, `LaplaceContour.tail_bound` (arc and tail `O(e^{−c\|z\|})`), `isBigODLMF_cpow_of_exp_bound`, `IsGenAsympExpansionDLMF.add_isBigO`/`const_mul'` (`Section4LaplaceMethod.lean`); `deform_to_ray` (deformation of the path onto the ray `ph w = ω′` through a primitive on a rectangle in `log` coordinates), `rectPrimitive`, `hasDerivAt_rectPrimitive`, `sectorDisc` (`Section4LaplaceDeform.lean`) | `dlmf_2_4_1`, `integral_boundary_rect_eq_zero_of_differentiableOn`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `integral_comp_rpow_Ioi`, `HasFPowerSeriesAt.isBigO_sub_partialSum_pow` |
| 2.4.14 | `SaddlePoint` (path `γ` on `(−A, B)` through the simple saddle point `t₀ = γ(0)`, `p(t) = p(t₀) + (t − t₀)²P(t)`, `P(t₀) = \|P(t₀)\|e^{iω₀} ≠ 0`, (b), (c) at both ends, strict `\|θ + 2ω + ω₀\| < π/2`), `SaddlePoint.forward`/`backward` (the two integrals of 2.4.14 as `LaplaceContour`s with `μ = 2`, `λ = 1`, directions `ω`, `ω + π`, branches `ω₀`, `ω₀ − 2π` of `ph p₀`), `dlmf_2_4_14` (`I = ∫_{t₀}^b − ∫_{t₀}^a`), `UnifSetup.sub_two_pi`, `unif_sub_two_pi` (the substitution for the branch `φ₀ − 2π` is `e^{−2πi/μ} w`), `laplaceCoeff_sub_two_pi_two` (`b⁻ₛ = (−1)^{s+1} b⁺ₛ`, via uniqueness of the local inverse), `laplaceCoeff_sub_two_pi_one` (`μ = 1`: identical coefficients, DLMF's remark), `re_deriv_eq_zero_of_isLocalMin`, `not_branch_lt_of_isLocalMin` (`p′(t₀) ≠ 0` at an interior minimum forces equality in 2.4.13); `brPow_natCast`, `setIntegral_Ioo_comp_neg` (`Section4Saddle.lean`) | `HasStrictFDerivAt.localInverse_unique`, `deriv_comp_neg`, `iteratedDeriv_comp_neg`, `Filter.EventuallyEq.iteratedDeriv_eq`, `IsLocalMin.hasDerivAt_eq_zero`, `intervalIntegral.integral_comp_neg` |
| 2.4.15 | `SaddlePoint.dlmf_2_4_15` (`e^{zp(t₀)} I(z) ∼ 2∑ Γ(s+½) b₂ₛ z^{−(s+½)}` along `cobounded ℂ ⊓ 𝓟 {θ₁ ≤ ph z ≤ θ₂}`, by `dlmf_2_4_12` on both halves, the coefficient relation and `IsGenAsympExpansionDLMF.even`), `dlmf_2_4_15'` (DLMF's form with `e^{−zp(t₀)}` on the right), `saddleCoeff`; `IsGenAsympExpansionDLMF.sub`, `.even` (odd terms vanish ⇒ expansion in the even scale), `IsAsympScaleDLMF.congr` (`Section4Saddle.lean`) | `dlmf_2_4_12`, `WatsonSector.isAsympScale_cpow_neg` |
| 2.4.16 | `SaddlePoint.dlmf_2_4_16_b0` (`b₀ = q(t₀)/(2p″(t₀))^{1/2}`, branch `(2\|p″\|)^{1/2}e^{iω₀/2}`), `dlmf_2_4_16_branch` (`p″(t₀) = \|p″(t₀)\|e^{iω₀}`), `saddleCoeff_zero`, `iteratedDeriv_two` (`p″(t₀) = 2P(t₀)`), `UnifSetup.deriv_unifInv_zero` (`Section4Saddle.lean`); `dlmf_2_4_16_b2` (`b₂ = (2q″ − 2(p‴/p″)q′ + (5(p‴)²/(6(p″)²) − p⁗/(2p″))q)/(2p″)^{3/2}`, branch `(2\|p″\|)^{3/2}e^{3iω₀/2}`), `UnifSetup.laplaceCoeff_two` (`b₂` in `P`, `Q`, `E = P^{1/2}`: `t′(0)`, `t″(0)`, `t‴(0)` from differentiating `t′(w)u′(t(w)) = 1` twice, `u′ = E`, `u″ = 2E′`, `u‴ = 3E″` at `t₀`), `sqrtP`, `eventually_deriv2_unifInv`, `deriv3_unifInv_zero`, `iteratedDeriv_two_laplaceG` (`G″(0) = Q″t′³ + 3Q′t′t″ + Qt‴`), `iteratedDeriv_three`/`four` (`p‴ = 6P′`, `p⁗ = 12P″`) (`Section4SaddleCoeff.lean`) | `HasDerivAt.unique`, `HasDerivAt.congr_of_eventuallyEq`, `AnalyticAt.deriv`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.div` |
| 2.4.17–2.4.18 | `cfuIntegral` (`I(α,z) = ∫_𝒫 e^{−zp(α,t)}q(α,t) dt`), `cfuCubic` (`⅓w³ + aw² + bw + c`), `cfuQuad` (`w² + 2aw + b`), `CFUTransform` (the change of variable 2.4.18 as data: `w` analytic, one-to-one, `w′ ≠ 0` on an open `U ⊇ 𝒫`, `p = ⅓w³ + aw² + bw + c`; its existence, uniformly in `α` through the confluence, is the theorem of Chester–Friedman–Ursell (1957), not stated by DLMF and not proved), `CFUTransform.dlmf_2_4_18` (`∂p/∂t = 0 ↔ w² + 2aw + b = 0`), `dlmf_2_4_18_vieta` (two saddle points: `w₁ + w₂ = −2a`, `w₁w₂ = b`), `dlmf_2_4_18_coalesce` (double zero of `∂p/∂t` ↔ `b = a²`, `w = −a`), `cfuQuad_eq_zero_iff` (`Section4Coalescing.lean`) | `HasDerivAt.comp`, `Filter.EventuallyEq.deriv_eq` |
| 2.4.19–2.4.21 | `CFUTransform.inv` (`t = t(w)`, analytic on `w(U)` by the inverse function theorem: `analyticAt_inv`, `hasDerivAt_inv`), `amp` (`f(α,w) = q dt/dw`), `dlmf_2_4_20` (`= q (w² + 2aw + b)/(∂p/∂t)`), `dlmf_2_4_20_analytic` (`f` analytic at `w₁`, `w₂` and at the confluence), `dlmf_2_4_19` (`I = e^{−cz}∫_𝒬 exp(−z(⅓w³ + aw² + bw)) f dw` along `w(𝒫)`), `dlmf_2_4_21_cubic` (`w = z^{−1/3}v − a`: `z(⅓w³ + aw² + bw) = ⅓v³ + (b − a²)z^{2/3}v + z(⅔a³ − ab)`), `dlmf_2_4_21` (`I = e^{−z(c + ⅔a³ − ab)} z^{−1/3} ∫ exp(−(⅓v³ + (b − a²)z^{2/3}v)) f(α, z^{−1/3}v − a) dv`, with `z = ζ³`; the Theory/Airy/Scorer identification of §9.5 is not formalized) (`Section4Coalescing.lean`) | `AnalyticAt.analyticAt_localInverse`, `HasStrictDerivAt.to_localInverse`, `Set.InjOn.leftInvOn_invFunOn`, `intervalIntegral.integral_congr` |
| 2.4.18 (existence) | The Chester–Friedman–Ursell existence theorem for one value of `α`: `exists_cfuTransform_confluence` (`p = p(t̂) + (t − t̂)³P`, `P(t̂) ≠ 0`: `w = (3P)^{1/3}(t − t̂)` is a change of variable 2.4.18 with `a = b = 0`), `exists_cfuTransform_saddle` (simple saddle point `p = p(t₀) + (t − t₀)²P`, any prescribed critical point `w₀ ≠ 0`: `W = Φ⁻¹∘Ψ`, `Ψ = (t − t₀)P^{1/2}`, `Φ = (w − w₀)((w + 2w₀)/3)^{1/2}`, gives `p = ⅓W³ − w₀²W + p(t₀) + ⅔w₀³`), `exists_cfuTransform_pair` (two separated simple saddle points with `p(t₁) ≠ p(t₂)`: one cubic `⅓w³ − w₁²w + (p(t₁)+p(t₂))/2`, `w₁³ = ¾(p(t₂) − p(t₁))`, with local changes of variable at both onto `w₁`, `−w₁`); `exists_ball_injOn_of_analyticAt`, `unif_two_sq`, `unif_three_cube`, `UnifSetup.const_mul` (`Section4CoalescingExists.lean`). Not done: gluing the two local transformations along the path, and the analytic dependence on `α` through the confluence | `unifInv` (analytic local inverse), `Complex.cpow_nat_inv_pow`, `Complex.norm_mul_exp_arg_mul_I` |
| 2.4.18 (Chester–Friedman–Ursell) | `chester_friedman_ursell`: for `p(α,t)` analytic in `t` on `\|t − t̂\| < R`, continuous in `(α,t)` (DLMF's hypotheses), with `∂ₜp = ∂ₜ²p = 0 ≠ ∂ₜ³p` at `(α̂, t̂)`, there are `N ∈ 𝓝 α̂`, `ρ > 0`, continuous `b`, `c` on `N`, and `w(α,t)` continuous in `(α,t)` with `CFUTransform (p α) (ball t̂ ρ) (w α) 0 (b α) (c α)` for all `α ∈ N` (`p = ⅓w³ + bw + c`, `w` analytic one-to-one with `∂ₜw ≠ 0` on one fixed disc), `b(α̂) = 0`, `w(α̂, t̂) = 0`. Proof: prepared form `p(α, t̂+s) = p(α,t̂) + ε₁s + ε₂s² + s³V(α,s)` by three `dslope` divisions, jointly continuous via Cauchy's formula for `dslope` (`dslope_eq_circleIntegral`, `continuousOn_dslope_param`, `cfu_prep`, `cfuV_self`, `exists_cfuV_ne_zero`, `Section4CoalescingPrep.lean`); the fixed coordinate `u = (s − t̂)(3V(α̂,s))^{1/3}` with `p(α̂,·) − p(α̂,t̂) = ⅓u³`; the disc algebra `discAlg r` (continuous on the closed disc, analytic inside; closed subalgebra of `C(closedBall 0 r, ℂ)`, Banach: `Section4CoalescingDisc.lean`); the linear map `(b,c,h) ↦ c + bz + z²h`, a continuous linear equivalence `cfuLE` (`Section4CoalescingLinear.lean`); `Φ(b,c,h) = ⅓(z+h)³ + b(z+h) + c` with strict derivative `cfuLE` at `0`, hence a local homeomorphism `cfuPH` by the Banach inverse function theorem, Cauchy estimate `norm_deriv_discExt_le`, `injOn_add_discExt` (`Section4CoalescingIFT.lean`); assembly with `g_α(W) = p(α, u⁻¹(W)) − p(α,t̂)`, `g_α̂ = ⅓W³`, `(b,c,h)(α) = cfuPH⁻¹(g_α)`, `w(α,s) = u(s) + h_α(u(s))` (`Section4CoalescingTheorem.lean`) | `HasStrictFDerivAt.toOpenPartialHomeomorph`, `ContinuousLinearEquiv.ofBijective`, `TendstoLocallyUniformlyOn.differentiableOn`, `Complex.differentiableOn_dslope`, `HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope`, `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `Convex.norm_image_sub_le_of_norm_deriv_le`, `ContinuousMap.continuous_of_continuous_uncurry`, `ContinuousEval.continuous_eval` |

### §2.5 Mellin Transform Methods

| DLMF | Lean | Mathlib |
| --- | --- | --- |
| 2.5.1–2.5.2 | `dlmf_2_5_1` (`𝓜f(z) = ∫₀^∞ t^{z−1}f(t) dt`, Mathlib's `mellin`), `LocallyIntegrableDLMF` (DLMF's local integrability; `LocallyIntegrableDLMF.of_mellinConvergent`), `dlmf_2_5_1_analytic` (strip of analyticity, from 1.14), `dlmf_2_5_2` (inversion at a point of continuity, 1.14.35), `dlmf_2_5_2_bv` (symmetric limit at a point of bounded variation, 1.14.34) (`Section5.lean`) | `mellin`, `MellinConvergent`, `VerticalIntegrable` |
| 2.5.3–2.5.5 | `mellinConvInt` (`I(x) = ∫₀^∞ f(t)h(xt) dt`), `dlmf_2_5_4` (`𝓜I(z) = 𝓜f(1−z)𝓜h(z)` for `ℜz = σ` with `t^{−σ}f`, `t^{σ−1}h` integrable: `t ↦ 1/t` makes `I` the Mellin convolution 1.14.39 of `f(1/t)/t` and `h`, `mellinConvInt_eq_mellinConv`, `mellin_inv_smul`, `mellinConvergent_inv_smul`, then 1.14.40), `dlmf_2_5_5` (1.14.36), `dlmf_2_5_5_parseval` (`x = 1`, 1.14.37) (`Section5.lean`) | `integral_comp_rpow_Ioi`, `mellin_comp_inv`, `mellin_cpow_smul`, `MellinConvergent.comp_rpow` |
| residues on rectangles | `contourIntegral_eq_sum_residues_winding` (residue theorem for any closed piecewise-`C¹` curve in an open set containing its winding support: `∮_P f = 2πi ∑ res_s(f) W_P(s)`), `rectSide`/`rectCurve`/`rectPath` (the rectangle as a `ClosedPiecewiseC1`), `rectPath_contourIntegral` (`= rectBoundary`), `integral_inv_sub_horizontal`/`vertical_right`/`vertical_left` (logarithmic primitives on the edges), `rectBoundary_inv_sub` (`∮ (z − w)⁻¹ = 2πi`), `rectPath_windingNumber_eq_one`/`eq_zero`, `rectPath_windingSupport_subset`, `rectBoundary_eq_sum_residues` (`Section5Rectangle.lean`) | `integral_boundary_rect_*` (none used: the winding-support Cauchy theorem of §1.9 replaces them), `HasDerivAt.clog`, `arg_neg_eq_arg_sub_pi_of_im_pos`, `intervalIntegral.integral_comp_mul_add` |
| 2.5.6–2.5.7 | `dlmf_2_5_6` (`I(x) = ∑_{d<ℜz<c} res[x^{−z}𝓜f(1−z)𝓜h(z)] + E(x)`, `E(x) = (2π)⁻¹ lim_T ∫_{−T}^{T} F(d + iy) dy`, for `F` the continuation to a neighbourhood of `d ≤ ℜz ≤ c` with finitely many poles, horizontal integrals `→ 0` and the line integral on `ℜz = d` convergent; residue theorem on `[d, c] × [−T, T]` and `T → ∞`), `rectBoundary_strip` (`Section5Residues.lean`) | `intervalIntegral_tendsto_integral`, `tendsto_nhds_unique` |
| 2.5.8–2.5.16 (Example) | PARTIAL: `dlmf_2_5_9` (`𝓜f(1−z) = π/sin(πz)` for `f = 1/(1+t)`, from Table 1.14.5), `residue_cpow_mul_double_pole` (2.5.11: `res_{z=n}[x^{−z}G(z)] = (−a ln x + b)x^{−n}` for `G = a/(z−n)² + b/(z−n) + analytic`; Cauchy's formulas for `x^{−z}` and its derivative on a small circle), `sum_range_odd_of_even_zero` (2.5.15 → 2.5.16 reindexing when even coefficients vanish) (`Section5Example.lean`). DEFERRED: `J_ν` and `𝓜(J_ν²)` 2.5.10 (Bessel functions absent from Mathlib), hence the explicit coefficients 2.5.12–2.5.13 and expansions 2.5.15–2.5.16; 2.5.14 DONE 2026-11-11: `dlmf_2_5_14` (`|Γ(x+iy)| = √(2π)e^{−π|y|/2}|y|^{x−½}(1 + ε)`, `ε → 0` along `𝓟 [−X, X] ×ˢ (y → ±∞)`, from 5.11.9 `dlmf_5_11_9`) (`Section5ExampleGamma.lean`). | `dlmf_table_1_14_5_r4`, `residue_eq`, `DifferentiableOn.deriv_eq_smul_circleIntegral`, `DifferentiableOn.circleIntegral_sub_inv_smul` |
| 2.5.17–2.5.24 | `HandelsmanLewSetup` (hypotheses 2.5.17–2.5.20: expansions at `0+` and `+∞` with `ℜαₛ`, `ℜβₛ` strictly increasing to `+∞`, `f = O(t^{−b})`, `b + ℜβ₀ > 1`, `h = O(t^c)`, `c + ℜα₀ > −1`), `trunc₁`/`trunc₂` (2.5.21–2.5.24) (`Section5Truncation.lean`) | `IsGenAsympExpansionDLMF`, `Set.indicator` |
| Table 2.5.1 | `mellinConvergent_trunc₁/₂`, `differentiableAt_mellin_trunc₁/₂` and `HandelsmanLewSetup.mellinConvergent_f₁/f₂/h₁/h₂` (`𝓜f₁`: `ℜz > −ℜα₀`; `𝓜f₂`: `ℜz < b`; `𝓜h₁`: `ℜz > −c`; `𝓜h₂`: `ℜz < ℜβ₀`) | `mellinConvergent_of_isBigO_rpow`, `mellin_differentiableAt_of_isBigO_rpow` |
| Table 2.5.2 | `HandelsmanLewSetup.dlmf_table_2_5_2_11/12/21/22` (`G_{jk}` analytic on `D_{jk}`) | Table 2.5.1 |
| 2.5.25 | `dlmf_2_5_25` (`𝓜f₁` continues to a meromorphic function on `ℂ` with simple poles at `−αₛ` and principal parts `aₛ/(z + αₛ)`): explicit continuation `mellinTrunc₁Ext` on `ℜz > −ℜα_N`, one step `mellin_truncRem_succ` via `𝓜(t^{αₛ} 1_{(0,1]})(z) = 1/(z + αₛ)`, glued by `glue` into `mellinTrunc₁Cont` (`Section5Continuation.lean`) | `hasMellin_cpow_Ioc`, `hasMellin_add` |
| 2.5.26 | `dlmf_2_5_26` (`𝓜f := 𝓜f₁ + 𝓜f₂` on `ℜz < b`: equals `𝓜f` on the strip, meromorphic with the poles of `𝓜f₁`) | 2.5.25, Table 2.5.1 |
| 2.5.27 | `κ = 0`: `dlmf_2_5_27_zero` (`𝓜h₂` meromorphic with simple poles at `βₛ`, principal parts `−bₛ/(z − βₛ)`; by `t ↦ 1/t` from 2.5.25, `mellin_trunc₂_eq_inv`, `isGenAsympExpansion_inv`, `locallyIntegrableOn_comp_inv`). `κ ≠ 0`: `dlmf_2_5_27_ne` (`𝓜h₂` continues to an ENTIRE function `mellinTrunc₂Cont`): integration by parts `oscInt_eq_succ` on `∫₁^∞ t^w e^{iκt^p} dt`, iterated (`oscExt`) and glued (`oscEntire`), plus the remainder's transform on `ℜz < ℜβ_N` (`Section5Oscillatory.lean`). Both: `HandelsmanLewSetup.exists_mellinTrunc₂_cont` | `mellin_comp_inv`, `integral_Ioi_mul_deriv_eq_deriv_mul`, `hasDerivAt_ofReal_cpow_const` |
| 2.5.28 | `dlmf_2_5_28` (`𝓜h := 𝓜h₁ + 𝓜h₂` with any continuation `G` of `𝓜h₂`: equals `𝓜h` on `−c < ℜz < ℜβ₀`, analytic on `ℜz > −c` where `G` is) | Table 2.5.1 |
| 2.5.29–2.5.31 | `dlmf_2_5_29` (`I = I₁₁ + I₁₂ + I₂₁ + I₂₂` for `x > 0` when `f(t)h(xt)` is integrable), `dlmf_2_5_30`, `dlmf_2_5_31` (`I₂₁(x) = 0` for `x ≥ 1`) (`Section5Truncation.lean`) | `integral_add`, indicators |
| 2.5.32–2.5.33 | `mellinG`, `dlmf_2_5_33` (Parseval representation of `I_{jk}` on `ℜz = p ∈ D_{jk}`) (`Section5Expansion.lean`) | `dlmf_2_5_5` |
| 2.5.34–2.5.35 | `dlmf_2_5_35`: with `G` the continuation of `G_{jk}` to a neighbourhood of `p ≤ ℜz ≤ q` minus finitely many poles, 2.5.34 as `∀ ε > 0, eventually in cocompact ℝ, ∀ σ ∈ [p, q], |G(σ + iy)| ≤ ε` (which PROVES the vanishing of the horizontal integrals, `tendsto_horizontal_of_sup`), and `G` integrable on the two lines: `I_{jk}(x) = ∑_{p<ℜz<q} res[−x^{−z}G] + E_{jk}(x)`; generic `lineIntegral_shift` (rightward shift, residues with sign) | `rectBoundary_eq_sum_residues`, `rectBoundary_strip`, `residue_neg` |
| 2.5.36 | `dlmf_2_5_36`: `E_{jk}(x) = (2πi)⁻¹ ∫_{q−i∞}^{q+i∞} x^{−z}G(z) dz = o(x^{−q})` as `x → +∞` (Riemann–Lebesgue, `x^{−(q+iy)} = x^{−q} e^{−iy ln x}`, `cpow_neg_add_mul_I`); holds with no hypothesis on `G` (Bochner convention) | `dlmf_1_14_i_tendsto_zero` |

### §2.5(iii) Laplace Transforms with Small Parameters

| DLMF | Azurite | Mathlib |
|---|---|---|
| 2.5.37–2.5.39 | `LaplaceSmallSetup` (2.5.18 + 2.5.20 with `c > −1`), `dlmf_2_5_37`, `dlmf_2_5_38` (`ζ ℒh(ζ) = I₁(1/ζ) + I₂(1/ζ)` via `t ↦ t/ζ` and 2.5.29; integrability of `e^{−t} h(xt)` from the growth hypotheses) (`Section5Laplace.lean`) | `integral_comp_mul_left_Ioi`, `isLittleO_exp_neg_mul_rpow_atTop` |
| 2.5.40 | `dlmf_2_5_40_one` (`−c < p₁ < 1`), `dlmf_2_5_40_two` (`p₂ < min(1, ℜβ₀)`): Parseval with `𝓜e^{−t}(z) = Γ(z)` (`mellin_expNeg`); the line integrability of `Γ(1 − z)` comes from `\|Γ(s)\| ≤ Γ(ℜs + k)/\|ℑs\|^k` (`norm_Gamma_le_div_pow_im`, `integrable_Gamma_vertical`) | `Gamma_eq_integral`, `GammaIntegral_eq_mellin`, `Gamma_add_one` |
| 2.5.41 | `dlmf_2_5_41` (`I₁(x) = 𝓜h₁(1) x^{−1} + (2πi)⁻¹ ∫_{ρ} …`, `1 < ρ < 2`): `dlmf_2_5_35` with the residue of `−x^{−z}Γ(1−z)𝓜h₁(z)` at `1` computed via `Γ(w) = GammaNum 0 w / w` (`residue_eq_of_eq_div_add`); DLMF's "by (2.5.14)" is the uniform strip bound `exists_Gamma_strip_bound` (`Section5LaplaceShift.lean`) | `differentiableAt_Gamma`, `Real.differentiableAt_Gamma` |
| contour shifts | `StripData` (analytic off poles, finitely many per strip, polynomial growth for `\|ℑz\|` large), `shift_Gamma_mul` (`Section5LaplaceStrip.lean`); instances `stripData_h₁`, `stripData_mellinTrunc₂Cont` (`κ ≠ 0`, from `exists_norm_oscExt_le`: `k` integrations by parts give `O((1 + \|w\|)^k)`), `stripData_mellinTrunc₂ContZero` (`κ = 0`) (`Section5LaplaceGrowth.lean`) | `lineIntegral_shift`, `integrable_inv_one_add_sq` |
| 2.5.42 | `dlmf_2_5_42` (`I₂(x) = ∑_{p₂<ℜz≤1} res[−x^{−z}Γ(1−z)𝓜h₂(z)] + (2πi)⁻¹ ∫_{ρ} …` with `ρ ∈ (1, 2)` such that `𝓜h₂` has no poles in `1 < ℜz ≤ ρ`), for any continuation `MellinH₂Cont` (`mellinH₂Cont_ne`, `mellinH₂Cont_zero`) (`Section5LaplaceExpansion.lean`) | — |
| 2.5.43 | `dlmf_2_5_43` (`L = l − δ`; split form: residues of `−ζ^{z−1}Γ(1−z)𝓜h₁` at `1 ≤ n+1 < L`, of `−ζ^{z−1}Γ(1−z)𝓜h₂` at the singularities in `p₂ < ℜz < L`, plus `(2πi)⁻¹∫_{L} ζ^{z−1}Γ(1−z)𝓜h(z)dz`; DLMF's grouping follows by additivity of residues), `dlmf_2_5_43_remainder` (`O(ζ^{L−1})`, `ζ → 0+`) | `integral_const_mul` |
| 2.5.44 | `dlmf_2_5_44` (`κ = 0`, no `βₙ` a positive integer; for every admissible `L`: `ℒh(ζ) = ∑_{ℜβₙ<L} bₙΓ(1−βₙ)ζ^{βₙ−1} + ∑_{n+1<L} ((−ζ)^n/n!) 𝓜h(n+1) + O(ζ^{L−1})`, `𝓜h = 𝓜h₁ + 𝓜h₂` continued), via `residue_neg_cpow_Gamma_mul` (poles of `Γ(1−z)`: `GammaNum_neg_nat`) and `residue_neg_cpow_Gamma_mul_pole` (poles `βₙ`) (`Section5LaplaceResidues.lean`) | `Finset.sum_image`, `Finset.sum_union` |
| 2.5.45–2.5.49 (Example) | `oneDivOneAdd` with `laplaceSmallSetup_oneDivOneAdd` (`κ = 0`, `βₛ = s+1`, `bₛ = (−1)^s`, `c = 0`; geometric remainders at `0+` and `+∞`), `dlmf_2_5_45`; `cont_add_cont_eq` (`𝓜h₁ + 𝓜h₂ = π csc(πz)` on `ℂ ∖ ℤ`, identity theorem on the connected complement of `ℤ`, from Table 1.14.5 on `0 < ℜz < 1`); `dlmf_2_5_46` (double-pole residue via `residue_eq_deriv_of_eq_div_sq`, `Gamma_mul_Gamma_one_sub`, `hasDerivAt_GammaNum_neg_nat` = value × `ψ(m+1)` by `logDeriv` of `Γ(w+m+1)/∏(w+j)` and `digamma_apply_add_nat`), `dlmf_2_5_47` (= 2.5.46 at `k = 1` minus 2.5.41's residue, `ψ(1) = −γ`), `dlmf_2_5_48` (for every `K`: `∑_{k≤K} (−ln ζ + ψ(k+1))ζ^k/k! + O(ζ^{K+1/2})`, from `dlmf_2_5_43` with `L = K + 3/2` and the combined residues), `expIntegralE₁` (6.2.2) + `dlmf_2_5_49` (`ℒh(ζ) = e^ζ E₁(ζ)` by `t ↦ t+1`, `u ↦ ζu`). the verification of 2.5.48 through the series 6.6.3 of `E₁`: DONE 2026-11-14 as `dlmf_2_5_48_series` in `Chapter6/Section6.lean` (the terms of 2.5.48 sum to `ℒh(ζ)`) (`Section5LaplaceExample*.lean`) | `Complex.digamma`, `digamma_one`, `digamma_apply_add_nat`, `Set.Countable.isConnected_compl_of_one_lt_rank`, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, `logDeriv_div`, `logDeriv_prod` |

### §2.6 Distributional Methods

| DLMF | Azurite | Mathlib |
|---|---|---|
| 2.6.1 | `dlmfS` (`S(x) = ∫₀^∞ dt/((1+t)^{1/3}(x+t))`), `integrableOn_dlmfS` (convergent for `x > 0`: continuous on `(0, 1]`, `≤ t^{−4/3}/min(x,1)` on `(1, ∞)`) (`Section6.lean`) | `integrableOn_Ioi_rpow_iff` |
| 2.6.2 | `hasSum_one_add_rpow` (`(1+y)^a = ∑ binom(a,s) y^s`, `\|y\| < 1`), `dlmf_2_6_2` (`(1+t)^{−1/3} = ∑ binom(−1/3,s) t^{−s−1/3}` for `t > 1`, via `y = 1/t`) | `Real.one_add_rpow_hasFPowerSeriesOnBall_zero`, `Ring.choose` |
| 2.6.3 | `dlmf_2_6_3`: `∫₀^∞ t^{−s−1/3}/(x+t) dt` diverges for `s ≥ 1` (not integrable on `(0,1]`: the integrand dominates `(t^{−1/3})'`) | `not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_within_sdiff_singleton` |
| 2.6.4 | `dlmf_2_6_4` (`∫₀^∞ t^{α−1}/(x+t)^{α+β} dt = Γ(α)Γ(β)/Γ(α+β) x^{−β}`, `ℜα, ℜβ > 0`, `x > 0`): `t = xu`, then the beta integral by `u = v/(1−v)` (`integral_cpow_mul_one_add_cpow`) | `betaIntegral_eq_Gamma_mul_div`, `integral_image_eq_integral_abs_deriv_smul`, `integral_comp_mul_left_Ioi` |
| 2.6.5 | `genBetaIntegral` (the right side of 2.6.4 as the generalized value; `genBetaIntegral_eq` where convergent), `dlmf_2_6_5` (`= (2π/√3)(−1)^s x^{−s−1/3}` via `Γ(2/3−s)Γ(1/3+s) = (−1)^s 2π/√3`, `Gamma_two_thirds_sub_mul`), `dlmf_2_6_5_zero` (the honest value for `s = 0`) | `Gamma_mul_Gamma_one_sub`, `Real.sin_add_nat_mul_pi` |
| 2.6.6 | `dlmf_2_6_6_formal`: the termwise replacement of the divergent integrals by their generalized values gives `(2π/√3) ∑ (−1)^s binom(−1/3,s) x^{−s−1/3}` (partial sums). DLMF: this expansion is incorrect | — |
| 2.6.7 | `dlmf_2_6_7_remainder` (for every `n`: `S(x) = (2π/√3) ∑_{s<n} (−1)^s binom(−1/3,s) x^{−s−1/3} − ∑_{s<n} dlmfB s x^{−s−1} + O(x^{−n−1/3})`, `x → +∞`, from 2.6.27 with `f = (1+t)^{−1/3}`, `𝓢f(x) = S(x)`), `dlmf_2_6_7` (as `IsGenAsympExpansionDLMF` with the interleaved scale `dlmfScale`: `x^{−1/3}, x^{−1}, x^{−4/3}, …`, terms `dlmfTerms`), `dlmfB s = 3^{s+1} s!/(2·5⋯(3s+2))` (DLMF's `3^s(s−1)!/(2·5⋯(3s−1))` at index `s+1`) via `mellinCont_cbrtInv_succ` (`𝓜f(n+1) = n!(−1)^{n+1}3^{n+1}/∏(3k+2)` from `Γ(w)Γ(1/3−w)/Γ(1/3)`: `mellin_cbrtInv` on the strip, `cbrtCont_eq` by the identity theorem on `ℂ∖(ℤ∪(ℤ+1/3))`, `cbrtCont_eq_of_ne` by density at the integers). The failure of 2.6.6: `dlmf_2_6_6_false` (remainder after one term is `−(3/2)x^{−1} + O(x^{−4/3})`). DEFERRED: validity in `\|ph x\| ≤ π − δ` (only real `x`) (`Section6StieltjesExample.lean`) | `Real.one_add_rpow_hasFPowerSeriesOnBall_zero`, `HasFPowerSeriesAt.isBigO_sub_partialSum_pow`, `Set.Countable.dense_compl`, `Real.sin_pi_div_three`, `Finset.prod_range_reflect`, `neg_one_pow_eq_or` |
| 2.6.8 | `stieltjesT` (`𝓢f(z) = ∫₀^∞ f(t)/(t+z) dt`), `StieltjesSetup.integrableOn_stieltjesT` (absolutely convergent for `\|ph z\| < π` under 2.6.9: `‖t + z‖ ≥ c(1+t)`, `exists_mul_one_add_le_norm_add`) (`Section6Stieltjes.lean`) | `mellinConvergent_of_isBigO_rpow` |
| 2.6.9 | `StieltjesSetup` (`f` locally integrable on `[0,∞)`, `f ∼ ∑ aₛ t^{−s−α}` as `IsGenAsympExpansionDLMF`, `0 < α ≤ 1`); consequences `rem_isBigO`, `f_isBigO`, `locallyIntegrableOn_rem` | — |
| 2.6.10 | `stieltjesRem` (`fₙ = f − ∑_{s<n} aₛ t^{−s−α}`), `rem_eq_add_succ` | — |
| 2.6.11–2.6.14 | `pairing` (2.6.11), `powPairing` (2.6.12–2.6.13 with `(α)ₛ = ∏_{j<s}(α+j)`), `logPairing` (2.6.14) as definitions; DEFERRED: their distributional properties | `iteratedDeriv` |
| 2.6.15–2.6.16 | `repeatedIntegralTail` (`g_{n,n}(t) = ((−1)ⁿ/(n−1)!) ∫_t^∞ (τ−t)^{n−1} g(τ) dτ`), `remPairing` as definitions; DEFERRED: boundedness/`O` properties of `f_{n,n}` and `f_{n,n}^{(n)} = fₙ` | — |
| 2.6.17, 2.6.20–2.6.21 | DEFERRED: the distributional identities `f = ∑ aₛ t^{−s−α} − ∑ cₛ δ^{(s−1)} + fₙ` (and the `α = 1` form with `dₛ`); the expansions 2.6.27–2.6.28 are proven directly instead (see below) | — |
| 2.6.18 | `stieltjesC` (`cₛ = (−1)^s/(s−1)! 𝓜f(s)`), with `𝓜f` the continued transform `mellinCont = 𝓜f₁ + [𝓜f₂]_cont` (2.5.25/2.5.27 machinery); `mellinCont_eq_mellin` (agrees with `𝓜f` where it converges), `mellinCont_eq_mellin_rem` (`𝓜f(z) = ∫₀^∞ t^{z−1} f_{n+1}(t) dt` for `n+α < ℜz < n+1+α`, `ℜz ≥ 1`), `mellinCont_succ_eq` (`𝓜f(n+1) = ∫₀^∞ τⁿ f_{n+1}`, `0 < α < 1`). Errata: for `f` merely locally integrable the Mellin integral may converge nowhere | `hasMellin_cpow_Ioc`, `hasMellin_sub`, `Integrable.bdd_mul` |
| 2.6.19 | `deltaPairing` (`⟨δ^{(s)}, φ⟩ = (−1)^s φ^{(s)}(0)`) as a definition | — |
| 2.6.22 | `stieltjesTest` (`φ_ε(t) = e^{−εt}/(t+z)`); errata: `φ_ε ∉ 𝒯` (not rapidly decreasing on `ℝ`), the pairings are integrals over `(0,∞)` | — |
| 2.6.23 | `integral_cpow_neg_div_add` (the `s = 0` case: `∫₀^∞ τ^{−α}/(τ+z) dτ = (π/sin πα) z^{−α}`, `0 < α < 1`, `\|ph z\| < π`, from Table 1.14.5 for `1/(1+z⁻¹t)`), `integral_rpow_neg_div_add` (real form), `integrableOn_cpow_neg_div_add` (`Section6StieltjesExpansion.lean`). DEFERRED: `s ≥ 1` (needs `φ_ε^{(s)}` and dominated convergence) | `mellin_one_div_one_add_mul`, `inv_cpow`, `Complex.sin_pi_sub` |
| 2.6.24 | DEFERRED (the `α = 1` limit with `ln z`; its content enters 2.6.28 through `integral_Ioc_inv_ofReal_add`, `integral_Ioi_one_inv_mul_add`) | — |
| 2.6.25 | `StieltjesSetup.dlmf_2_6_25` (`⟨f, φ_ε⟩ → 𝓢f(z)` as `ε → 0+`, dominated convergence) | `tendsto_integral_filter_of_dominated_convergence` |
| 2.6.26 | DEFERRED (`⟨fₙ, φ_ε⟩ → n! ∫₀^∞ f_{n,n}/(t+z)^{n+1} = ((−1)ⁿ/zⁿ) ∫₀^∞ τⁿ fₙ/(τ+z)`; the second expression is 2.6.30, used directly) | — |
| 2.6.27 | `StieltjesSetup.dlmf_2_6_27`, `dlmf_2_6_27_Icc` (`0 < α < 1`, `\|ph z\| < π`, every `n`: `𝓢f(z) = (π/sin πα) ∑_{s<n} (−1)^s aₛ z^{−s−α} − ∑_{s=1}^n (s−1)! cₛ z^{−s} + Rₙ(z)`), by induction via `stieltjesR_succ` (`fₙ = aₙ τ^{−n−α} + f_{n+1}` and `1/(τ+z) = 1/z − τ/(z(τ+z))`), without the distribution theory; `stieltjesR_isBigO` (`Rₙ(x) = O(x^{−n−α})`, real `x → +∞`) | `integral_const_mul`, `setIntegral_union`, `setIntegral_mono_set` |
| 2.6.28 | `StieltjesSetup.dlmf_2_6_28` (`α = 1`: `𝓢f(z) = ln z ∑_{s<n} (−1)^s aₛ z^{−s−1} + ∑_{s<n} (−1)^s d̃ₛ z^{−s−1} + Rₙ(z)`), by induction via `stieltjesR_succ_one` (split at `τ = 1`; `∫₁^∞ dτ/(τ(τ+z)) − z⁻¹∫₀¹ dτ/(τ+z) = (ln z)/z`) (`Section6StieltjesOne.lean`) | `HasDerivAt.clog_real`, `integral_Ioi_of_hasDerivAt_of_tendsto`, `intervalIntegral.integral_eq_sub_of_hasDerivAt` |
| 2.6.29 | `stieltjesDTilde` (`d̃ₙ = ∫₀¹ τⁿ fₙ + ∫₁^∞ τⁿ f_{n+1}`, the finite part), `StieltjesSetup.dlmf_2_6_29` (`d̃ₙ = lim_{z→n+1} (𝓜f(z) + aₙ/(z−n−1))`, under `f = O(t^c)`, `c > −1`, at `0+`; errata: without such a hypothesis the limit need not exist for `n = 0`) | `differentiableAt_mellin_trunc₁/₂` (repo), `Tendsto.congr'` |
| 2.6.30 | `stieltjesR` (`Rₙ(z) = ((−1)ⁿ/zⁿ) ∫₀^∞ τⁿ fₙ(τ)/(τ+z) dτ`), `StieltjesSetup.integrableOn_pow_mul_rem_div` (absolutely convergent) | — |
| 2.6.31–2.6.32 | Not formalized (remarks: oscillatory factor `e^{ict}`, generalized Stieltjes transform `∫₀^∞ f(t)/(t+z)^ρ dt`; references only) | — |
| 2.6.33 | `fracIntegral` of §1.15(vi) (`dlmf_1_15_47`), here with real order `μ > 0`; `f` as in 2.6.9 (`StieltjesSetup`) | — |
| 2.6.34–2.6.35 | `convProd` (`(f ∗ g)(x) = ∫₀^x f(x−t) g(t) dt`), `dlmf_2_6_35` (`I^μ f = (1/Γ(μ)) (t^{μ−1} ∗ f)`) (`Section6Fractional.lean`) | — |
| 2.6.36 | `dlmf_2_6_36_zero` (`s = 0`, `α < 1`: `= Γ(μ)Γ(1−α)/Γ(μ+1−α) x^{μ−α}`), `dlmf_2_6_36_diverges` (not interval-integrable when `s + α ≥ 1`; test function `ln t`) | `integral_beta_shift` (repo), `not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_within_sdiff_singleton` |
| 2.6.37 | NOT formalized: the distribution algebra `K⁺` (`F = Dⁿ f`, `F ∗ G = D^{n+m}(f ∗ g)`); the expansions below are proved without it | — |
| 2.6.38 | DEFERRED (distributional `t^{μ−1} ∗ δ^{(s−1)}`); the function-level content is the coefficient identity `binom(μ−1,i)/Γ(μ) = 1/(i! Γ(μ−i))` (`choose_div_Gamma`, valid for all `μ > 0` with `1/Γ = 0` at the poles) | `Ring.descPochhammer_eq_factorial_smul_choose` (via `dlmf_1_2_6`), `Gamma_add_nat_eq_prod_mul` (repo) |
| 2.6.39 | `dlmf_2_6_39_reg`: the regularized identity `∑_{i<n} binom(μ−1,i)(−1)^i x^{μ−s−α}/(i−s−α+1) + ∫₀^x Kₙ(x,t) t^{n−s−α} dt = Γ(μ)Γ(1−s−α)/Γ(μ+1−s−α) x^{μ−s−α}` (`0 < α < 1`, `s < n`, all real `μ > 0`), where `Kₙ` is the Taylor remainder of `(x−t)^{μ−1}` (`fracKer`, `fracKer_expansion`, scaling `fracKer_eq_scale`, bounds `fracKerUnit_bound`). Proof: identity theorem on `ℂ ∖ ℤ` in the exponent (`fracKerCont_eq`), `kₙ` continued by `mellinTrunc₁Cont` from its binomial expansion at `0+` (`fracKerUnit_exp_zero`); the honest case `ℜλ > −1` is the beta integral (`fracKerCont_eq_fracBeta_of_re`). Errata: DLMF's exclusion of `μ − α ∈ ℕ` is unnecessary | `betaIntegral_eq_Gamma_mul_div`, `betaIntegral_convergent`, `integral_cpow`, `intervalIntegral.integral_comp_div`, `differentiable_one_div_Gamma` |
| 2.6.40 | DEFERRED (`α = 1`: `t^{μ−1} ∗ t^{−s−1}` with `ln t − γ − ψ(μ+1)`; Chapter 5 digamma) | — |
| 2.6.41–2.6.44 | DEFERRED (distributional forms of 2.6.17/2.6.20 and their convolutions with `t^{μ−1}`) | — |
| 2.6.45 | `StieltjesSetup.dlmf_2_6_45` (`0 < α < 1`, real `μ > 0`, `∀ᶠ x` at `+∞`: `I^μ f(x) = ∑_{s<n} aₛ Γ(1−s−α)/Γ(μ+1−s−α) x^{μ−s−α} − ∑_{s=1}^n cₛ/Γ(μ+1−s) x^{μ−s} + x^{−n} δₙ(x)`), from the moment form `dlmf_2_6_45_moments` by induction on `n` (`fracRem_succ`: kernel recursion `fracKer_succ` + `fₙ = aₙ t^{−n−α} + f_{n+1}` + `𝓜f(n+1) = ∫₀^∞ tⁿ f_{n+1}` + 2.6.39 regularized), without the distribution theory; `fracRem_isBigO`/`fracRemDelta_isBigO`: `x^{−n} δₙ(x) = O(x^{μ−n−α})` (`Section6FractionalExpansion.lean`) | `integrableOn_sub_rpow` (repo), `IntervalIntegrable.comp_mul_left`, `integral_Ioi_rpow_of_lt` |
| 2.6.46 | DEFERRED (`α = 1` expansion of `I^μ f`, with 2.6.40) | — |
| 2.6.47 | `fracRemDelta` (`δₙ(x) := xⁿ fracRem n x/Γ(μ)`, with `fracRem n x = ∫₀^x Kₙ(x,t) tⁿ fₙ(t) dt − ∑_{i<n} binom(μ−1,i)(−1)^i x^{μ−1−i} ∫_x^∞ tⁱ fₙ(t) dt`). DEFERRED: DLMF's representation `δₙ = ∑_j C(n,j) Γ(μ+1)/Γ(μ+1−j) I^μ(t^{n−j} f_{n,j})` through the repeated integrals `f_{n,j}` | — |
| 2.6.48 | `fracExF` (`f(t) = t^{1−α}/(1+t)`), `dlmf_2_6_48` (`Section6FractionalExample.lean`) | — |
| 2.6.49–2.6.50 | `dlmf_2_6_49`, `dlmf_2_6_50` (`fₙ(t) = (−1)ⁿ t^{1−n−α}/(1+t)`, by induction), `fracEx_setup` (the hypotheses 2.6.9 with `aₛ = (−1)^s`) | — |
| 2.6.51 | `dlmf_2_6_51` (`𝓜f(n+1) = (−1)^{n+1} π/sin(πα)`, the continued transform, via `∫₀^∞ t^{−α}/(1+t) dt = π/sin πα`), `stieltjesC_fracEx` (`cₛ = (π/sin πα)/(s−1)!`) | `integral_cpow_neg_div_add` (repo) |
| 2.6.52 | `dlmf_2_6_52` (from 2.6.45 and 2.6.51) | — |
| 2.6.53 | DEFERRED (the bound on `δₙ(x)` rests on the representation 2.6.47); the `₂F₁` remark not formalized | — |
| 2.6.54 | `mellinConvInt f h x = ∫₀^∞ f(t) h(xt) dt` (§2.5) | — |
| 2.6.55–2.6.56 | `MellinZeroSetup` (`f ∼ ∑ aₛ t^{s+α−1}` at `0+`, `0 < α ≤ 1`, plus `f = O(t^{−b})` at `∞` from 2.5.19), `MellinInfSetup` (`h ∼ ∑ bₛ t^{−s−β}` at `∞`, `0 < β ≤ 1`, plus `h = O(t^c)` at `0+` from 2.5.20); remainders `zeroRem`, `stieltjesRem` (`Section6Regularization.lean`) | — |
| 2.6.57 | `dlmf_2_6_57` (the algebraic identity for `f(t) h(xt)`, `x, t > 0`) | `mul_cpow_ofReal_nonneg`, `Finset.sum_mul_sum` |
| 2.6.58 | `dlmf_2_6_58` (`∫₀^∞ t^λ dt` diverges for every real `λ`) | `integrableOn_Ioi_rpow_iff` |
| 2.6.59 | `dlmf_2_6_59`: `𝓜(t^λ 1_{(0,1]})(z) = 1/(z+λ)` for `ℜz > −ℜλ`, `𝓜(t^λ 1_{(1,∞)})(z) = −1/(z+λ)` for `ℜz < −ℜλ` (`mellin_trunc₁_cpow`, `mellin_trunc₂_cpow`), and the continuations cancel identically — the precise sense of "`∫₀^∞ t^λ dt = 0`". Errata: `λ = −1` must be excluded (pole at `z = 1`) | `hasMellin_cpow_Ioc` |
| 2.6.60 | `MellinZeroSetup.dlmf_2_6_60`: the continued `𝓜f = mellinTrunc₁Cont f a α' + 𝓜f₂` (`mellinContZero`) equals `𝓜fₙ(z)` on `−(n+α−1) < ℜz < min(b, 2−n−α)` (via `mellin_trunc₂_sub_sum`); `MellinInfSetup.mellinCont_eq_mellin_rem`: the continued `𝓜h` of 2.6.18 equals `𝓜hₘ(z)` for `m−1+β < ℜz < m+β`, `ℜz > −c` | `hasMellin_sub` |
| 2.6.61 | `MellinInfSetup.dlmf_2_6_61` (`𝓜h_x(j+α) = x^{−j−α} 𝓜h(j+α)` for the continued transforms, `α ≠ β`, `j + α > −c`), via `MellinInfSetup.comp_mul_left` (`h_x` satisfies 2.6.56 with `bₛ x^{−s−β}`) and `mellin_comp_mul_left` | `mellin_comp_mul_left` |
| 2.6.62 | `dlmf_2_6_62` (`α ≠ β`, `x > 0`): `I(x) = ∑_{j<n} a_j 𝓜h(j+α) x^{−j−α} + ∑_{k<n} b_k 𝓜f(1−k−β) x^{−k−β} + δₙ(x)`, `δₙ(x) = ∫₀^∞ fₙ(t) hₙ(xt) dt` (`regDelta`), derived rigorously from §2.5(ii): Parseval at `ℜz = p` (`max(1−b,−c) < p < min(α,β)`), the shift 2.5.35 to `ℜz = q` (`n−1+max(α,β) < q < n+min(α,β)`) with the residues `residue_at_zero_pole`, `residue_at_inf_pole` of `−x^{−z} 𝓜f(1−z) 𝓜h(z)` (`regG`), and Parseval for `(fₙ, hₙ)` at `q` via 2.6.60. Hypotheses as in 2.5.35: decay 2.5.34 of `G` on the strip and line integrability (DLMF: "see Wong"). `dlmf_2_6_62_remainder`: `δₙ(x) = o(x^{−q})` (2.5.36). DEFERRED: the logarithmic case `α = β` (`Section6RegularizationExpansion.lean`) | `AnalyticAt.eventually_analyticAt`, `Metric.eventually_nhds_iff`, `Finset.sum_union`, `Finset.sum_image` |

### §2.7 Differential Equations

| DLMF | Azurite | Mathlib |
|---|---|---|
| §2.7(i) classification | `IsOrdinaryPoint` (`f`, `g` analytic at `z₀`), `HasRegularCoefficients` (`(z−z₀)f`, `(z−z₀)²g` extend analytically), `IsRegularSingularity`, `IsIrregularSingularity`, `classify_point` (trichotomy); `IsOrdinaryPoint.analyticAt_solution` (every solution of 2.7.1 is analytic at an ordinary point, from §1.13) (`Section7.lean`) | `AnalyticAt`, `DifferentiableOn.analyticOnNhd` |
| 2.7.1 | `IsODESolution D f g w` (§1.13) | |
| 2.7.2 | `FrobeniusData f g z₀ R fc gc` (`f = (∑ fₛ (z−z₀)^s)/(z−z₀)`, `g = (∑ gₛ (z−z₀)^s)/(z−z₀)²` on the punctured ball `0 < \|z−z₀\| < R`, both series absolutely convergent on the ball), `FrobeniusData.dlmf_2_7_2` (the `(z−z₀)^{s−1}`, `(z−z₀)^{s−2}` form), `HasRegularCoefficients.exists_frobeniusData` / `IsRegularSingularity.exists_frobeniusData` (existence of such data, via `exists_summable_tsum_of_analyticAt`), `FrobeniusData.mono`; the side condition "at least one of `f₀, g₀, g₁` nonzero" (i.e. `z₀` not ordinary) is not recorded in the data, which also exist at an ordinary point (`IsOrdinaryPoint.hasRegularCoefficients`) (`Section7.lean`) | `HasFPowerSeriesOnBall.hasSum_sub`, `FormalMultilinearSeries.summable_norm_apply`, `FormalMultilinearSeries.apply_eq_pow_smul_coeff` |
| 2.7.3 | `indicial fc gc α = α(α−1) + f₀ α + g₀`, `exists_indices` (`Q(α) = (α−α₁)(α−α₂)`), `indicial_eq_zero_iff`, `indicial_add_ne_zero_iff` (`Q(α₁+s) ≠ 0` for all `s ≥ 1` iff `α₁ − α₂ ∉ {−1, −2, …}`), `indicial_add_ne_zero_of_sub_not_int` (`Section7.lean`, `Section7Frobenius.lean`) | `Complex.cpow_nat_inv_pow` |
| 2.7.4 | `frobSolution fc gc α z₀ z = (z−z₀)^α ∑ aₛ (z−z₀)^s` (principal branch); `FrobeniusData.dlmf_2_7_4`: for any index `α` with `Q(α) = 0`, `Q(α+s) ≠ 0` (`s ≥ 1`) it solves 2.7.1 on the slit ball `slitBall z₀ R = {\|z−z₀\| < R, z−z₀ ∉ (−∞,0]}`; `FrobeniusData.dlmf_2_7_4_independent` (linear independence of `w₁, w₂` on the slit ball when `α₁ − α₂ ∉ ℤ`, via the Wronskian `w₁w₂′ − w₂w₁′ = (z−z₀)^{α₁+α₂−1} V(z)`, `V(z₀) = α₂ − α₁`); `FrobeniusData.dlmf_2_7_4_pair` (both solutions + independence). Convergence: `FrobeniusData.frobCoeff_bound` (`‖aₛ‖ ρ^s ≤ K` for every `ρ < R`, by strong induction with the majorant `\|Q(α+s)\| ≥ s² − C₁ s − C₂` (`norm_indicial_add_ge`) and a geometric tail), `FrobeniusData.hasRadiusGE_frobCoeff`, `FrobeniusData.summable_frobCoeff` (radius of convergence at least the distance `R` to the next singularity). Power-series toolkit `HasRadiusGE`, `shiftDeriv`, `powerSeriesSum`, `HasRadiusGE.hasDerivAt` (termwise derivative), `HasRadiusGE.hasSum_natCast_mul(_sub_one)` (`(z−z₀)u′`, `(z−z₀)²u″`), `hasSum_mul_powerSeriesSum` (Cauchy product) (`Section7Series.lean`, `Section7Frobenius.lean`) | `hasDerivAt_tsum_of_isPreconnected`, `HasDerivAt.cpow_const`, `Complex.cpow_sub`, `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`, `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`, `summable_norm_pow_mul_geometric_of_norm_lt_one`, `geom_sum_Ico_le_of_lt_one`, `Finset.sum_range_reflect`, `HasDerivAt.unique` |
| 2.7.5 | `frobCoeff fc gc α` (`a₀ = 1`, well-founded recursion over `Fin (s+1)`), `frobCoeff_zero`, `frobCoeff_succ` (`Q(α+s) aₛ = −∑_{r<s} ((α+r) f_{s−r} + g_{s−r}) aᵣ`, `s ≥ 1`); as a power-series identity: `FrobeniusData.series_ode` / `FrobeniusData.frobU_ode` (`(z−z₀)² u″ + (2α + F)(z−z₀) u′ + (α(α−1) + αF + G) u = 0` for `u = ∑ aₛ (z−z₀)^s`, `F = ∑ fₛ (z−z₀)^s`, `G = ∑ gₛ (z−z₀)^s`, by comparing coefficients of the Cauchy products) (`Section7.lean`, `Section7Frobenius.lean`) | `Finset.sum_range_succ`, `hasSum_nat_add_iff'`, `HasSum.unique` |
| 2.7.6 | **`FrobeniusData.dlmf_2_7_6`** (`Section7Log.lean`, 2026-12-31): `frobLogSolution` solves 2.7.1 on the slit ball, `bₙ = 0`, normalization as stated, the series converges for `\|z − z₀\| < R`, independence; coefficients `frobLogCoeff`, `frobLogC`, recurrence `frobLogCoeff_rec` ("equating coefficients"); `FrobeniusData.forced_radius`, `forced_ode` | |
| §2.7(i) point at infinity | `infinityF f ζ = 2/ζ − f(1/ζ)/ζ²`, `infinityG g ζ = g(1/ζ)/ζ⁴`, `isODESolution_comp_inv` (`W(ζ) = w(1/ζ)` solves `W″ + infinityF W′ + infinityG W = 0` on `{ζ ≠ 0, 1/ζ ∈ D}`; `z = ∞` is classified as `ζ = 0` for this equation) (`Section7.lean`) | `hasDerivAt_inv`, `HasDerivAt.inv`, `continuousOn_inv₀` |
| §2.7(ii) rank | `PoleOrderCond f g z₀ ℓ` (`(z−z₀)^ℓ f`, `(z−z₀)^{2ℓ} g` extend analytically to `z₀`), `PoleOrderCond.mono`, `HasRank f g z₀ r` (`ℓ = r + 1` least), `HasRank.least`, `HasRank.unique`, `HasRank.not_ordinary`, `HasRank.isRegularSingularity` (rank 0 ⇒ regular singularity), `HasRank.isIrregularSingularity` (rank ≥ 1 ⇒ irregular), `IsRegularSingularity.hasRank_zero_or` ("a regular singularity has rank 0", up to removable singularities of both `f` and `g`), `PoleOrderCond.isOrdinaryPoint` (`Section7Rank.lean`) | `AnalyticAt.congr`, `nhdsNE_sup_pure`, `tendsto_nhds_unique` |
| 2.7.7 | `RankOneData f g a fc gc` (`a > 0`; `f(z) = ∑ fₛ z^{−s}`, `g(z) = ∑ gₛ z^{−s}` for `\|z\| > a`, the power series in `1/z` having radius of convergence at least `1/a`), `RankOneData.dlmf_2_7_7` (absolutely convergent series form); the point at infinity has rank 1 iff one of `f₀, g₀, g₁` is nonzero (`RankOneData.hasRank_one_iff`, via `poleOrderCond_two` and `hasRegularCoefficients_iff`: `∞` satisfies the regular-singularity condition iff `f₀ = g₀ = g₁ = 0`), `RankOneData.isIrregularSingularity` (`Section7Rank.lean`) | `DifferentiableOn.analyticAt`, `Summable.tsum_eq_zero_add` |
| 2.7.8 | `rankOneTrunc fc gc λ N` (`= e^{λz} z^μ ∑_{s≤N} aₛ/z^s`, `rankOneTrunc_eq`, principal branch); `RankOneData.dlmf_2_7_8`: the series is a formal solution — for `\|z\| > a` off `(−∞, 0]`, `w_N″ + f w_N′ + g w_N = e^{λz} z^μ B_N(z)` with `B_N(z) = O(z^{−N−2})` as `z → ∞`; via the derivative operator `frobT` (`HasRadiusGE.hasDerivAt_frobW`), the bracket coefficients `bracketSeq` (`T(Tb) + f ⋆ Tb + g ⋆ b`, `bracketSeq_zero/one/add_two`), `bracketSeq_truncSeq_eq_zero` (first `N+2` coefficients vanish) and `HasRadiusGE.isBigO_pow` (`Section7Formal.lean`) | `hasSum_nat_add_iff'`, `summable_norm_sum_mul_antidiagonal_of_summable_norm`, `tendsto_inv₀_cobounded`, `Asymptotics.IsBigO.comp_tendsto` |
| 2.7.9 | `rankOneChar fc gc λ = λ² + f₀λ + g₀`, `exists_charRoots` (`Section7Rank.lean`) | `Complex.cpow_nat_inv_pow` |
| 2.7.10 | `rankOneMu fc gc λ = −(f₁λ + g₁)/(f₀ + 2λ)`, `rankOneMu_mul`; "the construction fails iff `λ₁ = λ₂`, that is, when `f₀² = 4g₀`": `fc0_add_two_mul_eq` (`f₀ + 2λ₁ = λ₁ − λ₂`), `fc0_add_two_mul_eq_zero_iff`, `charRoots_eq_iff` (`Section7Rank.lean`) | |
| 2.7.11 | `rankOneCoeff fc gc λ μ` (`a₀ = 1`, well-founded recursion over `Fin`), `rankOneCoeff_succ` (reflected form), `dlmf_2_7_11` (DLMF's form with `∑_{r=1}^{s}`, `s ≥ 1`, `f₀ + 2λ ≠ 0`) (`Section7Formal.lean`) | `Finset.sum_range_reflect`, `Finset.sum_Icc_succ_top` |
| 2.7.12–2.7.13 | `RankOneData.dlmf_2_7_12_13_18`: for every `J`, `a_{s,1}(λ₁−λ₂)^s − Λ₁ ∑_{j<J} a_{j,2}(λ₁−λ₂)^j Γ(s+μ₂−μ₁−j) = O(Γ(s+μ₂−μ₁−J))` and `a_{s,2}(λ₂−λ₁)^s − Λ₂ ∑_{j<J} a_{j,1}(λ₂−λ₁)^j Γ(s+μ₁−μ₂−j) = O(Γ(s+μ₁−μ₂−J))` as `s → ∞` (DLMF's `Λⱼ/(λ₁−λ₂)^s ∑ …` multiplied through; the `O` stands outside `Λⱼ`, needed when `Cⱼ = 0`). Proof: Olde Daalhuis and Olver (1994), Theorem 2.1 (not the recurrence proof of Olver 1994a, which does not identify `Λⱼ`), in the logarithmic variable: their keyhole contour is a rectangle `R₀ ≤ ℜζ ≤ R`, `θ ≤ ℑζ ≤ θ + 2π` (`rect_coeff`, Cauchy's theorem, `R → ∞`); the connection formula 2.7.17 turns the jump across it into `C e^{κX − e^X}` times the other solution's expansion, giving incomplete Gamma integrals (`ray_gamma_asymp`, `gexp`; lower tails `O(e^{sX₀})` absorbed by `exists_pow_le_Gamma`, `\|Γ(x+iy)\| ≥ sech(πy)^{1/2}Γ(x)` from 5.6.7); abstract form `late_coeff`, cases `late_coeff_one`, `late_coeff_two` (`Section7Late.lean`) | `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, `integral_comp_exp`, `integral_exp_mul_complex`, `intervalIntegral_tendsto_integral_Ioi` |
| 2.7.14–2.7.16 | `RankOneData.dlmf_2_7_14_17` (for `λ₁ ≠ λ₂`, i.e. `f₀² ≠ 4g₀`): solutions `w₁`, `w₂` of the logarithmic form of 2.7.1 (`z = e^ζ`, `ℜζ > ln a`; `logF`, `logG`, `IsODESolution.comp_log` back to 2.7.1 on the cut annulus) with `wⱼ = e^{λⱼz}((λ₂−λ₁)z)^{μⱼ}(∑_{s<K} a_{s,j} z^{−s} + O(z^{−K}))` for every `K` in `\|ph((λ₂−λ₁)z)\| ≤ 3π/2 − δ` (2.7.15), resp. `−π/2 + δ ≤ ph((λ₂−λ₁)z) ≤ 5π/2 − δ` (2.7.16), every `δ > 0` (`HasExpansionOn` on `phSector`); unique (any solution with the same expansions coincides), linearly independent (`IsFundamentalPair`). Proof (Olver 1997b, Ch. 7, Theorems 2.1–2.2): normalized equation `v″ + (κ + P)v′ + Qv = 0` (`Section7RankOne`), Volterra equations along straight rays with `τ`-only kernels (`ray_volterra`, `Section7Ray`), three overlapping regions glued by a Wronskian argument (`eqOn_of_ray`, `RankOneData.glue`), continuation to `ℜζ > ln a` (§1.13), closed sector `\|ph\| ≤ π` by continuity (`RankOneData.exists_log_solution`), extension to `3π/2 − δ` by the connection argument (`connection`) — Olver's alternative proof; his modified-path proof is not used | `hasDerivAt_of_tendstoLocallyUniformlyOn`, `integral_Ioi_mul_deriv_eq_deriv_mul`, `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` |
| 2.7.17 | `RankOneData.dlmf_2_7_14_17`: `w₁(ζ) = e^{2πiμ₁} w₁(ζ − 2πi) + C₁ w₂(ζ)` and `w₂(ζ) = e^{−2πiμ₂} w₂(ζ + 2πi) + C₂ w₁(ζ)` on `ℜζ > ln a` (`w(ze^{∓2πi}) = W(ζ ∓ 2πi)`); the multipliers `e^{±2πiμⱼ}` are identified on the ray `ph((λ₂−λ₁)z) = π` (resp. `0`), where both expansions hold and the other solution is recessive (`connection`) | `dlmf_1_13_6`, `dlmf_1_13_2` |
| 2.7.18 | `RankOneData.dlmf_2_7_12_13_18`: `Λ₁ = −i e^{(μ₂−μ₁)πi} C₁/(2π)`, `Λ₂ = i C₂/(2π)` with the Stokes multipliers of 2.7.17 (Olde Daalhuis–Olver 1994 assume `λ₂ − λ₁ = 1`; with DLMF's normalization `((λ₂−λ₁)z)^{μⱼ}` in 2.7.14 the formula holds unchanged for general `λⱼ`) | |
| 2.7.19 | Fabry's transformation: `fabryF`, `fabryG`, `isODESolution_fabry` (`W(t) = e^{f₀t²/2} w(t²)` solves the transformed equation on `{t ≠ 0, t² ∈ D}`), `fabry_inverse` (`w(z) = e^{−f₀z/2} W(z^{1/2})`); `RankOneData.fabry` (for `f₀² = 4g₀` the transformed coefficients satisfy 2.7.7 for `\|t\| > √a`, `fabryFc`/`fabryGc` with `F̃₀ = 0`, `F̃₁ = 2f₁−1`, `G̃₀ = 4(g₁ − f₀f₁/2)`, `G̃₁ = 0`, via `evenSpread`/`oddSpread`); `RankOneData.fabry_dichotomy` (regular-singularity condition at `t = ∞`, or rank 1 with unequal characteristic roots); `fabry_example_ordinary` (the first case can be an ordinary point) (`Section7Fabry.lean`) | `HasSum.even_add_odd`, `Real.sqrt_lt'`, `Nat.even_or_odd'` |
| 2.7.20 | `IsLGSolution I f g w` (`w` of class `C²` on the open interval `I`, `w″ = (f + g) w`), `IsLGSolution.of_hasDerivAt`, `contDiffOn_two_of_hasDerivAt`; hypotheses `LGSetup I f g ξ` (`I` open, order-connected, nonempty; `f > 0` of class `C²`; `g` continuous; `ξ′ = f^{1/2}`, DLMF's `∫ f^{1/2} dx`). Interval ends: `ioLowerEnd I` / `ioUpperEnd I` (`atBot` / `atTop` on the subtype `I`, finite or infinite ends) (`Section7LG.lean`, `Section7LGVolterra.lean`) | `contDiffOn_succ_iff_deriv_of_isOpen`, `Filter.EventuallyEq.deriv_eq` |
| 2.7.21–2.7.23 | `LGSetup.dlmf_2_7_21` (`w₁ = f^{−1/4} e^{ξ}(1 + ε₁)`, `\|ε₁\|, ½ f^{−1/2} \|ε₁′\| ≤ exp(½ 𝒱_{a₁,x}(F)) − 1`, given `𝒱_{a₁,x}(F) < ∞`), `LGSetup.dlmf_2_7_22` (`w₂ = f^{−1/4} e^{−ξ}(1 + ε₂)`, bounds with `𝒱_{a₂,x}(F)`, by reflection `x ↦ −x`: `LGSetup.reflect`, `lgControl_reflect`, `lgVarUpper_eq`). Proof: Liouville's substitution `w = f^{−1/4} e^{ξ} u` and the Volterra equation `u(x) = 1 − ½ ∫_{a₁}^{x} (1 − e^{2ξ(v)−2ξ(x)}) F′(v) u(v) dv`, solved by Picard iteration (`lgIter`, `\|hₙ\| ≤ (V/2)ⁿ/n!` via `∫_{a₁}^{x} \|F′\| Φ′(V) = Φ(V(x)) − Φ(0)`), `VolterraLG.exists_solution` (`u′ = −f^{1/2} P`, `P′ = −2f^{1/2}P + F′u`, `\|P\| ≤ 2(e^{V/2} − 1)`); relations `phi_sq_mul_sqrt` (`φ² f^{1/2} = 1`), `phi_deriv_rel` (`Section7LGVolterra.lean`, `Section7LG.lean`) | `MeasureTheory.integral_tsum_of_summable_integral_norm`, `continuousOn_tsum`, `tendsto_setIntegral_of_antitone`, `intervalIntegral.integral_hasDerivAt_right`, `exists_hasDerivAt_eq_slope`, `NormedSpace.exp_eq_tsum_div`, `MeasurableEmbedding.setIntegral_map`, `Measure.map_neg_eq_self` |
| 2.7.24 | `lgControl f g = f^{−1/4} (f^{−1/4})″ − g f^{−1/2}` (the integrand `F′` of the error-control function; `lgPhi f = f^{−1/4}`) (`Section7LG.lean`) | |
| 2.7.25 | `volterraV I (lgControl f g) x = ∫_{a₁}^{x} \|F′\|` (`𝒱_{a₁,x}(F)`), `lgVarUpper I f g x = ∫_{x}^{a₂} \|F′\|` (`𝒱_{a₂,x}(F)`); `LGSetup.dlmf_2_7_25`: for any `F` with `F′ = lgControl`, `𝒱_{a₁,x}(F) − 𝒱_{a₁,a}(F)` is the total variation of `F` on `[a, x]` (§2.3(i), via `variationIntegral_eq_toReal` of §1.4(v)) (`Section7LG.lean`) | `eVariationOn` |
| 2.7.26–2.7.27 | `LGSetup.dlmf_2_7_26` (`w₁ ∼ f^{−1/4} e^{ξ}` as `x → a₁+`), `LGSetup.dlmf_2_7_27` (`w₂ ∼ f^{−1/4} e^{−ξ}` as `x → a₂−`), from `𝒱 → 0` at the ends (`VolterraLG.V_tendsto`, `tendsto_setIntegral_ioLowerEnd`, `LGSetup.tendsto_neg_ioUpperEnd`). Uniqueness: DLMF's claim is false as stated (`dlmf_2_7_26_not_unique`: `eˣ` and `cosh x` on `(0, 1)`); DEFERRED: uniqueness under `\|∫ f^{1/2}\| → ∞` (needs IVP uniqueness for linear second-order ODEs) (`Section7LG.lean`) | `squeeze_zero_norm'` |
| 2.7.28–2.7.29 | DEFERRED: the dominant solutions `w₃ ∼ f^{−1/4} e^{ξ}` as `x → a₂−`, `w₄ ∼ f^{−1/4} e^{−ξ}` as `x → a₁+` (need a global existence theorem for linear second-order ODEs on `I`, or a Volterra construction from an interior base point) | |
| 2.7.30 | `dlmf_2_7_30`: if `w₁ ∼ φ e^{ξ}`, `w₄ ∼ φ e^{−ξ}` and `ξ → −∞`, then `w₁/w₄ → 0` (recessive/dominant) (`Section7LG.lean`) | `Real.tendsto_exp_atBot` |
| 2.7.31 | Example `w″ = (x + ln x) w`, treated on `(1, ∞)` with `f = x + ln x` (`exF`), `g = 0`: `exSetup`, `exControl_bound` (`\|F′(x)\| ≤ (3/2) x^{−5/2}`), `exControl_integrableOn`; `dlmf_2_7_31_remark` (`f = x`, `g = ln x` is not admissible: `𝒱_{x,∞}(F) = ∞`) (`Section7LGExample.lean`) | `HasDerivAt.rpow_const`, `Real.hasDerivAt_rpow_const`, `integrableOn_Ioi_rpow_iff` |
| 2.7.32 | `dlmf_2_7_32` (`f^{1/2} = x^{1/2} + ½ x^{−1/2} ln x + O(x^{−3/2} (ln x)²)`), with the explicit `abs_exR_le` (`\|exR\| ≤ (ln x)²/(8 x^{3/2})`) and `abs_exR_le_rpow` (`≤ 8 x^{−5/4}`) (`Section7LGExample.lean`) | `Real.log_le_rpow_div` |
| 2.7.33 | `dlmf_2_7_33`: a solution `w₂ ∼ x^{−1/4−√x} exp(2x^{1/2} − ⅔ x^{3/2})` as `x → +∞`, with `∫ f^{1/2}` normalized (`exXi = exMain − ∫_x^∞ exR`, `exXi_hasDerivAt`, `exXi_sub_exMain_tendsto`) (`Section7LGExample.lean`) | `intervalIntegral_tendsto_integral_Ioi`, `Real.isLittleO_log_id_atTop`, `Real.div_rpow` |
| 2.7.34 | DEFERRED with 2.7.28 (`w₃` dominant) | |
| 2.7.35 | `IsSolW` (`w″ = w` on `ℂ`, as `IsODESolution univ 0 (−1)`), `isODESolution_exp`, `isODESolution_exp_neg`, `isODESolution_cosh`, `isODESolution_sinh`; Wronskians `wronskian_exp_pair` (`= −2`), `wronskian_cosh_sinh` (`= 1`) (`Section7NumSat.lean`) | `Complex.hasDerivAt_exp`, `Complex.hasDerivAt_cosh`, `Complex.cosh_sq_sub_sinh_sq` |
| 2.7.36–2.7.37 | `dlmf_2_7_36`, `dlmf_2_7_37` (`IsFundamentalPair`: every solution is `A e^z + B e^{−z}`, resp. `C cosh z + D sinh z`), via §1.13 `isFundamentalPair_of_wronskian_ne_zero` and `isSCDomain_univ` (`ℂ` is simply connected in DLMF's sense: its complement in `ℂ ∪ {∞}` is `{∞}`); `exp_pair_eq_cosh_sinh` (`C = A + B`, `D = A − B`) (`Section7NumSat.lean`) | `OnePoint.compl_range_coe` |
| §2.7(iv) cancellation, recessive/dominant | `cancelRatio u v = \|u + v\|/(\|u\| + \|v\|)`; `cosh_sinh_cancel` (`C = D ≠ 0`: ratio `→ 0` as `ℜz → −∞`, severe cancellation), `exp_pair_no_cancel_atBot`/`atTop` (ratio `→ 1` as `ℜz → ∓∞` for every `(A, B) ≠ (0, 0)`: the numerically satisfactory pair), `exp_recessive_atBot`, `exp_neg_recessive_atTop` (`e^z/e^{−z} → 0` as `ℜz → −∞`, `e^{−z}/e^z → 0` as `ℜz → +∞`). Not formalized (descriptive): "one member has to be recessive" near a singularity; the oscillatory definition "same amplitude, ½π out of phase" (`Section7NumSat.lean`) | `Complex.norm_exp`, `squeeze_zero'`, `tendsto_of_tendsto_of_tendsto_of_le_of_le` |

### §2.8 Differential Equations with a Parameter

| DLMF | Azurite | Mathlib |
|---|---|---|
| 2.8.1 | `IsParamSolution D u f g w` (`w″ = (u² f + g) w` in `D`) (`Section8.lean`) | |
| §2.8(i) cases | `IsTransitionPoint` (zero or singularity of `f`), `IsCaseI` (no transition points in `D`, `g` analytic), `IsCaseII` (simple zero of `f`, `g` analytic), `IsCaseIII` (simple pole of `f`, `(z−z₀)² g` analytic); `IsCaseI.analyticAt_ne_zero`, `IsCaseII.isTransitionPoint`, `IsCaseIII.isTransitionPoint` (`Section8.lean`) | |
| 2.8.2–2.8.4 | `dlmf_2_8_3` (`W = ż^{−1/2} w`, via `q` with `q² ż = 1`; `d²W/dξ² = (u² ż² f + ψ) W`), `liouvillePsi` (`ψ = ż² g + ż^{1/2} d²(ż^{−1/2})/dξ²`), from §1.13(iv) `dlmf_1_13_19`, `dlmf_1_13_20` (`Section8.lean`) | |
| 2.8.5–2.8.7 | `liouville_choice` (`F′ = s`, `s² = f`, `F(z(ξ)) = H(ξ)`, `H′ = k` ⇒ `ż² f = k²`), `dlmf_2_8_5` (`ż² f = 1`), `dlmf_2_8_6` (`⅔ ξ^{3/2} = ∫ f^{1/2}` ⇒ `ż² f = ξ`), `dlmf_2_8_7` (`2 ξ^{1/2} = ∫ f^{1/2}` ⇒ `ż² f = 1/ξ`); property (a), `ξ` and `z` analytic functions of each other at the transition point: `dlmf_2_8_i_caseI`, `dlmf_2_8_i_caseII`, `dlmf_2_8_i_caseIII` (explicit construction via `exists_analytic_root`, power-series solutions of `(z − z₀)K′ + aK = k` (`exists_euler_ode`), `exists_factor_of_zero`; inverse by `exists_analytic_inverse`) (`Section8.lean`, `Section8Transition.lean`) | `HasDerivAt.cpow_const`, `AnalyticAt.analyticAt_localInverse`, `HasStrictDerivAt.eventually_left_inverse`, `dslope`, `AnalyticAt.cpow` |
| 2.8.8 | `dlmf_2_8_8` (`d²W/dξ² = (u² ξ^m + ψ) W` when `ż² f = ξ^m`) (`Section8.lean`) | |
| §2.8(i) approximating equations | Case I: `caseI_exp` (`e^{±uξ}` solve `W″ = u² W`); Case II: `caseII_airy` (`A(cξ)`, `c³ = u²`, solves `W″ = u² ξ W` when `A″(t) = t A(t)`, the Airy equation of §9.2) (`Section8.lean`) | |
| 2.8.9 | `dlmf_2_8_9`: if `t² y″ + t y′ − (σt² + ν²) y = 0` (`σ = 1` modified Bessel, `σ = −1` Bessel), `W = ξ^{1/2} y(2uξ^{1/2})` solves `W″ = (σu²/ξ + ρ/ξ²) W`, `ρ = (ν² − 1)/4` (order `±(1 + 4ρ)^{1/2}`); `hasDerivAt_cpow_half`. Not formalized: the existence of `ρ = lim ξ² ψ(ξ)` (`Section8.lean`) | |
| 2.8.10 | `IsLGSolution I (fun _ => u²) ψ W` (`d²W/dξ² = (u² + ψ) W`, `C²`), for real `u > 0` and `ξ` in an open interval `I = (α₁, α₂)` (the real-variable case; DLMF's `𝚫` may be a complex domain, with paths along which `ℜv` is monotone) (`Section8CaseI.lean`) | |
| 2.8.11 | `CaseIData.dlmf_2_8_11`: for `n ≥ 1` there is `C` with, for every `u ≥ 1`, a solution `W_{n,1} = e^{uξ}(∑_{s<n} A_s/u^s + η)`, `\|η\| ≤ C/uⁿ`, `\|∂η/∂ξ\| ≤ C/u^{n−1}` on `I` (uniform and differentiable; reference point `α₁`, `𝚫₁(α₁) = I`). Hypotheses `CaseIData` (2.8.13 in derivative form, `𝒱(A₁) = ½∫\|ψ\| < ∞`, `𝒱(Aₙ) = ∫\|Aₙ′\| < ∞`). Proof: the residual of the truncated sum is `−2u^{1−n}Aₙ′e^{uξ}` (`CaseIData.sum_identity`), and `η″ + 2uη′ − ψη = 2u^{1−n}Aₙ′` is solved by `exists_forced_caseI` (forced Volterra equation with kernel `(1 − e^{−2u(ξ−v)})/(2u)`, `Section8Volterra.lean`: `forcedIter`, `VolterraLG.exists_forced_solution`) (`Section8CaseI.lean`) | `HasDerivAt.fun_sum` |
| 2.8.12 | `CaseIData.dlmf_2_8_12`: `W_{n,2} = e^{−uξ}(∑_{s<n} (−1)^s A_s/u^s + η)` with the same bounds (reference point `α₂`), by reflection (`CaseIData.reflect`: `ψ(−ξ)`, `(−1)^s A_s(−ξ)`) (`Section8CaseI.lean`) | |
| 2.8.13 | `dlmfA ψ x₀ c` (`A₀ = 1`, `A_{s+1} = −½A_s′ + ½∫_{x₀}^{ξ} ψA_s + c_s`, constants of integration arbitrary), `dlmf_2_8_13` (for `ψ ∈ C^∞`: every `A_s` is `C^∞` and `2A_{s+1}′ = −A_s″ + ψA_s`), `CaseIData.of_dlmfA` (`Section8CaseI.lean`) | `contDiffOn_infty_iff_deriv_of_isOpen`, `ContDiffOn.deriv_of_isOpen` |
| §2.8(ii) remarks | Not formalized: error bounds, pure imaginary or complex `u`, inhomogeneous equations, independence of `n` (DLMF refers to Olver 1997b, Ch. 10); the complex-domain regions `𝚫_j(α_j)` | |
| 2.8.14 | The equation `d²W/dξ² = (u²ξ + ψ(ξ)) W` on `(α₁, α₂) ∋ 0` (in the residual form of `CaseIIData.dlmf_2_8_15_formal`) (`Section8CaseII.lean`) | |
| 2.8.15–2.8.16 | **`dlmf_2_8_15_22`**, **`dlmf_2_8_16_23`** (DLMF's hypotheses: `ψ ∈ C^∞` on `I ∋ 0`, `A_s`, `B_s` from 2.8.17–2.8.18 with any constants, `𝒱(\|ξ\|^{1/2}B₀)`, `𝒱(\|ξ\|^{1/2}B_{n−1})` finite as `∫_I \|d/dv(\|v\|^{1/2}B)\| < ∞`): for `n ≥ 1` there is `C` with, for every `u ≥ 1`, a `C^∞` solution `W_{n,1}` (`W_{n,2}`) with `W = Ai(u^{2/3}ξ)(∑A_s/u^{2s} + η₁) + Ai′(u^{2/3}ξ)(∑B_s/u^{2s+4/3} + η₂)`, `\|η_j\| ≤ C/u^{2n−1}`, uniformly on `I`; general forms `CaseIIData.dlmf_2_8_15`, `dlmf_2_8_16` (hypotheses `CaseIIData`, `∫_I \|ψ\|\|v\|^{−1/2}`, `∫_I \|ψA_{n−1} − A″_{n−1}\|\|v\|^{−1/2}` finite). Proof (Olver 1997b, Ch. 11): the formal expansion `CaseIIData.dlmf_2_8_15_formal` leaves the residual `u^{2−2n}(A″_{n−1} − ψA_{n−1})𝒜(u^{2/3}ξ)`; the error solves a Volterra equation with the Airy kernel `(π/u^{2/3})(Ai(x)Bi(y) − Bi(x)Ai(y))` from `α₂` (`Ai`, `sepVolterra_upper`) or `α₁` (`Bi`, `SepVolterra.exists_solution`, `Section8SepVolterra.lean`), `\|K\| ≤ (2π/u^{2/3}) env Ai(x) env Bi(y)` by the monotone ratio `env Bi/env Ai` (`eBi_mul_eAi_le`), and Olver's `λ`: `env Ai · env Bi ≤ λ\|x\|^{−1/2}` (`exists_eAi_mul_eBi_le`, from 9.8.20, 9.7.15–9.7.16); the `env` error splits into `Ai·O + Ai′·O` by `MN sin(θ − ϕ) = 1/π` (`exists_decomp_Ai`, `exists_decomp_Bi`, `Section8AiryEnv.lean`); `C^∞` by bootstrapping (`contDiffOn_of_ode`) (`Section8CaseIIError.lean`) | |
| 2.8.17 | `regB g ξ = ∫_0^1 g(ξσ²) dσ` (`regPhi`), `dlmf_2_8_17_pos` / `dlmf_2_8_17_neg` (DLMF's two one-sided formulas, via equal derivatives and `O(√ξ)` at `0`), `regB_ode` (`B + 2ξB′ = g`), `regPhi_hasDerivAt`, `regPhi_smooth` (`C^∞` through the turning point) (`Section8CaseII.lean`) | `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `integral_rpow`, `intervalIntegral.integral_comp_neg`, `contDiffOn_infty` |
| 2.8.18 | `caseIIA`, `caseIIB`, `caseIIBOf`, `dlmf_2_8_18` (all `A_s`, `B_s` are `C^∞`; `B_s + 2ξB_s′ = ψA_s − A_s″`; `2A_{s+1}′ = −B_s″ + ψB_s`; constants of integration arbitrary) (`Section8CaseII.lean`) | |
| 2.8.19 | `dlmf_2_8_19` (`∃ c ∈ (−0.36605, −0.36604)`, `Ai(c) = Bi(c) > 0`, every other root has larger `\|x\|`): `Ai − Bi` strictly decreasing on `[−1/2, ∞)` (`airyAi_sub_Bi_strictAntiOn`; `f′ ≥ 0`, `g′ > 0` on `[−1/2, 0]` by the MVT with `f″ = xf`, `g″ = xg`), sign change by kernel-checked rational enclosures (`aiQ`, `biQ`, `Chapter9/SeriesValues.lean`); `dlmf_2_8_20_21` (envelopes of `Ai`, `Bi` continuous, unconditionally) (`Section8Root.lean`) | `intermediate_value_Ioo'`, `strictAntiOn_of_hasDerivWithinAt_neg` |
| 2.8.20–2.8.21 | `envAi`, `envBi`, `envAi_envBi_continuous` ("these envelopes are continuous", given `Ai(c) = Bi(c) ≥ 0`), `abs_le_envAi` (`\|Ai\| ≤ envAi`, `\|Bi\| ≤ envBi` for `x ≤ c`) (`Section8CaseII.lean`) | `Continuous.if_le` |
| 2.8.22–2.8.23 | **`dlmf_2_8_15_22`**, **`dlmf_2_8_16_23`** (also `CaseIIData.dlmf_2_8_22`, `dlmf_2_8_23`): error `env Ai(u^{2/3}ξ)·C/u^{2n−1}` (`env Bi`), `c = airyC` of 2.8.19; differentiable in `ξ`: the derivative error is `C u^{2/3}/u^{2n−1}` times the derivative envelope `envAiD = \|Ai′\| + \|Bi′\| env Ai/env Bi` (`envBiD = \|Bi′\| + \|Ai′\| env Bi/env Ai`; Olver's `N/E`, `NE`; DLMF names no derivative envelope) ; `CaseIIData.dlmf_2_8_23_lower`: the same `W_{n,2}` also has error `≤ C′𝒱_{α₁,ξ}(\|v\|^{1/2}B_{n−1})·env Bi(u^{2/3}ξ)` (the Volterra bound integrated from `α₁`), which vanishes as `ξ → α₁` (used to identify `Y_ν` in 10.20.5) (`Section8CaseIIError.lean`) | |
| 2.8.24 | The equation `d²W/dξ² = (u²/(4ξ) + (ν² − 1)/(4ξ²) + ψ(ξ)/ξ) W` on `(α₁, α₂) ∋ 0` (in the residual form of `CaseIIIData.dlmf_2_8_25_formal`) (`Section8CaseIII.lean`) | |
| 2.8.25–2.8.26, 2.8.29–2.8.30 | `IsCaseIIIPair` (`a′ = ((ν+1)/(2ξ))a + (u/(2ξ))b`, `b′ = (u/2)a + ((1−ν)/(2ξ))b`); `besselPair_pos` (`ξ^{1/2}𝓕_ν(uξ^{1/2})`, `ξ𝓕_{ν+1}(uξ^{1/2})` for `(I_ν, I_{ν+1})`, `(K_ν, −K_{ν+1})`, from the recurrences 10.29.2), `besselPair_neg` (`\|ξ\|^{1/2}𝓕_ν(u\|ξ\|^{1/2})`, `−\|ξ\|𝓕_{ν+1}(u\|ξ\|^{1/2})` for `(J_ν, J_{ν+1})`, `(Y_ν, Y_{ν+1})`, from 10.6.2); `CaseIIIData.dlmf_2_8_25_formal`: the truncated expansion `a∑_{s<n}A_s/u^{2s} + b∑_{s<n−1}B_s/u^{2s+1}` satisfies 2.8.24 up to the single residual `a·u^{2−2n}(A″_{n−1} + (ν+1)A′_{n−1}/ξ − ψA_{n−1}/ξ)` (coefficient identities `CaseIIIData.coeff_a`, `coeff_b`); hypotheses `CaseIIIData`. Solutions with error terms: **`dlmf_2_8_25`**, **`dlmf_2_8_26`** (`ξ > 0`), **`dlmf_2_8_29_35`**, **`dlmf_2_8_30_36`** (`ξ < 0`), DLMF's hypotheses, `C^∞` solutions for every `u ≥ 1`, uniform and differentiable (`Section8CaseIIIError.lean`, 2026-12-30) (`Section8CaseIII.lean`) | |
| 2.8.27, 2.8.31 | `caseIIIBOf` (`B = −A′ + 2∫_0^1 g(ξσ²) dσ`, `g = ψA − (ν + ½)A′`, `C^∞` through the pole), `dlmf_2_8_27` (`ξ > 0`), `dlmf_2_8_31` (`ξ < 0`), both from `dlmf_2_8_17_pos` / `dlmf_2_8_17_neg` (`Section8CaseIII.lean`) | |
| 2.8.28 | `caseIIIA`, `caseIIIB`, `dlmf_2_8_28` (all `A_s`, `B_s` are `C^∞`; `ξB_s′ + ½B_s = ψA_s − (ν+1)A_s′ − ξA_s″`; `A_{s+1}′ = (ν−1)B_s′ − ξB_s″ + ψB_s`; constants of integration arbitrary) (`Section8CaseIII.lean`) | |
| 2.8.32 | **`dlmf_2_8_32`**: `X_ν` (`besselX`) is the smallest positive root of `J_ν + Y_ν`, and `θ_ν(X_ν) = −¼π` (`Section8BesselEnv.lean`, 2026-12-30) | |
| 2.8.33–2.8.34 | `envJ`, `envY`, `envJ_envY_continuous` (continuous given `J(X) + Y(X) = 0`, `J(X) ≥ 0`) (`Section8CaseIII.lean`) | `Continuous.if_le` |
| 2.8.35–2.8.36 | **`dlmf_2_8_29_35`**, **`dlmf_2_8_30_36`** (`Section8CaseIIIError.lean`); the envelopes as `√2M_ν cos φ`, `−√2M_ν sin φ`, `φ = min(θ_ν, −¼π)` (`eJ_eY_eq`), `t env J_ν(t) env Y_ν(t) ≤ L` (`exists_eJ_mul_eY_le`) | |
| §2.8(v) Multiple and Fractional Turning Points | Not formalized: no numbered equations. Descriptive survey (multiple turning point: `f` has a zero of multiplicity `λ = 2, 3, 4, …`, `g` analytic; fractional: `(z−z₀)^{−λ} f` and `g` analytic, `λ > −2`); uniform approximations by Bessel functions of order `1/(λ+2)`, approximations but not expansions for `λ ≠ 0, ±1`; results and error bounds in Olver (1977c), connection formulas in Olver (1977a, 1977b, 1978) | |
| §2.8(vi) Coalescing Transition Points | Not formalized: no numbered equations. Bibliographic survey (coalescing turning points: parabolic cylinder functions; turning point and double pole: Bessel functions of variable order; turning point and simple pole: Whittaker functions) with cross-references to later chapters | |

### §2.9 Difference Equations

| DLMF | Azurite | Mathlib |
|---|---|---|
| 2.9.1 | `IsDiffSolution f g w` (`Section9.lean`) | |
| 2.9.2 | `dlmf_2_9_2`, `dlmf_2_9_1_iff_2_9_2` (`Section9.lean`) | `fwdDiff` |
| 2.9.3 | `IsAsympSeqDLMF` (Poincaré along the integers), `isAsympSeqDLMF_iff`; calculus `HasAsympSeries` (`add`, `const_mul`, `sum`, `mul` via `seqConv`, `pow_mul`, `hasAsympSeries_one_add_cpow`) (`Section9.lean`) | `Complex.one_add_cpow_hasFPowerSeriesAt_zero`, `HasFPowerSeriesAt.isBigO_sub_partialSum_pow` |
| 2.9.4 | `dlmf_2_9_4`: each truncation `diffTrunc` of `ρⁿ n^α ∑ aₛ/nˢ` satisfies 2.9.1 up to `ρⁿ n^α B_N(n)`, `B_N = O(n^{−N−2})`; residual identity `formalTrunc_residual`, coefficient identities `diffCoeff_vanish` (`Section9Formal.lean`) | |
| 2.9.5 | `dlmf_2_9_5` (roots, `ρ₁ = ρ₂ ↔ f₀² = 4g₀`), `dlmf_2_9_construction_fails` (`f₀ + 2ρ = 0 ↔ f₀² = 4g₀`), `charRoot_ne_zero` (`Section9Formal.lean`) | `IsAlgClosed.exists_eq_mul_self` |
| 2.9.6 | `diffAlpha`, `diffT_one` (`T(s, 1) = −sρ(f₀ + 2ρ)`) (`Section9Formal.lean`) | |
| 2.9.7 | `diffCoeff`, `diffCoeff_succ`, `dlmf_2_9_7` (DLMF's form) (`Section9Formal.lean`) | `Ring.choose` |
| 2.9.8 | `IsDiffAsympDLMF`, `HasLeading` (`IsDiffAsympDLMF.hasLeading`); consequences for any solutions with these behaviours: `dlmf_2_9_8_independent`, `HasLeading.tendsto_ratio`. DEFERRED: the existence of the solutions `w_j` (Wong and Li 1992b) and error bounds (Zhang et al. 1996) (`Section9Recessive.lean`) | |
| §2.9(i) recessive/dominant | `dlmf_2_9_8_recessive` (`\|ρ₂\| > \|ρ₁\|`, or equal and `ℜα₂ > ℜα₁` ⇒ `w₁/w₂ → 0`), `dlmf_2_9_8_neither` (equal moduli and real parts ⇒ `\|w₁/w₂\| → 1`), `dlmf_2_9_8_recessive_unique` (via `casoratian`, `IsDiffSolution.eq_comb`, `exists_casoratian_ne_zero`), `dlmf_2_9_8_dominant_not_unique`. Not formalized: the informal remark on numerically satisfactory pairs; inverse factorial series (Olde Daalhuis 2004a) (`Section9Recessive.lean`) | |
| 2.9.9 | `dlmf_2_9_9` (each truncation `sqrtTrunc` of `ρⁿ e^{κ√n} n^α ∑ cₛ/n^{s/2}` satisfies 2.9.1 up to `ρⁿ e^{κ√n} n^α O(n^{−(N+4)/2})`), `dlmf_2_9_9_pair` (`κⱼ = (−1)ʲκ`, coefficients `(−1)^{js}cₛ` via `sqCoeff_neg`); residual `sqrtTrunc_residual`, bracket series `sqBracket_series`, coefficients `sqCoeff` ("determined by formal substitution"), `sqCoeff_vanish`. DEFERRED: the existence of the solutions `w_j` (Wong and Li 1992b) (`Section9Sqrt.lean`) | `Complex.exp_bound`, `Complex.one_add_cpow_hasFPowerSeriesAt_zero` |
| 2.9.10 | `dlmf_2_9_10`: `T(s, 0) = T(s, 1) = 0`; `T(s, 2) = 0 ↔ g₀κ² = 2f₀f₁ − 4g₁`; then (`κ ≠ 0`) `T(0, 3) = 0 ↔ 4g₀α = g₀ + 2g₁`; `sqT_three_eq` (`T(s, 3) = −κg₀s/2`), `kappa_ne_zero` (`Section9Sqrt.lean`) | |
| 2.9.11 | `coincPoly`, `dlmf_2_9_11` (factorization `2g₀(α − α₁)(α − α₂)`), `coinc_T_one`, `coinc_T_two` (`T(s, 2) = P(α − s)/2`) (`Section9Coincident.lean`) | `IsAlgClosed.exists_eq_mul_self` |
| 2.9.12 | `coincCoeff`, `dlmf_2_9_12` (formal solutions for a root `α` with `P(α − m) ≠ 0`, `m ≥ 1`), `dlmf_2_9_12_coeff` (the coefficients satisfy 2.9.7), `dlmf_2_9_12_pair` (`α₂ − α₁ ∉ ℤ`: both roots), `dlmf_2_9_12_first` (`α₂ − α₁ ∈ ℕ`: `j = 1`); the parenthetical remark corrected in `dlmf_2_9_ii_coeff` (errata). DEFERRED: existence of `w_j` (`Section9Coincident.lean`) | |
| 2.9.13 | DEFERRED: logarithmic solutions when `α₂ − α₁ = 0, 1, 2, …` (formal analogue of 2.7.6, not done; needs series in `1/n` with a factor `ln n`) | |
| 2.9.14 | Not formalized: pointer to Wong and Li (1992a) for `w(n+2) + n^P f(n) w(n+1) + n^Q g(n) w(n) = 0` | |
| §2.9(iii) Other Approximations | Not formalized: no numbered equations. Bibliographic survey (Liouville–Green analogues with error bounds: Spigler and Vianello 1992, 1997, Spigler et al. 1999; turning points and uniform expansions: Wang and Wong 2003, 2005; arbitrary order: Wimp 1984; orthogonal polynomials: Wang and Wong 2012, Wong 2014, Dai et al. 2014) | |

### §2.10 Sums and Sequences

| DLMF | Azurite | Mathlib |
|---|---|---|
| §2.10(i) `B̃ₙ` | `periodicBernoulli` (`B̃ₙ(x) = Bₙ(x − ⌊x⌋)`), `periodicBernoulli_bound` (`Section10.lean`) | `bernoulliFun`, `bernoulli` |
| 2.10.1 | `dlmf_2_10_1` (Euler–Maclaurin for integers `a < n`, `m > 0`, derivatives up to `f^{(2m)}`, `f^{(2m)}` absolutely integrable); `em_sum` (any real start `t`), `em_unit`, `em_iter`, `em_alt_sum` (`Section10.lean`) | `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `hasDerivAt_bernoulliFun`, `bernoulli_eq_zero_of_odd` |
| 2.10.2 | DEFERRED: the Abel–Plana formula (contour integration on the strip `a ≤ ℜz ≤ n`, the mean-value parameter `ϑₙ`) | |
| 2.10.3 | `exS` (`Section10Example.lean`) | |
| 2.10.4 | `dlmf_2_10_4` (one constant `C` for all `m ≥ 2`, via `exC_succ` and `const_eq_of_tendsto`); `exS_eq`, `exTerm` (`Section10Example.lean`) | `Real.hasDerivAt_mul_log` |
| 2.10.5 | `jlogR`; `dlmf_2_10_5_bound` (sign `(−1)^m`, `R_m − R_{m+1}` is the term `s = m`, `\|R_m\| ≤` that term, same sign); `periodicBernoulli_sub_sign` ("`B̃_{2m}(x) − B_{2m}` is of constant sign `(−1)^m`", from the Fourier series), `em_tail`, `emRem_sign`, `remainder_bound` (`Section10Tail.lean`, `Section10Example.lean`) | `hasSum_one_div_nat_pow_mul_cos`, `intervalIntegral_tendsto_integral_Ioi` |
| 2.10.6 | DONE 2026-11-12 with §5.17: `dlmf_2_10_6` in `Chapter5/Section17Zeta.lean` (the constant of 2.10.4 is Glaisher's `C`; via 5.17.7, not via Abel–Plana 2.10.2) | `riemannZeta_one_sub` |
| 2.10.7 | DEFERRED: `∑_{j<n} j^α ∼ ζ(−α) + …`; the Euler–Maclaurin machinery applies, but identifying the constant with `ζ(−α)` for `α > −1` needs the analytic continuation of the constant in `α` | |
| 2.10.8 | `dlmf_2_10_8` (constant `γ`: `emConst_inv_eq_gamma` from `Real.tendsto_harmonic_sub_log`), `dlmf_2_10_8_bound` (remainder bounded by the first neglected term, same sign) (`Section10Example.lean`) | `Real.tendsto_harmonic_sub_log`, `harmonic_eq_sum_Icc` |
| §2.10(i) closing remarks | Not formalized: pointers to Sidi (2004, 2012a, 2012b), Weniger (2007), Elliott (1998) | |
| 2.10.9–2.10.10 | `dlmf_2_10_9` (summation by parts), `partialSumU` (`Section10Parts.lean`) | |
| 2.10.11 | `sumOsc` (`Section10Parts.lean`) | |
| 2.10.12 | `dlmf_2_10_12` (`\|S\| ≤ ∑ j^α`; `∑ j^α` bounded for `α < −1`, `≤ 1 + ln n` for `α = −1`, `≤ (1 + 1/(α+1)) n^{α+1}` for `α > −1`); `sum_rpow_le` (`≤ K(n^{γ+1} + 1)` for `γ ≠ −1`) (`Section10Parts.lean`) | `Real.summable_nat_rpow`, `harmonic_le_one_add_log`, `exists_hasDerivAt_eq_slope` |
| 2.10.13 | `dlmf_2_10_13` (`Section10Parts.lean`) | |
| 2.10.14 | `dlmf_2_10_14` (`Section10Parts.lean`) | |
| 2.10.15 | `dlmf_2_10_15` (`\|j^α − (j+1)^α + αj^{α−1}\| ≤ \|α(α−1)\| C j^{α−2}`, `C = max(1, 2^{α−2})`, all `j ≥ 1`) (`Section10Parts.lean`) | `norm_image_sub_le_of_norm_deriv_le_segment'` |
| 2.10.16 | `dlmf_2_10_16` (remainder `sumOscRem` with `\|e\| ≤ K(n^{α−1} + 1)`, all `n ≥ 1`); `sumOsc_decomp` (`Section10Parts.lean`) | |
| 2.10.17 | `dlmf_2_10_17` (`\|S\| ≤ K(n^α + 1)`) (`Section10Parts.lean`) | |
| 2.10.18 | `dlmf_2_10_18` (`\|S − e^{inβ}n^α/(e^{iβ} − 1)\| ≤ K(n^{α−1} + 1)`); extensions (Olver 1997b, Ch. 8) not formalized (`Section10Parts.lean`) | |
| 2.10.19 | `hyp0F2` (`₀F₂(−; 1, 1; x) = ∑ xʲ/(j!)³`), `summable_hyp0F2`, `summable_hyp0F2_complex` (entire) (`Section10Entire.lean`) | `Real.summable_pow_div_factorial` |
| 2.10.20 | `dlmf_2_10_20` (`x > 0`, `n ≥ 1`; DONE 2026-11-11): `𝒞` = `cotPath (n − ½)` (big right half circle, imaginary-axis segments, small left half circle, `ClosedPiecewiseC1` on `[0, 4]`, `Section10Contour.lean`); `W = 1` at `0, …, n − 1` (`∮dt/t = 2πi` piece by piece + constancy along `[0, j]`), `W = 0` off the star-shaped `K` (rays to `∞`); residues `F(j)/π` of `F(t)cot(πt)` (`residue_mul_cot`, slope function of `sin(πt)`); `contourIntegral_eq_sum_residues_winding` on `{\|t\| < R + ¼, ℜt > −¾}` (`Section10ContourSum.lean`) | `residue_eq_of_eq_div_add`, `differentiableOn_dslope`, `Complex.differentiable_one_div_Gamma` |
| 2.10.21 | `dlmf_2_10_21` (`cot(πt)/(2i) = −½ − 1/(e^{−2πit} − 1) = ½ + 1/(e^{2πit} − 1)`, `t ∉ ℤ`) (`Section10Entire.lean`) | `Complex.cot_pi_eq_exp_ratio` |
| 2.10.22 | `dlmf_2_10_22` (DONE 2026-11-11): `𝒞₁`, `𝒞₂` = `cotUpper`, `cotLower` (pieces split at `t = R` and `t = −½`); 2.10.21 on each half (`cotUpper_congr`, `cotUpper_linear`), and `∫_{𝒞₂}F − ∫_{𝒞₁}F = 2∫_{−1/2}^{n−1/2}F` from a global primitive of the entire `F` (`Differentiable.isExactOn_univ`, `cotPiece_of_primitive`) (`Section10ContourSum.lean`) | `intervalIntegral.integral_eq_sub_of_hasDerivAt` |
| 2.10.23 | `dlmf_2_10_23` (`₀F₂ = ∫_{−1/2}^∞ F + 2ℜ∫_{−1/2}^{i∞} F/(e^{−2πit} − 1)`, path `cotPathInf` = small quarter circle + imaginary axis) and `dlmf_2_10_23_bound` (`\|₀F₂(x) − ∫_0^∞ F\| ≤ C` for all `x ≥ 1`) (DONE 2026-11-11): conjugation symmetry `cotLower_eq_neg_conj_cotUpper` (`∫_{𝒞₂} = −conj∫_{𝒞₁}`); big quarter circle `O(n^{−1/2})` (`norm_arc_integrand_le`: Stirling lower bound `norm_inv_Gamma_le` (5.11.3 + Stieltjes, `Section6Stirling.lean`), `\|1/(e^{−2πit} − 1)\| ≤ 2e^{−2πℑt}` on the circle `norm_inv_cexp_sub_one_le_circle`); imaginary axis `O(e^{−πy/2})` uniformly in `x` (`norm_imag_integrand_le`); `\|x^t\| ≤ 1` for `ℜt ≤ 0` (`Section10ContourBounds.lean`, `Section10ContourLimit.lean`) | `intervalIntegral_tendsto_integral_Ioi`, `Complex.add_conj`, `intervalIntegral.integral_comp_sub_left` |
| 2.10.24 | `dlmf_2_10_24` (`AsympEqDLMF`): proved by a real-variable route (DLMF's route goes through 2.10.23 and Laplace's method): `₀F₂(v¹⁵) = e^{3v⁵}∑ bⱼ³` (`hyp0F2_eq`), Stirling form `poissonW_eq`, Taylor bound `entPhi_taylor`, tails `poissonW_tail` via `entPhi_tangent`, window terms `window_term`, Gaussian Riemann sum `tendsto_gaussSum`, squeeze `tendsto_main` (`Section10Entire.lean`) | `Stirling.tendsto_stirlingSeq_sqrt_pi`, `Stirling.stirlingSeq'_antitone`, `integral_gaussian`, `Real.abs_log_sub_add_sum_range_le` |
| §2.10(iii) closing remarks | Not formalized: pointers to Olver (1997b, Ch. 8), Ford (1960), Berndt and Evans (1984), Paris and Kaminski (2001, Ch. 5), §16.11 | |
| 2.10.25 | `dlmf_2_10_25` (from §1.10's `dlmf_1_10_6`) (`Section10Darboux.lean`) | |
| 2.10.26 | `dlmf_2_10_26` (positively oriented Jordan curve in the annulus enclosing `0`, via the residue theorem `dlmf_1_10_8`); `laurentCoeff_fourier` (circle form `fₙ = (2πρⁿ)⁻¹∫_0^{2π} f(ρe^{iθ})e^{−inθ}dθ`) (`Section10Darboux.lean`) | |
| §2.10(iv) conditions (a)–(c), (b´), 2.10.27, 2.10.30 | `DarbouxCond` (finitely many singular points on `\|z\| = r` with `O((z − zⱼ)^{σⱼ−1})`, `σⱼ > 0`, continuity elsewhere; (b) via `darbouxCond_of_continuousOn`); `DarbouxCond.tendsto` (radial limit by dominated convergence), `integrable_norm_exp_sub_rpow`, `norm_exp_sub_exp_ge` (Jordan's inequality), `norm_sub_ge_of_circle`; 2.10.27 (`g`'s coefficients) is `laurentCoeff g` (`Section10Darboux.lean`) | `Real.mul_le_sin`, `intervalIntegral.tendsto_integral_filter_of_dominated_convergence`, `Function.Periodic.intervalIntegrable` |
| 2.10.28 | `dlmf_2_10_28` (both forms; `h` is `f − g` extended to `\|z\| = r`) (`Section10Darboux.lean`) | |
| 2.10.29 | `dlmf_2_10_29` (`rⁿ(fₙ − gₙ) → 0` as `n → ±∞`, under (b´)) (`Section10Darboux.lean`) | Riemann–Lebesgue `tendsto_intervalIntegral_mul_exp_cocompact` (§1.8) |
| 2.10.31–2.10.32 | `dlmf_2_10_31` (`rⁿ\|n\|^m\|fₙ − gₙ\| → 0` when `f^{(m)} − g^{(m)}` satisfies (b) or (b´)); proved from 2.10.29 for the derivatives and `laurentCoeff_iterate_deriv`, not by integrating by parts (`Section10Darboux.lean`) | `circleIntegral.integral_eq_zero_of_hasDerivWithinAt` |
| §2.10(iv) Example setup | `legendreP` (Bonnet recurrence, 18.9.1); `α ∈ (0, π)`, not `(0, 2π)` (erratum, `dlmf_2_10_36_false`); coefficient calculus `laurentCoeff_add'`/`_const_mul`/`_mul_id`/`_zero'`, `hasSum_taylor` (Taylor series from `laurentCoeff`), `laurentCoeff_ode` (coefficient recurrence of `(p₀ + p₁z + p₂z²)G′ = (q₀ + q₁z)G`) (`Section10Legendre.lean`) | `DifferentiableOn.hasFPowerSeriesOnBall`, `cauchyPowerSeries_apply`, `two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable` |
| 2.10.33 | `dlmf_2_10_33` (`HasSum`, `\|z\| < 1`) for `legendreGen = (1 − ze^{iα})^{−1/2}(1 − ze^{−iα})^{−1/2}` (principal powers; `legendreGen_sq`, `legendreGen_zero` fix the branch); coefficients via the ODE `(1 − 2z cos α + z²)f′ = (cos α − z)f` (`legendreGen_ode`, `laurentCoeff_legendreGen`) | `HasDerivAt.cpow_const` |
| 2.10.34 | `legendreCmp` (`A₊(1 − ze^{iα})^{−1/2} + A₋(1 − ze^{−iα})^{−1/2}`; DLMF's grouping `legendreCmp_comb`, branch `legendreBranch_sq`) | |
| 2.10.35 | `dlmf_2_10_35` (`laurentCoeff_hsq`: `(1 − βz)^{−1/2}` has coefficients `βⁿΓ(n+½)/(√π n!)`, from its ODE) | `Real.Gamma_one_half_eq` |
| (b´) for the example | `legendre_darbouxCond` (`f′ − g′`, `σ = ½` at `e^{±iα}`; `legendreAP_eq`/`legendreAM_eq`: `A₊ = (1 − e^{−2iα})^{−1/2}`, `A₋ = (1 − e^{2iα})^{−1/2}`; local estimate `sing_bound`) | `HasDerivAt.isBigO_sub`, `Complex.norm_cpow_real`, `Complex.log_exp` |
| 2.10.36 | `dlmf_2_10_36` (`n\|Pₙ(cos α) − (2/(πn sin α))^{1/2} cos(nα + ½α − ¼π)\| → 0`, `0 < α < π`), from `dlmf_2_10_31` (`m = 1`, `r = 1`) and `halfGamma_bounds` (`(n+½)^{−1/2} ≤ Γ(n+½)/n! ≤ n^{−1/2}` by log-convexity, in place of 5.11.7); `dlmf_2_10_36_false` (fails for `π < α < 2π`) | `Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma` |

### §2.11 Remainder Terms; Stokes Phenomenon

Numerical claims are computed by `AzBigExpFloat` (interval evaluation with directed rounding, `AzBigExpFloat/Interval.lean`), checked in the kernel (`decide +kernel`), and turned into real bounds by `AzBigExpFloat/Equiv/Interval.lean`.

| DLMF | Azurite | Mathlib |
|---|---|---|
| §2.11(i) advice (judging accuracy by the size of terms, comparison with a nonasymptotic method, sectors of validity and Stokes lines) | Not formalized (no mathematical content) | |
| `φ = 1/(t² + 1)` and its derivatives | `cauchyD k = (−1)^k k! ℑ((t − i)^{−k−1})` (`hasDerivAt_cauchyD`, `cauchyD_zero`, `cauchyD_eq`, `cauchyD_odd_zero`, bounds `abs_cauchyD_le`, `abs_cauchyD_odd_le`, `abs_cauchyD_le_pow`, `abs_cauchyD_le_inv`) (`Section11.lean`) | `hasDerivAt_zpow`, `HasDerivAt.comp_ofReal` |
| 2.11.1 | `cosIntI` | |
| 2.11.2 | `dlmf_2_11_2` (remainder after `n` terms `≤ (\|q_{n+1}(π)\| + ∫_0^π \|φ^{(2n+2)}\|)/m^{2n+2}` for every integer `m ≥ 1`), from the exact form `dlmf_2_11_2_exact` (`ibp_two`, two integrations by parts per step); `q_s = (−1)^{s−1}φ^{(2s−1)}` (`cosIntQ`) | `intervalIntegral.integral_mul_deriv_eq_deriv_mul` |
| 2.11.3 | `dlmf_2_11_3` | |
| "On rounding to 5D, `q₁(π) = −0.05318`, …" | `dlmf_2_11_i_q_decimals` (AzBigExpFloat decimal rendering of both ends of each enclosure), `dlmf_2_11_i_q_values` (`\|q_s(π) − v_s\| < 5·10^{−6}`) (`Section11Numerics.lean`) | |
| 2.11.4 | `dlmf_2_11_4_term_decimals`, `dlmf_2_11_4_decimals` (the terms and the sum to 7D), `dlmf_2_11_4` (`\|S₃ + 0.0005271\| < 5·10^{−8}`) | |
| "to 7D `I(10) = −0.0004558`" | `dlmf_2_11_i_I10_decimal`, `dlmf_2_11_i_I10`, via `cosIntI_add_tail` (`I(m) + ∫_π^∞ = ½πe^{−m}`, from §1.14 `integral_poisson_kernel_cos`) and `dlmf_2_11_i_shifted` with `n = 3` | `integral_Ioi_mul_deriv_eq_deriv_mul` |
| "approximately 700 times the last term" | `dlmf_2_11_i_ratio` (`713 < (I(10) + 0.0005271)/10^{−7} < 714`) | |
| "(2.11.2) is a more accurate expansion for `I(m) − ½πe^{−m}`" | `dlmf_2_11_i_shifted` (remainder involves only `[π, ∞)`: `≤ ((2n+1)!/(π² + 1)^{n+1} + (2n+1)!/π^{2n+2})/m^{2n+2}`; tail expansion `cosIntTail_exact`, `ibp_two_tail`, `integral_abs_cauchyD_tail_le`) | `integral_Ioi_rpow_of_lt` |
| "the asymptotic series represents an infinite class of functions" | `dlmf_2_11_i_same_expansion` (`I(m)` and `I(m) − ½πe^{−m}` have the same expansion) | |
| §2.11(ii) `E_p` on the Riemann surface of `ln` | `genExpInt p w = e^{(p−1)w} ∫_z^∞ e^{−t}t^{−p} dt`, `z = e^w`, `ph z = ℑw` (DLMF 8.19.1–8.19.3; the second factor `eiP` = `∫_1^∞ − ∫_0^w` of the entire `exp(−e^v)e^{(1−p)v}` by `Complex.wedgeIntegral`), all `p ∈ ℂ`, entire in `w` (`differentiable_genExpInt`); 8.19.12 on the Riemann surface `eiP_succ`; decay `eiP_small` (`Section11Expint.lean`). The analytic continuation in `p` for `ℜp ≤ 0` is the definition (8.19.1), not proved from 2.11.5 | `Complex.wedgeIntegral`, `Differentiable.isExactOn_univ` |
| 2.11.5 | `dlmf_2_11_5` (`ℜp > 0`, `\|ph z\| < π/2`, principal `z^{p−1}`): the ray `t = z + σ` and Fubini (`gamma_mul_integral_eq`) (`Section11ExpintLaplace.lean`) | `MeasureTheory.integral_integral_swap` |
| 2.11.6 | `dlmf_2_11_6` (remainder after `n` terms `≤ C\|e^{−z}\|/\|z\|^{n+1}` for `\|z\| ≥ 1`, `\|ph z\| ≤ 3π/2 − δ`), from the exact `genExpInt_expansion` (repeated integration by parts in place of Watson's lemma) and the ray bound `norm_eiP_le_sector` (`eiP_eq_ray`: path `t = z(1 + σe^{iθ})`, `θ = rayAngle`, ending on the principal sheet) (`Section11ExpintAsymp.lean`) | |
| "poor accuracy … as ph z approaches ±3π/2" | Not formalized (qualitative) | |
| 8.19.18 (`m = 1`) | `dlmf_8_19_18`: `E_p(ze^{2πi}) = (2πi e^{pπi}/Γ(p)) z^{p−1} + E_p(z)` for all `p`; constant `eiC` = `(e^{2πip} − 1)Γ(1 − p)` for `ℜp < 1` (`eiC_of_re_lt_one`, loop shrunk to `0`, `integral_eiF_eq_Gamma`), `= 2πi e^{pπi}/Γ(p)` by reflection (`reflection_connConst`), all `p` by `eiC_succ` and continuity in `p` (`eiC_eq_connConst`) | `Complex.Gamma_mul_Gamma_one_sub`, `integral_comp_exp`, `Complex.differentiable_one_div_Gamma` |
| 2.11.7 | `dlmf_2_11_7` (`π/2 + δ ≤ ph z ≤ 7π/2 − δ`, `z^{p−1} = e^{(p−1)w}`) | |
| "relatively exponentially small … near ph z = π … dominant after 3π/2" | `dlmf_2_11_ii_small` (`cos(ph z) < 0`: `\|z^{p−1}\|/\|e^{−z}/z\| → 0`), `dlmf_2_11_ii_dominant` (`cos(ph z) > 0`: `→ ∞`); "increasingly significant" between not formalized | `Filter.Tendsto.atTop_mul_neg` |
| §2.11(iii) "optimum truncation … `|p + n − 1| = |z|`" | Not formalized (heuristic); 2.11.8 is a choice of `n`, used as the hypothesis `|n + p − ρ| ≤ A` | |
| 2.11.9 | `dlmf_2_11_9` (`Section11Terminant.lean`) | |
| 2.11.10 | `dlmf_2_11_10` (exact for every `n`, `p` not a nonpositive integer), from `genExpInt_expansion` and `ascPochhammer_eval_eq_Gamma` | |
| 2.11.11 | `terminant q w = Γ(q)/(2π) · E_q(z)/z^{q−1}` (second form, the definition); first form `dlmf_2_11_11` (`ℜq > 0`, `\|ph z\| < π/2`, from `dlmf_2_11_5`) | |
| 2.11.12 | `dlmf_2_11_12` (`q = ρ + α`, `\|θ\| < π/2`) | |
| "rotate the integration path through an angle −θ … valid by analytic continuation when −π < θ < π" | `gamma_mul_eiP_rotated`, `terminant_rotated` (proved by Fubini from the ray representation `eiP_eq_ray`, not by continuation) | `MeasureTheory.integral_integral_swap`, `integral_comp_mul_left_Ioi` |
| 2.11.13 | `dlmf_2_11_13`: all orders, uniformly for `\|θ\| ≤ π − δ`, `\|α\| ≤ A`, with the prefactor `Γ(ρ)ρ^{−ρ}/(2π)` in place of `e^{−ρ}/(2πρ)^{1/2}` and coefficients `ahat` (`Section11TerminantAsymp.lean`; Laplace's method by moments: `gMom`, `gMom_rec`, `gMom_bound`, `mPoly`, binomial remainder `binomRem_bound`, `J_expansion`). DLMF's normalization DONE 2026-11-11: `dlmf_2_11_13_dlmf` (prefactor `terminantPrefDLMF` = `e^{−i(ρ+α)θ}/(1 + e^{−iθ}) · e^{−ρ−z}/(2πρ)^{1/2}`, coefficients `terminantA` = Cauchy product `∑_{k≤s} gₖ â_{2(s−k)}`, same uniformity; `terminantPref_eq` (`Γ(ρ)ρ^{−ρ}/(2π)` prefactor = DLMF's × `Γ*(ρ)`), `scaledGamma_real_bound` (5.11.3 on reals with constants), `norm_ahat_le` (uniform), `norm_cauchy_trunc_sub_le` (`Finset.sum_range_diag_flip`)) (`Section11TerminantStirling.lean`) | `integral_Ioi_of_hasDerivAt_of_tendsto`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` |
| 2.11.14 | `ahat_zero` (`a_0 = 1`), `ahat_one`, `dlmf_2_11_14` (`a_2 = â_2 + 1/12`, `1/12` the first Stirling coefficient); for DLMF's normalization `terminantA_zero_one` (`a₀ = 1`, `a₂` exactly as printed) | |
| "exponentially improved" | `dlmf_2_11_iii_exp_improved` (remainder of 2.11.10 is `O(ρ^{ℜp−1}e^{−ρ}\|e^{−z}\|)` uniformly in `\|ph z\| ≤ π − δ`; `gMom_zero_le_exp`: `Γ(ρ)ρ^{−ρ} ≤ e^{1−ρ}`) | |
| 2.11.15–2.11.18 | DONE 2026-12-20: `dlmf_2_11_15` (all orders, uniformly for `θ ∈ [−π + δ, 3π − δ]`, `\|α\| ≤ A`; approximant `stokesApprox`, Gaussian factor `stokesE = e^{iρ(π−θ)}e^{−ρ−z}`, error `O(\|E\| ρ^{−K−1/2})`; DLMF's `(−1)ⁿe^{−pπi}` is `e^{−πiq}`), `dlmf_2_11_17` (`h_{2s} = stokesH`, = `hFormula` off `π`), `dlmf_2_11_18` (`h₀`, via `terminantA_zero_one`), `tendsto_hFormula_pi` (the removable singularity of 2.11.17 at `θ = π`, where DLMF gives no value: `stokesH π` is the limit). Away from `π`: 2.11.13 + 7.12.1 (`stokesRem_left`, `stokesRem_right`, `Section11ErfcStokes`). Near `π` (Olver 1991a §3, made local): `w(τ) = (τ − 1)(2q(τ))^{1/2}`, `w²/2 = τ − ln τ − 1`, branch `w(τ₀) = −ic(θ)` at the pole `τ₀ = −e^{iθ}` (`stokesW_tau0`, `Section11ErfcW`); Olver's (3.10) `∫_ℝ e^{−ay²}/(y + ic) dy` from 7.7.2 (`integral_gauss_div_left/right`), the representation `F − i e^{−πiq} ½ erfc = P ∫ e^{−ρτ}τ^{ρ−1}G` (`stokes_repr`), Laplace by moments (`laplace_moments`, `Section11ErfcLocal`); `G` continued across the pole by difference quotients (`stokesGhat`), Taylor coefficients and remainder by Cauchy's formula on a fixed circle (`stokesGhat_taylor`), uniformity by compactness, far-field bound (`exists_stokesG_rem_bound`, `Section11ErfcTaylor`); Stirling, uniqueness of coefficients (`asymp_coeff_unique`, `stokes_coeff_eq`), `θ = π` by continuity (`stokesNear`) (`Section11ErfcUniform`) | `DifferentiableOn.circleIntegral_sub_inv_smul`, `circleIntegral.norm_integral_le_of_norm_le_const`, `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`, `IsCompact.exists_bound_of_continuousOn`, `integral_image_eq_integral_abs_deriv_smul`, `differentiableOn_dslope` |
| "For the sector −3π + δ ≤ ph z ≤ π − δ the conjugate result applies" | `dlmf_2_11_15_conj` (`F_q(ρe^{iθ})` = conjugate of the 2.11.15 approximant at `−θ`, `ᾱ`); `terminant_conj` (from `eiP_conj` of §8.11), `polarW_neg` | `Complex.Gamma_conj` |
| "Further details for this example are supplied in Olver (1991a, 1994b)" | Not formalized (references) | |
| §2.11(iv) two expansions in `π/2 < ph z < 3π/2` | `dlmf_2_11_iv_two_expansions` (2.11.6 and 2.11.7 both hold in closed subsectors; `E_p` entire in `w`, `differentiable_genExpInt`) (`Section11Stokes.lean`) | |
| 2.11.16 `c(θ)` | `stokesC = (π − θ)(c²/(θ − π)²)^{1/2}` (principal root), `stokesC_sq` (`c² = 2(1 + e^{iθ} + i(θ − π))`), `continuousOn_stokesC` (on `(−π, 3π)`), `tendsto_stokesC_div` (`c(θ) ∼ π − θ`), `stokesC_unique` (the only continuous branch with that behaviour) | `Complex.exp_bound`, `Complex.cpow_ofNat_inv_pow`, `intermediate_value_uIcc` |
| "`c(θ)` lies in the right half-plane" / "in the left half-plane" | `stokesC_re_pos` (all `−π < θ < π`; DLMF `0 ≤ θ ≤ π − δ`), `stokesC_re_neg` (all `π < θ < 3π`; DLMF `π + δ ≤ θ ≤ 3π − δ`) | |
| "of the same exponentially-small order of magnitude as the contribution from the other terms in (2.11.15)" | `dlmf_2_11_iv_same_order` (the Gaussian factor `\|exp(−(√(ρ/2) c(θ))²)\| = \|e^{−ρ−z}\|`), `norm_exp_neg_stokes_le` (`= e^{−ρ(1+cos θ)}`). DONE 2026-12-20 with 7.12.1: `dlmf_2_11_iv_erfc_small` (`\|θ\| ≤ π − δ`, DLMF `0 ≤ θ ≤ π − δ`: `erfc(√(ρ/2) c(θ)) = O(E/√ρ)`, the order of the `h_{2s}` terms) and `dlmf_2_11_iv_erfc_two` (`π + δ ≤ θ ≤ 3π − δ`: `erfc(√(ρ/2) c(θ)) − 2 = O(E/√ρ)`), both with `\|E\| ≤ e^{−ρ(1−cos δ)}` (`Section11ErfcStokes`). Not formalized: "changes very rapidly, but smoothly" (qualitative; Figure 2.11.1) | |
| Stokes lines | `stokes_line_max_dominance` (`\|e^{−z}\| ≤ e^{\|z\|}`, equality iff `ph z = π + 2πk`) | `Real.cos_eq_neg_one_iff` |
| accuracy on `θ = π` (averaging 2.11.6 and 2.11.7, the `h_{2s}` terms), Figure 2.11.1, higher-order Stokes phenomena | 2.11.15 on `θ = π` itself is part of `dlmf_2_11_15` (with `h_{2s}(π)` from `tendsto_hFormula_pi`); the "greatest accuracy" recipe, Figure 2.11.1 and higher-order Stokes phenomena not formalized (heuristic, figure, references) | |
| §2.11(v) "expansions in terms of the F-functions … called terminants" (prose, Dingle) | Not formalized (no mathematical content) | |
| 2.11.19 | `odeRem λ μ a W n w` (`R_n(z) = w(z) − e^{λz}z^μ ∑_{s<n} aₛ/z^s` on the Riemann surface, `z = e^w`, `z^μ = e^{μw}`) (`Section11Resurgence.lean`); "optimum `n ≈ \|z\|`" is the hypothesis `\|n − \|z\|\| ≤ B` | |
| 2.11.20, 2.11.21 | Definitions of `R^{(1)}_{m,n}`, `R^{(2)}_{m,n}`: `reexpRem₁`, `reexpRem₂` (prefactors `reexpPref₁`, `reexpPref₂`; `(−1)^{n−1}` written `(−1)^{n+1}`; `F_p(ze^{−πi})` = `terminant p (w − πi)`), `dlmf_2_11_20`, `dlmf_2_11_21` | |
| 2.11.22, 2.11.23 (general rank-one equation) | `RankOneData.dlmf_2_11_22_23` (`λ₂ − λ₁ = 1`; `Section11ReexpGeneral.lean`): for the solutions and Stokes multipliers of `RankOneData.dlmf_2_7_14_17`, `\|n − \|z\|\| ≤ B`, `m` fixed, uniformly in `ph z`: `R^{(1)}_{m,n} = O(e^{−\|z\|−z}z^{−m})` for `\|ph z\| ≤ π` and `O(z^{−m})` for `π ≤ \|ph z\| ≤ 5π/2 − δ`; `R^{(2)}_{m,n} = O(e^{−\|z\|+z}z^{−m})` for `0 ≤ ph z ≤ 2π` and `O(z^{−m})` for `−3π/2 + δ ≤ ph z ≤ 0`, `2π ≤ ph z ≤ 7π/2 − δ`. Proof (Olde Daalhuis–Olver 1994, Theorem 2.2, reorganized): the representation (3.9) by Cauchy's formula on a half-strip of `ζ = ln z` (`halfstrip_cauchy`, `stripRem_repr`); terminant integral `integral_gexp_div`; Lemma 6.1 as `pole_sub_bound`; abstract bound `reexp_bound` for `\|ph z\| < π` with continuity to the Stokes lines (their §6 contour rotation not needed); beyond the Stokes lines by the connection formulas `reexpRem₁_conn`/`reexpRem₂_conn` with `m` terms of the other solution's expansion (their §7 detour through Theorem 2.1 not needed) | `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, `differentiableOn_dslope`, `integral_comp_exp`, `integral_comp_mul_left_Ioi`, `Convex.norm_image_sub_le_of_norm_deriv_le`, `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `ContinuousWithinAt.closure_le` |
| 2.11.20–2.11.23, example `w″ + (1 + p/z)w′ = 0` | `incGammaFc`; `incGamma_charRoots` (`λ₁ = −1`, `λ₂ = 0`), `incGamma_mu` (`μ₁ = −p`, `μ₂ = 0`), `incGamma_coeff₁` (`a_{s,1} = (−1)^s(p)_s`), `incGamma_coeff₂` (`a_{s,2} = δ_{s0}`), `incGamma_isODESolution` (`w₁ = Γ(1−p, z)`), `incGamma_dlmf_2_7_14` (sector 2.7.15), `incGamma_dlmf_2_7_17` (`C₁ = 2πie^{−πip}/Γ(p)`, `C₂ = 0`), `incGamma_odeRem` (`R^{(1)}_n = (−1)^n(2π/Γ(p))F_{n+p}`), `incGamma_reexpRem₁` (`R^{(1)}_{m,n} = 0` for `m ≥ 1`: checks the constants of 2.11.20), `incGamma_dlmf_2_11_22` (both cases; second for `π ≤ \|ph z\| ≤ 3π`), `incGamma_dlmf_2_11_23` | |
| "the re-expansions are resurgent", hyperasymptotics, Borel transform, references | Not formalized (prose / references) | |
| §2.11(vi) "the transformations in §3.9 … can also be very effective when applied to divergent asymptotic series" | Not formalized (no mathematical content) | |
| 2.11.24 | `expIntE1` (6.2.1, real `x > 0`); `dlmf_2_11_24` (remainder after `n` terms has sign `(−1)^n` and modulus `≤ n!/x^{n+1}`), from the exact `expIntE1_expansion` (`expIntJ`, integration by parts `expIntJ_succ`) (`Section11Euler.lean`) | `integral_Ioi_of_hasDerivAt_of_tendsto`, `integral_exp_neg_Ioi` |
| 2.11.25 | `dlmf_2_11_25_decimals` (the eleven terms at `x = 5` to 5D, `AzRat.toSci`, kernel); `dlmf_2_11_vi_smallest` (5th and 6th terms smallest); `dlmf_2_11_vi_trunc5` (truncation after 5 terms `= 0.17408`) | |
| 2.11.26 | `dlmf_2_11_26` (`0.17042 21463 ≤ e⁵E₁(5) ≤ 0.17042 21770`, AzBigExpFloat: `E₁(5) = E₁(20) + ln 4 + ∑_{k=1}^{80} (−1)^k(20^k − 5^k)/(k·k!) + E`, `integral_exp_neg_div_approx` via the Taylor bound `abs_exp_neg_sub_taylor_le`, `ln2Bracket`, `Encl.exp`, exact `ℚ` sum in the kernel; `e1Scaled_decimals`) | `integral_inv_of_pos`, `integral_pow`, `monotoneOn_of_deriv_nonneg` |
| 2.11.27 | `dlmf_2_11_27_decimals` (kernel), `dlmf_2_11_27` (exact) | |
| 2.11.28 | `dlmf_2_11_28_decimals` (rounded to 5D, ties to even: `−0.000385 → −0.00038`), `dlmf_2_11_28` (exact products; rounded sum `0.00363`, unrounded `0.00362 21875`); "yields 0.17045, which is much closer": `dlmf_2_11_vi_euler_estimate` | |
| "equivalent to re-expanding the remainder … in powers of `1/(x+5)`", second application, Aitken / Wynn, Weniger survey | Not formalized (description / references) | |
| 2.11.29 | DEFERRED: the expansion of `W_{κ,μ}(z)` (§13.19) needs the Whittaker functions of Chapter 13. Plan: define `W_{κ,μ}` (13.14.3 via Kummer `U`), prove 13.19.3 | |
| 2.11.30 | `whitA` (`Section11Levin.lean`); `whitA_example` (`a_n = e^{−1/2} r_n`, `whitR` exact rationals at `z = 1`, `κ = 2.3`, `μ = 0.5`) | |
| Table 2.11.1 | `dlmf_table_2_11_1_a`, `dlmf_table_2_11_1_s`, `dlmf_table_2_11_1_d` (all 33 entries to 8D, both ends of 64-bit AzBigExpFloat enclosures `halfEncl`, sound by `isEncl_halfEncl`); "optimum truncation … at `s₄`": `dlmf_2_11_vi_smallest_a` | |
| 2.11.31 | DEFERRED: the value of `W_{2.3,0.5}(1.0)` needs the Whittaker function (plan: AzBigExpFloat evaluation from a convergent representation once Chapter 13 exists). The claims comparing with the quoted value are proved: `dlmf_2_11_vi_s4` ("correct to almost 3D": error in `(0.0029, 0.003)`), `dlmf_2_11_vi_d10` (8D), `dlmf_2_11_vi_d20` (13D; `d₂₀ = −0.83299 50268 27501 4`, `levin_d20_decimals`) | |
| 2.11.32 | `levinD` (over any field; `levinW` weights `(−1)^j C(n,j)(j+1)^{n−1}`, `zpow`), `levinD_const_mul` (homogeneity), `levinD_cast` | |
| "extrapolated values may converge to an accurate value on one side of a Stokes line …" | Not formalized (cautionary remark) | |

## Chapter 3: Numerical Methods

### §3.1 Arithmetics and Error Measures (`Azurite/Texts/DLMF/Chapter3/Section1*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| §3.1(i) binary/hexadecimal systems, historical remarks | Not formalized (no mathematical content) | |
| 3.1.1, 3.1.2 | `machineNum` (`ℝ_fl` with `p` bits, `E_min ≤ E ≤ E_max`, the bit sum of 3.1.2); `mem_machineNum_iff` (`±M 2^E/2^{p−1}`, `2^{p−1} ≤ M < 2^p`, via `binDigit`/`bitsVal`); `machine_abs_bounds` (`2^E ≤ \|x\| < 2^{E+1}`) (`Section1.lean`) | `Nat.mod_pow_succ`, `Finset.sum_range_reflect` |
| format width `N` | `BinaryFormat` (sign, `p − 1` fraction bits, `N − p` exponent bits) | |
| `ε_M`, machine precision | `machineEps` (`2^{1−p}`), `machineEps_isLeast` (`1 + ε_M` least machine number `> 1`), `machineEps_half` (`½ε_M = 2^{−p}`) | |
| 3.1.3 | `dlmf_3_1_3`, `machineNmin_mem` (both bounds attained); underflow/overflow are the definitions `\|x\| < N_min`, `\|x\| > N_max` (not separately formalized) | |
| IEEE 754-2019 formats, Figure 3.1.1 | `binary32`, `binary64`, `binary128`, `dlmf_figure_3_1_1` (8/11/15 exponent bits, `E_max = 2^{N−p−1} − 1`, `E_min = 1 − E_max`) | |
| machine precisions `0.596 × 10^{−7}`, `0.111 × 10^{−15}`, `0.963 × 10^{−34}` | `dlmf_3_1_ii_precision_decimals` (`AzRat.toSci`, kernel), `dlmf_3_1_ii_precisions` | |
| 3.1.4, 3.1.5 | `roundChop` (`x₋`), `roundChopUp` (`x₊`), `roundChop_bounds`, `roundChop_mem` (machine numbers when `N_min ≤ x ≤ N_max`, `x₊` when `x < N_max`); `roundFloor_eq_roundChop` (Azurite's `round (precisionSet 2 p) .Floor` is chopping), `roundNearest_spec` (`.Nearest` gives the nearer of `x₋`, `x₊`; ties to even), `roundNearest_neg` | `Int.log`, `Int.zpow_log_le_self` |
| "maximum relative error `ε_M`" (chopping) | `roundChop_rel_err` (`< ε_M/(1+ε_M)`), `roundChop_rel_err_lt` (`< ε_M`), `roundChop_rel_err_sharp` (supremum `ε_M/(1+ε_M)`, not attained); see errata | |
| "maximum relative error equal to the machine precision `2^{−p}`" (nearest) | `roundNearest_rel_err` (`≤ 2^{−p}/(1+2^{−p})`), `roundNearest_rel_err_attained` (at `1 + 2^{−p}`); see errata | |
| 3.1.6 | `intervalOp`; `intervalOp_add`, `intervalOp_sub`, `intervalOp_mul` (`min4`/`max4`), `intervalOp_div` (`image_inv_Icc`), `intervalOp_div_unbounded` ("only if the divisor interval does not contain zero"), `encl_intervalOp_add_sub` (rounded end points: `AzBigExpFloat.Encl`) (`Section1Interval.lean`) | `Set.image_uncurry_prod`, `IsPreconnected.Icc_subset` |
| §3.1(iii) exact rational arithmetic | Realized by `AzRat` (lowest terms over `AzNat`, `AzRat.toSci`); nothing further to formalize | |
| 3.1.7 | `genLog`, `existsUnique_level` (with `ln_k x ≥ 1` for `k < ℓ`), `levelIndex`, `levelIndexInv_levelIndex` (`Section1LevelIndex.lean`); generalized precision is undefined in the text (not formalized) | `Real.log_le_sub_one_of_pos` |
| 3.1.8–3.1.11 | `absErr`, `relErr`, `relPrec`, `mollErr`; `dlmf_3_1_9`, `mollErr_eq`, `relPrec_ofReal`, `relPrec_symm`, `relErr_relPrec` | |
| references (Goldberg, Overton, Moore, IEEE 1788, Olver 1983, …) | Not formalized | |

### §3.2(i) Gaussian Elimination (`Azurite/Texts/DLMF/Chapter3/Section2*.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.2.1, 3.2.2 | The system `Ax = b` for `A : AzMatrix K n n` (any field); the augmented matrix is not formed (the right side is carried by forward elimination) | |
| 3.2.3 | `luU` = `AzMatrix.gaussSteps M n` (BPR Algorithm 8.15 without pivoting), `luU_upper` (`Section2.lean`) | |
| 3.2.4 | `luL` (unit lower triangular), multipliers `luMult` (`ℓ_{ik} = g^{(k)}_{ik}/g^{(k)}_{kk}`) | |
| 3.2.5 | `dlmf_3_2_5` (`A = LU` when `u_{11}, …, u_{n−1,n−1} ≠ 0`), via `gaussSteps_succ_row` and `gaussSteps_invariant` | |
| forward elimination, back substitution | `forwardSubst`/`forwardSubst_spec` (`Ly = b`), `backSubst`/`backSubst_spec` (`Ux = y`), `gauss_solve` (`Ax = b`), `mulVec_mul` | |
| 3.2.6 and the Example | `gaussExampleA`, `dlmf_3_2_6` (`L`, `U`, `LU = A`, kernel), `dlmf_3_2_i_example_solve` (`y = [1, −1, 3]ᵀ`, `x = [1/6, 1/6, 1/6]ᵀ`) | |
| "unduly large multipliers … unstable" | Not formalized (stability heuristic) | |
| partial pivoting, "`\|ℓ_{jk}\| ≤ 1` in all cases" | `pivotRow`, `ppSwap`, `ppElim`, `ppRun`, `gaussPP`, `ppL`, `ppU`, `ppPA`; `gaussPP_factorization` (`PA = LU` for every square matrix), `ppRun_invariant`, `ppR_swap`, `ppR_elim`; `ppRun_mult_le_one`, `ppL_le_one` (`Section2Pivot.lean`) | |
| iterative refinement | `iterative_refinement_lu` (residual `r = b − Ax`, correction from the existing `L`, `U` by forward elimination and back substitution, `x + δx` solves `Ax = b`), `iterative_refinement` (the identity `A(x + δx) = b`); the effect of rounding errors is not formalized | `Matrix.mulVec_add`, `dotProduct_add` |

### §3.2(ii) Gaussian Elimination for a Tridiagonal Matrix (`Azurite/Texts/DLMF/Chapter3/Section2Tridiag.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.2.7 | `tridiag`, `triEntry` (sequences indexed from `1`) | |
| "Assume that `A` can be factored as in (3.2.5), but without partial pivoting" | `gaussSteps_tridiag` (the general elimination keeps the closed form `triG` at every step, no pivot hypothesis); `tridiag_LU` (`A = LU` for `d₁, …, d_{n−1} ≠ 0`) | |
| 3.2.8 | `dlmf_3_2_8` (`luL` unit lower bidiagonal with `ℓ_j`) | |
| 3.2.9 | `dlmf_3_2_9` (`luU` upper bidiagonal, `d_j`, `u_j = c_j`) | |
| 3.2.10 | `triD`, `triL`, `dlmf_3_2_10` | |
| 3.2.11 | `triY`, `dlmf_3_2_11` | |
| 3.2.12 | `triX`, `dlmf_3_2_12`; `tridiag_solve` (`Ax = f` for `d₁, …, d_n ≠ 0`), `sum_lower_bidiag`, `sum_upper_bidiag` | `Finset.sum_eq_add`, `Finset.sum_eq_single` |

### §3.2(iii) Condition of Linear Systems (`Azurite/Texts/DLMF/Chapter3/Section2Cond.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.2.13 | `dlmf_3_2_13` (`p = 1, 2, …`), `dlmf_3_2_13_inf`, `dlmf_3_2_13_euclidean` (vector norms are Mathlib's `ℓ^p` norms on `WithLp p (Fin n → 𝕜)`) | `PiLp.norm_eq_sum`, `PiLp.norm_eq_ciSup`, `EuclideanSpace.norm_eq` |
| 3.2.14 | `matNorm` (the supremum of the ratios, literally), `matNorm_eq` (= operator norm of `lpCLM`), `matNorm_mulVec_le`, `matNorm_mul_le`, `matNorm_one`. The "max" (attainment) is not separately proved | `Matrix.toLpLin`, `ContinuousLinearMap.opNorm_le_bound` |
| 3.2.15 | `dlmf_3_2_15_one` (largest column sum), `dlmf_3_2_15_inf` (largest row sum, sign vector), `dlmf_3_2_15_two` (`√ρ(AAᴴ)`), `dlmf_3_2_15_two_real` (`√ρ(AAᵀ)`); `eigRadius`, `mem_spectrum_iff_eigen` | `Matrix.l2_opNorm_conjTranspose_mul_self`, `ContinuousLinearMap.spectralRadius_eq_nnnorm`, `Matrix.toEuclideanCLM` |
| 3.2.16 | `condNum`; "`κ(A) ≥ 1`": `one_le_condNum` | |
| 3.2.17 | `dlmf_3_2_17` | `Matrix.nonsing_inv_mul` |
| "the larger the value `κ(A)`, the more ill-conditioned the system" | Not formalized (interpretation of 3.2.17) | |

### §3.2(iv) Eigenvalues and Eigenvectors, §3.2(v) Condition of Eigenvalues (`Azurite/Texts/DLMF/Chapter3/Section2Eigen.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.2.18 | `IsRightEigen`, `IsLeftEigen`, `isLeftEigen_iff` (`yᵀA = λyᵀ ↔ Aᵀy = λy`), `IsEigenvalue`; normalized eigenvectors `IsRightEigen.normalize` | `Matrix.mulVec_transpose` |
| 3.2.19 | `dlmf_3_2_19` (`p_n(λ) = det[λI − A]`), `charpoly_isRoot_iff` (zeros = eigenvalues), `isEigenvalue_transpose` | `Matrix.eval_charpoly`, `Matrix.exists_mulVec_eq_zero_iff`, `Matrix.charpoly_transpose` |
| multiplicity, nondefective, "`m` linearly independent eigenvectors" | `IsNondefective`, `charpoly_eq_prod_of_nondefective`, `dlmf_3_2_iv_multiplicity` | `Matrix.charpoly_units_conj`, `Matrix.charpoly_diagonal`, `Polynomial.roots_multiset_prod_X_sub_C`, `Matrix.linearIndependent_cols_iff_isUnit` |
| 3.2.20 | `eigCond`; `eigvec_eq_smul_of_simple`, `dotProduct_ne_zero_of_simple` (`yᵀx ≠ 0`), `one_le_eigCond` ("`κ(λ) ≥ 1`"), `abs_dotProduct_eq_abs_cos` ("`\|yᵀx\| = \|cos θ\|`"), `eigCond_eq_one_of_symm` (symmetric `A`: `κ(λ) = 1`) | `basisOfLinearIndependentOfCardEqFinrank`, `InnerProductGeometry.cos_angle_mul_norm_mul_norm`, `Real.sum_mul_le_sqrt_mul_sqrt` |
| "the calculation of its eigenvalues is a well-conditioned problem" | Not formalized (interpretation) | |

### §3.2(vi) Lanczos Tridiagonalization of a Symmetric Matrix (`Azurite/Texts/DLMF/Chapter3/Section2Lanczos.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.2.21 | `lzStep`, `lzState`, `lzV`, `lzα`, `lzβ` with `S = I`, `L = I`; `lzV_one`, `lzα_one`, `lzβ_one`; "`v_jᵀv_k = δ_{j,k}`": `dlmf_3_2_21_orthonormal` (no-breakdown hypothesis, see errata), via `lanczos_orthonormal_aux` | `Matrix.dotProduct_mulVec` |
| 3.2.22 | `lanczosB`, `lanczosV`, `lz_entry` (`v_aᵀAv_b = B_{ab}`), `lanczosV_spec` (`VᵀV = I`, `VᵀAV = B`), `dlmf_3_2_22` (same characteristic polynomial and eigenvalues) | `Matrix.charpoly_units_conj`, `Matrix.inv_eq_left_inv` |
| 3.2.23 | `lanczosP`, `dlmf_3_2_23` (`p₀ = 1`, `p₁ = λ − α₁`, the recurrence), `det_tridiag` (tridiagonal determinant recurrence), `charmatrix_lanczosB` | `Matrix.det_succ_row`, `Matrix.det_succ_column`, `Matrix.det_unique` |
| 3.2.24 (`S`-orthogonality, `S = LᵀL`) | `dlmf_3_2_24` (the recursion), `lanczosS_orthonormal`, `dlmf_3_2_24_orthonormal` (`v_jᵀSv_k = δ_{j,k}`) | `Matrix.transpose_nonsing_inv`, `Matrix.mul_nonsing_inv` |
| relation to Gauss quadrature (§3.5(v)), numerical remarks | Not formalized (§3.5 not yet available; references) | |

### §3.3(i) Lagrange Interpolation (`Azurite/Texts/DLMF/Chapter3/Section3.lean`, `Section3Contour.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "the unique polynomial `P_n(z)` of degree not exceeding `n` such that `P_n(z_k) = f_k`" | `lagrange_unique` | `Lagrange.eval_interpolate_at_node`, `Lagrange.degree_interpolate_lt`, `Lagrange.eq_interpolate_of_eval_eq` |
| 3.3.1 | `dlmf_3_3_1`, `dlmf_3_3_1_nodal`, `dlmf_3_3_1_barycentric` (`z` not a node in the last two) | `Lagrange.eval_interpolate_not_at_node`, `Lagrange.eval_interpolate_not_at_node'` |
| 3.3.2 | `dlmf_3_3_2`, `dlmf_3_3_2_delta` | `Lagrange.eval_basis_self`, `Lagrange.eval_basis_of_ne` |
| 3.3.3 | `dlmf_3_3_3` | `Lagrange.eval_nodal` |
| 3.3.3_1 | `dlmf_3_3_3_1` | `Lagrange.nodalWeight_eq_eval_derivative_nodal` |
| 3.3.3_2 | `dlmf_3_3_3_2` | `Lagrange.sum_basis`, `Lagrange.interpolate_one` |
| "most efficient representation" (Berrut–Trefethen) | Not formalized (complexity remark) | |
| 3.3.4 | `lagrangeRem` (definition of `R_n`) | |
| 3.3.5 | `dlmf_3_3_5` (`f` `n + 1` times differentiable on an open set containing `I`; continuity of `f^{(n+1)}` not needed); generalized Rolle `exists_iteratedDeriv_eq_zero` | `exists_deriv_eq_zero`, `Finset.orderEmbOfFin`, `Polynomial.coeff_iterate_derivative` |
| 3.3.6 | `dlmf_3_3_6` (Jordan contour, `f` continuous on the closed region and analytic inside; all nodes `z₀, …, z_n` enclosed, see errata); `nodal_partialFraction`, `ClosedPiecewiseC1.contourIntegral_finsetSum` | `Polynomial.mul_divByMonic_eq_iff_isRoot` |

### §3.3(ii) Lagrange Interpolation with Equally-Spaced Nodes, through Linear Interpolation (`Azurite/Texts/DLMF/Chapter3/Section3Equal.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.3.7 | `dlmf_3_3_7` (DLMF's `A_k^n`, `t` not a node), `dlmf_3_3_7'` (cancelled `A_k^n`, every real `t`); `R_{n,t}` = `lagrangeRem (eqNode x₀ h n) f (x₀ + th)`; nodes `eqNode`, `eqNode_injective` | |
| 3.3.8 | `eqN0`, `eqN1`; `eqN0_eq` (`n₀ = −⌊n/2⌋`), `eqN1_eq` (`n₁ = n₀ + n`) | |
| 3.3.9 | `eqSigma`, `eqSigma_eq` (`σ = n mod 2`) | |
| 3.3.10 | `lagCoeff`; `lagCoeff'` (factor `t − k` cancelled), `lagCoeff_eq`; `eqNode_basis_eval` (`A_k^n(t) = ℓ_k(x₀ + th)`), `prod_fin_erase_sub`. At an integer `t = k` with `n₀ < t < n₁` the formula is `0/0` and is read with `t − k` cancelled | `Lagrange.basis`, `Finset.mul_prod_erase` |
| 3.3.11 | `dlmf_3_3_11` (every real `t`; `ξ` in the smallest interval containing `x₀ + th` and the nodes), `eqNode_nodal_eval` | |
| 3.3.12 | `eqBoundCoeff` (max as `sSup` over a `t`-set) | |
| 3.3.13 | `dlmf_3_3_13` (bounded `t`-set) | `IsCompact.bddAbove_image`, `le_csSup` |
| 3.3.14 | `dlmf_3_3_14` (every real `t`), `lagCoeff'_one` | |
| 3.3.15 | `dlmf_3_3_15` (`c₁ = 1/8` on `(0, 1)`, maximum attained at `t = ½`), `dlmf_3_3_15_bound` (`\|R_{1,t}\| ≤ h²\|f''(ξ)\|/8`, `ξ ∈ [x₀, x₀ + h]`) | `IsGreatest.csSup_eq` |

### §3.3(ii) Three-Point and Four-Point Formulas (`Azurite/Texts/DLMF/Chapter3/Section3Points.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.3.13 for `t ∈ (n₀, n₁)` | `dlmf_3_3_13_Ioo` (`ξ ∈ [x_{n₀}, x_{n₁}]`) | |
| 3.3.16 | `dlmf_3_3_16` (sum form and written-out form; every real `t`, DLMF: `\|t\| < 1`) | |
| 3.3.17 | `dlmf_3_3_17` | |
| 3.3.18 | `dlmf_3_3_18` (`c₂ = 1/(9√3)` on `(−1, 1)`, attained at `t = 1/√3`), `dlmf_3_3_18_decimal` (`0.0641 ≤ c₂ < 0.0642`), `dlmf_3_3_18_bound` | `Real.lt_sqrt`, `Real.sqrt_lt'`, `abs_le_of_sq_le_sq'` |
| 3.3.19 | `dlmf_3_3_19` (sum form and written-out form; every real `t`, DLMF: `−1 < t < 2`) | |
| 3.3.20 | `dlmf_3_3_20` | |
| 3.3.21 | `dlmf_3_3_21_inner` (`3/128` on `(0, 1)`, attained at `t = ½`), `dlmf_3_3_21_outer` (`1/24` on `(−1, 0) ∪ (1, 2)`, attained at `t = (1 − √5)/2`), `dlmf_3_3_21_decimal`, `dlmf_3_3_21_bound_inner`, `dlmf_3_3_21_bound_outer` | `IsGreatest.csSup_eq` |

### §3.3(ii) Five-Point and Six-Point Formulas (`Azurite/Texts/DLMF/Chapter3/Section3PointsFiveSix.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.3.12 bounds | `eqBoundCoeff_bounds` (witness + uniform bound), `eqRem_le_of_coeff_le` | `le_csSup_of_le`, `csSup_le` |
| 3.3.22 | `dlmf_3_3_22` (sum form and written-out form; every real `t`, DLMF: `\|t\| < 2`) | |
| 3.3.23 | `dlmf_3_3_23` | |
| 3.3.24 | `dlmf_3_3_24_inner` (`0.0118 ≤ c₄ < 0.0119` on `(−1, 1)`), `dlmf_3_3_24_outer` (`0.0302 ≤ c₄ < 0.0303` on `(−2, −1) ∪ (1, 2)`); certificates `quintic_le_inner`, `quintic_le_outer`; `dlmf_3_3_24_bound_inner`, `dlmf_3_3_24_bound_outer` (with the upper decimals) | |
| 3.3.25 | `dlmf_3_3_25` (sum form and written-out form; every real `t`, DLMF: `−2 < t < 3`) | |
| 3.3.26 | `dlmf_3_3_26` | |
| 3.3.27 | `dlmf_3_3_27_inner` (`c₅ = 5/1024` exactly on `(0, 1)`), `dlmf_3_3_27_inner_decimal` (`0.00488…`), `dlmf_3_3_27_mid` (`0.00701 ≤ c₅ < 0.00702` on `(−1, 0) ∪ (1, 2)`), `dlmf_3_3_27_outer` (`0.0234 ≤ c₅ < 0.0235` on `(−2, −1) ∪ (2, 3)`); certificates `cubic_le_inner`, `cubic_le_mid`, `cubic_le_outer`; remainder bounds `dlmf_3_3_27_bound_inner`, `_mid`, `_outer` | |

### §3.3(ii) Seven-Point and Eight-Point Formulas (`Azurite/Texts/DLMF/Chapter3/Section3PointsSevenEight.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.3.28 | `dlmf_3_3_28` (sum form and written-out form; every real `t`, DLMF: `\|t\| < 3`) | |
| 3.3.29 | `dlmf_3_3_29` | |
| 3.3.30 | `dlmf_3_3_30_inner` (`0.00245 ≤ c₆ < 0.00246`), `dlmf_3_3_30_mid` (`0.00459 ≤ c₆ < 0.00460`), `dlmf_3_3_30_outer` (`0.0190 ≤ c₆ < 0.0191`); certificates `septic_le_inner`, `septic_le_mid`, `septic_le_outer`; `dlmf_3_3_30_bound` (all three `t`-sets) | |
| 3.3.31 | `dlmf_3_3_31` (sum form and written-out form; every real `t`, DLMF: `−3 < t < 4`) | |
| 3.3.32 | `dlmf_3_3_32` | |
| 3.3.33 | `dlmf_3_3_33_inner` (`c₇ = 35/32768` exactly), `dlmf_3_3_33_inner_decimal` (`0.00106…`), `dlmf_3_3_33_mid` (`0.00139 ≤ c₇ < 0.00140`), `dlmf_3_3_33_third` (`0.00321 ≤ c₇ < 0.00322`), `dlmf_3_3_33_outer` (`0.0158 ≤ c₇ < 0.0159`); certificates `quartic_le_inner`, `quartic_le_mid`, `quartic_le_third`, `quartic_le_outer`; `dlmf_3_3_33_bound` (all four `t`-sets) | |

### §3.3(iii) Divided Differences (`Azurite/Texts/DLMF/Chapter3/Section3Divided.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.3.34 | `divDiff` (the recursion), `divDiff_succ_seq` (general step for a sequence), `dlmf_3_3_34` (the three displayed cases) | |
| "the divided difference of order `n`" = leading coefficient of `P_n` | `divDiff_eq_coeff`, `interpolate_neville`, `coeff_interpolate`, `coeff_basis_eq_nodalWeight` | `Lagrange.basis_eq_prod_sub_inv_mul_nodal_div`, `Lagrange.nodal_erase_eq_nodal_div`, `Polynomial.coeff_X_sub_C_mul` |
| 3.3.35 | `dlmf_3_3_35` (distinct nodes) | `Lagrange.nodalWeight` |
| 3.3.36 | `dlmf_3_3_36` (`f` `n` times differentiable on an open set containing the smallest interval containing the nodes; `ξ` in that interval), `iterate_derivative_of_natDegree_le` | `Polynomial.coeff_iterate_derivative` |
| 3.3.37 | `dlmf_3_3_37` (Jordan contour, `f` continuous on the closed region and analytic inside; vacuous "for `z ∈ D`", see errata) | |

### §3.3(iv) Newton's Interpolation Formula (`Azurite/Texts/DLMF/Chapter3/Section3Newton.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.3.38 | `newton_interpolate` (`P_n` in Newton form), `dlmf_3_3_38` (with `R_n` of §3.3(i)); nodes a sequence distinct on `{0, …, n}` | `Polynomial.natDegree_le_iff_coeff_eq_zero`, `Fin.prod_univ_eq_prod_range` |
| "easy updating" | `newton_update` | |
| "robustness with respect to confluence" | Not formalized (qualitative remark) | |
| `[z₀, z₀, …, z₀] f = f^{(k)}(z₀)/k!` (limiting form) | `divDiff_confluent` (real nodes: ε–δ limit as `k + 1` distinct points tend to `z₀`; `f` `k` times differentiable near `z₀`, `f^{(k)}` continuous at `z₀`). Complex nodes (analytic `f`) deferred: needs the limit under the 3.3.37 contour integral | `Metric.isOpen_iff`, `Metric.continuousAt_iff` |

### §3.3(v) Inverse Interpolation (`Azurite/Texts/DLMF/Chapter3/Section3Inverse.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "interchange the roles of the points `z_k` and the function values `f_k`" | `inverse_interpolation` (general `n`), `divDiff_congr` | |
| "solving a nonlinear scalar equation `f(z) = 0`" | `inverse_interpolation_zero` (error of `x(0)` via 3.3.5 for the inverse function) | |
| "combine the methods of §3.8 with direct interpolation and §3.4" | Not formalized (pointer; §3.4, §3.8 not yet available) | |
| 3.3.39 | `dlmf_3_3_39` | |
| Example: `a₁ = −2.33810 7410…`, `f_k = Ai(x_k)` | `dlmf_3_3_v_data` (the three `f_k` to ten decimals), `airyZeroA_one_bounds` (`−2.3381074110 < a₁ < −2.3381074100`: sign change of `Ai` + `θ(l) < 2π` from `θ′ = −1/(πM²)`, `M` increasing, `Bi(l) < −0.44`), `dlmf_3_3_v_correct_digits_a1` (`Section3InverseAiry.lean`; enclosures `aiQ`/`biQ` of `Chapter9/SeriesValues.lean`: exact series partial sums + tail bound + 96-bit `c₁`, `c₂`, rational interval arithmetic `QI`, `decide +kernel`) | `intermediate_value_Ioo`, `exists_hasDerivAt_eq_slope` |
| 3.3.40 | `dlmf_3_3_40_zero` (`x = −2.33823 2462` from the printed polynomial); `dlmf_3_3_40_coeffs` (`[f₀, f₁] x = 1.44011 1973`, `[f₀, f₁, f₂] x = 0.08865 85832` as divided differences of the exact `Ai` data; the 10-digit rounded values would give `…3659`, `…5910`) | |
| second inverse step (`[f₀, …, f₃] x = 1.12388 6190`, `x = −2.33810 7409`) | `dlmf_3_3_v_second_step`; correct-digit count `dlmf_3_3_v_correct_digits_a1` | |
| 3.3.41 | `airyNewton2`, `dlmf_3_3_41` (corrected first factor `x + 2.2`, see errata) | |
| 3.3.42 | `dlmf_3_3_42` (`HasDerivAt`; exact constant `0.55906 902575`) | `HasDerivAt.mul`, `HasDerivAt.const_mul` |
| Newton's rule from `−2.5`, `x₃ = −2.33934 0514` | `dlmf_3_3_v_newton_x3` | |
| `[x₀, …, x₃] f = −0.26608 28233`, `x = −2.33810 7373` | `airyNewton3`, `airyNewton3_hasDerivAt`, `dlmf_3_3_v_newton_final` (from the printed divided difference; sign erratum); `dlmf_3_3_v_newton_dd`: certified `[x₀, x₁] f = 0.69439 04495`, `[x₀, x₁, x₂] f = −0.03007 14274` (printed `…275`), `[x₀, …, x₃] f = −0.26608 27969` (printed `…8233`; see errata) | |
| "4 / 9 / 8 correct digits" | `dlmf_3_3_v_correct_digits` (given `−2.33810 7411 < a₁ ≤ −2.33810 7410`) | |

### §3.3(vi) Other Interpolation Methods (`Azurite/Texts/DLMF/Chapter3/Section3Cardinal.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| Hermite, trigonometric, spline, rational, Chebyshev-point and bivariate interpolation; convergence properties | Not formalized (references only) | |
| 3.3.43 | `cardinalFn` (`tsum`), `cardinal_node` (interpolation at `kh`), `cardinal_summable` (absolute convergence under `∑ \|f(kh)\|/(1 + \|k\|) < ∞`); erratum: `cardinalCounter`, `cardinalCounter_term`, `cardinal_not_summable`, `cardinal_partial_sums_atBot` (bounded `f` with divergent series) | `tsum_eq_single`, `Summable.of_norm_bounded`, `Real.not_summable_one_div_natCast`, `Real.tendsto_sum_range_one_div_nat_succ_atTop` |
| 3.3.44 | `sincS` (removable singularity filled with `1`), `dlmf_3_3_44`, `sincS_node`, `abs_sincS_le` | `Real.sinc`, `Real.abs_sinc_le_one`, `Real.sin_int_mul_pi` |
| "For theory and applications see Stenger (1993, Chapter 3)" | Not formalized (reference) | |

## Section 3.4

### §3.4(i) Equally-Spaced Nodes, through 3.4.4 (`Azurite/Texts/DLMF/Chapter3/Section4.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.4.1 | `dlmf_3_4_1` (every real `t`; DLMF: `n₀ < t < n₁`) | `Polynomial.hasDerivAt`, `HasDerivAt.fun_sum`, `HasDerivAt.unique` |
| 3.4.2 | `lagCoeffD` (derivative of the cancelled `A_k^n`), `differentiable_lagCoeff'`, `dlmf_3_4_2` (= derivative of DLMF's `A_k^n` off `t = k`) | `Filter.EventuallyEq.deriv_eq` |
| 3.4.3 | `dlmf_3_4_3` (corrected: second term `h^{n+2}/(n+2)!`), general nodes `hasDerivAt_lagrangeRem_mean`, `remG`, `lagrangeRem_eq_nodal_mul_remG`, `remG_slope`, `eq_C_mul_nodal`, `divDiff_mem_image`, `eqNode_nodal_deriv`; erratum `dlmf_3_4_3_erratum` | `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`, `hasDerivAt_iff_tendsto_slope`, `Lagrange.eval_nodal_derivative_eval_node_eq`, `IsCompact.image_of_continuousOn` |
| 3.4.4 | `dlmf_3_4_4` (corrected: `c_n h \|f^{(n+2)}(ξ₁)\|`); `abs_deriv_prod_Icc_eqN_le` (`\|(d/dt) ∏_{k=n₀}^{n₁} (t − k)\| ≤ n!` on `[n₀, n₁]`, all `n`, by induction via `fallProd`, `abs_fallProd_le`, `abs_deriv_fallProd_le`, `prod_Icc_eqN_eq_fallProd`) | `Finset.prod_range_succ'`, `HasDerivAt.fun_mul`, `Fin.prod_univ_eq_prod_range` |

### §3.4(i) Two-Point through Eight-Point Formulas (`Azurite/Texts/DLMF/Chapter3/Section4Points.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| `B_k^n` for explicit `n` | `lagCoeffD_eq` (`B_k^n = c ω_E′`) | `Lagrange.eval_nodal`, `Polynomial.derivative_mul` |
| 3.4.5 | `dlmf_3_4_5`, `lagCoeffD_one`; bound `dlmf_3_4_5_bound` (`c₁ = 1/8`) | |
| 3.4.6 | `dlmf_3_4_6`, `lagCoeffD_two`; bound `dlmf_3_4_6_bound` (`c₂ = 1/(9√3)`) | |
| 3.4.7, 3.4.8 | `dlmf_3_4_7`, `dlmf_3_4_8` | |
| 3.4.9, 3.4.10 | `dlmf_3_4_9`, `dlmf_3_4_10` | |
| 3.4.11, 3.4.12 | `dlmf_3_4_11`, `dlmf_3_4_12` | |
| 3.4.13, 3.4.14 | `dlmf_3_4_13`, `dlmf_3_4_14` | |
| 3.4.15, 3.4.16 | `dlmf_3_4_15`, `dlmf_3_4_16` | |
| bounds for `n = 3, …, 7` | Not stated separately: `dlmf_3_4_4` with the `t`-sets and `c_n` bounds of §3.3(ii) (`dlmf_3_3_21_*`, `dlmf_3_3_24_*`, `dlmf_3_3_27_*`, `dlmf_3_3_30_*`, `dlmf_3_3_33_*`) | |
| higher derivatives (Collatz), Sinc-based formulas (Stenger) | Not formalized (references) | |

### §3.4(ii) Analytic Functions (`Azurite/Texts/DLMF/Chapter3/Section4Analytic.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.4.17 | `dlmf_3_4_17` (analytic `F`, any interior `x₀`), `dlmf_3_4_17_real` (real `f` extending analytically), `ofReal_iteratedDeriv_eq` | `DifferentiableOn.analyticOnNhd`, `AnalyticOnNhd.iterated_deriv`, `HasDerivAt.real_of_complex`, `HasDerivAt.ofReal_comp` |
| 3.4.18 | `dlmf_3_4_18` (`F` analytic on the closed disk) | `DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul`, `deriv_circleMap` |
| "approximated by the composite trapezoidal rule (3.5.2)" | Not formalized (§3.5 not yet available) | |
| 3.4.19 | `dlmf_3_4_19` (every `r > 0`) | `Complex.iter_deriv_exp`, `intervalIntegral.intervalIntegral_re` |
| "`r = k` … the integrand equals `e^k` at the dominant points `θ = 0, 2π`" | `dlmf_3_4_19_dominant` | `Real.cos_nat_mul_two_pi` |
| "with the factor `k^{−k}` … a rough approximation to `1/k!`" | `dlmf_3_4_19_bound` (`1/k! ≤ e^k/k^k`) | `intervalIntegral.integral_mono_on` |
| saddle-point motivation, efficiency of the trapezoidal rule | Not formalized (pointers to §2.4(iv), §3.5(i), §3.5(ix)) | |

### §3.4(iii) Partial Derivatives (`Azurite/Texts/DLMF/Chapter3/Section4Partial.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| `u_{t,s} = u(x₀ + th, y₀ + sh)`, partial derivatives | `iterPartialY`, `iterPartialXY` (`y` first; no higher symmetry used), `contDiff_iterPartialY` | `ContDiff.fderiv_right`, `ContDiff.clm_apply`, `HasFDerivAt.comp_hasDerivAt` |
| `O(hᵖ)` machinery | `taylor_lagrange_iteratedDeriv`, `taylor2`, `stencilTarget`, `stencil_isBigO` | `taylor_mean_remainder_lagrange_iteratedDeriv`, `iteratedDerivWithin_eq_iteratedDeriv`, `IsCompact.exists_bound_of_continuousOn`, `Asymptotics.IsBigO.of_bound` |
| 3.4.20, 3.4.21 | `dlmf_3_4_20`, `dlmf_3_4_21` (`u ∈ C³`) | |
| 3.4.22–3.4.24 | `dlmf_3_4_22` (`C⁴`), `dlmf_3_4_23` (`C⁶`), `dlmf_3_4_24` (`C⁴`) | |
| 3.4.25, 3.4.26 | `dlmf_3_4_25`, `dlmf_3_4_26` (`C⁴`) | |
| 3.4.27 | `laplacian` | |
| 3.4.28, 3.4.29 | `dlmf_3_4_28` (`C⁴`), `dlmf_3_4_29` (`C⁶`) | |
| 3.4.30, 3.4.31 | `dlmf_3_4_30`, `dlmf_3_4_31` (`C⁶`) | |
| 3.4.32 | `biharmonic` | |
| 3.4.33, 3.4.34 | `dlmf_3_4_33` (`C⁶`), `dlmf_3_4_34` (`C⁸`) | |
| Hypotheses | `u` is `C^{d+p}` on all of `ℝ²` (DLMF states none); a local version (smoothness near `(x₀, y₀)`) is not formalized | |
| sources (Panow), formulas on other grids (Collatz) | Not formalized (references) | |

## Section 3.5

### §3.5(i) Trapezoidal Rules (`Azurite/Texts/DLMF/Chapter3/Section5.lean`, `Section5Smooth.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.1 | `dlmf_3_5_1` (`f ∈ C²` on an open set containing `[a, b]`; `a < ξ < b`), `exists_mem_Ioo_integral_mul_eq` | `exists_eq_const_mul_intervalIntegral_of_nonneg`, `intervalIntegral_pos_of_pos_on`, `intermediate_value_uIcc`, `ContDiffOn.deriv_of_isOpen` |
| 3.5.2 | `trapezoidSum`, `trapError`, `dlmf_3_5_2` | |
| 3.5.3 | `dlmf_3_5_3`, `exists_sum_eq_card_mul` | `sum_integral_adjacent_intervals` |
| 3.5.4 | `dlmf_3_5_4` (explicit constant, all `k ≥ 1`), `dlmf_3_5_4_isBigO`, `periodic_iteratedDeriv` | `em_iter` (§2.10(i)), `continuous_bernoulliFun`, `intervalIntegral.integral_comp_mul_add` |
| "when `k = ∞` the error term is an exponentially-small function of `1/h`" | Erratum (needs analyticity): `smoothPeriodic_not_exponentially_small` and the rest of `Section5Smooth` | `contDiff_tsum`, `integral_tsum_of_summable_integral_norm`, `Summable.tsum_finsetSum`, `geom_sum_eq`, `Complex.exp_eq_one_iff` |
| 3.5.5 ("Similar results hold … analytic in a strip") | Deferred: no precise statement; the natural route is Poisson summation with decay of the Fourier transform (Mathlib's `Real.tsum_eq_tsum_fourier`) | |
| improvement by Euler–Maclaurin (§2.10(i)); Goodwin, Stenger | Not formalized (pointers) | |

### §3.5(ii) Simpson's Rule (`Azurite/Texts/DLMF/Chapter3/Section5Simpson.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.6 | `dlmf_3_5_6` (`f ∈ C⁴` on an open set containing `[a, b]`; `a < ξ < b`), `peano4`, `C4Data`, `simpsonKernel_derivs`, `simpsonKernel_derivs'`, `iteratedDeriv_four_eq` | `integral_eq_sub_of_hasDerivAt`, `integral_add_adjacent_intervals`, `ContDiffOn.deriv_of_isOpen` |
| 3.5.7 | `simpsonWeight`, `simpsonSum`, `simpsonError`, `dlmf_3_5_7`, `sum_simpsonWeight` | |
| 3.5.8 | `dlmf_3_5_8` (`n = 2N`) | `sum_integral_adjacent_intervals` |
| "a combination of two trapezoidal rules, one with step size `h` and one with step size `h/2`" | `simpsonSum_eq_trapezoid` (`S_{2N} = (4T_{2N} − T_N)/3`); the refinement of the error term itself is not formalized | |

### §3.5(iii) Romberg Integration (`Azurite/Texts/DLMF/Chapter3/Section5Romberg.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.9 | `rombergCoeff` (`c_s = −B_{2s}/(2s)! (f^{(2s−1)}(b) − f^{(2s−1)}(a))`), `dlmf_3_5_9` (`f ∈ C^{2m+2}` on an open set containing `[a, b]`; `O` uniform in `n ≥ 1`, explicit constant), `contDiffOn_iterate_deriv` | `em_sum` (§2.10(i)), `periodicBernoulli_bound` (§2.10(i)) |
| "by combining the rule for `h` with that for `h/2`, the first error term `c₁h²` … can be eliminated" | `romberg_expansion` with `k = 1` (`λ_{1,1} = 0`); Simpson form `simpsonSum_eq_trapezoid` (§3.5(ii)) | |
| 3.5.10 | Erratum (left side must be `G_k(h)`): `rombergG`, `dlmf_3_5_10` (corrected), `dlmf_3_5_10_erratum` | |
| "successive terms `c₁h², c₂h⁴, …` … are eliminated" | `rombergLambda`, `rombergLambda_succ`, `rombergLambda_eq_zero`, `romberg_expansion` | `Finset.prod_Icc_succ_top` |
| 3.5.11, elementary start `G₀(h) = ½h(f(a) + f(b))`, `h = b − a` | `dlmf_3_5_11` | |
| "To generate `G_k(h)` the quantities `G₀(h), …, G₀(h/2ᵏ)` are needed" | By the definition of `rombergG` (structural recursion on `k`) | |
| 3.5.12 | `dlmf_3_5_12` (`x₀ = a`) | `sum_range_even_odd` (§3.5(ii)) |
| 3.5.13, `k = 0` | `rombergErrCoeff`, `dlmf_3_5_13_zero` (from 3.5.3) | |
| 3.5.13, `k = 1` | `dlmf_3_5_13_one` (`G₁` is Simpson's rule; from 3.5.8) | `bernoulli'_four` |
| 3.5.13, `k ≥ 2` | Deferred: needs the constant sign of the Romberg Peano kernel (Bauer, Rutishauser and Stiefel 1963), then the weighted mean value theorem `exists_mem_Ioo_integral_mul_eq` and `romberg_expansion` to identify the constant | |
| Hypothesis `f ∈ C^{2k+2}(a, b)` in 3.5.13 | Formalized with `f ∈ C^{2k+2}` on an open set containing `[a, b]` (as in §3.5(i)–(ii)) | |
| "the Romberg method affords … high accuracy … adaptive algorithm" | Not formalized (remark) | |
| Example: coefficient of `f^{(16)}(ξ)` in 3.5.13 with `j = 2`, `k = 7` is `(0.14…) × 10⁻¹³` | `dlmf_3_5_iii_example_coeff` (absolute value; the coefficient carries a minus sign), `bernoulli'_six` … `bernoulli'_sixteen`, `bernoulli_sixteen` | `bernoulli'_def`, `bernoulli_eq_bernoulli'_of_ne_one` |
| 3.5.14 and its Example: `G₇(h)`, `h = 7.5`, `p = 1`, `[0, 30]`, "with 14 correct digits" | **`dlmf_3_5_14`** (`ℜp > 0`), **`dlmf_3_5_iii_example`** (`G₇(7.5)` and `1/√2` both in `(0.70710678118654, 0.70710678118655)`, difference `−7.2… × 10⁻¹⁵`) (`Section5RombergExample.lean`; 2026-12-31) | the 513 values of the integrand as exact integers over a common denominator, evaluated by the kernel (about 2 s) |
| "About `2⁹ = 512` function evaluations" | `dlmf_3_5_iii_example_evals` (`G₇(30/4)` depends only on the 513 values at `30k/512`) | |
| "(With the 20-point Gauss–Laguerre formula … the same precision can be achieved with 15 function evaluations.)" | **`dlmf_3_5_iii_example_laguerre`** (15 nodes are `< 30`; their terms give `1/√2` with error in `(−1.02, −0.99) × 10⁻¹⁴`) (`Section5LaguerreExample.lean`; 2026-12-31) | Table 3.5.9 (`dlmf_table_3_5_9`), `\|J₀′\| ≤ 1` |
| Davis and Rabinowitz (singular `f`) | Not formalized (reference) | |

### §3.5(iv) Interpolatory Quadrature Rules (`Azurite/Texts/DLMF/Chapter3/Section5Interpolatory.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.15, definition of an interpolatory rule | `quadError`, `IsInterpolatory`, `isInterpolatory_of_pow` | `Polynomial.eval_eq_sum_range'` |
| "the weights `w_k` and error term `E_n(f)` are found by integrating the product of the Lagrange interpolation polynomial … and `w(x)`" | `interpWeight`, `dlmf_3_5_15`, `isInterpolatory_iff` (uniqueness), `integral_interpolate_mul`, `quadError_interpWeight` (`w` interval integrable, nodes distinct) | `Lagrange.basis`, `Lagrange.interpolate`, `Lagrange.eq_interpolate` |
| closed / open rules | `IsClosedRule`, `IsOpenRule` | |
| Newton–Cotes: trapezoidal rules and Simpson's rule are closed | `trapezoid_isInterpolatory`, `trapezoid_isClosedRule`, `trapezoidSum_one_eq`, `simpson_isInterpolatory`, `simpson_isClosedRule`, `simpsonSum_two_eq` (elementary rules; the composite rules are piecewise interpolatory) | `integral_pow` |
| open rules: midpoint rule | `midpoint_isInterpolatory`, `midpoint_isOpenRule` | |
| open rules: Gauss formulas | Deferred to §3.5(v) | |
| Fejér's rule: nodes are the extrema of `T_n` | `ccNode`, `fejer_nodes_isLocalExtr_iff` (`n ≥ 2`), `fejer_isOpenRule`, `fejer_isInterpolatory` (weights `∫₋₁¹ ℓₖ`; DLMF gives no formula) | `Polynomial.Chebyshev.isLocalExtr_T_real_iff` |
| "If we add `−1` and `1` … the resulting closed formula is the … Clenshaw–Curtis formula" | `range_eq_insert_fejer`, `ccNode_isClosedRule` | |
| "whose weights are positive" | `ccWeight_pos`, `sum_two_div_four_sq_sub_one` | |
| 3.5.16–3.5.17 | `ccG`, `ccB`, `ccWeight`, `dlmf_3_5_16` (`n ≥ 1`; interpolatory, weights = `∫₋₁¹ ℓₖ`), `integral_eq_sum_ccWeight`, `ccWeight_mul_cos`, `sum_ccG_mul_cos`, `sum_range_two_mul_cos`, `integral_T_real`, `integral_neg_one_one_eq`, `integral_sin_mul_zero_pi`, `ccNode_injOn` | `Polynomial.Sequence.span_degreeLT`, `Polynomial.Chebyshev.chebyshevTsequence`, `Polynomial.Chebyshev.T_real_cos`, `geom_sum_eq`, `Real.injOn_cos`, `intervalIntegral.integral_comp_mul_deriv` |
| Mason–Handscomb, Davis–Rabinowitz, Clenshaw–Curtis; comparisons with Gauss quadrature (Trefethen) | Not formalized (references) | |

### §3.5(v) Gauss Quadrature, through the paragraph before "Gauss–Legendre Formula" (`Azurite/Texts/DLMF/Chapter3/Section5Gauss.lean`, `Section5GaussError.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "monic polynomials `p_n` … orthogonal with respect to a positive weight function `w` on a finite or infinite interval `(a, b)`; compare §18.2(i)" | `IsGaussWeight` (open interval `I`, `w > 0` on `I`, all moments finite), `wInt`, `IsOrthMonic`, `exists_isOrthMonic`, `IsOrthMonic.unique`, `wInt_pos` | `Matrix.mulVecLin`, `LinearMap.injective_iff_surjective`, `setIntegral_pos_iff_support_of_nonneg_ae` |
| "nodes `x_k` the zeros of `p_n`" (implicitly: `n` real simple zeros in `(a, b)`) | `IsOrthMonic.roots_spec`, `eval_nonneg_or_nonpos_of_even`, `IsOrthMonic.eq_nodal` | `Polynomial.roots_mul`, `prod_multiset_X_sub_C_of_monic_of_roots_card_eq` |
| 3.5.18 | `christoffel`, `christoffel_eq_wInt_basis` (= interpolatory weights `∫ ℓₖ w`, so the rule is 3.5.15) | `Lagrange.eval_basis_not_at_node`, `Lagrange.nodalWeight_eq_eval_derivative_nodal` |
| "they are all positive" | `christoffel_pos` | |
| 3.5.19 | `dlmf_3_5_19` (finite `(a, b)`, `n ≥ 1`, `f ∈ C^{2n}` on an open set containing `[a, b]`; `ξ ∈ (a, b)`), `hermite`, `hermite_eval`, `hermite_derivative_eval`, `natDegree_hermite_le`, `hermite_error`, `exists_mem_Ioo_notMem_eq_zero` | `exists_deriv_eq_zero`, `intermediate_value_Ioo`, `IsCompact.exists_isMinOn` |
| 3.5.19 on infinite intervals | Not formalized (DLMF states no conditions on `f`; needs growth conditions making `f w` integrable and `f^{(2n)}` controlled) | |
| 3.5.20 | `gaussGamma` | |
| 3.5.20_1 | `dlmf_3_5_20_1` (any interval, polynomial `f`) | `Polynomial.modByMonic_add_div`, `Lagrange.eq_interpolate` |
| 3.5.20_2 | `dlmf_3_5_20_2` (family `p_m`, `ℓ, m < n`) | |
| weight chosen to simulate asymptotics; efficiency for `C^∞`; adaptive algorithms; references (Gautschi, Gil et al., Davis–Rabinowitz, Stroud–Secrest) | Not formalized (remarks, references) | |
| "The given quantities `γ_n` follow from (18.2.5), (18.2.7), Table 18.3.1, and the relation `γ_n = h_n/k_n²`" | `gaussGamma_eq_div` (the relation); the tabulated values belong to the Gauss–Legendre … formulas (Chapter 18) | |

### §3.5(v) Gauss–Legendre Formula (`Azurite/Texts/DLMF/Chapter3/Section5GaussLegendre.lean`, `Section5GaussLegendreTables.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.21, `[a, b] = [−1, 1]`, `w(x) = 1` | `isGaussWeight_legendre`, `isOrthMonic_legendreMonic` (Rodrigues' formula, repeated integration by parts) | `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity` |
| 3.5.21, `γ_n` | `dlmf_3_5_21`, `wallisI_eq` | |
| "The `p_n(x)` are the monic Legendre polynomials … `P_n(x)` … scaled" | `legendrePoly`, `legendreMonic`, `legendreP_eq`, `legendreLead` | |
| (used) three-term recurrence, Bonnet 18.9.1, parity | `legendreMonic_succ_succ`, `eval_legendreP_succ_succ`, `eval_neg_legendreP` (on `legendrePoly`) | |
| (used) weights via the Christoffel function | `christoffel_mul_sum`, `christoffel_legendre` | `Matrix.mul_eq_one_comm_of_card_eq` |
| Table 3.5.1 (`n = 5`, 15D) | `dlmf_table_3_5_1` | |
| Table 3.5.2 (`n = 10`, 18D) | `dlmf_table_3_5_2` | |
| Table 3.5.3 (`n = 20`, 21D) | `dlmf_table_3_5_3` | |
| Table 3.5.4 (`n = 40`, 21D) | `dlmf_table_3_5_4`; errata `dlmf_table_3_5_4_erratum_5`, `dlmf_table_3_5_4_erratum_15` | |
| Table 3.5.5 (`n = 80`, 21D) | `dlmf_table_3_5_5`; erratum `dlmf_table_3_5_5_erratum_32` | |
| Certificate method | `glRH`, `glAC`, `glRowOK_sound`, `glZeroOK_sound`, `glTableOK_sound`, `GLTableSpec` (exact `Nat`/`Int` kernel arithmetic, `D = 10^90`; about 10 s) | `intermediate_value_Ioo` |

### §3.5(v) Gauss–Chebyshev Formula (`Azurite/Texts/DLMF/Chapter3/Section5GaussChebyshev.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.22, `w(x) = (1 − x²)^{−1/2}` | `chebWeight`, `chebWeight_eq_rpow`, `isGaussWeight_chebWeight`, `gcT`, `isOrthMonic_gcT` | `Polynomial.Chebyshev.integral_measureT_eq_integral_cos`, `Polynomial.Chebyshev.T_real_cos` |
| 3.5.22, `γ_n = π/2^{2n−1}` | `dlmf_3_5_22` (`n ≥ 1`) | |
| 3.5.23 | `gcNodesT`, `dlmf_3_5_23` (`n ≥ 1`) | `Polynomial.Chebyshev.integral_eq_sumZeroes` |
| "Chebyshev weight functions `(1 − x)^α (1 + x)^β` with `|α| = |β| = ½`" | `chebWeight_eq_rpow` | |
| 3.5.24 (nodes, weights) | `gcU`, `isOrthMonic_gcU`, `gcNodesU`, `dlmf_3_5_24` (`n ≥ 1`) | `Polynomial.Chebyshev.U_real_cos` |
| 3.5.24, `γ_n = π/2^{2n+1}` | `dlmf_3_5_24_gamma` (`n ≥ 1`) | |
| 3.5.25 (`α = ½`: nodes `+cos(2kπ/(2n+1))`) | `gcW`, `isOrthMonic_gcW`, `gcNodesW`, `dlmf_3_5_25_W`, `dlmf_3_5_25_gamma_W` | |
| 3.5.25 (`α = −½`: nodes `−cos(2kπ/(2n+1))`) | `gcV`, `isOrthMonic_gcV`, `gcNodesV`, `dlmf_3_5_25_V`, `dlmf_3_5_25_gamma_V` | |
| (tools) | `gauss_rule_eq`, `eq_zero_of_T`, `trap_exact`, `circ_exact`, `cheb_U_identity`, `cheb_W_identity`, `cheb_V_identity` | `Polynomial.Sequence.span_degreeLT` |

### §3.5(v) Gauss–Jacobi Formula (`Azurite/Texts/DLMF/Chapter3/Section5GaussJacobi.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.26, `w(x) = (1 − x)^α (1 + x)^β`, `α, β > −1` | `jacW`, `isGaussWeight_jacW`, `intervalIntegrable_jac` | `intervalIntegral.intervalIntegrable_rpow'` |
| 3.5.26, `γ_n` | `dlmf_3_5_26` (`n ≥ 1`; for `n = 0` and `α + β = −1` the printed expression is `0 · Γ(0)²` in the denominator, i.e. undefined, while `γ₀ = ∫ w` — the rule has `n ≥ 1` nodes) | `Complex.betaIntegral_eq_Gamma_mul_div`, `Real.Gamma_add_one` |
| "The `p_n(x)` are the monic Jacobi polynomials `P_n^{(α,β)}(x)` (§18.3)" | `jacobiP` (Rodrigues), `jacobiP_rodrigues` (18.5.5), `jacMonic`, `isOrthMonic_jacMonic`, `jacMonic_eq_jacobiP` | |
| (tools) | `jacR`, `jacF`, `hasDerivAt_jacF`, `iteratedDeriv_jac`, `integral_mul_jacF`, `jacR_degree`, `jacLead`, `integral_rpow_mul_one_sub_rpow`, `integral_jac_beta`, `jacGamma_add_nat` | `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` |

### §3.5(v) Gauss–Laguerre Formula (`Azurite/Texts/DLMF/Chapter3/Section5GaussLaguerre.lean`, `Section5GaussLaguerreTables.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.27, `[a, b) = [0, ∞)`, `w(x) = x^α e^{−x}`, `α > −1` | `lagW`, `isGaussWeight_lagW`, `wInt_lagW_X_pow` | `Real.GammaIntegral_convergent`, `Real.Gamma_eq_integral` |
| 3.5.27, `γ_n = n! Γ(n + α + 1)` | `dlmf_3_5_27` (all `n`) | `fwdDiff_iter_eq_sum_shift`, `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`, `Polynomial.fwdDiff_iter_degree_eq_factorial` |
| "If `α ≠ 0` … generalized Gauss–Laguerre formula" | Covered: everything above is for general `α > −1` | |
| "The `p_n` are the monic Laguerre polynomials `L_n` (§18.3)" | `lagL` (explicit sum 18.5.12), `lagMonic`, `lagMonic_monic`, `natDegree_lagMonic`, `isOrthMonic_lagMonic`, `lagMonic_eq_lagL` (`p_n = (−1)^n n! L_n^{(α)}`) | |
| (used) weights for `α = 0` | `eval_lagL_zero`, `christoffel_laguerre` (`wₖ = 1/∑_{j<n} L_j(xₖ)²`) | |
| Table 3.5.6 (`n = 5`, 18S) | `dlmf_table_3_5_6` | |
| Table 3.5.7 (`n = 10`, 18S) | `dlmf_table_3_5_7`; errata `dlmf_table_3_5_7_erratum_0`, `dlmf_table_3_5_7_erratum_3` | |
| Table 3.5.8 (`n = 15`, 18S) | `dlmf_table_3_5_8` | |
| Table 3.5.9 (`n = 20`, 18S) | `dlmf_table_3_5_9` | |
| Certificate method | `lagS`, `lagH`, `lagK_spec`, `lagRowOK_sound`, `lagTableOK_sound`, `LagTableSpec`, `lagNodes`, `lagWeight` (exact `Nat`/`Int` kernel arithmetic, `D = 10^100`, brackets in `[0, R]`) | `intermediate_value_Ioo` |

### §3.5(v) Gauss–Hermite Formula (`Azurite/Texts/DLMF/Chapter3/Section5GaussHermite.lean`, `Section5GaussHermiteTables.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.28, `(a, b) = (−∞, ∞)`, `w(x) = e^{−x²}` | `hermW`, `isGaussWeight_hermW`, `wInt_hermW_one`, `wInt_hermW_derivative` | `integrable_rpow_mul_exp_neg_mul_sq`, `integral_gaussian`, `MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable` |
| 3.5.28, `γ_n = √π n!/2ⁿ` | `dlmf_3_5_28` (all `n`), via `wInt_hermMonic_succ_mul`, `wInt_hermMonic_mul` | `Polynomial.iterate_derivative_eq_zero`, `Polynomial.coeff_iterate_derivative` |
| "The `p_n(x)` are the monic Hermite polynomials `H_n(x)` (§18.3)" | `hermiteH` (with Rodrigues' formula 18.5.5 `hermiteH_rodrigues`, 18.9.1 `hermiteH_succ_succ`, 18.9.25 `derivative_hermiteH_succ`), `hermMonic`, `hermMonic_eq` (`2ⁿ p_n = H_n`), `hermMonic_spec`, `isOrthMonic_hermMonic` | |
| (used) parity and weights | `eval_neg_hermiteH`, `eval_neg_hermMonic`, `christoffel_hermite` (`wₖ = √π/∑_{j<n} H_j(xₖ)²/(2^j j!)`) | |
| "for `n = 5, 10` are shown in Tables 3.5.10 and 3.5.11" | All four printed tables are certified (Tables 3.5.12, 3.5.13 give `n = 15, 20`; the Laguerre sentence is worded the same way) | |
| Table 3.5.10 (`n = 5`, 15S) | `dlmf_table_3_5_10` | |
| Table 3.5.11 (`n = 10`, 18S) | `dlmf_table_3_5_11` | |
| Table 3.5.12 (`n = 15`, 21S) | `dlmf_table_3_5_12` | |
| Table 3.5.13 (`n = 20`, 21S) | `dlmf_table_3_5_13` | |
| Certificate method | `hermRH`, `hermAC_spec`, `herm_pi_bounds` (128-bit AzBigExpFloat `Encl.pi`, `decide +kernel`), `hermWOK_sound`, `hermRowOK_sound`, `hermZeroOK_sound`, `hermTableOK_sound`, `HermTableSpec`, `hermNodes`, `hermWeight` (exact `Nat`/`Int` kernel arithmetic, `D = 10^100`) | `intermediate_value_Ioo`, `Real.le_sqrt`, `Real.sqrt_le_left` |

### §3.5(v) Gauss Formula for a Logarithmic Weight Function (`Azurite/Texts/DLMF/Chapter3/Section5GaussLog.lean`, `Section5GaussLogTables.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.29, `[a, b] = [0, 1]`, `w(x) = ln(1/x)` | `logW`, `logW_eq`, `isGaussWeight_logW` (on `(0, 1)`) | `intervalIntegral.intervalIntegrable_log'` |
| (used) moments `∫₀¹ xᵏ ln(1/x) dx = 1/(k + 1)²` | `integral_pow_mul_logW`, `wInt_logW_X_pow` | `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `Real.continuous_mul_log`, `Real.hasDerivAt_mul_log` |
| (used) the monic orthogonal polynomials (no closed form; rational coefficients) | `logMonic`, `isOrthMonic_logMonic`, `qPoly`, `logMom`, `logOK`, `isOrthMonic_of_logOK`, `gaussGamma_of_logOK`, `logMonic_eq`, `christoffel_log`; `logData_ok` certifies `p_0, …, p_20` | |
| "for `n = 5, 10` are shown in Tables 3.5.14 and 3.5.15" | All four printed tables are certified (Tables 3.5.16, 3.5.17 give `n = 15, 20`) | |
| Table 3.5.14 (`n = 5`, 15S) | `dlmf_table_3_5_14` | |
| Table 3.5.15 (`n = 10`, 18S) | `dlmf_table_3_5_15` | |
| Table 3.5.16 (`n = 15`, 21S) | `dlmf_table_3_5_16` | |
| Table 3.5.17 (`n = 20`, 21S) | `dlmf_table_3_5_17` | |
| Certificate method | `logRowOK_sound`, `logTableOK_sound`, `LogTableSpec`, `logNodes`, `logWeight`, `logGR_lip` (exact `ℚ` kernel arithmetic, `D = 10^100`) | `intermediate_value_Ioo` |

### §3.5(vi) Eigenvalue/Eigenvector Characterization of Gauss Quadrature Formulas (`Azurite/Texts/DLMF/Chapter3/Section5Eigen.lean`, `Section5EigenClassical.lean`, `Section5EigenChebyshev.lean`, `Section5EigenJacobi.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.30, with `β_n > 0`, `p_{−1} = 0`, `p_0 = 1` | `recA`, `recB`, `prevP`, `dlmf_3_5_30`, `recB_pos`, `orth_P_zero` (any Gauss weight; `α_n = ∫ x p_n² w/h_n`, `β_n = h_n/h_{n−1}`) | |
| `h_n = h_0 β_1 β_2 ⋯ β_n` | `gaussGamma_eq_prod` | |
| 3.5.30_5, `q_n = p_n/√h_n`, `q_{−1} = 0`, `q_0 = 1/√h_0` | `orthoQ`, `orthoQ_zero`, `dlmf_3_5_30_5` | |
| "closely related to the Lanczos recursion in §3.2(vi)" | Not formalized (remark) | |
| 3.5.31 (nodes = eigenvalues of `J_n`) | `jacobiMatrix`, `jacobiMatrix_isSymm`, `dlmf_3_5_31` (`∃ v ≠ 0, J_n v = x v ↔ p_n(x) = 0`), `dlmf_3_5_31_hasEigenvalue`, `jacobiMatrix_mulVec_qvec`, `eigvec_eq_smul_qvec` | `Module.End.HasEigenvalue`, `Matrix.toLin'` |
| 3.5.32, `w_k = β_0 v_{k,1}²`, `β_0 = ∫ w` | `dlmf_3_5_32`, `recB_zero` | |
| 3.5.33, `γ_n = β_0 β_1 ⋯ β_n` | `dlmf_3_5_33` | |
| "Tables 3.5.1–3.5.13 can be verified by application of the results given in the present subsection" | Not used: the tables are certified directly (§3.5(v)) | |
| "monic version `p_n` and orthonormal version `q_n` … dividing by `k_n` respectively `√h_n`" | `legendreP_eq`, `hermMonic_eq`, `lagMonic_eq_lagL`, `jacMonic_eq_jacobiP`, `gcT`, `gcU`, `gcV`, `gcW`, `shP_gcT`; `table_3_5_17_5_laguerre_q`, `wInt_lagL_sq` | |
| 3.5.33_1 (`α_n`) | `dlmf_3_5_33_1_alpha` (whenever `2n + α + β ≠ 0`), via `coeff_jacR_succ`, `jacR_sub`, `coeff_jacMonic_sub`, `recA_eq_coeff` | |
| 3.5.33_1 (`β_n`) | `dlmf_3_5_33_1_beta` (`n ≥ 2`; for `n = 1` it holds when `α + β ≠ −1`, `dlmf_3_5_33_1_beta_one`) | |
| 3.5.33_2 ("by continuity") | `dlmf_3_5_33_2_alpha`, `dlmf_3_5_33_2_beta` (exact values, no continuity argument needed) | |
| Jacobi `h_0 = 2^{α+β+1}Γ(α+1)Γ(β+1)/Γ(α+β+2)` | `jacobi_h0` | |
| Table 3.5.17_5, `C_n^{(λ)}` | `table_3_5_17_5_ultra_alpha`, `_beta` (`λ ≠ 0`), `_h0`, `jacW_ultra` (monic `C_n^{(λ)}` = monic `P_n^{(λ−½,λ−½)}`) | `Real.Gamma_mul_Gamma_add_half` |
| Table 3.5.17_5, `T_n` | `table_3_5_17_5_T_alpha`, `_beta`, `_h0`, `gcT_rec` | `Polynomial.Chebyshev.T_add_two` |
| Table 3.5.17_5, `U_n` | `table_3_5_17_5_U_alpha`, `_beta`, `_h0`, `gcU_rec` | `Polynomial.Chebyshev.U_add_two`, `integral_cos_sq` |
| Table 3.5.17_5, `V_n` | `table_3_5_17_5_V_alpha`, `_beta`, `_h0`, `gcV_rec` | `integral_cos` |
| Table 3.5.17_5, `W_n` | `table_3_5_17_5_W_alpha`, `_beta`, `_h0`, `gcW_rec` | |
| Table 3.5.17_5, `T_n^*` | `table_3_5_17_5_Tstar_alpha`, `_beta`, `_h0`, `shW_chebWeight_one`, `shP_gcT`; general shift `shW`, `shP`, `wInt_shW`, `isGaussWeight_shW`, `isOrthMonic_shP`, `recAB_shP`, `recB_shP_zero` | `intervalIntegral.integral_comp_mul_sub`, `IntervalIntegrable.comp_mul_left` |
| Table 3.5.17_5, `P_n` | `table_3_5_17_5_legendre_alpha`, `_beta`, `_h0`, `legendreMonic_rec` | |
| Table 3.5.17_5, `L_n^{(α)}` | `table_3_5_17_5_laguerre_alpha`, `_beta`, `_h0`, `table_3_5_17_5_laguerre_q` | |
| Table 3.5.17_5, `H_n` | `table_3_5_17_5_hermite_alpha`, `_beta`, `_h0`, `hermMonic_rec`, `derivative_hermMonic_succ` | |
| (tools) | `recAB_of_rec` (uniqueness of recurrence coefficients), `recA_eq_coeff`, `eq_zero_of_wInt_mul_P` | |
| 3.5.33_3, `q_n = L_n^{(α)}/√h_n` | `lagOrtho`, `dlmf_3_5_33_3`, `wInt_lagL_sq` (`h_n = Γ(n + α + 1)/n!`) | |

### §3.5(vii) Oscillatory Integrals (`Azurite/Texts/DLMF/Chapter3/Section5Oscillatory.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.34 | `oscCos`, `oscSin` (definitions) | |
| "can be computed by Filon's rule" (Davis–Rabinowitz) | Not formalized (method not stated in DLMF; reference) | |
| Wong (Gaussian quadrature for transforms), Evans–Webster (comparison incl. extended Clenshaw–Curtis) | Not formalized (references) | |
| Longman's method: "the integral is written as an alternating series of positive and negative subintegrals" | `dlmf_3_5_vii_longman_sin`, `dlmf_3_5_vii_longman_cos`, `longman_core` (hypotheses supplied: `f` decreasing on `[0, ∞)` with limit `0`, `ω > 0`; subintegrals between consecutive zeros alternate in sign, decrease to `0`, the series converges and sums to the improper integral), `longmanI`, `longmanA`, `longmanJ`, `longmanA_antitone`, `longmanA_tendsto`, `sum_longmanI`, `longman_rem_le` | `Antitone.tendsto_alternating_series_of_tendsto_zero`, `AntitoneOn.intervalIntegrable`, `Real.sin_add_nat_mul_pi` |
| "Convergence acceleration schemes, for example Levin's transformation (§3.9(v))" | Deferred to §3.9(v) | |
| Clendenin (1966), Lyness (1985), Iserles et al. (2006) | Not formalized (references) | |

### §3.5(viii) Complex Gauss Quadrature (`Azurite/Texts/DLMF/Chapter3/Section5ComplexGauss.lean`, `Section5ComplexGaussTable.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.35, `s > 0`, `c > c₀ > 0` | `cgI` (`bromwich` of §2.4(ii) at `t = 1`: limit of the symmetric integrals), `tendsto_cgI_pow` (moments `1/Γ(s + k)`), `cgL`, `tendsto_cgI_poly`, `cgI_poly` | `Complex.Gamma_ne_zero_of_re_pos`, `Complex.cpow_add` |
| "`f(ζ)` analytic in `ℜζ > c₀` and bounded as `ζ → ∞` in `\|ph ζ\| ≤ ½π`" | Hypotheses for convergence of 3.5.35 for general `f`; not needed for the exactness statement (polynomials in `1/ζ` converge for every `c > 0`) | |
| 3.5.36, `E_n(f) = 0` for `f` a polynomial of degree `≤ 2n − 1` in `1/ζ` | `cgE`, `dlmf_3_5_36`, `cgL_eq_sum`, `cgNodes`, `cgNodesU`, `mem_cgNodes`, `cgWeight`, `cgWeight_eq` (`w_k = A(u_k)/p_n′(u_k)`), `cgA`, `cgQ`, `cgL_basis_eq` | `Lagrange.eq_interpolate`, `Lagrange.basis_eq_prod_sub_inv_mul_nodal_div`, `Polynomial.modByMonic_add_div` |
| 3.5.37 (complex orthogonal polynomials `p_n(1/ζ)`) | `cgP`, `cgc` (explicitly `₂F₀(−n, s + n − 1; ; u)`), `sum_cgc_mu`, `cgL_cgP_mul_X_pow`, `cgL_cgP_mul`, `dlmf_3_5_37` | `fwdDiff_iter_eq_sum_shift`, `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` |
| "related to Bessel polynomials (§§10.49(ii), 18.34)" | `besselYGen` (18.34.1), `cgP_eq_besselYGen` (`p_n(u) = y_n(−2u; s)`) | |
| (needed) the `n` nodes are distinct and finite | `cgP_ode`, `cgP_ode_iter`, `cgP_derivative_ne_zero` (simple zeros), `nodup_roots_cgP`, `card_cgNodesU`, `eval_zero_cgP` | `Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative_of_mem_nonZeroDivisors'` |
| "The complex Gauss nodes `ζ_k` have positive real part for all `s > 0`" | Proved for `n = 5`, `s = 1` (`cgNodes_one_five_re_pos`). **Deferred** in general: a stability theorem for generalized Bessel polynomials (zeros of `y_n(x; s)` in `ℜx < 0`), not derivable from this subsection | |
| Table 3.5.18 (`n = 5`, `s = 1`, 10S) | `dlmf_table_3_5_18`, `polyPz`, `mem_cgNodes_one_five`, `cgWeight_one_five`; certificates `exists_root_within`, `cEval_lip`, `norm_div_sub_div_le`, `cgRowOK_sound`, `cgTableOK_sound` (exact Gaussian rationals, disks of radius `10^{−30}`) | `Polynomial.Splits.eval_derivative_div_eval_of_ne_zero` |
| Krylov and Skoblya (1985) | Not formalized (reference) | |
| Example: 3.5.38, 3.5.39 (from §1.14(iii)) | `laplace`, `bromwichPartial`, `dlmf_2_4_3` | |
| Example: 3.5.40 (`g = J₀`, `G = 1/√(p² + 1)`, conditions hold for `σ > 0`) | `besselJ0`, `lapG`, `laplace_besselJ0` (`ℜp > 0`), `laplace_besselJ0_real`, `tendsto_bromwich_lapG` (`σ > 0`), `abs_besselJ0_le_one`, `besselJ0_ode`, `expGrowth_besselJ0`, `choose_neg_half`, `hasSum_one_add_rpow_neg_half` | `Real.one_add_rpow_hasFPowerSeriesOnBall_zero`, `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, `integral_tsum_of_summable_integral_norm`, `BZ.besselJNat_ode` |
| Example: "(3.5.39) has the form (3.5.35) if we set `ζ = tp`, `c = tσ`, `f(ζ) = t^{−1}ζ^s G(ζ/t)`" | `lapF`, `bromwichPartial_lapF`, `tendsto_cgI_lapF`, `cgI_lapF_besselJ0` | `intervalIntegral.integral_comp_div` |
| Example: "We choose `s = 1` so that `f(ζ) = O(1)` at infinity" | `lapF_lapG` (`f(ζ) = ζ/√(ζ² + t²)`), `norm_lapF_lapG_le` (`\|f\| ≤ 2` for `\|ζ\| ≥ 2t`) | |
| Example: 3.5.41 | `lapApprox`, `dlmf_3_5_41` (`J₀(t) = ∑ wₖζₖ/√(ζₖ² + t²) + Eₙ(f)`), `sum_cgWeight`, `lapApprox_zero` | `Complex.pow_cpow_nat_inv` |
| Table 3.5.19, column `J₀(t)` (10D) | `dlmf_table_3_5_19_J0` (all correct), `j0Rec`, `j0OK_sound`, `abs_tsum_sub_sum_le` | |
| Table 3.5.19, column `g(t)` | `dlmf_table_3_5_19_g` (`g₅(0) = 1`; certified 10D values at `t = 0.5, 1, 2, 5, 10`), `lapFt_sound`, `lapApprox_near`, `norm_cpow_half_sub_le`, `cgTable_nodes`; **errata** `dlmf_table_3_5_19_erratum` (`t = 1, 2, 5, 10`) | |
| "The results are given in the middle column … the actual 10D values in the last column" | **Erratum** (text vs the corrected headings of V1.0.7): the middle column is `J₀(t)` and the last is `g(t)`; see `docs/dlmf_errata.md` | |
| "Agreement is very good for small values of `t`, but not for larger values" | `dlmf_table_3_5_19_agreement` | |
| "the integration path may need to be deformed; see §3.5(ix)" | See §3.5(ix) (`dlmf_3_5_45_path`) | |

### §3.5(ix) Other Contour Integrals (`Azurite/Texts/DLMF/Chapter3/Section5Contour.lean`, `Section5ContourBromwich.lean`, `Section5ContourTable.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "heavy cancellation … deform the path to pass through a saddle point … steepest descent paths (§2.4(iv))" | Prose (pointer); realized in the Example below | |
| Example: `s = 1`, `f(ζ) = e^{−2λ√ζ}`, "the quadrature rule of §3.5(viii) is useless" | Prose; `erfc` is `BZ.erfc` (7.2.2 for real argument) | |
| 7.14.4 (used): `∫₀^∞ e^{−pτ} erfc(μ/√τ) dτ = e^{−2μ√p}/p`, `ℜp > 0` | `laplace_erfcLapQ`, `laplace_erfc_real` (Fubini), `integral_exp_neg_sq_sub_sq_div`, `integral_exp_neg_sub_div_sq` (`w = u − a/u`, `v = a/u`), `erfcLapQ`, `erfcLapG`, `hasDerivAt_erfc`, `erfc_nonneg`, `erfc_le_one`, `tendsto_bromwich_erfcLapG` | `integral_integral_swap`, `integral_image_eq_integral_abs_deriv_smul`, `integral_gaussian`, `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` |
| 3.5.42, `c > 0` | `dlmf_3_5_42` (limit of symmetric partial integrals), `cgI_erfc` (`I(f) = erfc λ`) | `Complex.cpow_neg_one` |
| 3.5.43 (from 7.12.1) | `dlmf_3_5_43` (`IsEquivalent`) | `Asymptotics.isEquivalent_of_tendsto_one` |
| 3.5.44 (`ζ = λ²t`), `c > 0` | `dlmf_3_5_44`, `erfcPhase` | |
| "saddle point at `t = 1`" | `erfcPhase_saddle`, `hasDerivAt_erfcPhase` | `Complex.hasStrictDerivAt_cpow_const` |
| "steepest descent path `ℑ(t − 2√t) = 0`, … `r = sec²(½θ)`" | `erfcPhase_im_eq_zero_iff` (`0 < \|θ\| < π`), `im_erfcPhase_polar`, `cpow_half_polar`, `erfcPath`, `erfcPathDeriv`, `hasDerivAt_erfcPath`, `erfcPhase_erfcPath` (`t − 2√t = −1 − tan²(θ/2)`) | `Complex.log_exp` |
| 3.5.45 | `dlmf_3_5_45` (`θ = 2 arctan s`, `integral_erfcPathIntegrand`; `integral_exp_div_one_add_sq`), `dlmf_3_5_45_path` (the integral of 3.5.44 along the steepest descent path), `erfcPathIntegrand`, `erfcPath_integrand_eq`, `abs_mul_exp_neg_sq_le`. The deformation of the vertical path by Cauchy's theorem is not formalized (both sides are proved equal to `erfc λ`) | `Real.arctan_tan`, `intervalIntegral.integral_comp_neg` |
| "extended as a periodic `C^∞` function … the trapezoidal rule is exceptionally efficient" | `erfcPathExt`, `contDiff_erfcPathExt`, `periodic_erfcPathExt`, `erfcPathExt_eq`, `erfcPathExt_pi`, `integral_erfcPathExt`, `erfcPath_trapError_isBigO` (`O(hᵏ)` for all `k`, via 3.5.4) | `expNegInvGlue.contDiff` |
| Table 3.5.20 (`λ = 10`) | `erfcTrap`, `dlmf_table_3_5_20_nodes`, `sum_Icc_even`, `dlmf_table_3_5_20` (rows `h = 0.15, 0.10` correct), **erratum** `dlmf_table_3_5_20_erratum` (rows `h = 0.25, 0.20`: last digit), `dlmf_table_3_5_20_n` (`n = 5, 6, 8, 11`), `dlmf_table_3_5_20_erfc` ("all digits … in the final row are correct"); certificates `expEncl_sound`, `cosEncl_sound`, `gEncl_sound`, `trapEncl_sound`, `count_sound`, `erfcEncl_sound` (7.12.1, 20 terms) | `Real.exp_bound`, `Complex.exp_bound`, `Real.pi_gt_d20`, `Real.pi_lt_d20` |
| Gil et al. (2001, 2003b), Scorer functions (§9.12) | Not formalized (references) | |
| "If `f` is meromorphic, with poles near the saddle point, then the foregoing method can be modified" | Not formalized (prose) | |
| 3.5.46 (Hilbert transform as principal value, §1.14(v)) | `dlmf_3_5_46` (the limits of `(1/π)(∫_{x−R}^{x−ε} + ∫_{x+ε}^{x+R}) f(t)/(t − x) dt` give `hilbert f x`) | |
| Kress and Martensen (1970) | Not formalized (reference) | |
| Hankel (§10.22(v)), Kontorovich–Lebedev (§10.43(v)), Mellin (§1.14(iv)) transforms | Not formalized here (pointers) | Kontorovich–Lebedev: `dlmf_10_43_31_a`, `dlmf_10_43_31_b` |

### §3.5(x) Cubature Formulas (`Azurite/Texts/DLMF/Chapter3/Section5Cubature.lean`, `Section5CubatureTable.lean`, `Section5MonteCarlo.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.5.47 (disk `D`: `x² + y² ≤ h²`) | `dlmf_3_5_47`, `diskRem`, `diskSet`, `cubSum`, `cubRem`; area `volume_diskSet` (`πh²`); moments `integral_diskSet_mono` (polar coordinates), `trigMom`, `trigMom_odd_left`, `trigMom_odd_right`, `trigMom_swap`, `trigMom_eq_thetaQ` | `integral_comp_polarCoord_symm`, `setIntegral_prod_mul`, `integral_sin_pow`, `Function.Periodic.intervalIntegral_add_eq` |
| 3.5.48 (square `S`: `\|x\|, \|y\| ≤ h`) | `dlmf_3_5_48`, `squareRem`, `squareSet`, `volume_squareSet` (`4h²`), `integral_squareSet_mono` | `integral_pow` |
| Meaning of `R = O(hᵏ)` | `cubRem_le_of_exact` (exact on monomials of degree `< k` ⇒ `\|R\| ≤ Chᵏ` for `f ∈ Cᵏ`, `0 < h ≤ 1`), `multilinear_diag_eq`, `prod_coord`, `diskRem_isBigO`, `squareRem_isBigO` | `map_add_eq_sum_add_integral_iteratedFDeriv`, `ContinuousMultilinearMap.map_sum`, `ContinuousMultilinearMap.map_smul_univ` |
| Table 3.5.21 (all seven rules; last square row with the V1.0.7 corner correction) | `diskRule1`–`diskRule4`, `squareRule1`–`squareRule3`; exactness `diskRule1_exact`, …, `squareRule3_exact`; node bounds `*_nodes`; `dlmf_table_3_5_21_disk1`, `_disk2` (`O(h⁴)`), `_disk3`, `_disk4` (`O(h⁶)`), `_square1`, `_square2` (`O(h⁴)`), `_square3` (`O(h⁶)`). All entries correct | |
| Cools (2003), Stroud (1971) | Not formalized (references) | |
| "Monte Carlo … error of order `1/√N`, independently of the dimension" | `mcMean`, `integral_mcMean` (unbiased), `variance_mcMean` (`σ²/N`), `sqrt_variance_mcMean` (`σ/√N`), `dlmf_3_5_x_monteCarlo` (`P(\|mean − m\| ≥ ε) ≤ σ²/(Nε²)`, any probability space) | `ProbabilityTheory.IndepFun.variance_sum`, `ProbabilityTheory.meas_ge_le_variance_div_sq` |
| Importance sampling ("points … sampled from a probability distribution"); Davis–Rabinowitz, Schürer (2004) | Not formalized (prose, references) | |

## Section 3.6

### §3.6(i) Introduction (`Azurite/Texts/DLMF/Chapter3/Section6.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.6.1 (`n ∈ ℤ`) | `diffLHS` | |
| 3.6.2 (`Δw_{n−1} = wₙ − w_{n−1}`, `Δ²w_{n−1} = Δwₙ − Δw_{n−1}`) | `dlmf_3_6_2`, `dlmf_3_6_1_iff_3_6_2` | `fwdDiff` |
| homogeneous / inhomogeneous | `IsHomogeneousDiff` | |
| "problems of severe instability often arise" | Made precise in §3.6(ii) | |

### §3.6(ii) Homogeneous Equations (`Azurite/Texts/DLMF/Chapter3/Section6.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.6.3, "given `w₀`, `w₁` … computed recursively for `n = 2, 3, …`" (`aₙ ≠ 0`) | `IsRec3`, `fwdRec`, `fwdRecPair`, `dlmf_3_6_3_forward` (existence and uniqueness), `IsRec3.eq_of_eq` | |
| "small multiples of `wₙ` and of an independent solution `gₙ`" | `IsRec3.eq_comb` (two solutions with nonzero Casoratian span all solutions), `casoratian` (§2.9) | |
| "of little consequence if the wanted solution is growing … at least as fast" | `dlmf_3_6_ii_forward_stable` (`\|gₙ/wₙ\| ≤ M` ⇒ relative error `≤ \|ε\| M`) | |
| 3.6.4, recessive (minimal, distinguished) solutions | `IsRecessiveWrt`, `IsRecessive`, `casoratian_ne_zero_of_recessive` | |
| "unique except for a constant factor" | `dlmf_3_6_4_unique` | `tendsto_norm_inv_nhdsNE_zero_atTop` |
| "the computations are unstable" | `dlmf_3_6_ii_forward_unstable` (relative error `→ ∞`) | |
| backward recursion (`cₙ ≠ 0`) from `w_N`, `w_{N+1}` | `bwdRec`, `bwdRecPair`, `dlmf_3_6_3_backward` (existence and uniqueness of `w_{N−1}, …, w₀`) | |
| "the unwanted multiples of `gₙ` now decay in comparison with `wₙ`" | `bwdPerturbed`, `bwdPerturbed_isRec3`, `bwdPerturbed_start`, `dlmf_3_6_ii_backward_stable` | |
| starting values from asymptotic expansions (§2.9); §§3.6(iii), 3.6(v) | Not formalized (pointers) | |

### §3.6(iii) Miller's Algorithm (`Azurite/Texts/DLMF/Chapter3/Section6Miller.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| (needed) Casoratian of two solutions | `IsRec3.casoratian_succ` (`aₙCₙ = cₙC_{n−1}`), `IsRec3.casoratian_ne_zero` | |
| trial values `w_N = 1`, `w_{N+1} = 0`, backward recursion; "the original components of the unwanted solution `gₙ` die away" | `millerTrial`, `millerZ`, `millerTrial_eq` (trial solution `= zₙ/z_N`, `zₙ = wₙ − (w_{N+1}/g_{N+1})gₙ`), `tendsto_millerZ` | |
| normalizing factor `Λ` = true `w₀` / trial value | `millerNorm`, `dlmf_3_6_iii_miller` (convergence for every fixed `n`, `w₀ ≠ 0`) | |
| 3.6.5 `∑ λₙwₙ = 1` | `millerSumNorm`, `dlmf_3_6_iii_miller_sum` (convergence when `(w_{N+1}/g_{N+1})∑_{k≤N} λₖgₖ → 0`; no condition on `w₀`) | `HasSum.tendsto_sum_nat` |
| repetition with higher `N` until agreement; references (Wimp, Gautschi, Olver, Gil et al.), continued fractions | Not formalized (algorithmic loop, references) | |

### §3.6(iv) Inhomogeneous Equations (`Azurite/Texts/DLMF/Chapter3/Section6Inhom.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.6.1 with `aₙcₙ ≠ 0` | `IsRec3Inh`, `IsRec3Inh.add_hom`, `IsRec3Inh.sub` | |
| forward (backward) recursion stable if `wₙ` grows (decays) at least as fast as any complementary function | `dlmf_3_6_iv_forward_stable`, `dlmf_3_6_iv_backward_stable` | |
| 3.6.6; "computation of `wₙ` by forward recursion is unstable" | `dlmf_3_6_iv_forward_unstable` | |
| "if … `fₙ/wₙ → 0` … backward recursion is unstable as well" | `dlmf_3_6_iv_backward_unstable` | `tendsto_norm_inv_nhdsNE_zero_atTop` |
| "two independent solutions `fₙ` and `gₙ` of the corresponding inhomogeneous equation (the complementary functions)" | **Erratum**: complementary functions solve the *homogeneous* equation (`IsRec3 a b c f`); see `docs/dlmf_errata.md` | |
| 3.6.7 (tridiagonal system, §3.2(ii)) | `IsBVSol`, `dlmf_3_6_7` (equivalence with `tridiag` of 3.2.7), `tridiag_mulVec_row`, `triEntry_split` | |
| "as `N → ∞` with `n` fixed, `wₙ^{(N)} → wₙ`" | `dlmf_3_6_iv_boundary` (solvable for large `N`; convergence), `bvH`, `bvH_isRec3`, `eq_mul_bvH_of_zero`, `dlmf_3_6_iv_wanted_unique` | `Classical.epsilon_spec` |
| Olver (1967a) | Not formalized (reference) | |

### §3.6(v) Olver's Algorithm (`Azurite/Texts/DLMF/Chapter3/Section6Olver.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| `pₙ`: 3.6.3 with `p₀ = 0`, `p₁ = 1` by forward recurrence | `olverP`, `olverP_isRec3` | |
| 3.6.8 (`e₀ = w₀`); "equivalent to forward elimination" | `olverE`, `dlmf_3_6_8`, `olverE_eq` (`eₙ = p_{n+1}wₙ − pₙw_{n+1}` for every solution of 3.6.1) | |
| 3.6.9 | `dlmf_3_6_9` (the test is eventually passed when the terms `eₙ/(pₙp_{n+1})`, `1 ≤ n ≤ M`, are nonzero); its meaning: `olver_series` (`wₙ/pₙ = ∑_{k≥n} e_k/(p_kp_{k+1})`), `olver_div_sub`, `olver_error` (error `pₙ(w_N/p_N)` = `pₙ` × tail of the series) | `Finset.exists_mem_eq_inf'` |
| 3.6.10 from `w_N = 0`; "back substitution" | `olverWAux`, `olverW`, `dlmf_3_6_10`, `olverW_eq` (`wₙ − (w_N/p_N)pₙ`), `olverW_isBVSol` (solves 3.6.7) | |
| convergence; "applicable equally to the recessive solution of 3.6.3 or … 3.6.1 under §3.6(iv)" | `dlmf_3_6_v_tendsto`, `olver_tendsto_div`, `dlmf_3_6_v_inhom`, `dlmf_3_6_v_recessive` | |
| "to a prescribed relative accuracy `ε`" | Not formalized: 3.6.9 estimates the tail by its first term (heuristic; error analyses in Olver (1967a), Olver and Sookne (1972), Wimp (1984)) | |
| "to a prescribed relative accuracy `ε`" | `dlmf_3_6_9_one_step` (3.6.9 bounds the next change by `ε|pₙ| min_m |eₘ/(pₘp_{m+1})|`), `dlmf_3_6_9_relative` (relative change `≤ ε` when the terms `eₛ/(pₛp_{s+1})` are nonnegative reals); the error of `wₙ^{(N)}` itself is `pₙ ∑_{s≥N} eₛ/(pₛp_{s+1})` (`olver_5_01`), estimated by 3.6.9 through its first term (heuristic; strict bounds: `olver_10_07`) | |
| error analyses, Olver (1967a) §§4–5, 7 (`Section6OlverError.lean`) | (4.09)–(4.12) `olver_4_09`, `olver_4_10`, `olver_4_11`, `olver_4_12`; truncation error (5.01)–(5.04) `olverTrunc`, `olver_5_01`, `olver_5_03`, `olver_5_04`, `olverT`, `olver_partial_sum`; rounding errors (7.01) `olver_7_01`, `olverP_div_tendsto`, (7.02) `olver_7_02`, back-substitution factor `pᵣ/pₛ` `olver_backsub_propagation` | `Filter.Tendsto.limUnder_eq` |
| more general normalizing condition, Olver (1967a) §§9–10 (`Section6OlverGeneral.lean`) | (9.01)–(9.04) `NormSum`, `olver_9_04` (existence and uniqueness), `eq_comb_of_range`; (9.05)–(9.07) `IsGenBVSol`; (9.10)–(9.14) `genP`, `genQ`, `genE`, `olver_9_10`, `olver_9_14`; Theorem 2 `olver_theorem_2`; bounds (10.02) `olver_10_02`, (10.03)–(10.04) `IsRhoBound`, `olver_10_04`, `olver_10_03`, (10.05)–(10.06) `olver_10_06`, `olver_eta_N`, (10.07)–(10.10) `olverGenBound`, `olver_10_07`, `norm_sub_le_tsum_of_steps` | `Filter.Tendsto.div_atTop`, `not_tendsto_atTop_of_tendsto_nhds`, `Finset.prod_Ico_consecutive`, `HasSum.tendsto_sum_nat` |
| Olver (1967a) §8 (Miller/Shintani as backward elimination), §11 (alternative method, first-order error decomposition), examples; Olver and Sookne (1972), Wimp (1984) | Not formalized | |
| examples | See §3.6(vi) | |

### §3.6(vi) Examples (`Azurite/Texts/DLMF/Chapter3/Section6Examples.lean`, `Section6Weber.lean`, `Section6WeberTable.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.6.11 (satisfied by `Jₙ(1)`) | `besA`, `besB`, `besC`, `besJ1`, `dlmf_3_6_11` (from `BZ.besselJNat_recurrence`) | |
| 3.6.12 | `dlmf_3_6_12`, `abs_besselJNat_one_sub_le`, `tendsto_besselJNat_one`, `besselJNat_zero_one_pos` | `Stirling.factorial_isEquivalent_stirling` |
| 3.6.13 (`Yₙ(1)`) | **`dlmf_3_6_13`** (with the missing minus sign), `dlmf_3_6_13_erratum` (`Section6BesselY.lean`; 2026-12-31); dominance also `dlmf_3_6_vi_dominant`, `besselJ_isRecessive` | 10.19.2; errata |
| "`Yₙ(1)` is dominant … `Jₙ(1)` is recessive"; backward recursion by Miller's or Olver's algorithm | `besP`, `besP_ge`, `olverP_bes`, `besJ1_isRecessive`, `dlmf_3_6_vi_dominant`, `dlmf_3_6_vi_miller`, `dlmf_3_6_vi_olver` | |
| 11.10.2 (used), 3.6.14 | `weberE`, `abs_weberE_le`, `weberE_rec`, `weberD`, `weberW`, `dlmf_3_6_14` | `intervalIntegral.integral_eq_sub_of_hasDerivAt` |
| 3.6.15, 3.6.16 | `weberE_expansion` (`π𝐄ₙ(1) = 1/(n−1) − (−1)ⁿ/(n+1) + O(n⁻³)`, explicit), `dlmf_3_6_15`, `dlmf_3_6_16` | |
| "intermediate … ; the conditions for Olver's algorithm are satisfied" | `dlmf_3_6_vi_weber_intermediate`, `weberE_lower`, `tendsto_weberW_div_olverP`, `dlmf_3_6_vi_weber_olver` | |
| `𝐄₀(1) = −0.56865 663` from the Maclaurin series (§11.10(iii)) | `weberE_zero_one`, `weberE0Term`, `hasSum_weberE0Term`, `integral_sin_sin_mem`, `dlmf_table_3_6_1_E0` | `intervalIntegral.hasSum_integral_of_dominated_convergence`, `integral_sin_pow_odd`, `Real.hasSum_sin` |
| "The least value of `N` that satisfies (3.6.9) is found to be 16" | `dlmf_table_3_6_1_N` | |
| Table 3.6.1 (`pₙ`, `eₙ`, `eₙ/(pₙp_{n+1})`, `wₙ`) | `table361`, `dlmf_table_3_6_1` (all 64 printed entries correctly rounded results of the computation); `besS`, `olverE_weber`, `olverW_eq_sum`, `olverW_zero_eq`, `encAB`, `encMul`, `RoundsSig`, `rsum` | `Real.pi_gt_d20`, `Real.pi_lt_d20` |
| "The values of `wₙ` for `n = 1, 2, …, 10` are the wanted values of `𝐄ₙ(1)`" | `dlmf_table_3_6_1_wanted` (`n = 2, …, 10`), `trueEnc`, `trueEnc_sound`; **erratum** `dlmf_table_3_6_1_erratum_w1` (`n = 1`) | |
| "for `n > 10` … the underlined digits are in error" | `dlmf_table_3_6_1_digits` (`n = 11–14` consistent with the half-unit criterion; **erratum** at `n = 15`) | |
| Gil et al., references | Not formalized | |

### §3.6(vii) Linear Difference Equations of Other Orders (`Azurite/Texts/DLMF/Chapter3/Section6Other.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.6.17 | `IsRec1`, `rec1H`, `rec1H_isRec1`, `rec1H_ne_zero`, `IsRec1.eq_mul_rec1H`, `IsRec1.sub` | |
| "in the inhomogeneous case it may sometimes be necessary to recur backwards to achieve stability" | `rec1Back`, `rec1Back_spec`, `rec1_eq_of_end`, `rec1Back_eq`, `dlmf_3_6_17_backward`, `dlmf_3_6_17_forward_unstable`, `dlmf_3_6_17_unique` | |
| 3.6.18 | `IsRecK`, `IsRecKUpTo`, `isRecK_two_iff` (3.6.1 is `k = 2`) | |
| "or for systems of `k` first-order inhomogeneous equations" | `companionStep`, `dlmf_3_6_18_system` | |
| "`k − ℓ` conditions … at the beginning …, and `ℓ` conditions at the end" | `IsBVk` | |
| "forward and backward recursion … the special cases `ℓ = 0` and `ℓ = k`" | `recKState`, `recKFwd`, `recKState_eq`, `dlmf_3_6_18_forward`, `recK_eq_of_init`, `dlmf_3_6_vii_ell_zero`; `revA`, `revD`, `recKBwd`, `recK_eq_of_end`, `dlmf_3_6_18_backward`, `dlmf_3_6_vii_ell_k` | |
| "`ℓ` … depends on the asymptotic behavior of the wanted solution" | Prose (see §3.6(ii), 3.6.17 above for `k = 1, 2`) | |
| Gautschi (1997b), Wimp (1984), Cash and Zahar (1994), Lozier (1980) | Not formalized | |

## Section 3.7

### §3.7(i) Introduction (`Azurite/Texts/DLMF/Chapter3/Section7.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.7.1 (`f`, `g`, `h` analytic in a domain `D`) | `IsInhomSolution` (§1.13(iii)); homogeneous case `dlmf_3_7_1_homogeneous` (= `IsODESolution`) | |
| §1.13, §2.7, Ascher–Petzold (1998), Hairer et al. (1993), Iserles (1996) | Not formalized (pointers) | |

### §3.7(ii) Taylor-Series Method: Initial-Value Problems (`Azurite/Texts/DLMF/Chapter3/Section7.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.7.2 | `dlmf_3_7_2` (for every solution in `D`) | `iteratedDeriv_succ` |
| 3.7.3, 3.7.4 | `taylorFG`, `taylorF`, `taylorG`, `taylorH`, `dlmf_3_7_3`, `dlmf_3_7_4` (also for `s = 1`); `taylorFG_differentiableOn`, `taylorH_differentiableOn`, `taylorH_zero` | |
| 3.7.6–3.7.9 | `taylorA`, `taylorB`; convergence for `\|τ\| < R` with `B(z, R)` in the domain of analyticity `dlmf_3_7_8_9` (sums are solutions with data `(1, 0)`, `(0, 1)`, `(0, 0)`), `hasSum_taylor_sol`, `isSCDomain_ball`, `infty_mem_closure_ray`, `taylorB_zero` | `Complex.hasSum_taylorSeries_on_ball` |
| 3.7.5 | `dlmf_3_7_5`, `odeState`, `odeState_succ` | |
| "`τⱼ = z_{j+1} − zⱼ`, `j = 0, 1, …, P`" | **Erratum** (`j ≤ P − 1`; `z_{P+1}` does not exist): `IsTaylorPath`, `taylorPath` | |
| Partition `z₀ = a, …, z_P = b` of the path 𝒫; successive application of 3.7.5 | `IsTaylorPath`, `IsTaylorPath.mem`, `taylorPath`, `dlmf_3_7_ii_exact` | |
| "computed in a stable manner … grows in magnitude at least as fast as all other solutions" | `taylorPath_sub` (errors propagate as homogeneous solutions), `dlmf_3_7_ii_forward_stable` (relative error `≤ C ∑` relative step errors) | |
| "decaying at least as fast … reverse the labeling … initial values `w(b)` and `w′(b)`" | `dlmf_3_7_ii_backward_stable` | |

### §3.7(iii) Taylor-Series Method: Boundary-Value Problems (`Azurite/Texts/DLMF/Chapter3/Section7BVP.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "rate of growth … intermediate to that of two other solutions. (This can happen only for inhomogeneous equations.)" | `exists_dep_three`, `dlmf_3_7_iii_hom_not_intermediate`; inhomogeneous example `dlmf_3_7_iii_inhom_intermediate` (`w″ − w = −1`, `posRealRay`, `tendsto_exp_neg_posRealRay`) | `Matrix.exists_mulVec_eq_zero_iff` |
| "solve the set of equations (3.7.5) simultaneously for `j = 0, 1, …, P`" | **Erratum** (`j ≤ P − 1`): `bandAP_mulVec_eq_iff` | |
| 3.7.10 | `stepA`, `stepB`, `bandAP` (block indices `Fin P × Fin 2`, `Fin (P + 1) × Fin 2`), `bandAP_mulVec`, `finProdFinEquiv_two` (flat order) | `finProdFinEquiv` |
| 3.7.11, 3.7.12 | `bandW`, `bandB` | |
| 3.7.13 | `dlmf_3_7_13`, `dlmf_3_7_13_flat` | `Matrix.submatrix_mulVec_equiv` |
| 3.7.14; "the remaining two equations are supplied by boundary conditions" | `IsBC`, `dlmf_3_7_13_14` (3.7.13 + 3.7.14 ⟺ values of a solution of the boundary-value problem) | |
| "`β₀ = β₁ = 0` … can readily be made tridiagonal by annihilating the elements of `𝐀_P` that lie below the main diagonal and its two adjacent diagonals" | `triState`, `triMult`, `bvpA`, `bvpB`, `bvpC`, `bvpF`, `TriRow`, `bvp_tridiagonal`, `block_iff`, `triRow_odd`, `triRow_even`, `triRows_iff`, `bvpX`, `triState_bvpX`, `dlmf_3_7_iii_tridiag_of_sol`, `dlmf_3_7_iii_sol_of_tridiag` | |
| "solved by the method of §3.2(ii), if the differential equation is homogeneous" | `dlmf_3_7_iii_solve` (any `h`; nonvanishing pivots `d_j` of 3.2.10), `three_term_of_tridiag`, `triEntry_mul_split` | |
| "or by Olver's algorithm (§3.6(v)) … especially useful if the endpoint `b` … is at `∞`" | Not formalized (the reduced system is not of the second-order form 3.6.7; see §3.6(v)) | |
| Parallelism remark; Olde Daalhuis–Olver (1998), Lozier–Olver (1993), Ascher et al. (1995) | Not formalized (prose, references) | |

### §3.7(iv) Sturm–Liouville Eigenvalue Problems (`Azurite/Texts/DLMF/Chapter3/Section7SL.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.7.15, 3.7.16 (finite `[a, b]`, `q` continuous on `[a, b]`) | `IsDirichletEigenfunction`, `IsDirichletEigenvalue`; shooting solution `slQ`, `slClamp`, `slV`, `slUL`, `slUDL`, `slU`, `slUD`, `slUL_spec`, `slUL_eq_slU`, `continuous_slU`, `isPruferData_slU`, `ode2_eq_zero_Icc` | `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right` |
| Prüfer angle (proof device) | `pruferRate`, `prufer`, `IsPruferData` (`prufer_S`, `sin_prufer_eq_zero_iff`, `rate_eq`, `rate_of_zero`, `prufer_lt_of_zero`, `prufer_pos`, `prufer_add_pi_le`), comparison `prufer_compare_core`, `prufer_le_of_le`, `prufer_lt_of_lt`; `isPruferData_sin`, `prufer_sin_ge`; `eventually_lt_right_of_hasDerivAt`, `eventually_lt_left_of_hasDerivAt`, `sinc_mul_self`, `sin_add_mul_sin_sub` | `Real.sinc`, `continuous_sinc` |
| "The eigenvalues `λ_k` are simple" | `eq_mul_slU`, `isDirichletEigenvalue_iff`, `isDirichletEigenfunction_slU`, `exists_slU_ne_zero`, `dlmf_3_7_iv_simple` | |
| 3.7.17 | `dlmf_3_7_17` (`Λ 0 < Λ 1 < ⋯ → ∞` are all the eigenvalues), `slTheta`, `isDirichletEigenvalue_iff_sin`, `slTheta_strictMono`, `continuous_slTheta`, `slTheta_pos`, `exists_slTheta_lt_pi`, `exists_slTheta_ge` | `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous` |
| Infinite intervals ("with limits taken in 3.7.16") | **Erratum**: `dlmf_3_7_iv_infinite_no_eigenvalue` (`q = 0` on `(0, ∞)`: no eigenvalues), `eq_zero_of_tendsto_mul` | |
| `q` piecewise continuous | Not formalized (continuous `q` only) | |
| Discretization by 3.7.13: tridiagonal, entries polynomials in `λ`; compare §3.2(vi); step size; Pryce (1993) | Not formalized (method description; the entries are polynomials only after truncating 3.7.8) | |

### §3.7(v) Runge–Kutta Method (`Azurite/Texts/DLMF/Chapter3/Section7RK.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| Jets (proof device) | `IsJet`, `jpoly`, `eval_isBigO_of_coeff`, `pow_isBigO_pow`, `IsJet.congr`, `.congr_fun`, `.add`, `.sub`, `.const_mul`, `.sum`, `.const`, `.id`, `.mono`, `.mul` (`jmul`), `.pow` (`jpow`), `.mul_id` (`jshift`), `.integral` (`jinteg`), `.isBigO_id`, `isJet_zero_of_continuous`, `isBigO_of_isJet_zero` | `Polynomial.X_pow_dvd_iff` |
| Taylor's formula with `O(‖v‖⁴)` remainder, in coordinates | `taylor3_isBigO`, `taylorCoeff2`, `diag_eq_sum`, `taylorCoeff2_zero`, `taylor3_coord`; three variables `coord3`, `coordVec3`, `prod_coord3`, `card_filter3`, `multilinear_diag_eq3`, `wordFiber`, `taylorCoeff3`, `diag_eq_sum3`, `taylor3_coord3` | `map_add_eq_sum_add_integral_iteratedFDeriv` |
| Composition of jets with `f` | `compJet`, `compC`, `compJet_eq`, `IsJet.comp_taylor`; `compJet3`, `compC3`, `compJet3_eq`, `IsJet.comp_taylor3` | |
| 3.7.18, 3.7.19 | `rkK1`, `rkK2`, `rkK3`, `rkK4`, `rk4Step`, `dlmf_3_7_18` (`f ∈ C⁴`) | |
| "The order estimate `O(h⁵)` holds if the solution `w(z)` has five continuous derivatives" | **Erratum**: `dlmf_3_7_v_erratum` | |
| 3.7.20, 3.7.21 | `nysK1`, `nysK2`, `nysK3`, `nysK4`, `nysW`, `nysWD`, `nystrom_isBigO`, `dlmf_3_7_20_w` (`w`-update as printed) | |
| 3.7.21 `k₃` | **Erratum** (`⅛hk₁`, not `⅛hk₂`): `dlmf_3_7_21_erratum`, `not_isBigO_pow_of_le`; corrected `nysK3'`, `dlmf_3_7_20` | |
| Method remarks; Butcher (1987), Dekker–Verwer (1984), Hairer et al. (1993), Hairer–Wanner (1996) | Not formalized (prose, references) | |

## Section 3.8

### §3.8(i) Introduction (`Azurite/Texts/DLMF/Chapter3/Section8.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.8.1; simple zeros; multiplicity `m` | `IsZeroOfMultiplicity`, `isZeroOfMultiplicity_one_iff`, `IsZeroOfMultiplicity.root` | |
| "compare §1.10(i)" | `isZeroOfMultiplicity_iff_isZeroOfOrder`, `isZeroOfMultiplicity_iff_analyticOrderAt` | `analyticOrderAt` |
| 3.8.2 (fixed points) | `dlmf_3_8_2` | `Function.IsFixedPt` |
| 3.8.3 (order `p`) | `HasConvOrder`, `convIndices`, `HasConvOrder.mono` | |
| Linear, quadratic, cubic convergence | `IsLinearConv`, `IsLinearConv.tendsto`, `IsQuadraticConv`, `IsCubicConv` | |
| Strict inequality in 3.8.3 | **Imprecision**: `not_mem_convIndices_const` | |
| "`p` is the largest of the possible set of indices" | **Imprecision**: `slowSeq`, `slowSeq_hasConvOrder`, `slowSeq_not_two`, `tendsto_slowSeq`, `dlmf_3_8_3_no_largest` | `tendsto_pow_const_div_const_pow_of_one_lt` |
| Local convergence | `ConvergesLocally`, `convergesLocally_of_contract` | |

### §3.8(ii) Newton's Rule (`Azurite/Texts/DLMF/Chapter3/Section8Newton.lean`, `Section8NewtonExample.lean`, `Section8NewtonTable.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.8.4 | `newtonStep` | |
| "If `ζ` is a simple zero, then the iteration converges locally and quadratically" | `newton_sq_estimate`, `newton_simple_zero_ball`, `dlmf_3_8_ii_simple` (`f′` Lipschitz), `dlmf_3_8_ii_simple_of_contDiffAt` (real `C²` or complex analytic), `newton_eventually_quadratic` | `ContDiffAt.exists_lipschitzOnWith`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` |
| "For multiple zeros the convergence is linear … quadratic convergence can be restored by multiplying … by `m`" | `newtonStepMul`, `deriv_eq_of_factor`, `newton_error_of_factor`, `dlmf_3_8_ii_multiple` (linear, ratio `→ (m − 1)/m`, no order `p > 1`; modified rule quadratic), `exists_factor_of_multiplicity` | |
| Real functions, condition (a) | `dlmf_3_8_ii_a`, `newton_real_step`, `newton_real_monotone`, `deriv_sign_const`, `exists_deriv_eq_div_of_zero`, `contDiffAt_two_facts` | `exists_deriv_eq_slope` |
| Condition (b) | `dlmf_3_8_ii_b` (sign conditions on the closed interval `[x₀, x₁]`) | |
| Example: 3.8.5 | `tanExF`, `exPhi`, `hasDerivAt_exF`, `deriv_exF`, `deriv2_exF`, `dlmf_3_8_5` | `Real.hasDerivAt_tan` |
| "The first positive zero of `f(x)` lies in the interval `(π, 3π/2)`" | `exF_strictAntiOn`, `exF_ne_zero_of_mem_Ioc`, `dlmf_3_8_ii_example_zero` (`ζ` to 13 decimals) | `Real.lt_tan` |
| Convergence from `x₀ = 4.65`; Table 3.8.1 | `exF_newton_converges`, `dlmf_table_3_8_1`; **erratum** `x₁ … x₅`; certificate `sinSumQ`, `cotLo`, `cotHi`, `cot_mem`, `cot_antitone`, `cotEnclX`, `phiEncl`, `phiEncl_sound`, `tabEncl`, `tab_correct_check`, `tab_wrong_check` | `Real.pi_gt_d20`, `Real.pi_lt_d20` |
| "When `x₀ ≤ 4.2875` or `x₀ ≥ 4.7125` … does not converge" | **Erratum** (`x₀ = 2.25` converges): `dlmf_3_8_ii_example_erratum`; the `x₀ ≥ 4.7125` part not formalized | |
| "faster when we use instead `f(x) = x cos x − sin x`" | `exG`, `exG_eq`, `newtonStep_exG` (Newton map `x + cot x − 1/x`); speed and interval claims not formalized | |

### §3.8(iii) Other Methods (`Azurite/Texts/DLMF/Chapter3/Section8Other.lean`, `Section8Secant.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| Bisection: "If `f(a)f(b) < 0` … `[a, b]` contains one or more zeros"; bisection; slow (linear) convergence | `bisectStep`, `bisectStep_spec`, `bisect_iter`, `dlmf_3_8_iii_bisection` (error `≤ (b − a)/2ⁿ`) | `tendsto_atTop_ciSup` |
| "All zeros … can be computed to any predetermined accuracy" | **Imprecision**: `dlmf_3_8_iii_bisection_misses` | |
| Kaufman and Lenker (1986), Nievergelt (1995) | Not formalized | |
| 3.8.6; inverse linear interpolation (§3.3(v)) | `rfPoint`, `dlmf_3_8_6`, `rfPoint_interp` | |
| Regula falsi: "We continue with `x₂` and either `x₀` or `x₁` …" | `rfStep`, `rfPoint_mem`, `rfStep_bracket` | |
| "The convergence is linear" | `dlmf_3_8_iii_regula_falsi` (strictly convex `f`: fixed endpoint, ratio `→ 1 − f′(ξ)(b − ξ)/f(b) ∈ (0, 1)`, no order `p > 1`), `not_mem_convIndices_of_ge` | `StrictConvexOn.lt_slope_of_hasDerivAt`, `StrictConvexOn.slope_lt_of_hasDerivAt` |
| Secant method: "converges locally with order of convergence `p = ½(1 + √5)`" | `rolle_three`, `slopeAt`, `dd2_mvt`, `secant_error`, `secantStep`, `secX`, `secX_succ`, `secant_consts`, `secant_local`, `tendsto_of_contract_rec`, `secant_order` (order exactly `φ` for `f″(ξ) ≠ 0`), `dlmf_3_8_iii_secant` | `exists_hasDerivAt_eq_zero`, `Real.goldenRatio` |
| "its numerical efficiency is ultimately higher than that of Newton's method" | `secant_efficiency` (`√2 < φ`) | |
| "the first approximation `x₂` may be outside `[x₀, x₁]`" | `secant_outside` | |
| 3.8.7 (Steffensen); "converges locally and quadratically for both `ℝ` and `ℂ`" | `steffStep`, `lip_taylor`, `steffStep_eq`, `dlmf_3_8_7`, `dlmf_3_8_7_of_contDiffAt`; **imprecision** (`φ′(ζ) ≠ 1` needed) `dlmf_3_8_7_erratum` | |
| Le (1985) | Not formalized | |
| Eigenvalue methods (zeros of orthogonal polynomials as eigenvalues of tridiagonal matrices, §3.5(vi)); Gil et al., Grad–Zakrajšek, Ikebe, Ball | See §3.5(vi) (`Section5Eigen`); references not formalized | |

### §3.8(iv) Zeros of Polynomials (`Azurite/Texts/DLMF/Chapter3/Section8Poly.lean`, `Section8Bairstow.lean`, `Section8AbelRuffini.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.8.8: `n` zeros in `ℂ` counting multiplicity | `dlmf_3_8_8` (card of roots, `aₙ ∏ (z − ζ)`, multiplicities sum to `n`); `rootMultiplicity_eq_iff_isZeroOfMultiplicity` (§3.8(i) multiplicity), `iteratedDeriv_polyEval` | `IsAlgClosed.card_roots_eq_natDegree`, `C_leadingCoeff_mul_prod_multiset_X_sub_C`, `lt_rootMultiplicity_iff_isRoot_iterate_derivative` |
| "Explicit formulas … if `n ≤ 4`; see §§1.11(iii) and 4.43" | `dlmf_3_8_iv_radicals` (coefficients by radicals ⇒ zeros by radicals), `dlmf_3_8_iv_radicals_rat`; `quadratic_rad`, `cubic_rad`, `quartic_rad` (from 1.11.11–1.11.20), `IsRad`, `rad_mem`; §4.43 not formalized (Chapter 4) | `solvableByRad`, `solvableByRad.rad_mem` |
| "No explicit general formulas exist when `n ≥ 5`" | `dlmf_3_8_iv_abel_ruffini` (degree `n` over `ℚ` with a zero not by radicals); vendored `Section8AbelRuffini` (Mathlib Archive, `x⁵ − 4x + 2`) | `isSolvable_gal_of_irreducible` |
| Deflation via Horner (§1.11(i)); final iteration on `p` | `dlmf_3_8_iv_deflation` (`p = (z − ζ)q`, `deg q = n − 1`, roots `ζ ::ₘ roots q`, zeros of `q` are zeros of `p`) | `roots_mul` |
| Example `z⁴ − 1`: zeros `±1, ±i`; 3.8.9 | `quartEx`, `dlmf_3_8_iv_example`, `dlmf_3_8_9`, `dlmf_3_8_iv_example_converges` (monotone, quadratic from `1.5`) | |
| Table 3.8.2 | `dlmf_table_3_8_2`, `tab382`, `tab382_check` (`decide +kernel`); **erratum** `z₅` | |
| 3.8.10 (Bairstow `qⱼ`, `rⱼ`) | `bairAux`, `bairSeq`, `bairSeq_rec`, `bairSeq_rec_all`, `bairQ`, `bairR`, `bairR_rec`, `bairSeq_map`, `bair_down` | |
| "On the last iteration `q_n z^{n−2} + ⋯ + q₂` is the quotient" | `bair_telescope`, `bair_quotient_gen`, `dlmf_3_8_10_quotient`, `dlmf_3_8_10_quotient_poly`, `bairF`, `bairF_eq_zero_iff` (factor iff `F = (q₁, q₀ − sq₁) = 0`) | `eq_zero_of_dvd_of_natDegree_lt` |
| 3.8.11 | `bairStep`, `bairEll`, `bairDet`; Newton interpretation `hasFDerivAt_bairQ` (`∂qⱼ/∂s = rⱼ₊₁`, `∂qⱼ/∂t = rⱼ₊₂`), `bairJ`, `hasFDerivAt_bairF`, `bairStep_newton` | `HasFDerivAt.mul`, `HasFDerivAt.prodMk` |
| "converges locally and quadratically, except when the wanted quadratic factor is a multiple factor of `q(z)`" | `dlmf_3_8_iv_bairstow` (exact factor with `r₂² − ℓr₃ ≠ 0`); `bairDet_eq_quotient`, `bairDet_eq_quotient_complex` (`r₂² − ℓr₃ = Q(z₁)Q(z₂)`); `newton_sq_bound`, `iter_of_sq_bound`, `norm_le_of_two_by_two`. **Imprecision**: "`q(z)`" should read `p(z)`, and the precise nondegeneracy condition is `Q(z₁)Q(z₂) ≠ 0` (no zero of the quadratic factor is a zero of the quotient), which also excludes `z₁ ≠ z₂` with one of them a multiple zero of `p`. That the method fails to be quadratic in the degenerate cases is not formalized. | `ContDiffAt.exists_lipschitzOnWith`, `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` |
| Example `z⁴ − 2z² + 1`, `s₀ = 7/4`, `t₀ = −1/2` | `bairExA`, `dlmf_3_8_iv_bairstow_example` (exact factor `(z − 1)²`, `Q(1)² = 16`, local quadratic convergence); convergence from `(7/4, −1/2)` itself not formalized (needs explicit constants) | |
| Table 3.8.3 | `dlmf_table_3_8_3` (all entries correct; `‖e_{k+1}‖ ≤ ‖e_k‖²`, `k ≤ 4`), `tab383`, `errQ`, `tab383_check`, `bairExStepQ`, `bairEx_iterate_cast`, `bairStep_map` | |
| National Physical Laboratory (1961); McNamee (2007) | Not formalized (references) | |

### §3.8(v) Zeros of Analytic Functions (`Azurite/Texts/DLMF/Chapter3/Section8Halley.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "Newton's rule is the most frequently used iterative process" | See §3.8(ii) (`dlmf_3_8_ii_simple`, `dlmf_3_8_ii_simple_of_contDiffAt`) | |
| 3.8.12 (Halley's rule) | `halleyStep`, `halleyStep_eq` (`z − 2ff′/(2f′² − ff″)`) | |
| "useful when `f(z)` satisfies a second-order linear differential equation" | `halleyStep_ode` (`f″ + pf′ + qf = 0`: only `f`, `f′` needed) | |
| "The rule converges locally and is cubically convergent" | `dlmf_3_8_v_halley` (simple zero, `f″` Lipschitz), `dlmf_3_8_v_halley_of_contDiffAt` (`C³`, real or complex), `dlmf_3_8_v_halley_analytic`; `taylor2_bound`, `halley_error`, `halley_cube_ball`, `iter_of_cube_bound` | `ContDiffAt.exists_lipschitzOnWith`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `AnalyticAt.contDiffAt` |
| Initial approximations: phase principle, Rouché's theorem (§1.10(iv)) | See §1.10(iv): `dlmf_1_10_9`, `dlmf_1_10_9_phase`, `dlmf_1_10_iv_rouche` | |
| Fabijonas and Olver (1999); Segura (2002, 2013); Gil and Segura (2003); Gil et al. (2007a) | Not formalized (references) | |

### §3.8(vi) Conditioning of Zeros (`Azurite/Texts/DLMF/Chapter3/Section8Conditioning.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.8.13 | `dlmf_3_8_13` (implicit zero `z(α)`: existence, local uniqueness, `dz/dα = −f_α/f_z`; partials continuous at the point) | `implicitFunctionOfBivariate`, `hasStrictFDerivAt_implicitFunctionOfBivariate`, `ContinuousLinearEquiv.unitsEquivAut` |
| 3.8.14 | `coeffPerturb`, `coeffPerturb_eq`, `coeff_coeffPerturb`, `dlmf_3_8_14` (`dz/da_j = −z^j/f′(z)`) | `Polynomial.hasDerivAt`, `Polynomial.continuous` |
| "the computation of zeros of polynomials is often an ill-posed problem" | Illustrated by `dlmf_3_8_16` | |
| 3.8.15 (Wilkinson) | `wilkinson`, `wilkinson_roots`, `wilkinson_eval_eq_zero_iff` | `roots_multiset_prod_X_sub_C` |
| `p′(20) = 19!`, `a₁₉ = 1 + 2 + ⋯ + 20 = 210` | `wilkinson_deriv_twenty`; **erratum** `wilkinson_coeff_nineteen` (`a₁₉ = −210`) | `prod_X_sub_C_coeff_card_pred` |
| 3.8.16 | `dlmf_3_8_16` (`dx/da₁₉ = −20¹⁹/19! ∈ (−4.31, −4.30) × 10⁷`) | |
| Gautschi (1984, §4) | Not formalized (reference) | |

### §3.8(vii) Systems of Nonlinear Equations (prose only)

| Equation | Theorem | Mathlib |
|---|---|---|
| "For fixed-point iterations and Newton's method for solving systems of nonlinear equations, see Gautschi (1997a) and Ortega and Rheinboldt (1970)" | Pointer. Available in Azurite: Newton's method in a normed space with quadratic local convergence (`newton_sq_bound`, `iter_of_sq_bound`, `Section8Bairstow`), contraction iterations (`convergesLocally_of_contract`, `Section8`) | `ContractingWith.fixedPoint`, `ContractingWith.tendsto_iterate_fixedPoint` (Banach) |

### §3.8(viii) Fixed-Point Iterations: Fractals (`Azurite/Texts/DLMF/Chapter3/Section8Fractal.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.8.17 | `Function.iterate` (as throughout §3.8); fixed points 3.8.2 `dlmf_3_8_2` | |
| "cannot always be predicted, especially in the complex plane" | Prose | |
| Example 3.8.9: near `±1, ±i` the sequences converge | `quartPhi`, `quartPhi_eq`, `dlmf_3_8_viii_local` (local quadratic convergence at each zero) | |
| Basins of attraction | `basin`, `basin_mem_nhds`, `basin_disjoint`; symmetry `quartPhi_mul_I`, `quartPhi_conj`, `basin_I_mul` | `tendsto_nhds_unique` |
| Julia set; "very complicated structure"; Julia sets are fractals (self-similar) | Not formalized (no Julia-set theory in Mathlib); Julia (1918), Devaney (1986) references | |

## Section 3.9

### §3.9(i) Sequence Transformations (`Azurite/Texts/DLMF/Chapter3/Section9.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| Real or complex sequences | `𝕜` a normed field; `SeqTransform` | |
| Limit-preserving | `IsLimitPreserving` | |
| 3.9.1 (accelerating) | `IsAccelerating`, `IsAccelerating.tendsto`; `tendsto_of_ratio` (3.9.1 forces `tₙ → σ` when `sₙ ≠ σ` eventually) | |
| "Similarly for convergent series … partial sums" | `partialSum` (§1.9), `tendsto_partialSum` | `HasSum.tendsto_sum_nat` |
| "effective for one type of sequence but may not accelerate convergence for another type" | `shiftT`, `shiftT_limitPreserving`, `shiftT_accelerates_factorial` (`1/n!`), `shiftT_not_accelerating_geometric` (`qⁿ`); `id_not_accelerating` | `factorial_tendsto_atTop` |
| "It may even fail altogether by not being limit-preserving" | `linExtrap` (`sₙ + n(s_{n+1} − sₙ)`), `linExtrap_accelerates` (`1/(n + 1)`), `linExtrap_not_limitPreserving` (`(−1)ⁿ/(n + 1)`) | |

### §3.9(ii) Euler's Transformation of Series (`Azurite/Texts/DLMF/Chapter3/Section9Euler.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.9.2 | `eulerTerm`, `dlmf_3_9_2` (convergent `∑ (−1)ᵏaₖ` ⇒ Euler series converges to the same sum); `euler_partial_eq` (binomial means `2^{−N} ∑ C(N, j+1) s_j`), `choose_abel`, `euler_weights`, `toeplitz_tendsto`. **Imprecision**: "provided that the right-hand side converges" is automatic (Euler's transformation is regular) | `Nat.sum_range_choose`, `Nat.choose_le_pow`, `tendsto_pow_const_div_const_pow_of_one_lt` |
| 3.9.3 | `dlmf_3_9_3` | `fwdDiff` |
| 3.9.4 | `dlmf_3_9_4`, `neg_one_pow_fwdDiff` | `fwdDiff_iter_eq_sum_shift` |
| "usually applied to alternating series" | Prose | |
| 3.9.5 | `dlmf_3_9_5` (both series → `ln 2`; Euler terms `1/(k 2ᵏ)`), `fwdDiff_iter_inv_affine` | `Real.hasSum_pow_div_log_of_abs_lt_one`, `Antitone.tendsto_alternating_series_of_tendsto_zero` |
| 3.9.6 | `dlmf_3_9_6` (both series → `π/4`; terms `½ k!/(1·3⋯(2k + 1))`) | `Real.tendsto_sum_pi_div_four` |

### §3.9(iii) Aitken's Δ²-Process (`Azurite/Texts/DLMF/Chapter3/Section9Aitken.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.9.7 | `aitken`, `dlmf_3_9_7` (forward-difference form) | `fwdDiff` |
| 3.9.8 (linear convergence) | `IsLinearlyConvergent` | |
| "This transformation is accelerating if `{sₙ}` is a linearly convergent sequence" | `dlmf_3_9_iii_accelerating` (with `sₙ ≠ σ`), `aitken_ratio`; exactness on geometric sequences `aitken_geometric` | |
| Iterated Δ²-process; Brezinski and Redivo Zaglia (1991) | `aitkenIter`; reference not formalized | |

### §3.9(iv) Shanks' Transformation (`Azurite/Texts/DLMF/Chapter3/Section9Shanks.lean`, `Section9Hankel.lean`, `Section9ShanksTable.lean`, `Section9ShanksExample.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "a generalization of Aitken's Δ²-process" | `shanks_one` (`k = 1` is Aitken) | |
| 3.9.9 | `shanks` | |
| 3.9.10 | `hankel`, `hankel_zero`, `hankel_one`, `hankel_two` | `Matrix.det` |
| 3.9.11 (Wynn's epsilon algorithm) | `wynnEps`, `wynnEps_succ_succ` | |
| "Then `t_{n,2k} = ε_{2k}^{(n)}`" | `dlmf_3_9_11` (also `ε_{2k+1}^{(n)} = H_k(Δ³sₙ)/H_{k+1}(Δsₙ)`; assumes the Hankel determinants `H_k(Δ²sₙ)`, `H_k(Δsₙ)` nonzero, which DLMF leaves implicit); `wynnEps_three` (`k = 1`). Determinant machinery: `desnanot_jacobi` (via Schur complements, `det_schur`), `det_rowDiff`, `det_onesRow`, `sylvester_hankel`, `sylv1_*`, `sylv2_*`, `hankel_J1`, `hankel_J2` | `Matrix.det_fromBlocks₁₁`, `Matrix.det_permute'`, `sign_finRotate`, `Matrix.det_of_isUpperTriangular`, `Matrix.det_succ_row` |
| "Aitken's Δ²-process is the case `k = 1`" | `shanks_one`, `wynnEps_three` | |
| Padé approximant `[(n + k)/k]_f` (§3.11(iv)) | `pade_eq_shanks` (`t_{n,2k} = [(n + k)/k]_f`), `pade_eq_wynnEps` (`Section11Pade.lean`) | |
| Brezinski and Redivo Zaglia (1991, pp. 78–95) | Not formalized (reference) | |
| Example 3.9.12, `s_∞ = π²/12 = 0.82246 70334 24…` | `s391`, `sQ391`, `s391_eq`, `dlmf_3_9_12` | `hasSum_zeta_two`, `HasSum.even_add_odd`, `Real.pi_gt_d20` |
| Table 3.9.1 | `dlmf_table_3_9_1`; `lapDet`, `lapDet_eq` (Laplace expansion in `ℚ`), `sTab391`, `sT391_eq`, `tQ391`, `tab391`, `tab391_check` (`decide +kernel`), `shanks_s391`, `hankel_ratCast`, `hankel_congr`; **erratum** `t_{9,10}` | `RingHom.map_det` |

### §3.9(v) Levin's and Weniger's Transformations (`Azurite/Texts/DLMF/Chapter3/Section9Levin.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.9.13 | `levinGen` (weights `c_{j,k,n} = w(n+j)/w(n+k)`), `levinL`; kernel `levinGen_eq_of_poly`, `alt_choose_poly` | `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`, `fwdDiff_iter_eq_sum_shift` |
| 3.9.14 | `levin39W`, `dlmf_3_9_14`, `levinL_exact` (exact for `s_m = σ + a_{m+1} ∑_{i<k} d_i/(m+1)^i`); `levinL_zero_eq_levinD` (`n = 0` is 2.11.32, §2.11(vi)) | |
| 3.9.15 | `IsLogConvergent`; example `zeta2_isLogConvergent` (`∑ 1/(j+1)²`), `zeta2_tail_bounds`, `hasSum_telescope` | `hasSum_zeta_two`, `hasSum_le` |
| "Sequences that are accelerated by Levin's transformation include logarithmically convergent sequences" | **Erratum** for the special form 3.9.13–3.9.14: `levinL_one_zeta2`, `levinL_one_zeta2_ratio` (ratio → 1/2 for `k = 1`), `levinL_one_not_accelerating`; numerically the ratio → `1/(k+1)` for `k = 2, 3`; Levin's `u`-transformation (exponent `k − 2`) accelerates this sequence (numerical) | |
| Brezinski and Redivo Zaglia (1991, pp. 39–42) | Not formalized (reference) | |
| 3.9.16, 3.9.17 (Weniger) | `wenigerW₁`, `wenigerW₂`, `pochhammer_eval`; kernel by `levinGen_eq_of_poly` | `ascPochhammer` |
| "β and γ … chosen arbitrarily subject to certain conditions"; Weniger (1989) | Not formalized (reference) | |

## Section 3.10

### §3.10(i) Introduction (`Azurite/Texts/DLMF/Chapter3/Section10.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "See §1.12 for relevant properties of continued fractions" | Pointer to `Chapter1/Section12*` | |
| 3.10.1 (`aₙ ≠ 0`) | `IsCF`, `dlmf_3_10_1` (`CfConverges`, §1.12) | |
| 3.10.2; "`Cₙ` is the `n`th approximant or convergent" | `dlmf_3_10_2` (`cfConv = cfA/cfB` with recurrences 1.12.5–1.12.6), `cfConv_zero_one` | |

### §3.10(ii) Relations to Power Series (`Azurite/Texts/DLMF/Chapter3/Section10Series.lean`, `Section10QD.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "Every convergent, asymptotic, or formal series (3.10.3) can be converted into a continued fraction … with 3.10.4" | **Erratum**: false if some `uₙ = 0` (`n ≥ 1`): `dlmf_3_10_ii_erratum` (via 1.12.7) | |
| 3.10.3–3.10.5 | `eulerA`, `eulerB`, `eulerA_ne_zero`, `dlmf_3_10_4` (`Bₙ = 1`, `Aₙ = u₀ + ⋯ + uₙ`) | |
| arctan example (4.24.3, 4.25.4) | **`dlmf_3_10_ii_arctan`** (`Section10Arctan.lean`, 2026-12-31): the fraction from the series converges iff `\|z\| ≤ 1`, `z ≠ ±i` (`z ≠ 0`); 4.25.4 off the cuts | |
| 3.10.6 (`S`-fraction) | `sfA`, `sfB`, `sNum`, `sDen`, `sDen_coeff_zero`; `pcfP`, `pcfQ` (1.12.5–1.12.6 over a commutative ring), `pcfP_eq_cfP`, `pcfQ_eq_cfQ` | |
| 3.10.7 (correspondence) | `SCorresponds` | `PowerSeries`, `PowerSeries.inv` |
| 3.10.8–3.10.10 (QD algorithm) | `qdTable`, `qdE`, `qdQ`, `dlmf_3_10_8`, `dlmf_3_10_9`, `qdCoeff`, `dlmf_3_10_10` | |
| "the coefficients `aₙ` can always be calculated … by means of the quotient-difference algorithm" | `dlmf_3_10_10_corresponds` (`Section10QD.lean`: if `cₖ ≠ 0` and `e_j^k ≠ 0`, the `S`-fraction with 3.10.10 corresponds to `f`); tails `qdV`, `qdV_tails` (induction on `j` from the rhombus rules), `tail_residual`, `tail_dvd`, `shiftSeries`, `divX`, `pcfP_map`, `pcfQ_map`. Imprecision: "always" needs the `e_j^k` in 3.10.9 to be nonzero (e.g. `cₙ ≡ 1`: `e_1^k = 0`, the `S`-fraction of `1/(1 − z)` terminates) | `PowerSeries.mul_inv_cancel`, `PowerSeries.X_pow_dvd_iff` |
| Instability; Stokes (1980); Gargantini and Henrici (1967) | Not formalized (numerical remarks, references) | |
| 3.10.11 (`J`-fraction), association | `jfA`, `jfB`, `jNum`, `jDen`, `JAssociated` | |
| "`Cₙ` of the Jacobi fraction equals `C_{2n}` of the Stieltjes fraction" | `contrAlpha`, `contrBeta`, `contraction_seq`, `dlmf_3_10_11_contraction`, `sCorresponds_jAssociated` | |
| Examples (§§4.9, 4.35, 5.10, 7.9, 8.9, …); Lorentzen and Waadeland (1992), Cuyt et al. (2008) | Pointers; not formalized | |

### §3.10(iii) Numerical Evaluation of Continued Fractions (`Azurite/Texts/DLMF/Chapter3/Section10Eval.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| Forward recurrence algorithm (1.12.5) | `cfA`, `cfB`, `dlmf_1_12_5` (§1.12); instability/overflow/rescaling remarks not formalized | |
| 3.10.12 (backward recurrence), "`u₀ = Cₙ`" | `backU`, `dlmf_3_10_12` (exact, nested evaluation `cfConv`); stability remark and Jones and Thron (1974) not formalized | |
| 3.10.13–3.10.15 (forward series recurrence), "the `n`th partial sum … equals the `n`th convergent" | `fsA`, `fsB`, `fsRho`, `fsT`, `fsB_rec`, `fsRho_eq` (`ρ_k = a_k B_{k−1}/B_{k+1}`), `fsT_eq` (`t_k = a₀⋯a_k/(B_k B_{k+1})`), `prod_fsA`, `dlmf_3_10_14` (`B_k ≠ 0`) | |
| Gautschi (1979c) | Not formalized (reference) | |
| 3.10.16–3.10.17 (Steed's algorithm) | `steed`, `steed_zero`, `dlmf_3_10_17` (`Dₙ = B_{n−1}/Bₙ`, `∇Cₙ = Cₙ − C_{n−1}`, `Cₙ = Aₙ/Bₙ`; `B_k ≠ 0`) | |
| Lentz (1976), Thompson and Barnett (1986); Blanch (1964), Lorentzen and Waadeland (1992), Cuyt et al. (2008), Gautschi (1967), Gil et al. (2007a), Wimp (1984); pointers to §§6.18(i), 7.22(i), … | Not formalized (references, pointers) | |

## Section 3.11

### §3.11(i) Minimax Polynomial Approximations (`Azurite/Texts/DLMF/Chapter3/Section11Minimax.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| Minimax approximation, `εₙ = f − pₙ`, `max |εₙ|` | `polyOn`, `minimaxErr` (sup norm on `C([a, b], ℝ)`), `IsMinimax`, `abs_err_le` | `ContinuousMap.norm_coe_le_norm` |
| "there exists a unique `n`th degree polynomial … that minimizes `max |εₙ(x)|`" | `dlmf_3_11_i_exists_unique` (`a < b`); existence `minimax_exists` (compactness in the finite-dimensional subspace), uniqueness `minimax_unique` via `minimax_extremal` (extremal set has `≥ n + 1` points, Lagrange-interpolating perturbation) and `avg_eq` | `FiniteDimensional.proper_real`, `Lagrange.interpolate`, `eq_of_natDegree_lt_card_of_eval_eq` |
| "A sufficient condition … `n + 2` distinct points … changes sign at these consecutive maxima" | `dlmf_3_11_i_sufficient`; `not_alternates` (a polynomial of degree `≤ n` cannot strictly alternate in sign at `n + 2` points) | `intermediate_value_Ioo` |
| 3.11.1–3.11.5 (Remez step) | `remezSystem`, `remezSystem_injective`, `dlmf_3_11_5` (unique solution for `x₀ < ⋯ < x_{n+1}`), `remez_fixed` (correction `0` at an equioscillating `pₙ`) | `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` |
| 3.11.3–3.11.5 in correction form | `remez_step_iff_delta` (`a_k + δa_k`, `m_j = (−1)^j εₙ(x_j)`), `remez_step_iff` (`p_new(x_j) + (−1)^j m = f(x_j)`), `remezPoly` (`Section11Remez.lean`) | |
| "The iterative process converges locally and quadratically" | `dlmf_3_11_i_remez_local` (`Section11Remez.lean`): for `f ∈ C²` and `p*` equioscillating at `x₀* < ⋯ < x_{n+1}*` (endpoints fixed as in DLMF) with nondegenerate interior extrema `ε*″(x_j*) ≠ 0`, every `p` near `p*` has exactly one zero of `εₙ′` within `δ` of each interior `x_j*`, and the update obeys `‖p_new − p*‖, |m − m*| ≤ K‖p − p*‖²` (coefficient norm `cn`); `dlmf_3_11_i_remez_converges` (iterates converge, quadratically and at least geometrically, `m → m*`). Ingredients: `remez_lower` (uniform invertibility near the nodes, compactness), `lin_near`/`lin_lower`/`lin_unique`/`lin_exists`/`lin_taylor`. These hypotheses make DLMF's "in general" precise | `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `IsCompact.exists_isMinOn`, `intermediate_value_Icc` |
| Meinardus (1967), Hart et al. (1968), Cody (1970), Ralston (1965) | Not formalized (references) | |

### §3.11(ii) Chebyshev-Series Expansions (`Section11Chebyshev.lean`, `Section11ChebSeries.lean`, `Section11ChebComplex.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.11.6 | `dlmf_3_11_6` (`Tₙ(x) = cos(n arccos x)` on `[−1, 1]`) | `Polynomial.Chebyshev.T_real_cos`, `Real.cos_arccos` |
| 3.11.7, `T₀ = 1`, `T₁ = x` | `dlmf_3_11_7` (every integer `n`), `dlmf_3_11_7_init` | `Polynomial.Chebyshev.T_add_two` |
| 3.11.8 | `dlmf_3_11_8`; integrand integrable, `intervalIntegrable_dlmf_3_11_8` | `Polynomial.Chebyshev.integral_measureT`, `integral_eval_T_real_mul_eval_T_real_measureT_of_ne`, `integral_T_real_mul_self_measureT_of_ne_zero`, `intervalIntegrable_sqrt_one_sub_sq_inv` |
| 3.11.9, `x_ℓ = cos(πℓ/n)`, `∑''` | `dlmf_3_11_9`, `sumDPrime`, `sumDPrime_cos` (`∑''_ℓ cos(mπℓ/n) = n·[2n ∣ m]`, via the Dirichlet kernel `halfDirichlet` of §1.8), `int_dvd_cases` | `Polynomial.Chebyshev.node`, `Int.eq_zero_of_abs_lt_dvd` |
| Gil et al. (2007a, Chapter 3), Mason and Handscomb (2003), Chapter 18 | Not formalized (references) | |
| 3.11.10 | `chebCoeff`, `dlmf_3_11_10`; `fourierA_cheb` (`cₙ` = Fourier cosine coefficient of `f(cos θ)`), `fourierB_cheb` | `intervalIntegral.integral_comp_neg` |
| 3.11.11, uniform convergence for `f` continuously differentiable on `[−1, 1]`, `∑'` | `dlmf_3_11_11` (uniform), `dlmf_3_11_11_hasSum` (pointwise), `chebPartialSum`; `summable_abs_chebCoeff` via `summable_fourierC_cheb` (Parseval for `(f ∘ cos)′`, `fourierC_deriv`) and `dlmf_1_8_1` | `tendsto_sum_nat_add`, `Summable.sum_add_tsum_nat_add` |
| "(3.11.11) is the Fourier-series expansion of `f(cos θ)`" | `chebPartialSum_cos_eq` (truncations = Fourier partial sums), `fourierA_cheb` | |
| "if `f ∈ C^∞[−1, 1]` … usually very rapid; compare (1.8.7)" | `dlmf_3_11_ii_smooth` (`cₙ = o(n^{−m})` for `f ∈ C^m[−1, 1]`, from `dlmf_1_8_7`), `dlmf_3_11_ii_smooth_all` | `ContDiff.differentiable_iteratedDeriv` |
| 3.11.12 | `dlmf_3_11_12` (uniform on `[a, b]`; `dₙ` = 3.11.10 for `t ↦ f(((b − a)t + a + b)/2)`) | `TendstoUniformlyOn.comp` |
| "a very good first approximation to the minimax polynomial … truncate at its `(n + 1)`th term" | `dlmf_3_11_14` (below) | |
| 3.11.13 ("approximately"; "exactly those properties concerning its maxima and minima that are required") | `dlmf_3_11_13`: if `εₙ = d T_{n+1}((2x − a − b)/(b − a))` exactly on `[a, b]`, then `pₙ` is minimax with error `|d|` (via `dlmf_3_11_i_sufficient` at the extrema of `T_{n+1}`) | `Polynomial.Chebyshev.eval_T_real_node`, `node_lt`, `abs_eval_T_real_le_one` |
| 3.11.14, ratio bounded by `1 + Lₙ` | `dlmf_3_11_14` (Powell's bound against any `p` of degree `≤ n` on `[a, b]`), `dlmf_3_11_14_minimax` (against the minimax error), `cheb_tail_hasSum` (the remainder is the tail `∑_{k ≥ n+1}`); ingredients `powell_bound`, `chebPartialSum_bound` (Dirichlet kernel, `|Sₙh| ≤ Lₙ max|h|`), `chebPartialSum_poly` (truncation reproduces polynomials; `integral_cos_pow_mul_cos`, `chebCoeff_poly_eq_zero`) | `fourierPartialSum_eq_fold` (§1.8), `Set.IccExtend` |
| `L₀ = 1` | `lebesgueConst_zero` | |
| "`Lₙ` is a monotonically increasing function of `n`" | `dlmf_3_11_ii_lebesgue_strictMono` (strictly; `Section11Lebesgue.lean`) via Szegő's series `dlmf_3_11_ii_szego` (`Lₙ = (16/π²)∑_{k≥1} H′_{k(2n+1)}/(4k² − 1)`, `hprime`), from the Fourier series of `|sin x|` (`hasSum_abs_sin`, `fourierA_abs_sin`), `∫₀^{π/2} sin²(Mu)/sin u du = H′_M` (`integral_sin_sq_div_sin`, `sin_sq_nat_mul`), dominated convergence, `lebesgueConst_eq_half` | `intervalIntegral.hasSum_integral_of_dominated_convergence`, `hasSum_lt` |
| "`L₁₀₀₀ = 4.07…`" | `dlmf_3_11_ii_lebesgue_1000` (`4.07 ≤ L₁₀₀₀ < 4.08`; numerically `4.0701636…`, `Section11LebesgueNum.lean`): Szegő's series with `H′_M = H_{2M} − ½H_M` (`hprime_eq_harmonic`), `1/(2m) − 1/(12m²) ≤ H_m − ln m − γ ≤ 1/(2m)` (`harmonic_sub_log_bounds`, from `log_one_add_inv_le_trap`/`log_one_add_inv_ge_trap`), `hprime_bounds`, summation by parts `hasSum_log_div`, `∑ 1/(2k+1)² = π²/8` (`hasSum_inv_odd_sq`), kernel-checked rational bounds `dLoQ_40`, `dHiQ_40`, `harmonic_128_bounds`, `euler_bounds`, `log_2001_bounds` | `Real.hasSum_log_one_add_inv`, `tendsto_harmonic_sub_log`, `hasSum_zeta_two`, `Real.log_two_gt_d9`, `Real.pi_gt_d6` |
| "the set of minimax approximations … `½(n + 1)(n + 2)` coefficients, … Chebyshev-series approximations requires only `n + 1`" | `dlmf_3_11_ii_storage` | |
| Calculation of Chebyshev coefficients: "more efficient to make use of the orthogonal property (3.11.9)" | `dlmf_3_11_ii_discrete_coeff` (`c_k = (2/n)∑''_ℓ p(x_ℓ)T_k(x_ℓ)` exactly for `p = ∑'_{j≤n} c_jT_j`, `k < n`) | |
| Recurrences from differential equations; Clenshaw (1957, 1962), Miller (1966), Mason and Handscomb (2003, Chapter 10), Fox and Parker (1968, Chapter 5) | Not formalized (outline and references) | |
| Clenshaw's algorithm 3.11.15, `u_{n+1} = 0`, `u_n = c_n`, sum `= ½(u₀ − u₂)` | `clenshawW`, `clenshawU`, `clenshawU_init`, `clenshawU_succ_succ`, `dlmf_3_11_15` | |
| Oliver (1977) | Not formalized (reference) | |
| Complex variables: "converges within an ellipse" | `dlmf_3_11_ii_complex` (analytic in `chebEllipse ρ = {|z − 1| + |z + 1| < ρ + ρ⁻¹}` ⇒ `f(z) = ∑' cₙTₙ(z)`), `chebCoeffC`, `chebCoeffC_eq`; Joukowski map `norm_joukowski_sub_add`, `joukowski_mem`, `exists_joukowski`, `T_joukowski`; `laurentCoeff_joukowski` (Laurent coefficients on `|w| = 1` = Fourier coefficients of `f(cos θ)`) | `hasSum_laurent` (§1.10), `parallelogram_law_with_norm`, `IsAlgClosed.exists_pow_nat_eq` |
| "no advantage in ℂ … compared with the Maclaurin expansion", Mason and Handscomb (2003, §5.10) | Not formalized (prose, reference) | |

### §3.11(iii) Minimax Rational Approximations (`Section11Rational.lean`, `Section11RationalExist.lean`, `Section11RationalAchieser.lean`, `Section11RationalExample.lean`, `Section11RationalExampleData.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| `f` continuous, weight `w` continuous and nonvanishing on `[a, b]` | hypotheses of every theorem; `weight_mul_pos` (constant sign) | `intermediate_value_uIcc` |
| 3.11.16 | `ratDLMF`, `dlmf_3_11_16` (normalization `q₀ = 1`); general class `RatAdmissible` (`deg P ≤ k`, `deg Q ≤ ℓ`, `Q > 0`) | |
| 3.11.17, minimax | `ratErr`, `ratMaxErr`, `IsRatMinimax`; `abs_ratErr_le`, `ratMaxErr_le`, `exists_ratMaxErr` | `IsCompact.sSup_mem` |
| "can be extended to the case when `pₙ(x)` is replaced by a rational function" (sufficiency) | `dlmf_3_11_iii_sufficient`, `dlmf_3_11_iii_vallee_poussin` (de la Vallée-Poussin bound), `vallee_poussin_deg` | `not_alternates` (§3.11(i)) |
| "There exists a unique solution of this minimax problem" | **Erratum** `dlmf_3_11_iii_not_exists` (fails with `q₀ = 1`); corrected existence `dlmf_3_11_iii_exists` (minimizing sequence, `coeff_norm_le_of_eval_le`, `cancel_zeros`), `dlmf_3_11_iii_exists_normalized` (`0 ∈ [a, b]`), uniqueness `dlmf_3_11_iii_unique` | `IsCompact.tendsto_subseq`, `LinearEquiv.ofInjectiveEndo` |
| 3.11.18, "at least `k + ℓ + 2` values `x_j`" | **Erratum** `dlmf_3_11_iii_degenerate` (`x²`, type `[1, 1]`: three points); corrected `dlmf_3_11_iii_characterization` (Achieser: minimax ⇔ equioscillation at `D + 2 = k + ℓ + 2 − d` points), `dlmf_3_11_iii_alternation`, `ratD`, `ratDefect`, `ratDefect_eq_zero_iff`; ingredients `eq_zero_of_weak_alternates`, `exists_cross_eq` (Bezout), `exists_poly_sign` (separation), `alternation_of_minimax` (perturbation), `exists_coprime_rep` | `Lagrange.coeff_eq_sum`, `isCoprime_div_gcd_div_gcd` |
| Hart et al. (1968), Remez's second algorithm, Remez (1957), Werner et al. (1967), Johnson and Blair (1973) | Not formalized (references) | |
| Example, 3.11.19, Table 3.11.1 | `P33`, `Q33`, `pR33`, `qQ`; `dlmf_3_11_iii_table_upper` (`|R₃,₃ − J₀| ≤ 1.09·10⁻⁸` on `[0, 0.8935769663]`), `dlmf_3_11_iii_table_lower` (every type-`[3, 3]` approximation has error `≥ 1.0821·10⁻⁸`), `dlmf_3_11_iii_table_3_11_1`; `besselJ0_approx` (Maclaurin polynomial, error `≤ 10⁻¹⁷`), `poly_cell` (second-order cell bound), kernel checks `cellS_all`, `altPt_check` | `Polynomial.coeff_iterate_derivative` |
| Figure 3.11.1, "`0 ≤ x ≤ j₀,₁` (`= 0.89357…`)" | **Erratum** `dlmf_3_11_iii_table_erratum` (`j01_bounds`: `2.4 ≤ j₀,₁ ≤ 2.41`; error of `R₃,₃` `≥ 0.04` at `2.4`; competitor `competitor_err` `≤ 0.01`); `besselJ0_pos` on `[0, 2.4]` | |

### §3.11(iv) Padé Approximations (`Section11Pade.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.11.20, 3.11.21, 3.11.22 | `IsPadeForm` (formal power series over a field, `N − fD = O(z^{p+q+1})`), `X_pow_dvd_of_isPadeForm` | `PowerSeries.X_pow_dvd_iff` |
| "denoted by `[p/q]_f(z)`" | `pade` (in `RatFunc K`), well defined: `exists_isPadeForm` (nonzero solution of the homogeneous system), `isPadeForm_cross` (`N₁D₂ = N₂D₁`), `pade_eq` | `LinearMap.ker_ne_bot_of_finrank_lt`, `IsFractionRing.injective` |
| "if `b₀ ≠ 0`, then the Maclaurin expansion of (3.11.21) agrees with (3.11.20) up to … `z^{p+q}`" | `dlmf_3_11_iv_maclaurin` | `PowerSeries.mul_inv_cancel` |
| 3.11.23 (`c_j = 0` for `j < 0`) | `dlmf_3_11_23`, `coeff_mul_poly` | `PowerSeries.coeff_mul` |
| 3.11.24, "Approximants with the same denominator degree are located in the same column" | `padeTable`, `dlmf_3_11_24`; first column `pade_zero_right` (`[n/0]_f = sₙ`), duality `isPadeForm_inv`, `pade_inv` (`[p/q]_f = 1/[q/p]_{1/f}`), first row `pade_zero_left` | `PowerSeries.trunc` |
| Baker and Graves-Morris (1996, §4.7): convergence, continued fractions, Gaussian quadrature | Not formalized (references) | |
| 3.11.25 (Wynn's cross rule) | `dlmf_3_11_25` (lower part, `1 ≤ q < p`, nonvanishing Hankel determinants of the partial sums), `dlmf_3_11_25_upper` (upper part via duality, normal table); ε-table form `wynn_cross_rule` (from the rhombus rule) | |
| "initializing the preceding column by `[n/−1] = ∞`", "initializing `[−1/n] = 0`" | `dlmf_3_11_25_border` (`W` term absent), `dlmf_3_11_25_upper_border` (`N = 0`); `wynn_cross_rule_border`, `inv_sub_inv_inv` | |
| "For the recursive computation of `[n+k/k]_f` by Wynn's epsilon algorithm, see (3.9.11)" | `pade_eq_shanks` (Shanks: `[(n+k)/k]_f = t_{n,2k}`, by Cramer's rule on the bordered Hankel matrices, `det_bordMat_sub`, `fwdDiff_psum`), `pade_eq_wynnEps` (`= ε_{2k}^{(n)}`, with `dlmf_3_9_11`) | `Matrix.exists_mulVec_eq_zero_iff`, `Matrix.det_updateRow_add` |
| 3.11.26 | `dlmf_3_11_26` (`laplace`, §1.14(iii)) | |
| "approximate `F` by a rational function `R` (vanishing at infinity) and then approximate `f` by `r = ℒ⁻¹R`" | `dlmf_3_11_iv_laplace` (`R = ∑ Aᵢ/(s − aᵢ)^{mᵢ+1}`, `r = ∑ Aᵢ t^{mᵢ}e^{aᵢt}/mᵢ!`) | `laplace_pow_mul_cexp` (§1.14) |
| "When `F` has an explicit power-series expansion a possible choice of `R` is a Padé approximation"; Luke (1969b, §16.4), Brezinski (1980), Lorentzen and Waadeland (1992) | Not formalized (prose, references) | |

### §3.11(v) Least Squares Approximations (`Section11LeastSquares.lean`, `Section11DFT.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.11.27, 3.11.28 | `monoBasis`, `lsPoly`, `lsSum` with `w = 1` | |
| "From the equations `∂S/∂a_k = 0` … we derive the normal equations" 3.11.29, 3.11.30 | `momX`, `momF`, `dlmf_3_11_29` (`a` minimizes `S` iff 3.11.29); `dlmf_3_11_v_partial` (`∂S/∂a_k = 2((Xa)_k − F_k)`) | |
| "The matrix is symmetric and positive definite" (`J ≥ n + 1` distinct points) | `dlmf_3_11_29_posDef`, `linIndepOn_mono`; unique least squares polynomial `dlmf_3_11_v_poly_unique` | `Matrix.PosDef.of_dotProduct_mulVec_pos`, `Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero` |
| "the system is ill-conditioned when `n` is large …" | Not formalized (qualitative) | |
| "If `J = n + 1`, then `pₙ(x)` is the Lagrange interpolation polynomial" | `dlmf_3_11_v_lagrange` | `Lagrange.eq_interpolate_of_eval_eq` |
| 3.11.31, 3.11.32 | `lsApprox`, `lsSum`; exact expansion `lsSum_add`, `lsSum_add_single` | |
| 3.11.33–3.11.35, "the matrix is again symmetric" | `gramX`, `gramF`, `dlmf_3_11_33` (minimizer iff normal equations, `w ≥ 0`), `gramX_symm` | |
| 3.11.36, "then the approximation `Φₙ(x)` is determined uniquely" | `LinIndepOn`, `dlmf_3_11_v_unique` (unique minimizing coefficients, `w > 0`), `gramX_posDef` | `Matrix.mulVec_surjective_iff_isUnit` |
| "Then the system (3.11.33) is diagonal" | `dlmf_3_11_v_orthogonal` (`aₖ = Fₖ/Xₖₖ`) | `Matrix.PosDef.diag_pos` |
| "can always be orthogonalized … by the Gram–Schmidt procedure" | `dlmf_3_11_v_gram_schmidt` (triangular `ψₖ = ∑_{ℓ≤k} r_{kℓ}φ_ℓ`, orthogonal, independent), `gramX_lin` | `LDL.lowerInv`, `LDL.diag_eq_lowerInv_conj` |
| Example: `φₖ(x) = e^{ikx}`, `x_j = 2πj/n` | `dftPhi`, `dftNode`, `dftPhi_node` (`φₖ(x_j) = ωₙ^{jk}`) | |
| 3.11.37 | `dlmf_3_11_37`, `geom_omegaN` | `Complex.isPrimitiveRoot_exp`, `geom_sum_eq` |
| 3.11.38, 3.11.39, 3.11.40 | `dftCoeff`, `dlmf_3_11_39` (3.11.39 solves 3.11.38), `dlmf_3_11_39_unique`, `dft_orth_dual` | |
| "the corresponding sum (3.11.32) vanishes" | `dlmf_3_11_v_dft_residual` (with `|·|²`; see errata) | |
| 3.11.41 | `omegaN`, `dlmf_3_11_41` | |
| "requires approximately `n²` multiplications" … "reduced to `nm = n log₂ n` operations" (`n = 2^m`) | `fftL` (radix-2 Cooley–Tukey, instrumented), `dlmf_3_11_v_fft` (= `dftList`, 3.11.41), `dlmf_3_11_v_fft_ops` (`½nm` multiplications, `nm` additions), `dlmf_3_11_v_fft_fewer` (`nm < n²`), `dft_split` | |
| 3.11.42 | `dlmf_3_11_42` (`n = 2N`, `k ∈ ℤ`), `omegaN_two_mul_sq`, `omegaN_two_mul_pow_half` | |
| Factorization of `Ω` into `m` sparse matrices; "If `n` is not a power of 2, then modifications are possible"; Cooley and Tukey (1965), Van Loan (1992), Gautschi (1997a), Björck (1996) | Not formalized (the factorization is the matrix form of `fftL`; references) | |

### §3.11(vi) Splines (`Section11Splines.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| "on each subinterval `[x_k, x_{k+1}]` … a low-degree polynomial is defined with coefficients determined by, for example, values `f_k` and `f′_k`" | Hermite interpolation of order `r` (degree `≤ 2r + 1`): `hermite_exists`, `hermite_unique`, `hermite_zero` | `Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative`, `LinearMap.injective_iff_surjective` |
| "The set of all the polynomials defines a function, the spline, on `[a, b]`" | `splineFn` (`P₀` plus truncated jumps `cutPoly`), `splineFn_eq_piece` | |
| "By taking more derivatives into account, the smoothness of the spline will increase" | `splineFn_contDiff` (pieces agreeing to order `r` give `C^r`), `cutPoly_contDiff`; `dlmf_3_11_vi_hermite_spline` (order-`r` Hermite spline is `C^r`), `dlmf_3_11_vi_cubic` (`f_k, f′_k`: cubic `C¹` spline) | `hasDerivAt_of_hasDerivAt_of_ne'`, `contDiff_succ_iff_deriv` |
| §24.17(ii) splines based on Bernoulli and Euler polynomials | Not formalized (cross-reference) | |
| Comparison with Lagrange interpolation (§3.3(i)); multivariate splines; de Boor (2001), Chui (1988), Schumaker (1981) | Not formalized (prose, references) | |
| Cubic Bézier curve: endpoints `(x₀, y₀)`, `(x₃, y₃)`, control points `(x₁, y₁)`, `(x₂, y₂)` | `bezier3`, `bezier3_zero`, `bezier3_one`, Bernstein form `bezier3_bernstein` | `bernsteinPolynomial` |
| "The slope of the curve at `(x₀, y₀)` is tangent to the line between `(x₀, y₀)` and `(x₁, y₁)`; similarly …" | `dlmf_3_11_vi_bezier_tangent` (`B′(0) = 3(P₁ − P₀)`, `B′(1) = 3(P₃ − P₂)`), `bezier3_hasDerivAt` | |
| "described by `x(t)` and `y(t)`, which are cubic polynomials with `t ∈ [0, 1]`" | `dlmf_3_11_vi_bezier_cubic` | |
| "A complete spline results by composing several Bézier curves" | `bezierJoin`, `dlmf_3_11_vi_bezier_join` (continuous when `Q₀ = P₃`; `C¹` when also `Q₁ − Q₀ = P₃ − P₂`) | |
| Typography application; Knuth (1986) | Not formalized (prose, reference) | |

## Section 3.12

### §3.12 Mathematical Constants (`Azurite/Texts/DLMF/Chapter3/Section12.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 3.12.1 (`π = 3.14159 26535 89793 23846 …`) | `dlmf_3_12_1` (all 20 decimals; AzBigExpFloat enclosure `Encl.pi 128`, `pi128_data` by `decide +kernel`) | |
| 3.12.2 | `dlmf_3_12_2` | `integral_one_div_one_add_sq`, `Real.arctan_one` |
| 3.12.3 (`e = 2.71828 18284 59045 23536 …`, §4.2(ii)) | `dlmf_3_12_3` (all 20 decimals; `e = exp 1`, AzBigExpFloat's correctly rounded `ePrecRound 80` rounded down/up via `const_eq_zivLoop`, `e80_data` by `decide +kernel`) | |
| 3.12.4 (`γ = 0.57721 56649 01532 86060 …`, §5.2(ii)) | `dlmf_3_12_4_def` (`γ = lim (Hₙ − ln n)`), `dlmf_3_12_4` (all 20 decimals, 2026-11-09: AzBigExpFloat's enclosure `eulerGammaBracket 72` evaluated in the kernel — `eulerGamma72_data` — through Sweeney's formula (the series by the truncated backward recurrence of `AzInt/SweeneyHorner` since 2026-11-17) and `ln n`, `eulerGammaBracket_spec` + `toVal_of_valData`); `dlmf_3_12_4_partial` (first five decimals, from `euler_bounds`) kept | `Real.tendsto_harmonic_sub_log`, `Real.eulerMascheroniConstant_eq_neg_integral_log` |
| Sloane (2003), Finch (2003) | Not formalized (references) | |

## Chapter 4: Elementary Functions

### §4.2(i) The Logarithm (`Azurite/Texts/DLMF/Chapter4/Section2.lean`)

`ln z` is `Complex.log` (`log 0 = 0`), `ph z` is `Complex.arg`; paths are `C¹` maps `γ : ℝ → ℂ` on `[0, 1]`, and `∫₁^z dt/t` along `γ` is `pathLogIntegral γ = ∫₀¹ γ′/γ`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.2.1 ("multivalued function of `z` with branch point at `z = 0`") | `exp_pathLogIntegral` (`exp ∫_γ dt/t = z`), `dlmf_4_2_1` (every `ln z + 2kπi` is attained by a path) | `constant_of_has_deriv_right_zero`, `intervalIntegral.integral_hasDerivAt_right` |
| 4.2.2 (path not meeting `(−∞, 0]`) | `dlmf_4_2_2` | `HasDerivAt.clog_real`, `intervalIntegral.integral_eq_sub_of_hasDerivAt` |
| "single-valued analytic function on `ℂ ∖ (−∞, 0]` and real-valued … positive real numbers" | `dlmf_4_2_i_analytic`, `dlmf_4_2_i_real` | `analyticAt_clog`, `Complex.ofReal_log` |
| 4.2.3 | `dlmf_4_2_3` | `Complex.log`, `Complex.mem_slitPlane_iff_arg` |
| "The only zero of `ln z` is at `z = 1`" | `dlmf_4_2_i_zero` (`z ≠ 0`) | |
| 4.2.4, 4.2.5 | `dlmf_4_2_5`, `dlmf_4_2_5_cut` (`ln x = ln |x| + iπ`, `x < 0`) | `Complex.arg_ofReal_of_neg` |
| 4.2.6 | `dlmf_4_2_6` (every path integral is `ln z + 2kπi`) | `Complex.exp_eq_exp_iff_exists_int` |
| "`k` is the excess of the number of times the path … crosses the negative real axis in the positive sense over … the negative sense" | Not formalized (crossing count) | |
| 4.2.7 (closed definition, `x ± i0`) | `dlmf_4_2_7` (one-sided limits from the upper/lower half-planes) | `Complex.continuousWithinAt_log_of_re_neg_of_im_zero`, `Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero` |
| "`ln z` is two-valued on the cut, and discontinuous across the cut" | `dlmf_4_2_i_discontinuous` | |
| Regions of validity of 4.8.7, 4.2.37; §§4.23, 4.24, 4.37, 4.38 | Not formalized here (later sections) | |

### §4.2(ii) Logarithms to a General Base (`Azurite/Texts/DLMF/Chapter4/Section2Base.lean`)

`log_a z = ln z / ln a` is `logBase` (principal `ln = Complex.log`).  The constants are certified with AzBigExpFloat's correctly rounded `ePrecRound`, `log10EPrecRound`, `ln10PrecRound` at 80 bits, rounded down and up, each identified with Ziv's loop with fuel (`const_eq_zivLoop` in `AzBigExpFloat/Equiv/ConstantKernel.lean`, via `zivLoop_eq_of_ne_nan_threshold`) and evaluated by `decide +kernel`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.2.8 (`a, b ≠ 0, 1`) | `logBase`, `dlmf_4_2_8`; positive reals: `logBase_ofReal` | `Real.logb` |
| 4.2.9 | `dlmf_4_2_9` | |
| 4.2.10 | `dlmf_4_2_10` | |
| 4.2.11 (`e = 2.71828 18284 59045 23536 …`) | `dlmf_4_2_11` (= `dlmf_3_12_3`, all 20 decimals) | |
| 4.2.12 ("the unique positive number … such that `ln e = 1`") | `dlmf_4_2_12` | `Real.log_exp`, `Real.exp_log` |
| 4.2.13 | `dlmf_4_2_13` | `integral_one_div_of_pos` |
| 4.2.14 | `dlmf_4_2_14` | |
| 4.2.15 | `dlmf_4_2_15` | |
| 4.2.16 | `dlmf_4_2_16` | |
| 4.2.17 (`log₁₀ e = 0.43429 44819 03251 82765 …`) | `dlmf_4_2_17` (all 20 decimals; `log10E80_data`) | |
| 4.2.18 (`ln 10 = 2.30258 50929 94045 68401 …`) | `dlmf_4_2_18` (all 20 decimals; `ln1080_data`) | |
| "Napierian or hyperbolic logarithm", "common or Briggs logarithm" | Not formalized (terminology) | |

### §4.2(iii) The Exponential Function (`Azurite/Texts/DLMF/Chapter4/Section2Exp.lean`)

`exp` is `Complex.exp`; the general logarithm `Ln ζ` is `genLogSet ζ = {ln ζ + 2kπi}`, equal to the set of path integrals `∫₁^ζ dt/t` of §4.2(i) (`genLogSet_eq_pathIntegrals`).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.2.19 | `dlmf_4_2_19` | `NormedSpace.expSeries_div_hasSum_exp`, `Complex.exp_eq_exp_ℂ` |
| "an entire function of `z`, with no real or complex zeros" | `dlmf_4_2_iii_entire`, `dlmf_4_2_iii_ne_zero` | `Complex.differentiable_exp`, `Complex.exp_ne_zero` |
| "It has period `2πi`", 4.2.20 | `dlmf_4_2_20`, `dlmf_4_2_iii_periodic` (the periods are exactly `2kπi`) | `Complex.exp_periodic`, `Complex.exp_eq_one_iff` |
| 4.2.21 | `dlmf_4_2_21` | `Complex.exp_neg` |
| 4.2.22 | `dlmf_4_2_22` | `Complex.norm_exp` |
| 4.2.23 (general value of the phase) | `dlmf_4_2_23` (`exp z = |exp z| e^{iθ} ⟺ θ = Im z + 2kπ`), `dlmf_4_2_23_arg` | `Complex.exp_eq_exp_iff_exists_int` |
| 4.2.24 | `dlmf_4_2_24` | `Complex.exp_mul_I` |
| 4.2.25 (`ζ ≠ 0`) | `dlmf_4_2_25` (`genLogSet`) | |
| Hobson (1928, pp. 289–296) | Not formalized (reference) | |

### §4.2(iv) Powers (`Azurite/Texts/DLMF/Chapter4/Section2Pow.lean`)

The principal value is `Complex.cpow`; the general value is `genPowSet z a = {exp(a w) : w ∈ Ln z}`; the principal value under the closed definition (`ph z ∈ [−π, π]`, two values on the cut) is `closedPowSet z a`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.2.26 (`z ≠ 0`) | `genPowSet`, `mem_genPowSet_iff`, `genPowSet_eq` | |
| "`z⁰ = 1`", 4.2.27 | `dlmf_4_2_26_zero`, `dlmf_4_2_27` (`a = n`, and `a = −n`), `genPowSet_int` | `Complex.cpow_natCast` |
| "In all other cases, `z^a` is a multivalued function with branch point at `z = 0`" | `dlmf_4_2_iv_multivalued` (single-valued iff `a ∈ ℤ`) | `Complex.exp_eq_one_iff` |
| 4.2.28 | `dlmf_4_2_28` | `Complex.cpow_def_of_ne_zero` |
| "analytic … on `ℂ ∖ (−∞, 0]`, and is two-valued and discontinuous on the cut … unless `a ∈ ℤ`" | `dlmf_4_2_iv_analytic`, `closedPowSet`, `cpow_mem_closedPowSet`, `dlmf_4_2_iv_closed_cut` (the two values `exp(a(ln|x| ± iπ))`, equal iff `a ∈ ℤ`), `dlmf_4_2_iv_discontinuous`, `dlmf_4_2_iv_continuous_int` | `AnalyticAt.cpow` |
| 4.2.29, 4.2.30 ("unrestricted in the general case") | `dlmf_4_2_29_30` (every value `exp(a(ln|z| + iθ))`, `z = |z|e^{iθ}`), principal: `dlmf_4_2_29`, `dlmf_4_2_30` | `Complex.norm_cpow_of_ne_zero` |
| 4.2.31 | `dlmf_4_2_31` | |
| 4.2.32 | `dlmf_4_2_32` | |
| 4.2.33 | `dlmf_4_2_33` | |
| 4.2.34 | `dlmf_4_2_34` | `NormedSpace.expSeries_div_hasSum_exp`, `Real.exp_eq_exp_ℝ` |
| 4.2.35 (`a ≠ 0`, `w ≠ 0`) | `dlmf_4_2_35` (also `z ≠ 0`, where `z^a` is defined) | |
| 4.2.36 | `dlmf_4_2_36` (closed principal value, `−π ≤ Im ≤ π`); `dlmf_4_2_36_open` (Mathlib's principal value, `−π < Im ≤ π`) | `Complex.log_exp` |
| 4.2.37, "without the closed definition the `≥` and `≤` signs would have to be replaced by `>` and `<`" | `dlmf_4_2_37` (closed), `dlmf_4_2_37_open` (strict signs), `dlmf_4_2_37_open_fails` (`z = ∓i`) | `Complex.abs_arg_le_pi_div_two_iff` |
| "Unless indicated otherwise … principal value"; Levinson and Redheffer (1970) | Not formalized (convention, reference) | |

### §4.3 Graphics (`Azurite/Texts/DLMF/Chapter4/Section3.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| Figure 4.3.1 ("Parallel tangent lines at `(1,0)` and `(0,1)`", "mirror symmetry across the line `y = x`") | `dlmf_4_3_F1_tangents`, `dlmf_4_3_F1_mirror` | `Real.hasDerivAt_log`, `Real.hasDerivAt_exp` |
| Figure 4.3.2 (strip `−π < Im z < π` onto the cut `w`-plane, `w = e^z`, `z = ln w`) | `logStrip`, `dlmf_4_3_F2_bijOn`, `dlmf_4_3_F2_inverse`, `dlmf_4_3_F2_conformal` | `Complex.log_exp`, `Complex.hasDerivAt_log` |
| "Lines parallel to the real axis … map onto rays", "lines parallel to the imaginary axis … onto circles centered at the origin" | `dlmf_4_3_F2_rays`, `dlmf_4_3_F2_circles` | |
| Labelled points `A`–`F`, `C̄`, `D̄`, `Ē` (`r` real) | `dlmf_4_3_F2_points`; the edges `Im z = ±π` and the sides `x ± i0` of the cut: `dlmf_4_3_F2_edges` | |
| Figure 4.3.3 ("There is a branch cut along the negative real axis") | `dlmf_4_2_i_discontinuous` (§4.2(i)) | |
| Figure 4.3.4 (height `|e^{x+iy}|`, color the phase) | `dlmf_4_2_22`, `dlmf_4_2_23` (§4.2(iii)) | |

### §4.4 Special Values and Limits (`Azurite/Texts/DLMF/Chapter4/Section4.lean`)

Powers `e^w` are principal values `(Real.exp 1 : ℂ) ^ w` (`epow`, from 4.2.32).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.4.1 | `dlmf_4_4_1` | `Complex.log_one` |
| 4.4.2 (`ln(−1 ± i0)`) | `dlmf_4_4_2` (one-sided limits, from 4.2.7) | |
| 4.4.3 | `dlmf_4_4_3` | `Complex.log_I`, `Complex.log_neg_I` |
| 4.4.4 | `dlmf_4_4_4` | `Complex.cpow_zero` |
| 4.4.5 | `dlmf_4_4_5` | `Complex.exp_pi_mul_I` |
| 4.4.6 | `dlmf_4_4_6` | |
| 4.4.7 | `dlmf_4_4_7` | `Complex.exp_int_mul_two_pi_mul_I` |
| 4.4.8 | `dlmf_4_4_8`, `epow_pm` | `Real.cos_pi_div_three`, `Real.sin_pi_div_three` |
| 4.4.9 | `dlmf_4_4_9` | |
| 4.4.10 | `dlmf_4_4_10` | `Real.cos_pi_div_four`, `Real.sin_pi_div_four` |
| 4.4.11 | `dlmf_4_4_11` | |
| 4.4.12 | `dlmf_4_4_12` | |
| 4.4.13 (`Re a > 0`, `a ∈ ℂ`) | `dlmf_4_4_13` | `isLittleO_log_rpow_atTop` |
| 4.4.14 (`Re a > 0`, `x → 0+`) | `dlmf_4_4_14` | `tendsto_log_mul_rpow_nhdsGT_zero` |
| 4.4.15 | `dlmf_4_4_15` | `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` |
| 4.4.16 (`|ph z| ≤ ½π − δ`, `δ ∈ (0, ½π]`) | `dlmf_4_4_16` (`sectorAtInf δ`, `re_ge_of_sector`: `Re z ≥ |z| sin δ`) | `tendsto_norm_cobounded_atTop` |
| 4.4.17 | `dlmf_4_4_17` | `Complex.tendsto_one_add_div_pow_exp` |
| 4.4.18 | `dlmf_4_4_18` | `Real.tendsto_one_add_div_pow_exp` |
| 4.4.19 (`γ = 0.57721 56649 01532 86060 …`) | `dlmf_4_4_19` (limit, and all 20 decimals from `dlmf_3_12_4`, 2026-11-09) | `Real.tendsto_harmonic_sub_log` |

### §4.5 Inequalities (`Azurite/Texts/DLMF/Chapter4/Section5.lean`)

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.5.1 | `dlmf_4_5_1` | `Real.log_lt_sub_one_of_pos` |
| 4.5.2 | `dlmf_4_5_2` | |
| 4.5.3 (`0 < x ≤ 0.5828…`) | `dlmf_4_5_3` (for `0 < x < 0.5828…`), `zero_0_5828` (the zero `c`, `0.5828 < c < 0.5829`, positivity on `(0, c)`, unique in `(0, 1)`), `f453_pos_of_zero`; **erratum** `dlmf_4_5_3_endpoint` (equality at `x = c`) | `strictConcaveOn_log_Ioi`, `intermediate_value_Icc'` |
| 4.5.4 | `dlmf_4_5_4` | `Real.log_le_sub_one_of_pos` |
| 4.5.5 | `dlmf_4_5_5` | |
| 4.5.6 | `dlmf_4_5_6` | `Complex.hasSum_taylorSeries_neg_log'`, `Real.hasSum_pow_div_log_of_abs_lt_one`, `HasSum.norm_le_of_bounded` |
| Mitrinović (1964, 1970), Bullen (1998) | Not formalized (references) | |
| 4.5.7–4.5.12 (`x ≠ 0`); "When `x = 0` the inequalities become equalities" | `dlmf_4_5_7` … `dlmf_4_5_12`, `dlmf_4_5_ii_zero` | `Real.add_one_lt_exp` |
| 4.5.13 | `dlmf_4_5_13` | |
| 4.5.14 (`0 < x ≤ 1.5936…`) | `dlmf_4_5_14` (for `0 < x < 1.5936…`), `zero_1_5936` (the zero `d`, `1.5936 < d < 1.5937`, unique positive zero), `g4514_pos_of_zero`; **erratum** `dlmf_4_5_14_endpoint` (equality at `x = d`) | `strictConvexOn_exp` |
| 4.5.15 | `dlmf_4_5_15` | `Complex.exp_bound` |
| 4.5.16 | `dlmf_4_5_16` | `NormedSpace.expSeries_div_hasSum_exp`, `Real.add_one_le_exp` |
| Taylor bounds for the constants | `taylorQ`, `taylorErrQ`, `exp_taylorQ`; kernel checks `f453_lo_check`, `f453_hi_check`, `g4514_lo_check`, `g4514_hi_check` (`decide +kernel` over `ℚ`) | `Real.exp_bound` |

### §4.6 Power Series (`Azurite/Texts/DLMF/Chapter4/Section6.lean`)

The logarithmic series converge only conditionally on the boundary, so they are stated as limits of partial sums.

| Equation | Theorem | Mathlib |
|---|---|---|
| (key lemmas) | `tendsto_logSeries` (`∑ wⁿ/n = −ln(1 − w)`, `|w| ≤ 1`, `w ≠ 1`), `logPartial_cauchy` (Dirichlet's test), `hasSum_logSeries_mul`; `tendsto_oddLogSeries`, `log_div_one_add_sub`, `logPartial_sub_neg` | `Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded`, `Complex.tendsto_tsum_powerSeries_nhdsWithin_lt` (Abel), `Complex.hasSum_taylorSeries_neg_log'` |
| 4.6.1 (`|z| ≤ 1`, `z ≠ −1`) | `dlmf_4_6_1` | |
| 4.6.2 (`Re z ≥ ½`) | `dlmf_4_6_2` | `Complex.log_inv` |
| 4.6.3 (`|z − 1| ≤ 1`, `z ≠ 0`) | `dlmf_4_6_3` | |
| 4.6.4 (`Re z ≥ 0`, `z ≠ 0`) | `dlmf_4_6_4` | |
| 4.6.5 (`|z| ≥ 1`, `z ≠ ±1`) | `dlmf_4_6_5` | |
| 4.6.6 (`a > 0`, `Re z ≥ −a`, `z ≠ −a`) | `dlmf_4_6_6` | `Complex.log_mul_ofReal` |
| 4.6.7 (`|z| < 1`, binomial coefficients 1.2.6) | `dlmf_4_6_7` | `Complex.one_add_cpow_hasFPowerSeriesOnBall_zero`, `binomialSeries_apply` |
| "If `a = 0, 1, 2, …`, then the series terminates and `z` is unrestricted" (generalizes 1.2.2) | `dlmf_4_6_7_nat` | `add_pow`, `Ring.choose_natCast` |

### §4.7 Derivatives and Differential Equations (`Azurite/Texts/DLMF/Chapter4/Section7.lean`)

A branch of `Ln` on an open `U` is `IsLnBranch L U` (`L` continuous, `exp ∘ L = id` on `U`).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.7.1 | `dlmf_4_7_1` | `Complex.hasDerivAt_log` |
| 4.7.2 | `dlmf_4_7_2` (every branch) | `HasDerivAt.of_local_left_inverse` |
| 4.7.3 | `dlmf_4_7_3` (`n ≥ 1`), `iteratedDeriv_succ_eq_of_deriv_eqOn`, `iteratedDeriv_inv_eq` | `iter_deriv_inv`, `Filter.EventuallyEq.iteratedDeriv_eq` |
| 4.7.4 | `dlmf_4_7_4` | |
| 4.7.5, 4.7.6 (`f` analytic, nonvanishing) | `dlmf_4_7_6` (on a domain: `w′ = f′/f` iff `w − C ∈ Ln f`) | `IsOpen.exists_is_const_of_deriv_eq_zero` |
| 4.7.7 | `dlmf_4_7_7` | |
| 4.7.8 | `dlmf_4_7_8` | |
| 4.7.9 (`a ≠ 0`); "`ln a` is replaced by the branch of `Ln a`" | `dlmf_4_7_9`, `dlmf_4_7_9_general` | `HasDerivAt.const_cpow` |
| 4.7.10 | `dlmf_4_7_10` | `HasDerivAt.cpow_const` |
| 4.7.11 | `dlmf_4_7_11` | |
| 4.7.12, 4.7.13 | `dlmf_4_7_13` (corrected: `w = C exp(∫ f dz)`); **erratum** `dlmf_4_7_13_erratum` | |
| 4.7.14, 4.7.15 (`a ≠ 0`) | `dlmf_4_7_15` (`√a = a^{1/2}`) | `Complex.cpow_ofNat_inv_pow` |
| Kamke (1977) | Not formalized (reference) | |

### §4.8 Identities (`Azurite/Texts/DLMF/Chapter4/Section8.lean`)

`Ln z` is `genLogSet z`; the closed principal values (DLMF default, `ph ∈ [−π, π]`) are `closedLogSet z` (and `closedPowSet`); Mathlib's `Complex.log` uses `ph ∈ (−π, π]`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.8.1 ("every value … and vice versa") | `dlmf_4_8_1` (set sum) | |
| 4.8.2 | `dlmf_4_8_2` (closed); `dlmf_4_8_2_open`, `dlmf_4_8_2_open_fails` (`z₁ = z₂ = −i`) | `Complex.log_exp` |
| 4.8.3 | `dlmf_4_8_3` | |
| 4.8.4 | `dlmf_4_8_4` (closed); `dlmf_4_8_4_open` | |
| 4.8.5 | **erratum** `dlmf_4_8_5_erratum` (equality of sets only for `n = ±1`: `dlmf_4_8_5_pm_one`); inclusion `dlmf_4_8_5` | `Complex.exp_int_mul` |
| 4.8.6 | `dlmf_4_8_6` (closed); `dlmf_4_8_6_open` | |
| 4.8.7 | `dlmf_4_8_7` (closed, `|ph z| ≤ π`); `dlmf_4_8_7_open` (`ph z ≠ π`) | `Complex.log_inv` |
| 4.8.8 | `dlmf_4_8_8` | `Complex.exp_eq_exp_iff_exists_int` |
| 4.8.9 | `dlmf_4_8_9` (closed); `dlmf_4_8_9_open` | |
| 4.8.10 | `dlmf_4_8_10` | `Complex.exp_log` |
| 4.8.11 | `dlmf_4_8_11` | |
| 4.8.12 | `dlmf_4_8_12` (existence and uniqueness of `k`, `Re(−iz ln a) = Im(z ln a)`); `dlmf_4_8_12_closed` | |
| 4.8.13 | `dlmf_4_8_13` | `Real.log_rpow` |
| 4.8.14 | `dlmf_4_8_14` | `Complex.cpow_add` |
| 4.8.15 | `dlmf_4_8_15` (closed); `dlmf_4_8_15_open` | |
| 4.8.16 | `dlmf_4_8_16` | |
| 4.8.17, "The restriction on `z₁` can be removed when `z₂` is an integer" | `dlmf_4_8_17` (closed), `dlmf_4_8_17_open`, `dlmf_4_8_17_int` | `Complex.cpow_intCast` |

### §4.9 Continued Fractions (`Azurite/Texts/DLMF/Chapter4/Section9Log.lean`, `Section9Markov.lean`, `Section9Exp.lean`, `Section9PadeExp.lean`)

Convergents are `cfA/cfB` of §1.12; each theorem states that the denominators are eventually nonzero and the convergents tend to the function on DLMF's full region. No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.9.1 (`\|ph(1 + z)\| < π`) | `dlmf_4_9_1` (convergents tend to `ln(1 + z)` on the full region; even convergents = Gauss–Legendre on `(0, 1)` (`lg1_even_eq`), odd = Gauss for weight `t` (`lg1_odd_eq`); errors `lg1_err`; Markov's theorem `gauss_tendsto`) | `Complex.log` |
| 4.9.2 (`z ∈ ℂ ∖ (−∞, −1] ∪ [1, ∞)`) | `dlmf_4_9_2` (convergents = Gauss–Legendre on `(−1, 1)` (`lg2_eq`), errors `lg2_err`) | |
| 4.9.3 (three continued fractions for `e^z`, all `z ∈ ℂ`) | `dlmf_4_9_3_one`, `dlmf_4_9_3_two`, `dlmf_4_9_3_three` (convergents are Padé approximants, `cf_tendsto_of_err`; Padé convergence `padeExp_tendsto`) | |
| 4.9.4 (`n ≥ 1`) | `dlmf_4_9_4` | |
| 4.9.5 | `eSum`, `exp_sub_eSum` (Taylor remainder) | |
| §4.9(iii) | reference only | |

### §4.10 Integrals (`Azurite/Texts/DLMF/Chapter4/Section10.lean`)

Indefinite integrals `∫ f dz = F` are stated as `F′ = f` (`HasDerivAt`) on the region where the principal branches are holomorphic. No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.10.1 | `dlmf_4_10_1` (`z` off the cut) | `Complex.hasDerivAt_log` |
| 4.10.2 | `dlmf_4_10_2` | |
| 4.10.3 (`n ≠ −1`, integer) | `dlmf_4_10_3` | `hasDerivAt_zpow` |
| 4.10.4 | `dlmf_4_10_4` (`z ∉ (−∞, 1]`, so `ln z` is off the cut) | |
| 4.10.5 | `dlmf_4_10_5` (term-by-term: `integral_pow_mul_log`, `hasSum_integral01`, ζ(2)) | `hasSum_zeta_two` |
| 4.10.6 | `dlmf_4_10_6` (`hasSum_alt_inv_sq`: `∑ (−1)ⁿ/(n+1)² = π²/12`) | |
| 4.10.7 (`x > 1`) | `dlmf_4_10_7` (principal value exists and equals `li x = ln(x − 1) + ∫₀ˣ (1/ln t − 1/(t − 1)) dt`; integrand bounded by 1) | |
| 4.10.8 | `dlmf_4_10_8` | |
| 4.10.9 | `dlmf_4_10_9` (`e^{az} + b` off the cut) | |
| 4.10.10 | `dlmf_4_10_10` (`e^{az/2} + e^{−az/2}` off the cut) | |
| 4.10.11 (`ℜc > 0`) | `dlmf_4_10_11` | `integral_gaussian_complex` |
| 4.10.12 | `dlmf_4_10_12` (`u = eˣ − 1`, `integral_log_one_add_div`) | `integral_comp_mul_deriv'''` |
| 4.10.13 | `dlmf_4_10_13` | `integral_Ioi_of_hasDerivAt_of_nonneg'` |
| §4.10(iii) | reference only | |

### §4.12 Generalized Logarithms and Exponentials (`Azurite/Texts/DLMF/Chapter4/Section12.lean`)

The simplest choice is `simpleGenExp` (`φ`) / `simpleGenLog` (`ψ`) (`genLog` is taken by §3.1). In Lean `log 0 = 0`, so the integer `ℓ` of 4.12.10 is pinned down by also requiring the earlier iterates to be positive. No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.12.1–4.12.2, "strictly increasing when `0 ≤ x ≤ 1`" | `IsGenExp` | |
| "Its inverse `ψ` … is called a generalized logarithm. It, too, is strictly increasing … and" 4.12.3–4.12.4 | `IsGenLog`, `isGenLog_of_inverse` | |
| "These functions are not unique" | `genExpOf`, `isGenExp_genExpOf` (any strictly increasing `h` on `[0, 1]` with `h(0) = 0`, `h(1) = 1`), `genExp_not_unique` (`h(x) = x²`) | |
| 4.12.5 | `dlmf_4_12_5_exp`, `dlmf_4_12_5_log` | |
| 4.12.6 | `dlmf_4_12_6` | |
| 4.12.7 | `dlmf_4_12_7` | |
| "Correspondingly" (`ψ = φ⁻¹`) | `genLog_genExp`, `genExp_genLog`, `isGenLog_genLog` | |
| 4.12.8 | `dlmf_4_12_8` | |
| 4.12.9–4.12.10 | `dlmf_4_12_9` (existence, formula, uniqueness of `ℓ`) | |
| "Both `φ(x)` and `ψ(x)` are continuously differentiable" | `contDiffOn_genExp` (on `(−1, ∞)`), `contDiff_genLog` (gluing lemma `contDiffOn_glue`) | |
| Clenshaw et al., Walker, Kneser | references only | |

### §4.13 Lambert W-Function (`Azurite/Texts/DLMF/Chapter4/Section13Real.lean`, `Section13OmegaAux.lean`, `Section13Omega.lean`, `Section13Branch.lean`, `Section13Cut.lean`, `Section13Deriv.lean`, `Section13Abel.lean`, `Section13Taylor.lean`, `Section13BranchPoint.lean`, `Section13Series.lean`, `Section13SeriesD.lean`, `Section13Asymp.lean`, `Section13Figure.lean`, `Section13Zero.lean`, `Section13Moments.lean`, `Section13Integrals.lean`, `Section13Lagrange.lean`, `Section13AsympSeries.lean`, `Section13Converge.lean`) — COMPLETE (full complex scope; 4.13.9 added 2026-11-11 after §5.11); **numerics** (2026-11-09): correctly rounded `W₀`, `W₋₁` in `Azurite/AzBigExpFloat/LambertW.lean` (`lambertW0PrecRound`, `lambertWm1PrecRound`, fuel-free, see `docs/azfloat_plan.md`), and the tree function `T(x) = −W(−x)`, both real branches, in `Azurite/AzBigExpFloat/TreeT.lean` (`treeT0PrecRound`, `treeTm1PrecRound`, 2026-11-17)

`W_k(z) = ω(ln z + 2πik)` via the Wright `ω`-function, the unique solution of `y + ln y = z` (off the half-lines `L± = {t ± iπ : t ≤ −1}`; existence/uniqueness via `y = ρe^{iα}` and the strictly monotone `omegaG`). Values on the cuts are limits from above (counterclockwise continuity). Real branches: `lambertW0`, `lambertWm1`. Erratum: 4.13.1_2 on `L₋`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.13.1 | `dlmf_4_13_1` (all `k`), `dlmf_4_13_1_real`; every solution is a `W_k`: `dlmf_4_13_1_all` | |
| Real solutions: one on `[0, ∞)` (nonneg., increasing), two on `(−e⁻¹, 0)`, none below; principal branch `W₀ ≥ −1` | `dlmf_4_13_1_nonneg`, `dlmf_4_13_1_two`, `dlmf_4_13_1_none`, `strictMonoOn_lambertW0`, `strictAntiOn_lambertWm1`, `lambertW_zero_ofReal`, `lambertW_neg_one_ofReal` | |
| Figure 4.13.1 | real branches above | |
| 4.13.1_1 (`\|z\| → ∞`) | `dlmf_4_13_1_1` (`W_k(z) − (ln_k z − ln(ln_k z)) → 0` along `cobounded ℂ`; `lnk`), via `lambertW_add_log`, `tendsto_norm_lambertW`, `tendsto_log_div_lambertW` | `Real.isLittleO_log_id_atTop`, `Complex.log_mul_eq_add_log_iff` |
| `W₀` analytic on `ℂ ∖ (−∞, −e⁻¹]`, real for `z > −e⁻¹`; `W_k` analytic on `ℂ ∖ (−∞, 0]`; branch points | `analyticOnNhd_lambertW_zero`, `dlmf_4_13_W0_analytic` (via `lambertW_zero_eq_of_norm_lt_one`: `|w| < 1` ⇒ `w = W₀`), `dlmf_4_13_Wk_analytic`; `W_{±1}(x ∓ 0i) = Wm(x)`: `tendsto_lambertW_one_below`, `continuousWithinAt_lambertW_neg_one`; on the cut `x < −e⁻¹`: `continuousWithinAt_lambertW_cut` (from above), `tendsto_lambertW_cut_below` (`W_k(x − 0i) = W_{k−1}(x)`); square-root branch point `−e⁻¹`: `lambertGlue` (`W₀`/`W₁`/`W_{−1}` glued over a square-root coordinate), `continuousAt_lambertGlue`, `differentiableOn_lambertGlue` (inverse function theorem `differentiableAt_of_mul_exp` + removable singularity), `differentiableOn_vD` (`W` analytic in `(ez + 1)^{1/2}`, `\|ez + 1\| < 1`), `differentiableOn_uT`; logarithmic branch point `0` (`k ≠ 0`): `one_le_norm_lambertW`, `tendsto_norm_lambertW_zero` (`\|W_k(z)\| → ∞`), monodromy `tendsto_lambertW_below_neg` (`W_k(x − 0i) = W_{k−1}(x)`, `x < 0`), `continuousWithinAt_lambertW_above_neg` | |
| Figure 4.13.2 (sheet images) | `lambertW_im_add_arg` (`ℑW + ph W = ph z + 2πk`); `figure_4_13_2_sheet0` (`W₀` maps `firstSheet` = `\|ph(z + e⁻¹)\| < π` (`firstSheet_eq`: `= cutW0`) bijectively onto `lambertRegion0`, inside the green curve `ξ = −η cot η`; `abs_im_add_arg_lt_pi_iff`), `figure_4_13_2_sheet` (`W_k` maps `(2k − 1)π < ph z < (2k + 1)π` bijectively onto `sheetRegion k`), `mul_exp_im_eq_zero_iff` (the curves are where `we^w` is real), `lambertW_mul_exp_of_sheet` | |
| 4.13.1_2 (Wright `ω`) | `wrightOmega`, `existsUnique_omega`, `dlmf_4_13_1_2` (off `L₋`), `wrightOmega_add_log_of_Lm` (**erratum** on `L₋`), `wrightOmega_mul_exp`, `wrightOmega_eq_lambertW` (`ω(z) = W_{𝒦(z)}(e^z)`), `hasDerivAt_wrightOmega` | |
| 4.13.1_3 (tree `T`) | `dlmf_4_13_1_3` (real), `dlmf_4_13_1_3_complex` | |
| 4.13.2 | `dlmf_4_13_2`, `dlmf_4_13_2_real`, `dlmf_4_13_2_limits` (`W₀` continuous at `−e⁻¹`; `W₁(−e⁻¹ − 0i) = W_{−1}(−e⁻¹ + 0i) = −1` as half-plane limits), via `eq_neg_one_of_mul_exp` (only root of `we^w = −e⁻¹` with `\|ℑw\| ≤ 2π`) and `tendsto_neg_one_of_mul_exp` (compactness) | `IsCompact.tendsto_nhds_of_unique_mapClusterPt` |
| 4.13.3_1, 4.13.3_2 | `dlmf_4_13_3_1`, `dlmf_4_13_3_2` (real) | |
| 4.13.4 | `dlmf_4_13_4` (complex, `ℂ ∖ (−∞, 0]`), `dlmf_4_13_4_W0`, `dlmf_4_13_4_W0'`, `dlmf_4_13_4_Wm1` (real) | |
| 4.13.4_1–4.13.4_2 | `dlmf_4_13_4_1` (real `W₀`), `dlmf_4_13_4_1_complex` (all `W_k` on `ℂ ∖ (−∞, 0]`), `dlmf_4_13_4_1_W0`, `iteratedDeriv_of_lambert_ode`, `lambertP`, `lambertP_degree` (degree exactly `n`) | |
| 4.13.5–4.13.5_3 (`\|z\| < e⁻¹`) | `dlmf_4_13_5`, `dlmf_4_13_5_1` (incl. `(W₀/z)^a = e^{−aW₀}`), `dlmf_4_13_5_2`, `dlmf_4_13_5_3`; via `dW_eq` (`W₀^{(n)}(0) = (−n)^{n−1}`, Leibniz recursion from `z(1 + W)W′ = W`), `iteratedDeriv_expW`, `abel_identity` (`∑ C(n,k) k^{k−1}(y + n − k)^{n−k} = n(y + n)^{n−1}`), `norm_W0_lt_one` | `Complex.hasSum_taylorSeries_on_ball` |
| 4.13.6–4.13.8 (`\|t\| < 2√π`) | `dlmf_4_13_6` (`uT t = W(−e^{−1−t²/2})` on the sheet selected by `t`), `dlmf_4_13_6_W0` (`t ≥ 0`), `dlmf_4_13_6_Wm1` (`t ≤ 0`; `W_{−1}(x + 0i) = W₁(x − 0i)`), `dlmf_4_13_7`, `dlmf_4_13_8`; `lambertC n = (−1)^{n+1} uT^{(n)}(0)/n!` (DLMF's `(−1)^{n−1}`), from `(1 + u)u′ = −tu` by Leibniz (`uT_rec`); `c₁ = 1` from the sign of `W₀ > −1` | `Complex.hasSum_taylorSeries_on_ball`, `Complex.differentiableOn_compl_singleton_and_continuousAt_iff`, `HasStrictDerivAt.localInverse` |
| 4.13.9 | `dlmf_4_13_9` (`(2n + 1)!! c_{2n+1} = gₙ`, `gₙ = BZ.stirlingCoeff n` of 5.11.3) (`Section13Stirling.lean`): `bₖ = (k + 1)c_{k+1}(√2)^{k+1}/2` (`lambertB`) satisfies the recursion 5.11.6 by 4.13.8 (`lambertC_conv`, symmetrized `lambertC_wconv`, `lambertB_rec`), so `bₖ = aₖ` (`eq_stirlingA_of_rec`); then 5.11.5 and `2ⁿ(½)ₙ(2n + 1) = (2n + 1)!!` | `dlmf_4_13_8`, `dlmf_5_11_5`, `Nat.doubleFactorial_add_two` |
| 4.13.9_1–4.13.9_2 (`\|ez + 1\| < 1`) | `dlmf_4_13_9_1` (principal `(ez + 1)^{n/2}`; `vD_sqrt`, `sqrt_region`), `dlmf_4_13_9_2` (values `d₀`–`d₄`), `dlmf_4_13_9_2_rec`; `lambertD n = vD^{(n)}(0)/n!`, from `(1 + v)v′(p² − 1) = 2pv` (`vD_rec`); `d₁ = √2` from the sign | `cpow_nat_mul` |
| 4.13.10–4.13.11 | `dlmf_4_13_10` (for large `\|z\|` the series converges absolutely to `W_k(z)`; remainder after `N` terms `O((\|ln ξ\|/\|ξ\|)^{N+1})` along `cobounded ℂ`; `dlmfTerm10`, `lnk`), `dlmf_4_13_11` (`W_{−1}(x + 0i)` as `x → 0−`, `η = ln(−1/x)` (`eta11`); convergent near `0−`, remainder `O((ln η/η)^{N+1})`; `dlmfTerm11`). Core (`Section13Lagrange.lean`): `hasSum_lambertInner` — if `u = τ − σL(u)` (`L = −ln(1 − ·)`, `\|σ\| ≤ 1/4`, `\|τ\| ≤ 1/8`, `\|u\| ≤ 1/2`) then `L(u) = ∑ₙ∑ₘ (−1)^{n+m}[n, n−m+1] τᵐσ^{n−m}/m!`; via `hasSum_stirlingFirst` (`(−ln(1−x))ᵏ/k! = ∑ [n,k]xⁿ/n!`, `[n,k] = Nat.stirlingFirst`), the argument principle `lagL_eq_circleIntegral`, Lagrange reversion `hasSum_lambert_lagrange` (`L(u) = ∑ⱼ (−σ)ʲ Dʲ(L^{j+1})(τ)/(j+1)!`), `hasSum_lagD_div`, regrouping `sum_antidiagonal_lambertT`; `4.13.10` with `σ = 1/ξ`, `τ = ln ξ/ξ`, `u = 1 − W/ξ`; `4.13.11` with `σ = −1/η`, `τ = −ln η/η`, `u = 1 + W/η`. `dlmf_4_13_10_real` (`Section13Converge.lean`): for `k = 0` and real `z ≥ e` the series converges to `W₀(z)` — it is the Taylor series in `σ = 1/ξ` (with `ln ξ` frozen) of `g̃(σ) = 𝒲(1/σ) − 1/σ + λ`, `𝒲(s) = ω(s + ln s − λ)`, analytic for `\|σ\| < 1/r₀` with `\|W₀(−ξ/e)\| < r₀ < ξ` (`sStar_props`, green-curve monotonicity `green_re_lt`, `continuousAt_bigW`, `gTilde_eqOn`, removable singularity, `coeff_eq_of_hasSum`) | `Nat.stirlingFirst`, `DifferentiableOn.circleIntegral_sub_inv_smul`, `differentiableOn_dslope`, `Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd` |
| 4.13.12–4.13.14 | `dlmf_4_13_12`, `dlmf_4_13_13`, `dlmf_4_13_14` (real `W₀`), `dlmf_4_13_12_complex`–`dlmf_4_13_14_complex` (all `W_k`) | |
| 4.13.15–4.13.16 (on `ℂ ∖ (−∞, −e⁻¹]`) | `dlmf_4_13_16` (`W₀ = (1/π)∫₀^π ln(1 + z (sin t/t) e^{t cot t}) dt`), `dlmf_4_13_15` (by parts, `nFun`, `hasDerivAt_lamA`: `−t a′ = ((1 − t cot t)² + t²) a`); near `0`: `dlmf_4_13_16_small` (termwise against the moments `integral_lamA_pow`: `∫₀^π aⁿ = π nⁿ/n!`, proven along `w = −ln sinc t + it` with an entire primitive of `exp(n(eʷ − w))` and the circle `\|z\| = 1/sinc T`); extension: `differentiableOn_integral_log` (`one_add_mul_lamA_mem_slitPlane`, `exists_norm_one_add_mul_lamA_ge`), `isPreconnected_cutW0` | `exists_primitive_of_simplyConnected` (§1.13), `DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul`, `intervalIntegral.hasSum_integral_of_dominated_convergence`, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` |

### §4.14 Definitions and Periodicity (`Azurite/Texts/DLMF/Chapter4/Section14.lean`) — COMPLETE

Mathlib has `Complex.sin`, `cos`, `tan`, `cot`; `csc`, `sec` are defined here (`cscC`, `secC`). A pole is stated as `|f(w)| → ∞` as `w → z₀` (Lean's `x/0 = 0` makes the values at poles junk). No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.14.1–4.14.3 | `dlmf_4_14_1`, `dlmf_4_14_2`, `dlmf_4_14_3` | `Complex.exp_mul_I` |
| 4.14.4–4.14.7 | `dlmf_4_14_4`, `dlmf_4_14_5` (`cscC`), `dlmf_4_14_6` (`secC`), `dlmf_4_14_7` | `Complex.tan_eq_sin_div_cos`, `Complex.cot_eq_cos_div_sin` |
| `sin`, `cos` entire; zeros `kπ`, `(k + ½)π` | `dlmf_4_14_entire`, `dlmf_4_14_sin_zeros`, `dlmf_4_14_cos_zeros` | `Complex.sin_eq_zero_iff`, `Complex.cos_eq_zero_iff` |
| `tan`, `csc`, `sec`, `cot` meromorphic; zeros and poles | `dlmf_4_14_meromorphic`, `dlmf_4_14_tan_zeros`, `dlmf_4_14_cot_zeros`, `dlmf_4_14_csc_sec_ne_zero`, `dlmf_4_14_tan_poles`, `dlmf_4_14_cot_poles`, `dlmf_4_14_csc_poles`, `dlmf_4_14_sec_poles` (via `tendsto_norm_div_of_simple_zero`) | `MeromorphicAt.div`, `HasDerivAt.eventually_ne`, `tendsto_inv₀_nhdsNE_zero` |
| 4.14.8–4.14.10 | `dlmf_4_14_8`, `dlmf_4_14_9`, `dlmf_4_14_10` | `Complex.sin_add_int_mul_two_pi`, `Complex.tan_periodic` |

### §4.15 Graphics (`Azurite/Texts/DLMF/Chapter4/Section15.lean`) — COMPLETE (4.23.18 deferred to §4.23)

The inverse trigonometric functions are defined only in §4.23, so the definitions of §4.23(i)–(ii) are formalized here first.
* **General values** (4.23.1–4.23.2, 4.23.4–4.23.5): integrals over `C¹` paths avoiding `±1`, with the square root continued from its principal value at `t = 0` (imprecision noted in the errata).
* **Principal values**: the same integrals along paths that do not cross the cuts. These are the segment `[0, z]` for `arcsin` and `arctan`, and `[z, 0]` followed by `[0, 1]` for `arccos`. Then 4.23.7–4.23.9.

Figures 4.15.1, 4.15.3, 4.15.5 (graphs of `sin`, `cos`, `tan`, `cot`, `csc`, `sec`) and the surfaces 4.15.8, 4.15.10, 4.15.12 make no further claims; §4.14 covers those functions.

**Erratum:** the hyperbolas of Figure 4.15.7 are not rectangular in general.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.23.1 (general `Arcsin`), used throughout | `arcsinGen`, `sin_cos_of_arcsin_path` (`sin Φ = γ`, `cos Φ = g` along the path, by constancy of `γ cos Φ − g sin Φ` and `g cos Φ + γ sin Φ`; `hasDerivAt_of_sq_eq`, `eq_of_hasDerivAt_zero_Icc`), `mem_arcsinGen_iff` (values `= {w : sin w = z}`, `z ≠ ±1`) | `exists_hasDerivAt_eq_slope`, `intervalIntegral.integral_hasDerivAt_right`, `Complex.sin_eq_sin_iff` |
| 4.23.2 (general `Arccos`) | `arccosGen` (path `z → 0 → 1`), `integral_one_div_sqrt_one_sub_sq` (`∫₀¹ dt/(1 − t²)^{1/2} = π/2`), `mem_arccosGen_iff` | `intervalIntegral.intervalIntegrable_deriv_of_nonneg`, `Real.hasDerivAt_arcsin` |
| §4.23(ii) principal `arcsin`, `arccos` | `arcsinCut`, `arcsinD`, `arcsinD_props` (a general value, in the strip, `sin(arcsin z) = z`, `cos(arcsin z) = (1 − z²)^{1/2}`; IVT on `Re Φ`), `hasStrictDerivAt_arcsinD`, `arccosD`, `dlmf_4_23_16` | `HasStrictDerivAt.to_local_left_inverse`, `intermediate_value_Icc` |
| §4.23(ii) principal `arctan`; 4.23.7–4.23.9, 4.23.17 | `arctanCut`, `arctanD`, `arctanD_eq` (`= Complex.arctan`, via `hasDerivAt_arctan_of_mem`), `arccscD`, `arcsecD`, `arccotD`, `arccscGen`, `arcsecGen`, `dlmf_4_23_17` | `HasDerivAt.clog`, `Complex.ofReal_arctan` |
| Figure 4.15.2 (`Arcsin x`, `Arccos x`, principal values thickened) | `dlmf_4_15_F2` (`(−1)^k arcsin x + kπ`, `±arccos x + 2kπ`; `arcsinD x = arcsin x ∈ [−π/2, π/2]`, `arccosD x = arccos x ∈ [0, π]`) | `Real.sin_arcsin`, `Complex.cos_eq_cos_iff` |
| Figure 4.15.4 ("`arccot x` is discontinuous at `x = 0`") | `dlmf_4_15_F4` (one-sided limits `±π/2`) | `Real.tendsto_arctan_atTop`, `tendsto_inv_nhdsGT_zero` |
| Figure 4.15.6 ("Both functions are complex when `−1 < x < 1`") | `dlmf_4_15_F6` (every general value and both boundary values nonreal), `dlmf_4_15_F6_real` (`\|x\| > 1`) | `Real.abs_sin_le_one` |
| Figure 4.15.7 (strip `\|Re z\| < π/2` onto the doubly cut plane, `w = sin z`, `z = arcsin w`) | `sinStrip`, `dlmf_4_15_F7_bijOn`, `dlmf_4_15_F7_inverse`, `dlmf_4_15_F7_conformal` | `Complex.hasStrictDerivAt_sin` |
| "Lines parallel to the real axis … ellipses with foci `±1`", "… imaginary axis … rectangular hyperbolas confocal with the ellipses" | `dlmf_4_15_F7_ellipses` (`\|w − 1\| + \|w + 1\| = 2 cosh c`), `dlmf_4_15_F7_hyperbolas` (`\|w + 1\| − \|w − 1\| = 2 sin c`; `norm_sin_sub_one`, `norm_sin_add_one`); **erratum** `dlmf_4_15_F7_not_rectangular` | `Complex.cos_arg`, `Real.cosh_arsinh` |
| Labelled points `A`–`F`, `C̄`, `D̄`, `Ē` (`r` real) | `dlmf_4_15_F7_points`, `dlmf_4_15_F7_points_D`; the edges `Re z = ±π/2` and the sides of the cuts: `dlmf_4_15_F7_edges` (`tendsto_arcsinD_edge`) | `HasStrictDerivAt.map_nhds_eq` |
| Figure 4.15.9 (branch cuts of `arcsin` along `(−∞, −1]`, `[1, ∞)`) | `dlmf_4_15_F9` (holomorphic off the cuts, discontinuous at `\|x\| > 1`; `arcsinD_cut_limits`) | |
| Figure 4.15.11 (branch cuts of `arctan` along `(−i∞, −i]`, `[i, i∞)`) | `dlmf_4_15_F11` (holomorphic off the cuts, discontinuous at `iy`, `\|y\| > 1`) | `dlmf_4_2_7` (§4.2) |
| Figure 4.15.13 (branch cut of `arccsc` along `[−1, 1]`) | `dlmf_4_15_F13` (holomorphic off `[−1, 1]`, discontinuous at `0 < \|x\| < 1`; `arccscD_cut_limits`) | |
| 4.15.1–4.15.3 | `dlmf_4_15_1`, `dlmf_4_15_2`, `dlmf_4_15_3` | `Complex.sin_add_pi_div_two`, `Complex.cos_add_pi_div_two` |
| Surfaces of `arccos`, `arccot`, `arcsec` "with the aid of equations (4.23.16)–(4.23.18)" | `dlmf_4_23_16`, `dlmf_4_23_17`; 4.23.18 TODO (§4.23) | |

### §4.16 Elementary Properties (`Azurite/Texts/DLMF/Chapter4/Section16.lean`) — COMPLETE

Notes on how the tables are stated:
* Real `csc`, `sec` are written `1/sin`, `1/cos` (4.14.5–4.14.6), and complex ones are `cscC`, `secC` (§4.14).
* Table 4.16.2 holds for all complex `θ`. Lean's `x/0 = 0` makes the quotient identities hold even at poles.
* Table 4.16.3's "all square roots have their principal values when the functions are real, nonnegative, and finite" is read as the first quadrant `0 < θ < π/2`. That is where all six functions are positive and finite; elsewhere the signs follow Table 4.16.1.

No errata: all 36 entries of Table 4.16.3 were checked against the proofs.

| Equation | Theorem | Mathlib |
|---|---|---|
| Figure 4.16.1 (quadrants) | `inQuadrant` (`(q − 1)π/2 < θ < qπ/2` modulo `2π`) | |
| Table 4.16.1 (signs) | `dlmf_table_4_16_1` (via `sin_cos_signs_of_mem`) | `Real.sin_pos_of_pos_of_lt_pi`, `Real.cos_neg_of_pi_div_two_lt_of_lt`, `Real.sin_add_int_mul_two_pi` |
| Table 4.16.2 (quarter periods, change of sign) | `dlmf_table_4_16_2_sin`, `_cos`, `_tan`, `_csc`, `_sec`, `_cot` (`±` as two conjuncts) | `Complex.sin_add`, `Complex.cos_sub` |
| Table 4.16.3 (interrelations) | `dlmf_table_4_16_3_sin`, `_cos`, `_tan`, `_csc`, `_sec`, `_cot` (one per column `f(θ) = a`; `sqrt_eq_of_eq_sq`, `first_quadrant_facts`) | `Real.sqrt_sq` |

### §4.17 Special Values and Limits (`Azurite/Texts/DLMF/Chapter4/Section17.lean`) — COMPLETE

* Table 4.17.1 is stated over real `θ`, with `csc = 1/sin` and `sec = 1/cos`.
* A finite row is `TrigRow θ s c t cs se ct`, in the order `sin, cos, tan, csc, sec, cot`.
* An `∞` entry is a pole, `|f(x)| → ∞` as `x → θ` with `x ≠ θ`, transferred from the complex poles of §4.14 (`tendsto_abs_of_complex_pole`).
* The rows `7π/12, …, 11π/12` come from `θ ↦ π − θ` (`trigRow_pi_sub`), and `5π/12` from `π/2 − θ`.
* 4.17.1–4.17.3 are for complex `z → 0`, `z ≠ 0`.

No errata: every entry of the table was checked.

| Equation | Theorem | Mathlib |
|---|---|---|
| Table 4.17.1, rows `0`, `π/2`, `π` (with `∞` entries) | `dlmf_table_4_17_1_0`, `dlmf_table_4_17_1_pi_div_two`, `dlmf_table_4_17_1_pi` | `dlmf_4_14_csc_poles`, `dlmf_4_14_cot_poles`, `dlmf_4_14_tan_poles`, `dlmf_4_14_sec_poles` (§4.14) |
| Table 4.17.1, rows `π/12`, `π/6`, `π/4`, `π/3`, `5π/12` | `dlmf_table_4_17_1_pi_div_twelve` (`sin_pi_div_twelve_eq`, `cos_pi_div_twelve_eq`), `_pi_div_six`, `_pi_div_four`, `_pi_div_three`, `_five_pi_div_twelve` (`trigRow_of`) | `Real.sin_pi_div_six`, `Real.cos_pi_div_four`, `Real.sin_pi_div_three` |
| Table 4.17.1, rows `7π/12`, `2π/3`, `3π/4`, `5π/6`, `11π/12` | `dlmf_table_4_17_1_seven_pi_div_twelve`, `_two_pi_div_three`, `_three_pi_div_four`, `_five_pi_div_six`, `_eleven_pi_div_twelve` | `Real.sin_pi_sub`, `Real.cos_pi_sub` |
| 4.17.1–4.17.2 | `dlmf_4_17_1`, `dlmf_4_17_2` (derivative quotients at `0`) | `hasDerivAt_iff_tendsto_slope`, `Complex.hasDerivAt_tan` |
| 4.17.3 | `dlmf_4_17_3` (`1 − cos z = 2 sin²(z/2)` and 4.17.1) | `Complex.cos_two_mul` |

### §4.18 Inequalities (`Azurite/Texts/DLMF/Chapter4/Section18.lean`) — COMPLETE

Conventions, none of which are errata:
* In 4.18.3, `sin x / x` at `x = 0` means its limit `1`. The main statement uses `Real.sinc`, and a quotient form covers `0 < x ≤ π`.
* 4.18.7 is stated for `y ≠ 0`, since `csch 0 = ∞`.
* `csc z` is `cscC`, and `csch |y|` is `1/sinh |y|`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.18.1 (Jordan) | `dlmf_4_18_1` | `Real.mul_le_sin`, `Real.sin_le` |
| 4.18.2 | `dlmf_4_18_2` | `Real.le_tan` |
| 4.18.3 | `dlmf_4_18_3` (`Real.sinc`), `dlmf_4_18_3'` (`0 < x ≤ π`) | `Real.cos_le_sinc`, `Real.sinc_le_one` |
| 4.18.4 | `dlmf_4_18_4`. DLMF's proof: `sin_pi_mul_le_four_mul` (`f′` convex since `f‴ ≥ 0`, and `f(0) = f(1/2) = 0`, by MVT and chord), `pi_mul_lt_sin_pi_mul` (`g′ > 0` via Jordan applied to `π/2 − πx`); symmetry `x ↦ 1 − x` | `MonotoneOn.convexOn_of_deriv`, `strictMonoOn_of_deriv_pos`, `exists_hasDerivAt_eq_slope`, `Real.mul_lt_sin` |
| 4.18.5–4.18.6 | `dlmf_4_18_5`, `dlmf_4_18_6` (`\|sin z\|² = sin² x + sinh² y`, `\|cos z\|² = cos² x + sinh² y`: `norm_sin_sq_eq`, `norm_cos_sq_eq`) | `Real.cosh_sq` |
| 4.18.7 | `dlmf_4_18_7` (`y ≠ 0`) | `Real.abs_sinh` |
| 4.18.8 | `dlmf_4_18_8` (from 4.18.6, `\|y\| ≤ \|z\|`) | `Real.cosh_le_cosh` |
| 4.18.9 | `dlmf_4_18_9` (Maclaurin series, `norm_sin_le_of_bound`) | `Complex.hasSum_sin`, `Real.hasSum_sinh`, `tsum_of_norm_bounded` |
| 4.18.10 | `dlmf_4_18_10` (`cosh 1 < 2`, `\|sin z\| ≤ \|z\| sinh 1 ≤ (6/5)\|z\|`) | `Real.exp_one_lt_d9` |

### §4.19 Maclaurin Series and Laurent Series (`Azurite/Texts/DLMF/Chapter4/Section19.lean`, `Section19Sec.lean`, `Section19Log.lean`) — COMPLETE

* **Notation.** `B_n` is Mathlib's `bernoulli` (`B₁ = −1/2`, the DLMF convention). The DLMF index `n ≥ 1` is written `n = m + 1`, and the coefficients are rational functions of `m` (`cotCoeff`, `tanCoeff`, …).
* **Euler numbers.** These are defined only in §24.2(ii). They are formalized from DLMF 24.2.6 as `n!` times the Taylor coefficients of `2eᵗ/(e^{2t} + 1)` (`eulerNumber`), with the expansion on `|t| < π/2` proven (`hasSum_eulerGen`).
* **Proof route.** No generating function of `B_n` is needed. `cot` comes from the Mittag-Leffler series and `ζ(2k)`, and `tan`, `csc` from `cot` identities. The logarithms come from `∑ₖ ln(1 − u/k²)`, which is summed by `ζ(2k)`; its exponential is Euler's sine product, and its imaginary part is bounded by `π`.
* **`z = 0`** in 4.19.7–4.19.9: both sides are `0` (Lean's `x/0 = 0`, `ln 0 = 0`; DLMF's value there is `ln 1 = 0`).

No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.19.1–4.19.2 | `dlmf_4_19_1`, `dlmf_4_19_2` | `Complex.hasSum_sin`, `Complex.hasSum_cos` |
| 4.19.6 (`0 < \|z\| < π`) | `dlmf_4_19_6`, `cotCoeff`, displayed terms `cotCoeff_values`; tools `hasSum_swap_of_summable_norm`, `hasSum_zeta_add_two`, `mem_integerComplement_of_norm_lt_one` | `cot_series_rep'`, `summable_cotTerm`, `hasSum_zeta_nat`, `HasSum.prod_fiberwise` |
| 4.19.3 (`\|z\| < π/2`) | `dlmf_4_19_3` (`tan z = cot z − 2 cot 2z`), `tanCoeff`, `tanCoeff_values` (`bernoulli_values`, with `bernoulli'_six`/`_eight` from §3.5) | `bernoulli'_four` |
| 4.19.4 (`0 < \|z\| < π`) | `dlmf_4_19_4` (`csc z = cot(z/2) − cot z`), `cscCoeff`, `cscCoeff_values` | |
| 4.19.5 (`\|z\| < π/2`) | `eulerGen`, `eulerNumber` (DLMF 24.2.6), `hasSum_eulerGen`, `eulerNumber_odd`, `eulerNumber_rec` (Leibniz on `eulerGen · cosh = 1`), `eulerNumber_values` (`E₂ = −1`, `E₄ = 5`, `E₆ = −61`), `dlmf_4_19_5`, `secCoeff_values` | `Complex.hasSum_taylorSeries_on_ball`, `iteratedDeriv_mul`, `iteratedDeriv_comp_neg`, `Complex.iteratedDeriv_even_cosh` |
| 4.19.7 (`\|z\| < π`) | `logSinSum`, `logSinSum_hasSum` (double series over `k`, `n`; `hasSum_rows_cols`), `exp_logSinSum` (Euler product), `abs_im_logSinSum_lt`, `log_sin_div_eq`, `dlmf_4_19_7`, `logSinCoeff` | `euler_sineTerm_tprod`, `HasSum.cexp`, `hasSum_taylorSeries_log`, `norm_log_one_add_half_le_self`, `hasSum_zeta_two` |
| 4.19.8 (`\|z\| < π/2`) | `dlmf_4_19_8` (`cos z = (sin 2z/2z)/(sin z/z)`, branch from `\|arg cos z\| < π/2`, `abs_im_logSinSum_lt_half`), `logCosCoeff` | `Complex.exp_eq_exp_iff_exists_int`, `Complex.abs_arg_lt_pi_div_two_iff` |
| 4.19.9 (`\|z\| < π/2`) | `dlmf_4_19_9` (`ln(sin z/z) − ln cos z`), `logTanCoeff` | `Complex.log_exp` |

### §4.20 Derivatives and Differential Equations (`Azurite/Texts/DLMF/Chapter4/Section20.lean`) — COMPLETE

* The derivatives of `tan`, `csc`, `sec`, `cot` are stated away from their poles, with `csc` as `cscC` and `sec` as `secC` (§4.14).
* The differential equations are solved on a domain `D` (open and preconnected) for holomorphic `w`, with `deriv`.

**Imprecision (errata):** 4.20.13–4.20.14 omit the singular solutions `±1/a` and `±i/a`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.20.1–4.20.6 | `dlmf_4_20_1`, …, `dlmf_4_20_6` | `Complex.hasDerivAt_sin`, `Complex.hasDerivAt_tan`, `HasDerivAt.div` |
| 4.20.7–4.20.8 | `dlmf_4_20_7`, `dlmf_4_20_8` (induction) | `iteratedDeriv_succ`, `Complex.sin_add_pi_div_two` |
| 4.20.9, 4.20.12 | `dlmf_4_20_12` (`w cos(az) − w′ sin(az)/a` and `w sin(az) + w′ cos(az)/a` are constant) | `IsOpen.exists_is_const_of_deriv_eq_zero`, `DifferentiableOn.deriv` |
| 4.20.10, 4.20.13 | `dlmf_4_20_13` (`w′(w″ + a²w) = 0`, `mul_eq_zero_dichotomy`; the constant `c` from `e^{ic} = aB + i aA`), `dlmf_4_20_13_singular` | `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` |
| 4.20.11, 4.20.14 | `dlmf_4_20_14` (`p = aw`. If `p` reaches `±i` then it is constant, by `zero_propagation_of_deriv_eq_mul`, which uses a local primitive on a disc. Otherwise `g = (p − i)/(p + i)` solves `g′ = 2ia g`, so `g = C e^{2iaz}` by `dlmf_4_7_13`.), `dlmf_4_20_14_singular` | `DifferentiableOn.isExactOn_ball` |

### §4.21 Identities (`Azurite/Texts/DLMF/Chapter4/Section21.lean`) — COMPLETE

* Each `±` is stated as two conjuncts.
* `tan`/`cot` identities are stated where the needed `cos`/`sin` are nonzero.
* `ph` is `Complex.arg`.

**Erratum:** De Moivre's theorem for non-integer `n` fails at `Re z = −π` (§4.21(iii)).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.21.1 | `dlmf_4_21_1` | `Real.cos_pi_div_four`, `Real.sin_pi_div_four` |
| 4.21.1_5 (`A, B ∈ ℝ`) | `dlmf_4_21_1_5` | `Complex.cos_arg`, `Complex.sin_arg`, `Complex.norm_add_mul_I` |
| 4.21.2–4.21.3 | `dlmf_4_21_2`, `dlmf_4_21_3` | `Complex.sin_add`, `Complex.cos_sub` |
| 4.21.4–4.21.5 | `dlmf_4_21_4` (`cos u, cos v ≠ 0`), `dlmf_4_21_5` (`sin u, sin v ≠ 0`) | `div_div_div_cancel_right₀` |
| 4.21.6–4.21.9 | `dlmf_4_21_6`, …, `dlmf_4_21_9` (`half_sum_diff`) | |
| 4.21.10–4.21.11 | `dlmf_4_21_10`, `dlmf_4_21_11` | |
| 4.21.12–4.21.14 | `dlmf_4_21_12`, `dlmf_4_21_13` (`cos z ≠ 0`), `dlmf_4_21_14` (`sin z ≠ 0`); at a pole both sides would be `0` and `1` in Lean's `x/0 = 0` | `Complex.sin_sq_add_cos_sq` |
| 4.21.15–4.21.20 | `dlmf_4_21_15`, …, `dlmf_4_21_20` | `Complex.cos_add`, `Complex.sin_sub` |
| 4.21.21–4.21.23 (`±` roots) | `dlmf_4_21_21`, `dlmf_4_21_22`, `dlmf_4_21_23` (`eq_or_eq_neg_cpow_half`; the other forms of 4.21.23 hold everywhere); real sign resolution `dlmf_4_21_21_real` (`0 ≤ x ≤ 2π`), `dlmf_4_21_22_real` (`\|x\| ≤ π`), `dlmf_4_21_23_real` (`0 ≤ x < π`) | `sq_cpow_one_half` (§4.15), `Complex.cos_two_mul` |
| 4.21.24–4.21.26 | `dlmf_4_21_24`, `dlmf_4_21_25`, `dlmf_4_21_26` | `Complex.tan_neg` |
| 4.21.27–4.21.29 | `dlmf_4_21_27`, `dlmf_4_21_27_tan`, `dlmf_4_21_28`, `dlmf_4_21_28_tan`, `dlmf_4_21_29` (`tan` forms need `cos z ≠ 0`, `cot` forms `sin z ≠ 0`) | `mul_div_mul_right` |
| 4.21.30–4.21.33 | `dlmf_4_21_30`, …, `dlmf_4_21_33` | `Complex.sin_three_mul`, `Complex.cos_three_mul` |
| 4.21.34 (De Moivre) | `dlmf_4_21_34` (`n ∈ ℤ`), `dlmf_4_21_34_complex` (`n ∈ ℂ`, `−π < Re z ≤ π`); **erratum** `dlmf_4_21_34_erratum` (at `Re z = −π` it holds iff `n ∈ ℤ`) | `Complex.exp_int_mul`, `Complex.log_exp`, `Complex.exp_eq_one_iff` |
| 4.21.35 | `dlmf_4_21_35` (`sin_eq_exp_form`, `prod_one_sub_rootsOfUnity_mul`) | `X_pow_sub_C_eq_prod`, `Complex.isPrimitiveRoot_exp`, `Finset.sum_range_id_mul_two` |
| 4.21.36 | `dlmf_4_21_36` (`cos(z/2) ≠ 0`; `dt/dz = (1 + t²)/2 ≠ 0`) | `Complex.hasDerivAt_tan` |
| 4.21.37–4.21.38 (`z = x + iy`) | `dlmf_4_21_37`, `dlmf_4_21_38` | `Complex.sin_add_mul_I`, `Complex.cos_add_mul_I` |
| 4.21.39–4.21.40 | `dlmf_4_21_39`, `dlmf_4_21_40` (multiply by `2 cos z̄`, `2 sin z̄` and use 4.21.15–4.21.17; valid everywhere, `div_eq_mul_div_mul_of_imp`) | `Complex.cos_conj`, `Complex.sin_mul_I`, `Complex.cos_mul_I` |
| 4.21.41–4.21.43 | `dlmf_4_21_41`, `dlmf_4_21_42`, `dlmf_4_21_43` (`norm_sin_sq_eq`, `norm_cos_sq_eq` from §4.18) | `Real.sqrt_div'`, `Real.cosh_two_mul` |

### §4.22 Infinite Products and Partial Fractions (`Azurite/Texts/DLMF/Chapter4/Section22.lean`) — COMPLETE

Products and sums over `n ≥ 1` are indexed by `n + 1` (and odd numbers `2n − 1` by `2n + 1`), `n ≥ 0`. No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.22.1 | `dlmf_4_22_1` (partial products converge for all `z`, multipliable, `sin z = z ∏'`) | `Complex.tendsto_euler_sin_prod`, `multipliable_one_sub_of_summable` |
| 4.22.2 (all `z`) | `dlmf_4_22_2`. Non-real `z`: `hasProd_cos_of_im_ne`, splitting the sine product at `2z/π` into odd factors (cosine) and even factors (sine at `z/π`). Then continuity of the product (uniform convergence on discs) and density of `{Im ≠ 0}` | `euler_sineTerm_tprod`, `HasProd.even_mul_odd`, `Summable.hasProdUniformlyOn_one_add`, `TendstoUniformlyOn.continuousOn` |
| 4.22.3 (`z ≠ nπ`) | `dlmf_4_22_3` (`hasSum_cot_sub_inv`) | `cot_series_rep'`, `summable_cotTerm` |
| 4.22.4 (`z ≠ nπ`) | `dlmf_4_22_4`. `G(w) = ∑ₙ 1/((z − nπ)(w − nπ))` equals `(cot z − cot w)/(w − z)`, and `G` is continuous at `z` by the M-test (`exists_norm_sub_int_mul_pi_ge`, `summable_norm_inv_sub_sq`), so `G(z) = −cot′(z)` | `EisensteinSeries.linear_right_summable`, `continuousOn_tsum`, `tsum_of_add_one_of_neg_add_one`, `dlmf_4_20_6` |
| 4.22.5 (`z ≠ nπ`) | `dlmf_4_22_5` (`csc z = cot(z/2) − cot z`, even/odd split) | `HasSum.even_add_odd` |

### §4.23 Inverse Trigonometric Functions (`Azurite/Texts/DLMF/Chapter4/Section23.lean`, §4.23(viii) in `Section23Gudermannian.lean`; definitions in `Section15.lean`) — COMPLETE

The definitions were formalized in §4.15 from the 4.23(i) integrals:
* general values `arcsinGen`, `arccosGen`, `arccscGen`, `arcsecGen`;
* principal values `arcsinD`, `arccosD`, `arctanD`, `arccscD`, `arcsecD`, `arccotD`.

A branch point `c` is formalized as: there is no continuous single-valued branch on any punctured disc around `c`. Everything reduces to `no_continuous_sqrt_punctured`, proved by an IVT argument on the circle.

**Imprecision (errata):** `Arccsc` and `Arcsec` also branch at `0`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.23.1–4.23.2 | `arcsinGen`, `arccosGen`, `mem_arcsinGen_iff`, `mem_arccosGen_iff` (§4.15) | |
| 4.23.3 | `arctanGen` (`C¹` paths avoiding `±i`), `exp_of_arctan_path` (`e^{2iΦ}(1 − iγ) = 1 + iγ`), `mem_arctanGen_iff` (values = solutions of `tan w = z`, `cos w ≠ 0`; `exists_cos_ne_zero_path`) | `Complex.hasDerivAt_tan` |
| 4.23.4–4.23.6 | `arccscGen`, `arcsecGen` (§4.15), `arccotGen`, `dlmf_4_23_4_6` | |
| "Each of the six functions is a multivalued function" | `dlmf_4_23_i_multivalued` (`w`, `w + 2π` resp. `w + π`) | `Complex.sin_surjective`, `Complex.cos_surjective`, `Complex.tan_arctan` |
| Branch points `±i` (`Arctan`, `Arccot`), `±1` (the other four) | `dlmf_4_23_i_branch_points` (`no_arcsin_branch`, `no_arccos_branch`, `no_arctan_branch`, `no_arccsc_branch`, `no_arcsec_branch`, `no_arccot_branch`; `exp_sq_mul_of_tan`, `inv_branch_aux`); **imprecision** `dlmf_4_23_i_branch_zero` (`Arccsc`, `Arcsec` at `0`) | `intermediate_value_uIcc`, `IsPreconnected.intermediate_value₂` |
| §4.23(ii) principal values = integrals along non-crossing paths | `dlmf_4_23_ii_principal_mem` | |
| "two-valued on the corresponding cuts" | `dlmf_4_23_ii_two_valued` (`arcsinD_cut_limits`, `arctanD_cut_limits` from §4.15) | |
| "real on the part of the real axis that remains" | `dlmf_4_23_ii_real` | `Real.arcsin`, `Real.arctan` |
| 4.23.7–4.23.9 | `dlmf_4_23_7_9` | |
| "analytic in the cut plane", Figures 4.23.1(i)–(iv) | `dlmf_4_23_ii_analytic` (`one_div_mem_arctanCut`) | |
| 4.23.10–4.23.15 | `dlmf_4_23_10`, …, `dlmf_4_23_15` (from the integrals; valid for all `z`) | `intervalIntegral.integral_neg` |
| 4.23.16–4.23.17 | `dlmf_4_23_16`, `dlmf_4_23_17` (§4.15) | |
| 4.23.18 (`ℜz ≷ 0`) | `dlmf_4_23_18` (`log_add_log_of_mul_eq_neg_one`: `ρ(z) ρ(1/z) = −1`, same half-plane) | `Complex.exp_eq_exp_iff_exists_int`, `Complex.arg_lt_pi_iff` |
| 4.23.19, 4.23.22 (`z ∈ ℂ ∖ ((−∞, −1) ∪ (1, ∞))`, endpoints `±1` included) | `dlmf_4_23_19`, `dlmf_4_23_22`. `u = (1 − z²)^{1/2} + iz` has `u (u′) = 1` with `ℜu > 0` (`re_pos_of_mul_eq_one`), so `−i ln u` lies in the strip and has `sin = z`; `arcsinD_one`, `arcsinD_neg_one` | `Complex.abs_arg_lt_pi_div_two_iff`, `Complex.log_I` |
| 4.23.23 (Kahan) | `dlmf_4_23_23` (`w = p + iq`, `w (p − iq) = 1`, `0 < arg w < π/2`, `cos(−2i ln w) = z`) | `Complex.arg_nonneg_iff` |
| 4.23.20–4.23.21, 4.23.24–4.23.25 (on the cuts) | `dlmf_4_23_20_21`, `dlmf_4_23_24_25` (limits from the two sides, `ln((x² − 1)^{1/2} ± x) = arcosh \|x\|`) | `Real.cosh_arcosh`, `Real.arcosh_pos` |
| 4.23.26 | `dlmf_4_23_26` (`(i + z)/(i − z) = ρ(z)⁻¹`) | `Complex.log_inv` |
| 4.23.27 (on the cuts) | `dlmf_4_23_27` (`arctanD_cut_tendsto`, §4.15) | `Real.log_inv` |
| "`1/(x + i0) = (1/x) − i0`" | `dlmf_4_23_iv_inv_side` | |
| 4.23.28–4.23.33 (fundamental property) | `dlmf_4_23_31`, `dlmf_4_23_32` (off the cuts and at `±1`), `dlmf_4_23_33` (`Complex.arctan`, all `z ≠ ±i`), `dlmf_4_23_33'` (`arctanD`). General lemmas: `sin_eq_iff_neg_one_zpow`, `cos_eq_iff_pm`, `tan_eq_iff_add_int_mul_pi` | `Complex.sin_eq_sin_iff`, `Complex.cos_eq_cos_iff`, `Complex.sin_eq_zero_iff` |
| `w = Arcsin z`, `Arccos z`, `Arctan z` | `dlmf_4_23_31_gen`, `dlmf_4_23_32_gen`, `dlmf_4_23_33_gen` | |
| on the cuts (two-valued principal values) | `dlmf_4_23_31_cut`, `dlmf_4_23_32_cut` (either side value), `arctan_cut_value` (`Complex.arctan` = right-side value of 4.23.27) | `Complex.arg_ofReal_of_neg` |
| 4.23.37–4.23.38 | `alphaA`, `betaA`; `alphaA_betaA_facts` (`αβ = x`, `(α² − 1)(1 − β²) = y²`, `α ≥ 1`, `β² ≤ 1`, by the triangle inequality), `betaA_sq_lt_one` (off the cuts) | `norm_sub_le`, `abs_norm_sub_norm_le` |
| 4.23.34–4.23.35 (`±z ∉ (1, ∞)`) | `dlmf_4_23_34` (the right side has `sin = z` by 4.21.37 and lies in the strip; `injOn_sin_sinStrip`; endpoints `±1` separately), `dlmf_4_23_35` (via 4.23.16) | `Real.sign`, `Real.cos_arcsin`, `Real.sinh_arcosh`, `Real.arccos_eq_pi_div_two_sub_arcsin` |
| 4.23.36 (`\|z\| < 1`) | `dlmf_4_23_36` (`arctanD_eq`; `ℜ((1 + iz)/(1 − iz)) = (1 − x² − y²)/N > 0`, `arg_eq_arctan_of_re_pos`) | `Complex.div_re`, `Complex.div_im` |
| Table 4.23.1 (rows `−1`, `0`, `1`) | `dlmf_table_4_23_1_neg_one`, `dlmf_table_4_23_1_zero`, `dlmf_table_4_23_1_one` (`arcsinD_ofReal_Icc`, `arccosD_ofReal_Icc`) | `Real.arctan_one` |
| Table 4.23.1, `arccot 0 = ∓½π` | **imprecision** `dlmf_table_4_23_1_arccot_zero` (one-sided limits `±½π` as `x → 0±`) | `tendsto_inv_nhdsGT_zero`, `Real.tendsto_arctan_atTop` |
| Table 4.23.1 (rows `±∞`) | `dlmf_table_4_23_1_top`, `dlmf_table_4_23_1_bot` (limits along the real axis; `arccscD_ofReal`, `tendsto_arccscD_of`, `tendsto_arccotD_of`) | `Real.tendsto_arctan_atBot`, `tendsto_inv_atTop_zero` |
| Interrelations via Table 4.16.3 | `inv_trig_first_quadrant`; `dlmf_4_23_vii_sin`, `_cos`, `_tan`, `_csc`, `_sec`, `_cot` (each off-diagonal entry of Table 4.16.3, `dlmf_table_4_16_3_*`); DLMF's example `dlmf_4_23_vii_example` | `Real.arcsin_sin`, `Real.arccos_cos`, `Real.arctan_tan` |
| 4.23.42 needs `arcsinh`, …, `arccoth` (defined only in §4.37) | real-variable principal values from DLMF 4.37.1–4.37.3, 4.37.7–4.37.9: `arcsinhR`, `arccoshR`, `arctanhR`, `arccschR`, `arcsechR`, `arccothR`; bridges `arcsinhR_eq`, `arccoshR_eq` (improper at `1`), `arctanhR_eq` | `Real.hasDerivAt_arsinh`, `Real.hasDerivAt_arcosh`, `intervalIntegral.intervalIntegrable_deriv_of_nonneg`, `Real.artanh_eq_half_log` |
| 4.23.39 | `gd` | |
| 4.23.40 | `dlmf_4_23_40` (`gd_eq_arctan` by FTC; `gd_trig`: `sin gd = tanh`, `cos gd = sech`; `tan_gd`); **erratum** `dlmf_4_23_40_cos` (`arccos(sech x) = arcsec(cosh x) = gd \|x\|`), `dlmf_4_23_40_cos_nonneg`, `dlmf_4_23_40_cos_neg` | `Real.sin_arctan`, `Real.cos_arctan`, `Real.cosh_abs` |
| 4.23.41 (inverse of `gd`) | `gdInv`, `gd_mem`, `gdInv_gd`, `gd_gdInv` | `Real.artanh_tanh`, `Real.tanh_artanh` |
| 4.23.42 | `dlmf_4_23_42` (`gdInv_eq_artanh` by FTC, `gdInv_eq_log`, `tan_half_add_pi_div_four`); **erratum** `dlmf_4_23_42_cosh` (`arccosh(sec x) = arcsech(cos x) = gd⁻¹ \|x\|`) | `Real.artanh_neg`, `Real.arcosh_nonneg` |

### §4.24 Inverse Trigonometric Functions: Further Properties (`Azurite/Texts/DLMF/Chapter4/Section24.lean`) — COMPLETE

All principal values are the 4.23(i) integrals (`arcsinD`, `arccosD`, `arctanD`).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.24.1 (`\|z\| ≤ 1`, absolutely) | `dlmf_4_24_1`; inside the disc `hasSum_arcsinD` (binomial series of the 4.23.1 integrand `hasSum_one_sub_cpow_neg_half` from `dlmf_4_6_7` via `choose_neg_half_mul_neg_one_pow`, integrated termwise); `summable_arcsinCoeff` (partial sums ≤ `arcsin 1`); boundary by `continuousOn_arcsinD_closedBall` (4.23.19 at `±1`) | `intervalIntegral.hasSum_integral_of_dominated_convergence`, `continuousOn_tsum`, `Set.EqOn.of_subset_closure`, `summable_of_sum_range_le` |
| 4.24.2 (`\|1 − z\| ≤ 2`, absolutely) | `dlmf_4_24_2` via `arccosD_eq_two_mul_arcsinD` (`arccos z = 2 arcsin(((1 − z)/2)^{1/2})`; off the cut by injectivity of `sin` on the strip, on the cut `1 < z ≤ 3` from the integral values `arcsinD_of_one_lt` (`½π − i arccosh x`), `arcsinD_I_mul` (`i arcsinh y`), `arcosh_eq_two_mul_arsinh`). On the cut the series gives the value of the 4.23(i) integral (the limit from below). | `Complex.ofReal_cpow_of_nonpos`, `Complex.log_ofReal_mul`, `intervalIntegral.integral_add_adjacent_intervals` |
| 4.24.3 (`\|z\| ≤ 1`, `z ≠ ±i`) | `dlmf_4_24_3` (partial sums; conditionally convergent on `\|z\| = 1`; `tendsto_oddLogSeries` from §4.6), `dlmf_4_24_3_hasSum` (`\|z\| < 1`) | `Complex.hasSum_arctan` |
| 4.24.4 (`ℜz ≷ 0`, `\|z\| ≥ 1`) | `dlmf_4_24_4` (`arctanD_eq_sub_arctanD_inv` from 4.23.18) | |
| 4.24.5 (`ℜ(z²) > −½`) | `dlmf_4_24_5` (geometric series in `t(1 − s²)` integrated termwise; `integral_one_sub_sq_pow` = `2·4⋯(2n)/(3·5⋯(2n + 1))` by parts); the condition is `\|z²/(1 + z²)\| < 1` (`norm_div_one_add_lt_one_iff`) | `intervalIntegral.integral_mul_deriv_eq_deriv_mul` |
| 4.24.6 (between the rectangular hyperbolas) | `dlmf_4_24_6` | |
| 4.24.7–4.24.9, 4.24.12 (off the cuts) | `dlmf_4_24_7` (`hasStrictDerivAt_arcsinD`, §4.15), `dlmf_4_24_8` (via 4.23.16), `dlmf_4_24_9` (`= Complex.arctan` near `z`), `dlmf_4_24_12` (`z ≠ 0`, `1/z` off the cut) | `HasDerivAt.congr_of_eventuallyEq`, `hasDerivAt_inv` |
| 4.24.10–4.24.11 (`ℜz ≷ 0`) and the remark on the two signs | `dlmf_4_24_10`, `dlmf_4_24_11`; `mul_cpow_half_one_sub_inv_sq` (`z(1 − z⁻²)^{1/2} = ±(z² − 1)^{1/2}`: both square to `z² − 1` and `ℜ(· conj z) > 0` singles out the sign) | `Complex.mul_conj` |
| §4.24(iii) interpretation (sets of general values, square roots either value) | general values `arcsinGen`, `arccosGen`, `arctanGen`, `arccotGen` (§4.15/§4.23); `σ = ±1`; arguments `±1` excluded (4.23.1 paths avoid `±1`) | |
| 4.24.13 | **erratum** `dlmf_4_24_13` (only LHS ⊆ RHS), `dlmf_4_24_13_converse_fails` (`u = v = ½`, `w = ⅔π`) | `Complex.sin_add` |
| 4.24.14 | `dlmf_4_24_14` (set equality; `exists_cos_eq_mul_sin_eq` picks the sign of `sin b`) | `Complex.cos_eq_cos_iff`, `Complex.cos_surjective` |
| 4.24.15 | `dlmf_4_24_15` (set equality, `1 ∓ uv ≠ 0`, `v ≠ ±i`) | `Complex.tan_arctan` |
| 4.24.16 | first equality `dlmf_4_24_16` (set equality); second equality **erratum** `dlmf_4_24_16_arccos` (only LHS ⊆ RHS), `dlmf_4_24_16_arccos_converse_fails` (`u = v = ½`, `w = −½π`) | `Complex.sin_eq_sin_iff`, `Complex.sin_surjective` |
| 4.24.17 | `dlmf_4_24_17` (both equalities, from 4.24.15 and 4.23.6) | |

### §4.25 Continued Fractions (`Azurite/Texts/DLMF/Chapter4/Section25.lean`) — COMPLETE

Convergents are `cfA a b r / cfB a b r` (§1.12); each formula: denominators eventually nonzero and convergents → the function, on DLMF's full regions.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.25.1 (`z ≠ ±½π, ±(3/2)π, …`) | `dlmf_4_25_1`: `Yᵣ = Bᵣ − iAᵣ` (reverse Bessel `θᵣ(−iz)`), `hasDerivAt_tanY` (`Yᵣ′ = −iYᵣ + zYᵣ₋₁`), `tanU` (`uᵣ = e^{iz}Yᵣ/(2r−1)!!`, `uᵣ′ = z uᵣ₋₁/(2r−1)`), `tendsto_tanU` (mean value inequality + uniform bound on a ball), `tan_cf_neg` | `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `Complex.cos_eq_zero_iff` |
| 4.25.4 (cut plane, Figure 4.23.1(ii)) | `dlmf_4_25_4` from `dlmf_4_9_2` at `iz` (`cfP_scale_first`, `cfQ_change_first`) | |
| 4.25.3 (cut plane, Figure 4.23.1(i)) | `dlmf_4_25_3` (`Section25Arcsin.lean`): CF in `w = z²` (`asinWa`, `asin_cf_eq`); `asPhi` with `asPhi_split`/`asPhi_mul`/`asPhi_parts`; errors `asin_err` (`E_{2k} = (2k)! w^{2k} Φ(2k,k,k+1)`, `E_{2k+1} = (2k+1)! w^{2k+1} Φ(2k,k+1,k+1)`); weights `asinOmega` = `1/(2√(1+t))`, `asinOmega1` = `−t·asinOmega` on `(−1,0)` (`integral_asinOmega`: `t = s² − 1`); `asin_even_eq`, `asin_odd_eq` (Padé uniqueness), `asin_tendsto` via REUSABLE `gauss_tendsto_of_weight`, `gauss_err_bound_of_weight` (integrable weights); value `asin_value` via `arctanD(tan(arcsin z))` | `intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg`, `intervalIntegral.intervalIntegrable_deriv_of_nonneg`, `Complex.arctan_tan` |
| 4.25.5 (Figure 4.23.1(iv), `z ∉ [−i, i]`; complex `a`) | `dlmf_4_25_5` (`Section25Exp.lean`): root `expTau` of `1 − 2zτ − τ² = 0` in the unit disc; `expG ε a τ` (`e^{εa(ψ(t)−ψ(0))}p^{−1/2}`) with ODE `expG_ode` and Taylor coefficients `iteratedDeriv_expG_eq` (`= Bᵣ`, `Aᵣ`); decomposition `expG_decomp` (`(1 − t/τ)^{−1/2}k + m`, `expK`, `expM` via the even/odd parts `expC`, `expS` of `exp`); `darboux_limit` (Cauchy estimates + Tannery, `arcsinCoeff` ratios); `κ(0) = 2 arctanInt τ`, `arctanInt_eq` (identity theorem from the real case), `two_mul_arctanD_expTau` (`2 arctan τ = arccot z`, `abs_re_arctan_lt`) | `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, `tendsto_tsum_of_dominated_convergence`, `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, `Complex.arctan_tan` |
| 4.25.2 (`\|ℜz\| < ½π`, `az ≠ ±½π, …`; complex `a`) | `dlmf_4_25_2`: `tanACFa`; `tanA_cf_eq` (`2i wʳPᵣ = Aᵣ − Bᵣ`, `2wʳQᵣ = Aᵣ + Bᵣ` for the 4.25.5 convergents at `ia`, `w = cot z`); `cot_strip` (`cot z ∉ [−i, i]`, `arccot(cot z) = z`); `tan_eq_exp_ratio`; `z = 0` by `tanA_cf_zero` | `Complex.cos_eq_zero_iff`, `Complex.sin_eq_zero_iff` |

### §4.26 Integrals (`Azurite/Texts/DLMF/Chapter4/Section26.lean`) — §4.26(i)–(iv) DONE

§4.26(i): variables real; extension to `ℂ` "by using continuous branches and avoiding singularities" is realized as `dlmf_4_26_n_complex` with the principal `ln`, wherever its argument is off `(−∞, 0]`. Indefinite integrals `∫ f = F` are `F′ = f` (`HasDerivAt`); improper integrals `∫₀^∞` are limits of `∫₀^R`. Errata: 4.26.9, 4.26.10 (`m = −n ≠ 0`).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.26.1, 4.26.2 | `dlmf_4_26_1`, `dlmf_4_26_2` (+ `_complex`, all `z`) | `Real.hasDerivAt_cos`, `Complex.hasDerivAt_sin` |
| 4.26.3 (`−½π < x < ½π`) | `dlmf_4_26_3`; `dlmf_4_26_3_complex` (`cos z ∉ (−∞, 0]`) | `HasDerivAt.clog` |
| 4.26.4 (`0 < x < π`) | `dlmf_4_26_4`; `dlmf_4_26_4_complex` (`tan ½z ∉ (−∞, 0]`) | `Real.hasDerivAt_tan`, `Complex.hasDerivAt_tan` |
| 4.26.5 (`−½π < x < ½π`) | `dlmf_4_26_5` (`gdInv′ = sec`, FTC on the 4.23.41 integral); `dlmf_4_26_5_complex` (`ln((1 + sin z)/cos z)`, argument off the cut), `dlmf_4_26_5_complex_ofReal` (= `gd⁻¹ x` on the interval) | `intervalIntegral.integral_hasDerivAt_right` |
| 4.26.6 (`0 < x < π`) | `dlmf_4_26_6`; `dlmf_4_26_6_complex` (`sin z ∉ (−∞, 0]`) | `Real.cot_eq_cos_div_sin` |
| 4.26.7, 4.26.8 (`a² + b² ≠ 0`) | `dlmf_4_26_7`, `dlmf_4_26_8` (+ `_complex`, complex `a`, `b`, `z`) | |
| 4.26.9 (`m ≠ n`) | **erratum**: `dlmf_4_26_9` needs `m ≠ ±n`; `dlmf_4_26_9_neg` (`m = −n ≠ 0` gives `−½π`); `integral_sin_mul_sin_int` (general value) | `integral_cos`, `Real.sin_int_mul_pi` |
| 4.26.10 (`m ≠ n`) | **erratum**: `dlmf_4_26_10` needs `m ≠ ±n`; `dlmf_4_26_10_neg` (`½π`); `integral_cos_mul_cos_int` | |
| 4.26.11 (`n ≠ 0`) | `dlmf_4_26_11` | |
| 4.26.12 | `dlmf_4_26_12` (every real `m`; limit of `∫₀^R`) | Dirichlet integral `tendsto_integral_inv_mul_sin` (Ch. 1) |
| 4.26.13 | `dlmf_4_26_13` (limits of `∫₀^R`) | Fresnel `tendsto_integral_sin_mul_sq`, `tendsto_integral_cos_mul_sq` (Ch. 1) |
| 4.26.14, 4.26.15 (`−1 < x < 1`) | `dlmf_4_26_14`, `dlmf_4_26_15` (`arcsinD`, `arccosD` of real `x`); `_real` versions; `hasDerivAt_sqrt_one_sub_sq` | `Real.hasDerivAt_arcsin`, `Real.hasDerivAt_arccos` |
| 4.26.16 (`x ∈ ℝ`) | `dlmf_4_26_16`, `dlmf_4_26_16_real` | `Real.hasDerivAt_arctan` |
| 4.26.17, 4.26.18 (`1 < x`) | `dlmf_4_26_17`, `dlmf_4_26_18` (`arccscD`, `arcsecD`; `arcsecD_ofReal`); `hasDerivAt_arcsin_inv`, `hasDerivAt_arccos_inv`, `hasDerivAt_log_add_sqrt` | |
| 4.26.19 (`0 < x`) | `dlmf_4_26_19` (`arccotD`), `hasDerivAt_arctan_inv` | |
| 4.26.20, 4.26.21 (`−1 < x < 1`) | `dlmf_4_26_20`, `dlmf_4_26_21` | |

### §4.28 Definitions and Periodicity (`Azurite/Texts/DLMF/Chapter4/Section28.lean`) — COMPLETE

Mathlib has `Complex.sinh`, `cosh`, `tanh`; `csch`, `sech`, `coth` are defined here from 4.28.5–4.28.7 (`cschC`, `sechC`, `cothC`). 4.28.8–4.28.13 hold for every `z` (at poles both sides are the junk value `0`). §4.27 (Sums) is a reference only. No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.28.1–4.28.3 | `dlmf_4_28_1`, `dlmf_4_28_2` (definitional), `dlmf_4_28_3` | `Complex.cosh_add_sinh`, `Complex.cosh_sub_sinh` |
| 4.28.4–4.28.7 | `dlmf_4_28_4`, `dlmf_4_28_5` (`cschC`), `dlmf_4_28_6` (`sechC`), `dlmf_4_28_7` (`cothC`), `cothC_eq_cosh_div_sinh` | `Complex.tanh_eq_sinh_div_cosh` |
| 4.28.8–4.28.13 | `dlmf_4_28_8` … `dlmf_4_28_13` (with `cscC`, `secC` of §4.14) | `Complex.sin_mul_I`, `Complex.cos_mul_I`, `Complex.tan_mul_I` |
| periods `2πi` (`sinh`, `cosh`), `πi` (`tanh`) | `dlmf_4_28_sinh_periodic`, `dlmf_4_28_cosh_periodic`, `dlmf_4_28_tanh_periodic`, `dlmf_4_28_periodic_int` | `Complex.sin_sub_two_pi`, `Complex.tan_periodic` |
| zeros `ikπ` (`sinh`), `i(k + ½)π` (`cosh`) | `dlmf_4_28_sinh_zeros`, `dlmf_4_28_cosh_zeros` | `Complex.sin_eq_zero_iff` |

### §4.29 Graphics (`Azurite/Texts/DLMF/Chapter4/Section29.lean`, `Section29InvHyp.lean`) — COMPLETE

As in §4.15, the inverse functions are defined first, from DLMF §4.37 (looked ahead): principal values are the 4.37.1–4.37.3 integrals along paths not crossing the cuts of Figure 4.37.1, and 4.37.7–4.37.9. Cuts (Figure 4.37.1): `arcsinh` `(−i∞, −i] ∪ [i, i∞)`, `arccosh` `(−∞, 1]`, `arctanh` `(−∞, −1] ∪ [1, ∞)`. "Complex" on the real axis is stated as in Figure 4.15.6: on the cut, both one-sided limits exist and are nonreal (general values `Arccosh` etc. are left to §4.37). No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.37.1, 4.37.3 (principal) | `arcsinhD` (segment `[0, z]`, `arcsinhCut`), `arctanhD` (`arctanhCut`); `arcsinD_I_mul_arcsinhD`, `arctanD_I_mul_arctanhD` (`arcsinh z = −i arcsin(iz)` etc.), `sinh_arcsinhD`, `tanh_arctanhD`, `hasDerivAt_arcsinhD`, `arcsinhD_ofReal`, `arctanhD_ofReal` | `Real.hasDerivAt_arsinh`, `Real.artanh_eq_half_log` |
| 4.37.2 (principal) | `arccoshD` (segment `[1, z]`, `arccoshCut`); branch `coshRoot t = (t − 1)^{1/2}(t + 1)^{1/2}` (`coshRoot_sq`, `coshRoot_ofReal`: principal on `(1, ∞)`, `hasDerivAt_coshRoot`); `arccoshD_eq_log` (`ln(z + coshRoot z)`, FTC with `‖integrand‖ ≤ C s^{−1/2}`), `add_coshRoot_mem_slitPlane`, `cosh_arccoshD`, `hasDerivAt_arccoshD`, `arccoshD_ofReal` | `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `IntervalIntegrable.mono_fun'`, `intervalIntegral.intervalIntegrable_rpow'` |
| 4.37.7–4.37.9 | `arccschD`, `arcsechD`, `arccothD` | |
| cut limits | `arccoshD_cut_limits` (`x < 1`; `exists_tendsto_sqrt_side`, `exists_tendsto_log_upper/lower`, `im_coshRoot_nonneg/nonpos`), `arctanhD_cut_limits` (`\|x\| > 1`, from `arctanD_cut_limits`); nonreal via `apply_eq_of_tendsto` (`cosh L = x < 1`, `tanh L = x`, `\|x\| > 1`) | `Complex.continuousWithinAt_log_of_re_neg_of_im_zero`, `Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero` |
| Figures 4.29.1, 4.29.3, 4.29.5 | `dlmf_4_29_F1`, `dlmf_4_29_F3`, `dlmf_4_29_F5` (real on the real axis) | `Complex.ofReal_sinh` |
| Figure 4.29.2 (`arccosh x` complex for `x < 1`) | `dlmf_4_29_F2` | |
| Figure 4.29.4 (`arctanh x` complex for `\|x\| > 1`, `arccoth x` for `\|x\| < 1`) | `dlmf_4_29_F4` (`x ≠ 0` for `arccoth`) | |
| Figure 4.29.6 (`arcsech x` complex for `x < 0`, `x > 1`) | `dlmf_4_29_F6` | |
| §4.29(ii) (`w = sinh z` from Figure 4.15.7 rotated by `½π`); surfaces via 4.28.8–4.28.13 | `sinhStrip`, `dlmf_4_29_ii_sinh` (bijective, inverse `arcsinhD`, conformal); `dlmf_4_28_8` … `dlmf_4_28_13` | |

### §4.30 Elementary Properties (`Azurite/Texts/DLMF/Chapter4/Section30.lean`) — COMPLETE

Table 4.30.1's "all square roots have their principal values when the functions are real, nonnegative, and finite" is read as real `θ > 0`, where all six functions are positive and finite (as Table 4.16.3 is read in the first quadrant). Real `csch`, `sech`, `coth` are `1/sinh`, `1/cosh`, `1/tanh`. No errata: all 36 entries were checked against the proofs.

| Equation | Theorem | Mathlib |
|---|---|---|
| Table 4.30.1 (interrelations) | `dlmf_table_4_30_1_sinh`, `_cosh`, `_tanh`, `_csch`, `_sech`, `_coth` (one per column `f(θ) = a`; `positive_hyperbolic_facts`, `sqrt_eq_of_eq_sq`) | `Real.cosh_sq`, `Real.sinh_pos_iff`, `Real.tanh_eq_sinh_div_cosh` |

### §4.31 Special Values and Limits (`Azurite/Texts/DLMF/Chapter4/Section31.lean`) — COMPLETE

Table 4.31.1 is for complex `z`, one theorem per column. An `∞` entry at a finite point is a pole, `‖f(w)‖ → ∞` as `w → z₀`, `w ≠ z₀` (`tendsto_norm_div_of_simple_zero`, §4.14). **Imprecisions**: `tanh`'s `∞i`/`−∞i` are the same pole (period `πi`); the column `z = ∞` holds only as `ℜz → +∞`.

| Equation | Theorem | Mathlib |
|---|---|---|
| Table 4.31.1, `z = 0`, `½πi`, `πi`, `(3/2)πi` | `dlmf_table_4_31_1_zero`, `_pi_div_two_I`, `_pi_I`, `_three_pi_div_two_I` (`csch_coth_poles`, `tanh_sech_poles`); `dlmf_table_4_31_1_tanh_poles_same` | `Complex.sinh_mul_I`, `Complex.cosh_mul_I`, `Complex.hasDerivAt_sinh` |
| Table 4.31.1, `z = ∞` | `dlmf_table_4_31_1_infty` (filter `comap re atTop`, via `e^{−z} → 0`); **imprecision** `dlmf_table_4_31_1_infty_not_cobounded` | `Complex.norm_exp`, `tendsto_norm_atTop_iff_cobounded` |
| 4.31.1–4.31.3 | `dlmf_4_31_1`, `dlmf_4_31_2`, `dlmf_4_31_3` (from 4.17.1–4.17.3 via `z ↦ iz`, `tendsto_I_mul_punctured`) | |

### §4.32 Inequalities (`Azurite/Texts/DLMF/Chapter4/Section32.lean`) — COMPLETE

Real `x`. 4.32.1 is stated for `x ≠ 0` (at `0`, `sinh x / x` is the removable value `1`). No errata (4.32.3 has the square root `(sinh x sinh y)^{1/2}`; without it the inequality would fail, e.g. `x = 1`, `y = 2`).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.32.1 | `dlmf_4_32_1`; `cube_mul_cosh_le_sinh_cube` (series of `sinh 3x − 3 sinh x − 4x³ cosh x` with coefficients `≥ 0`, `three_pow_bound`) | `Real.hasSum_sinh`, `Real.hasSum_cosh`, `Real.sinh_three_mul`, `hasSum_nat_add_iff` |
| 4.32.2 (`x > 0`) | `dlmf_4_32_2`; `tanh_lt_self`, `hasDerivAt_tanh'`, `one_sub_tanh_sq`, `half_lt_tanh` | `strictMonoOn_of_hasDerivWithinAt_pos`, `Real.sin_gt_sub_cube` |
| 4.32.3 (`x, y > 0`) | `dlmf_4_32_3` (`cosh x − cosh y = 2 sinh((x+y)/2) sinh((x−y)/2)`, `sinh x sinh y = sinh²a − sinh²b`) | `Real.abs_sinh`, `Real.self_le_sinh_iff` |
| 4.32.4 (`x ≥ 0`) | `dlmf_4_32_4` (`tan(½π tanh x) − x` nondecreasing; `cos_sq_le`: `cos²(½πt) ≤ ½π(1 − t²)`) | `monotoneOn_of_hasDerivWithinAt_nonneg`, `Real.arctan_tan`, `Real.sin_le` |

### §4.33 Maclaurin Series and Laurent Series (`Azurite/Texts/DLMF/Chapter4/Section33.lean`) — COMPLETE

As in §4.19, `B_n` is Mathlib's `bernoulli` and the DLMF index `n ≥ 1` is `n = m + 1`. "For expansions that correspond to (4.19.4)–(4.19.9), change `z` to `iz` and use (4.28.8)–(4.28.13)" is carried out: each coefficient is the §4.19 one times `±(−1)^n` (`*Coeff_eq`), stated in DLMF's sign-free form. No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.33.1, 4.33.2 | `dlmf_4_33_1`, `dlmf_4_33_2` | `Complex.hasSum_sinh`, `Complex.hasSum_cosh` |
| 4.33.3 (`\|z\| < ½π`) | `dlmf_4_33_3` (`tanhCoeff`, `tanhCoeff_eq`; from `dlmf_4_19_3`) | |
| analogues of 4.19.4–4.19.9 | `dlmf_4_33_csch` (`cschCoeff`, `0 < \|z\| < π`), `dlmf_4_33_sech` (`sechCoeff = E_{2n}/(2n)!`, `\|z\| < ½π`), `dlmf_4_33_coth` (`cothCoeff`, `0 < \|z\| < π`), `dlmf_4_33_log_sinh` (`logSinhCoeff`, `\|z\| < π`), `dlmf_4_33_log_cosh` (`logCoshCoeff`, `\|z\| < ½π`), `dlmf_4_33_log_tanh` (`logTanhCoeff`, `\|z\| < ½π`) | `Complex.I_sq` |

### §4.34 Derivatives and Differential Equations (`Azurite/Texts/DLMF/Chapter4/Section34.lean`) — COMPLETE

* Derivatives of `tanh`, `csch`, `sech`, `coth` away from their poles (`cschC`, `sechC`, `cothC` of §4.28).
* The differential equations are solved on a domain `D` (open, preconnected) for holomorphic `w`, by reduction to §4.20 with `a ↦ ia` (`(ia)² = −a²`); 4.34.9 is 4.34.8 for `iw`.

**Imprecision (errata):** 4.34.12–4.34.14 omit the singular solutions `±i/a`, `±1/a`, `±1/a` (as 4.20.13–4.20.14).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.34.1–4.34.6 | `dlmf_4_34_1`, …, `dlmf_4_34_6` | `Complex.hasDerivAt_sinh`, `Complex.hasDerivAt_cosh`, `HasDerivAt.div` |
| 4.34.7, 4.34.11 | `dlmf_4_34_11` (from `dlmf_4_20_12`) | |
| 4.34.8, 4.34.12 | `dlmf_4_34_12` (from `dlmf_4_20_13`, `sin_I_family`), `dlmf_4_34_12_singular` | |
| 4.34.9, 4.34.13 | `dlmf_4_34_13` (4.34.12 for `iw`; `cosh_sub_pi_div_two_I`, `sinh_add_pi_div_two_I`), `dlmf_4_34_13_singular` | |
| 4.34.10, 4.34.14 | `dlmf_4_34_14` (from `dlmf_4_20_14`; `tan_I_family`: `tan(iu) = i tanh u`, `tanh u = coth(u + ½πi)`), `dlmf_4_34_14_singular` | |

### §4.35 Identities (`Azurite/Texts/DLMF/Chapter4/Section35.lean`) — COMPLETE

* Each `±` is stated as two conjuncts (as §4.21).
* `tanh`/`coth` identities are stated where the needed `cosh`/`sinh` are nonzero; `coth` is `cothC` (§4.28).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.35.1, 4.35.2 | `dlmf_4_35_1`, `dlmf_4_35_2` | `Complex.sinh_add`, `Complex.cosh_sub` |
| 4.35.3, 4.35.4 | `dlmf_4_35_3` (`cosh u, cosh v ≠ 0`), `dlmf_4_35_4` (`sinh u, sinh v ≠ 0`) | `div_div_div_cancel_right₀` |
| 4.35.5–4.35.8 | `dlmf_4_35_5`, …, `dlmf_4_35_8` (`half_sum_diff`, §4.21) | |
| 4.35.9, 4.35.10 | `dlmf_4_35_9`, `dlmf_4_35_10` | |
| 4.35.11–4.35.13 | `dlmf_4_35_11`, `dlmf_4_35_12` (`cosh z ≠ 0`), `dlmf_4_35_13` (`sinh z ≠ 0`) | `Complex.cosh_sq_sub_sinh_sq` |
| 4.35.14–4.35.19 | `dlmf_4_35_14`, …, `dlmf_4_35_19` | |
| 4.35.20–4.35.22 (roots "principal on the positive real axis, determined by continuity elsewhere") | `dlmf_4_35_20`, `dlmf_4_35_21`, `dlmf_4_35_22`: squared identity for all `z`; principal root on `x ≥ 0` (all real `x` for `cosh`); any continuous branch on a connected set avoiding the radicand's zeros, principal at one positive point, equals the left side (`branch_eq_of_sq`: the ratio is continuous into `{±1}`); the other two forms of 4.35.22 hold everywhere | `IsPreconnected.constant_of_mapsTo`, `Complex.cosh_two_mul` |
| 4.35.23–4.35.33 | `dlmf_4_35_23`, …, `dlmf_4_35_33` (`tanh` forms of 4.35.26, 4.35.28 for `cosh z ≠ 0`; 4.35.33 for `n ∈ ℤ`) | `Complex.sinh_three_mul`, `Complex.cosh_three_mul`, `Complex.exp_int_mul` |
| 4.35.34–4.35.40 (`z = x + iy`) | `dlmf_4_35_34`, `dlmf_4_35_35` (direct); `dlmf_4_35_36`, `dlmf_4_35_37`, `dlmf_4_35_38`, `dlmf_4_35_39`, `dlmf_4_35_40` from 4.21.39–4.21.43 at `iz = −y + ix` (`I_mul_add_mul_I`); hold everywhere in Lean's convention | `Complex.sinh_mul_I`, `Complex.cosh_mul_I` |

### §4.36 Infinite Products and Partial Fractions (`Azurite/Texts/DLMF/Chapter4/Section36.lean`) — COMPLETE

"Replace `z` by `iz` in §4.22": each formula is derived from the §4.22 one at `w = iz` (4.28.8–4.28.13). Indexing as in §4.22 (`n + 1`, odd numbers `2n + 1`). No errata.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.36.1 | `dlmf_4_36_1` (partial products converge, multipliable, `sinh z = z ∏'`; from `dlmf_4_22_1`) | |
| 4.36.2 | `dlmf_4_36_2` (from `dlmf_4_22_2`) | |
| 4.36.3 (`z ≠ nπi`) | `dlmf_4_36_3` (from `dlmf_4_22_3`; `I_mul_ne_int_mul_pi`) | |
| 4.36.4 (`z ≠ nπi`) | `dlmf_4_36_4` (from `dlmf_4_22_4`, reindexed by `n ↦ −n`) | `Equiv.hasSum_iff` |
| 4.36.5 (`z ≠ nπi`) | `dlmf_4_36_5` (from `dlmf_4_22_5`) | |

### §4.37 Inverse Hyperbolic Functions (`Azurite/Texts/DLMF/Chapter4/Section37.lean`; principal values in `Section29InvHyp.lean`; §4.37(iv) in `Section37Log.lean`; §4.37(v) in `Section37Fundamental.lean`; §4.37(vi) in `Section37Interrelations.lean`) — §4.37 COMPLETE ((i)–(vi))

The principal values were defined for §4.29 from the 4.37.1–4.37.3 integrals along paths not crossing the cuts (`arcsinhD`, `arccoshD`, `arctanhD`, and 4.37.7–4.37.9). The general values are defined here from the same integrals over `C¹` paths. `Arcsinh`, `Arctanh` correspond to `Arcsin`, `Arctan` at `iz` (`γ ↦ iγ`); `Arccosh` is treated directly (its path starts at the singular point `1`).

**Errata:** 4.37.11, 4.37.14 (signs reversed). **Imprecisions/typo:** the 4.37.1 and 4.37.2 "principal value" conditions on the square roots; the 4.37.2 path starting at the excluded point `1`; branch points of `Arccsch`, `Arcsech` at `0`; "hyperbolic tangent" for "cotangent" before 4.37.7.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.37.1 (general) | `arcsinhGen`, `mem_arcsinhGen_iff_I`, `mem_arcsinhGen_iff` (`z ≠ ±i`: values = solutions of `sinh w = z`); `cosh_of_arcsinh_path`, `dlmf_4_37_1_branch` | `mem_arcsinGen_iff` (§4.15) |
| 4.37.2 (general) | `arccoshGen` (paths from `1`, integrable integrand), `cosh_sinh_of_arccosh_path` (invariants `γ cosh Φ − g sinh Φ = 1`, `g cosh Φ − γ sinh Φ = 0`), `mem_arccoshGen_iff` (`z ≠ ±1`; converse via the path `cosh(sw + c s(1 − s))`), `sinh_of_arccosh_path`, `dlmf_4_37_2_branch` | `intervalIntegral.continuousOn_primitive_interval`, `eq_of_hasDerivAt_zero_Icc` (§4.15) |
| 4.37.3 (general) | `arctanhGen`, `mem_arctanhGen_iff_I`, `mem_arctanhGen_iff` (`cosh w ≠ 0 ∧ tanh w = z`) | `mem_arctanGen_iff` (§4.23) |
| 4.37.4–4.37.6 | `arccschGen`, `arcsechGen`, `arccothGen`, `dlmf_4_37_4_6` | |
| §4.37(i) multivalued; branch points | `dlmf_4_37_i_multivalued`, `dlmf_4_37_i_branch_points` (`z ↦ ±iz` to §4.23(i): `mem_ball_mul`, `continuousOn_comp_mul`); **imprecision** `dlmf_4_37_i_branch_zero` | `no_arcsin_branch`, …, `no_arcsec_branch_zero` (§4.23) |
| §4.37(ii) principal values | `dlmf_4_37_ii_principal_mem`, `dlmf_4_37_ii_two_valued` (`arcsinh` via `arcsinD_cut_limits`; `arccosh` sides differ by the sign of `ℑ`, `im_arccoshD_nonneg/nonpos`; `arctanh` via `arctanD_cut_limits`), `dlmf_4_37_ii_real` | `ge_of_tendsto` |
| 4.37.7–4.37.9; analytic in Figure 4.37.1(iv)–(vi) | `dlmf_4_37_7_9` (**typo** erratum in the lead-in), `dlmf_4_37_ii_analytic` (`one_div_mem_arccoshCut`, `arctanhD_differentiableAt`) | |
| 4.37.10, 4.37.12, 4.37.13, 4.37.15 | `dlmf_4_37_10`, `dlmf_4_37_12`, `dlmf_4_37_13`, `dlmf_4_37_15` (from the integrals, all `z`) | `intervalIntegral.integral_neg` |
| 4.37.11, 4.37.14 | **errata** (signs reversed): `dlmf_4_37_11` (`arccosh(−z) = ∓πi + arccosh z`, `ℑz ≷ 0`; `coshRoot_neg`, `log_neg_of_im_pos/neg`, `cpow_half_neg_of_im_pos/neg`), `dlmf_4_37_14` (`±πi`), counterexamples `dlmf_4_37_11_erratum`, `dlmf_4_37_14_erratum` (`z = i`) | `Complex.arg_neg_eq_arg_sub_pi_of_im_pos` |
| 4.37.16 | `dlmf_4_37_16` (4.23.19 at `iz`; also `z = ±i`) | |
| 4.37.17, 4.37.18 | `dlmf_4_37_17`, `dlmf_4_37_18` (limits from `ℜz ≷ 0` at `iy`, `|y| > 1`, via `tendsto_I_mul_re_side`; values at `±i`) | |
| 4.37.19 | `dlmf_4_37_19` (`coshRoot_eq_sqrt` on `ℜz > 0` via `branch_eq_of_sq`, `starConvex_right_cut`; `ℜz < 0` by 4.37.11; also `z = 1`) | `StarConvex.isPathConnected` |
| 4.37.20 | `dlmf_4_37_20` (`eq_of_sq_eq_of_im`) | |
| 4.37.21 (Kahan) | `dlmf_4_37_21` (`cpow_half_two_mul`) | `Complex.abs_arg_lt_pi_div_two_iff` |
| 4.37.22, 4.37.23 | `dlmf_4_37_22`, `dlmf_4_37_23` (one-sided limits; `tendsto_sqrt_upper_nonpos/lower_nonpos`, `tendsto_coshRoot_factors`) | `continuousWithinAt_log_of_re_neg_of_im_zero`, `tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero` |
| 4.37.24, 4.37.25 | `dlmf_4_37_24`, `dlmf_4_37_25` (4.23.26–4.23.27 at `iz`) | |
| §4.37(iv) "Other Inverse Functions" | `dlmf_4_37_iv_arccsch`, `dlmf_4_37_iv_arcsech` (sign by `ℜz`), `dlmf_4_37_iv_arcsech_kahan`, `dlmf_4_37_iv_arccoth` (`½ ln((z + 1)/(z − 1))`); cut values `dlmf_4_37_iv_arccsch_cut` (`tendsto_one_div_re_side`), `dlmf_4_37_iv_arcsech_cut`, `dlmf_4_37_iv_arccoth_cut` (`tendsto_one_div_nhdsWithin`, sides exchanged) | |
| 4.37.26–4.37.31 | `dlmf_4_37_29` (also `z = ±i`), `dlmf_4_37_30` (also `z = 1`), `dlmf_4_37_31` (`cosh w ≠ 0`; `cosh_arctanhD_ne_zero`), from `sinh_eq_iff_neg_one_zpow`, `cosh_eq_iff_pm`, `tanh_eq_iff_add_int_mul_pi_I` (the §4.23(v) lemmas at `iw`); on the cuts with either side value `dlmf_4_37_29_cut`, `dlmf_4_37_30_cut`, `dlmf_4_37_31_cut` (`eq_of_side_limit`, `tanh_side_value`); general-value sets `dlmf_4_37_29_gen`, `dlmf_4_37_30_gen`, `dlmf_4_37_31_gen` | `Complex.sin_eq_sin_iff`, `Complex.cos_eq_cos_iff` (via §4.23) |
| §4.37(vi) Interrelations (Table 4.30.1) | `inv_hyp_positive` (each principal inverse inverts its function on `θ > 0`), `dlmf_4_37_vi_sinh`, `dlmf_4_37_vi_cosh`, `dlmf_4_37_vi_tanh`, `dlmf_4_37_vi_csch`, `dlmf_4_37_vi_sech`, `dlmf_4_37_vi_coth` (five relations per column, real arguments), DLMF's example `dlmf_4_37_vi_example` | `Real.arsinh_sinh`, `Real.arcosh_cosh`, `Real.artanh_tanh` |

### §4.38 Inverse Hyperbolic Functions: Further Properties (`Azurite/Texts/DLMF/Chapter4/Section38.lean`) — §4.38(i)–(iii) DONE

**Errata:** 4.38.15 and the second equality of 4.38.18 (only "LHS ⊆ RHS", as 4.24.13/4.24.16). **Imprecisions:** 4.38.3 on the cut `x < −1` and 4.38.4 on the cut `0 < x < 1` give the value from above (the principal values are two-valued there); 4.38.4's condition `ℜz > 0` is not needed off the cut.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.38.1 | `dlmf_4_38_1` (`|z| ≤ 1`; 4.24.1 at `iz`) | |
| 4.38.2 | `dlmf_4_38_2` (`hasSum_log_half_one_add_sqrt`: derivative `halfSqrtSeries_eq` + FTC + term-by-term integration; `sqrt_sq_add_one_eq` on a polar image via `branch_eq_of_sq`; `log_two_mul_mul`) | `Complex.log_mul_eq_add_log_iff`, `intervalIntegral.hasSum_integral_of_dominated_convergence`, `continuousOn_tsum` |
| 4.38.3 | `dlmf_4_38_3` (off the cut; `coshRoot_eq_mul_sqrt`, `arg_add_arg_mem` with `im_cpow_half_nonpos/nonneg`), **imprecision** `dlmf_4_38_3_cut` (`x < −1`, value from above, via 4.37.23) | `Complex.norm_mul_exp_arg_mul_I` |
| 4.38.4 | `dlmf_4_38_4` (`|z − 1| ≤ 2`, off the cut, no `ℜz > 0` needed; `arccoshD_eq_two_mul_arcsinhD` from 4.37.21 + 4.37.16, `two_mul_arcsinhD_series` from 4.38.1), **imprecision** `dlmf_4_38_4_cut` (`−1 < x < 1`, value from above) | |
| 4.38.5 | `dlmf_4_38_5` (partial sums, `|z| ≤ 1`, `z ≠ ±1`; 4.24.3 at `iz`), `dlmf_4_38_5_hasSum` (`|z| < 1`) | |
| 4.38.6 | `dlmf_4_38_6` (`σ = ±1` for `ℑz ≷ 0`; 4.24.4 at `iz`) | |
| 4.38.7, 4.38.8 | `dlmf_4_38_7` (4.24.5 at `iz`), `dlmf_4_38_8` | |
| 4.38.9, 4.38.11 | `dlmf_4_38_9`, `dlmf_4_38_11` (off the cuts; 4.24.9 at `iz`) | |
| 4.38.10 | `dlmf_4_38_10` (`σ = ±1` for `ℜz ≷ 0`; `coshRoot_eq_sqrt`, `coshRoot_eq_neg_sqrt`) | |
| 4.38.12 | `dlmf_4_38_12` (`σ = ±1` for `ℜz ≷ 0`; `mul_sqrt_one_add_inv_sq` on the right half-plane via `branch_eq_of_sq`) | `convex_halfSpace_re_gt` |
| 4.38.13 | `dlmf_4_38_13` (whole cut plane, no sign; `mul_coshRoot_one_div`, `starConvex_arcsechDomain`) | `StarConvex.isPathConnected` |
| 4.38.14 | `dlmf_4_38_14` (off `[−1, 1]`) | |
| 4.38.15 | **erratum** (one inclusion): `dlmf_4_38_15`, counterexample `dlmf_4_38_15_converse_fails` (`0 ∈ Arcsinh(√2 − √2)`, `∉ Arcsinh 1 + Arcsinh 1`) | |
| 4.38.16, 4.38.17 | set equalities `dlmf_4_38_16`, `dlmf_4_38_17` (4.24.14, 4.24.15 under `w ↦ iw`; `mem_arccoshGen_iff_I`) | |
| 4.38.18 | first equality `dlmf_4_38_18` (4.24.16 under `w ↦ iw`); second equality **erratum** (one inclusion) `dlmf_4_38_18_arccosh`, counterexample `dlmf_4_38_18_arccosh_converse_fails` (`½πi ∈ Arccosh 0`, `∉ Arcsinh(−i/2) + Arccosh ½`) | |
| 4.38.19 | `dlmf_4_38_19` (from 4.38.17 with `Arccoth v = Arctanh(1/v)`) | |

### §4.39 Continued Fractions (`Azurite/Texts/DLMF/Chapter4/Section39.lean`) — DONE

Each formula is the §4.25 one at `iz`: only the first partial numerator changes (by the factor `i`), so the numerators scale by `i` and the denominators are unchanged (`cf_first_mul_I`, from `cfP_scale_first`, `cfQ_change_first`).

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.39.1 | `dlmf_4_39_1` (`z ≠ (2k + 1)½πi`; 4.25.1 and 4.28.10) | |
| 4.39.2 | `dlmf_4_39_2` (`z ∈ arcsinhCut`; 4.25.3, `√(1 + z²)` principal) | |
| 4.39.3 | `dlmf_4_39_3` (`z ∈ arctanhCut`; 4.25.4) | |

### §4.40 Integrals (hyperbolic functions) (`Azurite/Texts/DLMF/Chapter4/Section40.lean`; §4.40(iii) in `Section40Definite.lean`; §4.40(iv) in `Section40Inverse.lean`) — §4.40(i)–(iv) DONE

An indefinite integral `∫ f dx = F` is stated as `F′ = f` (`HasDerivAt`), for real `x` on DLMF's interval and, per §4.40(i), for complex `z` with principal branches off their cuts (`_complex`). Real `csch`, `sech`, `coth` are `1/sinh`, `1/cosh`, `1/tanh`.

| Equation | Theorem | Mathlib |
|---|---|---|
| §4.40(i) | module docstring; `dlmf_4_40_n_complex` | |
| 4.40.1, 4.40.2 | `dlmf_4_40_1`, `dlmf_4_40_2` (+ `_complex`) | `Real.hasDerivAt_cosh`, `Real.hasDerivAt_sinh` |
| 4.40.3 | `dlmf_4_40_3` (all `x`), `dlmf_4_40_3_complex` (`cosh z ∈ slitPlane`) | `HasDerivAt.clog` |
| 4.40.4 | `dlmf_4_40_4` (`x > 0`), `dlmf_4_40_4_complex` (`tanh ½z ∈ slitPlane`; `hasDerivAt_ctanh`) | |
| 4.40.5 | `dlmf_4_40_5` (`hasDerivAt_gd`, FTC for 4.23.39), `dlmf_4_40_5_complex` (`arctan(sinh z)`, `sinh z ∈ arctanCut`), `dlmf_4_40_5_complex_ofReal` (= `gd x`, 4.23.40) | `Continuous.integral_hasStrictDerivAt` |
| 4.40.6 | `dlmf_4_40_6` (`x > 0`), `dlmf_4_40_6_complex` (`sinh z ∈ slitPlane`) | |
| 4.40.7 | `dlmf_4_40_7` (real `a ≠ 0`; `hasSum_exp_neg_div_sinh`, `integral_sin_mul_exp_neg`, `hasSum_coth_series` from 4.36.3) | `MeasureTheory.integral_tsum_of_summable_integral_norm`, `integral_exp_mul_complex_Ioi` |
| 4.40.8 | `dlmf_4_40_8` (real `|a| < π`; `hasSum_one_div_sinh_pi`, `integral_sinh_mul_exp_neg`, `hasSum_cot_all` + even/odd split `hasSum_odd_tan_half` from 4.22.3) | `HasSum.even_add_odd`, `Summable.comp_injective` |
| 4.40.9 | `dlmf_4_40_9` (complex `a`, `−1 < ℜa < 1`; `logistic` substitution → `4 B(1 + a, 1 − a)`; removable value `4` at `a = 0`) | `integral_image_eq_integral_abs_deriv_smul`, `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `Complex.Gamma_mul_Gamma_one_sub` |
| 4.40.10 | `dlmf_4_40_10` (`a, b > 0`; `tanh_sub_div_eq_integral`, `sech_sq_integral`, Fubini) | `MeasureTheory.integral_integral_swap`, `integrable_prod_iff'` |
| 4.40.11–4.40.13 | `dlmf_4_40_11` (all `x`), `dlmf_4_40_12` (`x > 1`), `dlmf_4_40_13` (`|x| < 1`; `hasDerivAt_artanh'`), each with `_real` (Mathlib's `arsinh`, `arcosh`, `artanh`) and the §4.29 bridges `dlmf_4_29_F2`, `dlmf_4_29_F4` | `Real.hasDerivAt_arsinh`, `Real.hasDerivAt_arcosh`, `Real.artanh_eq_half_log` |
| 4.40.14–4.40.16 | `dlmf_4_40_14` (`x > 0`), `dlmf_4_40_15` (`0 < x < 1`; `arcsin` = `arcsinD`), `dlmf_4_40_16` (`x > 1`), each with `_real` via `arccsch x = arsinh(1/x)` etc. (`dlmf_4_29_F6`, `dlmf_4_29_F4`) | `hasDerivAt_inv`, `Real.hasDerivAt_arcsin` |

§4.40(v) Compendia and §4.41 Sums contain references only (skipped).

### §4.42 Solution of Triangles (`Azurite/Texts/DLMF/Chapter4/Section42.lean`) — DONE

Planar: vertices are points of a Euclidean affine space (`EuclideanSpace ℝ (Fin 2)` or any), angles are Mathlib's unoriented `∠`, sides `dist`. Spherical (not in Mathlib): vertices are unit vectors, sides `InnerProductGeometry.angle`, the vertex angle `sphAngle x y z` is the angle between the tangent vectors `y − ⟪x, y⟫x`, `z − ⟪x, z⟫x`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.42.1–4.42.3 | `dlmf_4_42_1`, `dlmf_4_42_2`, `dlmf_4_42_3` (right angle at `C`) | `EuclideanGeometry.sin_angle_of_angle_eq_pi_div_two` etc. |
| 4.42.4 | `dlmf_4_42_4` (not collinear) | `EuclideanGeometry.law_sin`, `sin_pos_of_not_collinear` |
| 4.42.5, 4.42.6 | `dlmf_4_42_5`, `dlmf_4_42_6` (`B ≠ C`) | `EuclideanGeometry.law_cos` |
| 4.42.7 | `dlmf_4_42_7` (area = `Affine.Simplex.volume`; `height_mul_dist_eq` from the altitude foot), `dlmf_4_42_7_lebesgue` (Lebesgue measure of the closed triangle in `ℝ²`) | `Affine.Simplex.volume_eq`, `Affine.Simplex.volume_eq_volume_real_closedInterior` |
| 4.42.8–4.42.12 | `dlmf_4_42_8` … `dlmf_4_42_12` (`sphAngle`, `sphAngle_props`, `sph_master`) | `InnerProductGeometry.cos_angle_mul_norm_mul_norm`, `sin_angle_mul_norm_mul_norm` |

### §4.43 Cubic Equations (`Azurite/Texts/DLMF/Chapter4/Section43.lean`) — DONE

Formalized in DLMF's corrected form (erratum V1.0.10 rewrote cases (a)–(c)). "The roots" are stated as the factorization `z³ + pz + q = (z − z₁)(z − z₂)(z − z₃)` for all `z ∈ ℂ`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.43.1 | `A = √(−⁴⁄₃p)`, `B = √(⁴⁄₃p)` (principal roots of positive reals); `cubic_A_props`, `cubic_ratio_sq` | |
| 4.43.2 (a) | `dlmf_4_43_2_a` (`4p³ + 27q² ≤ 0`; real `a = ⅓ arcsin(4q/A³)`; all roots real), via `cubic_sin_roots` | `Complex.sin_three_mul`, `Real.sin_arcsin` |
| 4.43.2 (b) | `dlmf_4_43_2_b` (`p < 0`, `q < 0`, `4p³ + 27q² > 0`; real `a = ⅓ arcosh(−4q/A³)`; conjugate nonreal pair), via `cubic_cosh_roots` | `Complex.cosh_three_mul`, `Real.cosh_arcosh` |
| 4.43.2 (c) | `dlmf_4_43_2_c` (`p > 0`; real `a = ⅓ arsinh(−4q/B³)`; conjugate nonreal pair), via `cubic_sinh_roots` | `Complex.sinh_three_mul`, `Real.sinh_arsinh` |

§4.44 Other Applications: not formalized (user went from §4.43 to §4.45).

### §4.45 Methods of Computation (`Azurite/Texts/DLMF/Chapter4/Section45.lean`, numerics in `Section45Numerics.lean`) — DONE

**Imprecision:** 4.45.15 states `−π ≤ ph z ≤ π`; the principal `ph` is in `(−π, π]`, the value `−π` being the limit from below on the negative axis. The page's own erratum V1.0.7 (4.45.8–4.45.9) is already applied.

| Equation | Theorem | Mathlib |
|---|---|---|
| 4.45.1–4.45.3 | `dlmf_4_45_1_2`, `dlmf_4_45_1_tendsto`, `dlmf_4_45_3`, `dlmf_4_45_3_exists` | `Real.log_rpow`, `Real.rpow_logb` |
| 4.45.4–4.45.5 | `dlmf_4_45_4_5`; `½ ln 10 = 1.15…` in `dlmf_4_45_i_constants` (AzBigExpFloat `ln10Bracket`) | `Real.rpow_def_of_pos` |
| 4.45.6–4.45.7 | `dlmf_4_45_6_7`; `½π = 1.57…` in `dlmf_4_45_i_constants` | `Real.sin_add_int_mul_pi` |
| 4.45.8–4.45.10 | `dlmf_4_45_8` (all real `x`), `arctanSeq`, `dlmf_4_45_9_10` | `Real.arctan_tan`, `Real.sin_arctan` |
| 4.45.11 | `dlmf_4_45_11` (`x > 1`) | `Complex.hasSum_arctan`, `Real.arctan_inv_of_pos` |
| 4.45.12–4.45.14 | `dlmf_4_45_12`, `dlmf_4_45_12_arctan`, `dlmf_4_45_13`, `dlmf_4_45_14` (AzBigExpFloat enclosures, `decide +kernel`; `isEncl0_sqrtBracket`, `arctan_alternating_bounds`) | `Antitone.alternating_series_le_tendsto` |
| Table 4.16.3 example | `dlmf_4_45_arcsin` | `Real.arcsin_eq_arctan` |
| 4.45.15–4.45.16 | `dlmf_4_45_15`, **imprecision** `dlmf_4_45_15_cut`, `dlmf_4_45_16` | `Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero` |
| §4.45(iii) Newton's rule | `lambertNewton`, `lambertNewtonSeq`, `dlmf_4_45_iii_W0`, `dlmf_4_45_iii_Wm1` (`convexOn_mul_exp`) | `ConvexOn.slope_le_of_hasDerivAt`, `tendsto_atTop_ciInf` |

## Chapter 5: Gamma Function

### §5.2 Definitions (`Azurite/Texts/DLMF/Chapter5/Section2.lean`) — COMPLETE

`Γ` is `Complex.Gamma` (junk value `Γ(−n) = 0`), `ψ` is `Complex.digamma = logDeriv Gamma`, `γ` is `Real.eulerMascheroniConstant`, `(a)ₙ` is `(ascPochhammer R n).eval a`, the falling factorial `x(x − 1)⋯(x − n + 1)` is `(descPochhammer R n).eval x`; the poles `0, −1, −2, …` are `gammaPoles` (`isClosed_gammaPoles`, `isPreconnected_compl_gammaPoles`, `not_mem_gammaPoles_of_dist`). "Simple pole" is `meromorphicOrderAt = −1`, "simple zero" is `analyticOrderAt = 1`, "residue `r`" is `(z + n) f(z) → r` on the punctured neighbourhood.

**Lah numbers at `k = 0`:** DLMF's `L(n, k) = C(n − 1, k − 1) n!/k!` needs `C(−1, −1) = 1` and `C(n − 1, −1) = 0` (`n ≥ 1`) for the `k = 0` terms of 5.2.9; `lah` is defined by its recurrence and agrees with the formula for `n, k ≥ 1` (`lah_eq`), with `L(0, 0) = 1`, `L(n + 1, 0) = 0`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 5.2.1 (`ℜz > 0`) | `dlmf_5_2_1` | `Complex.Gamma_eq_integral` |
| "When `ℜz ≤ 0`, `Γ(z)` is defined by analytic continuation" | `dlmf_5_2_i_analytic`, `dlmf_5_2_i_continuation` (any function analytic off the poles agreeing with 5.2.1 on `ℜz > 0` is `Γ`) | `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, `Set.Countable.isConnected_compl_of_one_lt_rank` |
| "meromorphic function with no zeros" | `dlmf_5_2_i_meromorphic`, `dlmf_5_2_i_ne_zero` | `Meromorphic.Gamma`, `Complex.Gamma_ne_zero` |
| "simple poles of residue `(−1)ⁿ/n!` at `z = −n`" | `dlmf_5_2_i_pole`, `dlmf_5_2_i_residue` (`Γ(z) = (z + n)⁻¹ Γ(z + n + 1)/(z)ₙ`, `Gamma_eq_div_pochhammer`, `gammaPoleFactor`) | `meromorphicOrderAt_eq_int_iff`, `Complex.Gamma_add_nat_div_Gamma_eq` |
| "`1/Γ(z)` is entire, with simple zeros at `z = −n`" | `dlmf_5_2_i_inv_entire`, `dlmf_5_2_i_inv_zero_iff`, `dlmf_5_2_i_inv_simple_zero` | `Complex.differentiable_one_div_Gamma`, `AnalyticAt.analyticOrderAt_eq_natCast` |
| 5.2.2 | `dlmf_5_2_2` (all `z`, junk values), `dlmf_5_2_2_analytic` | `Complex.digamma_def`, `logDeriv_apply` |
| "`ψ(z)` is meromorphic with simple poles of residue `−1` at `z = −n`" | `dlmf_5_2_i_digamma_meromorphic`, `dlmf_5_2_i_digamma_pole`, `dlmf_5_2_i_digamma_residue` (`digammaPoleFactor`) | `Complex.meromorphic_digamma`, `Complex.digamma_apply_add_nat` |
| 5.2.3 | `dlmf_5_2_3` (limit), `dlmf_5_2_3_decimals` (all 20 decimals, = `dlmf_3_12_4`) | `Real.tendsto_harmonic_sub_log` |
| 5.2.4 | `dlmf_5_2_4_zero`, `dlmf_5_2_4` (any commutative semiring) | `ascPochhammer_succ_eval` |
| 5.2.5 (`a ≠ 0, −1, −2, …`) | `dlmf_5_2_5` | `Complex.Gamma_add_nat_div_Gamma_eq` |
| 5.2.6 | `dlmf_5_2_6` (any commutative ring) | `ascPochhammer_eval_neg_eq_descPochhammer`, `descPochhammer_eval_eq_ascPochhammer` |
| 5.2.7 | `dlmf_5_2_7` (`n ≤ m`), `dlmf_5_2_7_zero` (`n > m`) | `Nat.factorial_mul_descFactorial`, `ascPochhammer_eval_neg_coe_nat_of_lt` |
| 5.2.8 | `dlmf_5_2_8`, `dlmf_5_2_8_odd` (any field of characteristic zero) | |
| 5.2.9 | `lah` (recurrence), `lah_eq` (DLMF's closed form, `n, k ≥ 1`; `lah_mul_factorial`), `dlmf_5_2_9`, `dlmf_5_2_9_falling` (any commutative ring) | `descPochhammer_succ_eval` |

### §5.3 Graphics (`Azurite/Texts/DLMF/Chapter5/Section3.lean`) — DONE (caption decimals of Figure 5.3.1: `dlmf_5_3_F1_caption`, `Chapter5/Section4Table.lean`, 2026-12-16)

Figure content only, as in §4.3. Mathlib's `Real.exists_isMinOn_Gamma_Ioi` gives a minimizer in `(1, 2)` and leaves uniqueness as a TODO; uniqueness is proved here by the identity theorem (two minimizers ⇒ `Γ` constant on an interval ⇒ constant off the poles, contradicting `Γ(3/2) < 1 = Γ(1)`).

**Done 2026-12-16:** "`x₀ = 1.46…`", "`Γ(x₀) = 0.88…`" as `dlmf_5_3_F1_caption` (from row `n = 0` of Table 5.4.1, `Chapter5/Section4Table.lean`).

| Equation | Theorem | Mathlib |
|---|---|---|
| Figure 5.3.1 (`Γ(x)`, `1/Γ(x)`) | `dlmf_5_3_F1_pos`, `dlmf_5_3_F1_sign` (sign `(−1)ⁿ⁺¹` on `(−n − 1, −n)`), `dlmf_5_3_F1_inv_zero` | `Real.Gamma_pos_of_pos`, `Real.Gamma_add_one`, `Real.Gamma_ne_zero` |
| Figure 5.3.1 (minimum `x₀`, "see §5.4(iii)") | `dlmf_5_3_F1_min` (`1 < x₀ < 3/2`, `Γ(x₀) < 0.89`, `ψ(x₀) = 0`), `dlmf_5_3_F1_min_unique` (`Gamma_eq_of_isMinOn`); `digamma_three_halves`, `digamma_three_halves_re_pos`, `Gamma_three_halves_eq` | `Real.exists_isMinOn_Gamma_Ioi`, `ConvexOn.le_slope_of_hasDerivAt`, `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, `Complex.digamma_one_half`, `Real.Gamma_one_half_eq` |
| Figure 5.3.2 ("convex on `(0, ∞)`") | `dlmf_5_3_F2` | `Real.convexOn_log_Gamma` |
| Figure 5.3.3 (`ψ(x)`) | `dlmf_5_3_F3_real`, `dlmf_5_3_F3_mono`, `dlmf_5_3_F3_zero`; `hasDerivAt_Gamma_real` (`Γ′ = Γψ`), `hasDerivAt_log_Gamma_real` | `HasDerivAt.real_of_complex`, `HasDerivAt.comp_ofReal`, `HasDerivAt.ofReal_comp` |
| Figures 5.3.4–5.3.6 (surfaces) | `dlmf_5_3_F4`, `dlmf_5_3_F5`, `dlmf_5_3_F6` (symmetry under `y ↦ −y`; `digamma_conj`); poles and zeros in §5.2(i) | `Complex.Gamma_conj`, `HasDerivAt.conj_conj` |

### §5.4 Special Values and Extrema (`Azurite/Texts/DLMF/Chapter5/Section4.lean`, `Section4Series.lean`, `Section4Gauss.lean`, `Section4Zeros.lean`) — COMPLETE except the numerics (BACKFILL)

`ψ′` is `deriv digamma`; `n!!` is `Nat.doubleFactorial` (DLMF's `(−1)!! = 1` appears only through the `n = −1` remark); `coth` is written `cosh/sinh`.

**BACKFILL (numerics, user 2026-11-10: "We can't do the numeric computations yet, so just make a note of them for now"):**

| Item | Value to certify | Status |
|---|---|---|
| 5.4.6 | `Γ(½) = π^{1/2} = 1.77245 38509 05516 02729…` | `dlmf_5_4_6`, `dlmf_5_4_6_decimals` (`Section4Values.lean`) |
| 5.4.7 | `Γ(⅓) = 2.67893 85347 07747 63365…` | `dlmf_5_4_7` (AGM formula, `gammaOneThirdEncl`, 128 bits) |
| 5.4.8 | `Γ(⅔) = 1.35411 79394 26400 41694…` | `dlmf_5_4_8` (reflection, `gamma_two_thirds_eq`) |
| 5.4.9 | `Γ(¼) = 3.62560 99082 21908 31193…` | `dlmf_5_4_9` (AGM formula, `gammaOneQuarterEncl`) |
| 5.4.10 | `Γ(¾) = 1.22541 67024 65177 64512…` | `dlmf_5_4_10` (reflection, `gamma_three_quarters_eq`) |
| Table 5.4.1, `n = 0` | `x₀ = 1.46163 21449 68362 34126`, `Γ(x₀) = 0.88560 31944 10888 70028` (also the §5.3 Figure 5.3.1 caption `1.46…`, `0.88…`) | `dlmf_table_5_4_1_zero` (any minimizer of `Γ` on `(0, ∞)`; `±5·10⁻²¹`), `dlmf_5_3_F1_caption` |
| Table 5.4.1, `n = 1` | `x₁ = −0.50408 30082 64455 40926`, `Γ(x₁) = −3.54464 36111 55005 08912` | `dlmf_table_5_4_1_1` (`Section4Table.lean`) |
| Table 5.4.1, `n = 2` | `x₂ = −1.57349 84731 62390 45878`, `Γ(x₂) = 2.30240 72583 39680 13582` | `dlmf_table_5_4_1_2` (`Section4Table.lean`) |
| Table 5.4.1, `n = 3` | `x₃ = −2.61072 08684 44144 65000`, `Γ(x₃) = −0.88813 63584 01241 92010` | `dlmf_table_5_4_1_3` (`Section4Table2.lean`) |
| Table 5.4.1, `n = 4` | `x₄ = −3.63529 33664 36901 09784`, `Γ(x₄) = 0.24512 75398 34366 25044` | `dlmf_table_5_4_1_4` (`Section4Table2.lean`) |
| Table 5.4.1, `n = 5` | `x₅ = −4.65323 77617 43142 44171`, `Γ(x₅) = −0.05277 96395 87319 40076` | `dlmf_table_5_4_1_5` (`Section4Table2.lean`) |
| Table 5.4.1, `n = 6` | `x₆ = −5.66716 24415 56885 53585`, `Γ(x₆) = 0.00932 45944 82614 85052` | `dlmf_table_5_4_1_6` (`Section4Table3.lean`) |
| Table 5.4.1, `n = 7` | `x₇ = −6.67841 82130 73426 74283`, `Γ(x₇) = −0.00139 73966 08949 76730` | `dlmf_table_5_4_1_7` (`Section4Table3.lean`) |
| Table 5.4.1, `n = 8` | `x₈ = −7.68778 83250 31626 03744`, `Γ(x₈) = 0.00018 18784 44909 40419` | `dlmf_table_5_4_1_8` (`Section4Table3.lean`) |
| Table 5.4.1, `n = 9` | `x₉ = −8.69576 41638 16401 26649`, `Γ(x₉) = −0.00002 09252 90446 52667` | `dlmf_table_5_4_1_9` (`Section4Table4.lean`) |
| Table 5.4.1, `n = 10` | `x₁₀ = −9.70267 25400 01863 73608`, `Γ(x₁₀) = 0.00000 21574 16104 52285` | `dlmf_table_5_4_1_10` (`Section4Table4.lean`) |

Table caption: `Γ′(xₙ) = ψ(xₙ) = 0`. A certified table needs: an AzBigExpFloat (or exact-rational) enclosure of `ψ` and `Γ` near each `xₙ` (e.g. via the recurrence to `x + N` and the asymptotic series §5.11 with error bounds, or the series 5.7.6), a sign change of `ψ` bracketing each `xₙ`, and uniqueness of the zero in `(−n − 1, −n)` from `ψ′ > 0` (5.15.1).

**5.4.19 and 5.4.20 (DONE 2026-11-10, user: "Please work on the two deferred items")** without §5.7/§5.11/§5.15: the limit form of 5.7.6, `ψ(x) = lim (ln N − ∑_{k<N} 1/(x + k))` for `x > 0` (`tendsto_psiR_series`), follows from the recurrence and the monotonicity of `ψ` (§5.3) with `ln n < ψ(n + 1) < ln(n + 1)` (Mathlib's Euler–Mascheroni sequences). Gauss: roots-of-unity filter + `∑_{m≤M} zᵐ/m → −ln(1 − z)` on the unit circle by `∫₀¹ z/(1 − zt) dt` with the explicit error `1/(δ(M + 1))` (no Abel/Dirichlet test needed). Zeros: strict monotonicity on `(−n, −n + 1)` from `ψ(x) = ψ(x + n) − ∑_{k<n} 1/(x + k)` (no `ψ′`), existence by reflection + IVT; 5.4.20 with the explicit constant `4` for `n ≥ 3` (DLMF cites Walker (2007) for error bounds; ours is self-contained).

| Equation | Theorem | Mathlib |
|---|---|---|
| 5.4.1 | `dlmf_5_4_1_one`, `dlmf_5_4_1` | `Complex.Gamma_one`, `Complex.Gamma_nat_eq_factorial` |
| 5.4.2 | `dlmf_5_4_2_even`, `dlmf_5_4_2_odd`, `dlmf_5_4_2_neg_one` ("also applies when `n = −1`"), `rpow_neg_half_mul_sqrt_pi` | `Nat.doubleFactorial_two_mul`, `Real.Gamma_nat_add_one_add_half` |
| 5.4.3 | `dlmf_5_4_3` (all real `y`; junk values at `0`), `Gamma_I_mul_Gamma_neg_I_mul` | `Complex.Gamma_mul_Gamma_one_sub`, `Complex.Gamma_conj` |
| 5.4.4 | `dlmf_5_4_4`, `dlmf_5_4_4_norm` | `Complex.Gamma_mul_Gamma_one_sub` |
| 5.4.5 | `dlmf_5_4_5` | `Real.sin_pi_div_four`, `Complex.sin_add` |
| 5.4.6 | `dlmf_5_4_6`, `dlmf_5_4_6_decimals` | `Real.Gamma_one_half_eq` |
| 5.4.7–5.4.10 | `dlmf_5_4_7` … `dlmf_5_4_10` (`Section4Values.lean`, 2026-12-16) | |
| 5.4.11 | `dlmf_5_4_11`, `dlmf_5_4_11_real` | `Complex.hasDerivAt_Gamma_one`, `Real.hasDerivAt_Gamma_one` |
| 5.4.12 | `dlmf_5_4_12`, `dlmf_5_4_12_deriv` (`ψ′(1) = π²/6` by differentiating the duplication formula at `½`) | `Complex.digamma_one`, `Complex.digamma_two_mul` |
| 5.4.13 | `dlmf_5_4_13`, `dlmf_5_4_13_deriv` (`ψ′(½) = π²/2` by differentiating the reflection formula at `½`; `not_int_of_dist_half`) | `Complex.digamma_one_half`, `Complex.digamma_one_sub` |
| 5.4.14 | `dlmf_5_4_14` | `Complex.digamma_nat_add_one`, `harmonic_eq_sum_Icc` |
| 5.4.15 | `dlmf_5_4_15` (every `n ≥ 0`) | `Complex.digamma_apply_add_nat` |
| 5.4.16 | `dlmf_5_4_16` (`y ≠ 0`; `cot_pi_I_mul`) | `Complex.digamma_one_sub`, `Complex.digamma_apply_add_one`, `digamma_conj` (§5.3) |
| 5.4.17 | `dlmf_5_4_17` | `Complex.digamma_one_sub` |
| 5.4.18 | `dlmf_5_4_18` (`y ≠ 0`) | `Complex.digamma_apply_add_one` |
| 5.4.19 | `dlmf_5_4_19` (`Section4Gauss.lean`; `rootQ`, `sum_rootQ_pow`, `filter_identity`, `tendsto_sum_pow_div_succ`, `log_one_sub_exp`, `sum_sin_mul`, `term_re`) | `Complex.isPrimitiveRoot_exp`, `geom_sum_eq`, `HasDerivAt.clog_real`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Complex.arg_cos_add_sin_mul_I` |
| limit form of 5.7.6 (used for 5.4.19) | `tendsto_psiR_series` (`Section4Series.lean`; `psiR`, `psiR_add_nat`, `psiR_one_sub`, `psiR_bracket`, `continuousAt_psiR`) | `Real.eulerMascheroniSeq_lt_eulerMascheroniConstant`, `Real.eulerMascheroniConstant_lt_eulerMascheroniSeq'` |
| Table 5.4.1 caption `Γ′(xₙ) = ψ(xₙ) = 0` | `psiZero`, `psiZero_spec`, `dlmf_5_4_iii_zero` (unique zero in `(−n, −n + 1)`), `dlmf_5_4_iii_all` (all zeros on the negative axis); `psiR_strictMonoOn`, `exists_psiR_zero` (`Section4Zeros.lean`) | `intermediate_value_Icc` |
| 5.4.20 | `dlmf_5_4_20` (`IsBigO`), `dlmf_5_4_20_bound` (`≤ 4/(n (ln n)²)` for `n ≥ 3`); `psiZero_eq_arctan`, `abs_arctan_sub_le` | `Real.arctan_tan`, `Real.deriv_arctan`, `exists_deriv_eq_slope` |
| Table 5.4.1 values | `dlmf_table_5_4_1_zero`, `dlmf_table_5_4_1_1` … `_10` (`Section4Table*.lean`, machinery `Section4TableCore.lean`: `ψ(l) ∈ (−10⁻¹⁸, 0) < ψ(r)` at dyadic `l, r = (L, L+2)/2⁸⁰`, MVT on `ln \|Γ\|`, `Γ(l)` by the reflection pipeline; ±5·10⁻²¹) | |

### §5.5 Functional Relations (`Azurite/Texts/DLMF/Chapter5/Section5.lean`) — COMPLETE

Conditions: Mathlib's junk values (`Γ(−n) = 0`, `ψ(−n) = 0`) make 5.5.3 and 5.5.5 hold for every `z`; 5.5.1 needs `z ≠ 0` (it fails only there), 5.5.2 needs `z ∉ {0, −1, …}`. Gauss's multiplication formula is not in Mathlib: proved on `(0, ∞)` by Bohr–Mollerup (`gaussF`, `gaussC`; `n^y ∏ Γ((y + k)/n)/C` satisfies the hypotheses), with `C` from 5.5.7, then extended to `nz ∉ {0, −1, …}` by the identity theorem (`mulPolesCompl n` open and preconnected); 5.5.9 by logarithmic differentiation of 5.5.6 (as Mathlib does for 5.5.8). Gotcha: `∏ k ∈ s, f k / C` parses as `∏ k ∈ s, (f k / C)` — parenthesize the product.

| Equation | Theorem | Mathlib |
|---|---|---|
| 5.5.1 | `dlmf_5_5_1` (`z ≠ 0`) | `Complex.Gamma_add_one` |
| 5.5.2 | `dlmf_5_5_2` (`z ≠ 0, −1, …`) | `Complex.digamma_apply_add_one` |
| 5.5.3 | `dlmf_5_5_3` (every `z`) | `Complex.Gamma_mul_Gamma_one_sub` |
| 5.5.4 | `dlmf_5_5_4` (`z ∉ ℤ`) | `Complex.digamma_one_sub` |
| 5.5.5 | `dlmf_5_5_5` (every `z`; `ofReal_pi_cpow_neg_half_mul_sqrt`) | `Complex.Gamma_mul_Gamma_add_half` |
| 5.5.6 | `dlmf_5_5_6` (`nz ≠ 0, −1, …`), `gauss_mul_real` (`x > 0`); `gaussF`, `gaussC`, `gaussF_eq_Gamma`, `prod_Gamma_shift`, `convexOn_log_gaussF`, `convexOn_comp_affine`, `convexOn_sum_range`, `mulPolesCompl`, `add_div_not_mem_gammaPoles` | `Real.eq_Gamma_of_log_convex`, `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` |
| 5.5.7 | `dlmf_5_5_7` (`n ≥ 1`), via `prod_two_sin` (`∏_{k=1}^{n−1} 2 sin(πk/n) = n`) and `norm_one_sub_exp` | `IsPrimitiveRoot.prod_one_sub_pow_eq_order`, `Real.Gamma_mul_Gamma_one_sub` |
| 5.5.8 | `dlmf_5_5_8` (`2z ≠ 0, −1, …`) | `Complex.digamma_two_mul` |
| 5.5.9 | `dlmf_5_5_9` (`nz ≠ 0, −1, …`) | `logDeriv_fun_prod`, `HasDerivAt.logDeriv_Gamma`, `HasDerivAt.const_cpow` |
| §5.5(iv) Bohr–Mollerup | `dlmf_5_5_iv` | `Real.eq_Gamma_of_log_convex` |

### §5.6 Inequalities (`Azurite/Texts/DLMF/Chapter5/Section6.lean`, `Section6Reciprocal.lean`, `Section6Stirling.lean`, `Section6Ratio.lean`) — COMPLETE 2026-11-11

**Reading of the page:** the WebFetch rendering of 5.6.9 showed `exp(1/(6|z|) − 1)`; a numerical check (20 000 random `z`, `ℜz ∈ [0, 6]`) gives a max ratio 0.98 for `√(2π)|z|^{x−1/2} e^{−π|y|/2} e^{1/(6|z|)}` and > 1 with the extra `−1`, so the statement is the former. 5.6.5's first argument is `x + s^{1/2}` (Kershaw).

**DEFERRED (proofs):**
* 5.6.8 DONE 2026-11-11 (`Section6Ratio.lean`), along the plan below via §5.12.
* 5.6.9 DONE 2026-11-11 (`Section6Stirling.lean`).

| Equation | Theorem | Mathlib |
|---|---|---|
| 5.6.1 | `dlmf_5_6_1`; `stirlingMu`, `stirlingG`, `hasSum_stirlingG`, `stirlingG_pos`, `stirlingG_lt` (`0 < g(t) < 1/(12t) − 1/(12(t+1))`), `stirlingMu_eq_sum`, `stirlingMu_add_nat_eq`, `tendsto_stirlingMu`, `stirlingMu_bounds`, `stirlingMu_strict`, `log_Gamma_add_nat` | `Real.hasSum_log_one_add_inv`, `Stirling.tendsto_stirlingSeq_sqrt_pi`, `Real.BohrMollerup.tendsto_logGammaSeq`, `Real.tendsto_mul_log_one_add_div_atTop` |
| 5.6.2, 5.6.3 | `dlmf_5_6_3`, then `dlmf_5_6_2` by `(a + b)² ≤ 2(a² + b²)` (`Section6Reciprocal.lean`, DONE 2026-11-10, user: "Let's push on 5.6.2 and 5.6.3"). Own proof, no numerics: symmetry `x ↔ 1/x`; for `x ≥ 3/2` both terms decrease (`log_Gamma_monotoneOn`, `log_Gamma_antitoneOn`); on `[1, 3/2]` strong convexity of `ln Γ` with explicit constants from the ψ series (`psiR_sub_one_ge`: `ψ(t) − ψ(1) ≥ (6/5)(t − 1)` via `ψ(3/2) − ψ(1) = 2 − 2 ln 2`; `psiR_one_sub_ge`: `ψ(1) − ψ(t) ≥ (8/5)(1 − t)` via Basel; `neg_log_Gamma_le_right/left`), `e^A + e^B ≤ 2e^{(A+B)/2 + (A−B)²/8}` (`exp_add_exp_le_two`, `cosh x ≤ e^{x²/2}`), and a quartic `Q(ε, γ) ≤ 0` on `[0, ½]` (`recip_poly_nonpos`, `nlinarith`; max ≈ −1.25). Tangent lines alone fail near `x = 1` (the margin is `≈ 0.8(x − 1)²`); the curvature `ψ′(1) = π²/6` is what makes it work. | `Real.cosh_le_exp_half_sq`, `hasSum_zeta_two`, `monotoneOn_of_deriv_nonneg` |
| 5.6.4 (Gautschi) | `dlmf_5_6_4`; `psiR_strictMonoOn_pos`, `strictConvexOn_log_Gamma` (not in Mathlib), `log_Gamma_add_one` | `StrictMonoOn.strictConvexOn_of_deriv` |
| 5.6.5 (Kershaw) | `dlmf_5_6_5`; `kershawPhi`, `tendsto_kershaw_sum`, `kershawPhi_sqrt_nonneg`, `kershawPhi_mid_nonpos`, `log_sub_log_le_div_sqrt` (log mean ≥ geometric), `two_mul_div_le_log_sub_log` (log mean ≤ arithmetic) | `Real.self_le_sinh_iff`, `Real.hasSum_log_sub_log_of_abs_lt_one` |
| 5.6.6 | `dlmf_5_6_6` (`x` not a pole); `norm_GammaSeq_eq`, `abs_GammaSeq_eq` | `Complex.GammaSeq_tendsto_Gamma`, `Real.GammaSeq_tendsto_Gamma` |
| 5.6.7 | `dlmf_5_6_7` (`x ≥ ½`; `norm_mul_le_norm_mul`) | `Complex.norm_add_mul_I` |
| 5.6.8 | `dlmf_5_6_8` (`b − a ≥ 1`, `a ≥ 0`, `ℜz > 0`): with `w = z + a`, `c = b − a`, `Γ(w)/Γ(w + c) = Γ(c)⁻¹∫₀^∞ e^{−wu}(1 − e^{−u})^{c−1} du` (`gamma_ratio_eq_integral`, Euler's beta integral with `s = e^{−u}`); rotate the ray to `ph u = −ph w` (`integral_rotRay_eq`, sector bound `sector_facts`), `\|1 − e^{−u}\| ≤ \|u\|` for `ℜu ≥ 0` (`norm_one_sub_exp_neg_le`, from §2.1), so `\|Γ(w)/Γ(w + c)\| ≤ \|w\|^{−c}` (`norm_gamma_ratio_le`), and `\|w\| ≥ \|z\|` | `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `Real.integral_rpow_mul_exp_neg_mul_Ioi` |
| 5.6.9 | `dlmf_5_6_9` (`ℜz ≥ 0`, `z ≠ 0`): for `ℜz > 0` (`norm_Gamma_le_of_re_pos`) `Γ = √(2π)e^{−z}z^{z−½}e^{J}` (`scaledGamma_eq_exp`), Stieltjes `\|J\| ≤ 1/(6\|z\|)` (`norm_binetJ_le_inv`), `π\|y\|/2 ≤ y ph z + x` (`pi_mul_abs_im_le`, from `ψ cos ψ ≤ sin ψ`, `mul_cos_le_sin`); `ℜz = 0` by continuity (`Section6Stirling.lean`) | `Complex.norm_cpow_of_ne_zero`, `Real.le_tan` |

### §5.7 Series Expansions (`Azurite/Texts/DLMF/Chapter5/Section7.lean`, `Section7Zeta.lean`, `Section7Log.lean`, `Section7Recip.lean`) — COMPLETE (2026-11-10)

**Reading of the page:** the WebFetch rendering of 5.7.7 dropped the halves; the equation is `ψ(½ + ½z) − ψ(½z) = 2∑_{k≥0} (−1)ᵏ/(k + z)` (checked numerically). `ζ` is Mathlib's `riemannZeta`; Mathlib has no complex `ln Γ`, so 5.7.3 is stated exponentiated on the disc and with the real logarithm on `(−1, 2)`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 5.7.1 | `dlmf_5_7_1` (every `z`); `recipGammaCoeff` (Taylor coefficients of `1/Γ` at `0`, DLMF's definition), `recipGammaCoeff_zero`, `recipGammaCoeff_one` (`c₁ = 1`), `recipGammaCoeff_two` (`c₂ = γ`), `hasSum_recipGamma` | `Complex.hasSum_taylorSeries_of_entire`, `Complex.differentiable_one_div_Gamma` |
| 5.7.2 | `dlmf_5_7_2` (`k = n + 2`, holds for `k ≥ 2`); `recipGamma_eq_mul` (`1/Γ(z) = z/Γ(1 + z)`), `recipGammaCoeff_succ`, `recipGammaOneAddCoeff_succ` (Leibniz on `h′ = −h ψ(1 + ·)`), `negDigammaOneAddCoeff` (coefficients of `−ψ(1 + z)` from 5.7.4), `hasFPowerSeriesAt_of_hasSum`, `iteratedDeriv_div_factorial_of_hasSum` | `iteratedDeriv_mul`, `AnalyticAt.hasFPowerSeriesAt`, `HasFPowerSeriesAt.eq_formalMultilinearSeries`, `FormalMultilinearSeries.ofScalars_series_injective` |
| 5.7.3 | `dlmf_5_7_3` (`|z| < 2`, `z ≠ −1`, exponentiated), `dlmf_5_7_3_real` (`x ∈ (−1, 2)`, real log); `lnGammaTerm`, `lnGammaSeries`, `summable_lnGammaTerm`, `Gamma_two_add_eq_exp`, `hasDerivAt_lnGammaSeries`, `hasSum_digamma_two_add`, `norm_zeta_sub_one_le`, `hasSum_zeta_sub_one_succ`, `hasSum_telescope_succ` | `hasDerivAt_tsum_of_isPreconnected`, `IsOpen.is_const_of_deriv_eq_zero`, `hasSum_zeta_two` |
| 5.7.4 | `dlmf_5_7_4` (`|z| < 1`); `hasSum_zeta_add_two` | `zeta_nat_eq_tsum_of_gt_one`, `HasSum.prod_fiberwise` |
| 5.7.5 | `dlmf_5_7_5` (HasSum form), `dlmf_5_7_5_eq`; `hasSum_zeta_odd_series`, `hasSum_zeta_sub_one`, `norm_natCast_add_two` — direct proof, no identity theorem | `cot_series_rep'`, `summable_cotTerm` |
| 5.7.6 | `dlmf_5_7_6`, `dlmf_5_7_6_alt`; `psiTerm`, `psiSeries`, `analyticOnNhd_psiSeries`, `psiSeries_ofReal`, `exists_psiTerm_bound` | `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` |
| 5.7.7 | `dlmf_5_7_7` (limit of partial sums; conditional convergence); `tendsto_of_even_odd_cplx`, `sum_range_two_mul_pair` | |
| 5.7.8 | `dlmf_5_7_8` | `Complex.hasSum_im` |

### §5.8 Infinite Products (`Azurite/Texts/DLMF/Chapter5/Section8.lean`) — COMPLETE (2026-11-10)

Each product is stated as an unconditionally convergent `tprod` (`Multipliable ∧ value`) and, in the helper lemmas, as the limit of its partial products. All come from Euler's sequence `GammaSeq`. Conditions: with Mathlib's junk values (`Γ = 0` at the poles, `x/0 = 0`) 5.8.2 and 5.8.5 hold for every argument; DLMF's "no `bᵢ` a pole" in 5.8.5 is dropped.

| Equation | Theorem | Mathlib |
|---|---|---|
| 5.8.1 | `dlmf_5_8_1` (every `z`); `tendsto_inv_GammaSeq` (`1/GammaSeq → 1/Γ` everywhere, poles included) | `Complex.GammaSeq_tendsto_Gamma` |
| 5.8.2 | `dlmf_5_8_2`; `weierstrassFactor`, `weierstrass_partial_eq` (partial product `= (1/GammaSeq) e^{z(γ − Hₙ + ln n)}`), `tendsto_weierstrass_partial`, `norm_weierstrassFactor_sub_one_le` (`≤ e\|z\|²/(k + 1)²`), `multipliable_weierstrassFactor`, `tprod_eq_of_tendsto_prod_range` | `Real.tendsto_harmonic_sub_log`, `Complex.multipliable_one_add_of_summable`, `Complex.norm_exp_sub_one_sub_id_le` |
| 5.8.3 | `dlmf_5_8_3` (`x ≠ 0, −1, …`); `partial_5_8_3_eq`, `tendsto_partial_5_8_3`, `summable_5_8_3` | `norm_natCast_cpow_of_pos`, `Real.multipliable_one_add_of_summable` |
| 5.8.4–5.8.5 | `dlmf_5_8_5` (`a b : Fin m → ℂ`, `∑ aᵢ = ∑ bᵢ`); `ratioFactor`, `ratio_partial_eq`, `tendsto_ratio_partial`, `norm_ratioFactor_sub_one_le` (`≤ (4M² + 2MB)/k²`), `multipliable_ratioFactor`, `norm_prod_one_add_sub_one_sub_sum_le` (`\|∏(1 + uᵢ) − 1 − ∑uᵢ\| ≤ e^T − 1 − T`) | `Finset.norm_prod_one_add_sub_one_le` |

### §5.9(i) Integral Representations: Gamma Function (`Section9.lean`, `Section9Regions.lean`, `Section9Trig.lean`, `Section9Hankel.lean`, `Section9Temme.lean`) — COMPLETE (2026-11-10)

Scope (user): §5.9(i) up to, not including, Binet's formula. The trigonometric integrals converge only conditionally at `∞` and are stated as limits of `∫₀^R`. Hankel's loop is formalized on explicit keyhole contours: rays `arg t = α` and `arg t = −β` from `|t| = δ` to `∞` and the arc of `|t| = δ`, with `t^{−z} = r^{−z} e^{−izφ}` continued along the contour (`hankelF`). DLMF's loop is `α = β = π`, any `δ > 0`; path independence for arbitrary loops is not formalized. In 5.9.7 the point `z = 0` is excluded, where the integral is Dirichlet's `π/2`, the limit of `Γ(z) sin(½πz)`.

| Equation | Theorem | Mathlib |
|---|---|---|
| 5.9.1 | `dlmf_5_9_1`; complex Laplace transform `integral_cpow_mul_cexp_neg` (`∫ t^{a−1} e^{−zt} = Γ(a) z^{−a}`, `ℜz > 0`, by analyticity in `z`: `hasDerivAt_laplace_cpow`, `eqOn_of_eq_on_pos_reals`) | `Complex.integral_cpow_mul_exp_neg_mul_Ioi`, `integral_comp_rpow_Ioi` |
| 5.9.2 | `dlmf_5_9_2`; `hankelLoop_eq` (all keyholes `α, β ∈ (½π, 3π/2)`), `hankelLoop_eq_of_re_lt_one` (rays are Laplace transforms, `integral_ray_full`; small pieces vs arc by termwise series, `hasSum_integral_cpow_mul_cexp`, `hasSum_hankelArc`), `differentiable_hankelRay` (Mellin), `differentiable_hankelArc` (`differentiable_integral_mul_cexp`) | `mellin_differentiableAt_of_isBigO_rpow_exp`, `Complex.Gamma_mul_Gamma_one_sub`, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` |
| 5.9.2_5 | `dlmf_5_9_2_5` (`temmePhi` = DLMF's `Φ`); homotopy form of Cauchy's theorem `integral_homotopy` (Fubini on the rectangle); curve `temmeCurve` = `e^{iθ}/sinc θ` (`csinc = dslope sin 0`), `temmeV` (`= 1 − Φ`, `temmeV_eq`; `temmeV_le_one`, i.e. `Φ ≥ 0`), `integral_temme_sym` (`s′(θ) + s′(−θ) = 2i`), `cexp_mul_cpow_eq_hankelF` (`t = zs` maps the `s`-keyhole to a Hankel keyhole with angles `a ± arg z`), `temme_identity`, tails `norm_integral_hankelRay_tail_le`, `tendsto_temmeRho` | `differentiableOn_dslope`, `DifferentiableOn.deriv`, `integral_integral_swap`, `Real.cos_le_sinc` |
| 5.9.3 | `dlmf_5_9_3`; `integral_comp_abs_complex` | — |
| 5.9.4 | `dlmf_5_9_4` (`z ∉ {0, −1, …}`); `upperGammaOne` (Mellin transform, entire), `gammaSeriesTerm`, `differentiableAt_gammaSeries`, `hasSum_integral_exp_tail` | `differentiableOn_tsum_of_summable_norm`, `hasSum_integral_of_summable_integral_norm` |
| 5.9.5 | `dlmf_5_9_5` (`−n − 1 < ℜz < −n`); `norm_cexp_neg_sub_sum_le` | `Complex.exp_bound`, `integral_Ioi_cpow_of_lt` |
| 5.9.6 | `dlmf_5_9_6` (`0 < ℜz < 1`, limit of `∫₀^R`); Abelian theorem `tendsto_laplace_of_tendsto_integral`, `exists_tendsto_integral_cpow_mul_cexp` (one integration by parts) | `integral_Ioi_mul_deriv_eq_deriv_mul`, `tendsto_integral_filter_of_dominated_convergence` |
| 5.9.7 | `dlmf_5_9_7` (`−1 < ℜz < 1`, `z ≠ 0`); `sinAbel`, `mul_sinAbel_eq` (Abel means continued to `ℜz > −1` as Mellin transforms) | `mellin_differentiableAt_of_isBigO_rpow_exp` |
| 5.9.8, 5.9.9 | `dlmf_5_9_8`, `dlmf_5_9_9` (`n ≥ 2`); `integral_comp_pow_eq` (`u = tⁿ`) | `intervalIntegral.integral_comp_mul_deriv'''` |

### §5.9(i) Binet's Formula (`Section9Binet.lean`, `Section9BinetArctan.lean`, `Section9Barnes.lean`, `Section9Boyd.lean`, `Section9BoydCauchy.lean`, `Section9BoydFormula.lean`) — COMPLETE (2026-11-10)

Mathlib has no complex `Ln Γ`; as in §5.7, 5.9.10–5.9.11 are stated exponentiated (`Γ(z) = exp(…)`, so every value of `Ln Γ(z)` is covered), 5.9.10_2 also with the real logarithm on `(0, ∞)`. 5.9.11 is proved for `z` in the slit plane (`|ph z| < π`) and every `1 < c < 2`; the contour `ℜs = −c` is parametrized `s = −c + iy`, `ds = i dy`. `Γ*` of 5.9.11_1–5.9.11_2 is `scaledGamma` = `Γ(z)/(√(2π) e^{−z} z^{z−½})`, DLMF 5.11.3 (principal powers).

| Equation | Theorem | Mathlib |
|---|---|---|
| 5.9.10_2 | `dlmf_5_9_10_2` (`ℜz > 0`), `dlmf_5_9_10_2_real`; `binetPhi` (`\|φ\| ≤ 3` via `one_sub_exp_mul_binetPhi`), `binetJ` (Laplace transform of `φ`, §1.14(iii)), `binetJR_sub` (`J(x) − J(x + 1)` = Stirling's `g`), `binetJR_eq_stirlingMu` (`J = μ` of §5.6), identity theorem (`Section9Binet.lean`) | `integral_integral_swap` |
| 5.9.10 | `dlmf_5_9_10` (`ℜz > 0`); `hasSum_coth_series_exp`, `integral_sin_div_exp_sub_one`, `arctan_div_eq_integral` (Table 1.14.3), `integral_arctan_eq_binetJ` (Fubini) (`Section9BinetArctan.lean`) | `Complex.arctan`, `integral_integral_swap` |
| 5.9.10_1 | `dlmf_5_9_10_1` (`ℜz > 0`); `binetLog`, `integral_arctan_eq_integral_log` (integration by parts) (`Section9BinetArctan.lean`) | `integral_Ioi_mul_deriv_eq_deriv_mul` |
| 5.9.11 | `dlmf_5_9_11` (`z ∈ slitPlane`, `1 < c < 2`); `barnesF` = `ln(1 + z) − z`, `mellin_barnesF` (`π a^{−s}/(s sin πs)`, `−2 < ℜs < −1`), `log_one_add_sub_eq_integral` (Mellin inversion), `hasSum_log_one_add_sub`, `Gamma_add_one_eq_exp` (5.8.2 + ζ series) (`Section9Barnes.lean`) | `mellinInv_mellin_eq`, `riemannZeta` |
| 5.9.11_1 | `dlmf_5_9_11_1` (`ℜz > 0`); `scaledGamma`, `scaledGamma_eq_exp` (`Γ* = e^{J}`), `norm_scaledGamma_sub_one_le` (Stieltjes-type bound `\|J(z)\| ≤ 1/(6\|z\|)`, `norm_binetJ_le_inv`, from `hasSum_binetPhi`), `exists_bound_scaledGamma_near_zero`, `scaledGamma_mul_scaledGamma_neg` (`Γ*(it)Γ*(−it) = 1/(1 − e^{−2πt})`) (`Section9Boyd.lean`); half-plane Cauchy formula `HalfPlaneDecay`, `integral_line_eq` (rectangles + residues, `T → ∞`), `integral_halfPlane_inside` / `_outside` (`δ → 0`, dominated convergence) (`Section9BoydCauchy.lean`); `halfPlaneDecay_scaledGamma`, `boyd_aux`, `scaledGamma_inv_I` (`Section9BoydFormula.lean`) | `Complex.Gamma_mul_Gamma_one_sub` |
| 5.9.11_2 | `dlmf_5_9_11_2` (`ℜz > 0`; `boyd_aux` with the roles of `Γ*` and `1/Γ*` swapped) (`Section9BoydFormula.lean`) | — |


### §5.9(ii) Psi Function, Euler's Constant, and Derivatives (`Section9Psi.lean`, `Section9PsiEuler.lean`, `Section9GammaPrimitive.lean`, `Section9PsiBarnes.lean`) — COMPLETE (2026-11-10)

`ψ` is Mathlib's `Complex.digamma` (`Γ′/Γ`). The exponentiated `Ln Γ` formulas of §5.9(i) differentiate to formulas for `ψ` through `digamma_add_eq_deriv` (`Γ(w + a) = exp(E(w))` on an open set ⇒ `ψ(z + a) = E′(z)`). 5.9.12–5.9.16 and 5.9.19 hold for `ℜz > 0`; the integrands are shown integrable (`integrableOn_dlmf_*`), so the Bochner integrals are genuine. 5.9.17 is proved for `z` in the slit plane (`|ph z| < π`; DLMF's `|ph z| ≤ π − δ` for some `δ > 0` is the same set) and every `1 < c < 2`, with `s = −c + iy`, `ds = i dy`, as in 5.9.11. 5.9.20 (added in DLMF 1.2.6): the complex `∫_c^z` is taken along the segment from `c` to `z` (in the half-plane, so any path there gives the same value), plus a real form `∫_c^z Γ(x) dx` for `c, z > 0`.

| Equation | Lean | Main tools |
|---|---|---|
| 5.9.12 | `dlmf_5_9_12`, `integrableOn_dlmf_5_9_12`; 5.9.13 + Frullani `log_eq_integral_frullani` (Table 1.14.4, row 13 at `s = 0`) (`Section9Psi.lean`) | `laplace_exp_sub_exp_div` |
| 5.9.13 | `dlmf_5_9_13`; 5.9.10_2 differentiated (`J′ = −ℒ(tφ)`), `psiLaplace_eq` (`Section9Psi.lean`) | `hasDerivAt_laplace`, `dlmf_table_1_14_4_r1` |
| 5.9.14 | `dlmf_5_9_14`; `t = eᵘ − 1` (`image_exp_sub_one_Ioi`, `psiShiftSubst`) turns `(1/(1 + t) − (1 + t)^{−z})/t` into the integrand of 5.9.16, the rest is 5.9.18 (second form) (`Section9PsiEuler.lean`) | `integral_image_eq_integral_abs_deriv_smul` |
| 5.9.15 | `dlmf_5_9_15`; 5.9.10 differentiated under the integral sign, `hasDerivAt_binetArctanInt`, `hasDerivAt_arctan_div_param` (`∂/∂z arctan(t/z) = −t/(t² + z²)`) (`Section9Psi.lean`) | `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `hasDerivAt_arctan_of_mem` |
| 5.9.16 | `dlmf_5_9_16` (first equality: 5.9.12 at `z` minus at `1`), `dlmf_5_9_16_2` (second: `t = e^{−u}`, `image_exp_neg_Ioi`, `psiExpSubst`); `integrableOn_dlmf_5_9_16`, `integrableOn_dlmf_5_9_16_2` | `Complex.digamma_one` |
| 5.9.17 | `dlmf_5_9_17` (`z ∈ slitPlane`, `1 < c < 2`); 5.9.11 differentiated, `barnesZetaKernel`, `hasDerivAt_barnesZetaKernel`, `norm_barnesZetaKernel'_le` (`C e^{−(π−θ)\|y\|}` on a neighbourhood with `\|ph w\| < θ < π`), `norm_riemannZeta_le_tsum` (`\|ζ(u)\| ≤ ∑ n^{−ℜu}`) (`Section9PsiBarnes.lean`) | `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `norm_sin_pi_mul_ge` |
| 5.9.18 | `dlmf_5_9_18_1` (Mathlib `Real.eulerMascheroniConstant_eq_neg_integral_log`), `dlmf_5_9_18_2` (`∫₀¹ dt/(1 + t) = ∫₁^∞ dt/(t(1 + t)) = ln 2`), `dlmf_5_9_18_3` (by parts on `(0, 1]` against `1 − e^{−t}` and on `(1, ∞)` against `−e^{−t}`), `dlmf_5_9_18_4` (5.9.12 at `z = 1`); `integrableOn_dlmf_5_9_18_2` | `integral_eq_sub_of_hasDerivAt_of_tendsto`, `integral_Ioi_mul_deriv_eq_deriv_mul`, `Real.continuous_mul_log` |
| 5.9.19 | `dlmf_5_9_19` (`n ≥ 0`), `integrableOn_dlmf_5_9_19`; `iteratedDeriv_Gamma_eq_mellin` (iterated Mellin derivative of `logPowExp n = (ln t)ⁿ e^{−t}`; `\|ln t\| ≤ t^{−ε}/ε` near `0`) (`Section9PsiEuler.lean`) | `mellin_hasDerivAt_of_isBigO_rpow`, `GammaIntegral_eq_mellin` |
| 5.9.20 | `dlmf_5_9_20` (segment, `ℜz, ℜc > 0`), `dlmf_5_9_20_real`; `gammaPrimitive` differentiated under the integral sign (`hasDerivAt_gammaPrimitive`), dominated by the mean value bound `norm_cpow_sub_cpow_le` (`\|t^a − t^b\| ≤ \|a − b\| \|ln t\| (t^{ℜa} + t^{ℜb})`) (`Section9GammaPrimitive.lean`) | `norm_image_sub_le_of_norm_deriv_le_segment'`, `intervalIntegral.integral_eq_sub_of_hasDerivAt` |

### §5.10 Continued Fractions (`Section10Orth.lean`, `Section10.lean`) — COMPLETE (2026-11-11)

The DLMF does not define `aₖ` in general (it cites Char 1980 for `a₇, …`). Definition used here: by 5.9.10_1, Binet's function `J(z) = Ln Γ(z) + z − (z − ½) ln z − ½ ln(2π)` (`binetJ`, 5.9.10_2) is the Cauchy transform `J(z) = ∫ w(x)/(z − ix) dx` of the even weight `w(x) = −ln(1 − e^{−2π|x|})/(2π)` (`binetJ_eq_G`); `a₀ = ∫ w` and `aₖ` (`k ≥ 1`) are the recurrence coefficients `λₖ = hₖ/h_{k−1}` of its monic orthogonal polynomials (`binetA`). Then the convergents of 5.10.1 are `−i Qₙ(−iz)/Pₙ(−iz)` (`binetCF_canonical`). 5.10.1 is stated exponentiated, as 5.9.10: the continued fraction (§1.12 `cfConv`, `b₀ = 0`, `bₖ = z`) converges to `J(z)` and `Γ(z) = exp((z − ½) ln z − z + ½ ln(2π) + J(z))`. The convergence holds for every `ℜz ≠ 0` (proved for DLMF's `ℜz > 0`).

The weight has unbounded support, so Markov's theorem (§4.9) does not apply; the general theory (`Section10Orth.lean`, REUSABLE: any `SymWeight` = even, positive off `0`, all moments finite) proves convergence under a moment bound `m_{2n} ≤ K (Cn)^{2n}` without Hilbert-space machinery:

* orthogonality of the recurrence polynomials (`orth`, parity `P_comp_neg`), `hₙ = L(Pₙ²) > 0`, `hₙ ≤ m_{2n}`;
* Markov's formula `G(ζ)Pₙ(ζ) − Qₙ(ζ) = ∫ Pₙ w/(ζ − x)` (`G_mul_pz_sub_qz`), the reproducing identity `integral_P_mul_div`, `Pₙ(ζ) ≠ 0` off `ℝ` (`pz_ne_zero`);
* the error bound `|G − Qₙ/Pₙ| ≤ 1/(|ℑζ| Sₙ)`, `Sₙ = ∑_{k<n} |Pₖ(ζ)|²/hₖ` (`norm_G_sub_le`; Cauchy–Schwarz `sq_integral_mul_w_le` via `discrim_le_zero`);
* Christoffel–Darboux at `(ζ, ζ̄)` (`christoffel_darboux`) ⇒ `2|ℑζ| S_{n+1} ≤ √λ_{n+1}(S_{n+2} − Sₙ)` (`two_abs_im_mul_S_le`) ⇒ `Sₙ → ∞` if `∑ 1/√λₙ = ∞` (`tendsto_atTop_of_growth`);
* Carleman's inequality (`not_summable_of_prod_ge`, weights `(j + 2)^{j+1}/(j + 1)^j`) with `∏ λₖ = hₙ/h₀ ≤ m_{2n}/h₀` ⇒ `∑ 1/√λₙ = ∞` (`not_summable_inv_sqrt_lam`); main theorem `tendsto_qz_div_pz`.

| Equation | Lean | Main tools |
|---|---|---|
| 5.10.1 | `dlmf_5_10_1` (`ℜz > 0`); `binetWeight`, `binet_mom_even_tsum`, `binet_mom_le` (`m_{2n} ≤ (1/12)(n/π)^{2n}`), `binetJ_eq_G`, `binetCF_canonical`, `binetCF_nonzero` (tails have `ℜ > 0`) | `SymWeight.tendsto_qz_div_pz`, `dlmf_1_12_4`, `integral_arctan_eq_integral_log`, `Real.hasSum_pow_div_log_of_abs_lt_one`, `hasSum_integral_of_summable_integral_norm` |
| 5.10.2 | `dlmf_5_10_2` (all seven values); `binet_mom_even` (`m_{2k} = (−1)ᵏ B_{2k+2}/((2k + 1)(2k + 2))`, `hasSum_zeta_nat`), `binet_mom_eq` (`m₀, …, m₁₂` from `B₂, …, B₁₄`), `binetR` / `binetTQ` / `L_binetR` (polynomials and moments of the stated values), `binetTQ_ratios` (`decide +kernel` over `ℚ`), `binetR_eq_P` | `bernoulli'_twelve`, `bernoulli'_fourteen` (§3.5) |

### §5.11(i) Poincaré-Type Expansions (`Section11Stirling.lean`, `Section11Psi.lean`, `Section11Gstar.lean`, `Section11Laplace.lean`, `Section11LaplaceAsymp.lean`, `Section11ShiftCoeff.lean`, `Section11Shift.lean`, `Section11Modulus.lean`) — COMPLETE 2026-11-11

Binet's function is extended to the slit plane by the Stieltjes-type integral `J(z) = ∫₀^∞ φ(t)/(z + t)² dt`, `φ(t) = ({t} − {t}²)/2` (`stirlingJ`); on `(0, ∞)` it is §5.6's `μ` (`stirlingJR_eq_stirlingMu`), it is holomorphic on the slit plane (`hasDerivAt_stirlingJ`, `hasDerivAt_integral_div_add_pow`), and `Γ(z) = exp((z − ½) ln z − z + ½ ln(2π) + J(z))` there (`Gamma_eq_exp_stirlingJ`, identity theorem), so `J(z) = Ln Γ(z) − (z − ½) ln z + z − ½ ln(2π)` for a value of `Ln Γ`. Integration by parts against the periodic Bernoulli functions of §2.10 (`stirling_ibp_unit`, `stirlingK_rec`) gives the closed form `J = ∑_{j≤m} B_{j+2}/((j + 2)(j + 1) z^{j+1}) − K_{m+2}/(m + 2)`, `Kₘ(z) = ∫₀^∞ B̃ₘ(t)/(z + t)^m dt` (`stirlingJ_eq_sum`), and the sector bound `|z + t| ≥ sin(½δ)(|z| + t)` (`norm_add_ofReal_ge`) gives `Kₘ = O(z^{1−m})` in `|ph z| ≤ π − δ`. "As `z → ∞` in `|ph z| ≤ π − δ`" is `IsAsympExpansionDLMF (closedSectorDLMF 0 (π − δ))` of §2.1.

| Equation | Lean | Main tools |
|---|---|---|
| 5.11.1 | `dlmf_5_11_1` (`0 < δ ≤ π`); coefficients `stirlingSeriesCoeff` (`stirlingSeriesCoeff_odd`: `B_{2k}/(2k(2k − 1))`, `stirlingSeriesCoeff_even`: `0`), `stirlingJ_sub_sum` | `periodicBernoulli`, `hasDerivAt_bernoulliFun`, `intervalIntegral.sum_integral_adjacent_intervals` |
| 5.11.2 | `dlmf_5_11_2` (for `ψ(z) − ln z`; `psiCoeff`: `d₁ = −½`, `d_{2k} = −B_{2k}/(2k)`, `d_{2k+1} = 0`); `digamma_eq_log_sub_add_deriv`, `deriv_stirlingJ_eq` (closed form differentiated), `stirlingL` | `digamma_add_eq_deriv`, `hasDerivAt_integral_div_add_pow` |
| 5.11.3 | `dlmf_5_11_3` (`Γ* ∼ ∑ gₖ z^{−k}` in `\|ph z\| ≤ π − δ`, `gₖ = BZ.stirlingCoeff k` = formal exponential `BZ.seriesExp` of Stirling's series), `dlmf_5_11_3_eq` (`Γ = e^{−z} z^z (2π/z)^{1/2} Γ*` on the slit plane), `tendsto_scaledGamma` (`Γ* → 1`), `scaledGamma_eq_exp_stirlingJ`; general `isAsympExpansion_cexp` (exponential of an asymptotic expansion without constant term: `X_pow_dvd_trunc`, `norm_cexp_trunc_sub_le` by the mean value inequality for `e^{−P}E`), `isAsympExpansion_congr` (`Section11Gstar.lean`) | `BZ.derivative`-free coefficient recursion `BZ.seriesExp_succ`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `Polynomial.X_pow_dvd_iff` |
| 5.11.4 | `dlmf_5_11_4` (`g₀ … g₆`; `stirlingCoeff_four/five/six`, BZ has `g₀ … g₃`) | `bernoulli'_six` (§3.5) |
| 5.11.5 | `dlmf_5_11_5` (`gₖ = √2 (½)ₖ a_{2k}`): `Γ(x+1) = x^{x+1}e^{−x}∫₀^∞ e^{−x p(τ)} dτ`, `p = τ − 1 − ln τ` (`Gamma_add_one_eq_laplace`), split at `τ = 1` (`integral_laplace_split`); Watson/Laplace 2.3.15 on each side (`laplace_right`, `laplace_left`, coefficients `laplaceB ∓1`), the generic coefficients identified with `aₖ` and `(−1)ᵏ aₖ` through the formal Lagrange-inversion series `laplaceCoeff_series`/`laplaceCoeff_rec` (`Section11Laplace.lean`); then uniqueness of expansions in `x^{−1/2}` against 5.11.3 on `(0, ∞)` (`hasPowExpansion_scaledGamma_real`, `hasPowExpansion_even`, `sqrt_two_pi_mul_scaledGamma`) (`Section11LaplaceAsymp.lean`) | `dlmf_2_3_15`, `HasPowExpansion.unique`, `Gamma_nat_add_half_eq` |
| 5.11.6 | `stirlingA` (`a₀ = 1/√2`, the recursion as definition), `dlmf_5_11_6` (`k ≥ 1`), `eq_stirlingA_of_rec` (uniqueness) | well-founded recursion |
| 5.11.7 | `dlmf_5_11_7` (`a > 0`, `b ∈ ℂ`, `AsympEqDLMF` in `\|ph z\| ≤ π − δ`, principal powers): `Γ(az + b)` divided by the right side is `exp R_b(az)` and `R_b → 0` by 5.11.8; `tendsto_real_mul_sector` | `sqrt_two_pi_eq_exp` (§5.9), `Complex.cpow_def_of_ne_zero` |
| 5.11.8 | `dlmf_5_11_8` (every `h ∈ ℂ`): `Γ(z + h) = exp((z + h − ½) ln z − z + ½ ln(2π) + R_h(z))` when `z + h` is in the slit plane (`Gamma_add_eq_exp_lnGammaShiftRem`), so `R_h` (`lnGammaShiftRem`) is `Ln Γ(z + h)` minus the leading terms for a value of `Ln`; `R_h ∼ ∑ lnGammaShiftCoeff h n z^{−n}` = `∑_{k≥2} (−1)ᵏ Bₖ(h)/(k(k − 1) z^{k−1})` (Mathlib `Polynomial.bernoulli`). Stirling's series 5.11.1 composed with `1/(z + h) = w(1 + hw)^{−1}` (`HasPowExpansion.subst_comp`, `shiftV`), `ln(z + h) − ln z = ln(1 + h/z)` eventually (`eventually_shift_sector`), `ln(1 + v)` from `Complex.norm_log_sub_logTaylor_le` (`hasPowExpansion_log_one_add`); coefficients identified in `Section11ShiftCoeff.lean` (`lnGammaShiftSeries_eq`: `Bₙ(h) = ∑ C(n, i) Bᵢ h^{n−i}`, `C(k, d)(k + 2)(k + 1) = C(k + 2, d + 2)(d + 2)(d + 1)`) | `trunc_aeval_trunc`, `HasPowExpansion.div_var`, `mk_one_pow_eq_mk_choose_add` |
| 5.11.9 | `dlmf_5_11_9` ("uniformly for bounded real `x`" = `AsympEqDLMF` along `𝓟 [−X, X] ×ˢ cobounded ℝ`): `\|Γ(x + iy)\| = √(2π)\|y\|^{x−½}e^{−π\|y\|/2} exp ℜQ` for `\|x\| ≤ \|y\|/2` (`norm_Gamma_eq_mul_exp`), `\|Q\| ≤ K/\|y\|` with `K` depending on `\|x\|` only (`norm_modulusQ_le`: `norm_stirlingJ_le` at `δ = π/4`, Jordan's inequality `abs_arg_one_add_le`) (`Section11Modulus.lean`) | `Real.mul_le_sin`, `Complex.norm_log_one_add_sub_self_le` |

### §5.11(ii) Error Bounds and Exponential Improvement (`Section11Bounds.lean`, `Section11Boyd*.lean`) — DONE 2026-11-11 (5.11.11: `sec` branch for all `K`, `min` form for `K ≥ 3`; `2K^{1/2}` branch for `K = 1, 2` open, see the table)

The remainders after `k = n − 1` are `−(1/2n)∫₀^∞ D(t)/(z + t)^{2n} dt` (5.11.1, `stirlingSeriesRem_eq`) and `∫₀^∞ D(t)/(z + t)^{2n+1} dt` (5.11.2, `psiRem_eq`) with `D = B̃_{2n} − B_{2n}`, from the integration-by-parts forms of §5.11(i). `(−1)ⁿD ≥ 0` by the Fourier series of the Bernoulli polynomials (`bernoulliFun_sub_sign`, Mathlib `hasSum_one_div_nat_pow_mul_cos`). Real `z`: each remainder has the sign of its first neglected term, consecutive remainders differ by that term and have opposite signs, so the remainder is at most the term (`abs_le_of_alternating`); no Laplace-transform argument is needed. Complex `z`: `\|z + t\| ≥ (\|z\| + t) cos(½ ph z)` (`norm_add_ofReal_ge`) bounds the complex remainder by `sec^m(½ ph z)` times the real one at `\|z\|` (`norm_integral_bernD_le`).

| Equation / claim | Lean | Main tools |
|---|---|---|
| "terminated at `k = n − 1`, `z` real and positive: bounded in magnitude by the first neglected terms and have the same sign" | `dlmf_5_11_ii_real` (5.11.1), `dlmf_5_11_ii_psi_real` (5.11.2): `∃ r τ : ℝ`, remainder `= r`, first neglected term `= τ`, `\|r\| ≤ \|τ\|`, `0 ≤ rτ`; remainders `stirlingSeriesRem`, `psiRem`, terms `stirlingFirst`, `psiFirst` | `hasSum_zeta_nat` (sign of `B_{2n}`) |
| "`z` complex: bounded by `sec^{2n}(½ ph z)` for (5.11.1), `sec^{2n+1}(½ ph z)` for (5.11.2), times the first neglected terms" | `dlmf_5_11_ii_complex`, `dlmf_5_11_ii_psi_complex` (`z` in the slit plane, i.e. `\|ph z\| < π`) | `integral_inv_add_pow_complex` |
| Error bounds for 5.11.8 and exponential improvement (Nemes 2013b) | reference only, not formalized | |
| 5.11.10 | `dlmf_5_11_10` (`stirlingR K z = Γ*(z) − ∑_{k<K} gₖ/zᵏ`) | `dlmf_5_11_3_eq` |
| 5.11.11 | Proof from G. Nemes, arXiv:1310.0166 §2 (Boyd gives no proof of the `2K^{1/2}` branch). Boyd's representation (Nemes (2.1)): expanding the kernels of 5.9.11_1 gives `R_K(z) = (2πz^K)⁻¹(i^{K−1}∫₀^∞ t^{K−1}A(t)/(1 − it/z) dt + (−i)^{K−1}∫₀^∞ t^{K−1}B(t)/(1 + it/z) dt)`, `A, B = e^{−2πt}Γ*(±it)` (`stirlingR_eq_boydRem`; moments = `gₖ` by uniqueness, `boydCoeff_eq`), `\|A\| = \|B\| = e^{−2πt}(1 − e^{−2πt})^{−1/2}` (`Γ*(z̄) = conj Γ*(z)`). **`sec` branch, all `K ≥ 1`, `\|ph z\| < π/2`**: `dlmf_5_11_11_sec` (one kernel `≤ sec(ph z)`, the other `≤ 1`; `J_K ≤ ½(1 + ζ(K))Γ(K)/(2π)^K` by `(1−x)^{−1/2} ≤ ½(1 + (1−x)⁻¹)` and `∫ t^{K−1}e^{−2πt}/(1−e^{−2πt}) = Γ(K)ζ(K)/(2π)^K`; `J₁ = 1/π` exactly, which is the factor `4`; `boydZeta`) (`Section11BoydRem.lean`, `Section11BoydBound.lean`). **`2K^{1/2}` branch, `K ≥ 3`**: `dlmf_5_11_11_sqrt` (`\|ph z\| < π/2`), `dlmf_5_11_11_closed` (`\|ph z\| ≤ π/2`, by continuity), `min` form `dlmf_5_11_11`: rotate the first path to `ph s = arctan K^{−1/2}` (`integral_Ioi_rotate`), `\|Γ*(w)\| ≤ (1 − e^{−2πℑw})⁻¹` for `ℜw ≤ 0 < ℑw` (reflection `Γ*(w)Γ*(−w)(1 − e^{2πiw}) = 1` and `\|1/Γ*\| ≤ 1` on `ℜv ≥ 0` by Phragmén–Lindelöf, `norm_inv_scaledGamma_le_one`), then `ζ(K)(1 + 1/K)^{(K+1)/2} ≤ 1 + ζ(K)` (`zeta_mul_le`: `ζ(3) ≤ 5/4` telescoping, `ζ(K) ≤ π⁴/90`, `e^{5/8} < 1.9`) (`Section11BoydRotate.lean`, `Section11BoydSqrt.lean`, `Section11BoydMain.lean`). **Open**: the `2K^{1/2}` branch for `K = 2` (Nemes uses a numerically computed integral `B₂ ≈ 2.8194`; the crude estimate gives `2.285 > 2`, so a certified numerical integration would be needed) and for `K = 1` (unproved in the literature: Nemes, after Theorem 1.3, "The case `N = 1` remains unproved"). Not an erratum (no Lean counterexample), so recorded here only | `PhragmenLindelof.right_half_plane_of_bounded_on_real`, `integral_boundary_rect_eq_zero_of_differentiableOn`, `riemannZeta_four`, `hasSum_integral_of_summable_integral_norm` |
| Remaining references (Boyd's sector `½π ≤ ph z ≤ π`, Olver 1997b, Whittaker–Watson, Spira, Schäfke–Finsterer, Berry, Paris–Kaminski re-expansions) | references only | |

### §5.11(iii) Ratios (`Section11Ratio*.lean`) — DONE 2026-11-11

All in `|ph z| ≤ π − δ`, `a, b, c ∈ ℂ`. Generalized Bernoulli polynomials (24.16.1) are defined formally: `B_n^{(ℓ)}(x) = n! [tⁿ] exp(ℓ ln(t/(eᵗ − 1)) + xt)` with `ln(t/(eᵗ − 1)) = −∑ B′ₖtᵏ/(k·k!)` (`genBernoulli`, `bernLog`, `expPS_bernLog`; complex formal exponential `cSeriesExp`/`expPS`). The convergent form of 24.16.1 on `|t| < 2π` is not proved (Chapter 24); the integer-order generating function `((eᵗ − 1)/t)^m e^{xt}` is (`mk_genBernoulli_one_sub`).

| Equation | Lean | Main tools |
|---|---|---|
| 5.11.12 | `dlmf_5_11_12` (`AsympEqDLMF`) | from 5.11.13 |
| 5.11.13 | `dlmf_5_11_13` (`z^{b−a}Γ(z+a)/Γ(z+b) ∼ ∑ Gₖ z^{−k}`). Proof: 5.11.8 gives `Γ(z+a)/Γ(z+b) = z^{a−b} exp(R_a − R_b)`, exponentiated expansion (`HasPowExpansion.cexp'`, `isAsympExpansion_gammaRatio_exp`); coefficients = `Gₖ` for `b = a + m + 1` by the Beta integral `∫₀^∞ e^{−(x+a)t}(1 − e^{−t})^m dt = m!Γ(x+a)/Γ(x+a+m+1)` + Watson's lemma 2.3.8 + uniqueness along `x → +∞` (`ratioExpCoeff_eq_nat`, `Section11RatioWatson.lean`); then for all `a, b` since both sides are polynomials in `a − b` agreeing at `−1, −2, …` (`ratioExpCoeff_eq`) | `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `dlmf_2_3_8`, `Polynomial.eq_zero_of_infinite_isRoot` |
| 5.11.14 | `dlmf_5_11_14` (`O(w^{−2n})` error for each `n`, `w = z + ½(a+b−1)`, no condition on `ℜ(b − a)` as in DLMF 1.0.21): 5.11.13 for `(a − c, b − c)` in the shifted variable, odd coefficients vanish by `B_k^{(ℓ)}(ℓ/2) = 0` (`genBernoulli_half_odd`, from the symmetry `genBernoulli_sub`) | `tendsto_shift_sector` |
| 5.11.15 | `dlmf_5_11_15` | `genBernoulli_one/two` |
| 5.11.16 | `dlmf_5_11_16` | `genBernoulli_half_four` |
| 5.11.17 | `ratioG` (definition), `dlmf_5_11_17` | |
| 5.11.18 | `ratioH` (definition), `dlmf_5_11_18` | |
| Error bounds for 5.11.14 (Frenzen, Burić–Elezović) | references only | |
| 5.11.19 | `dlmf_5_11_19` (`IsGenAsympExpansionDLMF` with scale `Γ(a + b − c + z − k)`). With `w = z + a + b − c`, reduces to `P(w) − ∑_{k<n} tₖ/(w−1)^{↓k} = O(w^{−n})`; `P ∼` product of two 5.11.13 expansions, the inverse factorial terms expand in `1/w`, and the coefficient identity is proved by polynomial extension in `β = c − a` from the exact case `β = −m`, which is the Chu–Vandermonde identity `∑ (m choose k)(α)ₖ(u − k)^{↓(m−k)} = (u + α)^{↓m}` (`sum_choose_rise_fall`) (`Section11RatioThree.lean`) | `Ring.descPochhammer_smeval_add` |
| Olver (1995) error term for 5.11.19 | reference only | |

### §5.12 Beta Function (`Section12.lean`, `Section12Holo.lean`, `Section12Fourier.lean`, `Section12Trig.lean`, `Section12Loop.lean`, `Section12Pochhammer.lean`) — COMPLETE 2026-11-11

`B(a, b)` is `dlmfBeta a b = Γ(a)Γ(b)/Γ(a + b)`: 5.12.1 defines `B` by the integral (= the Gamma quotient) for `ℜa, ℜb > 0`, and the section uses `B` beyond these half-planes as its meromorphic continuation, which is the Gamma quotient. With Mathlib's `Γ(−n) = 0`, `1/B` and `1/(aB)` at poles of `B` evaluate to `0`, which is the true value, so 5.12.5, 5.12.6 and 5.12.8 hold literally for all parameters in their DLMF ranges. Where DLMF's expression is a removable `0·∞` (`sin(πb)B(a, b)` at `b = −n`, `(e^{2πia} − 1)⁻¹` at integers, `1/(bB)` at `b = 0`), an entire Gamma form covering every parameter is proved (`_gamma` theorems), and the DLMF form is proved off those points. Loop contours are explicit parametrizations (the Hankel-loop convention of §5.9), with branches written as continued phases. Pochhammer's contour is the double loop collapsed onto `[δ, 1 − ε]` (nine pieces), for every `0 < δ ≤ P ≤ 1 − ε`, `ε > 0`. "Can always be deformed" (homotopy invariance) is not formalized beyond this family.

Reusable tools: `hasDerivAt_integral_of_holo` / `differentiableOn_integral_of_holo` (holomorphy of parametric integrals from a bound on the integrand alone, via Cauchy's estimate), `differentiable_integral_mul_cexp_of_bounded`, and `arc0_eq` (a circle around a branch point `= (e^{2πia} − 1)∫₀^δ`, from Cauchy's theorem on a rectangle in log coordinates).

| Equation | Lean | Main tools |
|---|---|---|
| 5.12.1 | `dlmfBeta` (definition), `dlmf_5_12_1` | `Complex.betaIntegral_eq_Gamma_mul_div` |
| 5.12.2 | `dlmf_5_12_2` (`t = sin²θ`) | `integral_image_eq_integral_abs_deriv_smul` |
| 5.12.3 | `dlmf_5_12_3` (`t = u/(1 − u)`), `integrableOn_beta_Ioi` | same |
| 5.12.4 | `dlmf_5_12_4` (`z ≠ 0`, `\|ph z\| < π`): Möbius substitution `t = xu/(1 + x − u)` for `z = x > 0` (`dlmf_5_12_4_pos`), then the identity theorem on the slit plane (`differentiableOn_dlmf_5_12_4`, `exists_slit_shift`) | `eqOn_of_eq_on_pos_reals` |
| 5.12.5 | `dlmf_5_12_5` (`ℜa > 0`, all `b ∈ ℂ`): 5.12.8 at `w = z = 1` under `t = tan θ` (`fourierBetaF_tan`, `integral_cos_cpow_mul_cexp`), then evenness | `Real.hasDerivAt_tan` |
| 5.12.6 | `dlmf_5_12_6` (`ℜa > 0`, all `b`): 5.12.5 shifted by `½π` | `intervalIntegral.integral_comp_add_right` |
| 5.12.7 | `dlmf_5_12_7` (`ℜa > \|ℜb\|`): `s = e^{2t}` on `ℝ` and 5.12.3 | `intervalIntegral.integral_Iic_add_Ioi` |
| 5.12.8 | `dlmf_5_12_8` (`ℜ(a + b) > 1`, `ℜw, ℜz > 0`), Gamma form `fourierBeta_eq`. For `ℜa > 0`, `ℜb > 1` (`fourierBeta_eq_of_re`): `𝓕[s^{b−1}e^{−zs}](ξ) = Γ(b)(z + 2πiξ)^{−b}` (`fourier_gammaDensity`), Fourier inversion, `(w − 2πiξ)^{−a}` as a Gamma integral, Fubini. Then holomorphy in `a` on `ℜa > 1 − ℜb` (`differentiableOn_fourierBeta`, `\|w + it\| ≍ 1 + \|t\|`) and the symmetry `t ↦ −t` remove the extra conditions | `MeasureTheory.Integrable.fourierInv_fourier_eq`, `integral_integral_swap` |
| 5.12.9 | `dlmf_5_12_9` (`0 < c < 1`, `ℜ(a + b) > 0`, `b ≠ 0`; path `t = c + iy`), `dlmf_5_12_9_gamma` (`Γ(a + b)/(Γ(a)Γ(b + 1))`, all `b`): 5.12.8 with `w = c`, `z = 1 − c`, `b + 1` | |
| 5.12.10 | `loop10` (Figure 5.12.1, radius `δ ∈ (0, 1)`), `dlmf_5_12_10` (`ℜa > 0`, `b ∉ −ℕ`), `dlmf_5_12_10_gamma` (`Γ(a)/(Γ(1 − b)Γ(a + b))`, all `b`): exact for `ℜb > 0` via `arc0_eq` (`loop10_eq_of_re_pos`), then entire in `b` (`differentiable_loop10`) | `sin_mul_Gamma` |
| 5.12.11 | `loop11` (Figure 5.12.2, `δ ∈ (0, 1)`), `dlmf_5_12_11` (`ℜb > 0`, `a ∉ ℤ`), `dlmf_5_12_11_gamma` (`2πie^{iπa}Γ(b)/(Γ(1 − a)Γ(a + b))`, all `a`): exact for `ℜa > 0` via `arc0_eq` and 5.12.3, then entire in `a` | `Complex.Gamma_mul_Gamma_one_sub` |
| 5.12.12 | `pochhammer` (Figure 5.12.3 collapsed, phases `e^{2πi(a−1)}`, `e^{2πi(b−1)}`), `dlmf_5_12_12` (`a, b ∉ −ℕ`), `dlmf_5_12_12_gamma` (`−4π²e^{πi(a+b)}/(Γ(1 − a)Γ(1 − b)Γ(a + b))`, all `a, b`): clockwise circles `= −A⁻¹`, `−B⁻¹` times counterclockwise (`pochC0m_eq`, `pochC1m_eq`), `arc0_eq` for `ℜa, ℜb > 0`, then entire in `a` and in `b` separately (`differentiable_pochhammer`) | |

### §5.13 Integrals (`Section13.lean`, `Section13Barnes.lean`, `Section13Bounds.lean`, `Section13Ramanujan.lean`) — 5.13.1–5.13.4 DONE 2026-11-12; 5.13.5 DEFERRED to Chapter 16

Reusable tools: vertical-line decay `|Γ(w + it)| ≤ C_ε e^{−(π/2−ε)|t|}` for `ℜw > 0` (`exists_bound_Gamma_line`, from 5.6.9); the Mellin pair `𝓜[Γ(a + b)xᵃ(1 + x)^{−a−b}](s) = Γ(s + a)Γ(b − s)` (`mellin_mellinPair`, from 5.12.3); `integrable_exp_neg_mul_abs`; Gamma-ratio bounds `|Γ(v)/Γ(v + γ)| ≤ |Γ(γ)⁻¹|Γ(ℜγ)(ℜv/2)^{−ℜγ}` (`norm_gamma_ratio_le'`, Laplace form of the beta integral), uniform version with shift (`norm_gamma_ratio_le_uniform`, `Gamma_add_nat_eq_prod`), reflection `1/Γ(z) = Γ(1 − z) sin(πz)/π` (`inv_Gamma_eq_reflect`), and the uniform bound `|1/(Γ(a + t)Γ(c − t))| ≤ M(1 + |t|)^{1−ℜ(a₀+c)+ρ}` on `|a − a₀| ≤ ρ`, `t ∈ ℝ` (`exists_bound_invGammaPair`).

| Equation | Lean | Main tools |
|---|---|---|
| 5.13.1 | `dlmf_5_13_1` (`−ℜa < c < ℜb`, `\|ph z\| < π`; path `s = c + it`, `ds = i dt`): Mellin inversion 1.14.35 (`dlmf_1_14_35`) for `z > 0` (`dlmf_5_13_1_pos`), then holomorphy in `z` on the slit plane (`differentiableOn_mb`, uniform `\|ph z\| ≤ π − η` on compact balls) and the identity theorem | `differentiableOn_integral_of_holo`, `eqOn_of_eq_on_pos_reals` |
| 5.13.2 | `dlmf_5_13_2` (`a > 0`, `0 < b < π`): 5.13.1 with `c = 0`, `b = a`, `z = e^{i(π−2b)}`; `Γ(a − it) = conj Γ(a + it)`, `1 + e^{iθ} = 2cos(θ/2)e^{iθ/2}`, reflection `t ↦ −t` | `Complex.Gamma_conj` |
| 5.13.3 (Barnes) | `dlmf_5_13_3` (`ℜa, ℜb, ℜc, ℜd > 0`): Mellin–Parseval 1.14.36 (`dlmf_1_14_36`) with the pairs for `(c − 1, a + 1)` at `1 − it` and `(b, d)` at `it`, then 5.12.3 | |
| 5.13.4 (Ramanujan) | `dlmf_5_13_4` (`ℜ(a + b + c + d) > 3`): `1/(Γ(a + t)Γ(c − t)) = 2^{α}/(2πΓ(α)) 𝓕[cos^{α−1}φ e^{i(c−a)φ}](t/π)` (5.12.5, `invGammaPair_eq_fourier`); for `ℜ(a + c) > 2`, `ℜ(b + d) > 1` Fubini + Fourier inversion + 5.12.5 (`ramanujan_of_re`); holomorphy in `a` from the uniform bound (`differentiableOn_ramanujan`) and exchange of the pairs `(a, c) ↔ (b, d)` | `MeasureTheory.Integrable.fourierInv_fourier_eq`, `integral_integral_swap` |
| 5.13.5 (de Branges–Wilson) | DEFERRED to Chapter 16 (user decision 2026-11-12). Route: Wilson, SIAM J. Math. Anal. 11 (1980) §2, eq. (2.3) (`~/azurite-sources/wilson-some-hypergeometric-orthogonal-polynomials.pdf`): bound the integrand by `\|z\|^{2(a+b+c+d)−3}e^{−2π\|ℑz\|}` off neighbourhoods of the poles (reflection + Stirling, uniform in the parameters), close the contour to the right with rectangles for `ℜ(a+b+c+d) < 1`, sum the four residue families `a+k, b+k, c+k, d+k` with the well-poised ₅F₄ sum, use the trigonometric identity `S_a + S_b + S_c + S_d = 2` (not proved in the paper), and remove the condition by analytic continuation. The ₅F₄ sum is Bailey, *Generalized Hypergeometric Series*, §4.4(1) (`~/azurite-sources/bailey-generalized-hypergeometric-series.pdf`), the `m → ∞` limit of Dougall's terminating ₇F₆ sum (§4.3; elementary proof by induction and polynomial interpolation in §5.1; limit not written out there). Do Dougall and the ₅F₄ sum in Chapter 16 (§16.4) on DLMF's ₚFₖ definitions, then 5.13.5. Also needed: a residue theorem for rectangles. The Barnes-lemma reduction of 5.13.5 to the three-parameter integral `(4π)⁻¹∫Γ(a ± it)Γ(b ± it)Γ(c ± it)/Γ(±2it) dt = Γ(a+b)Γ(a+c)Γ(b+c)` does not help on its own (the analogous two-parameter step diverges). | |
| Compendia (Apelblat, Erdélyi et al., …) | references only | |

### §5.14 Multidimensional Integrals (`Section14.lean`) — COMPLETE 2026-11-12 (5.14.1–5.14.7, full DLMF ranges)

`Vₙ` is `simplexDLMF n` (a subset of `Fin n → ℝ` with the product Lebesgue measure).

| Equation | Lean | Main tools |
|---|---|---|
| 5.14.1 | `dlmf_5_14_1` (`ℜzₖ > 0`) | `dirichlet_integral` with `w = 1` |
| 5.14.2 | `dlmf_5_14_2` (`ℜzₖ > 0`, `z (Fin.last n) = z_{n+1}`); `dirichlet_integral` (integrability + value, induction on `n`: peel `t₀ = x` via `volume_preserving_piFinSuccAbove`, rescale by `1 − x` via `Measure.integral_comp_smul` (`dirichletG_cons_smul`), Fubini `integral_prod`, then 5.12.1) | `integrable_prod_iff` |
| 5.14.3 | `vandermondeDelta` (definition) | |
| 5.14.4 (Selberg–Aomoto) | DONE 2026-11-12 for `ℜa, ℜb, ℜc > 0`, `0 ≤ m ≤ n` (`dlmf_5_14_4`, `Section14Aomoto.lean`) via Anderson's proof (Forrester–Warnaar §2, `~/azurite-sources/forrester-warnaar-the-importance-of-the-selberg-integral.tex`) + Aomoto's integration by parts. `Section14Dixon.lean`: Dixon–Anderson integral `dixon_anderson`. `Section14Anderson.lean`: `anderson_recursion`, `ordered_selberg`. `Section14Selberg.lean`: cube = `n!` × ordered region, `dlmf_5_14_4_selberg` (m = 0). `Section14Aomoto.lean`: `(a+(N−k)c)A_{k−1} = (a+b+(2N−k−1)c)A_k` (`aomoto_recursion`) by FTC in `t₁` off the points `t₁ = tⱼ` (`integral_eq_of_hasDerivAt_off_countable_of_le`), Fubini, symmetrization under `t₁ ↔ tⱼ`; for `ℜc ≥ 1/2` all integrands are dominated by the Jacobi weight, then continuation in `c` (`differentiableOn_aomotoA`). FULL RANGE DONE 2026-11-12: `dlmf_5_14_4_full` (`Section14Range.lean`) for `ℜc > −min(1/n, ℜa/(n−1), ℜb/(n−1))` (stated division-free: `nℜc > −1`, `(n−1)ℜc > −ℜa`, `(n−1)ℜc > −ℜb`). Convergence (no source found; own argument): Landau's theorem for Laplace transforms of positive measures — with real `a, b` and `L = 2 ln|Δ| ≤ 0`, `F(c) = ∫ e^{cL} w` agrees near `c = 1` with the closed form, holomorphic on the range (Gamma poles all real ≤ the bound, reciprocal Gammas entire), so its Taylor series at 1 converges on the disc reaching the bound; at real `c < 1` its terms `(1−c)ᵏ/k! ∫(−L)ᵏe^{L}w` are nonnegative and Tonelli sums them back to `∫ e^{cL} w` (`integrable_exp_of_taylor`). Then holomorphy of both sides on the (convex) range and continuation from `ℜc > 0` | |
| 5.14.5 (Laguerre limit) | DONE 2026-11-12 on DLMF's full range, with Aomoto's factor: `dlmf_5_14_5` (`Section14Laguerre.lean`; range division-free: `nℜc > −1`, `(n−1)ℜc > −ℜa`). Limit `b = N + 1 → ∞` of `dlmf_5_14_4_full` after `t = s/N` (`integral_box_eq`); for real parameters the approximants are nonnegative, so **Fatou** gives convergence on the full range (`integrable_laguerre_real`); dominated convergence with `(1 − s/N)^N ≤ e^{−s}`; Gamma ratios via 5.11.12 (`tendsto_Gamma_ratio_nat`) | `Real.one_sub_div_pow_le_exp_neg`, `lintegral_liminf_le` |
| 5.14.6 (Mehta) | DONE 2026-11-12 on DLMF's full range `ℜc > −1/n`: `dlmf_5_14_6` (`Section14Mehta.lean`). Limit `a = b = L + 1 → ∞` of 5.14.4 after `t = ½ + s/(2√(2L))` (`t(1−t) = (1 − s²/2L)/4`); Fatou + dominated convergence as for 5.14.5 (`(1 − s²/2L)^L ≤ e^{−s²/2}`); constants by Legendre duplication (exact factorization `mehtaT`) + 5.11.12 | `Complex.Gamma_mul_Gamma_add_half` |
| 5.14.7 (Dyson) | DONE 2026-11-12 on DLMF's full range `ℜb > −1/n`: `dlmf_5_14_7` (`Section14Dyson.lean`). Integer `b`: Good's proof (J. Math. Phys. 11, 1970) of Dyson's constant-term identity, carried out directly on torus integrals (`good_identity`, `Section14Good.lean`); **Carlson's theorem** proven (`carlson`, `Section14Carlson.lean`, via `f/sin(πz)` and Mathlib's Phragmén–Lindelöf) applied to `b ↦ D(b+1) − R(b+1)` (growth: `|D(b)| ≤ (2π)ⁿ4^{Pℜb}`; Stirling bounds `dlmf_5_6_9` + `norm_inv_Gamma_le`, the `e^{∓nπ|ℑb|/2}` cancel, type ½ on `ℜb = 1`); convergence for `ℜb > −1/n` by Landau (`integrable_exp_of_taylor`), continuation | `PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay`, `Lagrange.sum_basis` |

### §5.15 Polygamma Functions (`Section15.lean`, `Section15Asymp.lean`) — COMPLETE 2026-11-12

`ψ⁽ⁿ⁾` is DLMF's `dⁿψ/dzⁿ`: `polygamma n = iteratedDeriv n digamma`. Basic result `hasSum_polygamma`: `ψ⁽ⁿ⁾(z) = (−1)ⁿ⁺¹ n! ∑_{k≥0} (k + z)^{−n−1}` (`n ≥ 1`, `z ∉ {0, −1, …}`) by termwise differentiation of 5.7.6 (`hasSum_deriv_of_summable_norm` on balls, induction on `n`). Conditions: DLMF's `n, m = 1, 2, …`; 5.15.5–5.15.6 need `z` off the poles (junk values otherwise).

| Equation | Lean | Main tools |
|---|---|---|
| 5.15.1 | `dlmf_5_15_1` (`z ∉ gammaPoles`; `polygamma_one_eq_deriv`) | `hasSum_deriv_of_summable_norm` |
| 5.15.2 | `dlmf_5_15_2` | `zeta_eq_tsum_one_div_nat_add_one_cpow` |
| 5.15.3 | `dlmf_5_15_3` (`hasSum_odd_inv_pow_zeta`: `∑ (2k+1)^{−s} = (1 − 2^{−s})ζ(s)`) | `HasSum.even_add_odd` |
| 5.15.4 | `dlmf_5_15_4` (induction from `ψ′(½) = π²/2` by 5.15.5) | `riemannZeta_two` |
| 5.15.5 | `dlmf_5_15_5` (shift of the series) | `hasSum_nat_add_iff'` |
| 5.15.6 | `dlmf_5_15_6` (`z ∉ ℤ`; `n` derivatives of the reflection formula on the open set `sin πz ≠ 0`) | `digamma_one_sub`, `iteratedDeriv_comp_const_sub`, `Set.EqOn.iteratedDeriv_of_isOpen` |
| 5.15.7 | `dlmf_5_15_7` (`mz ∉ gammaPoles`; `n` derivatives of 5.5.9 via the local chain rule `iteratedDeriv_comp_mul_eqOn`, `iteratedDeriv_finsetSum`) | `dlmf_5_5_9` |
| 5.15.8 | `dlmf_5_15_8` (`n = 1` of 5.15.9; `polygammaCoeff_one_one`, `_two`, `_odd`, `_even`) | |
| 5.15.9 | `dlmf_5_15_9` (`|ph z| ≤ π − δ`; coefficients `polygammaCoeff`, identified by `polygammaCoeff_self`, `polygammaCoeff_succ`, `polygammaCoeff_even`, `polygammaCoeff_odd`, `polygammaCoeff_lt`): `n` derivatives of `ψ = ln z + ∑ dₛz^{−s} + Lₘ` on the slit plane (`polygamma_eq_expansion`), remainder `dⁿLₘ = (−1)ⁿ(m+3)⋯(m+n+2)∫B̃_{m+2}/(z+t)^{m+n+3}` (`iteratedDeriv_polyRem`) | `iter_deriv_zpow`, `integrableOn_div_add_pow` |
| "Continued fractions for ψ′, ψ″ (Cuyt et al.)" | reference only | |

### §5.16 Sums (`Section16.lean`) — COMPLETE 2026-11-12

| Equation | Lean | Main tools |
|---|---|---|
| 5.16.1 | `dlmf_5_16_1`: limit of the partial sums `altTrigammaSum N = ∑_{k=1}^{N} (−1)ᵏψ′(k)` (the series is only conditionally convergent: `not_summable_dlmf_5_16_1`, from `ψ′(k) ≥ 1/k`); pairs `ψ′(2m+2) − ψ′(2m+1) = −1/(2m+1)²` (5.15.5), `∑ 1/(2m+1)² = (3/4)ζ(2)`, `ψ′(N) → 0` | `hasSum_odd_inv_pow_zeta`, `riemannZeta_two`, `Nat.tendsto_div_const_atTop` |
| 5.16.2 | `dlmf_5_16_2` (index shifted to `k ≥ 0`; second equality from 5.15.2): `T = ∑_{k,m} 1/((k+1)(k+m+2)²)`; `∑ 1/((k+1)(m+1)(k+m+2)) = 2T` by symmetry and `= ∑ H_k/(k+1)² + ζ(3)` by telescoping, `∑ H_k/(k+1)² = T` by regrouping along antidiagonals | `summable_prod_of_nonneg`, `HasSum.prod_fiberwise`, `HasSum.sigma`, `Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd` |
| References (Jordan, Hansen, Andrews et al., Terras) | reference only | |

### §5.17 Barnes' G-Function (`Section17.lean`, `Section17Log.lean`, `Section17Asymp.lean`, `Section17Zeta.lean`, `Section17Numerics.lean`) — COMPLETE (the decimals of 5.17.6 backfilled 2026-11-20)

`G` is defined by DLMF's product 5.17.3 (`barnesG`, `barnesPre`, `barnesFactor`); `Ln G(z + 1)` on `ℂ ∖ (−∞, −1]` is the factorwise logarithm of the product (`barnesLog`, real on `(−1, ∞)`), `Ln Γ` on the slit plane is `(w − ½) ln w − w + ½ ln(2π) + J(w)` (`lnGamma`, §5.11 Binet `J`). Glaisher's `C` is DLMF's limit (`glaisherSeq`, `glaisherC`), `A = e^C` (`glaisherA`). Conditions: 5.17.1 for `z ≠ 0, −1, …` (Mathlib's junk `Γ(−n) = 0`; at `z = 0` the formula fails with junk values); 5.17.4 for `z ∉ (−∞, −1]`, integral along `[0, z]` (`segInt`).

| Equation | Lean | Main tools |
|---|---|---|
| 5.17.1 | `dlmf_5_17_1` (partial products `barnes_partial_rec`, Euler's limit `GammaSeq_tendsto_Gamma`, `tendsto_harmonicC_sub_log`, Stirling `tendsto_stirlingRecip`) | `Stirling.tendsto_stirlingSeq_sqrt_pi`, `Complex.tendsto_one_add_div_pow_exp` |
| 5.17.2 | `dlmf_5_17_2` | `Complex.Gamma_nat_eq_factorial` |
| 5.17.3 | `dlmf_5_17_3` (definition; unconditional convergence `multipliable_barnesFactor`, `|ℓₖ| ≤ ⅔|z|³/k²` `norm_barnesLogTerm_le`) | `Complex.norm_log_sub_logTaylor_le`, `Complex.multipliable_one_add_of_summable` |
| 5.17.4 | `dlmf_5_17_4` (`(Ln G)′ = ½ ln 2π − z − ½ + zψ(z + 1)` `hasDerivAt_barnesLog` by termwise differentiation + 5.7.6; `(Ln Γ)′ = ψ`; segment FTC `segInt_eq_sub`) | `hasDerivAt_tsum_of_isPreconnected`, `HasSum.cexp` |
| 5.17.5 | `dlmf_5_17_5` (`R = Ln G − ¼z² − z Ln Γ(z+1) + (½z(z+1) + 1/12) ln z`, `R′ = ½K₂`, `R + Q/6` constant with `Q = ∫B̃₃/(z+t)²`, `R(n) = −Cₙ`; repeated IBP `bernInt_rec`; coefficients `glaisherCoeff_zero/_even/_odd`) | `stirlingJ_eq_K2`, `stirlingK_rec`, `IsOpen.is_const_of_deriv_eq_zero` |
| 5.17.6 | `dlmf_5_17_6` (`ln A = C`); decimals `1.28242 71291 00622 63687…`: `dlmf_5_17_6_numerics` (`1.28242712910062263687 < A < 1.28242712910062263688`, `Section17Numerics.lean`, 2026-11-20) — from the enclosure of AzBigExpFloat's Glaisher–Kinkelin constant (`glaisherKinkelinCore 72`, `decide +kernel`, about a minute) and `glaisherKinkelinCore_spec`; the expansion behind it is `abs_glaisherC_sub_le` (`Theory/Transcendental/GlaisherKinkelin.lean`). Also `glaisherA_eq_exp_zeta`: `A = exp (1/12 − ζ′(−1))` | |
| 5.17.7 | `dlmf_5_17_7`: limit `tendsto_glaisherSeq` (existence from 5.17.5's argument); `C = 1/12 − ζ′(−1)` (`deriv_zeta_neg_one`: Euler–Maclaurin form `zetaEM n` of `ζ` on `ℜs > −3`, `zeta_em_real` from `em_tail`, holomorphy `hasDerivAt_emInt`, identity theorem `zeta_eqOn_zetaEM`, derivative at `−1` `hasDerivAt_zetaEM_neg_one`); `ζ′(2)` form `zeta_deriv_neg_one_eq` (functional equation differentiated at `s = 2`) | `riemannZeta_one_sub`, `differentiableAt_riemannZeta`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `Complex.digamma_nat_add_one` |
| Notes (Nemes error bounds, references) | reference only | |


### §5.18 `q`-Gamma and Beta Functions (`Section18.lean`, `Section18Gamma.lean`, `Section18Limit.lean`, `Section18Beta.lean`) — COMPLETE 2026-11-13

`a`, `q` complex. `qFactorial` is DLMF's defining product `1 (1 + q) ⋯ (1 + q + ⋯ + q^{n−1})`; 5.18.2's `(1 − q)^{−n}` form needs `q ≠ 1` (at `q = 1` the product is `n!`, `qFactorial_one`). 5.18.3 for `|q| < 1`.

Computation (2026-11-23): `Γ_q(x)` for real `x` and every base `q > 0` is in AzBigExpFloat (`AzBigExpFloat/QGamma.lean`, four float/rational variants; real function `qGammaReal` with `qGamma_ofReal_eq` in `Theory/Transcendental/QGamma.lean`); `ln |Γ_q(x)|` with the sign and `ln Γ_q(x)` in `AzBigExpFloat/LnQGamma.lean`; see `docs/azfloat_plan.md`.

| Equation | Lean | Main tools |
|---|---|---|
| 5.18.1 | `qPochhammer` (definition), `dlmf_5_18_1`, `qPochhammer_zero`, `qPochhammer_succ` | |
| 5.18.2 | `qFactorial` (definition), `dlmf_5_18_2` (`q ≠ 1`), `qFactorial_one`, `qFactorial_succ` | `geom_sum_eq`, `Finset.prod_div_distrib` |
| 5.18.3 | `qPochhammerInf` (definition), `dlmf_5_18_3` (`HasProd` + limit of `(a; q)ₙ`), `multipliable_qPochhammer`, `qPochhammerInf_ne_zero`, `qPochhammerInf_eq_zero_iff` | `Complex.multipliable_one_add_of_summable`, `Complex.cexp_tsum_eq_tprod`, `HasProd.tendsto_prod_nat` |
| 5.18.4 | `qGamma` (definition, `q` real, `z` complex; Lean's `x/0 = 0` at the poles `q^{z+k} = 1`), `dlmf_5_18_4`; real form `qGamma_ofReal` (`Γ_q(x) = exp(lnGammaQ q x)` for `x > 0`) | `Real.hasProd_of_hasSum_log`, `HasProd.map`, `Complex.ofReal_cpow` |
| 5.18.5 | `dlmf_5_18_5`, `qGamma_one` | |
| 5.18.6 | `dlmf_5_18_6` | `geom_sum_eq` |
| 5.18.7 | `dlmf_5_18_7` (`q^z ≠ 1`), `qPochhammerInf_cpow_succ`; iterated `qGamma_add_nat` (`Section18Limit.lean`) | `tprod_eq_zero_mul'` |
| "`ln Γ_q(x)` is convex for `x > 0`" | `dlmf_5_18_ii_convex`, `strictConvexOn_lnGammaQ` (termwise `x ↦ −ln(1 − e^{−c(x+k)})`, second derivative `(w/sinh w)²/t²` `qPhi_deriv2_eq`; `strictConvexOn_tsum`) | `strictConvexOn_of_deriv2_pos`, `hasSum_lt` |
| "the analog of the Bohr–Mollerup theorem holds" | `dlmf_5_18_ii_bohr_mollerup` (via the general convexity squeeze `eq_of_convexOn_of_add_one`: two convex functions with equal increments `λ(x)`, equal at `1`, `λ(n+1) − λ(n) → 0`) | `ConvexOn.secant_mono` |
| 5.18.8, 5.18.9 | `dlmf_5_18_8`, `dlmf_5_18_9` (order of `ℂ`, both sides real): `ln Γ_r − ln Γ_q` strictly convex (`strictConvexOn_lnGammaQ_sub`, `w/sinh w` decreasing `div_sinh_lt` via strict convexity of `sinh`) and zero at `1`, `2` (`strictConvexOn_one_two`) | `StrictConvexOn.secant_strict_mono`, `Complex.real_lt_real` |
| 5.18.10 | `dlmf_5_18_10` (all `z`; at `z = −n` both sides `0`): `q = e^{−h}`, `Γ_q(z) = exp ∑ L_k(h)` (`qGamma_exp_neg_eq`), `|L_k(h)| ≤ K/(k+1)²` uniformly (`norm_qLogTerm_le`, from `Ln(1 − w) = −∑ wᵐ/m` and `y²e^{−y} ≤ (1 − e^{−y})²`), `L_k(h) → ℓ_k` (`tendsto_qLogTerm`), `exp ∑ ℓ_k = Γ(z)` (`cexp_tsum_gammaLogTerm`, Euler's limit); Tannery for `ℜz ≥ 1` (`tendsto_qGamma_of_one_le_re`), then 5.18.7 and `(1 − q^w)/(1 − q) → w` | `tendsto_tsum_of_dominated_convergence`, `Complex.hasSum_taylorSeries_neg_log`, `Complex.GammaSeq_tendsto_Gamma`, `hasSum_coe_mul_geometric_of_norm_lt_one` |
| 5.18.11 | `qBeta` (definition), `dlmf_5_18_11`; computed for real arguments and every base `q > 0` in `AzBigExpFloat/QBeta.lean` (six float/rational variants, 2026-11-23), with `ln \|B_q\|` and `ln B_q` in `AzBigExpFloat/LnQBeta.lean`.  With this the functions of Chapter 5 are all computed in AzBigExpFloat; the decimals of §5.4 and Figure 5.3.1 were done 2026-12-16 (`Section4Values`, `Section4Table*`) | |
| 5.18.12 | `dlmf_5_18_12` (`0 < q < 1`, `ℜa, ℜb > 0`), with Jackson's `q`-integral `jacksonIntegral q c f = c(1 − q) ∑ f(cqⁿ) qⁿ` and integrand `qBetaIntegrand`; convergence `hasSum_dlmf_5_18_12`. Proof: `(tq; q)_∞` split at `t = qⁿ` (`qPochhammerInf_eq_mul`), then the `q`-binomial theorem `hasSum_qBinomial` (`∑ (α; q)ₙ/(q; q)ₙ xⁿ = (αx; q)_∞/(x; q)_∞`, `|x| < 1`, real `0 < q < 1`; functional equation `qBinom_functional`, iteration `qBinom_iterate`, `S(qᴺx) → 1`, uniform coefficient bound `exists_norm_qBinomCoeff_le`) | `Multipliable.prod_mul_tprod_nat_mul'`, `Antitone.le_of_tendsto`, `Complex.norm_cpow_eq_rpow_re_of_pos` |

### §5.19 Methods of Computation (`Section19.lean`, `Section19Sphere.lean`) — COMPLETE 2026-11-13

| Equation | Lean | Main tools |
|---|---|---|
| 5.19.1 | `summandA` (definition of `aₖ`; `S` is its sum, `hasSum_summandA`) | |
| 5.19.2 | `dlmf_5_19_2` | `field_simp` |
| 5.19.3 | `dlmf_5_19_3` (`∑ aₖ = ψ(½) − 2ψ(⅔) − γ = 3 ln 3 − 2 ln 2 − ⅓π√3`), real form `hasSum_summandA`; `ψ(⅔) = −γ − (3/2) ln 3 + π√3/6` (`digamma_two_thirds`, from 5.4.19 with `p = 2`, `q = 3`) | `dlmf_5_7_6`, `dlmf_5_4_13`, `dlmf_5_4_19` |
| §5.19(ii) Mellin–Barnes integrals | descriptive, no equations (reference to §2.5; Paris–Kaminski) — nothing to formalize | |
| 5.19.4 (volume) | `sphereVolume`, `dlmf_5_19_4_volume` (`n ≥ 1`, `r ≥ 0`; open and closed balls of `EuclideanSpace ℝ (Fin n)`) | `EuclideanSpace.volume_ball`, `EuclideanSpace.volume_closedBall` |
| 5.19.4 (surface area) | `sphereArea`, `dlmf_5_19_4_area` (`S = (n/r)V`), `hasDerivAt_sphereVolume` (`S = dV/dr`), `dlmf_5_19_4_toSphere` (`r = 1`: total mass of `Measure.toSphere`) | `Real.Gamma_add_one`, `Measure.toSphere_apply_univ` |

### §5.20 Physical Applications (`Section20.lean`) — COMPLETE 2026-11-13

Inverse temperature `β = 1/(kT)`; `ln 0 = 0` on the null coincidence set.

| Equation | Lean | Main tools |
|---|---|---|
| 5.20.1 | `coulombLineW` (definition) | |
| 5.20.2 | `coulombLineDensity` (definition, `C = 1/ψₙ(β)`), `dlmf_5_20_2` (nonnegative, total mass `1`, `β > 0`), `coulombLinePsi_pos` | |
| 5.20.3 | `coulombLinePsi` (definition), `dlmf_5_20_3` (`β > 0`): `x = t/√β` (`exp_coulombLineW_smul`, a.e. off `Δ = 0`), Mehta 5.14.6 with `c = β/2` (`integral_mehtaReal`) | `Measure.integral_comp_smul`, `dlmf_5_14_6`, `ae_vandermondeDelta_ne_zero`, `vandermondeDelta` / `pairCount` |
| 5.20.4 | `coulombCircleW` (definition) | |
| 5.20.5 | `coulombCirclePsi` (definition), `dlmf_5_20_5` (`β ≥ 0`): Dyson 5.14.7 with `b = β/2` (`exp_coulombCircleW`, a.e. off coincident angles) | `dlmf_5_14_7`, `ae_chordR_ne_zero` |

### §5.21 Methods of Computation — reference only (no numbered equations); noted 2026-11-13

DLMF content (paraphrased):
* `Γ(z)`, right half-plane: start from the asymptotic expansion 5.11.3 at large `ℜz` and recur
  backwards with `Γ(z) = Γ(z + 1)/z` (5.5.1); alternatively recur forwards from a value given by the
  Maclaurin series 5.7.3. Left half-plane: continue the backward recurrence, or use the reflection
  formula 5.5.3.
* The same scheme serves `ln Γ(z)`, `ψ(z)` and the polygammas (expansions 5.11.1, 5.11.2, 5.15.8;
  recurrences 5.5.2, 5.15.5; reflections 5.5.4, 5.15.6).
* Quadrature (§3.5) of Hankel's loop integral 5.9.2 along steepest-descent paths:
  Schmelzer & Trefethen (2007).
* References: van der Laan & Temme (1984, Ch. III; survey); Borwein & Zucker (1992; `Γ` at small
  rational arguments via complete elliptic integrals of the first kind, §19.2); Gabutti & Allasia
  (2008; `Γ_q`, `B_q`).

Formalized ingredients (for a future proven AzBigExpFloat `Γ` / `ln Γ` / `ψ`; see also
`docs/azfloat_plan.md` §4.5 and Ex. 4.21):
* Recurrence/reflection: `dlmf_5_5_1`, `dlmf_5_5_3`; real `ln Γ` shift `log_Gamma_add_nat` (§5.6).
* Exact Stirling remainder on the slit plane: `Gamma_eq_exp_stirlingJ` (`Γ = exp((z − ½) ln z − z
  + ½ ln 2π + J(z))`), `stirlingJ_eq_sum` (`J = ∑_{j≤m} B_{j+2}/((j + 2)(j + 1)z^{j+1}) −
  K_{m+2}(z)/(m + 2)`, `K_m = ∫₀^∞ B̃_m(t)/(z + t)^m dt`), `norm_stirlingK_le` (sector bound with an
  *existential* constant `C ≥ sup |B̃_m|`), `norm_stirlingJ_le` (explicit `1/(8 sin²(δ/2)|z|)`); on
  `(0, ∞)` `J = μ` (`stirlingJR_eq_stirlingMu`) with `0 < μ(x) < 1/(12x)` (`stirlingMu_bounds`).
  Error bounds for `Γ*`: 5.11.10–5.11.11 (`dlmf_5_11_10`, `dlmf_5_11_11`, Boyd/Nemes).
* Maclaurin series of `ln Γ(1 + z)`: `dlmf_5_7_3` (`|z| < 2`), real form `dlmf_5_7_3_real`.
* Hankel's loop integral: `dlmf_5_9_2` (§5.9(i)).
* `ψ` expansion with remainder: `dlmf_5_11_2`, polygammas `dlmf_5_15_8`, `dlmf_5_15_9`.

Error bounds (both options, 2026-11-13):
* (B) "remainder ≤ first neglected term, same sign" for real `x > 0`: already in §5.11(ii) —
  `dlmf_5_11_ii_real` (ln Γ, 5.11.1), `dlmf_5_11_ii_psi_real` (ψ, 5.11.2); complex `z`:
  `sec^{2n}(½ ph z)` (resp. `sec^{2n+1}`) times the first neglected term, `dlmf_5_11_ii_complex`,
  `dlmf_5_11_ii_psi_complex` (`Section11Bounds.lean`). (The first version of this note missed
  these and listed (B) as a gap.)
* (A) explicit `sup |B̃_{2n}| ≤ |B_{2n}|` (`abs_periodicBernoulli_two_mul_le`), hence
  `|K_{2n}(z)| ≤ |B_{2n}|/(sin^{2n}(½δ)(2n − 1)|z|^{2n−1})` (`norm_stirlingK_two_mul_le`) and the
  remainder after the `B_{2n}` term `≤ |B_{2n}|/(2n(2n − 1) sin^{2n}(½δ)|z|^{2n−1})`
  (`norm_stirlingJ_sub_sum_le`) (`Section11StirlingK.lean`). Weaker than (B) by one term; kept for
  sector estimates.
Remaining for a certified AzBigExpFloat `Γ`: the algorithm itself (shift, Bernoulli numbers to `p`
bits via MCA §4.7.2, Horner in `1/x'²`, product, `exp`) and its rounding analysis.

## Chapter 6: Exponential, Logarithmic, Sine, and Cosine Integrals

### §6.2(i) Exponential and Logarithmic Integrals (`Azurite/Texts/DLMF/Chapter6/Section2.lean`) — COMPLETE 2026-11-14

Principal values: `E₁` is defined by its integral along the horizontal ray from `z` (a valid
path off the cut; junk value on the cut, where the principal value is two-valued); `Ein` by
the segment integral from `0`; `Ei` as a Cauchy principal value; `li` is §4.10's (= the principal value, `dlmf_4_10_7`) (`limUnder` over
`𝓝[>] 0`); `Ei(0)` is a junk value (undefined in the DLMF).

| Equation | Lean | Main tools |
|---|---|---|
| 6.2.1 | `expIntE₁` (definition), `dlmf_6_2_1` (any contour `c` from `z` to `∞` in `slitPlane`, `ℜc → ∞`, `\|ℑc\| ≤ C ℜc` eventually: `ContourConvergesAtTop`), `dlmf_6_2_1_cut` (boundary values `Ein(x) − ln\|x\| ∓ πi − γ` from above/below, `x < 0`), `dlmf_6_2_1_cut_ne` (two-valued); `expIntE₁_eq_expIntegralE₁` (§2.5's real `E₁`) | `contourIntegral_eq_sub_of_hasDerivAt` (own contour FTC), `tendsto_E1Ein_zero`, `norm_E1Ein_sub_re_le` (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`), `tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero`, `tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero` |
| 6.2.2 | `dlmf_6_2_2` (`z ≠ 0`, `\|ph z\| < π`) | `integral_const_mul` |
| 6.2.3 | `ein` (definition), `ein_eq` (= `BZ.Ein`, the power series of Ex. 4.16), `dlmf_6_2_3_entire`, `dlmf_6_2_3_contour` (any contour, integrand `BZ.EinDeriv`) | `BZ.hasDerivAt_Ein`, `Differentiable.contDiff` |
| 6.2.4 | `dlmf_6_2_4` (`z ∈ slitPlane`); real case `integral_exp_neg_div_Ioi` (`x > 0`) | `dlmf_5_9_18_3`, `BZ.EinR_eq_integral`, `BZ.hasDerivAt_E1Ein`, `intervalIntegral_tendsto_integral_Ioi` |
| 6.2.5 | `Ei` (definition), `HasPrincipalValueIic`, `HasPrincipalValueIoi`, `dlmf_6_2_5` (`x > 0`, both forms) | `integral_comp_neg_Iic`, `intervalIntegral.integral_comp_neg`, `BZ.hasDerivAt_EiEin` |
| 6.2.6 | `dlmf_6_2_6` (`x > 0`) | `integral_exp_neg_div_Ioi`, `expIntE₁_ofReal` |
| 6.2.7 | `dlmf_6_2_7` (`x > 0`, both signs) | `Ei_eq_EiEin`, `Ei_neg`, `ein_ofReal` |
| 6.2.8 | `dlmf_6_2_8` (`x > 1`: the principal value (DLMF 1.4.24 `HasPrincipalValue` at `1`) is `Ei(ln x)`, and equals §4.10's `li` by `dlmf_4_10_7`) | `hasDerivAt_EiEin_log`, `tendsto_log_one_sub_div_log_one_add` (`HasDerivAt.tendsto_slope_zero`), `tendsto_EiEin_atBot` |
| prose | "`Ein` is entire": `dlmf_6_2_3_entire`; "`Ei(x)` undefined at `0` or non-real `x`": `Ei : ℝ → ℝ`, junk at `0`; `E_p(z)` deferred to Chapter 8 | |

### §6.2(ii) Sine and Cosine Integrals (`Azurite/Texts/DLMF/Chapter6/Section2Sine.lean`) — COMPLETE 2026-11-14

`Si`, `Cin`, `Shi` and the integral in 6.2.16 are segment integrals from `0`; `si`, `Ci` are
improper integrals (`limUnder atTop` of `∫_0^R`) along the horizontal ray from `z` (`Ci` the
principal value, off the cut).  Closed forms in `Ein` give entireness, parity and path
independence; 6.2.14 follows from 6.2.4 at `±ix` and `|E₁(±ix)| ≤ 1/x` (no Dirichlet integral).

| Equation | Lean | Main tools |
|---|---|---|
| 6.2.9 | `Si` (definition), `Si_eq` (= `(Ein(iz) − Ein(−iz))/(2i)`), `dlmf_6_2_9_entire`, `dlmf_6_2_9_odd`, `dlmf_6_2_9_contour` (entire integrand `sincC`) | `segment_eq_sub`, `contourIntegral_eq_sub_of_hasDerivAt` |
| 6.2.10 | `si` (definition), `dlmf_6_2_10` (all `z`: the ray integral converges to `π/2 − Si z`, `si = Si − π/2`), `dlmf_6_2_10_contour` (contours with `ℜ → ∞`, `ℑ` bounded) | `integral_shift_eq_sub`, `tendsto_of_vertical` (mean value bound on a strip), `tendsto_SiF_atTop` |
| 6.2.11 | `Ci` (definition), `dlmf_6_2_11` (contours in `slitPlane`, `ℜ → ∞`, `ℑ` bounded), `dlmf_6_2_11_cut` (boundary values `−Cin x + ln\|x\| ± πi + γ`) | `hasDerivAt_CiG`, `tendsto_CiG` |
| 6.2.12 | `Cin` (definition), `Cin_eq` (= `(Ein(iz) + Ein(−iz))/2`), `dlmf_6_2_12_entire`, `dlmf_6_2_12_even`, `dlmf_6_2_12_contour` | `segment_eq_sub` |
| 6.2.13 | `dlmf_6_2_13` (`z ∈ slitPlane`; also the ray limit) | `integral_cos_div_ray`, `tendsto_CiG` |
| 6.2.14 | `dlmf_6_2_14` | `ein_I_mul` (6.2.4 at `±ix`, `log_I`, `log_neg_I`), `norm_expIntE₁_le`, `tendsto_expIntE₁_I_mul` |
| 6.2.15 | `Shi` (definition), `Shi_eq` (= `(Ein(z) − Ein(−z))/2`), `dlmf_6_2_15_entire`, `dlmf_6_2_15_contour` | `segment_eq_sub` |
| 6.2.16 | `Chi` (definition), `chiInt` (the integral; `= −(Ein(z) + Ein(−z))/2`), `dlmf_6_2_16_entire`, `dlmf_6_2_16_deriv` (`Chi′ = cosh z / z` off the cut) | `segment_eq_sub` |
| prose | "odd entire" (`Si`), "even entire" (`Cin`): the theorems above; "principal value; compare 6.2.1" (`Ci`): `dlmf_6_2_11_cut` | |

### §6.2(iii) Auxiliary Functions (`Azurite/Texts/DLMF/Chapter6/Section2Aux.lean`) — COMPLETE 2026-11-14

`f`, `g` are `auxF`, `auxG` (not only internal to §6.2: the DLMF uses them in §6.4, §6.5 and for
the large-argument expansions of §6.12(ii)).

| Equation | Lean | Main tools |
|---|---|---|
| 6.2.17 | `auxF` (definition) | |
| 6.2.18 | `auxG` (definition) | |
| 6.2.19 | `dlmf_6_2_19` (every `z`) | `dlmf_6_2_10`, `Complex.sin_sq_add_cos_sq` |
| 6.2.20 | `dlmf_6_2_20` (every `z`) | `Complex.sin_sq_add_cos_sq` |
| 6.2.21 | `dlmf_6_2_21` (`z ∈ slitPlane`) | `hasDerivAt_Ci` (`Ci′ = cos z / z`, from 6.2.13 on the open `slitPlane`), `hasDerivAt_si` (`si′ = sin z / z`) |

### §6.3 Graphics (`Azurite/Texts/DLMF/Chapter6/Section3.lean`) — DONE 2026-11-14

Figure content only (no numbered equations), as in §4.3 and §5.3.  No decimals are claimed by
the captions; the positive zero of `Ei` (the Ramanujan–Soldner constant `ln μ = 0.3725…`, §6.13)
is only located in `(0, 1)` here.

| Figure | Lean | Main tools |
|---|---|---|
| 6.3.1 (`E₁(x)`, `Ei(x)`, `0 < x ≤ 2`) | `dlmf_6_3_F1_real`, `dlmf_6_3_F1_E1_pos`, `dlmf_6_3_F1_E1_anti`, `dlmf_6_3_F1_E1_zero`, `dlmf_6_3_F1_E1_convex`, `dlmf_6_3_F1_Ei_mono`, `dlmf_6_3_F1_Ei_zero`, `dlmf_6_3_F1_Ei_top`, `dlmf_6_3_F1_Ei_zero_unique` (unique positive zero, in `(0, 1)`), `dlmf_6_3_F1_Ei_inflection` (concave on `(0, 1]`, convex on `[1, ∞)`), `dlmf_6_3_F1_cross` (unique crossing) | `strictAntiOn_of_deriv_neg`, `StrictMonoOn.strictConvexOn_of_deriv`, `StrictAntiOn.strictConcaveOn_of_deriv`, `intermediate_value_Ioo` |
| 6.3.2 (`Si(x)`, `Ci(x)`, `0 ≤ x ≤ 15`) | `dlmf_6_3_F2_Si_real`, `dlmf_6_3_F2_Ci_real`, `dlmf_6_3_F2_Si_mono`, `dlmf_6_3_F2_Si_extrema`, `dlmf_6_3_F2_Si_pos_max`, `dlmf_6_3_F2_Si_cross`, `dlmf_6_3_F2_Ci_zero`, `dlmf_6_3_F2_Ci_mono`, `dlmf_6_3_F2_Ci_extrema`, `dlmf_6_3_F2_Ci_zeros`; `alternating_bounds`, `SiR_step`, `CiR_step` | `HasDerivAt.real_of_complex`, `Real.sin_add_nat_mul_pi`, `Real.cos_add_nat_mul_pi`, `intervalIntegral.intervalIntegral_pos_of_pos_on`, `Monotone.ge_of_tendsto`, `dlmf_6_2_14` |
| 6.3.3 (`\|E₁(x + iy)\|`) | `dlmf_6_3_F3_conj` (symmetry `y ↦ −y`), `dlmf_6_3_F3_log` (`E₁ + ln z → −γ`), `dlmf_6_3_F3` (`\|E₁(z)\|/ln(1/\|z\|) → 1`, `\|E₁(z)\| → ∞`); the cut: `dlmf_6_2_1_cut` | `integral_conj`, `tendsto_norm_nhdsNE_zero`, `abs_arg_le_pi` |
| "For a graph of `li(x)` see Figure 6.16.2" | pointer only | |

### §6.4 Analytic Continuation (`Azurite/Texts/DLMF/Chapter6/Section4.lean`) — COMPLETE 2026-11-14

A point `z e^{iθ}` of the logarithm's Riemann surface is represented by a logarithm `w` of it
(`z = e^w`, rotation by `θ` adds `iθ`); the general values are entire functions of `w`, equal to
the principal values on the strip `−π < ℑw < π` (§4.3's `logStrip`) and unique with that property (identity theorem).

| Equation | Lean | Main tools |
|---|---|---|
| 6.4.1 | `E1Gen`, `E1MV`, `dlmf_6_4_1` (set of values = `E1Gen` over the logarithms; principal on the strip; unique entire continuation) | `eq_of_eq_on_strip` (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`), `Complex.log_exp` |
| "branch points at `z = 0` and `z = ∞`" | `dlmf_6_4_branchPoint_zero` (`IsBranchPoint`, §1.10(vi)), `dlmf_6_4_branchPoint_infty` (`IsBranchPointInfty`: a branch in `\|z\| > R` cut along `(−∞, 0]`, none in `\|z\| > R`) | `isBranch_sqrt_of_E1` (a branch of `E₁` gives `√z = exp((Ein z − E₁ − γ)/2)`), `not_isBranch_sqrt_punctured`, `z ↦ 1/z`, `exterior_slit_eq_image` |
| 6.4.2 | `dlmf_6_4_2`, `dlmf_6_4_2_principal` | `exp_int_mul_two_pi_mul_I` |
| 6.4.3 (`\|ph z\| ≤ π`) | `dlmf_6_4_3` (`z ≠ 0`, principal `ln`) | `exp_pi_mul_I`, `exp_neg_pi_mul_I` |
| "general values of the other functions … in a similar manner" | `CiGen`, `ChiGen`, `fGen`, `gGen`, `dlmf_6_4_general` | `eq_of_eq_on_strip` |
| 6.4.4 | `dlmf_6_4_4`, `dlmf_6_4_4_principal` | `dlmf_6_2_12_even` |
| 6.4.5 | `dlmf_6_4_5`, `dlmf_6_4_5_principal` | `chiInt_neg` |
| 6.4.6, 6.4.7 | `dlmf_6_4_6`, `dlmf_6_4_7`, `dlmf_6_4_6_7_principal` | `si_neg` (`si(−z) = −si z − π`), `Complex.exp_mul_I` |
| "principal values … real on the positive real axis and two-valued on the negative real axis" | `dlmf_6_4_principal_real` (`E₁`, `Ci`, `Chi`, `f`, `g`), `dlmf_6_4_principal_cut` (`Chi`, `f`, `g`; `E₁`, `Ci` in §6.2) | `tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero` |

### §6.5 Further Interrelations (`Azurite/Texts/DLMF/Chapter6/Section5.lean`) — COMPLETE 2026-11-14

| Equation | Lean | Main tools |
|---|---|---|
| 6.5.1 (`x > 0`) | `dlmf_6_5_1` (one-sided limits from the upper/lower half-planes) | `dlmf_6_2_1_cut`, `dlmf_6_2_7` |
| 6.5.2 | `dlmf_6_5_2` (any boundary values `Lp`, `Lm` give `Ei(x) = −(Lp + Lm)/2`) | `tendsto_add_mul_I_nhdsGT`, `tendsto_nhds_unique` |
| 6.5.3 (`x > 0`) | `dlmf_6_5_3`; `Shi_eq_neg_I_mul_Si` (all `z`) | `dlmf_6_2_4`, `Shi_eq`, `Si_eq` |
| 6.5.4 (`x > 0`) | `dlmf_6_5_4` | `dlmf_6_2_13`, `log_I_mul` |
| 6.5.5 (`\|ph z\| < π/2`) | `dlmf_6_5_5` (`ℜz > 0`) | `log_I_mul` (`Complex.log_mul`, `abs_arg_lt_pi_div_two_iff`, `log_I`, `log_neg_I`) |
| 6.5.6 (`\|ph z\| < π/2`) | `dlmf_6_5_6` | `dlmf_6_2_13`, `Cin_eq` |
| 6.5.7 (`\|ph z\| < π/2`) | `dlmf_6_5_7` (both signs) | 6.5.5, 6.5.6, `exp_neg_I_mul`, `exp_I_mul` |

### §6.6 Power Series (`Azurite/Texts/DLMF/Chapter6/Section6.lean`) — COMPLETE 2026-11-14

Sums over `n ≥ 1` are written over `n ≥ 0` with `n + 1` for `n`.

| Equation | Lean | Main tools |
|---|---|---|
| 6.6.1 (`x > 0`) | `dlmf_6_6_1` (real `HasSum`) | `dlmf_6_6_4` at `−x`, `dlmf_6_2_7`, `Complex.hasSum_ofReal` |
| 6.6.2 | `dlmf_6_6_2` (`z ∈ slitPlane`) | `dlmf_6_2_4` |
| 6.6.3 | `dlmf_6_6_3` (`z ∈ slitPlane`; `HasSum` of `e^{−z} zⁿ ψ(n+1)/n!` to `E₁(z) + ln z`) | `Complex.digamma_nat_add_one`, `BZ.hasSum_exp_mul_Ein` (Ex. 4.19), `NormedSpace.expSeries_div_hasSum_exp` |
| 6.6.4 | `dlmf_6_6_4` (every `z`) | `BZ.summable_EinTerm`, `ein_eq` |
| 6.6.5 | `dlmf_6_6_5` (every `z`) | `Function.Injective.hasSum_iff` (even terms of `Ein(iz) − Ein(−iz)` survive), `Even.neg_pow`, `Odd.neg_pow` |
| 6.6.6 | `dlmf_6_6_6` (`z ∈ slitPlane`) | the odd terms of `Ein(iz) + Ein(−iz)`, `dlmf_6_2_13` |
| "converge for all finite values of `x` and `\|z\|`" | `dlmf_6_6_summable`; 6.6.4, 6.6.5 unconditional | |

2.5.48's deferred check "via the series 6.6.3 of `E₁`" (§2.5(iii)) is `dlmf_2_5_48_series`: `∑_{k≥0} (−ln ζ + ψ(k+1)) ζᵏ/k! = e^ζ E₁(ζ) = ℒh(ζ)`, `ζ > 0`.

### §6.7(i) Integral Representations: Exponential Integrals (`Azurite/Texts/DLMF/Chapter6/Section7.lean`) — COMPLETE 2026-11-14

Conditionally convergent integrals (the second of 6.7.1, and 6.7.4) are improper integrals
(limits of `∫_x^R`); the others are Lebesgue integrals.

| Equation | Lean | Main tools |
|---|---|---|
| 6.7.1 (`a, b > 0`) | `dlmf_6_7_1` (Lebesgue; improper along `ab − iat`) | `tendsto_integral_of_lineE1` (`integral_lineE1`: FTC with `hasDerivAt_expIntE₁`), `tendsto_expIntE₁_pos_line`, `tendsto_expIntE₁_vertical_line` (`norm_expIntE₁_le`) |
| 6.7.2 (`0 ≤ α < 1`, `x > 0`) | `dlmf_6_7_2` | FTC with `Ei((1 − t)x)`, `BZ.hasDerivAt_EiEin`, `Ei_eq_EiEin` |
| 6.7.3 (`a, x > 0`) | `dlmf_6_7_3` (Lebesgue, dominated by `t^{−2}`) | `tendsto_J` (`∫_x^∞ e^{it}/(t ± ia)`), `tendsto_integral_lin`, `sq_add_sq_eq` (partial fractions), `integrableOn_Ioi_rpow_of_lt` |
| 6.7.4 (`a, x > 0`) | `dlmf_6_7_4` (improper) | `tendsto_J` |
| 6.7.5 (`a > 0`, `x ∈ ℝ`) | `dlmf_6_7_5` | `tendsto_integral_exp_neg_div_add` (`∫_x^∞ e^{−t}/(t + c) = e^c E₁(x + c)`), `integral_complex_ofReal` |
| 6.7.6 (`a > 0`, `x ∈ ℝ`) | `dlmf_6_7_6` | as 6.7.5; `\|t\|/(a² + t²) ≤ 1/(2a)` |
| 6.7.7 (`a, b ∈ ℝ`) | `dlmf_6_7_7` | `ein_eq_integral_EinDeriv`, `ContinuousLinearMap.intervalIntegral_comp_comm` (`imCLM`), `EinDeriv_mul_eq` |
| 6.7.8 (`a, b ∈ ℝ`) | `dlmf_6_7_8` (`Ein(a)` as `(ein a).re`; real by `ein_ofReal`) | `reCLM` |
| "integrals of the type `∫ e^z R(z) dz` … in finite form" (Lebedev 1965) | Not formalized (pointer) | |

### §6.7(ii) Integral Representations: Sine and Cosine Integrals (`Azurite/Texts/DLMF/Chapter6/Section7Sine.lean`) — COMPLETE 2026-11-14

| Equation | Lean | Main tools |
|---|---|---|
| 6.7.9 (`z ∈ ℂ`) | `dlmf_6_7_9` | `integral_exp_arc` (`∫_0^{π/2} e^{−z e^{±it}} dt = π/2 ± i(Ein(±iz) − Ein(z))`, FTC with `t ↦ Ein(z e^{±it})`, `EinDeriv_mul_self`), `exp_arc_decomp`, `ein_I_mul_eq` (`Ein(±iz) = Cin z ± i Si z`) |
| 6.7.10 (`z ∈ ℂ`) | `dlmf_6_7_10` | as 6.7.9 (half difference) |
| 6.7.11 (`a, b ∈ ℝ`) | `dlmf_6_7_11` (`Cin(b)` as `(Cin b).re`; real by `Cin_ofReal`) | `ein_eq_integral_EinDeriv`, `Cin_eq_integral_cinC`, `reCLM` |

### §6.7(iii) Integral Representations: Auxiliary Functions (`Azurite/Texts/DLMF/Chapter6/Section7Aux.lean`) — DONE 2026-11-14 (6.7.15–6.7.16 DONE 2026-12-24)

Key identity: `g(z) ± i f(z) = e^{∓iz} E1Gen(ln z ∓ πi/2)` on the cut plane
(`auxG_add_I_mul_auxF`, 6.5.7 continued by the identity theorem `eqOn_slitPlane_of_re_pos`).

| Equation | Lean | Main tools |
|---|---|---|
| 6.7.12 (`\|ph z\| ≤ π`; path off the cut) | `dlmf_6_7_12` (`z ∈ slitPlane`; any contour off the cut with `ℑt → +∞`: `ContourConvergesAtTop` to `E1Gen(ln z − πi/2)`) | `hasDerivAt_E1Gen_log` (antiderivative of `e^{±it}/t`), `contourIntegral_eq_sub_of_hasDerivAt`, `tendsto_expIntE₁_zero` |
| 6.7.12 at `ph z = π` (`z = x < 0`) | `dlmf_6_7_12_cut`: along the vertical ray `x + is` the improper integral converges to `E1Gen(ln x − πi/2)` (Mathlib's `ln x = ln\|x\| + iπ` is the value from above), and `g(z) + i f(z)` tends to `e^{−ix}` times it as `z → x` from the upper half-plane. `ph z = −π`: `dlmf_6_7_12_cut_neg` (path: arc `\|x\| e^{i(s−π)}`, `0 ≤ s ≤ 3π/2`, then the vertical ray from `i\|x\|`, `tendsto_vertical_ray`; value `E1Gen(ln\|x\| − πi − πi/2) = E1Gen(ln x − πi/2) + 2πi` by 6.4.2; boundary value from below) | `continuousWithinAt_log_of_re_neg_of_im_zero`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `tendsto_E1Gen_log_upper` |
| 6.7.13 first (`\|ph z\| < π`) | `dlmf_6_7_13_first` (improper) | `tendsto_integral_exp_div_add` (`∫_0^∞ e^{∓it}/(t + z)`), `tendsto_E1Gen_log_horizontal`, `tendsto_integral_lin'` |
| 6.7.13 second (`ℜz ≥ 0`) | `dlmf_6_7_13_second` (Lebesgue; `z = 0` from `integral_Ioi_inv_one_add_sq`) | `tendsto_integral_laplace` (logarithm `ln z + ln(t ± i)`, `tendsto_integral_of_E1Gen_lift`), `pf_f` |
| 6.7.14 first (`\|ph z\| < π`) | `dlmf_6_7_14_first` (improper) | as 6.7.13 |
| 6.7.14 second (`ℜz ≥ 0`, `z ≠ 0`) | `dlmf_6_7_14_second` (improper; Lebesgue for `ℜz > 0`) | `pf_g` |
| 6.7.15, 6.7.16 (`\|ph z\| < π`) | `dlmf_6_7_15_16` (`Section7K.lean`, 2026-12-24) | 10.32.10 with Fubini for `z > 0`, 6.7.13–6.7.14; continuation (`differentiableOn_auxK`, `\|K₀(w)\| ≤ K₀(ℜw)`) |

### §6.7(iv) Compendia — references only (no equations); noted 2026-11-14

### §6.8 Inequalities (`Azurite/Texts/DLMF/Chapter6/Section8.lean`) — COMPLETE 2026-11-14

`x > 0`; `E₁(x)` is the real `expIntE₁R x` (`= expIntE₁ x`, `dlmf_6_3_F1_real`).  One comparison
principle proves all six bounds: with `F = eˣE₁(x)`, `F′ = F − 1/x`, a bounded `φ` with defect
`φ′ − φ + 1/x > 0` (resp. `< 0`) is a strict lower (resp. upper) bound
(`lt_exp_mul_E1_of_defect_pos`, `exp_mul_E1_lt_of_defect_neg`: `E₁ − e^{−x}φ` is strictly
monotone with limit `0`).

| Equation | Lean | Defects / tools |
|---|---|---|
| 6.8.1 | `dlmf_6_8_1` | `(1/x + 1/(x+2))/2 − ½ ln(1 + 2/x) > 0` (`log_one_add_two_div_lt`: decreases to `0`); `1/(x+1) − ln(1 + 1/x) < 0` (`Real.log_lt_sub_one_of_pos`) |
| 6.8.2 | `dlmf_6_8_2` | `1/(x(x+1)²)`, `−2/(x(x+2))²` |
| 6.8.3 | `dlmf_6_8_3` | `4/(x(x²+4x+2)²)`, `−12/(x³+6x²+6x)²` |

### §6.9 Continued Fraction (`Azurite/Texts/DLMF/Chapter6/Section9.lean`) — COMPLETE 2026-11-14

Partial numerators `a₁ = e^{−z}`, `a_k = ⌊k/2⌋` (`e1CFa`), denominators `b₀ = 0`, `z` for odd `k`,
`1` for even `k ≥ 2` (`e1CFb`), in §1.12's conventions.

| Equation | Lean | Main tools |
|---|---|---|
| 6.9.1 (`\|ph z\| < π`) | `dlmf_6_9_1` (`CfNonzero` for all `n`, and `CfConverges` to `E₁(z)`) | `e1Weight` (`\|x\| e^{−x²}` as a §5.10 `SymWeight`), `e1Weight_mom_even` (`m_{2j} = j!`, `integral_rpow_mul_exp_neg_mul_rpow`, `integral_comp_abs`), `e1T_closed`/`e1Weight_P_lam` (`λ = 1, 1, 2, 2, …`), `e1Weight_G` (`G(i√z) = −i√z eᶻE₁(z)`, `integral_comp_rpow_Ioi`, 6.2.2), `e1CF_canonical` (contraction), `e1CF_nonzero` (value regions), `SymWeight.tendsto_qz_div_pz_of_not_summable`, `Real.summable_one_div_nat_rpow` |
| Lorentzen and Waadeland (1992, p. 577); Cuyt et al. (2008, pp. 287–290) | references | |

### §6.10(i) Inverse Factorial Series (`Azurite/Texts/DLMF/Chapter6/Section10Factorial.lean`) — COMPLETE 2026-11-14

| Equation | Lean | Main tools |
|---|---|---|
| 6.10.1 (`ℜz > 0`) | `dlmf_6_10_1` (partial sums `∑_{k<n} e^{−z} k! c_k/∏_{i≤k}(z+i)` tend to `E₁(z)`) | `e1c_eq_binGamma` (`c_k = ∫₀^∞ e^{−s}(−1)^k C(s,k) ds`, IBP), `hasSum_binq`, `abs_binq_partial_le` (uniform bound `2^{s+1} + 1`), `tendsto_e1Sc`, `betaJ_eq` (Beta integral), `exp_mul_E1_eq_integral`, dominated convergence |
| 6.10.2 | `dlmf_6_10_2` | unfolding the recursion |
| 6.10.3 | `e1c` (definition), `dlmf_6_10_3` | |
| Nielsen (1906a, p. 283) pointer (incomplete gamma, logarithmic integral; "Formula (3) is incorrect") | reference only | |

### §6.10(ii) Expansions in Series of Spherical Bessel Functions (`Azurite/Texts/DLMF/Chapter6/Section10Spherical.lean`) — COMPLETE 2026-12-25 (gate256)

`𝗃_n`, `𝗂⁽¹⁾_n` are those of §10.47(ii). Method: the derivatives of the partial sums telescope, by the recurrence relations in
`Chapter10/Section47Rec.lean`; `|𝗃_n(w)| ≤ |w|ⁿe^{|w|²/4}/n!` bounds the remainder.

| Equation | Lean | Notes |
|---|---|---|
| 6.10.4 | **`dlmf_6_10_4`** (every `z`) | `w = ½z`; partial-sum derivative `sin(2w)/w − 2w𝗃_N𝗃_{N+1}` |
| 6.10.5 | **`dlmf_6_10_5`** (every `z`) | two integrations: `(w²𝗃_n𝗃_{n+1})′ = w²(𝗃_n² − 𝗃_{n+1}²)` |
| 6.10.6 | **`dlmf_6_10_6`** (real `x ≠ 0`), `hasSum_neg_ein_neg` (`−Ein(−z)`, every `z`) | 6.10.4, 6.10.5 at `ix` |
| 6.10.7 | `sphCinA` (definition) | |
| 6.10.8 | **`dlmf_6_10_8`** (every `z`, with summability) | |

### §6.11 Relations to Other Functions (`Azurite/Texts/DLMF/Chapter6/Section11.lean`) — 6.11.1 DONE 2026-11-14

| Equation | Lean | Main tools |
|---|---|---|
| 8.2.2 (definition used) | `incGammaUpper` (principal value along the horizontal ray `z + s`, as `expIntE₁`) | |
| 6.11.1 | `dlmf_6_11_1` (all `z`) | `Complex.cpow_neg_one` |
| 6.11.2, 6.11.3 (`U(1, 1, ·)`) | DEFERRED (user decision 2026-11-14): needs Kummer's `U`, defined by 13.2.6 (unique solution of Kummer's equation with `U ~ z^{−a}`, `\|ph z\| ≤ 3π/2 − δ`). Plan: once `U` exists, 6.11.2 by uniqueness (`eᶻE₁` continued by `E1Gen` solves `zw″ + (1 − z)w′ − w = 0`), 6.11.3 from 6.11.2 and `auxG_add_I_mul_auxF` | |

### §6.12(i) Exponential and Logarithmic Integrals (`Azurite/Texts/DLMF/Chapter6/Section12.lean`) — COMPLETE 2026-11-14

`e1Asymp n z = e^{−z}/z ∑_{s<n} (−1)^s s!/z^s`, `e1Term n z` the `n`-th term, `eiAsymp n x = eˣ/x ∑_{s<n} s!/x^s`.  Bridge `genExpInt_one_eq_E1Gen` (§2.11(ii) `E_p` at `p = 1` = §6.4 `E1Gen`: equal derivatives `−exp(−eʷ)`, both → 0 as `w → +∞`).

| Equation | Lean | Main tools |
|---|---|---|
| 6.12.1 (`\|ph z\| ≤ 3π/2 − δ`, `\|z\| ≥ 1`) | `dlmf_6_12_1` (on the Riemann surface, `z = eʷ`), `dlmf_6_12_1_principal` | `dlmf_2_11_6` at `p = 1`, `ascPochhammer_eval_one` |
| remainder, `\|ph z\| ≤ π/2` | `dlmf_6_12_1_remainder_right` (`ℜz ≥ 0`: `≤ \|first neglected term\|`) | exact remainder `E1Gen_sub_e1Asymp` (`genExpInt_expansion`), `norm_eiP_succ_le_ray` (from `norm_eiP_le_ray`; horizontal ray) |
| remainder, `ph z = 0` | `dlmf_6_12_1_remainder_real` (real, sign `(−1)ⁿ`, `≤` first neglected term) | `eiP_eq_ray` with `e = 1`, `integral_complex_ofReal`, `setIntegral_pos_iff_support_of_nonneg_ae` |
| remainder, `½π ≤ \|ph z\| < π` | `dlmf_6_12_1_remainder_left` (all `ℑz ≠ 0`: `≤ csc\|ph z\| ·` first neglected term) | ray perpendicular to `z` (`e = ∓i`), `abs_im_eq_norm_mul_sin` |
| Olver (1997b, pp. 109–112); §§2.11(ii)–(iv) re-expansions, `p = 1` | references (§2.11 formalized there) | |
| 6.12.2 (`x → +∞`) | `dlmf_6_12_2` (`O(eˣ/x^{n+1})` for `x ≥ 1`) | `Ei_eq_E1Gen` (`Ei(x) = −E1Gen(ln x + πi) − πi`, from 6.2.7), `e1Asymp_neg`, `Real.pow_div_factorial_le_exp` |
| 6.12.2 remainder `≤ (1 + χ(n+1)) ×` next term (`χ` of 9.7.3; Olver 1997b, p. 227) | `dlmf_6_12_2_remainder` (all `x > 0`), `olverChi` (9.7.3). Proof after Olver (1997b), Ch. 6, Ex. 13.5 (on p. 227): one more partial integration, then `(n+1)! ∫ e^{−t}t^{−n−2} dt` from `x e^{πi}` (`Ei_sub_eiAsymp_eq`) on the vertical ray from `−x` as the limit of tilted rays (`norm_eiP_upper_le_tilt`, `norm_eiP_upper_le`, dominated convergence in the tilt angle) | `integral_one_add_sq_rpow_eq_olverChi` (Olver's Lemma 13.1 on a half-line, from `dlmf_5_12_3` with `t = σ²`, `integral_comp_rpow_Ioi`), `eiP_eq_ray`, `tendsto_integral_filter_of_dominated_convergence` |
| `li(x)` expansion from 6.2.8 and 6.12.2 | `dlmf_6_12_li` (`O(x/(ln x)^{n+1})`, `x ≥ e`) | `dlmf_6_2_8` |

### §6.12(ii) Sine and Cosine Integrals (`Azurite/Texts/DLMF/Chapter6/Section12Sine.lean`) — COMPLETE 2026-11-14

The expansions of `Si`, `Ci` are 6.2.19, 6.2.20 (§6.2(iii)) with those of `f`, `g` below.  `fAsymp n z = (1/z) ∑_{m<n} (−1)^m (2m)!/z^{2m}`, `gAsymp n z = (1/z²) ∑_{m<n} (−1)^m (2m+1)!/z^{2m}`; the first neglected terms are `fAsymp (n+1) z − fAsymp n z` (`norm_fAsymp_succ_sub`) and likewise for `g`.

| Equation | Lean | Main tools |
|---|---|---|
| 6.12.3 (`\|ph z\| ≤ π − δ`) | `dlmf_6_12_3` (`O(\|z\|^{−2n−1})`, `\|z\| ≥ 1`) | `auxGF_asymp` (`dlmf_6_12_1` at `ln z ∓ πi/2`, `auxG_add_I_mul_auxF`, `cexp_mul_e1Asymp`), `e1AsympRot_even` (`term_even`, `term_odd`) |
| 6.12.4 (`\|ph z\| ≤ π − δ`) | `dlmf_6_12_4` (`O(\|z\|^{−2n−2})`) | `e1AsympRot_odd` (`2n+1` terms of `E₁`) |
| 6.12.5, 6.12.7 | `dlmf_6_12_7` (`ℜz > 0`) | `auxF_sub_fAsymp_ray` with `ω = 1`, `laplace_ray_expansion` (`geom_inv_sq_add_one`, `integral_cexp_mul_pow` from `integral_cpow_mul_cexp_neg_complex`) |
| 6.12.6, 6.12.8 | `dlmf_6_12_8` (`ℜz > 0`) | `auxG_sub_gAsymp_ray` |
| remainders, `\|ph z\| ≤ π/4` | `dlmf_6_12_remainder_right` (`≤` first neglected terms) | rotation to `t = ωτ`, `ω = z̄/\|z\|` (`rayDir`, `rayDir_props`): `tendsto_integral_laplace_ray` (the `E₁` lift `ln z + ln(ωτ ± i)`, `tendsto_integral_of_E1Gen_lift`), `tendsto_laplace_f_g_ray`, `auxF_auxG_ray`; `\|1 + τ²ω²\| ≥ 1` when `cos 2ph z ≥ 0` (`norm_ray_sq_add_one_ge`), `norm_laplace_ray_rem_le` |
| remainders, `ph z = 0` | `dlmf_6_12_remainder_real` (real, sign `(−1)ⁿ`, `≤` first neglected terms) | `laplace_rem_real_pos` |
| remainders, `π/4 ≤ \|ph z\| < π/2` | `dlmf_6_12_remainder_left` (`≤ csc(2\|ph z\|) ·` first neglected terms) | `\|1 + τ²ω²\| ≥ \|sin 2ph z\|`, `sin_two_mul_abs_eq` |
| other phases via 6.4.6, 6.4.7; exponentially-improved via 6.5.5, 6.5.6, §6.12(i) | pointers (those equations formalized in §6.4, §6.5) | |

### §6.13 Zeros (`Azurite/Texts/DLMF/Chapter6/Section13.lean`, `Section13Poly.lean`) — DONE 2026-11-14 (numerics and the remainder-sign property deferred)

| Item | Lean | Main tools |
|---|---|---|
| `Ei` has one real zero `x₀` | `dlmf_6_13_Ei_zero` (`∃!` among `x ≠ 0`, in `(0, 1)`), `dlmf_6_13_Ei_zero_unique`, `Ei_neg_lt` | §6.3 `dlmf_6_3_F1_Ei_zero_unique`, 6.2.6 |
| 6.13.1 `x₀ = 0.37250 74107 …` | DEFERRED (numerics; user decision 2026-11-14) | |
| `Ci`, `si` zeros `c_k`, `s_k`, ascending, `k = 0, 1, 2, …` | `ciZero`, `siZero`, `dlmf_6_13_Ci_zeros`, `dlmf_6_13_si_zeros` (strictly increasing, zeros, every positive zero is one of them) | §6.3 `dlmf_6_3_F2_Ci_zeros`, `dlmf_6_3_F2_Si_cross`, extrema |
| MacLeod (1996b) 30D values of `c₁`, `c₂` | DEFERRED (numerics) | |
| 6.13.2 | `dlmf_6_13_2` (`O(α^{−9})` for `k ≥ 32`), `zeroAsymp` | `CiR_eq_psi`, `siR_eq_psi` (one equation `f sin(x − α) = g cos(x − α)`), `zero_location` (zero in `(α, α + 4/α]`, Jordan's inequality), `zero_residual_bound` (`fR_gR_spec` = §6.12(ii) real remainders, `sin_taylor_le`/`cos_taylor_le` from `Complex.exp_bound`, `zero_poly_identity`, compactness bound on the cofactor `zeroPolyR`), `zero_asymp_core` (`Convex.mul_sub_le_image_sub_of_le_deriv`) |
| remainder of 6.13.2 after `n` terms `≤` the `(n+1)`th term, same sign (MacLeod 2002a, Nemes 2025); next three terms | PENDING: needs the source (Nemes 2025 / MacLeod 2002a) | |
| Riekstynš (1991, pp. 176–177) | reference | |

### §6.14(i) Laplace Transforms (`Azurite/Texts/DLMF/Chapter6/Section14.lean`) — COMPLETE 2026-11-14

| Equation | Lean | Main tools |
|---|---|---|
| 6.14.1 (`ℜa > −1`) | `dlmf_6_14_1` (`a ≠ 0`), `dlmf_6_14_1_zero` (`a = 0`: `∫_0^∞ E₁ = 1`, the limit of `(1/a)ln(1 + a)`) | `integral_Ioi_zero_of_hasDerivAt` (FTC on `(0, ∞)`), `Φ = −(1/a)(e^{−at}E₁(t) − E₁((1 + a)t))`, `tendsto_expIntE₁_mul_add_log` (`dlmf_6_3_F3_log`), `tendsto_mul_of_add_log`, `tendsto_exp_sub_one_mul`, `integrableOn_Ioi_of_log_exp_bound` |
| 6.14.2 (`ℜa > 0`) | `dlmf_6_14_2` | `Φ = −(1/a)(e^{−at}Ci(t) + ½E₁((a − i)t) + ½E₁((a + i)t))`, `tendsto_Ci_sub_log`, `abs_CiR_siR_le_two`, `Complex.log_mul` |
| 6.14.3 (`ℜa > 0`) | `dlmf_6_14_3` (`Complex.arctan`) | `Φ = −(1/a)(e^{−at}si(t) + (E₁((a − i)t) − E₁((a + i)t))/(2i))`, `arctan_eq_of_re_pos` (`arctan a = π/2 − (ln(a + i) − ln(a − i))/(2i)`, `Real.strictMonoOn_tan`, `log_exp`) |

### §6.14(ii) Other Integrals (`Azurite/Texts/DLMF/Chapter6/Section14Other.lean`) — COMPLETE 2026-11-14

| Equation | Lean | Main tools |
|---|---|---|
| 6.14.4 | `dlmf_6_14_4` (from `integral_E1R_sq`) | antiderivative `tE₁² − 2(e^{−t}E₁(t) − E₁(2t))`, `integral_Ioi_zero_of_hasDerivAt_real`, `tendsto_E1R_sub_log`, `tendsto_mul_sq_of_sub_log`, `tendsto_cos_exp_sub_one_mul` |
| 6.14.5 | `dlmf_6_14_5` (improper `∫_0^R` limits; not Lebesgue-integrable) | `tendsto_integral_cos_CiR` (`sin t Ci − Si(2t)/2`), `tendsto_integral_sin_siR` (`−cos t si + Si(2t)/2`), `intervalIntegrable_of_log_bound` |
| 6.14.6 | `dlmf_6_14_6` (`integral_CiR_sq`, `integral_siR_sq`) | `t Ci² − 2 sin t Ci + Si(2t)`, `t si² + 2 cos t si − Si(2t)`, `integrableOn_mul_of_log_bounds` (`log_sq_le_rpow`), `abs_le_two_div` |
| 6.14.7 | `dlmf_6_14_7` (`integral_CiR_siR`) | `t Ci si − sin t si + cos t Ci − Ci(2t)`; `cos t Ci(t) − Ci(2t) → −ln 2` |

### §6.14(iii) Compendia — references only (no equations); noted 2026-11-14

### §6.15 Sums (`Azurite/Texts/DLMF/Chapter6/Section15.lean`) — COMPLETE 2026-11-14

Sums `∑_{n=1}^∞` as `HasSum` over `n : ℕ` with `n + 1`.

| Equation | Lean | Main tools |
|---|---|---|
| 6.15.1 | `dlmf_6_15_1` | `CiR_nat_mul_pi` (`Ci(πm) = −(−1)^m g(πm)`), `hasSum_gR` (`gR_eq_integral` = 6.7.14, geometric series, `hasSum_integral_of_summable_integral_norm`), `integral_Tg` (`1/(e^x+1) = 1/(e^x−1) − 2/(e^{2x}−1)`, `integral_binB_scaled` via `integral_comp_mul_left_Ioi`), `binB_half`, `binB_one` (`digamma_ofReal_eq_binB` = 5.9.15, `dlmf_5_4_13`) |
| 6.15.2 | `dlmf_6_15_2` | `siR_nat_mul_pi`, `hasSum_fR` (`fR_eq_integral` = 6.7.13, `Real.hasSum_pow_div_log_of_abs_lt_one`), `integral_Tf` (`ln(1+x) = ln(1−x²) − ln(1−x)`, `integral_binA_scaled`, `integrableOn_binA_scaled`), `binA_one`, `binA_half` (`binA_spec` = 5.9.10_1, `Real.Gamma_one_half_eq`) |
| 6.15.3 | `dlmf_6_15_3` | `CiR_two_nat_mul_pi`, `hasSum_gR` at `c = 2π`, `binB_two` (`digamma_apply_add_one`) |
| 6.15.4 | `dlmf_6_15_4` | `siR_two_nat_mul_pi`, `hasSum_fR` at `c = 2π`, `binA_two` |
| Fempl (1960), Hansen (1975), Harris (2000), Prudnikov et al. (1986b), Slavić (1974) | references | |

### §6.16(i) The Gibbs Phenomenon (`Azurite/Texts/DLMF/Chapter6/Section16.lean`) — COMPLETE 2026-11-15 (one erratum)

| Item | Lean | Main tools |
|---|---|---|
| 6.16.1 | `dlmf_6_16_1` (partial-sum limits `π/4`, `0`, `−π/4`; conditionally convergent, so via `gibbsS`) | `gibbsS_eq`, `tendsto_SiR`, `tendsto_gibbsR`, `gibbsS_neg` |
| 6.16.2 | `gibbsS`, `dlmf_6_16_2`, `dlmf_6_16_2_integral` | `sum_cos_odd`, `ae_sin_ne_zero` (zeros of `sin` countable), `SiR_eq_integral`, `integral_sin_div_eq_SiR` (`integral_comp_mul_left`) |
| 6.16.3 | `gibbsR` (definition) | |
| 6.16.4 | `dlmf_6_16_4` (uniform on `[−a, a]`, `a < π`) | `abs_gibbsR_le` (`integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right`), `gibbsH_small` (`Real.sin_bound`, `Real.cos_bound`), `gibbsH_bounds` (compactness on `[1, a]`), `gibbsR_neg` |
| 6.16.4 on `[−π, π]` | ERRATUM: false; `dlmf_6_16_4_endpoint` (`R_n(π) → −π/4`) — see `docs/dlmf_errata.md` | `gibbsS_pi` |
| overshoot/undershoot prose | `dlmf_6_16_gibbs` (`S_n(π/(2n)) → ½Si(π) > π/4`, `S_n(π/n) → ½Si(2π) < π/4`); decimals `1.1789…`, 18%, 10% DEFERRED (numerics) | `dlmf_6_3_F2_Si_extrema` |
| non-uniform convergence | `dlmf_6_16_not_uniform` | `Metric.tendstoUniformlyOn_iff` |
| Figure 6.16.1, Carslaw (1930) | graphic / reference (content covered by the above) | |

### §6.16(ii) Number-Theoretic Significance of li(x) — DEFERRED 2026-11-15

| Item | Status |
|---|---|
| 6.16.5 (RH ⇒ `li(x) − π(x) = O(√x ln x)`, von Koch 1901) | DEFERRED (user decision): needs the explicit formula for `ψ(x)` (Perron's formula, contour shifting past the zeros of `ζ`, bounds for `ζ′/ζ`, the zero count `N(T)`), none of which is in Mathlib (it has `RiemannHypothesis`, `ζ`, and Chebyshev's `ψ`, `θ`, but not even PNT). Revisit with Chapters 25/27. The final partial-summation step `ψ → θ → π` is elementary. |
| Figure 6.16.2 (`li(x)` vs `π(x)`, `x = 10, …, 1000`) | DEFERRED (numerics) |
| Bays and Hudson (2000) | reference |

### §6.17 Physical Applications — references only (no equations); noted 2026-11-15

### §6.18 Methods of Computation (`Azurite/Texts/DLMF/Chapter6/Section18.lean`) — COMPLETE 2026-11-15

| Item | Lean | Main tools |
|---|---|---|
| §6.18(i) power series (§6.6), spherical Bessel series (§6.10(ii)), inverse factorial series (§6.10(i)), asymptotics (§6.12), exponential improvement, continuation (§6.4), quadrature (Gauss–Laguerre on 6.2.2, §3.5(v); Gauss–Legendre), continued fraction 6.9.1 | pointers; status of each below | |
| 6.18.1 | `actonA`, `actonB`, `actonC`; `acton_initial` (`f = B₀`, `g = A₀`, `C₀ = 1/z`, `ℜz > 0`) | `dlmf_6_7_13_second`, `dlmf_6_7_14_second`, `integral_cexp_mul_pow` |
| 6.18.2 | `dlmf_6_18_2` (`n ≥ 1`, `ℜz > 0`) | `laplace_ibp` (`ℒ(q′) = zℒ(q)`, `integral_Ioi_of_hasDerivAt_of_tendsto`), `lapR_linear` |
| Miller's algorithm for 6.18.2, start `(1, 0, 0)`, normalized by `C₀ = 1/z` | **`dlmf_6_18_ii_miller`** (`z > 0`, all `n`), `dlmf_6_18_ii_miller_aux` (`g(z)`, `f(z)`) (`Section18Miller.lean`, `Section18Acton.lean`, `Section18ActonMiller.lean`; 2026-12-31) | the ratios to the true solution evolve by weighted means with `q ≤ 2p`, `r ≤ (3/2)q` (Cauchy–Schwarz), `p → 0`: the energy `(α−γ)² + (β−γ)²` contracts by `1 − r/16`. Complex `z` is open |
| §6.18(iii) Newton from 6.13.2 | `dlmf_6_18_iii` (`k ≥ K₀`: `|x_{j+1} − ζ| ≤ 3|x_j − ζ|²`, `x_j → ζ`, for `c_k` and `s_k`) | `newton_sq_estimate` (§3.8), `newton_trig_zero`, `newton_iter_quadratic`, `zero_location`, `dlmf_6_13_2` |
| §6.18(iv) van der Laan and Temme (1984, Ch. IV) | reference | |

**Computation status for a certified `AzBigExpFloat` `E₁`, `Ei`, `li`, `Si`, `Ci`, `f`, `g` (2026-11-15).**
Formalized ingredients:
* Real `E₁(x)`: power series 6.6.2 (`dlmf_6_6_2`; alternating, cancellation ≈ `x/ln 2` bits for
  `E₁ ≈ e^{−x}/x`); asymptotic 6.12.1 with remainder ≤ first neglected term and of its sign for
  `x > 0` (`dlmf_6_12_1_remainder_real`) — attainable relative accuracy ≈ `e^{−x}`, so usable
  for `x ≳ p ln 2`.
* Real `Ei(x)`, `li(x) = Ei(ln x)`: series 6.6.1 (positive terms, no cancellation); asymptotic 6.12.2
  with Olver's bound `(1 + χ(n+1))` × next term (`dlmf_6_12_2_remainder`; `χ` as a Γ ratio, `olverChi`).
* Real `Si`, `Ci`: series 6.6.5–6.6.6 (alternating, ≈ `x/ln 2` guard bits); for large `x`
  `Si = π/2 − f cos − g sin`, `Ci = f sin − g cos` (6.2.19–20) with the `f`, `g` asymptotics and
  remainders ≤ first neglected terms, same sign (`dlmf_6_12_remainder_real`).
* Complex `E₁(z)`: series (all `z`), asymptotic 6.12.1 with explicit bounds for `ℜz ≥ 0` and
  `csc|ph z|` for `ℑz ≠ 0` (`dlmf_6_12_1_remainder_right/left`); O-bounds (existential constant)
  on `|ph z| ≤ 3π/2 − δ` (`dlmf_6_12_1`); continued fraction 6.9.1 converges on `|ph z| < π`
  (`dlmf_6_9_1`); inverse factorial series 6.10.1 converges for `ℜz > 0` (`dlmf_6_10_1`).
* `f`, `g`: Laplace forms (6.7.13–14), Acton's recurrence (6.18.2).
* Zeros: brackets (§6.3, §6.13), asymptotics 6.13.2 (O-form), Newton convergence for `k ≥ K₀`.
* AzBigExpFloat already has `exp`, `ln`, `sin`/`cos`, `π`, `γ` (Euler's constant), `ln 2`.

Gaps (in rough order of usefulness):
1. ~~Explicit tail bounds for the power series 6.6.1–6.6.6~~ — DONE 2026-11-15
   (`Chapter6/Section6Tail.lean`, see the §6.6 tail entry below).
2. The AzBigExpFloat algorithms themselves (real `E₁`, `Ei`, `li`, `Si`, `Ci`): series below `≈ p ln 2`,
   asymptotics above, interval brackets, Ziv loops, and the bridge to `expIntE₁`, `Ei`, `SiR`, `CiR`.
3. ~~A computable upper bound for `χ(n)`~~ — DONE 2026-11-15 (`Chapter6/Section12Chi.lean`:
   `√(πa/2) ≤ χ(a) ≤ √(π(a+1)/2)`, `χ(a) ≤ a + 1`; `dlmf_6_12_2_remainder_sqrt`,
   `dlmf_6_12_2_remainder_nat`).
4. ~~Explicit constants in 6.13.2 and `K₀`~~ — DONE 2026-11-15: `|zeroPolyR| ≤ 31627` on
   `[0, 1/100]` (`abs_zeroPolyR_le`), residual constant `zeroK = 434831`, 6.13.2 with constant
   `4·434831` for `k ≥ 32` (`dlmf_6_13_2_explicit`), Newton from 6.13.2 for every `k ≥ 32`
   (`dlmf_6_18_iii_explicit`).  Still open (numerical, AzBigExpFloat stage): the 64 small zeros
   `c₀ … c₃₁`, `s₀ … s₃₁`, whose proven brackets have width `π`.
5. Complex `E₁` near the negative axis: explicit sector constants, or exponential improvement (§2.11).
6. Truncation bounds for the continued fraction 6.9.1 / inverse factorial series 6.10.1 (speed only).
7. Convergence of Miller's algorithm for 6.18.2: DONE for `z > 0` (2026-12-31); spherical Bessel series: DONE (`Section10Spherical.lean`).

### §6.6 supplement: explicit truncation bounds (`Azurite/Texts/DLMF/Chapter6/Section6Tail.lean`) — DONE 2026-11-15

Gap 1 of the §6.18 computation list.  Not DLMF equations; tools for certified evaluation.

| Series | Complex (ratio, `0 ≤ r < 1`) | Real (sharper) |
|---|---|---|
| 6.6.4 `Ein` | `norm_ein_sub_partial_le` (`\|z\| ≤ r(n+2)`: tail `≤ \|tₙ\|/(1−r)`) | `ein_real_tail` (`x ≤ n + 2`: `≤ tₙ`, sign `(−1)ⁿ`) |
| 6.6.2 `E₁` | `norm_expIntE₁_sub_partial_le` | `expIntE₁R_tail` |
| 6.6.1 `Ei` | — | `Ei_tail` (`x ≤ r(n+2)`: `0 ≤ R ≤ tₙ/(1−r)`) |
| 6.6.5 `Si` | `norm_Si_sub_partial_le` (`\|z\|² ≤ r(2n+2)(2n+3)`) | `SiR_tail` (`x² ≤ (2n+2)(2n+3)`: `≤ sₙ`, sign `(−1)ⁿ`) |
| 6.6.6 `Ci` | `norm_Ci_sub_partial_le` (`\|z\|² ≤ r(2n+3)(2n+4)`) | `CiR_tail` (`x² ≤ (2n+3)(2n+4)`: `≤ cₙ`, sign `(−1)^{n+1}`) |

Generic: `norm_tail_le_of_ratio` (`HasSum.norm_le_of_bounded` against a geometric series),
`alternating_tail` (`Antitone.alternating_series_le_tendsto`, `Antitone.tendsto_le_alternating_series`).

### §6.12(i) supplement: computable bounds for `χ` (`Azurite/Texts/DLMF/Chapter6/Section12Chi.lean`) — DONE 2026-11-15

Gap 3 of the §6.18 computation list.

| Result | Lean | Main tools |
|---|---|---|
| `√(πa/2) ≤ χ(a) ≤ √(π(a+1)/2)`, `a > 0` | `sqrt_le_olverChi`, `olverChi_le_sqrt` | `Gamma_midpoint_sq_le` (`Γ((s+t)/2)² ≤ Γ(s)Γ(t)`, from `Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma`), `Real.Gamma_add_one` |
| `χ(a) ≤ a + 1`, `a ≥ 1` | `olverChi_le_add_one` | `Real.pi_lt_four` |
| 6.12.2 remainder `≤ (1 + √(π(n+2)/2))` resp. `(n + 3)` × next term | `dlmf_6_12_2_remainder_sqrt`, `dlmf_6_12_2_remainder_nat` | `dlmf_6_12_2_remainder` |

### §6.13/§6.18 supplement: explicit constants (`Section13Poly.lean`, `Section13.lean`, `Section18.lean`) — DONE 2026-11-15

Gap 4 of the §6.18 computation list.

| Result | Lean | Main tools |
|---|---|---|
| `\|zeroPolyR(t)\| ≤ 31627` on `[0, 1/100]` (constant term `−31618.89…`) | `abs_zeroPolyR_le` | Horner form `hornerR` (`zeroPolyR_eq_horner`, by `ring`), `abs_hornerR_le` (triangle inequality against `zeroCoeffsAbs`), `hornerR_mono`, `norm_num` on the 97 coefficients |
| residual `≤ 434831/α^{10}` (`α ≥ 100`) | `zero_residual_bound_explicit`, `zeroK`, `zeroK_eq` | |
| 6.13.2 with constant `4·434831` for `k ≥ 32` | `dlmf_6_13_2_explicit`, `zero_asymp_core_explicit` (old `∃` forms kept as corollaries) | |
| Newton from 6.13.2 converges quadratically for every `k ≥ 32` | `dlmf_6_18_iii_explicit` (`K₀ = 32`; `4·434831/α⁹ ≤ 1/6` since `α ≥ 100`) | |

## Chapter 7: Error Functions, Dawson's and Fresnel Integrals

### §7.2(i) Error Functions (`Azurite/Texts/DLMF/Chapter7/Section2.lean`) — COMPLETE 2026-12-12

`erf` is the segment integral from `0`; `erfc` the integral along the horizontal ray from `z`
(convergent for every `z`; DLMF does not name the path, any path to `∞` inside
`|ph t| ≤ π/4 − δ` gives the same value).  `erfPrim z = ∫_0^z e^{−t²} dt` is the entire primitive
used throughout (Mathlib has no error function).  `z → ∞` in a sector is the filter
`cobounded ℂ ⊓ 𝓟 (erfSector δ)`.

| Equation | Lean | Main tools |
|---|---|---|
| 7.2.1 | `erf` (definition), `erf_eq`, `erfPrim`, `hasDerivAt_erfPrim`, `hasDerivAt_erf`; real values `erf_ofReal` (= `BZ.erf`) | `Differentiable.isExactOn_univ` (Mathlib Morera), `segment_eq_sub` (§6.2) |
| 7.2.2 | `erfc` (definition), `dlmf_7_2_2` (`erfc = 1 − erf`, every `z`), `dlmf_7_2_2_contour` (any contour from `z` to `∞` in `\|ph t\| ≤ π/4 − δ`), `integrableOn_erfc`, `erfc_ofReal` (= `BZ.erfc`) | `integral_shift_eq_sub` (§6.2), `tendsto_erfPrim_add` (vertical estimate), `intervalIntegral_tendsto_integral_Ioi`, `contourIntegral_eq_sub_of_hasDerivAt` |
| 7.2.3 | `faddeeva` (definition), `dlmf_7_2_3` (`w(z) = e^{−z²} erfc(−iz)`) | `integral_exp_sq_eq` (`∫_0^z e^{t²} = i ∫_0^{−iz} e^{−t²}`) |
| "entire functions" | `dlmf_7_2_i_erf_entire`, `dlmf_7_2_i_erfc_entire`, `dlmf_7_2_i_faddeeva_entire`, `dlmf_7_2_ii_dawson_entire` | |
| 7.2.4 | `dlmf_7_2_4_erf`, `dlmf_7_2_4_erfc` (`δ > 0`); `erfSector`, `erfSector_bounds` (`ℜz ≥ cos θ \|z\|`, `ℜz² ≥ cos 2θ \|z\|²`), `tendsto_erfPrim_sector` | `norm_erfPrim_sub_re_le` (`\|∫_x^{x+iy} e^{−t²}\| ≤ \|y\| e^{−(x²−y²)}`), `integral_gaussian_Ioi`, `tendsto_norm_cobounded_atTop` |

### §7.2(ii) Dawson's Integral (`Azurite/Texts/DLMF/Chapter7/Section2.lean`) — COMPLETE 2026-12-12

| Equation | Lean | Main tools |
|---|---|---|
| 7.2.5 | `dawson` (definition), `dawson_eq` (`F(z) = i e^{−z²} ∫_0^{−iz} e^{−t²} dt`), entire: `dlmf_7_2_ii_dawson_entire` | `integral_exp_sq_eq` |

### §7.2(iii) Fresnel Integrals (`Azurite/Texts/DLMF/Chapter7/Section2Fresnel.lean`) — COMPLETE 2026-12-12

Everything reduces to the error function by the rotation `κ = (√π/2)(1 − i)`, `κ² = −πi/2`:
`P(z) = ∫_0^z e^{πit²/2} dt = (∫_0^{κz} e^{−t²} dt)/κ` (`fresnelP_eq`).  `𝓕` is defined along the ray
from `z` in the direction `e^{πi/4}` (convergent for every `z`).  **Path note:** DLMF's
`∫_z^∞` needs a path into `0 < ph t < π/2`; the horizontal ray works for `ℑz ≥ 0` (conditionally
on the real axis) and is proved there; for `ℑz < 0` the integrand grows along it.

| Equation | Lean | Main tools |
|---|---|---|
| 7.2.6 | `fresnelF` (definition), `fresnelF_eq_erfc` (`𝓕(z) = ((1 + i)/2) erfc(κz)`), `fresnelF_eq` (`𝓕 = (1 + i)/2 − P`), `dlmf_7_2_6_contour` (contours to `∞` in `δ ≤ ph t ≤ π/2 − δ`), `dlmf_7_2_6_horizontal` (`lim ∫_0^R e^{πi(z+s)²/2} ds`, `ℑz ≥ 0`) | `integral_comp_mul_left_Ioi`, `arg_fresnelκ_mul` (`ph κz = ph z − π/4`), `tendsto_fresnelκ_mul`, `norm_fresnelP_sub_le` (`\|∫_u^{u+iy}\| ≤ 1/(πu)`, `y ≥ 0`) |
| 7.2.7 | `fresnelC` (definition), `fresnelC_eq` (= `originSegInt`), `hasDerivAt_fresnelC`, `fresnelC_ofReal` | `hasDerivAt_originSegInt` (segment integral of an entire function is a primitive) |
| 7.2.8 | `fresnelS` (definition), `fresnelS_eq`, `hasDerivAt_fresnelS`, `fresnelS_ofReal`; `fresnelP_eq_C_add_S` (`P = C + iS`) | `Complex.exp_mul_I` |
| "entire functions" | `dlmf_7_2_iii_entire` (`𝓕`, `C`, `S`, `f`, `g`) | |
| 7.2.9 | `dlmf_7_2_9_C`, `dlmf_7_2_9_S` | `tendsto_integral_cos_mul_sq`, `tendsto_integral_sin_mul_sq` (Table 1.14.2 rows 7–8) |

### §7.2(iv) Auxiliary Functions (`Azurite/Texts/DLMF/Chapter7/Section2Fresnel.lean`) — COMPLETE 2026-12-12

| Equation | Lean | Main tools |
|---|---|---|
| 7.2.10 | `fresnelAuxF` (definition; entire in `dlmf_7_2_iii_entire`) | |
| 7.2.11 | `fresnelAuxG` (definition; entire in `dlmf_7_2_iii_entire`) | |

### §7.2(v) Goodwin–Staton Integral (`Azurite/Texts/DLMF/Chapter7/Section2Fresnel.lean`) — COMPLETE 2026-12-12

| Equation | Lean | Main tools |
|---|---|---|
| 7.2.12 | `goodwinStaton` (definition), `dlmf_7_2_12_integrable` (`\|ph z\| < π`), `goodwinStaton_differentiableOn` (analytic there) | `norm_add_ge_of_slitPlane` (`\|t + z₀\| ≥ max(ℜz₀, \|ℑz₀\|)`), `hasDerivAt_integral_of_dominated_loc_of_deriv_le` |

### §7.3 Graphics (`Azurite/Texts/DLMF/Chapter7/Section3.lean`) — DONE 2026-12-12

Figure content only (no numbered equations), as in §4.3, §5.3 and §6.3.  No decimals are claimed
by the captions (the maximum of `F` and the extrema of `C`, `S` are located, not evaluated).

| Figure | Lean | Main tools |
|---|---|---|
| 7.3.1 (`erfc x`, `erfc(10x)`) | `erfc_ofReal` (real values), `dlmf_7_3_F1_anti`, `dlmf_7_3_F1_zero`, `dlmf_7_3_F1_symm` (`erfc(−x) = 2 − erfc x`), `dlmf_7_3_F1_top`, `dlmf_7_3_F1_bot`, `dlmf_7_3_F1_bounds` (`0 < erfc < 2`), `dlmf_7_3_F1_inflection` (concave for `x ≤ 0`, convex for `x ≥ 0`), `dlmf_7_3_F1_scale` (slope `−20/√π` vs `−2/√π` at `0`); `BZ_erfc_eq`, `hasDerivAt_BZ_erfc` | `Continuous.integral_hasStrictDerivAt`, `strictAnti_of_deriv_neg`, `StrictMonoOn.strictConvexOn_of_deriv`, `Antitone.le_of_tendsto` |
| 7.3.2 (Dawson's `F(x)`) | `dawsonR`, `dawson_ofReal`, `hasDerivAt_dawsonR` (`F′ = 1 − 2xF`), `dawsonR_neg`, `dawsonR_zero`, `dawsonR_pos`, `dawsonR_le` (`F(x) ≤ 1/x`), `dlmf_7_3_F2_top`, **`dlmf_7_3_F2_max`** (strictly increasing on `[0, c]`, strictly decreasing on `[c, ∞)`); `dawson_h_pos` (`h = 2xF − 1 ≥ 0` once ⇒ `> 0` after) | `image_le_of_deriv_right_lt_deriv_boundary'` (comparison), `IsLocalMin.hasDerivAt_eq_zero`, `IsCompact.exists_isMaxOn`, `IsLocalMax.hasDerivAt_eq_zero` |
| 7.3.3 (`C(x)`, `S(x)`) | `fresnelCR`, `fresnelSR`, `dlmf_7_3_F3_zero`, `dlmf_7_3_F3_stationary` (`√(2k+1)`, `√(2k)`), **`dlmf_7_3_F3_C_extrema`**, **`dlmf_7_3_F3_S_extrema`** (maxima above `½` decreasing, minima below `½` increasing); `integral_sqrt_subst` (`t = √u`), `fresnelStep`, `fresnelStep_strictAnti`, `fresnelCR_step`, `fresnelSR_step`, `fresnelCR_alternating`, `fresnelSR_alternating`, `fresnelCR_neg`, `fresnelSR_neg` | `alternating_bounds` (§6.3), `intervalIntegral.integral_comp_mul_deriv`, `Real.cos_add_nat_mul_pi`, `Real.sin_add_nat_mul_pi` |
| 7.3.4 (`\|𝓕(x)\|²`) and caption | `dlmf_7_3_F4` (`(½ − C)² + (½ − S)²`), `dlmf_7_3_F4_zero` (`½`), `dlmf_7_3_F4_top` (`→ 0`), `dlmf_7_3_F4_bot` (`→ 2`); Fresnel's 1818 interference pattern: history | `fresnelF_eq`, `fresnelP_eq_C_add_S` |
| 7.3.5 (`\|erf(x + iy)\|`) | `dlmf_7_3_F5_conj` (`y ↦ −y` and `z ↦ −z`), `erf_neg`, `erf_conj`, `dlmf_7_3_F5_imag` (`\|erf(iy)\| → ∞`), `erfPrim_mul_I`; "compare §7.13(i)" (zeros): §7.13 | `integral_conj`, `Complex.exp_conj`, `integral_exp_sq_eq` |
| 7.3.6 (`\|erfc(x + iy)\|`) | `dlmf_7_3_F6_conj`, `erfc_conj`, `dlmf_7_3_F6_imag`; "compare §§7.12(i), 7.13(ii)": later sections | |

### §7.4 Symmetry (`Azurite/Texts/DLMF/Chapter7/Section4.lean`) — COMPLETE 2026-12-12

All for every complex `z`.

| Equation | Lean | Main tools |
|---|---|---|
| 7.4.1 | `dlmf_7_4_1` | `erf_neg` (§7.3: the segment integral is odd) |
| 7.4.2 | `dlmf_7_4_2` | `dlmf_7_2_2` |
| 7.4.3 | `dlmf_7_4_3` | `dlmf_7_2_3`, `dlmf_7_4_2` |
| 7.4.4 | `dlmf_7_4_4` | `dawson_eq`, `erfPrim_neg` |
| 7.4.5 | `dlmf_7_4_5_C`, `dlmf_7_4_5_S` | `intervalIntegral.integral_neg` |
| 7.4.6 | `dlmf_7_4_6_C`, `dlmf_7_4_6_S` | `(izs)² = −(zs)²`, `Complex.cos_neg`, `Complex.sin_neg` |
| 7.4.7 | `dlmf_7_4_7_f`, `dlmf_7_4_7_g` | `Complex.exp_mul_I`, `Complex.cos_sub`, `Complex.sin_sub`, `cos_sin_pi_div_four_complex` |
| 7.4.8 | `dlmf_7_4_8_f`, `dlmf_7_4_8_g` | `dlmf_7_4_5_*`, `Complex.cos_add`, `Complex.sin_add`, `sqrt_two_mul_self_complex` |

### §7.5 Interrelations (`Azurite/Texts/DLMF/Chapter7/Section5.lean`, `Section5Goodwin.lean`) — COMPLETE 2026-12-12

7.5.1–7.5.10 hold for every complex `z`. 7.5.11–7.5.12 are proved for every real `x`, although DLMF states them for `x ≥ 0`. For 7.5.13 DLMF asks `x > 0`.

| Equation | Lean | Main tools |
|---|---|---|
| 7.5.1 | `dlmf_7_5_1` (both equalities) | `dlmf_7_2_3`, `dawson_eq`, `erfPrim_mul_I` |
| 7.5.2 | `dlmf_7_5_2` | `fresnelF_eq`, `fresnelP_eq_C_add_S` |
| 7.5.3–7.5.4 | `dlmf_7_5_3`, `dlmf_7_5_4` | definitions of `f`, `g` |
| 7.5.5 | `dlmf_7_5_5` | `cexp_fresnel_pm` |
| 7.5.6 | `dlmf_7_5_6_plus`, `dlmf_7_5_6_minus` | `Complex.sin_sq_add_cos_sq` |
| 7.5.7 | `fresnelκ` (`ζ = ½√π(1 − i)z`), `fresnelκ'` (`ζ = ½√π(1 + i)z`), `fresnelκ'_sq` | — |
| 7.5.8 | `dlmf_7_5_8_plus`, `dlmf_7_5_8_minus` | `originSegInt_cexp_neg_sq` (`∫_0^1 e^{−(kzs)²} z ds = erfPrim(kz)/k`), `fresnelC_sub_S` |
| 7.5.9 | `dlmf_7_5_9_plus`, `dlmf_7_5_9_minus` | `faddeeva_I_mul` (`w(iζ) = e^{ζ²} erfc ζ`) |
| 7.5.10 | `dlmf_7_5_10_plus`, `dlmf_7_5_10_minus` | `dlmf_7_5_6_*`, `dlmf_7_5_9_*` |
| 7.5.11 | `dlmf_7_5_11` (real `f`, `g`: `fresnelAuxFR`, `fresnelAuxGR`, `fresnelAuxF_ofReal`) | `dlmf_7_3_F4` |
| 7.5.12 | `dlmf_7_5_12` | `fresnelCR_neg`, `fresnelSR_neg`, `Real.cos_add` |
| 7.5.13 | `dlmf_7_5_13` (`goodwinStatonR_eq`, real form with `goodwinRhs`) | Both sides solve `y′ + 2xy = √π − 1/x`: `hasDerivAt_goodwinStatonR` (differentiation under the integral, then integration by parts `integral_gs_two`) and `hasDerivAt_goodwinRhs` (`F′ = 1 − 2xF`, `hasDerivAt_Ei`). `goodwin_diff_const`: `e^{x²}(G − rhs)` is constant. As `x → 0+`, both sides are `−ln x − γ/2 + o(1)`: `tendsto_goodwinStatonR_add_log` (split at `1`, dominated convergence) and `tendsto_goodwinRhs_add_log` (`Ei = γ + ln − Ein(−·)`). The constant comes from `goodwin_const` (`Ein(t²)`, `E₁(t²)` primitives) |

### §7.6 Series Expansions (`Azurite/Texts/DLMF/Chapter7/Section6.lean`, `Section6Spherical.lean`) — COMPLETE (§7.6(i) 2026-12-12, §7.6(ii) 2026-12-25)

All series converge for every complex `z`; each is stated as a `HasSum` or with its summability proved.

| Equation | Lean | Main tools |
|---|---|---|
| 7.6.1 | `dlmf_7_6_1` | `hasSum_originSegInt` (termwise integration along `[0, z]` by dominated convergence), `hasSum_cexp_neg_sq` |
| 7.6.2 | `dlmf_7_6_2` | `hasSum_cexp_sq_mul_erfPrim` (integrate `e^{z²(1−s²)} z` termwise), §4.24 `integral_one_sub_sq_pow` + `arctanEulerCoeff_eq` (`= 2ⁿ n!/(2n+1)!!`) |
| 7.6.3 | `dlmf_7_6_3` | even terms `e^{−z²}`, odd terms from 7.6.2 at `iz` with `Gamma_half_odd` (`Γ(k + 3/2) = √π (2k+1)!!/2^{k+1}`), `HasSum.even_add_odd` |
| 7.6.4 | `dlmf_7_6_4` | `hasSum_originSegInt`, `Complex.hasSum_cos` |
| 7.6.5 | `dlmf_7_6_5` (series `fresnelSerA`, `fresnelSerB`, summable by `fresnel_series_pm`) | 7.5.8 ± and 7.6.2 at `ζ = ½√π(1 ∓ i)z` (`hasSum_erf_mul_rot`), even/odd split `fresnelSer_split` |
| 7.6.6 | `dlmf_7_6_6` | `hasSum_originSegInt`, `Complex.hasSum_sin` |
| 7.6.7 | `dlmf_7_6_7` | as 7.6.5 |
| 7.6.8 | **`dlmf_7_6_8`** (`Section6Spherical.lean`; 2026-12-25, gate256) | derivative of the partial sums telescopes, `(z𝗂⁽¹⁾_n(z²))′ = u(𝗂⁽¹⁾_{n−1} + 𝗂⁽¹⁾_{n+1})(u)`, `u = z²` |
| 7.6.9 | **`dlmf_7_6_9`** (all complex `a`, `z`; DLMF `−1 ≤ a ≤ 1`) | differentiate in `a`; `T′_{2n+1} = (2n+1)U_{2n}`, `U_{n+2} − U_n = 2T_{n+2}` |
| 7.6.10, 7.6.11 | **`dlmf_7_6_10`**, **`dlmf_7_6_11`** | `(z𝗃_n(u))′ = u(𝗃_{n−1} − 𝗃_{n+1})(u)`, `u = ½πz²` |

### §7.7 Integral Representations (`Section7.lean`, `Section7Analytic.lean`, `Section7Aux.lean`, `Section7Barnes.lean`) — COMPLETE 2026-12-13

Shared tools:
- `integral_exp_neg_add_mul_sq`: `∫_0^∞ e^{−(ζ+αs)²} α ds = (√π/2) erfc ζ` for `|ℑα| < ℜα`.
- `tendsto_mul_erfSector`: paths `r(x) g(x)` with `g → α` run into an erf sector.
- The principal square root for `ℜa > 0`: `cpow_half_props`, `cpow_half_eq_of_sq`, `cpow_half_pi_div`.
- The identity theorem along a sequence: `eqOn_of_seq`.
- Holomorphic parametric integrals: `differentiableOn_integral_of_holo` (§5.12).
- Sector helpers: `abs_arg_lt_pi_div_four`, `abs_im_lt_re_of_abs_arg_lt`, `isOpen_sector`, `isPreconnected_sector`.

| Equation | Lean | Main tools |
|---|---|---|
| 7.7.1 | `dlmf_7_7_1` (`|ph z| ≤ π/4`) | `dlmf_7_7_1_of_lt`: `e^{−λ²z²}∫ + √π erfPrim(λz)` has `λ`-derivative 0 (`integral_gauss_rot`); closed sector by continuity along `z + ε` |
| 7.7.2 | `dlmf_7_7_2`, `dlmf_7_7_2_half` (`ℑz > 0`) | on `z = iy`: 7.7.1 after `t = ys` (`integral_gs_imag`); `differentiableOn_integral_gs_im`, `eqOn_of_seq`; first form by `t ↦ −t` |
| 7.7.3 | `dlmf_7_7_3` (`ℜa > 0`) | `a = 1`: the horizontal-ray definition of erfc with 7.2.3 and 7.5.1 (`integral_exp_neg_sq_add_two_I_mul`); real `a`: `t = s/√a`; continuation in `a` |
| 7.7.4 | `dlmf_7_7_4` (`ℜa, ℜz > 0`) | `dlmf_7_7_4_real`: `t = s² + 2zs` and 7.7.6; continuation in `z` (`dlmf_7_7_4_real_a`, bound `|t + z²| ≥ (ℜz)²`), then in `a` |
| 7.7.5 | `dlmf_7_7_5`, for every complex `a` (DLMF: `ℜa > 0`); `integral_exp_neg_sq_div_one_add_sq`, for any `b` | `∫_0^1 e^{−λ²b²(1+t²)}/(1+t²) + (π/4)erf(λb)²` is constant |
| 7.7.6 | `dlmf_7_7_6` (`ℜa > 0`) | complete the square (`integral_exp_neg_quadratic_Ioi`) |
| 7.7.7 | `dlmf_7_7_7` (`x > 0`, `|ph a| < π/4`, any `b`) | `hasDerivAt_erfcPairRhs` (derivative `−e^{−a²x²−b²/x²}`), `tendsto_erfcPairRhs_atTop` |
| 7.7.8 | `dlmf_7_7_8` (`|ph a|, |ph b| < π/4`) | `x → 0+` in 7.7.7 with 7.4.2 |
| 7.7.9 | `dlmf_7_7_9` (real `x`), `dlmf_7_7_9_complex` (along `[0, z]`) | `hasDerivAt_erf_primitive` |
| 7.7.10–7.7.11 | `dlmf_7_7_10`, `dlmf_7_7_11` (`|ph z| ≤ π/4`) | `t = s²` (`integral_subst_sq_Ioi`); `fresnelInt_real` (partial fractions in `s⁴+1`, 7.7.2 at `iκx`, `iκ'x` via `integral_gauss_div_sq_sub`, 7.5.10); `fresnelInt_of_lt` (identity theorem), `fresnelInt_of_le` (continuity) |
| 7.7.12 | `dlmf_7_7_12` (the 7.2.6 path), `dlmf_7_7_12_horizontal` (`ℑz ≥ 0`) | 7.5.5 |
| 7.7.13 | `dlmf_7_7_13` (`0 < c < ¼`, `z ≠ 0`, `|ph z| < π/4`) | `mellin_fresnelIntK` (Fubini; `integral_cpow_gauss`, `integral_cpow_div_pow_four` from 5.12.3), `mellin_zetaComp` (`ζ = π²x⁴/16`, `mellin_comp_rpow`, duplication 5.5.5, `mb_const`), `zetaComp_inversion` (1.14.35), `differentiableOn_mb_of_bound`, `barnes_continuation` |
| 7.7.14 | `dlmf_7_7_14` (`0 < c < ¾`, `z ≠ 0`, `|ph z| < π/4`) | as 7.7.13 with `k = 2` |
| 7.7.15–7.7.16 | `dlmf_7_7_15`, `dlmf_7_7_16` (`ℜa > 0`) | `integral_exp_neg_mul_add_I_sq` (`t = √(π/2)s`, horizontal 7.2.6 at `iz`, 7.5.5, 7.4.7 via `fresnelAux_I_mul`), `integral_exp_neg_mul_sub_I_sq` (conjugation: `fresnelAuxF_conj`, `fresnelAuxG_conj`) |

Notes:
- 7.7.13–7.7.14: DLMF states no range for `z`. With the principal branch of `ζ^{−s}` the formulas need `|ph z| < π/4` (and `z ≠ 0`). The right side depends only on `z⁴`, while `f(−x) ≠ f(x)` (7.4.8), so they cannot hold for all `z`.
- 7.7.5 holds for every complex `a`.

### §7.8 Inequalities (`Azurite/Texts/DLMF/Chapter7/Section8.lean`) — COMPLETE 2026-12-13

Mills' ratio `millsRatio x = e^{x²} millsTail x`, where `millsTail x = ∫_x^∞ e^{−t²} = (√π/2) erfc x` (`millsTail_eq`). Comparison principle: `h = e^{−x²}g − millsTail` has `h′ = e^{−x²}(g′ − 2xg + 1)` and `h → 0`. This gives `millsRatio_lt_of` / `lt_millsRatio_of`, and `pos_of_sign_change` when `h(0) = 0` and `h′` changes sign once.

| Equation | Lean | Main tools |
|---|---|---|
| 7.8.1 | `millsRatio` (definition) | — |
| 7.8.2 | `dlmf_7_8_2` (upper bound strict for `x > 0`) | `millsSqrt c x = (√(x²+c) − x)/c`; the sign of `g′ − 2xg + 1` is that of `c(c−1)² − c(2−c)x²` (`millsSqrt_sign`): always `+` for `c = 2`, one sign change for `c = 4/π` |
| 7.8.3 | `dlmf_7_8_3` (lower bound strict for `x > 0`) | lower: `g′−2xg+1 = (k²+2kx−2)/(2x+k)²`, `k = 2/√π`, one sign change; upper: `−x²/(x+1)²` |
| 7.8.4 | `dlmf_7_8_4` (`x > −√2/2`) | `g′−2xg+1 = 2(x³+3x−√(x²+4)(1+x²))/(√(x²+4)(3x+√(x²+4))²) < 0` |
| 7.8.5 | `dlmf_7_8_5` | `lt_millsRatio_rat` (`g′−2xg+1 = 24/(4x⁴+12x²+3)²`), `millsRatio_lt_rat` (`−60/(x²(4x⁴+20x²+15)²)`); outer inequalities polynomial |
| 7.8.6 | `dlmf_7_8_6` | three nested derivative-positivity steps (`pos_of_deriv_pos`) |
| 7.8.7 | `dlmf_7_8_7` | `sinh_lt_mul_expSqInt`, `mul_expSqInt_lt` (nested derivative positivity) |
| text after 7.8.7 | `dawsonR_div_sqrt_strictAnti` (`F/√(1−e^{−2x²})` strictly decreasing on `x > 0`) | equals `E/√(e^{2x²}−1)`; derivative sign is the lower bound in 7.8.7 |
| 7.8.8 | `dlmf_7_8_8` (Pólya) | `G = 1 − e^{−4x²/π} − erf²` has `G′ = (4/√π)e^{−x²}P`, `P′ = (2/√π)e^{−x²}Φ`; `exists_sign_change` twice, then `pos_of_sign_change` |

### §7.9 Continued Fractions (`Azurite/Texts/DLMF/Chapter7/Section9.lean`) — COMPLETE 2026-12-13

Method: §5.10's `SymWeight` theory with the Gaussian weight `gaussSW` (`e^{−x²}`), as in §6.9.
- Recurrence coefficients `λₙ = n/2` (`gaussSW_lam`), via the closed forms `T(n, n+2j) = √π (n+2j)!/(2ⁿ4ʲj!)` (`gaussT_closed`). The moments come from `Gamma_nat_add_half'`.
- `w(z) = (i/π) G(z)` (`faddeeva_eq_G`, from 7.7.2) and `√π e^{z²} erfc z = (i/√π) G(iz)` (`sqrt_pi_exp_erfc_eq_G`).
- Convergence from `tendsto_qz_div_pz_of_not_summable` (`∑ 1/√λₙ = ∞`).

| Equation | Lean | Main tools |
|---|---|---|
| 7.9.1 | `dlmf_7_9_1` (`ℜz > 0`): no zero denominators, converges | `erfcCF_canonical` (J→S contraction at `ζ = iz`), `sCF_nonzero_aux` (generic S-fraction value regions) |
| 7.9.2 | `dlmf_7_9_2` (`ℜz > 0`) | `erfcCF2_canonical` (denominators `(−2)ⁿP₂ₙ(ζ)`, even-index recurrence `gaussSW_pz_even`); value regions from the tail identity `T′ₖ = 2(S₂ₖ₋₁ + k − 1)`: `erfcCF2_nonzero_aux`, `regA_of_good` |
| 7.9.3 | `dlmf_7_9_3` (`ℑz > 0`; the fraction converges to `(√π/i) w(z)`) | `wCF_canonical` (`Pₙ(z)`, `Qₙ(z)/√π`), `wCF_nonzero` (tails stay in the upper half-plane) |

### §7.10 Derivatives (`Azurite/Texts/DLMF/Chapter7/Section10.lean`) — COMPLETE 2026-12-13

| Equation | Lean | Main tools |
|---|---|---|
| 7.10.1 | `dlmf_7_10_1` (as an identity of `iteratedDeriv (n+1) erf`) | induction with `physHermite_succ` (`H_{n+1} = 2xHₙ − Hₙ′`, Ch. 1 §18.3 file), `Polynomial.hasDerivAt_aeval` |
| 7.10.2 | `dlmf_7_10_2` | definition 7.2.3, `hasDerivAt_originSegInt` |
| 7.10.3 | `dlmf_7_10_3` | induction: differentiate the identity (`hasDerivAt_iteratedDeriv_faddeeva`, `HasDerivAt.unique`) |
| 7.10.4 | `dlmf_7_10_4` | `hasDerivAt_fresnelC/S`, `sin² + cos² = 1` |

### §7.11 Relations to Other Functions (`Azurite/Texts/DLMF/Chapter7/Section11.lean`) — DONE 2026-12-13 except 7.11.5

New definitions, each from DLMF's own formula:
- `incGammaLower` (8.2.1 along `[0, z]`).
- `kummerM` (13.2.2, series).
- `hypergeomPFQ` (16.2.1, series).

`Γ(a, z)` is §6.11's `incGammaUpper`, and `E_p` is §2.11's `genExpInt` at `w = ln z²`. 7.11.1–7.11.3 hold only for `ℜz > 0`; DLMF states no condition (errata).

| Equation | Lean | Main tools |
|---|---|---|
| 7.11.1 | `dlmf_7_11_1` (`ℜz > 0`); `dlmf_7_11_1_neg` (fails at `z = −1`) | substitution `s = u²` (`integral_image_eq_integral_abs_deriv_smul`), `cpow_half_eq_of_sq` |
| 7.11.2 | `dlmf_7_11_2` (`ℜz > 0`); `dlmf_7_11_2_neg` | 7.7.4 at `a = 1` |
| 7.11.3 | `dlmf_7_11_3` (`ℜz > 0`) | `eiP_half_log_sq`: both sides have derivative `−2e^{−z²}` on `ℜz > 0` and tend to `0` at `+∞` |
| 7.11.4 | `dlmf_7_11_4` (both forms, all `z`) | 7.6.1, 7.6.2 termwise; `ascPochhammer_eval_div`, `ascPochhammer_three_halves` |
| 7.11.5 | DEFERRED like 6.11.2–6.11.3: needs Kummer's `U` (13.2.6). Plan: once `U` exists, prove 13.6.6 `U(a, a, z) = e^z Γ(1 − a, z)` and Kummer's transformation `U(a, b, z) = z^{1−b} U(a − b + 1, 2 − b, z)`, then combine with 7.11.2 | |
| 7.11.6 | `dlmf_7_11_6` (both forms) | 7.11.4 at `κz` with 7.5.8 (`dlmf_7_5_8_plus`, `fresnelκ_factor`) |
| 7.11.7 | `dlmf_7_11_7` (`C` and `S`) | 7.6.4, 7.6.6 termwise; `ascPochhammer_half_mul_factorial`, `ascPochhammer_three_halves_mul_factorial` |

### §7.12 Asymptotic Expansions (`Azurite/Texts/DLMF/Chapter7/Section12.lean`, `Section12Fresnel.lean`, `Section12FresnelRem.lean`) — COMPLETE 2026-12-13

Method for §7.12(i), following DLMF's own pointer (7.11.3 + §2.11):
- `√π erfc(eᵛ) = eiP(½, 2v)` for every `v` (`sqrt_pi_mul_erfc_exp`). Both sides are entire, and 7.11.3 gives agreement for `|ℑv| < π/2`.
- The exact remainder after `n` terms is `(−1)ⁿ(½)ₙ eiP(½+n, 2v)/√π` (`erfc_exp_sub_erfcAsymp`, from `eiP_expansion`).

Method for 7.12.2–7.12.3: 7.5.10 with the uniform 7.12.1 at `ζ = κz`, `ζ' = κ'z` (`ph ζ = ph z ∓ π/4`). This replaces Watson's lemma.

The "∼" statements are proved with explicit remainder bounds `C·(order)` valid for every `z ≠ 0` in the closed sector (not only as `z → ∞`).

| Equation | Lean | Main tools |
|---|---|---|
| 7.12.1 (both) | `dlmf_7_12_1` (`\|ph z\| ≤ 3π/4 − δ`, remainder `≤ C\|e^{−z²}\|/\|z\|^{2n+1}`) | `norm_erfc_exp_sub_erfcAsymp_le` (`norm_eiP_le_sector` at `w = 2v`); `erfc(−z) = 2 − erfc z` |
| text after 7.12.1, `\|ph z\| ≤ π/4` | `dlmf_7_12_1_remainder_right` (`≤` first neglected term) | `norm_eiP_half_le_ray`, ray `e = e^{−2i ph z}` |
| text, `π/4 ≤ \|ph z\| < π/2` | `dlmf_7_12_1_remainder_left` (`csc(2\|ph z\|)` times) | ray `e = ∓i`, `im_sq_eq` |
| text, `ph z = 0` | `dlmf_7_12_1_remainder_real` (real, sign `(−1)ⁿ`, bounded) | `eiP_eq_ray` with `e = 1` |
| text: re-expansions via §2.11(ii)–(iv) and 7.11.3 | pointer; `sqrt_pi_mul_erfc_exp` is the needed bridge to `eiP`/`E_{1/2}` | |
| 7.12.2 | `dlmf_7_12_2` (`\|ph z\| ≤ π/2 − δ`, `O(\|z\|^{−4n−1})`) | `fresnel_combine_F` (even/odd pairing), `fresnel_rem_bound` |
| 7.12.3 | `dlmf_7_12_3` (`O(\|z\|^{−4n−3})`) | `fresnel_combine_G` |
| 7.12.4 + 7.12.6 | `dlmf_7_12_4` (`\|ph z\| < π/4`, `z ≠ 0`; `fresnelRemF` is 7.12.6) | 7.7.10 in `s = √t` (`fresnelIntA`), `fresnelRem_expansion` (`geom_inv_sq_add_one` at `s²`), `fresnel_moment` (5.9.1, `Gamma_half_add_nat`) |
| 7.12.5 + 7.12.7 | `dlmf_7_12_5` (`fresnelRemG` is 7.12.7) | same with `fresnelIntB` |
| text, `\|ph z\| ≤ π/8` | `dlmf_7_12_ii_remainder_right` | path rotated to `ph s = −ph z` (`integral_rotRay_eq`), `norm_fresnelRemInt_le`, `fresnel_moment_real` (rotated moment = first neglected term at `\|z\|`) |
| text, `π/8 ≤ \|ph z\| < π/4` | `dlmf_7_12_ii_remainder_left` (`\|csc(4 ph z)\|` times) | `norm_polar_pow_four_add_one_ge` |
| text, `ph z = 0` | `dlmf_7_12_ii_remainder_real` | |
| text: other phase ranges via 7.4.7–7.4.8; exponentially-improved via 7.5.7, 7.5.10, §7.12(i) | pointers (7.12.2–7.12.3 are already proved on `\|ph z\| ≤ π/2 − δ` through 7.5.10) | |
| §7.12(iii) | no formula stated (reference to Olver 1997b, p. 115 only) | |

Typographic note: 7.12.5 as printed has a stray comma before `+R_n^{(g)}(z)`.

### §7.13 Zeros (`Azurite/Texts/DLMF/Chapter7/Section13*.lean`) — COMPLETE 2026-12-13 up to the 10D tables (user decision 2026-12-13: do the asymptotics with DLMF's exact index fully)

Method (§7.13(i)–(ii)):
- **Counting:** argument principle on squares `[0, X]²` of `u = e^{−iπ/4}v`, `X² = 2πN − 5π/4` (`Section13Rect`: rectangle phase principle from 1.10.9; `Section13Phase`: `HasPhase` calculus, edge-by-edge gluing).
  - Bottom/left edges exact through the Fresnel integrals (`erf(e^{iπ/4}r) = (1+i)(C − iS)`, `erfc(e^{−iπ/4}r) = (1−i)e^{iπτ²/2}(g + if)`).
  - Right/top edges through 7.12.1 (`right_edge_phase`: `ℜQ < 0` near the corner, `|erfc| ≥ 8` beyond).
  - `erfc = 2`: `N − 1` zeros (`erfc_two_card`). `erf`: `erf(v)/v` (`erfDiv`), reflection `u ↦ iū`, `N − 1` zeros with `ℑu < ℜu` (`erf_card`).
- **Localization** (`Section13Loc`, `Section13Sqrt`): exact identity `s = 2πik − ln(c√π) − ½Log s + Log(1 + h)` (`log_identity`). Fixed point `d = −μ − ½Log(1 + d/s₀) + Log(1 + h)` gives `|v² − s₀ + μ − (μ−1)/(2s₀)| = O(μ²/ℓ²)` (`loc_estimate`). Then `sqrt_asymp` gives `x, y` to `O(μ³/λ⁵)`.
- **Enumeration** (`Section13Enum`, `Section13Generic`): exactly one zero per band for large `k`; small zeros sorted by modulus (`enum_of_count`, `enum_generic`).
- **Fresnel counting** (`Section13FresnelEdge`, `Section13FresnelCount`, `Section13FresnelOct`): `C(z)/z` (`fresCDiv`, `dslope`) and `S(z)/z³` (`fresSDiv`, removable singularity) on `[0, X]²`, `X² = 4N + 1` / `4N + 2`.
  - Right edge: both equal `½ + f cos(a − ib) − g sin(a − ib)`, `a = πy²/2`, `b = πXy` (`fresnelC_right`, `fresnelS_right`); `FresSide.right_phase` (`ℜ > 0` up to `y_s = 2 ln X/(πX)`, `|f cos| ≥ 4` beyond).
  - Top/left edges by `F(iū) = conj F(u)`; total phase `4πN` (`fresnel_count`).
  - No diagonal zeros (`cosh`/`sinh` integrals), simple zeros (`cos`/`sin(πz²/2) ≠ 0` off the axes), so `N` zeros in the octant (`octant_card`, `fresnelC_card`, `fresnelS_card`).
- **Fresnel localization** (`Section13FresnelLoc`, `Section13FresnelSqrt`):
  - zero equation `e^{−iw}(1 + h) = cπz(1 − e^{iw}B)` (`fresnelC_zero_eq`, `fresnelS_zero_eq`), with `e^{iw}B = e^{−E}(1 + h′)/(π²z²)` exactly;
  - `fres_loc_generic`: `|z² − (4k − δ) − iα(ρ) + (2/π)θ − q/z²| ≤ K/ρ⁴`, `q = 2/π² − 2i/π³`;
  - the real step (`fres_crude`, `fres_lam`, `fres_x2`, `fres_xy`, `fres_from_loc`) gives `x = λ + (α² − 4α/π + 8/π²)/(8λ³) + O((1+α)/λ⁵)`, `y = α/(2λ) + O(λ⁻³)`;
  - `fres_enum` (on `enum_generic`) enumerates.

| Item | Lean | Main tools |
|---|---|---|
| `erf` simple zero at 0; zero set symmetric under `−z, z̄, −z̄`; no axis zeros | `dlmf_7_13_i_simple_zero`, `dlmf_7_13_i_symm`, `dlmf_7_13_i_axes` | `erf z = z·∫₀¹e^{−z²s²}ds` |
| first-quadrant zeros infinite, ordered by modulus, 7.13.1–7.13.2 | `dlmf_7_13_1` (error `O(μ³λ⁻⁵)`), `dlmf_7_13_i_infinite`; first-quadrant zeros have `x < y` (`re_lt_im_of_erf_eq_zero`) | `enum_of_count`, `solCount_one`, `sol_data`, `muK_eq` |
| Table 7.13.1 (10D) | DEFERRED (numerics: needs a certified complex root finder; AzFloat has none) | |
| `erfc` zeros only in `½π < \|ph z\| < ¾π`; conj symmetry; zeros of `w` are `iz_n, iz̄_n` | `dlmf_7_13_ii_sector`, `dlmf_7_13_ii_conj`, `dlmf_7_13_ii_faddeeva` | `ℜw(ζ) > 0` (7.7.2), `\|w\| ≤ 1` (7.7.3) |
| upper-half-plane zeros infinite, ordered, 7.13.3–7.13.4 | `dlmf_7_13_3`, `dlmf_7_13_ii_infinite` | `z = −v̄`, `erfc v = 2`, `solCount_two` |
| Table 7.13.2 | DEFERRED (numerics) | |
| `C` simple, `S` triple zero at 0; the 8-fold symmetry of the zero sets | `dlmf_7_13_iii_C_zero`, `dlmf_7_13_iii_S_zero`, `dlmf_7_13_iii_C_symm`, `dlmf_7_13_iii_S_symm` | 7.4.5–7.4.6 |
| 7.13.5–7.13.7 (Fresnel zeros, DLMF's `λ`, `α`, exact index) | `dlmf_7_13_5_C`, `dlmf_7_13_5_S`: corrected `x_n` (error `O((1+α)λ⁻⁵)`), printed `x_n` up to `1/(π²λ³) = o(α²/λ³)`, `y_n` (error `O(λ⁻³)`); zeros in `0 < ph z < π/4` | `fres_enum`, `fresnelC_card`, `fresnelC_loc`, `fres_from_loc`, `fres_printed` |
| the first-quadrant zeros are the `z_n` and the `iz̄_n` | `dlmf_7_13_iii_C_quadrant`, `dlmf_7_13_iii_S_quadrant` | `fresCDiv_diag`, 7.4.6 |
| Tables 7.13.3–7.13.4 | DEFERRED (numerics) | |
| §7.13(iv) `(1+i)z_n/√π` zero of `𝓕` | `dlmf_7_13_iv` | 7.5.5 |

Notes on 7.13.5–7.13.7:
- DLMF's "first-quadrant zeros `z_n`" are the zeros in `0 < ph z < π/4`; the `iz̄_n` are first-quadrant zeros too (imprecision, errata).
- The `λ⁻³` coefficient of `x_n` in 7.13.5 is `(α² − 4α/π + 8/π²)/8`, not `α(απ − 4)/(8π)`. It was found numerically (mpmath: `(x_DLMF − x)λ³ → 1/π²` for `C` and `S`) and is now proved. DLMF's form misses `1/(π²λ³) = o(α²/λ³)`, so it holds only in the generalized sense (errata).

### §7.14 Integrals (`Azurite/Texts/DLMF/Chapter7/Section14Aux.lean`, `Section14.lean`, `Section14Erfc.lean`, `Section14Fresnel.lean`) — COMPLETE 2026-12-13

Method: no Bessel functions (DLMF's notes use 10.32.10, 10.39.2 for 7.14.4).
- 7.14.1–7.14.4_5: each integrand has an explicit antiderivative in `erf`/`erfc`. The integral is the difference of the limits at `∞` and `0+` (`integral_Ioi_eq_sub_of_deriv`).
- `erfc` bounds:
  - `|erfc z| ≤ |e^{−z²}|` for `ℜz ≥ 0` (7.7.3 via `|w| ≤ 1`);
  - `|erfc z| ≤ |e^{−z²}|/(√π ℜz)` for `ℜz > 0` (from 7.7.2), needed at `0+` when `c` is purely imaginary in 7.14.4;
  - `|erfc z| ≤ 2 + |e^{−z²}|`.
- 7.14.4 uses `G(γ, κ)(t) = erfc(γ√t + κ/√t)` (`erfcG`). The antiderivative is scaled by `2β(a − b)`, so the derivative identity is polynomial (`linear_combination`).
  - `c = 0` and `c ≠ 0` give different limits at `0+` but the same value.
  - The case `a = b` follows by continuity in `b` (dominated convergence, `laplace_erfcG_plus'`).
- 7.14.5–7.14.6: integrate by parts (`laplace_ibp_bounded`), then rescale 7.7.15–7.7.16.
- 7.14.7–7.14.8: substitute `t = u²` (`laplace_sqrt_arg`), then use complex Gaussians and the branch algebra `fres_branch`.

| Item | Lean | Main tools |
|---|---|---|
| 7.14.1 (`a ≠ 0`) | `dlmf_7_14_1` | antiderivative `(e^{2iat}erfc(bt) − e^{−(a/b)²}erfc(bt − ia/b))/(2ia)`, `w = e^{−z²} + (2i/√π)F` |
| 7.14.1, `a = 0` ("the limit is taken") | `dlmf_7_14_1_zero` (`∫erfc(bt) = 1/(b√π)`), `dlmf_7_14_1_limit` (right side → it) | `hasDerivAt_dawson_zero` (`F′(0) = 1`) |
| 7.14.2 | `dlmf_7_14_2` | antiderivative with `erfc(bt + a/(2b))` |
| 7.14.3 | `dlmf_7_14_3` | antiderivative with `erf(√(a+b)√t)`; `√(b/(a+b)) = √b/√(a+b)` |
| 7.14.4 | `dlmf_7_14_4` (`|ph a| < π/2`, including `a = 0`; all `b` with `ℜb > 0`, including `b = a`) | `laplace_erfcG_plus`, `laplace_erfcG_plus'`, `tendsto_erfcG_zero_cases`, `norm_erfc_le_div` |
| 7.14.4_5 | `dlmf_7_14_4_5` | `laplace_erfcG_minus` |
| 7.14.5–7.14.6 | `dlmf_7_14_5`, `dlmf_7_14_6` | `laplace_ibp_bounded`, `laplace_cos_sin_half_sq` |
| 7.14.7–7.14.8 | `dlmf_7_14_7`, `dlmf_7_14_8` | `laplace_sqrt_arg`, `gauss_cos_sin_sq`, `fres_branch` |
| §7.14(iii) Compendia | references only | |

### §7.15 Sums — reference only (no formulas)

### §7.16 Generalized Error Functions (`Azurite/Texts/DLMF/Chapter7/Section16.lean`) — COMPLETE 2026-12-13 (incomplete-gamma connection done with Chapter 8, `Chapter8/Section2Cont`)

| Item | Lean | Notes |
|---|---|---|
| `∫_0^x e^{−t^p} dt`, `∫_0^x e^{t^p} dt` | `generalizedErf`, `generalizedDawson` (real `p`, `Real.rpow`) | derivatives `hasDerivAt_generalizedErf`, `hasDerivAt_generalizedDawson` (`p ≥ 0`) |
| sanity: `p = 2` gives `(√π/2) erf x`, `e^{x²}F(x)` | `generalizedErf_two`, `generalizedErf_two_eq_erf`, `generalizedDawson_two`, `generalizedDawson_two_eq_dawson` | |
| sanity: `p = 1` | `generalizedErf_one`, `generalizedDawson_one` | |
| expression through `γ(a, z)` (§8.2(i)) | DONE 2026-12-13 in `Chapter8/Section2Cont`: `generalizedErf_eq_incGammaLower` (`∫₀ˣ e^{−tᵖ} = (1/p) γ(1/p, xᵖ)`), `generalizedDawson_eq_incGammaLower` (`∫₀ˣ e^{tᵖ} = (1/p) e^{−πi/p} γ(1/p, −xᵖ)`, principal value on the cut), `p > 0`, `x ≥ 0` | both are `(x/p) J_{1/p−1}(±xᵖ)` by the FTC in `x` and `incGammaJ_ibp` |

### §7.17 Inverse Error Functions (`Azurite/Texts/DLMF/Chapter7/Section17.lean`, `Section17Taylor.lean`, `Section17Series.lean`, `Section17Asymp.lean`) — COMPLETE 2026-12-13

Method:
- **7.17.1:** the real `erf` is an order isomorphism `ℝ ≃o (−1, 1)` (`erfOrderIso`), giving `inverf`; `inverfc x = inverf(1 − x)`.
- **7.17.2:** no complex analysis. `y(t) = inverf(2t/√π)` satisfies `y′ = e^{y²}`, so `y^{(k+1)} = Pₖ(y)e^{(k+1)y²}` with `Pₖ` having nonnegative coefficients. Hence `y` is absolutely monotone on `[0, √π/2)`.
  - Taylor bound plus Bernstein's ratio `remₙ(t)/tⁿ` nondecreasing (`Section17Taylor`) give convergence on the full DLMF range `|x| < 1`.
- **7.17.2_5:** from the identity `y′(1 − 2∫₀ᵗy) = 1` (i.e. `e^{−y²} = 1 − 2∫y`), by Cauchy product and uniqueness of coefficients.
- **7.17.3:** verification rather than a fixed point. `F = −ln erfc` at the approximant `Y₀` differs from `ln(1/x)` by `O(u⁴(1+|v|)⁴)`.
  - The orders `u, u², u³` cancel exactly; this is how `a₂, a₃, a₄` arise.
  - Brent–Zimmermann's alternating `erfc` remainder supplies the `erfc` expansion.
  - `F′ ≥ 2Y` gives `|inverfc x − Y₀| ≤ 461 u^{9/2}(1+|v|)⁴`.
  - This is the order of the next term (`a₅` has degree 4 in `v`), confirmed numerically with mpmath.

| Item | Lean | Notes |
|---|---|---|
| 7.17.1 | `inverf`, `inverfc`, `dlmf_7_17_1_inverf`, `dlmf_7_17_1_inverfc` | also `inverf_neg`, `inverf_strictMonoOn`, `continuousOn_inverf`, `hasDerivAt_inverf` (`(√π/2)e^{inverf²}`) |
| 7.17.2 (`\|x\| < 1`) | `dlmf_7_17_2`, first coefficients `inverfCoeff_values` (`1/3, 7/30, 127/630`) | `hasSum_absTaylor`, `inverfFam_absMono`, `inverfIFam_absMono` |
| 7.17.2_5 | `inverfCoeff` (definition by the recursion), `dlmf_7_17_2_5` | `inverfD_eq` (`eq_zero_of_hasSum_zero`), `inverfC_rec`, `inverfCoeff_eq` |
| 7.17.3–7.17.6 | `dlmf_7_17_3` (`x → 0+`, remainder `461u^{9/2}(1+\|v\|)⁴`), `inverfcU`, `inverfcV`, `inverfcA2`–`inverfcA4`; asymptotic nature `tendsto_inverfcU_mul` (`u(1+\|v\|) → 0`) | `inverfc_core`, `S_expansion`, `neg_log_erfc_growth`, `locate_of_neg_log_erfc` |

### §7.18 Repeated Integrals of the Complementary Error Function (`Azurite/Texts/DLMF/Chapter7/Section18.lean`, `Section18CF.lean`) — DONE 2026-12-13 (7.18.10–7.18.11 on 2026-12-31, in §12.7)

Method:
- **Definition:** `ierfc n z` (integer index, junk below `−1`). For `n ≥ 0` it is `(2/√π)∫₀^∞ sⁿ/n! e^{−(z+s)²} ds`, which is 7.18.2 along the ray `t = z + s`.
- **7.18.7:** one integration by parts. It drives everything else:
  - entireness and 7.18.3 by induction;
  - the recursive form of 7.18.2 by FTC along the ray (decay bound `ierfcShiftC`);
  - 7.18.4, 7.18.5, and 7.18.8 (both sides satisfy `nVₙ = zVₙ₋₁ + ½Vₙ₋₂`).
- **7.18.6:** Taylor's theorem for entire functions.
  - `dᵏ iⁿerfc = (−1)ᵏ iⁿ⁻ᵏerfc` down to index `−1`; beyond that, the derivatives of `erf` (7.10.1).
  - `iʲerfc(0) = 1/(2ʲΓ(1 + j/2))`, and `Hⱼ(0)`.
- **7.18.9:** Taylor series of `e^{z²} iⁿerfc` (derivative `−2(n+1)e^{z²}iⁿ⁺¹erfc`); its even and odd coefficients match the two Kummer series via Pochhammer–Gamma identities. No Kummer transformation is needed. The `n = −1` case is stated separately (`1/Γ(0) = 0`).
- **7.18.12:** `Hhₙ` is defined by its integral `(1/n!)∫₀^∞ tⁿ e^{−(z+t)²/2} dt` (`Hh₋₁ = e^{−z²/2}`), then the substitution `t = √2 s`.
- **7.18.13:**
  - The 7.9.3 J-fraction at `iz` is `−i·(1/(z + (1/2)/(z + 1/(z + ⋯))))`.
  - For fractions with `aₖ ≥ 0`, `bₖ = z`, `ℜz > 0`, convergence of the whole fraction forces convergence of the tails, by inverting the outer Möbius levels (`cfZ_tendsto_inner`).
  - The exact tails are `m iᵐerfc/iᵐ⁻¹erfc`.
  - A lower bound on tail convergents proves `iⁿerfc z ≠ 0` for `ℜz > 0` (`ierfc_ne_zero`), which 7.18.13 needs implicitly.
- **7.18.14:** the 7.12.1 `erfc` expansion carried through the recurrence. The coefficients satisfy the same recurrence, so the error stays exactly `O(e^{−z²}z^{−n−1−2N})` for all `z ≠ 0` in the sector.

| Item | Lean | Notes |
|---|---|---|
| definition, 7.18.1 | `ierfc`, `ierfcInt`, `dlmf_7_18_1_neg`, `dlmf_7_18_1_zero` | |
| 7.18.2 | `dlmf_7_18_2` (recursive, along `t = z + s`), `dlmf_7_18_2_closed` | `norm_ierfc_shift_le` |
| 7.18.3–7.18.5 | `dlmf_7_18_3`, `dlmf_7_18_4`, `dlmf_7_18_5` | `differentiable_ierfc` |
| 7.18.6 | `dlmf_7_18_6`, `ierfcCoeff` | `iteratedDeriv_ierfc_zero`, `ierfc_zero_eq`, `ierfcZero_neg` |
| 7.18.7 | `dlmf_7_18_7`, `ierfc_rec` | |
| 7.18.8 | `dlmf_7_18_8` (`i⁻ⁿ` as `I ^ (−n)`), `ierfc_hermite` (`(−i)ⁿ` form) | |
| 7.18.9 | `dlmf_7_18_9` (`n ≥ 0`), `dlmf_7_18_9_neg_one` | `iteratedDeriv_ierfcExp`, `ierfcExp_coeff_even`/`_odd` |
| 7.18.10 | **`dlmf_7_18_10`** (`−½π < ph z ≤ ½π` or `z = 0`) | in `Chapter12/Section7Kummer.lean`, from 7.18.11 and 12.7.14 |
| 7.18.11 | **`dlmf_7_18_11`** (every `z`) | in `Chapter12/Section7.lean` |
| 7.18.12 | `hhFn`, `dlmf_7_18_12` | |
| 7.18.13 | `dlmf_7_18_13`, `ierfcCFa`, `ierfc_ne_zero` | `hsCF_tendsto`, `cfZ_tendsto_inner`, `hsCF_exact` |
| 7.18.14 | `dlmf_7_18_14`, `ierfcAsymp` | `ierfc_asymp_bound`, `ierfcAC_rec` |

### §7.19 Voigt Functions (`Azurite/Texts/DLMF/Chapter7/Section19.lean`) — COMPLETE 2026-12-13

Method:
- **Laplace form `U + iV = ∫₀^∞ e^{−(1−ix)s − ts²} ds`** (`voigt_laplace`): write `1/(1 − iy) = ∫₀^∞ e^{−(1−iy)s} ds`, swap the integrals (`integral_integral_swap`; the integrand is dominated by a product), and evaluate the Gaussian integral with Mathlib's `integral_cexp_quadratic`.
- **7.19.3:** complete the square `ts² + (1 − ix)s = (√t s + z)² − z²` and rescale `r = √t s`; this is the definition of `erfc` directly.
- **7.19.10–7.19.11:** real and imaginary parts of the Laplace form, then `s = at`.
- **7.19.5:** dominated convergence as `t → 0+` (bound `e^{−s}`), with the value at `t = 0` from `1/(1 − ix)`.
- **7.19.8–7.19.9:** `W = √(π/(4t)) e^{z²} erfc z` satisfies `2t ∂W/∂x = (−x − i)W + i`; take real and imaginary parts.
- **7.19.4, 7.19.6, 7.19.7:** from the definitions (scaling plus `t ↦ u − t`, reflection `y ↦ −y`, heat-kernel normalization).

| Item | Lean | Notes |
|---|---|---|
| 7.19.1, 7.19.2 | `voigtU`, `voigtV` | |
| 7.19.3 | `dlmf_7_19_3` | `voigt_laplace`, `integral_heat_cexp` |
| 7.19.4 | `lineH`, `dlmf_7_19_4` (`a > 0`) | |
| 7.19.5 | `dlmf_7_19_5` (`t → 0+`) | `tendsto_voigt_integral` |
| 7.19.6 | `dlmf_7_19_6` | holds for all `t` |
| 7.19.7 | `dlmf_7_19_7` | `integral_heat` |
| 7.19.8, 7.19.9 | `dlmf_7_19_8`, `dlmf_7_19_9` | `voigtW`, `hasDerivAt_voigtW` |
| 7.19.10, 7.19.11 | `dlmf_7_19_10`, `dlmf_7_19_11` (`a > 0`) | `voigtU_eq_integral`, `voigtV_eq_integral` |

### §7.20 Mathematical Applications (`Azurite/Texts/DLMF/Chapter7/Section20.lean`) — COMPLETE 2026-12-13

§7.20(i) is references only. The §7.1 notation `Q(z) = ½ erfc(z/√2)`, `P(z) = ½ erfc(−z/√2)` is defined here (`gaussQ`, `gaussP`), since 7.20.1 is its first use.

| Item | Lean | Notes |
|---|---|---|
| §7.20(ii) tangent angle `πt²/2` | `cornu_tangent` | unit tangent `(cos(πt²/2), sin(πt²/2))` |
| §7.20(ii) `dy/dx = tan(πt²/2)` | `cornu_slope` | `y′(t)/x′(t)` |
| §7.20(ii) arc length `t` | `cornu_arcLength` | `∫₀ᵗ √(x′² + y′²)` |
| §7.20(ii) curvature `πt`, proportional to arc length | `cornu_curvature`, `cornu_curvature_eq_pi_mul_arcLength` | `(x′y″ − y′x″)/(x′² + y′²)^{3/2}` |
| 7.20.1 | `dlmf_7_20_1` (`σ > 0`), real form `normal_cdf_eq_erfc` | FTC on `Iic x` (`integral_Iic_of_hasDerivAt_of_tendsto'`) with `erfc → 0` |

### §7.22 Methods of Computation — references only (2026-12-13)

Nothing new to formalize. The two concrete statements are already proven:
- §7.22(iii), "the recursion scheme 7.18.1 + 7.18.7": `dlmf_7_18_1_neg`, `dlmf_7_18_1_zero`, `dlmf_7_18_7`.
- §7.22(iv), "Voigt functions via `erfc` of complex argument": `dlmf_7_19_3`.

The AzFloat implementation plan for the Chapter 7 functions is in `docs/azfloat_plan.md` ("Planned: the functions of DLMF Chapter 7").


## Chapter 8: Incomplete Gamma and Related Functions

### §8.2 Definitions and Basic Properties (`Azurite/Texts/DLMF/Chapter8/Section2.lean`, `Section2Cont.lean`) — COMPLETE 2026-12-13 ("`γ*` entire in `a`" done in §8.4, `differentiable_incGammaStarCont`)

Definitions already in place: `incGammaLower` (8.2.1, segment `[0, z]`, principal power; `ℜa > 0`; `Chapter7/Section11`) and `incGammaUpper` (8.2.2, horizontal ray from `z`, principal power; `z ∉ (−∞, 0]`, junk on the cut; `Chapter6/Section11`).

Method:
- **`∂_z γ`:** `γ(a, z) = z^a J_{a−1}(z)`, with `J_b(z) = ∫₀¹ tᵇ e^{−zt} dt` (`incGammaJ`, entire, `∂_z J_b = −J_{b+1}`). The FTC on `[0, 1]` gives `a J_{a−1} − z J_a = e^{−z}` (`incGammaJ_ibp`), hence `∂_z γ = z^{a−1}e^{−z}` on the slit plane.
- **`∂_z Γ`:** differentiation under the integral along the ray, every `a`. Near `z₀` in the slit plane, all `z + s` stay at distance `≥ c/2` from `0`, with `c = ℜz₀` or `|ℑz₀|` (`slitScale`, `slit_shift`). The bound uses `‖wᵖ‖ ≤ ‖w‖^{ℜp} e^{π|ℑp|}` and `xᵠ ≤ mᵠ + Mᵠ`, and `(R + s)ᵠ e^{−s}` is integrable via `integrable_of_isBigO_exp_neg`. Finally the FTC along the ray.
- **8.2.3:** `γ + Γ` has derivative `0` on the connected slit plane and equals `Γ(a)` at `z = 1` (split `GammaIntegral` at `1`).
- **General values (§8.2(ii)):** points of the Riemann surface are logarithms `w`. `γ` uses the ray `t = e^w s` with the continued power (`incGammaLowerGen = e^{aw} J_{a−1}(e^w)`), and `Γ̃ = Γ(a) − γ̃`.
  - 8.2.8–8.2.11 follow; 8.2.10 uses the reflection formula, both sides `0` at the positive integers.
  - The general values agree with the principal ones at `w = ln z`.
- **Continuation in `a`:**
  - `Γ(a, z)` is entire in `a` (dominated differentiation in `a`, bound through `|ln w| ≤ |ln|w|| + π` and `|ln x| ≤ x + 1/x`).
  - `γ` continues as `Γ(a) − Γ(a, z)`: meromorphic, simple poles at `−n` with residue `(−1)ⁿ/n!`, from `dlmf_5_2_i_residue`.

| Item | Lean | Notes |
|---|---|---|
| 8.2.1, 8.2.2 | `incGammaLower`, `incGammaUpper` (earlier chapters) | `incGammaLower_eq_cpow_mul` (`z ≠ 0`) |
| `∂_z γ`, `∂_z Γ` | `hasDerivAt_incGammaLower` (`ℜa > 0`), `hasDerivAt_incGammaUpper` (all `a`), on `slitPlane` | `hasDerivAt_incGammaJ'`, `incGammaJ_ibp` |
| 8.2.3 | `dlmf_8_2_3` (`ℜa > 0`, `z ∉ (−∞, 0]`) | DLMF's `a ≠ 0, −1, …` is the continued `γ`, see `incGammaLowerCont` |
| 8.2.4, 8.2.5 | `incGammaP`, `incGammaQ`, `dlmf_8_2_5` | |
| 8.2.6, 8.2.7 | `incGammaStar`, `dlmf_8_2_6`, `dlmf_8_2_7` (`z ≠ 0`) | at `z = 0` 8.2.6 gives junk `0`; the 8.2.7 integral is entire in `z` (`differentiable_incGammaStar_integral`) |
| §8.2(ii) prose | `differentiable_incGammaUpper_param` (`Γ(·, z)` entire), `incGammaLowerCont`, `incGammaLowerCont_eq`, `meromorphic_incGammaLowerCont`, `differentiableAt_incGammaLowerCont`, `residue_incGammaLowerCont` | "`γ*` entire in `a`": `differentiable_incGammaStarCont` (§8.4, continuation `incGammaStarCont`, `z ∉ (−∞, 0]`) |
| 8.2.8, 8.2.9 | `dlmf_8_2_8`, `dlmf_8_2_9` (on `incGammaLowerGen`/`incGammaUpperGen`), principal forms `dlmf_8_2_8_principal`, `dlmf_8_2_9_principal` | |
| 8.2.10 | `dlmf_8_2_10` (`ℜa > 0`) | `Gamma_mul_exp_sub` (reflection) |
| 8.2.11 | `dlmf_8_2_11` (`ℜa > 0`, `z ≠ 0`) | |
| 8.2.12 | `dlmf_8_2_12_lower` (`ℜa > 0`), `dlmf_8_2_12_upper` (all `a`) | |
| 8.2.13 | `dlmf_8_2_13` | |
| 8.2.14 | `dlmf_8_2_14` (`ℜa > 0`, `z ≠ 0`); entire form `incGammaJ_ode` | |

### §8.3 Graphics (`Azurite/Texts/DLMF/Chapter8/Section3.lean`) — COMPLETE 2026-12-13 (captions; the pictures are not formalizable)

| Item | Lean | Notes |
|---|---|---|
| Figs. 8.3.4–8.3.7 captions (`γ* = x^{−a}P`, `x^{−a} − γ* = x^{−a}Q`) | `dlmf_8_3_fig4`, `dlmf_8_3_fig5` | |
| Figs. 8.3.8, 8.3.14 (`Γ(a, 0) = Γ(a)`, `Γ(0.25) = 3.625…`, `Γ(2.5) = 1.329…`) | `incGammaUpper_zero`, `dlmf_8_3_fig8` (kernel evaluation of `gammaOneQuarterEncl 64`, `gammaOneQuarter64_data`), `dlmf_8_3_fig14` (`3√π/4`) | |
| Figs. 8.3.11–8.3.13 (`a = 1`, entire) | `incGammaUpper_one_left` (`e^{−z}`), `incGammaLower_one_left` (`1 − e^{−z}`), `incGammaStar_one_left` (`(1 − e^{−z})/z`) | |
| "There is a cut along the negative real axis" | `dlmf_8_3_cut_lower`, `dlmf_8_3_cut_upper` (real `a > 0`, `a ∉ ℤ`, every `x < 0`) | one-sided limits `\|x\|^a e^{±πia} J_{a−1}(x)` (`tendsto_incGammaLower_cut`), `J > 0` (`incGammaJ_ofReal_ne_zero`) |
| Monotonicity properties in the four quadrants (Erdélyi et al. §9.6) | not formalized (reference) | |

### §8.4 Special Values (`Azurite/Texts/DLMF/Chapter8/Section4.lean`) — COMPLETE (2026-12-13; second form of 8.4.15 2026-12-31)

Method:
- **8.4.7–8.4.10:** for every `z`, by the FTC with `(e^{−w} eₙ(w))′ = −e^{−w} wⁿ/n!`, along `[0, z]` for `γ` and along the ray for `Γ`.
- **The recurrence 8.8.2:** `Γ(a + 1, z) = a Γ(a, z) + z^a e^{−z}` (`incGammaUpper_add_one`, every `a`, `z ∉ (−∞, 0]`), by integration by parts along the ray. It gives 8.4.14 (upward induction from 8.4.6) and the first form of 8.4.15 (downward induction from `Γ(0, z) = E₁(z)`).
- **8.4.12:** the continuation `γ*(a, z) = z^{−a}(1 − Γ(a, z)/Γ(a))` (`incGammaStarCont`), with Lean's entire `1/Γ` (`1/Γ(−n) = 0`). It agrees with `γ*` for `ℜa > 0`, and is entire in `a` for `z ∉ (−∞, 0]` (this closes §8.2's "`γ*` entire in `a`").

| Item | Lean | Notes |
|---|---|---|
| 8.4.1 | `dlmf_8_4_1` (`ℜz > 0`, both equalities) | from `dlmf_7_11_1`; for `ℜz < 0` the first equality fails (`dlmf_7_11_1_neg`) |
| 8.4.2 | `dlmf_8_4_2` (`ℜa > 0`): the value of 8.2.7 at `0` and the limit of `γ*(a, z)` at `z = 0` | 8.2.6 itself gives junk at `0` |
| 8.4.3 | `dlmf_8_4_3` (`z ≠ 0`) | 8.2.7 with `t = u²`; `dawson` |
| 8.4.4, 8.4.5 | `dlmf_8_4_4` (`= dlmf_6_11_1`), `dlmf_8_4_5` (`= incGammaUpper_one_left`) | |
| 8.4.6 | `dlmf_8_4_6` (`ℜz > 0`, both equalities) | from `dlmf_7_11_2` |
| 8.4.7–8.4.10 | `dlmf_8_4_7`, `dlmf_8_4_8`, `dlmf_8_4_9`, `dlmf_8_4_10` (every `z`) | `hasDerivAt_exp_neg_mul_expPartialSum` |
| 8.4.11 | `expPartialSum`, `hasDerivAt_expPartialSum` | |
| 8.4.12 | `incGammaStarCont`, `incGammaStarCont_eq`, `differentiable_incGammaStarCont`, `dlmf_8_4_12` | |
| 8.4.13 | `genExpIntE` (DLMF 8.19.1), `dlmf_8_4_13` (`z ≠ 0`) | |
| 8.4.14 | `dlmf_8_4_14` (`ℜz > 0`) | `incGammaUpper_add_one` (8.8.2) |
| 8.4.15 | `dlmf_8_4_15` (first form, `z ∉ (−∞, 0]`) | second form **`dlmf_8_4_15_psi`** (`Section4Psi.lean`), from 8.19.8 |

### §8.5 Confluent Hypergeometric Representations (`Azurite/Texts/DLMF/Chapter8/Section5.lean`) — DONE 2026-12-13 except 8.5.3, 8.5.5 (DEFERRED: Kummer `U`, Whittaker `W`)

Method:
- **The series** `F(a, z) = ∑ (−z)ᵏ/(k!(a + k))` (`incGammaSeries`).
  - For `ℜa > 0`, `J_{a−1}(z) = F(a, z)` (`incGammaJ_eq_series`). This is the Taylor series of the entire `J_{a−1}` at `0` (`taylorSeries_eq_of_entire'`), with `J_b⁽ⁿ⁾ = (−1)ⁿ J_{b+n}` (`iteratedDeriv_incGammaJ`) and `J_b(0) = 1/(b+1)`.
- **Kummer's transformation for `b = 1 + a`:** `eᶻ F(a, z) = ∑ zⁿ/(a)_{n+1}` (`exp_mul_incGammaSeries`, `incGammaKummerSum`), for every `a ≠ 0, −1, …`.
  - Proof: the Cauchy product with `∑ zᵏ/k!`, and the identity `∑_{k≤n} C(n,k)(−1)ᵏ/(a+k) = n!/(a)_{n+1}` (`sum_choose_alt_div`, by Pascal's rule).
- **Off the half-plane:** `γ(a, z) = z^a F(a, z)` holds for the continued `γ` and every `a ≠ 0, −1, …` (`incGammaLowerCont_eq_series`). The proof is downward induction from `ℜa > 0`: both sides satisfy 8.8.2 (`incGammaSeries_rec`).

| Item | Lean | Notes |
|---|---|---|
| 8.5.1 | `dlmf_8_5_1` (continued `γ`, `a ≠ 0, −1, …`, `z ∉ (−∞, 0]`), `dlmf_8_5_1_principal` (principal `γ`, `ℜa > 0`, every `z`) | `kummerM_self_one_add` (`M(a, 1+a, w) = a F(a, −w)`), `kummerM_one_one_add` |
| 8.5.2 | `olverM` (13.2.3, entire `1/Γ`), `olverM_eq` (`= M/Γ(b)`), `dlmf_8_5_2` (every `a`, continued `γ*` = `incGammaStarCont`, `z ∉ (−∞, 0]`) | at `a = −n` both forms are `zⁿ` (`olverM_neg_nat`, with 8.4.12) |
| 8.5.3 | DEFERRED with 6.11.2–6.11.3 and 7.11.5: needs Kummer's `U` (13.2.6) | |
| 8.5.4 | `whittakerM` (13.14.2), `dlmf_8_5_4` (`a ≠ 0, −1, …`, `z ∉ (−∞, 0]`) | |
| 8.5.5 | DEFERRED: needs Whittaker's `W_{κ,μ}` (13.14.3, through `U`) | |

### §8.6 Integral Representations (`Azurite/Texts/DLMF/Chapter8/Section6.lean`, `Section6Ray.lean`, `Section6Stieltjes.lean`) — DONE 2026-12-13 (8.6.2, 8.6.6: 2026-12-24, gate234, `Section6Bessel.lean`) except 8.6.9, 8.6.10–8.6.12 (DEFERRED)

Method:
- **8.6.1, 8.6.8:** termwise integration of the exponential series (`integral_tsum_of_summable_integral_norm`) gives `∫_{−π}^{π} e^{iaθ} e^{z e^{iθ}} dθ = 2 sin(πa) F(a, z)` (`integral_loop_eq`), with `F` the §8.5 series.
  - 8.6.1's integrand is the even part of `e^{iat + z e^{it}}` (`integral_half_loop`).
  - 8.6.8's loop is the unit circle from `−1` (`loopIntegralUnit`), with `t^{a−1}` continued along the path; it is the principal value on the open arc (`loop_cpow_eq`).
- **8.6.3:** `s = e^{−t}` in `J_{a−1}` (`integral_comp_exp`).
- **8.6.5:** for a real `x > 0` this is the substitution `s = xt` (`incGammaUpper_ofReal_eq_ray`). `L(a, z) = ∫ e^{−zt}(1+t)^{a−1}` is holomorphic on `ℜz > 0` (`hasDerivAt_incGammaRayIntegral`), and the identity theorem (`eqOn_of_seq`) extends the real case.
- **8.6.7:** 8.6.5 with `1 + t = e^s` (`exp_mul_incGammaRayIntegral`).
- **8.6.4:** for a real `x`, Fubini with `1/(x + t) = ∫ e^{−(x+t)u} du` gives `M(a, x) = Γ(1 − a) L(a, x)` (`incGammaStieltjes_ofReal`). `M` is holomorphic on the slit plane (`hasDerivAt_incGammaStieltjes`, bound from `slit_shift`), and the identity theorem extends it to `|ph z| < π`.

| Item | Lean | Notes |
|---|---|---|
| 8.6.1 | `dlmf_8_6_1` (continued `γ`, `a ∉ ℤ`, `z ∉ (−∞, 0]`), `dlmf_8_6_1_principal` (`ℜa > 0`, every `z`) | `integral_loop_eq`, `integral_half_loop` |
| 8.6.2 | **`dlmf_8_6_2`** (`ℜa > 0`, every `z`; `Section6Bessel`) | `t = s²`, `hasSum_integral_gauss` (10.22.54 termwise) at `s = ν = a` |
| 8.6.3 | `dlmf_8_6_3` (`ℜa > 0`, every `z`) | `incGammaJ_eq_integral_exp` |
| 8.6.4 | `incGammaStieltjes`, `dlmf_8_6_4` (`ℜa < 1`, `z ∉ (−∞, 0]`) | Fubini on `(0, ∞)²` |
| 8.6.5 | `incGammaRayIntegral`, `incGammaUpper_eq_ray`, `dlmf_8_6_5` (`ℜz > 0`) | identity theorem on `ℜz > 0` |
| 8.6.6 | **`dlmf_8_6_6`** (`ℜa < 1`, `z ∉ (−∞, 0]`; `Section6Bessel`) | 10.32.10 and Fubini give 8.6.4 for `x > 0` (`integral_igK_ofReal`); identity theorem (`differentiableOn_integral_igK`) |
| 8.6.7 | `dlmf_8_6_7` (`ℜz > 0`) | |
| 8.6.8 | `loopIntegralUnit`, `loop_cpow_eq`, `dlmf_8_6_8` (continued `γ`, `a ∉ ℤ`), `dlmf_8_6_8_principal` | the loop taken as the unit circle from `−1`; DLMF's loop is any deformation of it |
| 8.6.9 | DEFERRED: general values `Γ(−a, z e^{±πi})` (`incGammaUpperGen`) on a path indented around the pole `t = 1` | |
| 8.6.10–8.6.12 | DEFERRED: Mellin–Barnes integrals; need residue sums over the poles of `Γ` and decay along vertical lines (Paris–Kaminski §3.4.3) | |
| §8.6(iii) | references only | |

### §8.7 Series Expansions (`Azurite/Texts/DLMF/Chapter8/Section7.lean`) — DONE 2026-12-13 (8.7.4: 2026-12-24, gate234; 8.7.5: 2026-12-25, gate255) except 8.7.6 (DEFERRED)

Method:
- **8.7.1:** the first form is 8.5.2 with `𝐌(1, 1 + a, z) = ∑ zᵏ/Γ(a + k + 1)` (`olverM_one_one_add`), for every `a`. The second form is `γ = z^a F` (§8.5) divided by `z^a Γ(a)`.
- **8.7.3:** 8.7.1 with `Γ = Γ(a) − γ` for the continued `γ`.
- **8.7.2:**
  - `Γ(a, x) − Γ(a, x + y)` is the integral along the segment from `x` to `x + y` (`incGammaUpper_sub_eq_segment`, FTC; the segment stays in `ℜt > 0`).
  - The binomial series of `(1 + sy/x)^{a−1}` (Mathlib `one_add_cpow_hasFPowerSeriesOnBall_zero`, `choose_sub_one_eq`) is integrated termwise; its absolute convergence comes from the radius `≥ 1`.
  - Each term is `x^{−n} e^{−x} γ(n + 1, y)`, and 8.4.7 finishes.

| Item | Lean | Notes |
|---|---|---|
| 8.7.1 | `dlmf_8_7_1` (first form, every `a`, continued `γ*`, `z ∉ (−∞, 0]`), `dlmf_8_7_1_second` (`a ≠ 0, −1, …`), `dlmf_8_7_1_principal` (principal `γ*`, `ℜa > 0`) | `olverM_one_one_add`, `incGammaStarCont_eq_div` |
| 8.7.2 | `dlmf_8_7_2` (real `x > 0`, complex `|y| < x`, every `a`, continued `γ`) | `hasSum_one_add_cpow_sub_one`, `ofReal_pos_mul_cpow` |
| 8.7.3 | `dlmf_8_7_3` (both forms, `a ≠ 0, −1, …`, `z ∉ (−∞, 0]`) | |
| 8.7.4 | **`dlmf_8_7_4`** (`a ≠ 0, −1, …`; `z ∉ (−∞, 0]`, DLMF `x > 0`; `Section6Bessel.lean`) | double series; `∑_{n+j=N} e_n(−1)/j! = 1`; 8.7.3 |
| 8.7.5 | **`dlmf_8_7_5`** (every `a`, continued `γ*`, `z ∉ (−∞, 0]`; `Section7Spherical.lean`) | power series of `e^w𝗂⁽¹⁾_n(w)` (10.39.5); the coefficient of `z^m` is a telescoping sum (`sum_ig75`); then 8.7.1. DLMF's route is 13.11.1 |
| 8.7.6 | DEFERRED: needs the Laguerre polynomials (Chapter 18), the generating function 18.12.13 and the asymptotics 18.15.14 (for convergence, `ℜa < 1/2`) | DLMF's proof: integrate 18.12.13 over `[0, 1]`, `z = t/(1+t)`, giving 8.6.5 (done) |

### §8.8 Recurrence Relations and Derivatives (`Azurite/Texts/DLMF/Chapter8/Section8.lean`) — COMPLETE 2026-12-13

All functions are the continued ones: `γ = Γ(a) − Γ(a, z)`, `γ*` (`incGammaStarCont`), and `Q = Γ(a, z)/Γ(a)`, with Lean's `Γ(−n) = 0`, so that `1/Γ` is the entire function. `P` is principal (`ℜa > 0`).

Method:
- `a/Γ(a + 1) = 1/Γ(a)` for every `a` (`mul_inv_Gamma_add_one`). With 8.8.2 this gives the `Q`- and `γ*`-recurrences for every `a`.
- Recurrences in `n` by induction.
- `n`-th derivatives via `iteratedDeriv_eqOn_of_step` on the open slit plane.
- 8.8.14 from `(1/Γ)′(0) = 1` (`hasDerivAt_inv_Gamma_zero`) and `Γ(0, z) = E₁(z)`.

| Item | Lean | Notes |
|---|---|---|
| 8.8.1 | `dlmf_8_8_1` (`a ≠ 0`; at `a = 0`, `a γ(a, z)` is a limit), `dlmf_8_8_1_principal` | |
| 8.8.2 | `dlmf_8_8_2` (= `incGammaUpper_add_one`, every `a`) | |
| 8.8.3 | `dlmf_8_8_3_upper` (every `a`), `dlmf_8_8_3_lower` (`a ≠ 0, −1`) | |
| 8.8.4 | `dlmf_8_8_4` (every `a`) | |
| 8.8.5 | `dlmf_8_8_5` (`ℜa > 0`) | via `P + Q = 1` |
| 8.8.6 | `dlmf_8_8_6` (every `a`) | |
| 8.8.7 | `dlmf_8_8_7` (`a ≠ 0, −1, …`) | |
| 8.8.8 | `dlmf_8_8_8` (`a ≠ 0, −1, …`, `a ≠ 1, …, n`) | `z^{−k}` as `/ z^k` |
| 8.8.9 | `dlmf_8_8_9` (`a ≠ 0, −1, …`) | from 8.8.7 and `Γ(a + n) = (a)ₙ Γ(a)` |
| 8.8.10 | `dlmf_8_8_10` (`a ≠ 0, −1, …`) | |
| 8.8.11 | `dlmf_8_8_11` (`ℜa > 0`) | |
| 8.8.12 | `dlmf_8_8_12` (every `a`) | |
| 8.8.13 | `dlmf_8_8_13` (every `a`) | `hasDerivAt_incGammaLowerCont` |
| 8.8.14 | `dlmf_8_8_14` (`HasDerivAt` in `a` at `0`) | `hasDerivAt_inv_Gamma_zero` |
| 8.8.15 | `dlmf_8_8_15` (`a ≠ 0, −1, …`) | |
| 8.8.16 | `dlmf_8_8_16` (every `a`) | |
| 8.8.17 | `dlmf_8_8_17` (`a ≠ 1, 2, …`) | |
| 8.8.18 | `dlmf_8_8_18` (every `a`) | via `z^b γ*(b, z) = 1 − Q(b, z)` |
| 8.8.19 | `dlmf_8_8_19` (every `a`) | |

### §8.9 Continued Fractions (`Azurite/Texts/DLMF/Chapter8/Section9.lean`, `Section9Gauss.lean`) — 8.9.1 DONE 2026-12-13; 8.9.2 DONE for real `a < 1`, complex `a` DEFERRED

Method (that of 6.9.1, the case `a = 0`):
- By 8.6.4, `z^{−a} e^z Γ(a, z) = M(a, z)/Γ(1 − a)`. With `t = x²`, `M = −G(ζ)/ζ` (`igWeight_G`) for the Cauchy transform `G` of the even weight `|x|^{1−2a} e^{−x²}` (`igWeight`), `ζ = i√z`.
- Moments `m_{2j} = Γ(j + 1 − a)`. Recurrence coefficients `λ = 1 − a, 1, 2 − a, 2, …` (`igWeight_lam`), from the closed forms `T(2n, 2k) = n! Γ(k + s) C(k, n)`, `T(2n+1, 2k+1) = n! Γ(k + 1 + s) C(k, n)` (`igT_closed`, `s = 1 − a`).
- Generic over every `SymWeight`: the S-fraction `1/(z + λ₁/(1 + λ₂/(z + ⋯)))` has the contracted canonical numerators and denominators (`sfCF_canonical`), no zero denominators off the cut (`sfCF_nonzero`), and converges to `−G(ζ)/(m₀ζ)` when `∑ 1/√λₙ = ∞` (`sfCF_converges`).
- DLMF's form is an equivalence transformation of it (`cfw_equiv`: same approximants, same zero denominators).

| Item | Lean | Notes |
|---|---|---|
| 8.9.1 | `incGammaStarCFa`, `incGammaStarCFb`, `dlmf_8_9_1` (`a ≠ −1, −2, …`, `z ∉ (−∞, 0]`, every `Mₙ = M(⌈n/2⌉, a + n, z) ≠ 0`); entire form `incGammaStarCF_converges` (value `M(1, a + 1, z)`, every `z`), `Gamma_mul_exp_mul_incGammaStarCont` (`Section9Gauss.lean`) | Gauss's fraction: contiguous relations `kummerM_contig_A`/`_B` give exact tails `τₙ = e_{n+1}M_{n+1}/Mₙ` (`gaussM_rec`); `|eₙ| ≤ 8|z|/n` (`norm_gaussE_le`), `Mₙ → e^{z/2}` (`tendsto_gaussM`, dominated convergence), tail contraction on `|u| ≤ 1/2` (`tailw_contract`), head continuity (`continuousAt_cfw`), `cfw_equiv`. The hypothesis on `Mₙ` makes the tails defined; DLMF states the identity without it |
| 8.9.2 | `incGammaCFa`, `incGammaCFb`, `dlmf_8_9_2` (real `a < 1`, `|ph z| < π`: no zero denominators, convergence) | `sfCF_converges`, `cfw_equiv`, `dlmf_8_6_4` |
| 8.9.2, complex `a` or real `a ≥ 1` | DEFERRED: the weight `t^{−a} e^{−t}` is then not positive or not integrable; Jones and Thron (1985) use the parabola theorem with uniform bounds | |

### §8.10 Inequalities (`Azurite/Texts/DLMF/Chapter8/Section10.lean`) — 8.10.1–8.10.8 DONE 2026-12-13 (8.10.5 for `n = 1, 2`); 8.10.9–8.10.13 DEFERRED

Method:
- Real forms `incGammaUpperR a x = Γ(a, x)`, `incGammaLowerR a x = γ(a, x)` (bridges `incGammaUpper_ofReal`, `incGammaLower_ofReal`), `R(a, x) = x^{1−a}e^xΓ(a, x) = x ∫₀^∞ e^{−xt}(1 + t)^{a−1} dt` (`incGammaRatio_eq`, from 8.6.5).
- 8.8.2 gives `R(a, x) = 1 + ((a − 1)/x) R(a − 1, x)` (`incGammaRatio_rec`), so DLMF's `ϑ` is `R(a − 1, x)` (`incGammaTheta`).
- Comparison with ODEs: `μ(Y − R)`, `μ = x^{a−1}e^{−x}`, has derivative `μ E(Y)`, `E(Y) = Y′ − (1 + (1 − a)/x)Y + 1`, and tends to `0` at `∞`; the sign of `E(Y)` (a rational function with signed numerator) decides the side. Same for `K = a x^{−a}e^{−x}I` (`xK′ = a − (x + a)K`) at `0⁺`, and for 8.10.2.

| Item | Lean | Notes |
|---|---|---|
| 8.10.1 | `dlmf_8_10_1` (`0 < a ≤ 1`), reverse `dlmf_8_10_1_rev` (`a ≥ 1`); `incGammaRatio_pos` | `(1 + t)^{a−1} ≤ 1` under `∫ e^{−xt}` |
| 8.10.2 | `dlmf_8_10_2` (`0 < a ≤ 1`), reverse `dlmf_8_10_2_rev` (`a ≥ 1`) | `(γ − Y)′ = x^{a−2}((a−1)/a)(e^{−x}(1 + x) − 1)`, `→ 0` at `0⁺` |
| 8.10.3 | `incGammaTheta`, `dlmf_8_10_3`, `dlmf_8_10_3_tendsto` (`ϑ → 1`, every `a`) | every `R(b, ·)` bounded on `[1, ∞)` (`incGammaRatio_bounded`, induction) |
| 8.10.4 | `dlmf_8_10_4` (`a ≤ 2`) | 8.10.1 at `a − 1` |
| 8.10.5, 8.10.6 | `padeA1`, `padeB1`, `padeA2`, `padeB2`; `dlmf_8_10_5_one`, `dlmf_8_10_5_two` (`a < 1`) | `E(A₁) = (1 − a)/(x + 1 − a)²`, `E(B₁) < 0`, `E(A₂) > 0`, `E(B₂) = 2(a−1)(a−2)(a−3)/(x D²)`; general `n` DEFERRED (DLMF gives only `n = 1, 2` explicitly) |
| 8.10.7 | `dlmf_8_10_7` (complex `ℜa > 0`, `x > 0`) | `dlmf_8_2_7` at `−x`, substitution `t = xs` |
| 8.10.8 | `incGammaI`, `incGammaK`, `dlmf_8_10_8` (`a > 0`) | `E(U) = x/(x + a + 1)²`, `E(L) = −x²/((a + 1)(x + a + 2)²)`; `a = 0` is a limit case (`aI → 1 − e^{−x}`), not stated |
| 8.10.9–8.10.12 | DEFERRED | Gautschi/Alzer bounds with `c_a`, `d_a`, `α_a`, `β_a` |
| 8.10.13 | DEFERRED | Vietoris; Ramanujan-type median inequality for `Γ(n, n)` |

### §8.11 Asymptotic Approximations and Expansions (`Section11.lean`, `Section11Lambda.lean`, `Section11Saddle.lean`, `Section11Uniform.lean`, `Section11Rays.lean`, `Section11RayContour.lean`, `Section11RayPhase.lean`, `Section11SaddleComplex.lean`, `Section11Tricomi.lean`, `Section11SaddleExt.lean`, `Section11EndRays.lean`, `Section11EndExt.lean`) — COMPLETE 2026-12-14 (all of 8.11.1–8.11.19, with DLMF's full sectors)

Method:
- (i) `Γ(a, z)` on the Riemann surface is `incGammaUpperW a w = eiP (1 − a) w` (§2.11(ii)), `= incGammaUpper` on the principal sheet (`incGammaUpperW_log`). `u_k = (−1)^k(1 − a)_k` turns 8.11.3 into 2.11.6. For real `a`, `x`, iterating 8.8.2 gives `R_n(a, x) = (u_n/xⁿ) R(a − n, x)` (`incGammaRemR_eq`), so 8.10.1 gives the sign and size of `R_n`.
- (ii) 8.11.4 is 8.5.1; the tail bound uses `|a + m| ≥ sin(δ/2)|a|` in `|ph a| ≤ π − δ` (`norm_add_natCast_ge`). 8.11.5 by 5.11.3 (`tendsto_scaledGamma`).
- (iii), (v) `G(λ) = e^{λa} J_{a−1}(λa)` solves `λG′ − a(λ − 1)G = 1`; 8.11.9 is the formal solution (`temmeC_succ_mul`); the remainder is bounded with the integrating factor `λ^a e^{−aλ}` (`temme_bound_left/right/neg`). `S_n(x) = nG(x) − 1` with `a = n` (`ramanujanS_eq`).
- Saddle: `Γ(x + 1, x)`, `γ(x + 1, x)` are the two halves of §5.11's Laplace integral (`laplace_right`, `laplace_left`) with Stirling's `aₛ` (`stirlingA_one` … `stirlingA_seven`).
- (iv) `P(a + 1, x)` as a ratio of Laplace integrals; `τ = 1 + w/√a`, uniform Taylor bounds (`laplace_shift_bound`), Gaussian closed forms.

| Item | Lean | Notes |
|---|---|---|
| 8.11.1 | `incGammaU`, `dlmf_8_11_1` | |
| 8.11.2 | `incGammaRem`, `dlmf_8_11_2`; Riemann surface `incGammaUpperW`, `incGammaRemW`, `dlmf_8_11_2_W` | |
| 8.11.3 | `dlmf_8_11_3` (`|ph z| ≤ 3π/2 − δ`, every `a`) | `dlmf_2_11_6` |
| §8.11(i) real bound | `incGammaRemR_eq`, `incGammaRemR_bound`, `abs_incGammaRemR_le` (`n ≥ a − 1`) | `incGammaRatio_le_one` |
| 8.11.4 | `dlmf_8_11_4`, `dlmf_8_11_4_principal`; generalized expansion as `a → ∞` `dlmf_8_11_4_asymp` (`IsGenAsympExpansionDLMF`, scale `z^a e^{−z}/(a)_{n+1}`) | |
| 8.11.5 | `dlmf_8_11_5`, `dlmf_8_11_5'` | second `∼` stated with `z^a a^{−a}`; DLMF's principal `(z/a)^a` equals it only when `|ph z − ph a| < π` |
| 8.11.6 | `dlmf_8_11_6` (`|ph a| ≤ π/2 − δ`, `0 < λ < 1`) | `temmeE_bound_left` |
| 8.11.7 | `dlmf_8_11_7` (`|ph a| ≤ π/2 − δ`, principal values); **`dlmf_8_11_7_sector`** (`|ph a| ≤ 3π/2 − δ`, on the Riemann surface: `a = e^w`, `z = e^{w + ln λ}`) | `lamK` = `Γ(a, λa)(λa)^{−a}e^{λa}` as a ray integral (`lamK_eq_laplaceContour`); Laplace's method at an endpoint on the ray `ph t = −(θ₀/2 + π/4)` (`endRayContour`, `endD_at`, `end_local`), compactness of `[0, π]` (`lamK_bound_pos`), coefficients `= c_k(λ)` by uniqueness (`endCoeff_eq`), conjugation (`lamK_bound`); beyond `π`: 8.19.18 (`lamK_add_two_pi_I`), the extra term is `O(e^{−c|a|})` (`lamK_bound_ext`) |
| 8.11.8, 8.11.9 | `temmeB`, `dlmf_8_11_8`, `dlmf_8_11_9` | |
| 8.11.10 | `dlmf_8_11_10` (uniform for `|y| ≤ Y`, real `a → ∞`) | erfc is `BZ.erfc` |
| 8.11.11 | `incGammaStarW` (`γ*(b, e^w)` on the Riemann surface: `incGammaStarW_log`, period `2πi` `incGammaStarW_add_two_pi_I`, real at `−x` `incGammaStarW_neg_real`), **`dlmf_8_11_11`** (uniform for `|y| ≤ Y`) | Tricomi: `x^{1−a}γ*(1−a, −x) = −cos πa + ℜ(e^{πia}Γ(1−a, xe^{πi}))/Γ(1−a)` (`incGammaStarW_neg_eq`); `e^{πia}Γ(1−a, xe^{πi})` has derivative `e^x x^{−a}` (`tricomiU_eq`) and at `x = a` is `Γ(z+1, z)` at `z = ae^{πi}` (`tricomiU_self`, `re_saddleG_bound` from 8.11.12 on `ph z = π`); `stirling_bound`, `laplace_shift_bound_pos`, `tricomi_estimate` |
| 8.11.12 | `dlmf_8_11_12` (real `z → +∞`); **`dlmf_8_11_12_complex`** (`|ph z| ≤ 2π − δ`, `gammaDiag`; `gammaDiag_log` on the principal sheet); every order: `saddleG_bound_ext` (`Γ(z+1, z)`, coefficients `saddleA s = Γ((s+1)/2) aₛ`) | Rays `ph t = −φ`, `φ = 0, 3π/8, 9π/16, 5π/8` with `dlmf_2_4_12` (`saddleRayContour`: `cos(θ − 2φ) > 0`, `cos(θ − φ) ≥ 0`), `Γ(a, e^w)` as a rotated-ray integral for fixed `a` (`incGammaUpperW_eq_rayInt`, identity theorem in `w`), coefficients by uniqueness against §5.11 (`saddleGCoeff_eq`), conjugation (`eiP_conj`); beyond `π`: `saddleG_add_two_pi_I` (8.19.18 + `Γ*`), with the expansion 5.11.4 of `1/Γ*` obtained on the way (`invStirlingC_eq`) |
| 8.11.13 | `dlmf_8_11_13` (three limits) | Stirling (`Stirling.tendsto_stirlingSeq_sqrt_pi`) at `x = 1` |
| 8.11.14, 8.11.15 | `dlmf_8_11_14`, `ramanujanS` | |
| 8.11.16 | `dlmf_8_11_16` | `aₛ` odd terms |
| 8.11.17 | `dlmf_8_11_17` | 8.11.18 at `x = −1` |
| 8.11.18, 8.11.19 | `dlmf_8_11_18` (uniform `x ≤ 1 − δ`), `ramanujanD`, `dlmf_8_11_19` | |

### §8.12 Uniform Asymptotic Expansions for Large Parameter (`Section12.lean`, `Section12Coeff.lean`, `Section12Bounds.lean`, `Section12Real.lean`, `Section12Main.lean`, `Section12Asymp.lean`, `Section12Expansion.lean`, `Section12Taylor.lean`, `Section12TaylorC.lean`, `Section12T.lean`, `Section12TAsymp.lean`, `Section12TOne.lean`, `Section12TExp.lean`, `Section12TFinal.lean`, `Section12Inverse.lean`) — started 2026-12-14

Method:
- `η` as a holomorphic function of `λ`: `η = (λ − 1)(2φ)^{1/2}`, `φ = (λ − 1 − ln λ)/(λ − 1)²` an iterated `dslope` (`etaPhi`, `φ(1) = 1/2`), on the open set `etaDom'` (`φ` off the cut, `dη/dλ ≠ 0`) containing `(0, ∞)`. Names use the `eta…` prefix (§8.11 owns `temmeC`/`temmeD`/`temmeQ`; Chapter 5 owns `temmePhi`).
- Coefficients built so that the removable singularities never appear: `h₀ = η/μ`, `q_k = (h_k − h_k(1))/η` (a `dslope` at `λ = 1` over `h₀`), `h_{k+1} = dq_k/dη`, `c_k = ∑ ε_{k−j} q_j` with `ε` the reciprocal coefficients of `γ_k = h_k(1)`; off `λ = 1` this is DLMF's recursion with `ε_k` (`etaC_succ_eq`).
- Bounds on `(0, ∞)`: off `λ = 1` every `q_k`, `h_{k+1}` is a combination of monomials `λ^a η^b μ^{−c}` in a class (`Good`: weight `2a + b − 2c ≤ 0`, positive powers of `η` only with a factor `λ`) closed under `d/dη` and `/η`; such monomials are bounded on `(0, ½] ∪ [2, ∞)`; continuity on `[½, 2]`.
- Real `a`: `dR_K/dλ = −(a/2π)^{1/2} e^{−aη²/2} η′ (h₀ ρ_K + η c_K a^{−K})` with `ρ_K = 1/Γ*(a) − ∑_{k≤K} ε_k a^{−k}`, by the telescoping identity (recursion off `λ = 1`, continuity at `1`). `V = R_K + ρ_K Γ*(a) P(a, aλ)` has `V(0+) = 0`, `V(∞) = ρ_KΓ*(a)` and an integrable derivative, so `ρ_K = O(a^{−K−1/2})`; uniqueness against 5.11.3 gives `ε_k = (−1)^k g_k` (`etaEps_eq`), using `(∑ g_k x^k)(∑ (−1)^k g_k x^k) = 1` (Stirling's series is odd, `invStirlingC_eq_alt`). Then comparison with `½ erfc(|η|(a/2)^{1/2}) + e^{−aη²/2}/(2πa)^{1/2}` on each side of `λ = 1` (`etaRem_bound`).

| Equation | Lean | Notes |
|---|---|---|
| 8.12.1 | `etaFun`, `etaPhi`, `dlmf_8_12_1` (real `λ > 0`: `η² = 2(λ − 1 − ln λ)`, sign of `λ − 1`), `dlmf_8_12_1_branch` (`η/(λ − 1) → 1`), `etaFun_sq` (complex) | |
| 8.12.2 | `dlmf_8_12_2` (`λ ≠ 1`), `deriv_etaFun_one` | |
| 8.12.3, 8.12.4 | `etaS` (`S` as a function of `λ`), `dlmf_8_12_4` (definition), `dlmf_8_12_3` (`ℜa > 0`) | |
| 8.12.5, 8.12.6 | `etaT` (`T` as a function of `λ`, real `a > 0`, `λ > 0`), `etaTW`, `negArg` (`ze^{±πi}` as `ln z ± πi`); `dlmf_8_12_5_orig` (the form before version 1.0.16, upper sign = definition), **`dlmf_8_12_5`** (both signs, `sin πa ≠ 0`), **`dlmf_8_12_6`** (every `a > 0`; `γ*(−a, −z)` is `incGammaStarW (−a) (ln z + πi)`) | recurrence 8.8.2 on the Riemann surface (`incGammaUpperW_add_one`), connection formula (`etaTW_neg_sub`), `erfc_I_mul` (7.5.1) |
| 8.12.7 | **`dlmf_8_12_7`** (real `a → ∞`, uniformly for `λ > 0`: error `O(a^{−K})` relative to `e^{−aη²/2}/(2πa)^{1/2}`); **`dlmf_8_12_7_sector`** (2026-12-14: complex `a → ∞` in `\|ph a\| ≤ π/2 − δ`, uniformly for `λ > 0`; `Section12Sector`, `Section12SectorBound`: `hasDerivAt_cRem` — the real proof with `\|e^{−aη²/2}\| = e^{−ℜa η²/2}`, compared with the real functions `½ erfc(±η(ℜa/2)^{1/2}) + e^{−ℜa η²/2}/(2πℜa)^{1/2}`; limits `tendsto_cRem_zero`/`_atTop` by 8.11.2–3 and `\|erfc z\| ≤ \|e^{−z²}\|`) | **Complex `λ`, full sector in `a` (2026-12-14): `dlmf_8_12_7_surface`, `dlmf_8_12_7_complex`** — for `\|ph a\| ≤ π − δ`, `\|a\| ≥ A₀` and every `w = ln λ` with `\|ph a + ℑw\| ≤ π` (principal `z = λa`, both sides of the cut), `\|R_K\| ≤ C\|a\|^{−K}\|e^{−aη²/2}/(2πa)^{1/2}\|`. DLMF's sector `\|ph λ\| ≤ 2π − δ` is not valid for a fixed `a`: **`dlmf_8_12_7_fails`** (`ph λ = 7π/4`, integer `a`; `docs/dlmf_errata.md`). Proof in `Section12W*.lean`, see the plan below |
| 8.12.8 | **`dlmf_8_12_8`** (real `a → ∞`, uniformly for `λ > 0`) | `dT/dλ = (a/2π)^{1/2} e^{aη²/2} η′ (Γ* h₀ − 1)` (`hasDerivAt_etaT`); remainder derivative by the telescoping identity at `A = −a` (`hasDerivAt_etaTRem`), `ρ^T_K = Γ* − ∑ g_k a^{−k}`; integration outward from `λ = 1` against `(2 ± 2η/(1 + aη²)) e^{aη²/2}` (`etaTRem_le`). **Complex `a` off the real axis (2026-12-14, `Section12WT.lean`):** `etaTc` (`T` for complex `a`, `w = ln λ`); for `ℑa ≠ 0`, `σ = −sgn ℑa`: `T = σi(S(−a, η) + (c − 1)Q(−a, −z))`, `c = 1/(1 − e^{−2σπia})` (`etaTc_eq_of_im_neg`, `etaTc_eq_of_im_pos`; reflection formula and 8.2.9); **`dlmf_8_12_8_complex`**: for `δ ≤ \|ph a\| ≤ π − δ` and `−z` principal, error `≤ C\|a\|^{−K}\|e^{aη²/2}/(2πa)^{1/2}\| + Ce^{−2π\|ℑa\|}(1 + \|e^{aη²/2}\|)`; the second term is necessary — **`dlmf_8_12_8_fails`** (`ℜa < 0`, `ℑa < 0`, `λ → 0⁺`: `T → i(c − 1) ≠ 0`, `e^{aη²/2} → 0`; `docs/dlmf_errata.md`). **Near the positive real axis (2026-12-14): `dlmf_8_12_8_near_real`** — for `\|ph a\| ≤ ¼ sin δ` and `\|ℑ ln λ\| ≤ 2π − δ` (DLMF's sector for `λ`), the pure relative bound `C\|a\|^{−K}\|e^{aη²/2}/(2πa)^{1/2}\|`. Proof (`Section12WGen`, `Section12WTRem`, `WTAnchor`, `WTRoute`, `WTZone`, `WTMain`): the path method for the remainder `R^T_K` (`etaRT`, `∂_w R^T_K = (a/2)^{1/2}π^{−1/2}e^{aφ}(ρ^T_K + (e^w − 1)c_K(−a)^{−K})`), a `RemSys` for the parameter `−a`, `ph(−a) ∈ [π − δ/2, π]`; both valleys `ψ = 0`, `ψ = 2π` are anchors with limit `0` (`limT_zero`, `limT_one`; the two signs of 8.12.5 differ by `1`, `etaTWc_sub`); routes `TGeom.zoneT`; `ℑa > 0` by conjugation (`etaTc_conj`); `etaTc_ofReal` (`= etaT` for real `a`, `λ`). Between `¼ sin δ` and `δ` use `dlmf_8_12_8_complex` with a smaller `δ` |
| 8.12.9, 8.12.10 | `etaC`, `dlmf_8_12_9`, `dlmf_8_12_10` (`λ ≠ 1`, DLMF's `(−1)^k g_k`), `dlmf_8_12_10_removable` (holomorphic on `etaDom' ⊇ (0, ∞)`) | `etaEps_eq`, `invStirlingC_eq_alt` |
| 8.12.11, 8.12.12 | `cEta` (`c_k` as a function of `η`, via the local inverse `lamFun`), `dCoeff`, **`dlmf_8_12_11`**, **`dlmf_8_12_12_zero`**, **`dlmf_8_12_12`** | `η c₀ = λ′ − 1 − η`, `η c_{k+1} = c_k′ + ε_{k+1}(1 + η c₀)`; Leibniz at `η = 0`; convergence stated on some disc |
| 8.12.13, 8.12.14 | `lamFun` (`λ(η)`, inverse function theorem), `mu_mul_deriv_mu` (`μμ′ = (1 + μ)η`), `lamCoeff_rec`, `betaQ` (exact rational `α_n`), `lamCoeff_eq_betaQ`, **`dlmf_8_12_13`**, **`dlmf_8_12_14`** (kernel `decide`) | convergence proved on some disc; DLMF's radius `2√π` (the singularities `η² = ∓4πi` of `λ(η)`) not proved |
| 8.12.15 | **`dlmf_8_12_15`** (real `a → ∞`; `c_k(0)` is `etaC k 1`); **`dlmf_8_12_15_complex`** (2026-12-14: the full sector `\|ph a\| ≤ π − δ`; `Section12Diagonal`) | real: 8.12.7 at `λ = 1`; sector: `Q(a, a) = (aG(ln a) − 1)/((2πa)^{1/2}Γ*(a))` (`incGammaQ_self_eq_complex`), `saddleG_bound_ext`, 5.11.3 and `oddSer_eq`; `dlmf_8_12_15_sector` (`\|ph a\| ≤ π/2 − δ`, from 8.12.7) |
| 8.12.16 | **`dlmf_8_12_16`** (real `a → ∞`, `sin πa ≠ 0`, both signs); **`dlmf_8_12_16_complex`** (2026-12-14: the full sector `\|ph a\| ≤ π − δ`, `σ = ±1`, `ae^{σπi}` as `ln a + σπi`; `Section12DiagonalT`) | `etaT_one`: `T(a, 0) = −Γ*(1 + aG(ln a + πi))/(2πa)^{1/2} − i/2` with `G` of 8.11.12; `saddleSum_two_mul`, `saddleA_even`; power-expansion calculus (`HasPowExpansion atTop`): `oddSer_eq` (`∑ Γ(j+1)a_{2j+1}x^j = 1 + (∑ g_k x^k)(∑ c_k(0)x^k)`, from 8.12.15 by uniqueness), `hasPowExpansion_etaT_one`; sector: `negDiag_eq` (left side `= iΓ*(a)(1 + aG(ln a + σπi))/(2πa)^{1/2}` for complex `a`), `hasPowExpansion_saddle_sector_pi` (`saddleG_bound_ext` on `\|ℑw\| ≤ 2π − δ`) |
| 8.12.17 | **`dlmf_8_12_17`** (`c₀(0), …, c₅(0)`) | `etaC_one_eq_dCoeff`, the recursion 8.12.12 and `α₂, …, α₁₂` |
| 8.12.18 | **`dlmf_8_12_18_upper`** (`Γ(a, z)`, `ℜ(z − a) ≥ 0`), **`dlmf_8_12_18_lower`** (`γ(a, z)`, `ℜ(z − a) ≤ 0`), **`dlmf_8_12_18`** (`Q`, `P`): for `\|ph z\| ≤ π/2 − δ`, `\|z\| ≥ X`, every order `m`, error `C\|z\|^{−(m+1)/2}` relative to `z^{a−1/2}e^{−z}`, uniformly in `a` (DONE 2026-12-14; `Section12Paris`, `Section12ParisInt`, `Section12ParisRem`, `Section12ParisMain`) | Derivation from Paris, arXiv:1611.00548 (source in the scratchpad), remainder proved here: `Γ(a, z) = z^a e^{−z} ∫₀^∞ e^{−(z−a)τ − zτ²/2} e^{−zh(τ)} dτ` (8.6.7), `h = e^τ − 1 − τ − τ²/2`; `γ` from 8.6.3 with `h(−τ)`. `\|e^w − ∑_{j≤m} wʲ/j!\| ≤ \|w\|^{m+1} max(1, e^{ℜw})` (`norm_cexp_sub_expPartialSum_le`), Taylor remainder of `hʲ` by majorization (`parisH_pow_sub_le`), `τ²/2 + h(±τ) ≥ τ²/4` on `[0, 1]`, `≥ τ/5` after (`paris_lower`), Gaussian moments `gaussMoment_le`; moments `∫₀^∞ τᵏ e^{−bτ − zτ²/2} dτ = k! z^{−(k+1)/2}(p_k d − q_k)` by integration by parts from 7.7.6 (`parisMoment_eq`); resummation `parisSum_eq`. The sign `∓` of the current DLMF (erratum 1.0.16) is the one proved |
| 8.12.19 | `parisChi`, `parisD`, `dlmf_8_12_19` | definitions |
| 8.12.20 | `parisA`, `parisB` for every `k` (`∑_{j≤k} (−1)ʲ S₃(k + 2j, j) p_{k+2j}`, resp. `q`; `assocStirling3` by the generating function, `parisP`, `parisQ` by the recurrence), **`dlmf_8_12_20`**; `parisAB_two` (`B₀ = 0`, `A₂`, `B₂` of Paris's table), `assocStirling3_values` (Paris's Table 1, kernel `decide`) | |
| 8.12.21 | **`dlmf_8_12_21`** (`a > 0`, `0 < q < 1`: exactly one `x > 0`) | `strictMonoOn_etaPR`, limits `0`, `1` |
| 8.12.22 | **`dlmf_8_12_22`** (every solution `x > 0` of `Q(a, x) = ½`, `a ≥ A`: `|x − (a − 1/3 + 8/(405a) + 184/(25515a²) + 2248/(3444525a³))| ≤ C a^{−4}`), `dlmf_8_12_22_isBigO` | `Section12Median`, `Section12MedianMain`: with `τ = aη`, `u = η(a/2)^{1/2}`, 8.12.7 (five terms) reads `(2a)^{1/2} e^{u²} ∫₀^u e^{−s²} = ∑ c_k a^{−k} + O(a^{−4})` (`med_Y`); a priori `|τ| ≤ M` from `|∫₀^u e^{−s²}| ≥ |u| e^{−u²}` (`abs_gaussInt_ge`); `abs_gaussInt_sub_le`, Taylor remainders of `c_k`, `λ(η)` (`taylor_bound_of_analyticAt`) and `d_{k,n}` for `k + n ≤ 3` (`dCoeff_values_low`) give `medF τ a⁻¹ = O(a^{−4})` (`med_equation`); one Lipschitz step against the polynomial solution `medTau` (`med_algebra`, quotients `medR1`, `medR2` checked by `ring`) |

#### §8.12 complex `λ` — plan (started 2026-12-14; 8.12.7 DONE 2026-12-14, 8.12.8 done off the real axis)

**Finding.** DLMF's "uniformly with respect to `λ` in `|ph λ| ≤ 2π − δ`" is false as written, even
for real `a`: numerically (mpmath) at `a = 20, 60`, `ln λ = 1.2 + 1.75πi` the ratio
`S/(e^{−aη²/2}(2πa)^{−1/2})` is `−211`, `−1.2·10⁵` instead of `c₀ ≈ 0.36 + 0.50i`. Reason: for an
integer `a`, `Q(a, z)` is entire, but the continuous `η` at `ph λ = 7π/4` is not the `η` at
`ph λ = −π/4` (`η²` differs by `4πi`), and `½ erfc(η(a/2)^{1/2}) → 1` there while `Q → 0`. The
expansion is valid for principal `z = λa` (`|ph z| ≤ π`, `ph λ = ph z − ph a`, which gives
`|ph λ| ≤ 2π − δ`), and at large `|λ|` up to `|ph z| < 3π/2`. To be recorded in
`docs/dlmf_errata.md` with a Lean counterexample once the main theorem is done.

**Target.** `∀ δ K, ∃ C A₀, ∀ a w, ‖a‖ ≥ A₀, |ph a| ≤ π − δ, |ph a + ℑw| ≤ π`:
`‖R_K(a, w)‖ ≤ C ‖a‖^{−K} ‖e^{−aφ(w)}/(2πa)^{1/2}‖`, with `w = ln λ`, `φ(w) = e^w − 1 − w`.

**Set-up** (`θ = ph a`, `A = ‖a‖`, `ψ = θ + ℑw = ph z`, `x = e^{ℜw}`, `p = x e^{iψ} = z/A`,
`s = sin θ`, `c = cos θ`): `F = ℜ(aφ)/A = x cos ψ − c(1 + ln x) + (ψ − θ)s`,
`S = (a/2π)^{1/2} ∫_w^{∞₀} e^{−aφ}(1/Γ* − η′)`, and
`∂_w R_K = −(a/2)^{1/2} π^{−1/2} e^{−aφ} (ρ_K + (e^w − 1) c_K a^{−K})`.
A path from `w` on which `F ≥ F(w)`, ending in a ray where `R_K → 0`, gives
`‖R_K(w)‖ ≤ C A^{1/2−K} e^{−AF(w)}`; one extra term gives `A^{−K}`. Moves in the `w`-plane
(`x`, `ψ` coordinates) are monotone when: right `x cos ψ ≥ c`; left `≤`; up `x sin ψ ≤ s`; down `≥`.

**Final rays** (anchors), `θ ≥ 0` (`θ < 0` by conjugation):
* `FR`: right at `|ψ₁| ≤ π/6`, `x₁ cos ψ₁ ≥ max(c, κ)`; `R_K → 0`.
* `FR1`: right at `ψ₁ = 2π` (`θ ≥ π/4`), `R_K → −e^{2πia}`, negligible when `F(w) ≤ 2πs − m`.
* `FL`: left (`θ ≤ π/4`, `x₁ cos ψ₁ ≤ c`); `FU`: up at `x₁ ≤ κ = ½ min(sin π/4, sin δ)` (`θ ≥ π/4`).
  `FU` needs `η`, `c_k` on the left half-plane `ℜw < 0` (all `ℑw`).

**Routes** (`ψ* = arcsin(s/x)`):
* `x ≤ κ` (or `x ≤ ½` when `θ ≤ π/4`): `FU` / `FL`.
* `ψ ≤ 0`: up-arc to `ψ = 0`; then `FR` if `x ≥ max(c, κ)`, else left (`FL`, or to `x = κ` and `FU`).
* `ψ > 0`, `ℜp ≥ c`, `ℑp ≥ s`, or `ℜp ≤ c`, `ℑp ≥ s`, `c < 0`: down-arc to `ψ*`, right to `x = 2`,
  down-arc to `arcsin(s/2)`, `FR`. For `x ≥ 2` only the last arc.
* `ℜp ≤ c`, `c ≥ 0`: left (`FL`, or to `κ` and `FU`).
* `ℜp ≥ c`, `ℑp ≤ s`, `cos ψ ≥ 0`: right to `x = 2`, down-arc if `2 sin ψ ≥ s`, `FR`.
* `c < 0`, `ψ ≥ π/2`, `ℑp ≤ s` (and `x ≥ 2`, `ψ ≥ π − ψ*` for `θ ≥ π/4`): up-arc to `ψ = 2π`, `FR1`
  (`F ≤ (1 + π/2)s` there).
Weights: `|(e^w − 1)c_K| ≤ M(1 + x)^{1/2}` on `|ℑw| ≤ 2π − δ₁` (weight `≤ −1` of the monomials of
`qRep`), `≤ M(1 + |w|)^N` on `ℜw ≤ −U`.

**As carried out** (differences from the plan above): the weight is avoided for `e^u ≥ 2` by one
move along the horizontal line in the plane of `p = z/|a|` (the curve `w + ln(1 + t/p)`,
`d/dt ℜ(aφ) ≥ |a|/2`; `hp_step`), which leads to the circle `|p| = 2` or to a point with
`ℜp ≥ 2|ℑp| + 2`; in the zone `e^u ≤ 2` the weights are bounded and each segment only needs
`Fr ≥ Fr(start)`. Regimes: `cos θ ≥ ½` (anchors left, right) and `cos θ < ½` (`sin θ ≥ σ = ½ sin δ`;
anchors up at `e^u ≤ κ = σ/4`, right, and `ph z = 2π`). No integrals: every estimate along a path
is a comparison with an explicit majorant (`path_core`). `ph a < 0` by conjugation
(`etaRW_conj`). Files: `Section12W` (`η` on `Ω`), `WBranch`, `WCoeff` (`teleW`), `WBounds`,
`WRem`, `WPath`, `WHp`, `WLimQ`, `WLim`, `WAnchor`, `WRoute`, `WRoute2`, `WZone`, `WConj`,
`WMain`, `WCounter`.

**8.12.8 (`T`):** done off the real axis (`Section12WT.lean`, reduced to 8.12.7 at `−a`) and near
the positive real axis on the whole strip `|ℑw| ≤ 2π − δ` (`dlmf_8_12_8_near_real`; the generic
framework `RemSys` of `Section12WGen.lean` with routes `TGeom`). Paris's expansion 8.12.18–8.12.20 is done (2026-12-14).

**8.12.7 beyond principal `z`** (DONE 2026-12-14 for `|λ| ≥ 2`; `Section12WSheet.lean`):
**`dlmf_8_12_7_sheet`** — for `0 ≤ ph a ≤ π − δ` (`δ ≤ π/6`), `|λ| ≥ 2`, `ph z = ph a + ℑ ln λ ≥ π`,
`ℑ ln λ ≤ 2π − δ`: `|S + e^{2πia} − e^{−aη²/2}/(2πa)^{1/2} ∑_{k<K} c_k a^{−k}| ≤
C|a|^{−K}|e^{−aη²/2}/(2πa)^{1/2}|` (for `ph a ≤ 0`, `ph z ≤ −π`: `e^{−2πia}`). So beyond the
principal sheet the expansion holds up to the constant `−e^{2πia}`, and 8.12.7 itself holds there
exactly where `e^{2πia}` is of the size of the error term (`dlmf_8_12_7_sheet_valid`); for large
`|λ|` that is `ph z < 3π/2`. Real `a` included (positive integers: `S = −1 + ⋯`, the
counterexample of the errata). Proof: `R_K + e^{2πia}` is a `RemSys` (`RemCtx.remSys`) with limit
`0` on the rays with `ph z ≈ 2π` (`lim_right_sheet`); routes `sheet_zone` (`ghp_step` on the sheet
`k = 1`, arcs on `|p| = 2`; for `ph a < δ` the refined move `ghp_step'`, `sheet_high_near`).
Checked numerically first (mpmath, 90 points, adaptive precision). **Still open (optional):** the
zone `|λ| < 2` beyond the principal sheet, where `R_K` is close to `0` or to `−e^{2πia}` depending
on the region.

**Stages.** A: `φ`, domain `Ω = {|ℑw| < 2π} ∪ {ℜw < 0}`, `η` on `Ω` (`etaW`, square root of
`2φ/w²` by `exists_primitive_of_simplyConnected`), link to `etaFun`. B: `c_k` on `Ω` from `qRep`,
bounds. C: `S`, `R_K`, derivative. D: limits on the final rays (`Γ(a) − Γ(a, e^W)` as integrals
along left and up rays, `E ≈ √2 e^{w/2}` on the right, `E = −(2φ)^{1/2}` on the left). E: segment
lemma, integral bounds. F: routes, main theorem, conjugation, bridge to `Q(a, z)`, erratum with
counterexample. `T` (8.12.8) afterwards.

### §8.13 Zeros (`Section13.lean`, `Section13Zeros.lean`, `Section13AZeros.lean`, `Section13K.lean`, `Section13Double.lean`, `Section13Cert.lean`, `Section13Table.lean`) — COMPLETE 2026-12-14

- `γ*(a, x)` for real `a`, `x` is `gStar` (the series 8.7.1, entire in both); `incGammaStarCont`
  is only `γ*` off the cut. `rG = 1/Γ` (Lean's `Γ(−n) = 0`), `rG_sign` (`(−1)^{m+1}` on
  `(−m − 1, −m)`), `hasDerivAt_gStar` (`x ∂ₓγ* + aγ* = e^{−x}/Γ(a)`), `gStar_eq_rG_mul_gG`
  (`γ* = gG/Γ(a)`, `gG = ∑ (−x)ᵏ/(k!(a + k))`), `gStar_neg_nat` (8.4.12), `gStar_eq_kM`
  (`γ* = x^{−a} − K(a, x)/Γ(a)`, `K = ∫₀^∞ e^{aσ − xe^σ}dσ`, from 8.6.7).
- §8.13(i) by the integrating factor: `∂ₓ(x^a γ*) = x^{a−1}e^{−x}/Γ(a)` on `x > 0` and
  `∂ₓ((−x)^a γ*) = −(−x)^{a−1}e^{−x}/Γ(a)` on `x < 0` have constant signs, so each half-line has
  at most one zero; the signs of `γ*` at `0`, `+∞`, `−∞` decide.
- §8.13(iii)(b): for `x > 0`, `a ∈ (−2n, 1 − 2n)`, `Φ = ln(Γ(a, x)/Γ(a))` is strictly concave
  (`ln(1/Γ(a)) = ∑_{i≤2n} ln|a + i| − ln Γ(a + 2n + 1)`; the poles give curvature `≤ −8`,
  `(ln K)'' ≤ K''/K ≤ 7` by splitting the integral at `σ = 1`). `x_n^* = sup` of the `x` with a
  nonpositive value on the interval, attained by compactness (`exists_doubleZero`).
- Table 8.13.1: certified with exact rational partial sums (`serQ`, 45 terms, kernel `decide`)
  and explicit tails; enclosures of width `4·10⁻⁸` in `a`, `10⁻⁹` in `x` (`Section13Table`). Three
  entries are within `10⁻⁷` of a rounding boundary (`a₁^*`, `x₄^*`, `a₆^*`); all six rows are
  correct to 5D.

| Equation | Lean | Notes |
|---|---|---|
| §8.13(i) | **`dlmf_8_13_i_nonneg`** (`γ* > 0` for `a ≥ 0`), **`dlmf_8_13_i_a`** (`1 − 2n < a < 2 − 2n`: exactly one real zero, negative), **`dlmf_8_13_i_b`** (`−2n < a < 1 − 2n`: exactly two, `x₋ < 0 < x₊`), **`dlmf_8_13_i_mono`** (`x₋(a)` decreasing on `(−1, 0)`), `dlmf_8_13_i_neg_nat` (`γ*(−n, 0) = 0`) | stated as the full zero sets |
| 8.13.1 | **`dlmf_8_13_1`** (`1 + 1/a < x₋(a) < ln\|a\|`) | `gG` monotone in `a` and in `x`; `b ln(1/b) < 1 − b` |
| §8.13(ii) | — | references only (Temme 1995a) |
| §8.13(iii)(a) | **`dlmf_8_13_iii_a`** (`x < 0`: two zeros in each `(−2n, 2 − 2n)`); `gStar_param_zero_neg` (exactly one in each `(−m − 1, −m)`), `gStar_param_zero_mem` | `gG(·, x)` strictly decreasing between poles |
| §8.13(iii)(b) | **`dlmf_8_13_iii_b`**, `dlmf_8_13_iii_b_of`, `doubleZero_props` (for `doubleZeroA n`, `doubleZeroX n`): two zeros for `0 < x < x_n^*`, the double zero at `x_n^*` (`γ*(·, x_n^*) ≥ 0`), none beyond; `gStar_param_zero_pos_mem` (for `x > 0` all zeros are in these intervals) | the coalescence; the complex trajectories for `x > x_n^*` (Kölbig) not formalized |
| §8.13(iii)(c) | **`dlmf_8_13_iii_c`** (`x = 0`: zeros `a = −1, −2, …`) | |
| Table 8.13.1 | **`dlmf_table_8_13_1`** (`n = 1, …, 6`, `\|err\| < 5·10⁻⁶`); `doubleZero_1`, …, `doubleZero_6` (the enclosures) | `doubleZero_cert` |

### §8.14 Integrals (`Section14.lean`, `Section14Hyp.lean`) — COMPLETE 2026-12-14

- One Fubini lemma `laplace_fubini` (`∫₀^∞ x^{α−1} ∫_U w(u)e^{−σ(u)x} du dx = Γ(α) ∫_U w σ^{−α}`) on
  `Γ(b, x) = x^b ∫₀^∞ (1 + t)^{b−1} e^{−x(1+t)} dt` (8.6.5) and `γ(b, x) = x^b ∫₀¹ u^{b−1} e^{−xu} du`
  gives the two master formulas `mellin_incGammaUpper` (`Γ(a + b) ∫₀¹ v^{a−1}(1 + sv)^{−a−b} dv`, after
  `t = 1/v − 1`) and `mellin_incGammaLower` (`Γ(a + b) ∫₀¹ u^{b−1}(s + u)^{−a−b} du`); 8.14.1–8.14.4 are
  elementary integrals of these.
- `F(a, b; c; z)` is Mathlib's `₂F₁` (series, `|z| < 1`). Euler's integral `eulerHypF` (15.6.1 for
  `F(1, α; 1 + β; z)`) equals it on the disk (`eulerHypF_eq`, binomial series 1.10.4 + Beta integral,
  termwise) and is holomorphic in `ℜz < 1` (`differentiableOn_eulerHypF`).
- For `ℜs ≤ −1/2`, `s/(1 + s)` in 8.14.6 lies outside the unit disk, so DLMF's `F` there is the
  analytic continuation; `dlmf_8_14_6` holds for every `F` holomorphic in `ℜz < 1` agreeing with
  `₂F₁` on the disk (identity theorem; `exists_hyp_continuation`).

| Equation | Lean | Notes |
|---|---|---|
| 8.14.1 | **`dlmf_8_14_1`** (`γ(b, x)/Γ(b) = x^b γ*(b, x)`, `incGammaStarCont`, all `ℜb > −1`; `b = 0` needs no special case), `dlmf_8_14_1_pos` (`γ(b, x)/Γ(b)` literally, `ℜb > 0`) | from 8.14.2 |
| 8.14.2 | **`dlmf_8_14_2`** (`a, b ≠ 0`), `dlmf_8_14_2_b_zero` (limiting value `ln(1 + a)/a`), `dlmf_8_14_2_a_zero` (`a = 0`, allowed by `ℜa > −1`: `Γ(b + 1)`) | master formula with exponent `1` |
| 8.14.3 | **`dlmf_8_14_3`** | `ℜb > 0` is forced |
| 8.14.4 | **`dlmf_8_14_4`** | |
| 8.14.5 | **`dlmf_8_14_5`** (`γ(b, x) = Γ(b) − Γ(b, x)`, `incGammaLowerCont`, all `b ≠ 0, −1, −2, …`), `dlmf_8_14_5_pos` (`ℜb > 0`, literal `γ`) | induction via `γ(b + 1, x) = bγ(b, x) − x^b e^{−x}` and `hyp_one_contiguous` |
| 8.14.6 | **`dlmf_8_14_6`** (full `ℜs > −1`, continued `F`), `dlmf_8_14_6_series` (`ℜs > −1/2`), `exists_hyp_continuation` | |
| further references | — | Apelblat, Erdélyi, G&R, Marichev, Oberhettinger, Prudnikov: references only |

### §8.15 Sums (`Section15.lean`, `Section15Hurwitz.lean`) — DONE 2026-12-14 (8.15.2 for `ℜa < −1`)

- 8.15.1 is the power-series identity `F(a, λx) = ∑ₖ xᵏ(1 − λ)ᵏ/k! F(a + k, x)` for
  `F = incGammaSeries` (8.7.1), proved by summing an absolutely convergent double series along
  antidiagonals (binomial theorem); valid for every `a ≠ 0, −1, …`.
- 8.15.2 (added in DLMF 1.1.3). DLMF's sketch uses residues; the proof here is real-variable:
  - `hurJ_eq`: `∫₀^∞ (z + t)^{a−1} e^{−ct} dt = e^{cz} c^{−a} Γ(a, cz)` for imaginary `c`. Proved from 8.6.5
    at `ℜc > 0` and real `z`, then `ℜc ↓ 0` by dominated convergence, then the identity theorem in `z`.
  - One integration by parts (`hurJ_by_parts`) makes each term `O(k⁻²)`.
  - The `k`-sum then goes under the integral, using the Fourier series of `B₂` (Mathlib
    `hasSum_one_div_nat_pow_mul_fourier`).
  - `em_hasSum`: Euler–Maclaurin to second order with the periodic `B₂(frac(h − t))` (piecewise FTC
    on `[0, h]`, `[h + n, h + n + 1]`).
- Restriction: `ζ(−a, w)` is taken as the series 25.11.1 (`hurwitzZetaSeries`), so `ℜa < −1`. DLMF
  covers the remaining `a` (and `z`) by analytic continuation, which needs the continuation of
  `ζ(s, w)` (§25.11). That is DEFERRED to Chapter 25. `ℜz > 0` throughout.

| Equation | Lean | Notes |
|---|---|---|
| 8.15.1 | **`dlmf_8_15_1`** (`ℜa > 0`, `x > 0`, all `λ ∈ ℂ`), `dlmf_8_15_1_cont` (`a ≠ 0, −1, …`, `γ = Γ(a) − Γ(a, ·)`, `λ ∉ (−∞, 0]`), `incGammaSeries_mul_eq` | `tsum_tsum_eq_tsum_antidiagonal` |
| 8.15.2 | **`dlmf_8_15_2`**, `dlmf_8_15_2_hasSum` (`ℜa < −1`, `ℜz > 0`, `h ∈ [0, 1]`); `hurwitzZetaSeries` (25.11.1) | DEFERRED: other `a` by continuation of `ζ` |
| further references | — | Nemes (2017a), Reynolds–Stauffer (2021), Prudnikov et al.: references only |

### §8.16 Generalizations — references only (nothing to formalize)

### §8.17 Incomplete Beta Functions (`Section17.lean`, `Section17Hyp.lean`, `Section17Line.lean`, `Section17CF.lean`) — COMPLETE 2026-12-14

- Real setting as in DLMF (`a, b > 0`, `0 ≤ x ≤ 1`): `incBeta` (8.17.1), `regIncBeta` (8.17.2), `betaR`
  (8.17.3, Gamma form; `betaR_eq_incBeta_one` = 5.12.1).
- Recurrences: from two identities, `incBeta_eq_add` and `incBeta_parts` (integration by parts),
  plus the Beta shifts. Equations involving `I_x(a − 1, ·)` or `I_x(·, b − 1)` assume `a > 1` resp.
  `b > 1` (DLMF: "straightforward to continue").
- Hypergeometric forms are stated in ℂ with Mathlib `₂F₁`.
  - 8.17.9 at `x ≥ 1/2` has `x/(x − 1) ≤ −1`, outside the unit disk. It is stated for any `F`
    holomorphic in `ℜz < 1` agreeing with `₂F₁` on the disk (as 8.14.6), via Euler's integral
    `eulerHypF` (§8.14). `dlmf_8_17_9_series` covers `x < 1/2`.
  - 8.17.8 via the substitution `t = xv/(1 − x + xv)` and `eulerHypF`.
  - 8.17.7 by termwise integration of the binomial series.
- 8.17.10 (not proved by DLMF; Temme). Parametrized `s = c + it`. Expanding `1/(s − x) = ∑ xᵏ/s^{k+1}`
  makes each term the vertical-line Beta integral 5.12.8 (`fourierBeta_eq`); the resulting series is
  8.17.8's.
- 8.17.22–23 (`Section17CF.lean`): this is Gauss's continued fraction for `F(a + b, 1; a + 1; x)`,
  via exact tails `τₙ = dₙ g_{n+1}/gₙ` with `gₙ = F(a + b + ⌊n/2⌋, ⌈n/2⌉; a + n; x)`.
  - Gauss's contiguous relations are proved coefficientwise and give `cfG_rec`.
  - Since `dₙ → −x/4`, 8.9.1's "tails → 0" argument does not apply. Instead, positivity and a
    coefficient comparison give `g_{n+1}/gₙ ≤ Rₙ → 2`. This puts the tails in `[−(1 − s), 0]`
    (`s = 1/4 + (1 + x)/8`), where the tail maps contract.
  - Proved for `0 ≤ x < 1`.
- ERRATUM: the convergent-ordering claim (4m, 4m+1 below; 4m+2, 4m+3 above) is false;
  `dlmf_8_17_23_order_fails` (`a = 1`, `b = ½`, `x = ½`, `C₂ < I`). See docs/dlmf_errata.md.

| Equation | Lean | Notes |
|---|---|---|
| 8.17.1–8.17.3 | `incBeta`, `regIncBeta`, `betaR`, `betaR_eq_incBeta_one`, `betaR_pos` | |
| 8.17.4 | **`dlmf_8_17_4`** | `t ↦ 1 − t` |
| 8.17.5 | **`dlmf_8_17_5`** (`1 ≤ m ≤ n`, `x ∈ [0, 1]`) | downward induction via 8.17.18 |
| 8.17.6 | **`dlmf_8_17_6`**, `incBeta_half_quad`, `betaR_self` (duplication) | `u = 4t(1 − t)` |
| 8.17.7 | **`dlmf_8_17_7`** (`0 ≤ x < 1`) | termwise |
| 8.17.8 | **`dlmf_8_17_8`** (`0 ≤ x < 1`), `integral_mobius` | |
| 8.17.9 | **`dlmf_8_17_9`** (continued `F`, `0 ≤ x < 1`), `dlmf_8_17_9_series` (`x < 1/2`), `eq_eulerHypF_of_agree` | |
| 8.17.10 | **`dlmf_8_17_10`** (`0 < x < c < 1`) | geometric expansion + 5.12.8 |
| 8.17.11–8.17.21 | **`dlmf_8_17_12`** … **`dlmf_8_17_21`** (`c = a + b − 1`, `x' = 1 − x` inlined) | |
| 8.17.22–8.17.23 | **`dlmf_8_17_22`** (`0 ≤ x < 1`), **`dlmf_8_17_23`**, `ibA`, `ibB`, `ibD`, `cfG`, `cfG_rec`, `ibCF_converges`; ERRATUM `dlmf_8_17_23_order_fails` | convergent ordering false |
| 8.17.24 | **`dlmf_8_17_24`**, `dlmf_8_17_24_hasSum` (`m, n ≥ 1`, `0 ≤ x < 1`) | from 8.17.8 |
| §8.17(vi) | — | Hansen reference only |

### §8.18 Asymptotic Expansions of `I_x(a, b)` (`Section18.lean`, `Section18Large.lean`, `Section18Sym.lean`, `Section18Gen.lean`) — (i), (ii) DONE 2026-12-14; (iii) DONE 2026-12-14 (8.18.9 leading order); (iv) DONE 2026-12-14 (8.18.14 leading order, uniformly in `b ∈ (0, ∞)`)

- §8.18(i) (`Section18.lean`): `n` integrations by parts give an exact identity with remainder
  `Γ(a + b)/(Γ(a + n)Γ(b − n)) Jₙ`, `Jₙ ≤ M x^{a+n}/(a + n)` (`regIncBeta_expand`; entire `1/Γ` = `rG`).
- §8.18(ii) (`Section18Large.lean`): the Laplace form and Taylor expansion of `f(s) = ((1 − e^{−s})/s)^{b−1}`
  at `ξ`. The uniform remainder bound comes from Cauchy estimates for the holomorphic extension
  `G(z)^{b−1}`, `G = ∫₀¹ e^{−zu} du`, `ℜG > 0` on `|ℑz| < 1/2`.
  - 8.18.3 is proved for `n ≥ 1`. For `b < 1` and `n = 0` the uniform statement fails, since
    `d₀ = ((1 − x)/ξ)^{b−1} → ∞` as `x → 0`; DLMF does not state the range of `n`.
  - 8.18.6 is proved on `|t − ξ| < 1/2`.
- §8.18(iii)–(iv) (`Section18Sym.lean`, `Section18Gen.lean`), started 2026-12-14: `x₀`, `η`, `c₀`, `ζ`,
  `h₀` are defined, 8.18.10 and 8.18.15 have unique solutions, and the limiting values 8.18.12 and
  8.18.17 are proved from cubic expansions of both sides (the 8.18.17 proof shows `ζ → μ`, then
  `(ζ − μ)/u → −√(1 + μ)`, `u = (1 + μ)(x − x₀)`, then the second-order ratio).
  - 8.18.9 (`Section18SymBound.lean`, `Section18SymExp.lean`) is proved to leading order: the `k = 0`
    term with remainder `O(E N^{−3/2})`, `E = (x/x₀)^a((1 − x)/(1 − x₀))^b`, uniformly for
    `x ∈ (0, 1)`, `x₀ ∈ [δ, 1 − δ]`. DLMF gives no formula for `c_k`, `k ≥ 1` (it cites Temme), so
    the higher terms are not stated. The proof uses no Stirling formula. `R = I − ½erfc − Ec₀/√(2πN)`
    has `dR/dx = Eη′(τη/(x − x₀) − D/√(2πN))` with a constant `τ` and
    `D = c₀′ − β(1 − ηc₀) = O(η)`. The normalization `R(0+) = R(1−) = 0` gives `τ = O(1/N)`, and
    comparison with `A·½erfc(|η|√(N/2)) + B·E` bounds `R`. The coefficient bounds: near `x₀`
    (`|x − x₀| ≤ δ⁴/64`) a fourth-order expansion of `ψ` and the 51-term polynomial identity
    `symH_eq` (`β = c₀′(0) = 1/12 − 1/(12x₀(1 − x₀))`); away from `x₀`, `|η| ≥ |x − x₀|` and
    `x(1 − x)|η| ≤ 1`.
  - 8.18.14 (`Section18GenExp.lean`) is proved to leading order for `μ = b/a ≥ δ`, with
    remainder `O(E a^{−3/2})`. With `λ = ζ/μ`, the `ζ` of 8.18.15 satisfies
    `η₈.₁₂(λ) = −√((1 + μ)/μ) η₈.₁₈(x)` (`genZeta_link`), so `Q(b, aζ) = Q(b, bλ)` has the erfc term
    and exponential factor of 8.18.9, and `h₀ = c₀^{8.12}(λ) − √(μ/(1 + μ)) c₀^{8.18}(x)`
    (`genH0f_eq`). The theorem is then 8.18.9 minus 8.12.7.
  - 8.18.9 uniformly in `x₀ ∈ (0, 1)` (`Section18SymUnif.lean`, `dlmf_8_18_9_uniform`): remainder
    `≤ C E m^{−3/2}`, `m = ab/(a + b)`, for `m ≥ A₀`; this is what covers `μ → ∞`. In the scaled
    variable `z = (x − x₀)/S` and with `y = ηs/(x − x₀)`, `y² = αℓ(αz) + pℓ(−pz)`
    (`ℓ(u) = 2(u − ln(1 + u))/u²`), and the coefficient bounds are `|1 − y| ≤ M|z|y`,
    `|T̃y³ − 1| ≤ M|z|³y³` with an absolute `M` (`symC0_bound_unif`: `|c₀| ≤ M/s`,
    `|c₀′ − β(1 − ηc₀)| ≤ (M/s³)|η|`). Near `z = 0` this is `symH_eq` again; elsewhere
    `y² ≥ 1/(1 + |z|)` (`symPsi_le_scaled`).
  - `b ≤ a` (`Section18Core.lean`, `Section18Small.lean`, `dlmf_8_18_14_small`): for all `0 < b ≤ a`
    and `x ∈ (0, 1)` (no largeness of `a`, no Stirling formula),
    `|I − Q(b, aζ) + P E h₀| ≤ 423489 P E (b/a)/a`, `P = (2πb)^{−1/2}/Γ*(b)`. With `W = b^b e^{−b}/Γ(b)`
    (`W/b = P`) and `R = I − Q + (W/b)E h₀`: `dR/dx = E/(x(1 − x))(τ̂ + WΘ/a)` (`hasDerivAt_smRem`),
    `Θ = x(1 − x) d(h₀/μ)/dx`. The core estimate `smCore` gives `|h₀/μ| ≤ 45`,
    `|Θ − μ/(12σ³)| ≤ 141163|q|` (`q = 1 − (1 + μ)x`) uniformly in `μ ∈ (0, 1]`; then
    `V = R − κI` has `|V′| ≤ c|E′|`, `c = 141163W/a²`, the limits at `x = 0, 1` give `|κ| ≤ 2c`, and
    the Chernoff bounds `I ≤ E` (`x ≤ x₀`), `1 − I ≤ E` (`x ≥ x₀`) give `|R| ≤ 3cE`.
    - `smCore` is a barrier argument on `Λ(q) = Υ(w)` (8.18.15 in `q`, `w = ζ − μ`): the explicit
      `G = Λ(w/(σ(1 − wH))) − Υ(w)`, `H = h* + κ₁w ± 10w²`, is monotone because its derivative has
      the sign of `S = ±10w²(2(μ + w) + J) − B(w)`, `|B| ≤ w²(μ + |w|)`. No expansion of the
      implicit function is used.
    - `dζ/dx` comes from the inverse function theorem (`hasDerivAt_genZeta`).
  - All `b` (`dlmf_8_18_14_uniform`): error `≤ C P E (μ/√(1 + μ))/a` for `a ≥ A₀`, `b > 0`,
    `x ∈ (0, 1)`. The factor `μ/√(1 + μ)` is the size of `h₀` (`O(μ)` as `μ → 0`, `≍ √μ` as
    `μ → ∞`); DLMF's "uniformly for `b ∈ (0, ∞)`" is read as: the remainder is `O(1/a)` relative
    to this size.
- §8.18(v) (8.18.18, inverse function): reference only.

| Equation | Lean | Notes |
|---|---|---|
| 8.18.1 | **`dlmf_8_18_1`** (`∃ C, ∀ a > 0`, remainder `≤ C·Γ(a + b)x^a(1 − x)^{b−1}/Γ(a + n + 1)`), **`dlmf_8_18_1_exact`** (`b ∈ ℕ`, `n ≥ b`), **`dlmf_8_18_1_large_b`** (`b → ∞`, with 8.17.4), `regIncBeta_expand`, `ibJ_parts`, `ibJ_bound` | |
| 8.18.2 | `ξ = −ln x` inlined | |
| 8.18.3 | **`dlmf_8_18_3`** (`n + 1` terms, error `≤ K a^{−(n+1)} Γ(a + b)/Γ(a) F₀`, all `a > 0`, `x ∈ (0, 1]`) | `n ≥ 1` (see above) |
| 8.18.4 | **`dlmf_8_18_4`** (`k ≥ 1`), `lgGk_parts` | `F_k = Γ(b)⁻¹∫_ξ^∞ e^{−as}s^{b−1}(s − ξ)ᵏ` (`lgFk`) |
| 8.18.5 | **`dlmf_8_18_5_F0`** (`Q = incGammaUpperR/Γ`), **`dlmf_8_18_5_F1`** | |
| 8.18.6 | **`dlmf_8_18_6`** (`|t − ξ| < 1/2`), `lgDk` | |
| 8.18.7 | **`dlmf_8_18_7`** (`0 < x < 1`) | |
| 8.18.8 | `symX0` (and `genX0 μ = 1/(1 + μ)` for §8.18(iv)) | |
| 8.18.9 | **`dlmf_8_18_9_uniform`** (all `x₀ ∈ (0, 1)`, remainder `≤ C E (ab/(a + b))^{−3/2}`), `symC0_bound_unif`, **`dlmf_8_18_9`** (`k = 0` term, remainder `≤ C E (a + b)^{−3/2}`, uniform), `symR`, `hasDerivAt_symR`, `symTau_bound`, `symR_bound`, `symC0_bound` (`symC0_local`, `symH_eq`), `symC0f` | higher `c_k` not given by DLMF |
| 8.18.10 | **`dlmf_8_18_10`** (`symEta`: solution with `η/(x − x₀) > 0`), **`dlmf_8_18_10_unique`**, `symPsi_nonpos`, `symPsi_neg` | |
| 8.18.11 | `symC0` | |
| 8.18.12 | **`dlmf_8_18_12`** (`c₀ → (1 − 2x₀)/(3√(x₀(1 − x₀)))` as `x → x₀`), `symPsi_expand` | |
| 8.18.13 | — | removed by DLMF (see 5.11.3) |
| 8.18.14 | **`dlmf_8_18_14_uniform`** (all `b > 0`, remainder `≤ C P E (μ/√(1 + μ))/a`), **`dlmf_8_18_14_small`** (`b ≤ a`, all `a`, explicit constant), `smCore`, `smRem_bound`, `regIncBeta_le_symE`, `hasDerivAt_genZeta`, **`dlmf_8_18_14`** (`k = 0` term, `b ≥ δa`, remainder `≤ C E a^{−3/2}`, uniform in `x ∈ (0, 1)`), `genZeta_link`, `genH0f`, `genH0f_eq`, `genC0G`, `genS_bound` | higher `h_k` not given by DLMF |
| 8.18.15 | **`dlmf_8_18_15`** (exactly one `ζ` with `(ζ − μ)/(x₀ − x) > 0`), `genZeta`, `genZeta_spec`, `genR_le` | |
| 8.18.16 | `genH0` | |
| 8.18.17 | **`dlmf_8_18_17`** (`h₀ → (1/3)((1 − μ)/√(1 + μ) − 1)` as `x → x₀`), `genPhi_expand`, `genR_expand` | |
| 8.18.18 | — | reference only (Temme 1992b) |

### §8.19 Generalized Exponential Integral (`Section19.lean`, `Section19Series.lean`, `Section19Real.lean`, `Section19Param.lean`, `Section19Int.lean`, `Section19Prod.lean`) — DONE 2026-12-15 except 8.19.16 (DEFERRED: Kummer `U`)

- `E_p(z) = genExpIntE p z = z^{p−1}Γ(1 − p, z)` (8.19.1, defined in `Section4.lean`), principal
  values. Most identities are the incomplete gamma results of §8.4–§8.9 and §8.14 with `a = 1 − p`.
- 8.19.6: the definition gives the junk value `0` at `z = 0`; the statement is the value of the
  integral 8.19.3 at `z = 0` and the limit of `E_p(z)` as `z → 0` in `ℜz > 0`.
- 8.19.7 and 8.19.8 by induction on `n` with the recurrence 8.19.12 (base cases `E₁` and 6.6.2). For
  8.19.8 the recurrence on the series is a termwise identity (`genExpTerm_step`). This also gives
  the second form of 8.4.15 (`dlmf_8_4_15_psi`, `Section4Psi.lean`).
- 8.19.4: 8.6.4 gives `E_p(z) = (e^{−z}/Γ(p))∫_0^∞ t^{p−1}e^{−t}/(z + t) dt` for `|ph z| < π`
  (`genExpIntE_stieltjes`); for `z > 0` substitute `t = zs`, then the identity theorem on `ℜz > 0`.
- 8.19.18: the Riemann-surface `E_p` is `genExpInt` of §2.11(ii) (`Chapter2/Section11Expint.lean`,
  where `m = 1` was proved for all `p`); general `m ∈ ℤ` here for `p ∉ ℤ`.
- §8.19(ix): for real `p`, `genExpIntR p x = ∫_1^∞ e^{−xt}t^{−p} dt`; `E_p² < E_{p−1}E_{p+1}` from
  `∫ e^{−xt}t^{−p−1}(t − λ)² dt > 0`, and the rest from the recurrence. The upper bound in 8.19.21
  is strict.
- 8.19.26: `d(tE_pE_q)/dt = (p + q − 1)E_pE_q − e^{−t}(E_p + E_q)` and `tE_pE_q → 0` at `0`, `∞`.
- 8.19.25 needs `ℜb > 0`, which DLMF omits (errata).

| Equation | Lean | Notes |
|---|---|---|
| 8.19.1 | `genExpIntE`, `dlmf_8_19_1` | |
| 8.19.2 | `dlmf_8_19_2` (ray `z + s`) | |
| 8.19.3 | `dlmf_8_19_3` (`ℜz > 0`) | from 8.6.5 |
| 8.19.4 | **`dlmf_8_19_4`** (`ℜz > 0`, `ℜp > 0`), `genExpIntE_stieltjes` (`|ph z| < π`) | 8.6.4 + identity theorem |
| 8.19.5 | `dlmf_8_19_5` | |
| 8.19.6 | `dlmf_8_19_6` (integral at `z = 0`; limit in `ℜz > 0`) | |
| 8.19.7 | `dlmf_8_19_7` (`n + 1` for `n`, so also `n = 1`) | |
| 8.19.8 | **`dlmf_8_19_8`** (`HasSum`, terms `genExpTerm`), `genExpTerm_step` | |
| 8.19.9 | `dlmf_8_19_9` | from 8.19.7 and 6.6.3 |
| 8.19.10, 8.19.11 | `dlmf_8_19_10`, `dlmf_8_19_11` (`p ≠ 1, 2, …`, `|ph z| < π`) | from 8.7.3 |
| 8.19.12 | `dlmf_8_19_12` | |
| 8.19.13, 8.19.14 | `dlmf_8_19_13`, `dlmf_8_19_14` (`HasDerivAt`) | |
| 8.19.15 | **`dlmf_8_19_15`** (`iteratedDeriv` in `p`, `ℜz > 0`), `genExpLogInt` | |
| 8.19.16 | — | DEFERRED with 8.5.3: Kummer's `U` |
| 8.19.17 | `dlmf_8_19_17` (real `p > 0`, `|ph z| < π`) | 8.9.2; complex `p` deferred there |
| 8.19.18 | `dlmf_8_19_18` (`m = 1`, all `p`, §2.11), **`dlmf_8_19_18_int`** (`m ∈ ℤ`, `p ∉ ℤ`), `genExpInt_log'`, `incGammaUpperW_add_two_pi_int` | |
| 8.19.19–8.19.22 | **`dlmf_8_19_19`**, **`dlmf_8_19_20`**, **`dlmf_8_19_21`**, **`dlmf_8_19_22`**; `genExpIntR`, `genExpIntR_sq_lt`, `genExpIntR_upper` (strict) | |
| 8.19.23 | **`dlmf_8_19_23`** (ray `z + s`, `|ph z| < π`), `norm_genExpIntE_le` | |
| 8.19.24 | **`dlmf_8_19_24`** (`a ≠ 0`), `laplace_genExpIntE` | Fubini, then 8.14.2 |
| 8.19.25 | **`dlmf_8_19_25`** (any continuation `F` of `₂F₁` to `ℜz < 1`), `dlmf_8_19_25_series` (`ℜa > −1/2`); needs `ℜb > 0`: `dlmf_8_19_25_not_integrable` | 8.14.6 |
| 8.19.26 | **`dlmf_8_19_26`** (real `p, q`) | |
| 8.19.27 | `dlmf_8_19_27` (`ℜp > 0`), `genExpL_ofReal` | 8.19.25 at `a = b = 1` |

### §8.20 Asymptotic Expansions of `E_p(z)` (`Section20.lean`, `Section20Large.lean`) — DONE 2026-12-15

- §8.20(i) is §2.11(ii) (already formalized on the Riemann surface, `genExpInt p w`, `z = e^w`):
  8.20.2 = 2.11.6, 8.20.3 (upper sign) = 2.11.7. New: 8.20.1 for the principal value (induction
  with 8.19.12), 8.20.2 for the principal value, and the lower sign of 8.20.3 (from 8.19.18 at
  `w`, with 2.11.6 at `w + 2πi`). "Exponentially small where the sectors overlap":
  `dlmf_2_11_ii_small`. Exponentially improved expansion: §2.11(iii).
- 8.20.6 by repeated integration by parts, with no saddle point: `E_p(λp) = ∫_1^∞ W`,
  `W = e^{−λpt}t^{−p}`, `W′ = −p(λ + 1/t)W`. With `H_k(t) = A_k(λt)/(λt + 1)^{2k}` and
  `G_k = tA_k(λt)/(λt + 1)^{2k+1}` (so `(λ + 1/t)G_k = H_k`), the recurrence 8.20.4 is exactly
  `G_k′ = H_{k+1}` (`hasDerivAt_gauG`), hence `J_k = e^{−λp}A_k(λ)/((λ + 1)^{2k+1}p) + J_{k+1}/p`
  for `J_k = ∫_1^∞ W H_k` (`gau_step`). Since `deg A_k ≤ k`, `|H_n| ≤ K/(λ + 1)ⁿ` on `t ≥ 1`, and
  the step `k = 0` gives `E_p(λp) ≤ 2e^{−λp}/((λ + 1)p)` for `p ≥ 2`. The bound is uniform in
  `λ ∈ [0, ∞)` with an extra factor `(λ + 1)^{−n}`.

| Equation | Lean | Notes |
|---|---|---|
| 8.20.1 | **`dlmf_8_20_1`** (`|ph z| < π`), `genExpIntE_expansion`; Riemann surface: `genExpInt_expansion` | |
| 8.20.2 | `dlmf_8_20_2` (= `dlmf_2_11_6`), `dlmf_8_20_2_principal` | remainder `≤ C|e^{−z}|/|z|^{n+1}`, `|z| ≥ 1` |
| 8.20.3 | `dlmf_8_20_3_upper` (= `dlmf_2_11_7`), **`dlmf_8_20_3_lower`** | |
| 8.20.4 | `gauA`, `dlmf_8_20_4`; degree `k − 1`: **`natDegree_gauA_succ`**, `coeff_gauA_succ` (leading coefficient `(−1)^{k−1}k!`) | |
| 8.20.5 | `dlmf_8_20_5` | |
| 8.20.6 | **`dlmf_8_20_6`** (`genExpIntR`, all `λ ≥ 0`, `p ≥ 2`: error `≤ C(e^{−λp}/((λ + 1)p))/((λ + 1)ⁿpⁿ)`), `dlmf_8_20_6_complex` (`genExpIntE`, `λ > 0`); `gau_expansion` (exact remainder), `genExpIntR_mul_le` | real `p`; complex `x`, `p` are references only (Temme, Dunster) |

### §8.21 Generalized Sine and Cosine Integrals (`Section21.lean`, `Section21Lower.lean`, `Section21Aux.lean`, `Section21Spherical.lean`) — COMPLETE (2026-12-15; 8.21.16, 8.21.17 2026-12-31)

- Principal values (§8.21(ii)): `genTrig σ a z = e^{−σπia/2} Γ(a, ze^{σπi/2})`, `σ = ±1`, with
  `Γ(a, ·)` on the Riemann surface (`incGammaUpperW` at `ln z + σπi/2`, principal `ln z`). For
  `ℜz > 0` this is the principal `Γ(a, ±iz)`, and it is analytic in the cut plane with
  `d/dz = −e^{−σiz}z^{a−1}`. `ci − σi·si = genTrig σ`.
- `Si`, `Ci`: in 8.21.2 the continued `γ(a, ζ)` is `ζ^a F(a, ζ)`, `F = incGammaSeries` (8.7.1), so
  `Ci ± iSi = z^a F(a, ∓iz)` is taken as the definition. It is correct also at the removable
  points (`Si` at `a = 0, −2, …`, `Ci` at `a = −1, −3, …`), where `Γ(a) − Γ(a, z)` is not usable.
  For `a ≠ 0, −1, …`: `z^a F(a, ∓iz) = e^{±πia/2}(Γ(a) − Γ(a, ze^{∓πi/2}))` in the cut plane
  (`cpow_mul_incGammaSeries_I`: true for `ℜz > 0` by `incGammaLowerCont_eq_series`, then the
  identity theorem; `differentiable_incGammaSeries`).
- Improper integrals (8.21.3–8.21.5, 8.21.22, 8.21.23) are limits of `∫_0^R`. All come from the
  fundamental theorem of calculus along `t = z + s` (`ray_integral_eq_sub`) and
  `genTrig σ a (z + R) → 0` for `ℜa < 1`. No contour rotation is needed.
- `genTrig σ a z = z^a E_{1−a}(ze^{σπi/2})` (`genExpInt`), so 2.11.6 gives `genTrig_expansion`
  (`|ph z + σπ/2| ≤ 3π/2 − δ`), hence 8.21.26, 8.21.27 in `|ph z| ≤ π − δ`, and the decay used
  above.
- 8.21.24, 8.21.25: `d/dt genTrig σ a (z(1 − σit)) = σi z^a e^{−σiz}(1 − σit)^{a−1}e^{−zt}`
  (`rot_integral`).
- 8.21.6 for `−1 < ℜa ≤ 0`: integration by parts and the recurrence of `F` reduce it to the
  cosine integral at `a + 1`; `a = 0` is `Si(z)` of §6.2.
- 8.21.12, 8.21.13 need `ℜa < 1` (errata).
- Not formalized: "`si`, `ci` are entire in `a`", "`Si`, `Ci` are meromorphic in `a`" (§8.21(i)).

| Equation | Lean | Notes |
|---|---|---|
| 8.21.1 | `gensi`, `genci`, `dlmf_8_21_1`, `dlmf_8_21_1_principal` (`ℜz > 0`); `hasDerivAt_gensi`, `hasDerivAt_genci` | |
| 8.21.2 | `genSi`, `genCi`, `dlmf_8_21_2`, `dlmf_8_21_2_principal` (`ℜz > 0`, `a ≠ 0, −1, …`) | |
| 8.21.3 | **`dlmf_8_21_3`** (`0 < ℜa < 1`) | |
| 8.21.4, 8.21.5 | **`dlmf_8_21_4`**, **`dlmf_8_21_5`** (`ℜa < 1`, `|ph z| < π`, along `t = z + s`) | |
| 8.21.6, 8.21.7 | **`dlmf_8_21_6`** (`ℜa > −1`), `dlmf_8_21_7` (`ℜa > 0`), along `t = zs` | `integral_cpow_sub_one_mul_sin`, `genSi_eq_of_ne_zero` |
| 8.21.8, 8.21.9 | **`dlmf_8_21_8`**, **`dlmf_8_21_9`** (`a ≠ 0, −1, −2, …`); `dlmf_8_21_8_zero` (`a = 0`, with `π/2`) | at the other removable points the constant is a limit, not stated |
| 8.21.10 | `dlmf_8_21_10` | from 8.21.4, 8.21.5 and 6.2.10, 6.2.11 |
| 8.21.11 | `dlmf_8_21_11` | 8.21.14 and 6.6.5 |
| 8.21.12, 8.21.13 | `dlmf_8_21_12`, `dlmf_8_21_13` (`ℜa < 1`, `a ≠ 0, −1, …`), `dlmf_8_21_12_zero`; **`dlmf_8_21_12_fails`** (`a = 1`) | errata |
| 8.21.14, 8.21.15 | `dlmf_8_21_14`, `dlmf_8_21_15` (`HasSum`) | |
| 8.21.16, 8.21.17 | **`dlmf_8_21_16`** (`a ≠ −1, −3, …`), **`dlmf_8_21_17`** (`a ≠ 0, −2, …`), all complex `z` (`Section21Spherical.lean`) | absolutely convergent double series, coefficient of each power telescopes (`sum_sphGenS`) |
| 8.21.18–8.21.21 | `genAuxF`, `genAuxG`, `dlmf_8_21_18`–`dlmf_8_21_21`; `genAux_eq_genTrig` | |
| 8.21.22, 8.21.23 | **`dlmf_8_21_22`**, **`dlmf_8_21_23`** (`ℜa < 1`, `|ph z| < π`) | |
| 8.21.24, 8.21.25 | **`dlmf_8_21_24`**, **`dlmf_8_21_25`** (`ℜz > 0`, every `a`), `rot_integral` | |
| 8.21.26, 8.21.27 | **`dlmf_8_21_26`**, **`dlmf_8_21_27`** (`|ph z| ≤ π − δ`, `|z| ≥ 1`, error `≤ C·` first neglected term) | `genTrig_expansion` |
| 8.21.26, 8.21.27, real variables with the sign of the remainder (2026-12-15, `Section21Real.lean`) | **`dlmf_8_21_26_real`** (`a < 2m + 1`), **`dlmf_8_21_27_real`** (`a < 2m + 2`): for real `a`, `x > 0` the remainder is the first neglected term times `θ ∈ (0, 1)` | Stieltjes forms **`genAuxF_stieltjes`**, **`genAuxG_stieltjes`** (`ℜa < 1`: `f = (x^{a+1}/Γ(1 − a))∫_0^∞ t^{−a}e^{−t}/(t² + x²) dt`, from `g ∓ if = x^a e^{±ix}E_{1−a}(±ix)` and `genExpIntE_stieltjes`); `trigT` (`T(b) = 1 − (b + 1)(b + 2)T(b + 2)/x²`, `0 < T < 1`), `trigT_expansion`; recurrences in `a` for `ℜz > 0`: `gensi_rec`, `genci_rec`, `genAuxF_rec` (`f(a) = z^{a−1} − (1 − a)g(a − 1)`), `genAuxG_rec` (`g(a) = (1 − a)f(a − 1)`), which carry the bracket from `a < 1` to all real `a` |

### §8.22 Mathematical Applications (`Section22.lean`) — DONE 2026-12-15

- 8.22.1: `F_p` with principal values; on the principal sheet it is the terminant of §2.11(iii)
  (`terminant p (log z)`), `terminantF_eq_terminant`.
- 8.22.2, 8.22.3: `1/(eᵗ − 1) = ∑_{k≥1} e^{−kt}`, termwise integration on `[0, x]` (dominated by
  `t^{σ−1}/(eᵗ − 1) ≤ t^{σ−2}`), and `∫_0^x t^{s−1}e^{−kt} dt = k^{−s}γ(s, kx)`. The limit
  `ζ_x(s) → ζ(s)` by dominated convergence for series (Tannery), each term `→ Γ(s)k^{−s}`, bounded by
  `Γ(σ)k^{−σ}`.
- Prose only: the connection with `ζ` on the critical line (Paris and Cang), zeros and uniform
  approximations of `ζ_x` (Kölbig, Dunster), Debye functions.

| Equation | Lean | Notes |
|---|---|---|
| 8.22.1 | `terminantF`, `dlmf_8_22_1` (`z ≠ 0`, every `p`), `terminantF_eq_terminant` | |
| 8.22.2 | `incZeta`; "`lim_{x→∞} ζ_x(s) = ζ(s)`": **`tendsto_incZeta`** (`ℜs > 1`) | |
| 8.22.3 | **`dlmf_8_22_3`** (`ℜs > 1`, `x > 0`, `HasSum`); `hasSum_integral_zetaTerm`, `integral_zetaTerm_eq_incGammaLower` | |

### §8.23 Statistical Applications (`Section23.lean`) — DONE 2026-12-15

No equations; the four statements are made precise with Mathlib's `gammaMeasure`, `betaMeasure` and
`cdf` (as for 7.20.1). Distribution-function integrals over `Iic x` are reduced to `∫_0^x` by
`setIntegral_Iic_eq_Ioo` (the density vanishes on `x < 0`; the points `0`, `x` are null).

| Statement | Lean | Notes |
|---|---|---|
| "`P(a, x)`, `Q(a, x)` are the probability integrals of the gamma distribution" | `cdf_gammaMeasure` (`= γ(a, rx)/Γ(a)`, shape `a`, rate `r`, `x ≥ 0`), **`dlmf_8_23_gamma`** (`F(x) = P(a, rx)`, `1 − F(x) = Q(a, rx)`) | `integral_rpow_mul_exp_neg_mul_eq` (`∫_0^x t^{a−1}e^{−rt} = r^{−a}γ(a, rx)`) |
| "particular forms are the chi-square distribution functions" | `chiSquaredPDFReal` (density `x^{ν/2−1}e^{−x/2}/(2^{ν/2}Γ(ν/2))`), `chiSquaredPDFReal_eq` (= gamma, shape `ν/2`, rate `1/2`), **`dlmf_8_23_chiSquared`** (`= P(ν/2, x/2)`) | not in Mathlib |
| "`I_x(a, b)` … the beta distribution" | `cdf_betaMeasure_eq_integral`, **`dlmf_8_23_beta`** (`0 ≤ x ≤ 1`) | |
| "the Erlang loss function … the reciprocal of `Q(a, x)`" | `erlangB` (`(ρⁿ/n!)/∑_{k≤n} ρᵏ/k!`), **`dlmf_8_23_erlang`** (`= ρⁿe^{−ρ}/(n! Q(n + 1, ρ))`, 8.4.10) | integer `n`; Jagerman's continuation in `a` not formalized |

### §8.24 Physical Applications — SKIPPED (user, 2026-12-15)

### §8.25 Methods of Computation (`Section25.lean`) — DONE 2026-12-15

References only, plus the precise facts it relies on. The implementation plan for `AzBigExpFloat` is
the design note "Planned: the functions of DLMF Chapter 8" at the end of `docs/azfloat_plan.md`.

| Statement | Lean | Notes |
|---|---|---|
| §8.25(i) "the series of §§8.7, 8.19(iv), 8.21(vi) converge for all finite `z`" | `dlmf_8_7_1`, `dlmf_8_7_1_second`, `dlmf_8_7_3`, `dlmf_8_19_8`, `dlmf_8_19_10`, `dlmf_8_21_14`, `dlmf_8_21_15` | already proven |
| §8.25(i) "for large `|z|` the asymptotic expansions are used" | §8.11, §8.20, §8.21(viii); real two-sided bound `incGammaRemR_bound` | already proven |
| the cancellation-free form of the series for `P` (used for computation) | **`incGammaP_eq_series`** (`P(a, x) = x^a e^{−x} ∑ x^k/Γ(a + k + 1)`), **`incGammaP_bracket`**, `tsum_bracket_of_ratio` | new |
| §8.25(ii) trapezoidal rule (Allasia–Besenghi), §8.25(iii) DiDonato–Morris, Newton inversion | — | references; the algorithms are not formalized |
| §8.25(iv) continued fractions | `dlmf_8_9_2` (real `a < 1`) | convergence only; not a bracket |
| §8.25(v) recurrences 8.8.5, 8.8.6; `E_p` recursions | `dlmf_8_8_5`, `dlmf_8_8_6`, `dlmf_8_19_12` | stability of the recursion schemes not formalized |

## Chapter 9: Airy and Related Functions

§8.26–§8.28 (tables, software, references) skipped; Chapter 9 started 2026-12-15 at §9.2 (user).

### §9.2 Differential Equation (`Azurite/Texts/DLMF/Chapter9/Section2.lean`, `Section2Connection.lean`, `Section2Values.lean`) — DONE 2026-12-15

Definitions: DLMF introduces `Ai`, `Bi` as the solutions of 9.2.1 with the initial values
9.2.3–9.2.6. Here `airyF`, `airyG` are the two entire solutions with `(w(0), w′(0)) = (1, 0)`,
`(0, 1)` (the power series of 9.4.1, 9.4.3: `∑ z^{3k}/d_k`, `∑ z^{3k+1}/e_k`, denominators
`fDen`, `gDen` of `Theory/Airy/Series`), and `airyAi = c₁f − c₂g`, `airyBi = √3(c₁f + c₂g)`
with `c₁ = Ai(0)`, `c₂ = −Ai′(0)`; `airyAiD`, `airyBiD` are the derivatives. That these are the
solutions with the stated initial values, and the only ones, is `airyAi_unique`, `airyBi_unique`.
For real `x` they are `Azurite.Airy.Ai`, `Bi` (`airyAi_ofReal`, …).

Method:
- Termwise differentiation of the complex series by `hasSum_deriv_of_summable_norm` (Weierstrass):
  only bounds on the terms are needed, taken from the real file (`Airy.summable_fTerm`, …):
  `hasDerivAt_tsum_of_norm_le`.
- Scaling: `u³ = v³ ⇒ f(uz) = f(vz)`, `v g(uz) = u g(vz)` (termwise), and the same for the
  derivatives by differentiating.
- 9.2.8–9.2.15: with `ζ = e^{πi/6}` (`zeta12`), `i = ζ³`, `√3 = 2ζ − ζ³`, every formula is a
  polynomial identity modulo `ζ⁴ − ζ² + 1` (plus `fg′ − f′g = 1`, `c₁c₂ = 1/(2√3π)` for the
  Wronskians); cofactors by computer algebra, checked by `linear_combination`.
- Decimals: interval arithmetic on `gammaOneThirdEncl` (AGM formula for `Γ(1/3)`), `∛3`, `√3`, `π`
  in the kernel, with `c₂ = 1/(∛3 Γ(1/3))`, `c₁ = ∛3 Γ(1/3)/(2√3π)`.

| Item | Lean | Notes |
|---|---|---|
| 9.2.1 | `dlmf_9_2_1`, `hasDerivAt_airyAi`, `hasDerivAt_airyAiD`, `hasDerivAt_airyBi`, `hasDerivAt_airyBiD` | |
| "All solutions are entire functions of `z`" | **`airy_solution_eq`** (a solution on a connected open set is `αf + βg` there), `airy_solution_eq_of_entire`, `airyAi_unique`, `airyBi_unique` | constancy of the Wronskians with `f`, `g` |
| 9.2.2 | `dlmf_9_2_2` (`Ai(uz)` is a solution when `u³ = 1`) | |
| 9.2.3–9.2.6 | `dlmf_9_2_3`–`dlmf_9_2_6`; decimals **`dlmf_9_2_3_decimals`**–**`dlmf_9_2_6_decimals`** (10 digits, kernel) | `airyC₁Encl`, `airyC₂Encl`, `isEnclPos_gammaOneThird` |
| Table 9.2.1 (numerically satisfactory pairs) | — | qualitative; linear independence is the non-vanishing of 9.2.7–9.2.9 |
| 9.2.7 | `dlmf_9_2_7` | `airy_wronskian_FG`, `c₁_mul_c₂_complex` |
| 9.2.8 | `dlmf_9_2_8_upper`, `dlmf_9_2_8_lower` | Wronskian written `Ai(z)·uAi′(uz) − Ai′(z)·Ai(uz)` |
| 9.2.9 | `dlmf_9_2_9` | |
| 9.2.10 | `dlmf_9_2_10` | |
| 9.2.11 | `dlmf_9_2_11_upper`, `dlmf_9_2_11_lower` (stated as `2Ai(ze^{∓2πi/3}) = …`) | |
| 9.2.12, 9.2.13 | `dlmf_9_2_12`, `dlmf_9_2_13` | |
| 9.2.14, 9.2.15 | `dlmf_9_2_14`, `dlmf_9_2_15` | `f(ζ²z) = f(−z)`, `g(ζ²z) = −ζ²g(−z)` |
| 9.2.16 | `dlmf_9_2_16` (`W = w′/w`, at a point with `w(z) ≠ 0`) | |

### §9.3 Graphics (`Section3.lean`) — DONE 2026-12-15

The captions assert nothing beyond what is plotted. Formalized: the envelopes of Figures 9.3.1,
9.3.2, with `M`, `N` defined here from 9.8.3, 9.8.7 (`airyM`, `airyN`); the visible growth of `Bi`
on `x ≥ 0`; and the mirror symmetry of the surfaces of Figures 9.3.3–9.3.6.

| Item | Lean | Notes |
|---|---|---|
| Figure 9.3.1: `M` envelopes `Ai`, `Bi` | `airyM` (9.8.3), `airyM_envelope`, `airyM_pos` (`M > 0`: no common zero, by 9.2.7) | |
| Figure 9.3.2: `N` envelopes `Ai′`, `Bi′` | `airyN` (9.8.7), `airyN_envelope`, `airyN_pos` | |
| Figure 9.3.1: `Bi` grows on `x ≥ 0` | `airyBi_ge` (`Bi(x) ≥ Bi(0) + √3c₂x`), `airyBiD_ge` (`Bi′(x) ≥ Bi′(0)`), `tendsto_airyBi_atTop` | positive series |
| Figures 9.3.3–9.3.6: surfaces symmetric in `y`, phase reversed | `airyAi_conj`, `airyBi_conj`, `airyAiD_conj`, `airyBiD_conj` (`w(z̄) = conj w(z)`), `norm_airy_conj` | real coefficients |
| Figure 9.3.1: `Ai > 0`, decreasing, `→ 0` on `x ≥ 0`; zeros on `x < 0` | `dlmf_figure_9_3_1_Ai` (`Section3Fig.lean`, from §9.7, §9.9, §9.11) | |

### §9.4 Maclaurin Series (`Section4.lean`) — DONE 2026-12-15

The series are the definitions of §9.2 (`Ai = Ai(0)f + Ai′(0)g`); here they are stated with DLMF's
coefficients, using `airyProd a k = ∏_{j<k}(3j + a)` and `d_k·1·4⋯(3k−2) = (3k)!`,
`e_k·2·5⋯(3k−1) = (3k+1)!` (`fDen_mul_airyProd`, `gDen_mul_airyProd`). All `z ∈ ℂ`, as `HasSum`.

| Equation | Lean | Notes |
|---|---|---|
| 9.4.1 | `dlmf_9_4_1`; `hasSum_airyF`, `hasSum_airyG` | |
| 9.4.2 | `dlmf_9_4_2`; `hasSum_airyGD`, `hasSum_airyFD` | |
| 9.4.3 | `dlmf_9_4_3` | |
| 9.4.4 | `dlmf_9_4_4` | |

### §9.5 Integral Representations (`Section5.lean`, `Section5Real.lean`, `Section5Saddle.lean`, `Section5Reid.lean`, `Section5Bessel.lean`) — COMPLETE 2026-12-15

Method:
- Rays (`Section5`): for `ω³ = −1`, `R_ω(z) = ω∫_0^∞ exp(−s³/3 − zωs) ds` (`airyRay`) satisfies
  `R_ω″ = zR_ω − 1` (differentiation under the integral + one integration by parts); differences of
  rays solve Airy's equation, and their values at `0` are Γ integrals, so uniqueness (§9.2)
  identifies them.
- Real oscillatory integrals (`Section5Real`): `∫_0^∞ e^{i(t³/3 + xt)} dt = iR_{e^{−πi/3}}(x)`,
  rotating `[0, R]` to the ray `t = e^{πi/6}s` with a primitive of the entire integrand
  (`Differentiable.isExactOn_univ`) and Jordan's inequality on the arc; then real/imaginary parts.
- Saddle point (`Section5Saddle`): the contour moved to the vertical line through `t = x^{1/2}`
  (horizontal connectors `O(S e^{−(2/3)aS²})`), then the identity theorem on `|ph z| < π`.
- 9.5.6, 9.5.8 (`Section5Reid`, `Section5Bessel`): for `x > 0` the integral solves `w″ = xw`
  (one integration by parts each), is bounded on `[1, ∞)` and has a limit at `0⁺`, so it is
  `(w(0⁺)/Ai(0)) Ai` (`airy_eq_of_bounded`: the `Bi` component is killed by `Bi → ∞` and
  `|Ai| ≤ C` from 9.5.7); then the identity theorem on the sector (`ℜz > √3|ℑz|`, resp. the image
  of a strip under `exp`). The constant of 9.5.8 is Legendre's duplication formula.

| Equation | Lean | Notes |
|---|---|---|
| 9.5.1 | **`dlmf_9_5_1`** (improper, limit of `∫_0^R`) | `tendsto_airyOsc` |
| 9.5.2 | **`dlmf_9_5_2`** (`x > 0`, limit of `∫_{−1}^R`) | substitution in 9.5.1 |
| 9.5.3 | **`dlmf_9_5_3`** | `airyBi_eq_re` |
| 9.5.4 | **`dlmf_9_5_4`** (rays `t = e^{∓πi/3}s`) | `airyRay`, `hasDerivAt_airyRayD` |
| 9.5.5 | **`dlmf_9_5_5`** (`∫_{−∞}^0 = −R_{−1}`) | |
| 9.5.6 | **`dlmf_9_5_6`** (`|ph z| < π/6`; also `z = 0`); real `airyAi_reid_real` | `airy_eq_of_bounded`, `reidJ_rel`, `abs_airyAi_le` |
| 9.5.7 | **`dlmf_9_5_7`** (`|ph z| < π`); real `airyAi_saddle_real` | `airySaddleI` |
| 9.5.8 | **`dlmf_9_5_8`** (`z ≠ 0`, `|ph z| < 2π/3`); real `dlmf_9_5_8_real` | `bessM_rel`, `bessel_const`, `norm_two_add_mul_ge` (`|2 + tω| ≥ 1 + ℜω/|ω|`) |

### §9.6 Relations to Other Functions (`Chapter9/Section6.lean`, `Section6Principal.lean`) — DONE 2026-12-24 (gate228) except 9.6.21–9.6.22 (DEFERRED: Kummer `U`, Whittaker `W`)

Source: dlmf.nist.gov/9.6 (V1.2.9), per-equation TeX. The page states no phase condition: the formulas hold for all phases of `z` when `ζ = ⅔z^{3/2}` and the roots of `z` are continued with `z` (theorems `…_L`, `z = eʷ`, `ln ζ = airyLogZeta w`), and with principal values exactly on `−⅔π < ph z ≤ ⅔π` (`airyLogZeta_log`; see errata, Imprecisions).

| DLMF | Lean | Notes |
| --- | --- | --- |
| 9.6.1 | `airyZeta` (§9.7), `cexp_airyLogZeta` | |
| 9.6.2–9.6.9 (all forms) | **`dlmf_9_6_2_L`**–**`dlmf_9_6_9_L`** (every `w`); **`dlmf_9_6_2`**–**`dlmf_9_6_9`** (principal, `−⅔π < ph z ≤ ⅔π`; `H⁽¹⁾(ζe^{πi/2})` for `ph z ≤ ⅓π`, `H⁽²⁾(ζe^{−πi/2})` for `ph z > −⅓π`) | series term by term (`airyF_eq_besselE`, …: `d_k = 9ᵏk!Γ(k + ⅔)/Γ(⅔)`), then linear algebra over `ℚ(√3, i)` (`cexp_table`, `hankelL_third`, `hankelL_two_thirds`; `grind`) |
| 9.6.10 | `airyZOf`, **`dlmf_9_6_10`** (inverse to 9.6.1) | |
| 9.6.11–9.6.20 | **`dlmf_9_6_11_L`**–**`dlmf_9_6_20_L`**; **`dlmf_9_6_11`**–**`dlmf_9_6_20`** (principal, every `ζ ≠ 0`) | |
| 9.6.21, 9.6.22 | DEFERRED | Kummer `U` (13.2.6), Whittaker `W`, with 6.11.2, 7.11.5, 8.5.3, 10.16.6, 10.16.8 |
| 9.6.23, 9.6.24 | **`dlmf_9_6_23`**, **`dlmf_9_6_24`** (principal) | `whittakerM` (13.14.2) |
| 9.6.25, 9.6.26 | **`dlmf_9_6_25_L`**, **`dlmf_9_6_26_L`**, **`dlmf_9_6_25`**, **`dlmf_9_6_26`** | `airy_kummer`: `f, g, f′, g′ = e^{−ζ}M(·, ·, 2ζ)·zʲ` for either `ζ` with `ζ² = (4/9)z³` (`gamma_mul_besselE_eq`) |

Unblocked: 9.8.9–9.8.12, 9.12.22–9.12.23 (DONE 2026-12-24, gate229), 9.11.3 (DONE 2026-12-24, gate230), §9.13(i) (DONE 2026-12-24, gate233).

### §9.7 Asymptotic Expansions — DONE (2026-12-16)

Files `Chapter9/Section7` (coefficients, χ), `Section7Taylor` (alternating Taylor bounds for cos/sin),
`Section7Saddle` (termwise expansion of `J_j(w) = ∫_0^∞ t^{2j} e^{−wt²} cos(t³/3) dt`, Gaussian
moments `gaussMoment_eq`), `Section7Ai`, `Section7AiD`, `Section7AiDReal`, `Section7Rot`
(`(z e^{iθ})^c = z^c e^{icθ}`, rotated expansions, differentiated connection formulas),
`Section7Bi`, `Section7Neg`, `Section7BiRot`. All expansions are proved as **explicit uniform
bounds** on the normalized remainder (stronger than `O(ζ^{−n})`), with `s = sin(δ/2)`.

| Eq. | Lean | Notes |
|---|---|---|
| 9.7.1 | `airyZeta` (def) | `airyZeta_eq`: `ζ = (2/3) w³`, `w = z^{1/2}` |
| 9.7.2 | `airyU`, `airyV` (defs), **`dlmf_9_7_2`** (product form + recurrence) | `airyU_eq_Gamma`: `u_k = Γ(3k + 1/2)/(√π (2k)! (27/2)^k)`; `airyV_succ_eq` |
| 9.7.3 | `airyChi` (def) | `airyChi_bounds` (Gautschi 5.6.4) |
| 9.7.4 | **`dlmf_9_7_4`** | |
| Table 9.7.1 | **`dlmf_table_9_7_1`** (`|χ(n) − table| < 0.005`, n = 1…20) | exact `χ(n) ∈ ℚ·π ∪ ℚ` via `airyChi_add_two` |
| 9.7.5 | **`dlmf_9_7_5`** (`|ph z| ≤ π − δ`): remainder ≤ `u_n/(|ζ|ⁿ s^{3n+1/2})`; slit-plane form `norm_airyAiRem_le` (`c = cos(ph z/2)`) | from 9.5.7 + `Section7Saddle` |
| 9.7.6 | **`dlmf_9_7_6`**: after `n+1` terms ≤ `(u_{n+1} + (6n+1)u_n/6)/(|ζ|^{n+1} s^{3(n+1)+1/2})` | `airyAiD_eq` (differentiated 9.5.7) |
| 9.7.7, 9.7.8 | **`dlmf_9_7_7`**, **`dlmf_9_7_8`** (`|ph z| ≤ π/3 − δ`), same bounds | 9.2.10 at `z e^{±2πi/3}` |
| 9.7.9–9.7.12 | **`dlmf_9_7_9`** … **`dlmf_9_7_12`** (`|ph z| ≤ 2π/3 − δ`), bound × `e^{|ℑζ|}`, `n` (resp. `n+1`) terms of each series | 9.2.14–9.2.15, `sum_split`, `cos_sub_shift` |
| 9.7.13, 9.7.14 | **`dlmf_9_7_13_upper/_lower`**, **`dlmf_9_7_14_upper/_lower`**, bound × `(3/2) e^{|ℑζ|}` | `airyBi_rot_pi_thirds_upper/_lower` |
| §9.7(iii), (9.7.5) | **`dlmf_9_7_5_real`** (`x > 0`: `0 ≤ (−1)ⁿ ε_n ≤` first neglected term, all `n ≥ 0`) | alternating Taylor bounds |
| §9.7(iii), (9.7.6) | **`dlmf_9_7_6_real`** (`n ≥ 1`) | two integrations by parts `ibp_cos`, `ibp_sin`: remainder `= −(2/(√π a^{1/2})) ∫ e^{−at²} D_n (a + 1/t²)` |
| 9.7.15 | **`dlmf_9_7_15_Ai`**, **`dlmf_9_7_15_AiD`** | `n = 0`, `n = 1` cases |
| 9.7.18, 9.7.19 | **`dlmf_9_7_18`**, **`dlmf_9_7_19`** (`R_n = airyAiRem n`, `S_n = airyAiDRem n`) | |

| 9.7.17 (Ai, row 1 and csc) | **`dlmf_9_7_17_Ai`** (`|ph z| ≤ π/3`: `|R_n| ≤ u_n/|ζ|ⁿ`, all `n ≥ 0`), **`dlmf_9_7_17_Ai_csc`** (`π/3 ≤ |ph z| < 2π/3`: `× |csc ph ζ|`) | Stieltjes representation (Nemes 2017b via `halfPlane_repr_re` in `u = ζ^{1/2}`): `2√π z^{1/4}e^{ζ}Ai(z) − 1 = −∫₀^∞ ω(y)/(ζ+y²)`, `ω = (2/√π)(3/2)^{1/6}y^{4/3}e^{−y²}Ai(r) ≥ 0` (`airyAiRem_one_repr`); `∫ω/y² = 1` (dominated convergence at `ξ → 0⁺`, `airySMom_zero`), `∫ y^{2k}ω/y² = u_k` (`airySMom_eq`, uniqueness against `dlmf_9_7_5_real`); `R_n = (−1)ⁿζ^{1−n}∫ y^{2n}g/(ζ+y²)` (`Section7Stieltjes`) |
| 9.7.17 (Ai′, row 1 and csc) | **`dlmf_9_7_17_AiD`**, **`dlmf_9_7_17_AiD_csc`** (`n ≥ 1`, `|v_n|/|ζ|ⁿ`) | `S₁ = ∫ w̃/(ζ+y²)`, `w̃ = −(2/(√π(3/2)^{1/6}))y^{2/3}e^{−y²}Ai′(r) ≥ 0`, `∫ y^{2k}w̃ = −v_{k+1}` (`Section7StieltjesD`) |
| §9.7(iii), (9.7.11)–(9.7.12) | `airyNegPD`, `airyNegQD` (`P̃ + iQ̃ = −2√π z^{−1/4}e^{ζ}Ai′(z)`, `z = xe^{πi/3}`), **`airyAiD_neg_eq_PQ`**, **`airyBiD_neg_eq_PQ`** (`√π Ai′(−x) = x^{1/4}(sin θ P̃ − cos θ Q̃)`, …), **`dlmf_9_7_iii_PD`** (`n ≥ 1`), **`dlmf_9_7_iii_QD`** (all `n`) | `P̃ = 1 + ∫ w̃y²/(ξ²+y⁴)`, `Q̃ = −ξ∫ w̃/(ξ²+y⁴)`; differentiated 9.2.10, 9.2.12 (`Section7StieltjesNegD`) |
| §9.7(iii), (9.7.9)–(9.7.10) | `airyNegP`, `airyNegQ` (`P + iQ = 2√π z^{1/4}e^{ζ}Ai(z)`, `z = xe^{πi/3}`), **`airyAi_neg_eq_PQ`**, **`airyBi_neg_eq_PQ`** (`√πx^{1/4}Ai(−x) = cos θ P + sin θ Q`, …), **`dlmf_9_7_iii_P`**, **`dlmf_9_7_iii_Q`** (every `n`: sign of and bounded by the first neglected term) | `P = ∫ gξ²/(ξ²+y⁴)`, `Q = ∫ gξy²/(ξ²+y⁴)` (`Section7StieltjesNeg`) |

| 9.7.17 (Ai, `χ(n + 1/6) + 1`, `|ph z| ≤ 2π/3`) | **`dlmf_9_7_17_Ai_chi`** (all `n ≥ 0`; open sector `dlmf_9_7_17_Ai_chi_open`, boundary by continuity) | `K_{−1/3}` Laplace form `Ai(x) = (Ai(0)/L) ∫₀^∞ e^{−ξ(1+v)}(v(2+v))^{−5/6} dv` (`airyAi_eq_lapM`, ODE uniqueness `airy_eq_of_bounded`) makes `g` a Gaussian mixture (`airySG_eq_mix`); terminant bound `‖∫ y^{2p−1}e^{−cy²} ζ/(ζ+y²)‖ ≤ (1+χ(p))Γ(p)/(2c^p)` (`norm_terminant_le`, Nemes Prop. B.3, via `1/(ζ+y²) = d∫e^{−(ζ+y²)dτ}`, 5.9.1, 5.12.3) (`Section7Laplace`, `Section7Terminant`, `Section7StieltjesChi`) |
| §9.7(iii) (9.7.7), 9.7.16 (Bi) | **`dlmf_9_7_7_bound`** (`x > 0`, all `n`, factor `χ(n + 1/6) + 1`), **`dlmf_9_7_16_Bi`** | real part of `R_n(x e^{2πi/3}) = √π x^{1/4}e^{−ξ}(Bi + i Ai) − ∑u_k/ξ^k` (`airyAiRem_two_thirds`) |
| 9.7.17 (Ai′, `χ(n) + 1`, `|ph z| ≤ 2π/3`) | **`dlmf_9_7_17_AiD_chi`** (`n ≥ 1`) | `σ = 0` needs `w̃(y)/y` as a Gaussian mixture (`airySWD_div_eq`): `s^{1/6}∫v^{−5/6}φ(v)e^{−sv} = Γ(1/6)φ(0) + ∫φ′(t)Γ(1/6, st)dt` (integration by parts, `rpow_mul_integral_lapPhi`), `Γ(1/6, x) = (1/Γ(5/6))∫w^{−1/6}e^{−x(1+w)}/(1+w)` (8.6.4), `φ(v) = (1+v)(2+v)^{−5/6}`, `φ′ > 0`; mixture closure `TermGood.mix` (`Section7Good`, `Section7StieltjesChiD`) |
| §9.7(iii) (9.7.8), 9.7.16 (Bi′) | **`dlmf_9_7_8_bound`** (`n ≥ 1`, factor `χ(n) + 1`), **`dlmf_9_7_16_BiD`** (`χ(1) = π/2`) | `airyAiDRem_two_thirds` |

| 9.7.17 row 3 (`2π/3 ≤ |ph z| < π`) | **`dlmf_9_7_17_Ai_row3`** (all `n ≥ 0`: `(u_n/|ζ|ⁿ)(√(2π(n+1/6))/|cos ph ζ|^{n+1/6} + χ(n+1/6) + 1)`), **`dlmf_9_7_17_AiD_row3`** (`n ≥ 1`, `σ = 0`) | `ph ζ = (3/2) ph z`. Connection formula 9.2.12 at `z₁ = z e^{−2πi/3}`, `z₂ = z e^{−4πi/3}`: `R_n(z) = R_n(z₂) − 2√π e^{−2πi/3} z^{1/4}e^{ζ}Ai(z₁)` (`airyAiRem_row3_eq`, `airyAiDRem_row3_eq`), `ζ(z₁) = −ζ`, `ℜζ(z₁) = |ζ||cos ph ζ|`; Laplace forms continued to `ℜξ > 0` by the identity theorem (`airyAi_zOf`, `airyAiD_zOf`, `cpow_mul_cLapF`; holomorphy of Laplace mixtures `differentiableOn_laplaceMix`); Gaussian-by-Gaussian comparison with `u_n` and `|v_n|` (`stokes_Ai_le`, `stokes_AiD_le`, `neg_airyV_mix`) via `π t^p e^{−t} ≤ √(2πp)Γ(p)/2` (`pi_mul_rpow_exp_le`, from 5.6.1); `ph z < 0` by conjugation (`Section7StieltjesRow3`) |

| 9.7.22 | `airyGp` (def), **`dlmf_9_7_22`**; `airyGp_eq_terminant` (`G_p(z) = e^z F_p(z)`, via 8.22.1 `terminantF_eq_terminant`), `airyGp_bound` (`|G_q(w)| ≤ C e^{−|w|}` for `|q − |w|| ≤ A`, uniformly up to `ph w = ±π`, from `terminant_uniform` of §2.11) | |
| 9.7.20, 9.7.21 | `airyAiRemRe`, `airyAiDRemRe` (defs of `R_{m,n}`, `S_{m,n}`; `(−1)^{n−1}` written `(−1)^{n+1}`), **`dlmf_9_7_20`**, **`dlmf_9_7_21`** (all `m`, `n`); exact integral forms `airyAiRemRe_eq` (`m < n`), `airyAiDRemRe_eq` (`1 ≤ m < n`) | Resurgence of the Stieltjes density: `g(y) = (e^{−2y²}/(πy)) P(y²)` (`airySG_eq_rem`), `w̃(y) = (ye^{−2y²}/π) Q(y²)` (`airySWD_eq_rem`), `P`, `Q` the normalized `Ai`, `Ai′`; expanding `P`, `Q` produces the `G_{n−k}(2ζ)` terms by `∫ y^{2p−1}e^{−2y²}/(ζ+y²) = πζ^{p−1}G_p(2ζ)` (`integral_gauss_div_eq_airyGp`, 8.6.4), the remainders `P_m`, `Q_m` are again Stieltjes transforms (`reexp_split`) |
| 9.7.23 | **`dlmf_9_7_23_Ai`**, **`dlmf_9_7_23_AiD`** (every `m`; `n = ⌊2\|ζ\|⌋`; `∃ C R`, `\|R_{m,n}(z)\| ≤ C e^{−2\|ζ\|}/\|ζ\|^m` for `\|ζ\| ≥ R`, `\|ph z\| < 2π/3`) | Core estimate `norm_reexp_core_le` (partial fractions in `y` + Fubini: `\|ζ − s²\| ≥ \|ζ\|` for `ℜζ ≤ 0`) reduces to `Γ(n−m)/2^{n−m}` (`Γ(x)x^{−x} ≤ e^{1−x}`, `gMom_zero_le_exp`) and one more `G_{n−m+1}(2ζ)`; generic step `reexp_asymp`; `S_{0,n}` from `S_{1,n}`. Stated on the open sector: on `\|ph z\| = 2π/3`, `2ζ` lies on the branch cut of `Γ(1 − p, ·)`, where 9.7.20 needs the one-sided limits of `G`; the constants are uniform, so the bound extends to those limits (`Section7Reexp`) |

### §9.8 Modulus and Phase — DONE (2026-12-15; Nemes bounds 2026-12-16; 9.8.9–9.8.12 2026-12-24, gate229)

Files `Chapter9/Section8` (θ, ϕ, 9.8.1–9.8.19), `Section8Integral` (`M² = π^{−3/2} ∫_0^∞ t^{−1/2}
e^{xt−t³/12} dt`), `Section8Mono` (§9.8(iii)), `Section8Asym` (9.8.20), `Section8AsymN` (9.8.21),
`Section8PhaseGen` (expansion lemma), `Section8Phase` (9.8.22, 9.8.23). DLMF restricts to `x ≤ 0`;
9.8.1–9.8.19 are proved for all real `x`.

| Eq. | Lean | Notes |
|---|---|---|
| 9.8.1, 9.8.2 | **`dlmf_9_8_1`**, **`dlmf_9_8_2`** (`dlmf_9_8_1_2`) | `(Ai/M, Bi/M)` turns with speed `θ′` (`eq_sin_cos_of_rotation`) |
| 9.8.3, 9.8.7 | `airyM`, `airyN` (defs in `Section3`), **`dlmf_9_8_3`**, **`dlmf_9_8_7`** | |
| 9.8.4 | `airyTheta` (def: `π/6 − π⁻¹∫_0^x M⁻²`), **`dlmf_9_8_4`** (`tan θ = Ai/Bi`, continuous, `θ(0) = π/6`), `airyTheta_unique` (the continuous branch on `x ≤ 0` is unique) | |
| 9.8.5, 9.8.6 | **`dlmf_9_8_5`**, **`dlmf_9_8_6`** | |
| 9.8.8 | `airyPhi` (def: `−π/6 + π⁻¹∫_0^x tN⁻²`), **`dlmf_9_8_8`**, `airyPhi_unique` | |
| 9.8.9, 9.8.10 | **`dlmf_9_8_9`**, **`dlmf_9_8_10`** (`x < 0`; `Section8Bessel`) | `|H⁽¹⁾_ν(ξ)|²` from 9.6.17–9.6.18 (`besselM_third_sq`, `besselM_two_thirds_sq`) |
| 9.8.11, 9.8.12 | **`dlmf_9_8_11`**, **`dlmf_9_8_12`** (continuous branch `besselTheta ν ξ` for all `x < 0`; principal `arctan` for `ξ < j_{ν,1}`) | equal derivatives (9.8.14, 10.18.8) and limits at `0` (`airyTheta_neg_eq`, `airyPhi_neg_eq`) |
| 9.8.13–9.8.19 | **`dlmf_9_8_13`** … **`dlmf_9_8_19`** | Wronskian 9.2.7 + Lagrange's identity (`airy_lagrange`) |
| (aux) | **`airyM_sq_eq_integral`**: `M²(x) = π^{−3/2} ∫_0^∞ t^{−1/2} exp(xt − t³/12) dt`, all real `x` | `J_a′ = J_{a+1}`, `J_{5/2} = 4xJ_{1/2} + 2J_{−1/2}` (IBP), uniqueness for `y‴ = 4xy′ + 2y` by the invariant `½y″f² − y′ff′ + y(f′² − xf²)` (`airy_cubic_eq_zero`), data at 0 by duplication `Γ(1/6)`, `Γ(5/6)` |
| §9.8(iii) | **`dlmf_9_8_iii`** (all strict; `|x|^{±1/4}` ones on `x < 0`) | `(√|x|M²)′ = −π^{−3/2}J_{5/2}/(4√|x|)`, `√|x|M² < 1/π` ⇒ `M″ > 0`; `N² − 4x²MM′ = π^{−3/2}(J_{3/2} − xJ_{5/2})/2 > 0` |
| 9.8.20 | **`dlmf_9_8_20`** (`x < 0`, every `n ≥ 0`: `0 ≤ (−1)ⁿ R_n ≤` next term) — DLMF's remainder statement, PROVED | `airyMCoeff k = (6k−1)‼/(k! 96^k)`; alternating `expRem` |
| 9.8.21 | **`dlmf_9_8_21`** (`n ≥ 1`: `0 ≤ (−1)^{n+1} R_n ≤ |next term|`) — PROVED | `π^{3/2}N² = π^{1/2}|x|^{1/2} + ∫ e^{xt}t^{−3/2}h(t³/12)` (`airyN_sq_integral`), `h(s) = ½(1−e^{−s}) + 3se^{−s}` |
| 9.8.22 | **`dlmf_9_8_22`**: `θ − ⅔(−x)^{3/2} → π/4` and the four listed coefficients with `O((−x)^{−27/2})` | `airy_phase_expansion`; constant from 9.7.9/9.7.11 (`cos(θ − ζ − π/4) → 1`) and `π/6 ≤ θ − ζ ≤ π/6 + 2` |
| 9.8.23 | **`dlmf_9_8_23`**: `ϕ − ⅔(−x)^{3/2} → −π/4`, coefficients, `O((−x)^{−27/2})` | 9.7.10/9.7.12; `−π/6 − 2 ≤ ϕ − ζ ≤ −π/6` |

| §9.8(iv), 9.8.22 remainder | **`dlmf_9_8_22_bound`** (every `n`: `0 ≤ (−1)^{n+1}ε_n ≤ ζc_{n+1}/(−x)^{3(n+1)}`), `c_{k+1} = (9/4)^{k+1}m_k/π` (`airyThetaCoeff`, all `> 0`), **`airyThetaCoeff_vals`** (= DLMF's four, by uniqueness `odd_coeffs_eq_zero` against `dlmf_9_8_22`) | Nemes (2021) Thm 2.1, proof formalized: `Q(ζ) = e^{−πi/6}e^{−2iζ}Ai(z₋)/Ai(z₊)`, `z_± = (3ζ/2)^{2/3}e^{±πi/3}`, zero-free on `ℜζ ≥ 0` (`airyAi_ne_zero`, §9.9(i) by `(f′f̄)′ = (z₀+t)|f|² + |f′|²`), continuous log (`exists_log_closedRHP`), half-plane representation (`halfPlane_repr_re`, rectangle Cauchy); `θ(x) − ζ − π/4 = −(ξ/π)∫₀^∞ arctan(Ai(r)/Bi(r))/(ξ²+s²) ds` (**`nemes_theta_repr`**) (`HalfPlane`, `HalfPlaneLog`, `Section9Zeros`, `Section8NemesQ`, `Section8NemesRepr`, `Section8NemesBound`) |
| §9.8(iv), 9.8.23 remainder | **`dlmf_9_8_23_bound`** (`0 ≤ (−1)ⁿε_n ≤ ζ|c̃_{n+1}|/(−x)^{3(n+1)}`), `c̃_{k+1} = −(9/4)^{k+1}μ_k/π` (`airyPhiCoeff`, all `< 0`), **`airyPhiCoeff_vals`** | `Q̃ = e^{πi/6}e^{−2iζ}Ai′(z₋)/Ai′(z₊)`, `ϕ − ζ + π/4 = (ξ/π)∫ arctan(−Ai′(r)/Bi′(r))/(ξ²+s²)` (**`nemes_phi_repr`**); differentiated 9.2.11 (`dlmf_9_2_11_lower_deriv`) (`Section8NemesQD`, `Section8NemesBoundD`) |

**Repair note (2026-12-16)**: the ϕ half of
`Section8Phase` (`airyPhiD`, `tendsto_airyPhiD`, `dlmf_9_8_23`) had silently not been written
(an earlier append dropped the file's closing `end`, so later `end`-anchored appends were no-ops);
restored from the session scripts. The same failure had dropped `coulombEigenvalue`,
`dlmf_1_18_viii_coulomb`, `integral_coulombFun_mul` from `Chapter1/Section18Coulomb`; restored too.

### §9.9 Zeros — DONE for the real zeros (2026-12-16); complex zeros, `t^{−10}` terms, tables deferred

Files `Chapter9/Section9Zeros` (complex), `Section9Real` (real zeros).

| Eq. / statement | Lean | Notes |
|---|---|---|
| §9.9(i) "`Ai(z)`, `Ai′(z)` have no other zeros" | **`airyAi_ne_zero`**, **`airyAiD_ne_zero`** (`ℜz ≥ 0` or `ℑz ≠ 0`) | ray argument `(f′f̄)′ = (z₀+t)\|f\|² + \|f′\|²` |
| §9.9(i) real zeros: infinitely many, all negative, ascending modulus | `airyZeroA`, `airyZeroAD`, `airyZeroB`, `airyZeroBD` (= `θ⁻¹(kπ)`, `ϕ⁻¹((k−1)π)`, `θ⁻¹((k−½)π)`, `ϕ⁻¹((k−½)π)` on `(−∞,0]`, `invIic`); **`airyAi_eq_zero_iff`**, **`airyAiD_eq_zero_iff`**, **`airyBi_eq_zero_iff`**, **`airyBiD_eq_zero_iff`** (`f(x) = 0 ↔ ∃ k ≥ 1, x = zero_k`), `airyZero*_spec` (`< 0`), `airyZero*_lt_succ` | `θ`, `ϕ` strictly decreasing on `(−∞,0]`, `θ(0) = π/6`, `ϕ(0) = −π/6`, unbounded by 9.8.22/9.8.23 (`airyTheta_ge`, `airyPhi_ge_neg`); signs on `x ≥ 0` (`airyAi_pos_of_nonneg`, `airyBi_pos_of_nonneg`, `airyBiD_pos_of_nonneg`, `airyPhi_neg_of_nonneg`) |
| 9.9.1, 9.9.2 | **`dlmf_9_9_1`**, **`dlmf_9_9_2`** | by construction |
| 9.9.3, 9.9.4 | **`dlmf_9_9_3`**, **`dlmf_9_9_4`** | Wronskian 9.2.7 (`airy_wronskian_real`) |
| 9.9.5 | **`dlmf_9_9_5`** (`airyZeroACont`, `airyZeroADCont`: `k` real; `hasDerivAt_airyZeroACont` `= −π²M²`, `hasDerivAt_airyZeroADCont` `= π²N²/a′`) | `continuousAt_invIic`, `HasDerivAt.of_local_left_inverse` |
| 9.9.6, 9.9.10, 9.9.18 | **`dlmf_9_9_6`**, **`dlmf_9_9_10`** (`a_k`, `b_k = −T(t)`; `T(t) = t^{2/3}·zeroT(t^{−2})` through `t^{−8}`, error `O(t^{2/3−10})`) | `x(t) = θ⁻¹(⅔t + π/4)` (`airyThetaX`), `v = \|x\|^{3/2}` satisfies `t = G(v) + O(v^{−9})` (9.8.22, `n = 4`, `airyThetaV_err`); `inv_asymp` (`G` increasing, polynomial `p` with `p⁸ + a₁sp⁶ + … − p⁷ = s⁵R`), `twothirds_asymp` (`T³ − p² = s⁵R₂`, `abs_sub_le_of_pow`) (`Section9Asym`) |
| 9.9.8, 9.9.12, 9.9.19 | **`dlmf_9_9_8`**, **`dlmf_9_9_12`** (`a′_k`, `b′_k = −U(t)`) | same with `ϕ` (9.8.23, `airyPhiV_err`) |
| 9.9.7, 9.9.11, 9.9.20 | **`dlmf_9_9_7`**, **`dlmf_9_9_11`** (`Ai′(a_k)`, `Bi′(b_k) = (−1)^{k−1}V(t)`) | `1/(πM) = π^{−1/2}v^{1/6}D^{−1/2}`, `D = πM²\|x\|^{1/2} = 1 + O(v^{−2})` (9.8.20, `n = 5`); `sixth_asymp_V` (sixth powers, `p − V⁶D_p³ = s⁵R`) and 9.9.3 |
| 9.9.9, 9.9.13, 9.9.21 | **`dlmf_9_9_9`**, **`dlmf_9_9_13`** (`Ai(a′_k) = (−1)^{k−1}W(t)`, `Bi(b′_k) = (−1)^k W(t)`) | 9.8.21, `sixth_asymp_W`, 9.9.4 |
| 9.8.22, 9.8.23 fifth terms (not printed by DLMF) | **`airyThetaCoeff_four`** (`c₅ = 1683480621875/2415919104`), **`airyPhiCoeff_four`** (`c̃₅ = −1838183317201/2415919104`), `airyTheta_five`, `airyPhi_five` (five terms, error `O((−x)^{−33/2})`) | `airy_phase_expansion5` (`W = P(u) + O(u⁶)`, `phase_deriv_bound5`), 9.8.20/9.8.21 with `n = 6` (`airyW_theta_approx6`, `airyW_phi_approx6`, factor 37/35); coefficients by uniqueness `odd_coeffs_eq_zero 5` against Nemes's bounds (`Section8Phase5`) |
| 9.9.18–9.9.21 `t^{−10}` terms | **`dlmf_9_9_6_t10`**, **`dlmf_9_9_10_t10`** (`T`: `162375596875/334430208`), **`dlmf_9_9_8_t10`**, **`dlmf_9_9_12_t10`** (`U`: `−91145884361/191102976`), **`dlmf_9_9_7_t10`**, **`dlmf_9_9_11_t10`** (`V`: `144198303734375/42807066624`), **`dlmf_9_9_9_t10`**, **`dlmf_9_9_13_t10`** (`W`: `−204449051051945/65229815808`); errors `O(t^{α−12})` | the §9.9(iv) machinery with one more term: `phaseG6`, `inv_asymp6`, `twothirds_asymp6`, `modD6`, `modD6_pert`, `sixth_asymp_V6`, `sixth_asymp_W6`; 9.8.22/9.8.23 with `n = 5` (using the fifth coefficients), 9.8.20/9.8.21 with `n = 6`; identities `E(s) = s⁶R(s)` (`Section9Asym6Poly`, `Section9Asym6`). All four printed coefficients reproduced |

| §9.9(i) location of complex zeros | **`airyBi_zero_abs_arg`**, **`airyBiD_zero_abs_arg`** (non-real zeros of `Bi`, `Bi′` lie in `π/3 < \|ph z\| < π/2`) | ray monotonicity `Im(e^{iβ}f′f̄)′ = sin(3α+β) r\|f\|² + sin β\|f′\|²` (`ray_ne_zero`, `ray_ne_zero'`, borderline `ray_ne_zero_strict`) (`Section9Complex`) |
| §9.9(i) `β_k` | **`airyBeta`**, **`airyBi_eq_zero_iff_upper`** (zeros of `Bi` with `ℑz > 0` are exactly `β_k`, `k ≥ 1`), `airyBi_eq_zero_iff_lower` (conjugates), **`norm_airyBeta_lt`** (ascending modulus), `arg_airyBeta`, **`airyBi_complex_zeros_infinite`** | complex phase `Θ = π/4 + ζ + Φ` (`airyThetaC`), `Bi(z₊) = iAi(z₊)(1 − 2e^{2iΘ})` (`airyBi_airyZp`), zeros ⟺ `Θ = kπ + (i/2) ln 2`; complex Nemes representation `nemesPhi_eq_integral`, `0 ≤ α ≤ π/6`, Lipschitz `π/(6m)`, `ℜΦ ∈ [−π/6, 0]`, `\|ℑΦ\| ≤ π\|ℑζ\|/(6\|ζ\|)`; contraction on `2 ≤ ℜζ, 0 ≤ ℑζ ≤ 1` (`Section9ComplexPhase`, `Section9ComplexZeros`) |
| 9.9.14 | **`dlmf_9_9_14`** (`β_k = e^{πi/3}T(t_k)` through `t^{−10}`, error `O(\|t\|^{2/3−12})`, `t_k = (3π/8)(4k−1) + (3/4)i ln 2`) | complex 9.8.22 (`norm_nemesPhi_rem_le`, `norm_airyThetaC_G_le`), complex inversion `inv_asympC` (`G₆` expanding outside a disc), `twothirds_asympC` (cubes near 1) (`Section9ComplexAsym`, `Section9ComplexInv`, `Section9ComplexBeta`, `Section9Asym6PolyC`) |

| 9.9.15 | **`dlmf_9_9_15`** (`Bi′(β_k) = (−1)^k √2 e^{−πi/6} V(t_k)`, `V` through `t^{−10}`, error `O(\|t\|^{1/6−12})`, `airyBetaV`) | `Θ′ Ai(z₋)Ai(z₊) = Y′/(4π)` (differentiate `e^{2iΘ}`, Wronskian 9.2.8, `deriv_airyThetaC_mul`); at a zero `Bi′(β)² = 2e^{−πi/3}Θ′/(πY′)` (`airyBiD_airyBeta_sq`, 9.2.7); `Θ′ = G₆′(3ζ/2) + O(\|ζ\|^{−12})` by a Cauchy estimate (`norm_deriv_airyThetaC_sub_le`); cubes near 1 with `zeroHTheta6C_id`, `zeroV6C_H_id`; sign from rotated 9.7.5 (`tendsto_piBX`, `airyBetaT_phase`) (`Section9ComplexBetaD`, `Section9ComplexBetaV`) |

**§9.9 complex zeros of `Bi`, `Bi′` — plan (2026-12-16; A–D done for `Bi`; E deferred)**:
- A. Location (`Section9Complex`): on a ray `z = re^{iα}`, `Im(e^{iβ}f′f̄)′ = sin(3α+β) r|f|² + sin β |f′|²`
  for `f = Bi` (and `Im(e^{iβ}f f̄′)′ = sin(α+β)|f′|² + r sin(β−2α)|f|²` for zeros of `Bi′`); suitable `β`
  exclude `0 < |ph z| ≤ π/3` and `π/2 ≤ |ph z| < π`.
- B. Counting/indexing: `z = airyZp ζ`, `Bi(z) = 2e^{−πi/6}Ai(z₋) + iAi(z₊)` (9.2.11), so `Bi(z) = 0 ⟺
  Θ(ζ) := π/4 + ζ + nemesPhi ζ = kπ + (i/2)ln 2`; complex Nemes representation `Φ(ζ) = −(ζ/π)∫α/(ζ²+s²)`,
  `0 ≤ α ≤ π/6` ⇒ `|Φ′| ≤ π/(6|ζ|)`, `ℜΦ ∈ [−π/6, 0]`: no zeros for `ℜζ < 2`, injective + contraction on
  `ℜζ ≥ 2, 0 ≤ ℑζ ≤ 1` ⇒ exactly one zero `β_k` per `k ≥ 1`, `|β_k|` increasing.
- C. 9.9.14: complex 9.8.22 remainder (same moments, `|ζ² + s²| ≥ (|ζ|² + s²)/√2`), complex inversion
  (`ℜG′ ≥ 1/2` on `ℜv ≥ W₀`), cube comparison in a sector.
- D. 9.9.15: `Bi′(β) = 1/(πAi(β))` (Wronskian), `4Ai(z₋)Ai(z₊) = π^{−3/2}∫t^{−1/2}e^{−wt−t³/12}` (identity
  theorem), complex 9.8.20; sign of the square root from 9.7.5.
- E. 9.9.16–9.9.17 with `ϕ` (Nemes QD), `Bi(β′) = −1/(πAi′(β′))`, complex 9.8.21.
  **DEFERRED (user, 2026-12-16) until AzFloat implementations of the Airy functions exist**: the
  counting/indexing of `β′_k` (and hence 9.9.16–9.9.17). For `k ≥ 2` the argument of B works with
  `Θ_D = −π/4 + ζ + nemesPhiD ζ`, zeros ⟺ `Θ_D = (k−1)π + (i/2) ln 2`; for the first zero
  (`|ζ| ≈ 0.35–0.6`) the Lipschitz bound `π/(6|ζ|)` exceeds 1 — needs certified bounds on
  `β(s) = arctan(−Ai′/Bi′)` near `s = 0` (e.g. `β(s) ≤ (π/6)e^{−s}`, numerically true).

**Deferred (§9.9)**: the
complex zeros of `Bi`, `Bi′` (§9.9(i) "infinite number of complex zeros in `π/3 < \|ph z\| < π/2`", `β_k`,
`β′_k`, 9.9.14–9.9.17: need a Rouché/argument-principle count and complex asymptotics); Tables 9.9.1–9.9.4
(numerics); §9.9(iv) references (Fabijonas–Olver, Pittaluga–Sacripante error bounds).

### §9.10 Integrals — DONE (2026-12-16); erratum 9.10.7

Files `Chapter9/Section10` (primitives), `Section10Mellin`, `Section10Laplace`, `Section10LaplaceNeg`,
`Section10Scorer`, `Section10AsymPos`, `Section10AsymNeg`, `Section10Stieltjes`, `Section10Plemelj`,
`Section10StieltjesBi`, `Section10Repeated`. Improper integrals `∫^∞`, `∫_{−∞}` are stated as limits
(`Tendsto … atTop`) or as Lebesgue integrals over `Ioi` where absolutely convergent; principal values as
`lim_{ε→0+}(∫₀^{x−ε} + ∫_{x+ε}^∞)` (§1.4(v)).

| Eq. | Lean | Notes |
|---|---|---|
| 9.10.1–9.10.3 | **`dlmf_9_10_1`**, **`dlmf_9_10_2`**, **`dlmf_9_10_3`** (complex `z`) | Scorer functions from their DLMF definitions 9.12.4/9.12.5: `scorerGi`, `scorerHi` (with `scorerGiD`, `scorerHiD`, `hasDerivAt_scorerGi/Hi`), using `∫_z^∞ Ai = 1/3 − ∫_0^z Ai` (`airyAiTail`), `∫_{−∞}^z Ai = 2/3 + ∫_0^z Ai` (`airyAiHead`), `∫_{−∞}^z Bi = ∫_0^z Bi` (9.10.11, 9.10.12); real-axis bridges `airyAiTail_ofReal`, `tendsto_airyAiHead_ofReal`, `tendsto_airyBiPrim_ofReal`; Wronskian 9.2.7 (`Section10Scorer`) |
| 9.10.4 | **`dlmf_9_10_4`** (`IsEquivalent atTop`) | l'Hôpital `0/0` at `∞` (`HasDerivAt.lhopital_zero_atTop_on_Ioi`) with `Ai(x)/(e^{−ξ}/(2√π x^{1/4})) → 1` (9.7.5 real bounds) (`Section10AsymPos`) |
| 9.10.5 | **`dlmf_9_10_5`** | l'Hôpital `∞/∞` at `∞` proved here (`tendsto_div_of_deriv_atTop`), `Bi(x)√π x^{1/4}e^{−ξ} → 1` (`dlmf_9_7_7_bound`) |
| 9.10.6 | **`dlmf_9_10_6`** (`=O[atBot] \|x\|^{−9/4}`) | three integrations by parts `∫_a^b A = [A′/t + A/t² + 2A′/t⁴] + 8∫A′/t⁵` for any solution bounded on `(−∞,0]` (`integral_eq_ibpF`, `abs_head_sub_ibpF_le`, energy bound `\|A′(−t)\| ≤ c√t`), then 9.7.9/9.7.10 on the real axis (`airyAi_neg_real_approx`, `airyAiD_neg_real_approx`) (`Section10AsymNeg`) |
| 9.10.7 | **`dlmf_9_10_7`** (corrected sign), **`dlmf_9_10_7_printed_false`** | ERRATUM: the leading term is `−π^{−1/2}(−x)^{−3/4} sin(⅔(−x)^{3/2} + π/4)`; the printed `+` fails (`docs/dlmf_errata.md`) |
| 9.10.8–9.10.10 | **`dlmf_9_10_8`**, **`dlmf_9_10_9`**, **`dlmf_9_10_10`** | generic solution `w`, primitives `airyAiPrim`, `airyBiPrim` (`Section10`) |
| 9.10.11 | **`dlmf_9_10_11_pos`** (`∫_{Ioi 0} Ai = 1/3`), **`dlmf_9_10_11_neg`** (`lim ∫_{−R}^0 Ai = 2/3`) | Mellin 9.10.17 at `α = 1`; Abel limit of 9.10.15 at `p → 0⁺` (`tendsto_laplace_of_tendsto_integral`) after proving convergence of the improper integral (`exists_tendsto_integral_neg`) |
| 9.10.12 | **`dlmf_9_10_12`** | as 9.10.11 with 9.10.16 |
| 9.10.13 | **`dlmf_9_10_13`** (`ℜp > 0`) | `F = negLap Ai + G(−p)` satisfies `F′ = p²F`; constant from `p → 0⁺` |
| 9.10.14 | **`dlmf_9_10_14`** (all `p ∈ ℂ`) | `G′ = Ai′(0) + qAi(0) − q²G`; Kummer series solve it (`airyLapR`) (`Section10Laplace`) |
| 9.10.15, 9.10.16 | **`dlmf_9_10_15`**, **`dlmf_9_10_16`** (`ℜp > 0`; `Γ(a, p³/3)` continued as `incGammaUpperW a (3 ln p − ln 3)`, `airyLapW`) | generic bounded solution (`negLap_eq`): both sides solve `K′ = A′(0) − pA(0) + p²K`, agree as `p → ∞` (`Section10LaplaceNeg`) |
| 9.10.17 | **`dlmf_9_10_17`** (`ℜα > 0`) | contour 9.5.4, Fubini, `Γ(a)z^{−a}`, identity theorem (`Section10Mellin`) |
| 9.10.18 | **`dlmf_9_10_18`** (`z ≠ 0`, `\|ph z\| < 2π/3`) | substitution `t = (3/2)^{2/3}y^{4/3}` turns the integral into `(4√π/9)J₀(ζ)` of the §9.7 Stieltjes representation (`integral_airyStF`), and `ζJ₀(ζ) = 2√π z^{1/4}e^{ζ}Ai(z)` (`airyAiRem_eq_airySJ`, `n = 0`) (`Section10Stieltjes`) |
| 9.10.19 | **`dlmf_9_10_19`** (`x > 0`; PV exists and `Bi(x) = (3x^{5/4}e^{ξ}/(2π))·PV`) | `Bi(x) = 2ℜ(e^{πi/6}Ai(xe^{2πi/3}))` (9.2.10), 9.10.18 on `x e^{iθ}`, `θ → 2π/3⁻`; a general Sokhotski–Plemelj theorem on `(0,∞)` (`plemelj_pv`: the PV exists; `plemelj_tendsto`: `∫f/(D + η) → PV − kπi` for `η → 0` in `\|ℜη\| ≤ ℑη`), window split `f = (f − kD′) + kD′` with `∫D′/(D + η) = log(D + η)` (`Section10Plemelj`, `Section10StieltjesBi`) |
| 9.10.20, 9.10.21 | **`dlmf_9_10_20`**, **`dlmf_9_10_21`** | `repeated_integral_eq` (`Section10`) |
| 9.10.22 | **`dlmf_9_10_22`** (the repeated improper integrals `airyRepInt` exist for `t ≥ 0`; value at `0`) | `Ai(−t) = 2ℜ(e^{πi/3}Ai(te^{πi/3}))` (9.2.12); tails `airyTail` (`T_{k+1}(w) = ∫₀^∞ T_k(w + s)ds`) holomorphic on `ℜw > 0` with `T′_{k+1} = −T_k` and envelope `(1+\|v\|)^{−1/4−k/2}e^{−ℜζ}` (`re_airyZeta_add_ge`: `ℜζ(v+s) ≥ ℜζ(v) + ((\|v\|+s)^{3/2} − \|v\|^{3/2})/3`); `ℜζ = 0` on the ray, so `I_k(R) → 0`; `T_n(0) = ∫₀^∞ s^{n−1}/(n−1)! Ai` by parts, then 9.10.17 (`Section10Repeated`) |

### §9.11 Products — DONE (2026-12-16; 9.11.3 2026-12-24, gate230)

Files `Chapter9/Section11` (differential equation, Wronskian, indefinite integrals, 9.11.19),
`Section11Muldoon` (9.11.4), `Section11Square` (`Ai²` as an integral of `Ai`), `Section11Mellin` (9.11.15),
`Section11Fourth` (9.11.18), `Section11Laplace` (`∫e^{px}Ai²`), `Section11Cubic` (improper `∫_{−∞}^0` of
products of three solutions, Abelian bridge), `Section11Contour` (contour deformation), `Section11Rep`
(`Ai`, `Bi` on vertical half-lines), `Section11Cube` (9.11.16, 9.11.17). Solutions of 9.2.1 are pairs `(w, w′)` with `HasDerivAt`; indefinite integrals
are `HasDerivAt` statements; `𝒲` is `wronskian`/`wronskianN` of §1.13.

| Eq. | Lean | Notes |
|---|---|---|
| 9.11.1 | **`dlmf_9_11_1`** (`w₁w₂`), **`dlmf_9_11_1_examples`** (`Ai²`, `AiBi`, `Ai(z)Ai(ze^{∓2πi/3})`), **`dlmf_9_11_1_M`** (`M²`, real) | `airyProdD`, `airyProdDD` |
| 9.11.2 | **`dlmf_9_11_2`** (`wronskianN ![Ai², AiBi, Bi²] = 2π^{−3}`) | `π = 1/𝒲{Ai, Bi}` (`airy_pi_eq`) |
| 9.11.3 | **`dlmf_9_11_3`** (`x ≥ 0`, `lim_{R→∞}∫₀^R`; `Section11J0`, `Section11Kappa`) | 10.9.9 and the order of integration reversed (`|∫₀^U sin(a cosh u)du| ≤ 3a^{−1/2}`; tails `≤ 8/(R cosh u)` by one integration by parts) give `8G(x)`, `G = ∫₀^∞ −Ai′(κx)/κ du`, `κ = (4cosh²u)^{1/3}`; `G‴ = 4xG′ + 2G` since the integrand is `∂_u[−6 sinh u cosh u Ai′(κx)/κ]`; `2GG″ − G′² − 4xG² = 0` by decay, so `√G` solves Airy's equation and is a multiple of `Ai`; constant from 5.12.7 at `x = 0` |
| 9.11.4 | **`dlmf_9_11_4`** (all `z ∈ ℂ`) | moments `muldoonI k` entire, `I_k′ = I_{k+1}`, `I₃ − 4zI₁ − 2I₀ = 0` (integrand `−4 d/dt[t^{1/2}e^{zt−t³/12}]`); entire solutions of 9.11.1 with zero data vanish (`ode3_eq_zero`: `w^{(n+3)}(0) = (4n+2)w^{(n)}(0)`, Taylor series); initial values by duplication + reflection (`muldoon_const_*`) |
| 9.11.5–9.11.10 | **`dlmf_9_11_5`** … **`dlmf_9_11_10`** | product rule; all six printed primitives verified |
| 9.11.11 | **`dlmf_9_11_11`** (`w₁ ≠ 0`, `𝒲 ≠ 0`, `f` differentiable at `w₂/w₁`) | `𝒲` constant (`wronskian_airy_const`) |
| 9.11.12–9.11.14 | **`dlmf_9_11_12`** (`Ai ≠ 0`), **`dlmf_9_11_13`** (`Ai ≠ 0`, `Bi/Ai ∈ slitPlane`), **`dlmf_9_11_14`** (`Ai² + Bi² ≠ 0`) | |
| 9.11.15 | **`dlmf_9_11_15`** (`ℜα > 0`) | `Ai²(x) = (c/π)∫₀^∞ Ai(c(x+t²))dt`, `c = 4^{1/3}`, `x ≥ 0` (`airyAi_sq_eq_sqInt`: both solve 9.11.1 (`sqInt_ode`), equal data at `0` via 9.10.17 (`sqInt_airy_zero`), real uniqueness by an energy estimate (`ode3_eq_zero_real`)); `t² = xr`, Fubini, scaled Mellin 9.10.17 (`mellin_airyAi_scale`), beta 5.12.3 |
| 9.11.16, 9.11.17 | **`dlmf_9_11_16`**, **`dlmf_9_11_17`** (`lim_{R→∞} ∫_{−R}^R`) | regularize by `e^{εx}`: `∫e^{px}Ai² = e^{p³/12}(π/p)^{1/2}/(2π)` (`laplace_airyAi_sq`, from `Ai² = (c/π)∫Ai(c(x+t²))dt` on all of `ℝ` + 9.10.13); `Ai = ℜK_c/π`, `Bi = (∫_{−∞}^c e^{s³/3−xs} + ℑK_c)/π` with `K_c(x) = ∫_0^∞ e^{(c−iτ)³/3 − x(c−iτ)}dτ` (rays of 9.5.4/9.5.5 deformed, `deform_lower`: primitives on balls inside `ℜu + ℑu < ε`); Fubini gives `∫_0^∞ h_ε(c−iτ)dτ` and `∫_{−∞}^c h_ε`, `h_ε(u) = e^{u³/3}L(ε−u)`; deform to the ray `c + re^{−πi/3}`, `c = ε/2`, dominated convergence `ε → 0⁺`; `Q = ∫e^{−t³/4}(π/t)^{1/2}/(2π) = √3Γ²(1/3)/(6π)`; improper integrals converge by `W = (S/(3x))′ + S/(3x²) − (2/3)[(T/x²)′ + 2T/x³]` (`exists_tendsto_integral_neg_triple`), Abelian bridge `tendsto_integral_symm_of_abel` |
| 9.11.18 | **`dlmf_9_11_18`** | Mellin–Parseval: `mellinInv_mellin_eq` on `ℜα = ½` with 9.11.15; `M(½+iy)M(½−iy) = sinh(πy/3)/(12πy cosh πy)` (reflection formula, `airySqMellin_mul_conj`); `∫_ℝ sinh(πy/3)/(y cosh πy) = ln 3` (`integral_sinh_div_mul_cosh`: Fubini with Table 1.14.1 row 7 at `x = 0`, `∫₀^{π/3} sec(s/2) = ln 3`) |
| 9.11.19 | **`dlmf_9_11_19`** | primitives `−π arctan(Ai/Bi)`, `π arctan(Ai′/Bi′)`; `Ai, Ai′ → 0` at `+∞` (`tendsto_airyAi_atTop`, `tendsto_airyAiD_atTop`) |

Prose: "numerically satisfactory triads … §9.7" (not formalized, numerics); the Dirac-delta representation
(§1.17(ii)) and the references (Reid, Albright, Gordon, Prudnikov, Laurenzi, Vallée–Soares) are pointers.

### §9.12 Scorer Functions — DONE except deferrals (2026-12-16; 9.12.22–9.12.23 2026-12-24, gate229; deferred: complex-zero simplicity (user, 2026-12-16), decimals of the `Gi′` zero until AzFloat Scorer)

Files `Chapter9/Section12` (equation, initial values, connection formulas), `Section12Int` (integral
representations), `Section12Series` (Maclaurin), `Section12Asym` (9.12.25–9.12.29), `Section12Log` (9.12.30,
9.12.31), `Section12Mellin` (9.12.24), `Section12Zeros`, `Section12ZerosGi` (§9.12(ix)). `Gi = scorerGi`, `Hi = scorerHi` (`Section10Scorer`, defined by 9.12.4
and 9.12.5). Uniqueness for 9.12.1 (`airy_inhom_eq`): two solutions with equal data at `0`. Connection
formulas reduce to identities in `ζ = e^{πi/6}` modulo `ζ⁴ − ζ² + 1`. Asymptotic expansions carry explicit
remainder bounds (stronger than `∼`).

| Eq. | Lean | Notes |
|---|---|---|
| 9.12.1 | **`dlmf_9_12_1`** | `Gi″ = zGi − 1/π`, `Hi″ = zHi + 1/π` (`hasDerivAt_scorerGiD`, `hasDerivAt_scorerHiD`) |
| 9.12.2 | **`dlmf_9_12_2`** (`𝒲{w₁, w₂} ≠ 0`), **`dlmf_9_12_2_converse`** | `airy_inhom_eq` |
| 9.12.3 | **`dlmf_9_12_3`** | rotations `a Hi(cz)`, `c³ = 1` |
| 9.12.4, 9.12.5 | **`dlmf_9_12_4`** (real), **`dlmf_9_12_5`** (real, limit form) | definitions of `Section10Scorer` |
| 9.12.6, 9.12.7 | **`dlmf_9_12_6`**, **`dlmf_9_12_7`** (with the decimals) | from 9.2.5, 9.2.6 decimals / 3 |
| 9.12.8–9.12.10 | — | numerically satisfactory sets: qualitative (§2.7(iv)), not formalized |
| 9.12.11–9.12.14 | **`dlmf_9_12_11`**, **`dlmf_9_12_12`**, **`dlmf_9_12_13_upper/_lower`**, **`dlmf_9_12_14_upper/_lower`** | `airy_inhom_eq` + `linear_combination (q) * zeta12_cyclotomic` (cofactors by polynomial division) |
| 9.12.15–9.12.18 | **`dlmf_9_12_15`** … **`dlmf_9_12_18`** (`HasSum`) | 9.12.17/18: termwise integration of 9.12.20 (`hasSum_scorerMoment`, dominated convergence); 9.12.15/16 from 9.12.12 (`cos_gi_coeff`) |
| 9.12.19 | **`dlmf_9_12_19`** (improper, limit form) | 9.5.3 − 9.12.20 |
| 9.12.20 | **`dlmf_9_12_20`**, `scorerHiD_eq_integral` | `Hi = −R_{−1}/π` (ray integral of §9.5), uniqueness |
| 9.12.21 | **`dlmf_9_12_21`** | `Gi = (R_{e^{πi/3}} + R_{e^{−πi/3}})/(2π)` (9.5.5) |
| 9.12.22 | **`dlmf_9_12_22`** (`z ≠ 0`, `|ph z| < ⅓π`; `Section12Bessel`) | `t = ⅔(xv)^{3/2}` and 9.6.15 turn it into `πHi(−x) = 3∫₀^∞Ai(xv)/(1+v³)dv` (`three_mul_scU`: both solve `W″ + xW = 1`, same data at `0`); continuation in `ln z` (`differentiableOn_thirdG`) |
| 9.12.23 | **`dlmf_9_12_23`** (`x > 0`, symmetric-cut principal value) | boundary value `ph z → ⅓π` of 9.12.22 by `plemelj_tendsto` along `airyStEta`, with 9.12.13 |
| 9.12.24 | **`dlmf_9_12_24`** (`ℜt = c ∈ (−1, 0)`, `z ≠ 0`, `|ph(−z)| < 2π/3`; `e^{πi}z = −z`, principal branch; DLMF states no domain) | real axis: `Hi(−x) = R₁(x)/π`, Mellin transform `Γ(s)3^{−(s+2)/3}Γ((1−s)/3)/π` (`mellin_airyRay`), `mellinInv_mellin_eq` on `ℜs = −c` (vertical integrability: `Γ(s)` integrable, `Γ((1−s)/3)` bounded), `t = −s` (`scorerHi_neg_eq_MB`); continuation: `|Γ(1/3+t/3)Γ(−t)| ≤ C(1+|y|)e^{−2π|y|/3}` from `norm_Gamma_eq_mul_exp` (`norm_scorerMB_gamma_le`), holomorphy on the sector (`differentiableOn_scorerMB`, `differentiableOn_integral_of_holo`), identity theorem (`eqOn_of_seq`) |
| 9.12.25–9.12.28 | **`dlmf_9_12_25`** … **`dlmf_9_12_28`**: remainder after `n` terms `≤ (3n+m)!/(π3ⁿn!(|z| sin(3δ/4))^{3n+m+1})` | Watson's lemma on the ray `arg t = −ph(−z)/4` (`scorer_rotate`, `scorerMoment_asym`), `|e^{−x} − ∑_{k<n}(−x)^k/k!| ≤ |x|ⁿ/n!` on `ℜx ≥ 0` (`norm_expNegRem_le`); Gi via 9.12.12 |
| 9.12.29 | **`dlmf_9_12_29`** (`δ ≤ π/3`): 9.12.27 bound + `|e^ζ/(√π z^{1/4})|` × 9.7.5 bound | 9.12.14 + `airyAi_rot_eq` (`ζ e^{∓πi} = −ζ`) |
| 9.12.30 | **`dlmf_9_12_30`** (`∫_0^z` along the segment, `scorerGiInt`) | 9.12.12: `½∫_0^{ζ²z}Hi(−t) + ½∫_0^{ζ^{10}z}Hi(−t)` |
| 9.12.31 | **`dlmf_9_12_31`** (`scorerHiNegInt`), remainder `≤ (3m+2)!/(π3^{m+1}(m+1)!(|z| sin(3δ/4))^{3m+3})` | Fubini: `π∫_0^z Hi(−t) = ∫_0^∞ e^{−s³/3}(1 − e^{−zs})/s`; rotate; Frullani part `ln b − (ln a)/3 + 2γ/3` (`frullani_cube_lin`; `∫(e^{−u³} − e^{−u})/u = 2γ/3` from `(Γ(1+s/3) − Γ(1+s))/s → 2γ/3`); Watson part (`logWatson`) |
| §9.12(ix) | **`dlmf_9_12_ix_Hi`** (no real zeros of `Hi`, `Hi′`), **`dlmf_9_12_ix_Gi`** (`Gi(x) ≠ 0`, `x ≥ 0`) | 9.12.20, 9.12.4 |
| §9.12(ix), `Gi′` | **`dlmf_9_12_ix_GiD`** (exactly one zero on `x ≥ 0`, in `(0, 4)`, simple) | `h = Gi′`: `h″ = xh + Gi`, `Gi > 0` ⇒ no local max with `h ≥ 0` (`not_isLocalMax_of_deriv`); `h(0) = Bi′(0)/3 > 0`, `h < 0` on `[4, ∞)` (9.12.26, one term) |
| §9.12(ix), negative zeros | **`dlmf_9_12_ix_Gi_neg`**, **`dlmf_9_12_ix_GiD_neg`** (zeros below every `X`), **`dlmf_9_12_ix_neg_infinite`** | `Gi = M cos θ − Hi`, `Gi′ = N cos φ − Hi′` (9.12.11, 9.8.2, 9.8.6), `Hi ≤ 1/(π|x|)`, `Hi′ ≤ 1/(πx²)`, `√|x|M² ≥ c₀` (`airyMScaled` monotone), `N² ≥ 1/(π²M²) ≥ √|x|/π`; generic `exists_zero_below` |
| §9.12(ix), interlacing, real simplicity | **`dlmf_9_12_ix_interlace`** (both directions + no common zero), **`dlmf_9_12_ix_Gi_simple`**, **`dlmf_9_12_ix_GiD_simple`** (all real zeros) | Rolle; `Bi > 0` on `[−1, 0]` (`Bi(c) ≥ (5/6)Bi(0) − Bi′(0)`, decimals 9.2.5–9.2.6) ⇒ `Gi′ ≥ Bi′(0)/3` there; energy `Bi′² − xBi² ≥ Bi′(0)²` ⇒ `xGi > 1/π` at zeros `x ≤ −1` of `Gi′` with `Gi < 0` (`giDR_zero_curv`), double zeros impossible; `not_zero_zero_of_deriv_pos` |
| §9.12(ix), rest | — | DEFERRED (user, 2026-12-16): simplicity of the complex zeros of `Gi`, `Hi` (real zeros: done above; `Hi` has none); the decimals `0.60907 54170 7` of the `Gi′` zero (AzFloat enclosure of 9.12.16). Source status (Gil–Segura–Temme, CWI report MAS-R0222 = J. Approx. Theory 120 (2003), read 2026-12-16): they say the simplicity of all real or complex zeros "does not follow from the inhomogeneous differential equations" and prove none of it; complex zeros get only asymptotic expansions (§§4–5) and numerical tables. The interlacing is their Conjecture 3, simplicity of negative real `Gi` zeros is numerical, Lemma 10 (`Gi′` negative zeros simple) assumes Conjecture 3, Lemma 12 (one positive `Gi′` zero) uses a numerically observed fact. All of these real-axis statements are now proved here. Complex-zero simplicity has no proof in the literature we know |

### §9.13 Generalized Airy Functions — (ii) DONE 2026-12-16, (i) DONE 2026-12-24

**§9.13(i)** (9.13.1–9.13.24). Formulas from the page source (V1.2.9). mpmath check of 9.13.4–9.13.12 for `n = 1, …, 4`: all agree. Stages:
A. 9.13.1–9.13.8 — DONE 2026-12-24 (gate231, `Section13Gen`).
B. Asymptotics 9.13.9–9.13.12 (`O(ζ⁻¹)`, sectors `3pπ − δ`, `2pπ − δ`, `pπ − δ`) — DONE 2026-12-24 (gate232, `Section13GenAsym`).
C. Olver's `U_m`, `V_m`, `V̄_m`, `W_m` (9.13.13–9.13.18) and Smirnov's `U₁`, `U₂` (9.13.19–9.13.24) — DONE 2026-12-24 (gate233, `Section13Olver`).

| Eq. | Lean | Notes |
|---|---|---|
| 9.13.1 | **`dlmf_9_13_1`** | `Φ_a(u) = ∑uᵏ/(k!Γ(a+k+1))` (`genAiryPhi`), `Φ_a′ = Φ_{a+1}`, `uΦ_{a+2} + (a+1)Φ_{a+1} = Φ_a`; `F = Φ_{−p}(p²z^{n+2})`, `G = zΦ_p(p²z^{n+2})` |
| 9.13.2, "all solutions are entire" | **`dlmf_9_13_2`** (any connected open domain; `c₁I_p + c₂e^{pπi}K_p` on the log surface, and conversely) | `isFundamentalPair_genAiry` (constant Wronskians) |
| 9.13.3 | `genAiryP`, `genAiryZeta`, `genAiryLogZeta`, **`dlmf_9_13_3`** | |
| 9.13.4 | **`dlmf_9_13_4_L`** (all phases), **`dlmf_9_13_4`** (`−2pπ < ph z ≤ 2pπ`; DLMF `z > 0`) | |
| "`A_1 = Ai`, `B_1 = Bi`" | **`genAiry_one`** | 9.6.2, 9.6.4 |
| 9.13.5 | **`dlmf_9_13_5`** | |
| 9.13.6, 9.13.7 | **`dlmf_9_13_6_L`**, **`dlmf_9_13_7_L`** (all phases; `n` even: every `z`), **`dlmf_9_13_6_7_odd`** (principal) | |
| 9.13.8 | **`dlmf_9_13_8`** | value at `0`, reflection formula |
| 9.13.9, 9.13.11 | **`dlmf_9_13_9`**, **`dlmf_9_13_11`** (`…_L` on the surface); `∃ E, ‖E‖ ≤ C/‖ζ‖` for `‖z‖ ≥ R` | 10.25.3 (`K_p`), 10.30.4 (`I_{±p}`); `|ph ζ| = |ph z|/(2p)` |
| 9.13.10, 9.13.12 | **`dlmf_9_13_10`**, **`dlmf_9_13_12`** (`n` odd / even) | `n` odd: 10.27.9 gives `J_{−p} ± J_p` through `K_p(ζe^{∓πi/2})` (`besselJL_pm_asymp`); `n` even: 9.13.6–9.13.7 |
| 9.13.13, 9.13.14 | **`dlmf_9_13_13`**, **`dlmf_9_13_14`** (`z > 0`) | `z = βt`, `β = (½m)^{2/m}` (`olverScale`), `m = n + 2` |
| 9.13.15, 9.13.16 | definitions `olverAiryU` (`U_m`, `V_m`), `olverAiryVbar`; **`dlmf_9_13_15_16`** (`m` even: 9.13.16 is a theorem) | normalization: `U_m(t) = t^{−(m−2)/4}e^{−t^{m/2}}(1 + O(t^{−m/2}))` (**`olverAiryU_asymp`**), `V̄_m ∼ csc(π/m)t^{−(m−2)/4}e^{t^{m/2}}` (**`olverAiryVbar_asymp`**) |
| 9.13.17 | **`dlmf_9_13_17`** (`W_m(±t)`) | `W_m` (`olverAiryW`) DEFINED by solving 9.13.23–24 (user, 2026-12-24; DLMF gives no formula); **`olverAiryW_eq_besselJ`**: `W_m(±t) = (½π)^{1/2}csc(π/m)t^{1/2}(J_{−1/m} ∓ J_{1/m})(t^{m/2})` |
| 9.13.18 | **`dlmf_9_13_18`**, **`dlmf_9_13_18_recessive`** (corrected sector), **`dlmf_9_13_18_misprint`** | ERRATUM: the sector is `(2j − 1)π/m ≤ ph t ≤ (2j + 1)π/m` |
| 9.13.19–9.13.21 | `smirnovU1`, `smirnovU2`, **`dlmf_9_13_19`** (real `α > −2`, `x > 0`) | |
| 9.13.22–9.13.24 | **`dlmf_9_13_23_24`** (`m` even, `t > 0`) | `U₁(x, n)`, `U₂(x, n)` extend to entire functions, even and odd (`smirnovU_eq`) |

Prose: zeros (Swanson–Headley, Headley–Barwell, Laforgia–Muldoon) are references only.

§9.13(ii): files `Chapter9/Section13Paths` (toolkit: the
branch `cutPow` of `t^{−p}` with `0 ≤ ph t < 2π`, ray integrals `vray`, decay `reidF_bound`, primitives
along rays `tendsto_vray`, `vray_sub_vray`), `Section13` (definitions, 9.13.25–9.13.30, 9.13.33,
9.13.35–9.13.37), `Section13Conn` (9.13.34), `Section13Ode` (9.13.31, 9.13.32). Paths: `𝓛₁` = rays from
`−1` in directions `e^{±2πi/3}`, `𝓛₂ = e^{2πi/3}𝓛₁`, `𝓛₃ = e^{−2πi/3}𝓛₁` (they avoid the cut `[0, ∞)`),
`𝓛₀` = unit circle, `𝓘_k` = rays from `0`.

| Eq. | Lean | Notes |
|---|---|---|
| 9.13.25 | `reidA1`, `reidA2`, `reidA3`; **`dlmf_9_13_25`** (absolute convergence on all six rays, all `z`, `p`) | `L1_geom`: on `𝓛₁`, `|ph(−t)| < π/3`, `|t| ≥ 1` |
| 9.13.26 | `reidB0`; **`dlmf_9_13_26`** (`p ∈ ℤ`) | circle |
| 9.13.27 | `reidB1`, `reidB2`, `reidB3`; **`dlmf_9_13_27`** (`p ≤ 0`), **`dlmf_9_13_27_not_integrable`** (`p ≥ 1`: diverges) | ERRATUM: DLMF allows `p = 0, ±1, ±2, …`, but `t^{−p}` is not integrable at `0` for `p ≥ 1` |
| 9.13.28 | **`dlmf_9_13_28`** | 9.13.35 at `p = 0` and 9.5.4 (`airyRay_eq_neg_reidB`) |
| 9.13.29 | **`dlmf_9_13_29`** | 9.13.33 + 9.13.28 |
| 9.13.30 | **`dlmf_9_13_30`** | Cauchy (entire integrand); 9.12.20 |
| 9.13.31 | **`dlmf_9_13_31_A`**, **`dlmf_9_13_31_B`** (`B₀`: `p ∈ ℤ`; `B₁–B₃`: `p ≤ 0`) | `∂_z f(z, p) = f(z, p − 1)` (dominated differentiation, `hasDerivAt_vray_reidF`, `hasDerivAt_reidB0`) + 9.13.32 (`ode_of_deriv`) |
| 9.13.32 | **`dlmf_9_13_32_A`** (all `p ∈ ℂ`), **`dlmf_9_13_32_B`** (`p ≤ 0`), **`dlmf_9_13_32_B0`** (`p ∈ ℤ`) | `−∫ d/dt[t^{1−p}e^{zt−t³/3}]`: vertex terms cancel on `𝓛_k`, vanish at `0` on `𝓘_k`, `∮ g′ = 0` on `𝓛₀` |
| 9.13.33 | **`dlmf_9_13_33`** | rotation of the paths, `cutPow_rot` (`cpow_rot` on `|ph(−t)| < π/3`) |
| 9.13.34 | **`dlmf_9_13_34`** (`p ∈ ℤ`) | rays paired by direction; primitive on the half-plane `ℜ(tω̄) > ¼` turns each pair into an arc (`pair_arc`); three arcs = clockwise unit circle |
| 9.13.35–9.13.37 | **`dlmf_9_13_35_37`** (`p ≤ 0`) | entire integrand: rays with the same direction from `0` and from the vertex differ by `G(vertex) − G(0)` (`reid_shift`) |

### §9.14 Incomplete Airy Functions — DONE (2026-12-16)

No numbered equations: §9.14 defines incomplete Airy functions as 9.5.4 with one limit replaced by a
variable `w`. File `Chapter9/Section14`: `airyIncLower z w = (2πi)⁻¹∫_{∞e^{−πi/3}}^{w}`,
`airyIncUpper z w = (2πi)⁻¹∫_{w}^{∞e^{πi/3}}` of `exp(t³/3 − zt)` (ray to `0`, then the segment
`[0, w]`).

| Item | Lean | Notes |
|---|---|---|
| definition | `airyIncLower`, `airyIncUpper`, `airyIncF`, `airySeg` | ray integrals = `R_{e^{±πi/3}}` of §9.5 (`vray_airyIncF`) |
| well-definedness | **`dlmf_9_14_lower_unique`** | path independence: the unique antiderivative of `(2πi)⁻¹e^{w³/3−zw}` tending to `0` at `∞e^{−πi/3}` |
| properties | **`dlmf_9_14_lower`**, **`dlmf_9_14_upper`** (derivative in `w`; limits `0` and `Ai(z)` along any ray `a + Re^{∓πi/3}`), **`dlmf_9_14_sum`** (`lower + upper = Ai`) | primitive on `ℂ`, `tendsto_primitive_airyIncF` (§9.13 toolkit) |

## Chapter 10: Bessel Functions

### §10.2 Definitions (`Azurite/Texts/DLMF/Chapter10/Section2.lean`, `Section2Nu.lean`, `Section2Y.lean`, `Section2Sing.lean`) — DONE 2026-12-17 except 10.2.5–10.2.6 asymptotics (DEFERRED to §10.17)

Definitions follow DLMF: `besselJ` is the series 10.2.2 with the principal `(½z)^ν` and `1/Γ = 0`
at the poles (Mathlib's `Γ(−n) = 0`), bridged to Mathlib `Complex.besselJ`
(`besselJ_eq_complexBesselJ`); `besselY` is 10.2.3 for `ν ∉ ℤ` and DLMF's limiting value 10.2.4 for
`ν ∈ ℤ`. Hankel functions are defined by 10.4.3 (`H^{(1,2)} = J ± iY`) because DLMF's
characterization (10.2.5–10.2.6) needs Hankel's expansions. Method: `J_ν = (½z)^ν G(¼z²)` with
`G(u) = ∑ c_k(ν)uᵏ` entire (`IsEntireCoeff`, `pseries`, `pshift`); `k(ν+k)c_k = −c_{k−1}` for every
`ν` (`besselC_rec`, from `1/Γ(s) = s/Γ(s+1)`) gives `uG″ + (ν+1)G′ + G = 0`; termwise
differentiation in `z` and in `ν` uses `|1/Γ(μ+k+1)| ≤ B` for `|μ| ≤ R`, `k ≥ ⌈R⌉`
(`exists_norm_inv_Gamma_le`) and Cauchy's estimate for `c_k′(ν)`. For `Y_n`, `D = ∂J_ν/∂ν =
ln(½z)J_ν + (½z)^ν ∑ c_k′(ν)(¼z²)^k` satisfies `z²D″ + zD′ + (z² − ν²)D = 2νJ_ν` (`besselJD_ode`).

| Item | Lean | Notes |
|---|---|---|
| 10.2.1 | **`dlmf_10_2_1_besselJ`**, `isODESolution_besselJ`; **`dlmf_10_2_1_besselY`**, `isODESolution_besselY`; `isODESolution_hankelH1`, `isODESolution_hankelH2`, `isODESolution_cylinderC` | on the cut plane `ℂ ∖ (−∞, 0]` (`slitPlane`), as `w″ + w′/z + (1 − ν²/z²)w = 0` (`IsODESolution`, §1.13) |
| "regular singularity at `z = 0` with indices `±ν`" | **`dlmf_10_2_1_regular`** (`IsRegularSingularity`), **`dlmf_10_2_1_indices`** (`FrobeniusData` with `∑fₛzˢ = 1`, `∑gₛzˢ = z² − ν²`; indicial polynomial `(α − ν)(α + ν)`) | §2.7(i) |
| "irregular singularity at `z = ∞` of rank 1" | **`dlmf_10_2_1_infinity`** (`HasRank … 0 1`, `IsIrregularSingularity` of the transformed equation at `ζ = 0`) | `RankOneData` (2.7.7) with `g₀ = 1` |
| 10.2.2 | `besselJ`, `besselJ_eq_mul_besselE`, **`besselJ_eq_complexBesselJ`** | Mathlib `Complex.besselJ` (`@[dlmf 10.2.E2]`) |
| "analytic … cut along `(−∞, 0]`" | **`dlmf_10_2_2_analytic`** | |
| "When `ν = n`, `J_ν(z)` is entire in `z`" | **`dlmf_10_2_2_entire_int`** | Mathlib `Complex.analyticAt_besselJ_int` |
| "For fixed `z (≠ 0)` each branch of `J_ν(z)` is entire in `ν`" | **`dlmf_10_2_2_entire_nu`** (principal), **`dlmf_10_2_2_entire_nu_branch`** (branch `exp(ν(ln ½z + 2πim)) E_ν(z)`, any `m ∈ ℤ`) | |
| "branch point at `z = 0` when `ν ∉ ℤ`"; "two-valued and discontinuous on the cut" (J, Y, H) | DONE in §10.11: **`besselJ_cut`**, **`besselY_cut`**, **`besselJ_not_continuousAt_cut`**, **`besselY_int_not_continuousAt_cut`** | the jumps across the cut are the continuation formulas 10.11.1–10.11.6 |
| 10.2.3 | `besselY`, **`dlmf_10_2_3`** | |
| 10.2.4 | **`dlmf_10_2_4`** (value), **`dlmf_10_2_4_limit`** (it is the limit of 10.2.3 as `ν → n`, `z ≠ 0`) | l'Hôpital with `J_{−n} = (−1)ⁿJₙ` (`besselJ_neg_int`) |
| "`Y_ν(z)` entire in `ν`" | **`dlmf_10_2_3_entire_nu`** (`z ≠ 0`) | removable singularities at `ν ∈ ℤ` |
| "`J_ν`, `Y_ν` real when `ν` real, `ph z = 0`" | **`besselJ_ofReal_im`**, **`besselY_ofReal_im`** (`x > 0`) | `im_deriv_eq_zero_of_real` for `∂J/∂ν` |
| 10.2.5, 10.2.6 | `hankelH1`, `hankelH2` (`J ± iY`, 10.4.3); asymptotics **`dlmf_10_2_5`**, **`dlmf_10_2_6`** proved in §10.17 (`Section17Hankel.lean`) | |
| "`H^{(1,2)}_ν(z)` entire in `ν`" | **`dlmf_10_2_5_entire_nu`**, **`dlmf_10_2_6_entire_nu`** | |
| Branch conventions (principal values) | the definitions use the principal `cpow`, `log` | |
| Cylinder functions `𝒞_ν` | `cylinderC A B ν z = A J_ν + B Y_ν`, **`cylinderC_combination`** (every combination of `J`, `Y`, `H^{(1)}`, `H^{(2)}`), `cylinderC_besselJ`, … | |
| Table 10.2.1 (numerically satisfactory pairs) | **`dlmf_table_10_2_1`** (`ℜν ≥ 0`, all five rows, on the logarithmic surface), `not_numSatInf_JY` (`J, Y` fail near `∞` in `0 ≤ ph z ≤ π`) (`Section25Table.lean`; 2026-12-31) | `NumSat` (`Chapter2/Section7NumSatPair.lean`): for each fixed `(A, B) ≠ 0`, `A(w₁, w₁′) + B(w₂, w₂′)` keeps a fixed proportion of the size of its terms at the end considered |

### §10.3 Graphics (`Azurite/Texts/DLMF/Chapter10/Section3.lean`) — DONE 2026-12-17 (figure content available from §10.2)

Figures only. Formalized: the values at `x = 0`, the moduli `M_ν`, `N_ν` (defined here from 10.18.1–10.18.2) as envelopes, and the symmetries of the complex surfaces.

| Item | Lean | Notes |
|---|---|---|
| Figures 10.3.1, 10.3.5: `J₀(0) = 1`, `J_ν(0) = 0` (`ν ≠ 0`) | **`dlmf_figure_10_3_1_J0_zero`**, **`dlmf_figure_10_3_5_zero`** | Mathlib `Complex.besselJ_zero` |
| Figures 10.3.2, 10.3.3: `M_ν`, `N_ν` envelope `±J_ν`, `±Y_ν`, `±J_ν′`, `±Y_ν′` | `besselM`, `besselN`; **`besselM_envelope`**, **`besselN_envelope`**; `M_ν, N_ν > 0`: `besselM_pos`, `besselN_pos` (§10.18) | |
| Figure 10.3.4 (`θ_ν`, `φ_ν`) | DONE in §10.18: `besselTheta`, `besselPhiD`, `strictMonoOn_besselTheta` | |
| Figures 10.3.1–10.3.8: oscillation, zeros, `Y_ν → −∞` as `x → 0+` | DEFERRED to §10.7, §10.21 | |
| Figures 10.3.9–10.3.16: symmetry in `y`, phase reversed | **`besselJ_conj`** (`J_{ν̄}(z̄) = conj J_ν(z)`, `ph z ≠ π`), `besselJD_conj`, **`besselY_conj`** (real `ν`), **`hankelH1_conj`** (`H^{(1)}_ν(z̄) = conj H^{(2)}_ν(z)`), **`dlmf_figure_10_3_9_symm`** | Mathlib `cpow_conj`, `Gamma_conj`, `HasDerivAt.conj_conj` |
| Figures 10.3.9, 10.3.11, 10.3.13 (`J₀`, `J₁`, `J₅` on `−10 ≤ x ≤ 10`): symmetric in `x` and `y` | **`besselJ_int_conj`** (whole plane), **`dlmf_figure_10_3_9_int`** | Mathlib `Complex.besselJ_int_neg` |
| Figures 10.3.15–10.3.16: "cut along the negative real axis" | DONE in §10.11 (`besselJ_cut`, `besselY_cut`, discontinuity lemmas) | |
| Figures 10.3.17–10.3.19 (`J̃_ν`, `Ỹ_ν`) | functions and limiting behavior in §10.24 (`dlmf_10_24_6`–`dlmf_10_24_9`) | |

### §10.4 Connection Formulas (`Azurite/Texts/DLMF/Chapter10/Section4.lean`) — DONE 2026-12-17

All identities for every `z` (principal branches as in §10.2). `ν ∉ ℤ`: algebra on 10.2.3 with `sin² + cos² = 1`; `ν = n`: from 10.2.4 and `J_{−n} = (−1)ⁿJₙ`. "Limiting values are taken when `ν = n`" (10.4.5, 10.4.7, 10.4.8): the right-hand sides tend to the (entire in `ν`) left-hand sides as `ν → n`, `z ≠ 0`.

| Eq. | Lean | Notes |
|---|---|---|
| 10.4.1 | **`dlmf_10_4_1_J`**, **`dlmf_10_4_1_Y`** | Mathlib `Complex.besselJ_neg_int` (`@[dlmf 10.4.E1]`) for `J` |
| 10.4.2 | **`dlmf_10_4_2_H1`**, **`dlmf_10_4_2_H2`** | |
| 10.4.3 | **`dlmf_10_4_3_H1`**, **`dlmf_10_4_3_H2`** (definitions `hankelH1`, `hankelH2`) | |
| 10.4.4 | **`dlmf_10_4_4_J`**, **`dlmf_10_4_4_Y`** | |
| 10.4.5 | **`dlmf_10_4_5`** (`ν ∉ ℤ`), **`dlmf_10_4_5_limit`** (`ν → n`) | `besselY_neg_of_not_int` |
| 10.4.6 | **`dlmf_10_4_6_H1`**, **`dlmf_10_4_6_H2`** (all `ν`) | |
| 10.4.7 | **`dlmf_10_4_7_J`**, **`dlmf_10_4_7_Y`** (`ν ∉ ℤ`), **`dlmf_10_4_7_limit`** | `tendsto_of_eq_off_int`, `eventually_not_int` |
| 10.4.8 | **`dlmf_10_4_8_J`**, **`dlmf_10_4_8_Y`** (`ν ∉ ℤ`), **`dlmf_10_4_8_limit`** | |

### §10.5 Wronskians and Cross-Products (`Azurite/Texts/DLMF/Chapter10/Section5.lean`) — DONE 2026-12-17

`𝒲` is `wronskian` (1.13.4). Each equation is stated as `𝒲 = cross-product ∧ 𝒲 = value` on the cut plane; the cross-product forms hold for every `z ≠ 0`. Method: with `q = ½z`, `u = q²`, `G_ν(u) = ∑ c_k(ν)uᵏ`, `G_{ν−1} = νG_ν + uG_ν′` and `G_ν′ = −G_{ν+1}`; `Φ(u) = −νG_νG_{−ν} + u(G_νG_{−ν}′ − G_ν′G_{−ν})` has `Φ′ = 0` (the two `G`-equations), so `Φ ≡ Φ(0) = −sin(νπ)/π` (reflection formula) — no limits `z → 0` are needed. For `Y_n` the derivative recurrence comes from differentiating the `J` recurrences in `ν` (`hasDerivAt_besselJ1_nu`: `∂_ν J_ν′ = ∂_z ∂_ν J_ν`, termwise).

| Eq. | Lean | Notes |
|---|---|---|
| 10.5.1 | **`dlmf_10_5_1`**, **`dlmf_10_5_1_cross`** (`z ≠ 0`) | `besselPhi_eq`, `besselG_sub_one`, `besselG_deriv_eq`; Mathlib `Complex.Gamma_mul_Gamma_one_sub` |
| 10.5.2 | **`dlmf_10_5_2`**, **`dlmf_10_5_2_cross`** (`z ≠ 0`; integers by continuity in `ν`, `eq_of_eq_off_int`) | `besselY_deriv_rec` |
| 10.5.3 | **`dlmf_10_5_3`** | |
| 10.5.4 | **`dlmf_10_5_4`** | |
| 10.5.5 | **`dlmf_10_5_5`** | |
| (10.6.2 for `J`, `Y`, used here; cited in §10.6) | `besselJ_deriv_sub`, `besselJ_deriv_add`, `besselY_deriv_rec`, `hasDerivAt_besselY_rec`; `besselJDz1_eq_add`, `besselJDz1_eq_sub` (the recurrences for `∂J_ν/∂ν`) | to be cited in §10.6 |

### §10.6 Recurrence Relations and Derivatives (`Azurite/Texts/DLMF/Chapter10/Section6.lean`) — DONE 2026-12-17

`𝒞_ν = A J_ν + B Y_ν` (`cylinderC A B`; `H^{(1,2)}` are `(1, ±i)`); identities on the cut plane (value recurrences for `z ≠ 0`). `Y_{ν−1} + Y_{ν+1} = (2ν/z)Y_ν`: algebra for `ν ∉ ℤ`, continuity in `ν` at the integers.

| Eq. | Lean | Notes |
|---|---|---|
| 10.6.1 | **`dlmf_10_6_1`**; `besselJ_rec`, `besselY_rec`, `cylinderC_rec` (`z ≠ 0`) | Mathlib `Complex.two_mul_self_mul_besselJ` (`@[dlmf 10.6.E1]`) for `J` |
| 10.6.2 | **`dlmf_10_6_2`**; `hasDerivAt_cylinderC`, `besselY_deriv_sub` | |
| 10.6.3 | **`dlmf_10_6_3`** (`J`, `Y`, `H^{(1)}`, `H^{(2)}`) | |
| 10.6.4 | `cylF A B p q λ ν z = z^p 𝒞_ν(λz^q)`; **`dlmf_10_6_4_rec`** (`λz^q ≠ 0`), **`dlmf_10_6_4_deriv`** (`z`, `λz^q` in the cut plane) | principal powers |
| 10.6.5 | **`dlmf_10_6_5`** | `hasDerivAt_cylF` |
| Onoe's quotients `z𝒞_{ν±1}/𝒞_ν` | Not formalized (pointer) | |
| 10.6.6 | `zdOp f = (1/z) f′`; **`dlmf_10_6_6_pos`**, **`dlmf_10_6_6_neg`** (`zdOp^[k]`) | `iterate_zdOp_of_eq` |
| 10.6.7 | **`dlmf_10_6_7`** (`iteratedDeriv`) | `alt_choose_diff` (Pascal) |
| 10.6.8 | `crossP`, `crossQ`, `crossR`, `crossS` | |
| 10.6.9 | **`dlmf_10_6_9`** (`a`, `b` in the cut plane) | `bessel_rules` |
| 10.6.10 | **`dlmf_10_6_10`** | `= 𝒲(a)𝒲(b)`, 10.5.2 |

### §10.7 Limiting Forms (`Azurite/Texts/DLMF/Chapter10/Section7.lean`) — §10.7(i) DONE 2026-12-17; §10.7(ii) DEFERRED to §10.17

"`∼` as `z → 0`" is Mathlib `IsEquivalent` along `𝓝[≠] 0` (all directions, principal branches). With `w = ½z`, each claim is a limit of `f(z)·w^{±ν}` (`isEquivalent_of_tendsto_mul`): `J_ν = w^ν G_ν(w²)`, `G_ν(0) = 1/Γ(ν+1)`; for `Y_n` (`n ≥ 1`) the only surviving term of 10.2.4 is `c₀′(−n) = (1/Γ)′(1−n) = (−1)^{n−1}(n−1)!` (`hasDerivAt_inv_Gamma_neg_nat`, new: `(1/Γ)′(−m) = (−1)^m m!`).

| Eq. | Lean | Notes |
|---|---|---|
| 10.7.1 | **`dlmf_10_7_1`** (`J₀ → 1`; `Y₀ ∼ (2/π) ln z`) | `besselY_zero_eq`, `tendsto_inv_log_nhdsNE` |
| 10.7.2 | **`dlmf_10_7_2`** (`H^{(1)}₀ ∼ (2i/π) ln z`, `−H^{(2)}₀ ∼ (2i/π) ln z`) | |
| 10.7.3 | **`dlmf_10_7_3`** (`ν ≠ −1, −2, …`) | `tendsto_besselJ_mul` |
| 10.7.4 | **`dlmf_10_7_4`** (`ℜν > 0`), **`dlmf_10_7_4_half`** (`ν = −½, −³⁄₂, …`) | `tendsto_besselY_mul_of_not_int`, `tendsto_besselY_mul_nat`; Mathlib `Complex.Gamma_mul_Gamma_one_sub` |
| 10.7.5 | **`dlmf_10_7_5`** (`ℜν > 0`, `ν ≠ ½, ³⁄₂, …`) | integers via 10.4.1 |
| 10.7.6 | **`dlmf_10_7_6`** (real `ν ≠ 0`: remainder `/ e^{|ν ph z|} → 0`) | |
| 10.7.7 | **`dlmf_10_7_7`** (`ℜν > 0`) | |
| "For `H^{(1,2)}_{−ν}` combine 10.4.6 and 10.7.7" | **`dlmf_10_7_7_neg`** | |
| "For `H^{(1,2)}_{iν}` combine 10.4.3, 10.7.3, 10.7.6" | Not formalized separately (immediate from `dlmf_10_7_3`, `dlmf_10_7_6`) | |
| 10.7.8 | **`dlmf_10_7_8`** (proved in §10.17, `Section17Derivs.lean`; remainder `/ e^{|ℑν|} → 0`) | 10.17.3–10.17.4 with `N = 1` on the positive axis |

### §10.8 Power Series (`Azurite/Texts/DLMF/Chapter10/Section8.lean`) — DONE 2026-12-17

| Item | Lean | Notes |
|---|---|---|
| "For `J_ν` see 10.2.2 and 10.4.1"; `ν ∉ ℤ`: 10.2.3, 10.4.7, 10.4.8 | §10.2, §10.4 | |
| 10.8.1 | **`dlmf_10_8_1`** (`n ∈ ℕ`, `z ≠ 0`) | from 10.2.4 and `∂J_ν/∂ν`; `besselCD_nat` (`c_k′(n) = −(−1)^k ψ(n+k+1)/(k!(n+k)!)`), `besselCD_neg_nat_lt` (`k < n`: zeros of `1/Γ`), `besselCD_neg_nat_add` (`k = n + j`), `hasDerivAt_inv_Gamma` (`(1/Γ)′ = −ψ/Γ`), `pseries_split` |
| 10.8.2 | **`dlmf_10_8_2`** (`z ≠ 0`; series over all `k`, the `k = 0` term is `0`) | Mathlib `Complex.digamma_nat_add_one`, `harmonic`; `besselJ_zero_series` |
| "For negative `n` use 10.4.1"; `H^{(1,2)}_n` via 10.4.3 | `dlmf_10_4_1_Y`, `dlmf_10_4_3_H1/H2` | |
| 10.8.3 | **`dlmf_10_8_3`** (`z ≠ 0`) | Cauchy product; coefficient identity `besselC_conv` = Vandermonde for falling factorials (Mathlib `Ring.descPochhammer_smeval_add`), `prod_desc_eq_asc` |

### §10.9 Integral Representations (`Azurite/Texts/DLMF/Chapter10/Section9.lean`, `Section9Schlafli`, `Section9Sommerfeld`, `Section9Zeta`) — DONE (stages 1–5 2026-12-17; 10.9.5, 10.9.12, 10.9.21 with §10.32, 10.9.28, 10.9.30 2026-12-24)

Staged: (1) Poisson 10.9.4 [done]; (2) 10.9.4 θ-form, 10.9.1, 10.9.2, 10.9.3 [done]; (3) Schläfli 10.9.6–10.9.7, Mehler–Sonine 10.9.8–10.9.12, 10.9.13–10.9.16; (4) contour integrals 10.9.17–10.9.25 (Hankel/Schläfli loops, Mellin–Barnes); (5) products 10.9.26–10.9.29; 10.9.28 needs `I_ν` (§10.25), 10.9.30 needs `K₀` (§10.25(ii)).

| Eq. | Lean | Notes |
|---|---|---|
| 10.9.4 (second form, `ℜν > −½`) | **`dlmf_10_9_4_t`** | cosine series integrated termwise (`intervalIntegral.hasSum_integral_of_dominated_convergence`, bound `cosh|z|·(1−t²)^{ℜν−½}`, `intervalIntegrable_one_sub_sq_rpow`); moments `integral_pow_mul_one_sub_sq_cpow` (= ½B(k+½, ν+½), substitution `s = t²` by `integral_image_eq_integral_abs_deriv_smul`); `Gamma_nat_add_half_mul_factorial` (Legendre duplication) |
| 10.9.4 (first form) | **`dlmf_10_9_4_theta`** | `t = cos θ` (`cos_image_Ioo`, `sq_cpow_mul_self`), evenness on `(−1, 1)`, `intervalIntegrable_poisson` |
| 10.9.1 | **`dlmf_10_9_1`** (both forms) | 10.9.4 at `ν = 0`; `integral_cos_sin_eq_cos_cos` (period `π`, shift by `π/2`) |
| 10.9.2 | **`dlmf_10_9_2`** (`n ∈ ℤ`, both forms) | `integral_exp_sin_mul_exp` (Fourier coefficients of `e^{iz sin θ}`; `sin_pow_eq_sum`, `integral_exp_int_mul_I`, `fourierS`, `Function.Injective.hasSum_iff`), `integral_neg_pi_pi_eq_add_neg` |
| 10.9.3 | **`dlmf_10_9_3`** (`z ≠ 0`) | 10.8.2; `integral_cos_cos_half`; `hasSum_integral_cos_cos_log_sin` (termwise); `logMoment_eq` (`= −(π/2) w_k (ln 2 + H_k/2)`, IBP `logMoment_rec` with Mathlib `integral_log_sin_zero_pi_div_two`), `integral_cos_pow_two_mul` (Wallis), `wallisW` |
| 10.9.19 (as the summed keyhole loop) | `besselJ_eq_schlafliLoop` (`Section9Schlafli.lean`) | Hankel's loop 5.9.2 (`hankelLoop_eq`) for each `1/Γ(ν+k+1)`, summed termwise on the rays (`hasSum_schlafliRay`) and the arc (`hasSum_schlafliArc`); `integrableOn_rpow_mul_exp_neg_Ioi` |
| 10.9.6 | **`dlmf_10_9_6`** (`ℜz > 0`), `dlmf_10_9_6_real` (`z = x > 0`) | loop with `δ = x/2` (`schlafliK_arc`, `schlafliK_ray`, `integral_schlafli_ray_subst`); identity theorem on `ℜz > 0` (`differentiable_schlafliC`, `differentiableOn_schlafliT`, `exp_mul_sub_sinh_le`) |
| 10.9.7 | **`dlmf_10_9_7`** (`ℜz > 0`, all `ν`) | `ν ∉ ℤ`: 10.9.6 at `±ν`, `integral_cos_add_eq`; integers: continuity in `ν` (`continuous_schlafliT`, `continuous_schlafliS`, `eq_of_eq_off_int`) |
| 10.9.8 | **`dlmf_10_9_8_J`**, **`dlmf_10_9_8_Y`** (`x > 0`, `|ℜν| < 1`; improper integrals as `R → ∞` limits of `∫₀^R`) | the two Hankel limits at `x` (`tendsto_integral_hankelH1`, `tendsto_integral_hankelH2_real`), evenness `intervalIntegral_even_mul_cexp`, `sin_mul_exp_split`, `cos_mul_exp_split`, `mehler_split` (`Section9Sommerfeld.lean`) |
| 10.9.9 | **`dlmf_10_9_9_J`**, **`dlmf_10_9_9_Y`** | 10.9.8 at `ν = 0` |
| 10.9.10 | **`dlmf_10_9_10`** (`ℑz > 0`); truncated form `tendsto_integral_hankelH1` (`ℜz > 0`, `ℑz ≥ 0`, and `ℑz > 0` or `|ℜν| < 1`) | Sommerfeld path: Cauchy on two rectangles (`sommerfeld_rect`) moves `−R → 0 → πi → R + πi` onto `ℑw = π/2`; vertical sides → 0 (`tendsto_sides`: Jordan's inequality `sideK_le_jordan` when `|ℜν| < 1`, `sideK_le_min` when `ℑz > 0`); the path value is `πi H^{(1)}` by 10.9.6–10.9.7 (`pi_I_mul_hankelH1`, `integral_schlafliY_eq`); continuation from the first quadrant (`differentiableOn_hankelInt`, `integrable_exp_abs_sub_sinh_abs`) |
| 10.9.11 | **`dlmf_10_9_11`** (`ℑz < 0`) | conjugation: `besselY_conj_general`, `hankelH1_conj_general` (complex `ν`) |
| 10.9.12 | **`dlmf_10_9_12`** (`\|ℜν\| < ½`, `x > 0`; limits of `∫₁^R`) | `Section32Poisson.lean` (2026-12-24): 10.32.8 continued to `z = ∓ix` (`tendsto_integral_exp_sq_sub_one_boundary`, by parts on `[2, ∞)`) |
| 10.9.5 | **`dlmf_10_9_5`** (`ℜν > −½`, `ℜz > 0`) | `Section32Poisson.lean` (2026-12-24): Cauchy on `[0, 1] × [0, ∞)` (`integral_poissonC_quarter`) with the Laplace representation of `H^{(1)}` (`hankelH1_eq_poissonC`); continuation in `ν` |
| 10.9.13 | **`dlmf_10_9_13`** (`ℜ(z ± ζ) > 0`, `(z²−ζ²)^{1/2} = (z+ζ)^{1/2}(z−ζ)^{1/2}`); **`dlmf_10_9_13_ser`** (DLMF's `ℜ(z + ζ) > 0`, left side as the entire continuation `(½(z+ζ))^ν Σ (−¼(z²−ζ²))^k/(k!Γ(ν+k+1))`) | `Section9Zeta.lean`: right side = `(2πi)⁻¹ ×` Schläfli loop of `G(w) = exp(½a eʷ − ½b e⁻ʷ − νw)`, `a = z+ζ`, `b = z−ζ` (`zetaLoop_zero`); real shift of the loop (`zetaLoop_eq`, Cauchy on a rectangle) reduces `a = r b` to 10.9.6 (`zetaLoop_shift`, `zetaLoop_ray`); continuation in `a` then in `b` (`zetaLoop_eq_ser_of_re_pos`, `zetaLoop_eq_ser`); branch identity `cpow_div_mul_besselJ` |
| 10.9.14 | **`dlmf_10_9_14`** (`ℜ(z ± ζ) > 0`, all `ν`) | `ν ∉ ℤ`: 10.9.13 at `(ν, ζ)` and `(−ν, −ζ)`, `θ ↦ π − θ`; integers: continuity in `ν` (`continuous_zetaRay_nu`) |
| 10.9.15 | **`dlmf_10_9_15`** (`ℑ(z ± ζ) > 0`) | `(a, b)` form `integral_hankelAB_eq`: real translation `t ↦ t + ½ ln r` on the ray `a = r b` (`integral_hankelAB_ray`), continuation in `a` (`differentiableOn_hankelAB`). Branch: `(z²−ζ²)^{1/2}` must be `(z+ζ)^{1/2}(z−ζ)^{1/2}`; the principal branch fails (`ζ = 0`, `z = −1 + i`) — see errata |
| 10.9.16 | **`dlmf_10_9_16`** (`ℑ(z ± ζ) < 0`) | conjugation of 10.9.15 |
| 10.9.17 | **`dlmf_10_9_17`** (`ℜz > 0`, contour `∞ − πi → α − πi → α + πi → ∞ + πi`, any real `α`) | `Section9Contour.lean`: the Schläfli loop `zetaLoop` at `ζ = 0` (`zetaG_self`, `zetaSer_self`, `zetaLoop_eq`) |
| 10.9.18 | **`dlmf_10_9_18_H1`**, **`dlmf_10_9_18_H2`** (`ℜz > 0`, paths `−∞ → 0 → ±πi → ∞ ± πi`) | `pi_I_mul_hankelH1`; `H^{(2)} = 2J − H^{(1)}` with 10.9.17 |
| 10.9.19 | **`dlmf_10_9_19`** (keyhole of radius `δ`, `t^{−ν−1}` continuous, principal on the positive axis) | = `besselJ_eq_schlafliLoop` |
| 10.9.20 | **`dlmf_10_9_20`** (`ν ≠ ½, 3/2, …`, `z ≠ 0`; loop = keyhole `hankelLoop20` of radius `δ ∈ (0, 1)` around `t = 1`, branches explicit) | loop independent of `δ` (`hasDerivAt_hankelLoop20`: circle part in log-coordinates, Cauchy on a rectangle `keyCircle_eq`); `δ → 0` for `ℜν > −½` gives `2i cos νπ` × Poisson (`hankelLoop20_eq`, 10.9.4); `π/(Γ(½−ν)Γ(ν+½)) = cos νπ` (`pi_mul_inv_Gamma_half`); identity theorem in `ν` (`differentiable_intervalIntegral_mul_cexp`, `differentiable_hankelLoop20`) |
| 10.9.21 | **`dlmf_10_9_21_H1`**, **`dlmf_10_9_21_H2`** (`ν ≠ ½, 3/2, …`, `ℜz > 0`; keyholes `hankelLoop21`, `hankelLoop21'` of radius `δ ∈ (0, 1)`) | `Section32Loop.lean` (2026-12-24): as 10.9.20; `δ → 0` gives `2cos νπ ∫` along `1 + i[0, ∞)`; `H^{(2)}` by conjugation |
| 10.9.22 | **`dlmf_10_9_22`** (`ℜν > 0`, `x > 0`, line `ℜt = −a`, `0 < a < ½ℜν`) | `Section9MellinBarnesJ.lean`: `t ↦ −t` gives the 10.9.23 integrand on `ℜs = a`; residues on `[−N−½, a] × [−T, T]` (`rect_mbJ`); `T → ∞` by 5.11.9 (`exists_Gamma_vertical_bounds`, `exists_bound_mbJ_vertical`, `tendsto_mbJ_horizontal`, `integrable_mbJ_vertical`); `N → ∞` by the factorial ratio `norm_mbJ_shift_le` |
| 10.9.23 | **`dlmf_10_9_23`** (`z ≠ 0`, path `−∞ − ic → d − ic → d + ic → −∞ + ic`) | residues `residue_mbJ` (via `GammaNum`, `residue_eq_of_eq_div_add`) on `[−N−½, d] × [−c, c]` (`rectBoundary_eq_sum_residues`); decay to the left by reflection and `|Γ(w)| ≥ m(⌊ℜw⌋ − 1)!` (`exists_norm_Gamma_ge_factorial`, `exists_bound_mbJ`, `integrableOn_mbJ_Iic`, `tendsto_mbJ_left`) |
| 10.9.24 | **`dlmf_10_9_24`** (`ℑz > 0`, `c > max(ℜν, 0)`) | `Section9MellinBarnes.lean`: on `z = iy`, Mellin inversion (1.14.35) of `K(y) = ∫ e^{−y cosh t − νt}` with `𝓜K(s) = 2·4^{s/2−1}Γ((s+ν)/2)Γ((s−ν)/2)` (Fubini `integrable_kF`, 5.12.7 `integral_exp_div_cosh_cpow`); continuation in `z` (`differentiableOn_mbH`, locally uniform `arg` bounds) |
| 10.9.25 | **`dlmf_10_9_25`** (`ℑz < 0`) | conjugation of 10.9.24 |
| 10.9.26 | **`dlmf_10_9_26`** (`ℜ(μ + ν) > −1`, `z ≠ 0`) | `Section9Products.lean`: termwise integration of `J_{μ+ν}(2z cos θ)` (`intervalIntegral.hasSum_integral_of_dominated_convergence`, `intervalIntegrable_cos_rpow`), each term by 5.12.5, compared with 10.8.3 (`dlmf_5_2_5` for `(λ+k+1)_k`) |
| 10.9.27 | **`dlmf_10_9_27`** (corrected: `ℜν > −½`, `z, ζ ≠ 0`, `ph z + ph ζ ∈ (−π, π]`); **`gegenbauer_general`** (all `z, ζ ≠ 0`: RHS · `z^ν ζ^ν` = `(zζ)^ν` · LHS) — ERRATUM | `Section9Gegenbauer.lean`: RHS = `(zζ)^ν Ψ(ζ)` (`integral_gegenbauer_eq`); `ζΨ″ + (2ν+1)Ψ′ + ζΨ = 0` (`gegΨ_ode`) since the Bessel operator of the integrand is `∂_θ[sin^{2ν+1}θ E(zζ sin²θ) sin((z−ζ)cos θ)]` (`hasDerivAt_gegH`, E-equation `pseries_besselC_ode`); differentiation under the integral with `K sin^{2ℜν}θ` bounds; uniqueness of entire solutions vanishing at 0 (`eq_zero_of_bessel_ode`, iterated derivatives + Taylor); constants by Poisson 10.9.4 (`gegΨ_zero_poisson`) and Legendre duplication |
| 10.9.28 | **`dlmf_10_9_28`** (`ℜν > −1`, `z, ζ ≠ 0`, `I_ν(zζ/t)` with `ph z + ph ζ − ph t`; limit of `∫_{c−iT}^{c+iT}`), **`dlmf_10_9_28_principal`** (`\|ph z + ph ζ\| ≤ ½π`) — IMPRECISION (branch) | `Section9WeberInv.lean` (2026-12-24): 10.22.67 is a Laplace transform (`laplace_weberF`, continued in `z`, `ζ`); inversion 1.14.20 |
| 10.9.29 | **`dlmf_10_9_29`** (`x > 0`, line `ℜt = σ`, `−ℜ(μ+ν)/2 − ¼ < σ < 0`) | `Section9ProductsMB.lean`: residues `residue_mbP` (= `−` the 10.8.3 terms, `mbPh_term_eq`, `hasSum_dlmf_10_8_3`); rectangles `rect_mbP`; five-Gamma vertical bound `exists_bound_mbP_vertical` (5.11.9); right lines vanish by the one-step ratio `norm_mbP_succ_le`, `norm_mbP_add_nat_le` |
| 10.9.30 | **`dlmf_10_9_30`** (`ℜz > 0`, all `ν`) | `Section9Nicholson.lean` (2026-12-24): `besselK_mul_boundary` — limit `θ → ½π` of the convolution formula for `K_μ(xe^{iθ})K_ν(xe^{−iθ})` — with `μ = ν`; continuation in `z` |

### §10.10 Continued Fractions (`Azurite/Texts/DLMF/Chapter10/Section10.lean`) — DONE 2026-12-17; hypotheses reduced to DLMF's 2026-12-25 (gate235)

General theorem **`cfConverges_of_minimal`** (one half of Pincherle's theorem): `f_k = b_{k+1}f_{k+1} + a_{k+2}f_{k+2}`, `f₀ ≠ 0`, `f_k ≠ 0` for large `k`, `a_{k+1}f_{k+1}/f_k → 0`, contracting far tails ⇒ the fraction converges to `b₀ + a₁f₁/f₀`. Zeros among the `f_k` are allowed: the far tail approximants tend to the exact tail without reaching it, and only finitely many tail values make a denominator vanish (`finite_not_cfNonzero`); the head is 1.12.21. Smallness from `Γ(μ+1)(½z)^{−μ}J_μ → 1` (`tendsto_Gamma_mul_pseries`, `tendsto_scaled_ratio`). Both signs of the recurrence at once: `cfConverges_rec_one`, `cfConverges_rec_two`.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.10.1 | **`dlmf_10_10_1`** (`z ≠ 0`, `J_{ν−1}(z) ≠ 0`; `besselKA`, `besselKB`) | `|bₙ| → ∞` contraction |
| 10.10.2 | **`dlmf_10_10_2`** (`ν ≠ 0, −1, …`, `J_{ν−1}(z) ≠ 0`; `besselSA`, `besselSB`) | `aₙ → 0` contraction; `z = 0` included |

### §10.11 Analytic Continuation (`Azurite/Texts/DLMF/Chapter10/Section11.lean`) — DONE 2026-12-17

The continuation is on the Riemann surface of `ln z` in the coordinate `w` (`z = eʷ`, `z e^{mπi}` ↦ `w + mπi`): `besselJL ν w = e^{ν(w − ln 2)} E_ν(eʷ)` (entire in `w` and `ν`), `besselYL` by 10.2.3/10.2.4, `hankelH1L`/`hankelH2L` by 10.4.3; on the principal sheet they are the principal functions (`besselJL_log`, `besselYL_log`, `hankelH1L_log`, `hankelH2L_log`).

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.11.1 | **`dlmf_10_11_1`** | evenness of `E_ν` |
| 10.11.2 | **`dlmf_10_11_2`** (`ν ∉ ℤ`) | |
| 10.11.3, 10.11.4 | **`dlmf_10_11_3`**, **`dlmf_10_11_4`** (`ν ∉ ℤ`) | exponential forms, `E = e^{νπi}`, `q = e^{mνπi}` |
| 10.11.5 | **`dlmf_10_11_5`** (all `ν`) | `ν ∉ ℤ` from 10.11.3/10.11.4 at `m = ±1`; `ν = n` from 10.11.7/10.11.8 |
| 10.11.6–10.11.8 ("limiting values") | **`dlmf_10_11_6`**, **`dlmf_10_11_7`**, **`dlmf_10_11_8`** | the integer-order `Y_n` (10.2.4) on the surface; 10.11.1 differentiated in `ν` (`besselJLD_shift`), `J_{−n} = (−1)ⁿJ_n` on every sheet (`besselJL_neg_int`) |
| 10.11.9 | **`dlmf_10_11_9`** (real `ν`, `ph z ≠ π`, `z ≠ 0`), **`dlmf_10_11_9_complex`** ("replace `ν` by `ν̄`"), **`dlmf_10_11_9_surface`** (whole surface) | `besselE_conj`, `besselJL_conj`, `besselYL_conj`, `hankelH1L_conj`, `hankelH2L_conj` |
| §10.2(ii) "branch point at `z = 0`", "two-valued and discontinuous on the cut" (deferred from §10.2, §10.3) | **`besselJ_cut`** (limits `e^{±νπi}J_ν(x)` from above/below at `−x`), **`besselY_cut`**, **`besselJ_not_continuousAt_cut`** (`ν ∉ ℤ`, `J_ν(x) ≠ 0`), **`besselY_int_not_continuousAt_cut`** (jump `4i(−1)ⁿJ_n(x)`) | generic `tendsto_cut_of_log`, `not_continuousAt_of_cut`; Hankel limits follow from `J`, `Y` |

### §10.12 Generating Function and Associated Series (`Azurite/Texts/DLMF/Chapter10/Section12.lean`) — DONE 2026-12-17

Series as `HasSum` (`ℤ`-indexed for 10.12.1). Proofs: 10.12.1 is the Cauchy product of `e^{zt/2}` and `e^{−z/(2t)}` regrouped by `m = a − b` (`genEquiv`, `HasSum.prod_fiberwise`, `hasSum_fiber`); 10.12.2 pairs `±m` (`hasSum_pair`, `J_{−n} = (−1)ⁿJ_n`) at `t = e^{±iθ}`; 10.12.3 is 10.12.2 at `π/2 − θ`. For 10.12.6 DLMF differentiates in `θ`; instead the recurrence 10.6.1 turns 10.12.1 into `∑ m t^m J_m = ½z(t + t⁻¹)G` (`hasSum_genS1`) and `∑ m² t^m J_m` (`hasSum_genS2`), evaluated at `t = ±i`.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.12.1 | **`dlmf_10_12_1`** (`t ≠ 0`, all `z`) | |
| 10.12.2 | **`dlmf_10_12_2`** (`z, θ ∈ ℂ`) | `jacobiAnger_core`; even/odd extraction `hasSum_even_of_odd_zero`, `hasSum_odd_of_even_zero` |
| 10.12.3 | **`dlmf_10_12_3`** | |
| 10.12.4 | **`dlmf_10_12_4`** | 10.12.2 at `θ = 0` |
| 10.12.5 | **`dlmf_10_12_5`** | 10.12.3 at `θ = 0` |
| 10.12.6 | **`dlmf_10_12_6`** | see above; no termwise differentiation needed |

### §10.13 Other Differential Equations (`Azurite/Texts/DLMF/Chapter10/Section13.lean`, `Section13Products.lean`) — DONE 2026-12-17

Cylinder functions `𝒞_ν = cylinderC A B ν`, `𝒟_μ = cylinderC A' B' μ` (principal branches); each equation holds at `z` in the cut plane with the arguments of the cylinder functions in the cut plane (`λ ≠ 0` etc. are then implied). Derivatives are `deriv`/`iteratedDeriv`.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.13.5 | **`dlmf_10_13_5`** (`w = cylF A B r q λ ν = z^r 𝒞_ν(λz^q)`) | master; chain rule on Bessel's equation (`hasDerivAt_cylinderC_ode`) |
| 10.13.1 | **`dlmf_10_13_1`** | 10.13.5, `r = ½`, `q = 1` |
| 10.13.2 | **`dlmf_10_13_2`** | `r = q = ½` |
| 10.13.3 | **`dlmf_10_13_3`** (`p ≠ 0`) | `r = ½`, `q = p/2`, `λ ↦ 2λ/p`, `ν = 1/p` |
| 10.13.4 | **`dlmf_10_13_4_upper`**, **`dlmf_10_13_4_lower`** | both signs (the V1.0.8 generalization) |
| 10.13.6 | **`dlmf_10_13_6`** | |
| 10.13.7 | **`dlmf_10_13_7`** (`w = 𝒞_ν′`) | |
| 10.13.8 | **`dlmf_10_13_8`** (`n ≥ 1`, any `k ∈ ℤ`; DLMF lists `k = 0, …, 2n − 1`) | solution `z^{n/2}𝒞_n(2λe^{kπi/n}z^{1/2})` (checked numerically against the flattened HTML); `n` steps of `(z^{ν/2}𝒞_ν(μ√z))′ = ½μ z^{(ν−1)/2}𝒞_{ν−1}` then `n` of `(z^{−ν/2}𝒞_ν)′ = −½μ z^{−(ν+1)/2}𝒞_{ν+1}` (10.6.5; `iterate_deriv_chain`, `cylPhi`, `cylPsi`) |
| 10.13.9 | **`dlmf_10_13_9`** | 1.13.23 (`dlmf_1_13_23`) with `f = 1/z`, `g = 1 − ν²/z²` |
| 10.13.10 | **`dlmf_10_13_10`** | `deriv_three_mul` with `U = z𝒞_ν` |
| 10.13.11 | **`dlmf_10_13_11`** (`ϑ = thetaOp`) | `ThetaJet` calculus: `ϑ𝒞 = z𝒞′`, `ϑ(z𝒞′) = (ν² − z²)𝒞`; the four `ϑ`-levels of `𝒞_ν𝒟_μ` explicitly |
| Kamke, Watson references | not formalized (pointers) | |

### §10.14 Inequalities; Monotonicity (`Azurite/Texts/DLMF/Chapter10/Section14.lean`, `Section14Watson.lean`, `Section14Paris.lean`, `Section14Hansen.lean`) — DONE 2026-12-17 (except the 𝐊 identification, with §10.20)

Proof sources (Watson 1922 = 1944 pagination; scan at archive.org `treatiseontheory00watsuoft`): §5.51 (5) p. 152, §13.42 pp. 405–406 (10.14.1); §8.5 pp. 252–255 (10.14.5, 10.14.6); §8.51–8.53 pp. 256–259 (10.14.2); Paris (1984) reconstructed by a Riccati argument (10.14.7).

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.14.1 (`|J_ν(x)| ≤ 1`, `ν ≥ 0`) | **`dlmf_10_14_1_one`** | not Watson's route: `|J_μ(x)| ≤ 2` from Schläfli 10.9.6 (`norm_besselJ_le_two`), then Neumann's 10.9.26 gives `|J_ν|² ≤ sup|J_{2ν}|` (`norm_besselJ_sq_le`), so `|J_ν| ≤ 2^{2^{−k}}` for all `k` (`norm_besselJ_le_iter`); `x < 0` by `norm_besselJ_neg_ofReal` |
| 10.14.1 (`|J_ν(x)| ≤ 2^{−½}`, `ν ≥ 1`) | **`dlmf_10_14_1_half`** | Watson §13.42 (10) via `μ = ν − 1`: finite sums `F_N = J_μ² + 2∑_{n≤N} J_{μ+n}²` with `F_N′ = (2μ/x)J_μ² − 2J_{μ+N}J_{μ+N+1}` (`hasDerivAt_hansenF`, telescoping by 10.6.1); instead of Weber–Schafheitlin: `G(X) = (1/2π)∫ mbP(X, σ+iτ)·μ/(σ+iτ+μ)` from 10.9.29 (`hansenG`), `G′ = (2μ/X)J_μ²` (`hasDerivAt_hansenG`), `G(0⁺) = 0`, one contour shift past `t = −μ` (residue 1, `rect_hansenK`, `integral_hansenK_shift`) gives `G → 1`, so `ℜG ≤ 1`; `F_N = ℜG − 2∫₀ˣJ_{μ+N}J_{μ+N+1}` (`μ = 0`: `1 − 2∫…`), error `→ 0` by 10.14.4 and `Γ(μ+N+1) ≥ Γ(μ+1)N!` |
| 10.14.2 | **`dlmf_10_14_2`** (`J_ν(ν)` real, positive, `<` bound) | Watson §8.53: `(F′/θ²)′ = (θ − sc)/(θ³H^{3/2})·(θ²csc²θ + θcot θ − 2)(θ + sc − 2θ²cot θ) ≥ 0` (`hasDerivAt_watsonDF_div`, coefficients by ideal reduction mod `√H² = H`, `c² + s² = 1`), §8.51 (i), (ii) (`watson_ineq_i`, `watson_ineq_ii`); shortcut instead of `F/θ³`: `F′/θ² ≥ lim₀ = 4/(3√3)` (`tendsto_watsonDF_div` from `Real.sin_bound`, `Real.cos_bound`), so `F ≥ (4/(9√3))θ³` (`watsonF_one_ge`); `integral_exp_neg_mul_rpow`, tail `(π, ∞)` positive; constant via cubes and `Γ(4/3)Γ(2/3) = 2π/(3√3)` |
| 10.14.3 | **`dlmf_10_14_3`** | Bessel's integral 10.9.2, `|cos w| ≤ e^{|ℑw|}` |
| 10.14.4 | **`dlmf_10_14_4`** (`ν ≥ −½`) | Poisson 10.9.4 (`integral_one_sub_sq_rpow` = `√πΓ(ν+½)/(2Γ(ν+1))`); `ν = −½` as limit `ν → −½⁺` |
| 10.14.5 | **`dlmf_10_14_5`** (`ν ≥ 0`, `0 < x ≤ 1`) | Watson §8.5 (1) **`besselJ_mul_eq_integral_watsonF`**: the contour deformation is done with a primitive `P` of the entire `f(w) = e^{ν(x sinh w − w)}` (`Differentiable.isExactOn_univ`): `ℑP` along Watson's path (`watson_path`: `x sinh w − w = −F`), the imaginary axis and horizontal segments, limits `θ → 0⁺` (`im_primitive_ofReal`) and `θ → π⁻` (dominated convergence, `tendsto_horizontal_pi`), then Schläfli 10.9.6; (3) `hasDerivAt_watsonF`, (5) `watsonF0_le`; `besselJ_mul_pos` |
| 10.14.6 | **`dlmf_10_14_6`** (`ν > 0`, `0 < x ≤ 1`) | Watson §8.5 (2) **`deriv_besselJ_mul_eq`** (`0 < x < 1`; (6) `hasDerivAt_watsonF_x`, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`); (7) **`watsonF_ge_lemma7`** via `(1+x²)G − (θ − x²sc)² ≥ x²((θ+sc)² − 2s²(1+c²)) ≥ 0` (`watson_lemma7_aux`, derivative `4c²(θ − sc)`) instead of Watson's maximum argument; the bound via `θ ↦ ∫₀^{√G} e^{−cw²}` and `integral_gaussian_Ioi` (`integral_exp_watsonG_le`); `x = 1` by continuity |
| 10.14.7 | **`dlmf_10_14_7`** (`ν ≥ 0`, `0 < x ≤ 1`; the quotient is real) | Paris (1984) unavailable; elementary reconstruction: `J_ν`, `J_{ν+1} > 0` on `(0, ν]` (`besselJR_pos`, Watson's representation); `z^{−ν}J_ν` decreasing (`rpow_neg_mul_besselJR_anti`); `r = J_{ν+1}/J_ν` Riccati `r′ = 1 − (2ν+1)r/z + r²` (`hasDerivAt_besselJR_ratio`), `r → 0` at `0⁺` (`tendsto_besselJR_ratio`), barrier `image_le_of_deriv_right_lt_deriv_boundary'` gives `J_{ν+1} ≤ J_ν` (`besselJR_succ_le`); `z^{−ν}e^{z}J_ν` increasing |
| 10.14.8 (Kapteyn) | **`dlmf_10_14_8`** | `2πJ_n(Z) = ∫_{−π}^{π} e^{iZ sin θ − inθ} dθ` shifted to `ℑθ = −ln|t₀|` (`integral_besselIntegrand_shift`, Cauchy on a rectangle, periodic sides cancel), `t₀ = (1+w)/z`: `½z(t − t⁻¹) = w cos φ + i sin φ` (`kapteyn_circle`) |
| 10.14.9 | **`dlmf_10_14_9`** on `kapteynRegion` (`|z e^w/(1+w)| ≤ 1`); **`dlmf_10_14_9_domK`** on DLMF's `𝐊` (`Section20CxKap`) | identification DONE 2026-12-21: `kapteynRegion_eq_domK`: `kapteynRegion = 𝐊 ∪ {x ∈ ℝ : |x| ≥ 1}` (not `= 𝐊`: on the real rays `|x| ≥ 1`, `w = ±i(x² − 1)^{1/2}` gives modulus exactly `1`) |
| Cited literature (Lorch, Siegel–Sleator, Laforgia, Neuman, Landau, Muldoon–Spigler) | pointers, not formalized | |

### §10.15 Derivatives with Respect to Order (`Azurite/Texts/DLMF/Chapter10/Section15.lean`, `Section15Half.lean`) — DONE 2026-12-17

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.15.1 | **`dlmf_10_15_1`** (`ν ≠ −1, −2, …`), `dlmf_10_15_1_neg` | termwise differentiation of the series; `besselCD_eq` via `hasDerivAt_inv_Gamma` (`(1/Γ)′ = −ψ/Γ`) |
| 10.15.2 | **`dlmf_10_15_2`** (`ν ∉ ℤ`) | differentiate 10.2.3 on the open set `sin(νπ) ≠ 0` |
| 10.15.3, 10.15.4 | **`dlmf_10_15_3`**, **`dlmf_10_15_4`** | not by L'Hôpital: the order derivatives `∂J_ν/∂ν`, `∂Y_ν/∂ν` obey the differentiated recurrence (`order_deriv_rec`, `besselJD_rec`, `besselYD_rec`); the finite sum `ordS` obeys the same inhomogeneous recurrence (`ordV_identity`, `ordS_rec`), and the cases `n = 0, 1` (10.15.5) start a two-step induction (`eq_ordS`); `besselY_neg_all` (`Y_{−ν} = cos(νπ)Y_ν + sin(νπ)J_ν` for all `ν`), `besselYD_neg` |
| 10.15.5 | **`dlmf_10_15_5`** | |
| 10.15.6, 10.15.7 | **`dlmf_10_15_6`**, **`dlmf_10_15_7`** (`x > 0`) | `h = √(πx/2)∂J_ν/∂ν` at `ν = ±½` and `T = Ci(2x) sin x − Si(2x) cos x` (resp. `Ci(2x) cos x + Si(2x) sin x`) solve the same `y″ + y = ±(sin x or cos x)/x²` (`hasDerivAt_ordH1` from `besselJDz_ode`; `hasDerivAt_ordT1`, `hasDerivAt_ordT71`); the difference extends through `0` (logarithms cancel; `ordG`, `ordG7`) with `G(0) = G′(0) = 0` by `ψ(3/2) = 2 − γ − 2 ln 2`, `ψ(½) = −γ − 2 ln 2`; `eq_zero_of_harmonic` (constant `g cos − g′ sin`, `g sin + g′ cos`). DLMF's note "`2/(πx) sin x`" for the inhomogeneous term is the rendering of `√(2/(πx)) sin x`, not an erratum. `besselJ_half`, `besselJ_neg_half` from the series |
| 10.15.8, 10.15.9 | **`dlmf_10_15_8`**, **`dlmf_10_15_9`** (`x > 0`) | 10.15.2 at `ν = ±½` (`cot = 0`, `csc = ±1`) with 10.15.6, 10.15.7 |

### §10.16 Relations to Other Functions (`Azurite/Texts/DLMF/Chapter10/Section16.lean`) — DONE 2026-12-17 except 10.16.3, 10.16.4, 10.16.6, 10.16.8 (DEFERRED)

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.16.1 | **`dlmf_10_16_1`** (`z ∉ (−∞, 0]`) | series (`besselE_half_eq`, `besselE_neg_half_eq`); `(2/(πz))^{1/2} = √(2/π)/z^{1/2}` needs `ph z ≠ π` (`two_div_pi_cpow_half`); `Y_{±1/2}` from 10.2.3 |
| 10.16.2 | **`dlmf_10_16_2`** (`z ∉ (−∞, 0]`) | from 10.16.1 |
| Airy functions | pointer to §9.6(i)–(ii) (deferred with §9.6) | |
| 10.16.3, 10.16.4 | **`dlmf_10_16_3`**, **`dlmf_10_16_4`** (`Chapter12/Section14Bessel.lean`) | `z > 0`, done with §12.14 |
| 10.16.5 | **`dlmf_10_16_5`** (`2ν ≠ −1, −2, …`, both signs) | `M(ν+½, 2ν+1, ·)` is undefined for `2ν + 1 ∈ {0, −1, …}`. Kummer's second transformation `Γ(ν+1)E_ν(z) = e^{−iz}M(ν+½, 2ν+1, 2iz)` (`gamma_mul_besselE_eq`) by uniqueness for `zy″ + py′ + zy = 0` among entire functions with `y(0) = 0` (`eq_zero_of_ode`: differentiate `n` times, all Taylor coefficients vanish since `p + n ≠ 0`); Kummer's equation 13.2.1 for the series (`kummer_pseries_ode`, `kmC`, `kmC_entire` by the ratio test) |
| 10.16.6 | DEFERRED | Kummer's `U` (13.2.6), with 6.11.2, 7.11.5, 8.5.3 |
| 10.16.7 | **`dlmf_10_16_7`** (`2ν ≠ −1, −2, …`, `z ≠ 0`; upper sign `ph z ≤ ½π`, lower sign `ph z > −½π`) | `M_{0,ν}` = `whittakerM` (13.14.2, from §8.5); the stated ranges are exactly where `(±2iz)^{s} = (±i)^{s}(2z)^{s}` for principal powers (DLMF: "principal branches correspond at least when `|ph z| ≤ ½π`") |
| 10.16.8 | DEFERRED | Whittaker's `W_{0,ν}` (13.14.3, via `U`), with 8.5.5 |
| 10.16.9 | **`dlmf_10_16_9`** (`ν ≠ −1, −2, …`) | `hypergeomPFQ [] [ν + 1]` (16.2.1, from §7.11) |
| 10.16.10 | **`dlmf_10_16_10`** (all `ν`, `z`; joint limit `λ, μ → ∞` as `cobounded ℂ ×ˢ cobounded ℂ`) | `olverF` (15.2.2); Tannery (`tendsto_tsum_of_dominated_convergence`): the `s`-th term is `(λ)ₛ/λˢ · (μ)ₛ/μˢ · c_s(ν)(¼z²)ˢ`, `(λ)ₛ/λˢ = ∏(1 + j/λ) → 1`, dominated for `|λ|, |μ| ≥ L = 8|z|² + 1` by `∏(1 + j/L)² |c_s| (|z|²/4)ˢ` (summable by the ratio test, `summable_olver_bound`) |

### §10.17 Asymptotic Expansions for Large Argument (`Azurite/Texts/DLMF/Chapter10/Section17.lean`, `Section17Rep.lean`, `Section17Hankel.lean`, `Section17Derivs.lean`, `Section17Real.lean`, `Section17Olver.lean`, `Section17OlverPaths.lean`, `Section17Exp.lean`) — DONE 2026-12-20 (stages 1–3 2026-12-17, stages 4–6 2026-12-20)

Stages: (1) coefficients and the Laplace representation of `H^{(1,2)}_ν` — DONE; (2) 10.17.5–10.17.6 via Watson's lemma (`dlmf_2_4_1`, ray rotation `dlmf_2_4_1_ray'`), full sectors through the §10.11 continuation formulas, all `ν` by `H_{−ν} = e^{±νπi}H_ν` (10.4.6); 10.17.7; old deferral 10.2.5–10.2.6; (3) 10.17.3–10.17.4, derivatives 10.17.9–10.17.12, old deferral 10.7.8; (4) §10.17(iii) real error bounds (Watson pp. 205–206: binomial remainder of `(1 + iu/2x)^{ν−½}`); (5) §10.17(iv) Olver's bounds 10.17.13–10.17.15 (Volterra integral equation along paths for the Hankel equation itself — DONE without the general rank-one theory of 2.7.14–2.7.16, which stays deferred); (6) §10.17(v) exponentially improved 10.17.16–10.17.18 — DONE without Kummer `U`, via Boyd's resurgence representation derived from the §9.7 half-plane representation.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.17.1 | `hankelA` (product form), **`dlmf_10_17_1`** (Pochhammer form `(½−ν)_k(½+ν)_k/((−2)^k k!)`), `hankelA_succ`, `hankelA_neg` | |
| 10.17.2 | `hankelOmega` | |
| 10.17.8 | `hankelB`, `hankelB_one`, **`dlmf_10_17_8`** (`k ≥ 2`) | |
| 10.17.3 | **`dlmf_10_17_3`** (`|ph z| ≤ π − δ`, sums `evenSum`/`oddSum` to `N` terms, remainder `O(e^{|ℑz|}|z|^{−2N})`) | `J = (H⁽¹⁾ + H⁽²⁾)/2`; even/odd split of `∑(±i)^k a_k z^{−k}` (`split_sum_two_mul`), `trig_comb`; the factor `e^{|ℑz|}` is the size of `e^{±iω}` (DLMF's `∼` for oscillatory combinations) |
| 10.17.4 | **`dlmf_10_17_4`** | `Y = (H⁽¹⁾ − H⁽²⁾)/(2i)` |
| 10.17.5 | **`dlmf_10_17_5`**, normalized **`hankelH1_expansion`** (all `ν`; `−π + δ ≤ ph z ≤ 2π − δ`, `0 < δ ≤ π/2`, on the log surface `z = eʷ` with `hankelH1L`; remainder `|ρ| ≤ C|z|^{−n}` for `|z| ≥ R`) | Watson's lemma in a sector (`dlmf_2_4_1_sector`) for `q_ε(t) = t^{ν−½}(1 + εit/2)^{ν−½}` (`hankelWatson_plus/_minus`: coefficients `\binom{ν−½}{s}(εi/2)^s` from Mathlib's binomial series, `Γ(ν+½+s)\binom{ν−½}{s}(εi/2)^s/Γ(ν+½) = (εi)^s a_s` `gamma_mul_hankCoef`); the rotated-ray integrals are holomorphic (`differentiableOn_rayIntegral`) and equal `H/(c z^ν e^{±iz})` on their half-planes by the identity theorem from `ℜz > 0` (`eq_hankRayInt_of_eq`); two rays `∓(π/2 − δ/2)` cover `|ph z| ≤ π − δ` (`expansion_of_eq_laplace`); `ℜν ≤ −½` by `H_{−ν} = e^{±νπi}H_ν` (`hankNorm1_neg`); `π − δ < ph z ≤ 2π − δ` by 10.11.5 (`hankNorm1L_add_pi`) and the `H⁽²⁾` expansion |
| 10.17.6 | **`dlmf_10_17_6`**, **`hankelH2_expansion`** (`−2π + δ ≤ ph z ≤ π − δ`) | as 10.17.5 (`hankNorm2L_sub_pi`) |
| 10.17.9 | **`dlmf_10_17_9`** (`|ph z| ≤ π − δ`, `N + 1` terms in each series, `O(e^{|ℑz|}|z|^{−2N−2})`) | from 10.17.11–10.17.12 on the principal sheet (`deriv_hankelH1_eq`, `norm_deriv_hankelH1`) |
| 10.17.10 | **`dlmf_10_17_10`** | |
| 10.17.11 | **`dlmf_10_17_11`**, normalized **`hankelH1_deriv_expansion`** (full sector, `n + 1` terms) | `H′_ν = (ν/z)H_ν − H_{ν+1}` on the whole logarithmic surface (`hankelH1L_deriv`: identity theorem from the principal strip, `deriv_eq_of_strip`); `b_{k+1}(ν) = a_{k+1}(ν+1) − ν a_k(ν)` (`hankelB_succ_eq`, product identity `prod_shift_one`); normalized `D = −iν z^{−1} N_ν + N_{ν+1}` (`hankDNorm1L_eq`) |
| 10.17.12 | **`dlmf_10_17_12`**, **`hankelH2_deriv_expansion`** | as 10.17.11 |
| §10.17(iii), (10.17.5)–(10.17.6) | **`hankelH1_real_bound`**, **`hankelH2_real_bound`** (real `ν > −½`, `x > 0`, `ℓ ≥ max(ν − ½, 1)`: remainder after `ℓ` terms `≤ \|a_ℓ(ν)\|x^{−ℓ}`) (`Section17Real.lean`) | real Laplace form of the remainder (`hankNorm1_sub_sum_eq`) and Taylor's formula with integral remainder for `(1 + iY)^{ν−½}` (`binomial_taylor`, `norm_binomial_rem_le`: `\|(1+it)^{c}\| ≤ 1` for real `c ≤ 0`); `H⁽²⁾` by conjugation |
| §10.17(iii), (10.17.3)–(10.17.4) | **`dlmf_10_17_iii_even`** (`ℓ ≥ max(½ν − ¼, 1)`), **`dlmf_10_17_iii_odd`** (`ℓ ≥ max(½ν − ¾, 1)`): `P − ∑ = θ·(first neglected term)`, `0 ≤ θ ≤ 1` (real `ν > −½`, weaker than DLMF's `ν ≥ 0`); `hankP`, `hankQQ` with **`besselJ_eq_PQ`**, **`besselY_eq_PQ`** (Watson §7.3) | Watson §7.32: `P = ℜN₁`, `Q = ℑN₁`; remainder of the binomial series has the sign of the first omitted term (`binRem_even`, `binRem_odd`) via the kernel inequality `σ∫₀^Y (Y−t)^q(−ℑ(1+it)^{−σ})dt ≥ 0` for `σ ≥ −1` (`kernel_nonneg`: `−1 ≤ σ ≤ 0` pointwise, `σ > 0` by `Γ(σ)(1+it)^{−σ} = ∫λ^{σ−1}e^{−λ(1+it)}`, Fubini and `∫₀^Y (Y−t)^q sin(ct) ≥ 0`); averaging lemma `exists_theta_avg`; first term `first_term_eq` |
| 10.17.13 | `hankRem1` (`R⁺_ℓ`), `hankRem2` (`R⁻_ℓ`) on the log surface `z = eʷ`; **`dlmf_10_17_13`**, **`dlmf_10_17_13_lower`** (`Section17Olver.lean`) | |
| 10.17.14 | **`dlmf_10_17_14`** (upper sign, all complex `ν`, `ℓ ≥ 1`, every admissible path `HankelPath`), **`dlmf_10_17_14_lower`** (`HankelPath2`); variation `olverVar γ m = ∫₀^∞ \|d(t^{−m})/ds\| ds` (2.3.6 along `t = e^{γ(s)}`; `olverVar_eq`) | Olver 1997b Ch. 7 §13: `U = √(πt/2)e^{−iω}H⁽¹⁾_ν` solves `U_ww − U_w + 2ieʷU_w − (ν²−¼)U = 0` (`hasDerivAt_hankU1`; log-surface recurrence `hankelH1L_rec` by the identity theorem `eq_of_strip`), the truncated series leaves `−2iℓ i^ℓa_ℓ e^{(1−ℓ)w}` (telescoping `hankS2_eq`, `hankelA_ode_rec`); variation of parameters along a `C¹` path with `ℑt` nondecreasing, kernel `(e^{2i(t−z)} − 1)/(2i)`, `\|K\| ≤ 1` (`path_volterra`), backward Gronwall (`backward_gronwall`), generic `olver_bound_of_ode`; `R, e^{−w}R_w → 0` along the path from 10.17.5 (`tendsto_hankRem1_path`, `tendsto_hankRem1D_path`). Lower sign by conjugation (`hankRem2_eq_conj`, `HankelPath2.conjPath`). Paths: `C¹` maps `ℝ → ℂ` in the log variable (only `s ≥ 0` used); DLMF's endpoint `±i∞` relaxed to `\|t\| → ∞` inside the sector of 10.17.5/10.17.6 with `∫\|t\|^{−2}\|dt\| < ∞` |
| 10.17.15 | **`dlmf_10_17_15_row1`** (`0 ≤ ph z ≤ π`: ray `t = zeˢ`, `𝒱 = \|z\|^{−m}`), **`dlmf_10_17_15_row2`** (`t = z(1 ± is)`, `𝒱 = χ(m)\|z\|^{−m}`), **`dlmf_10_17_15_row3`** (`t = z ± s`, `𝒱 ≤ 2χ(m)\|ℑz\|^{−m}`), one path for all `m`; `χ` = `olverChi` (§6.12); combined bounds `hankRem1_bound_row1/2/3`, conjugate sectors `hankRem2_bound_row1/2/3` (`Section17OlverPaths.lean`) | paths `w + log(1 + sc)` (`linPath`, `perpPath`, `horizPath`); `∫₀^∞(1+σ²)^{−(m+1)/2} = χ(m)/m` (`integral_one_add_sq_rpow_eq_olverChi`), full line `line_integral_le` (`integral_comp_abs`, scaling) |
| 10.17.16 | **`dlmf_10_17_16`** (`G_p` = `airyGp` of 9.7.22) | |
| 10.17.17 | `hankRemRe1`, `hankRemRe2` (`R^±_{m,ℓ}`, defined by 10.17.17; `0` when `cos νπ = 0`); **`dlmf_10_17_17`**, **`dlmf_10_17_17_lower`** (all `ν`, `ℓ ≥ ℓ₀(ν)`, every `m`, all `z` on the log surface) (`Section17Exp.lean`) | `cos νπ = 0`: the expansion terminates, `R^±_ℓ ≡ 0` for `ℓ` large (`hankRem1_eq_zero_of_cos`, from Boyd + identity theorem) |
| 10.17.18 | **`dlmf_10_17_18`** (`−½π < ph z < 3π/2`), **`dlmf_10_17_18_lower`** (`−3π/2 < ph z < ½π`): `∃ C R`, `\|R^±_{m,ℓ}\| ≤ C e^{−2\|z\|}/\|z\|^m` for `\|z\| ≥ R`, `\|ℓ − 2\|z\|\| ≤ A`; open sectors (DLMF closed: on the boundary rays `G_p` is the limit; constants uniform, as in 9.7.23) | Boyd's representation `hankRem1_boyd`: `ζ^{N−1}R⁺_N = (−1)^N 2cos(νπ)(1/π)∫ y^{2N−1}e^{−2y²}N₂(y²)/(ζ+y²)`, `ζ = −iz`, from `halfPlane_repr` (§9.7) for `ψ(u) = u(u²)^{N−1}R⁺_N(iu²)`; jump over `2πi` (`hankNorm1L_add_two_pi`, `hankelH2L_add_pi` = 10.11.4 at `m = 1` all `ν`) is `2i cos(νπ)e^{−2t}N₂`; continuity at `u = 0` by a Gronwall bound `\|H\| ≤ B\|z\|^{−K}` from `H_{ww} = (ν² − e^{2w})H` (`exists_growth_bound`, `hasDerivAt_hankelH1LD`), so `N` (and the re-expansion order) must be large — smaller `m` by splitting off finitely many `G` terms (`airyGp_bound`); inner representation by conjugation (`hankNorm2L_ray_boyd`); complex-density versions of the §9.7 split/core estimate (`reexp_split_c`, `norm_reexp_core_le_c`); `\|ℓ − 2\|z\|\| ≤ A` step `reexp_asymp_near`; lower sign by `G_p(z̄) = conj G_p(z)` (`airyGp_conj_nat`, from 9.7's integral) |
| §10.17(iv), bounds for 10.17.3–10.17.4 | not formalized: DLMF only says they follow by combining 10.17.13–10.17.14 with 10.4.4 (no formula) | |
| 10.17.7 | convention `z^{1/2} = e^{w/2}` built into the log-surface statements (`cexp_half_eq_cpow` on the principal sheet) | |
| 10.2.5, 10.2.6 | **`dlmf_10_2_5`**, **`dlmf_10_2_6`** (deferred from §10.2): `n = 1` | |
| (representation) | **`hankel_eq_lap`** (`ℜν > −½`, `ℜz > 0`): `H^{(1,2)}_ν(z) = √(2/π) e^{∓i(νπ/2+π/4)}/Γ(ν+½) · z^ν e^{±iz} ∫₀^∞ s^{ν−½}(1 ± is/2)^{ν−½} e^{−zs} ds` (`hankCp`, `hankCm`, `hankW`, `hankLapK`) | no Kummer `U`: Poisson 10.9.4 as `∫_{−1}^{1}(1−t)^{ν−½}(1+t)^{ν−½}e^{izt}` moved by a rectangle onto `ℜt = ±1` (`integral_poissonC_contour`, `ℜν > ½`) gives `2J = c₊W₊ + c₋W₋` (`two_besselJ_eq_lap`); `W_σ = z^ν e^{iσz}𝓛_σ` solves Bessel (`hankW_bessel`; `𝓛` ODE from the exact derivative `hankPhi`); every solution on `ℜz > 0` is `αH⁽¹⁾ + βH⁽²⁾` (`bessel_eq_hankel_comb`, Wronskian constancy); decay of `H⁽¹⁾` (`H⁽²⁾`) for `ℑz ≥ 1` (`≤ −1`) from Sommerfeld 10.9.10–10.9.11; `z^{ν+½}𝓛 → Γ(ν+½)` with `O(1/ℜz)` (`exists_norm_cpow_mul_hankLap_sub_le`); comparison on the rays `t(1 ± i)` (`coeff_zero_of_ray`, `not_eventually_exp_le`) forces `β = 0`, `α = 1`; continuation in `ν` (`differentiableAt_hankLap_nu`, identity theorem) |

### §10.18 Modulus and Phase Functions (`Azurite/Texts/DLMF/Chapter10/Section18*.lean`) — COMPLETE (2026-12-20; remainder claims 2026-12-31)

Stages: (1) definitions 10.18.1–10.18.7: the real Hankel curve `x ↦ H⁽¹⁾_ν(x) = J + iY` (`ν ≥ 0`, `x > 0`), Wronskian 10.5.2 on the reals, `M, N > 0`; a generic polar lift (a nonvanishing C¹ curve with angular speed `ω = ℑ(h̄h′)/|h|²` of one sign near `0` and limiting direction `e^{ia}` at `0+` has the continuous phase `a + ∫₀ˣ ω`, the integral converging because the phase cannot wind while `h/|h|` converges); `θ_ν = −π/2 + ∫₀ˣ 2/(πtM²)`, `φ_ν = π/2 + ∫₀ˣ 2(t² − ν²)/(πt³N²)`; limits at `0+` from §10.7 and the recurrences §10.6; (2) the identities 10.18.8–10.18.16 (Bessel's equation in polar form); (3) 10.18.17–10.18.21 from the Hankel expansions 10.17.5–10.17.6, 10.17.11–10.17.12 (`M² = H⁽¹⁾H⁽²⁾`, `N² = H⁽¹⁾′H⁽²⁾′`, phase from `θ = arg` and the branch fixed by `ν = ½`, 10.16.1), coefficient closed forms via the ODE 10.18.15; the remainder claims (Watson; Nemes 2021) last.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.18.1 | `besselTheta` (`θ_ν(x) = −π/2 + ∫₀ˣ 2/(πtM_ν²)`), **`dlmf_10_18_1`** (`ν ≥ 0`, `x > 0`) (`Section18Phase.lean`) | generic `polar_lift` (`Section18Lift.lean`): `h/\|h\|` and `e^{−iΦ}` constant by `IsOpen.is_const_of_deriv_eq_zero`; integrability at `0` from the non-winding bound `exists_bound_of_tendsto_cexp` (`IsPreconnected.Icc_subset`) and `integrableOn_Ioc_of_intervalIntegral_norm_bounded` |
| 10.18.2 | `besselPhiD` (`φ_ν(x) = π/2 + ∫₀ˣ 2(t² − ν²)/(πt³N_ν²)`; name `besselPhi` taken in §10.5), **`dlmf_10_18_2`** | angular speed of `H′` from Bessel's equation (`im_conj_deriv_mul_deriv2`); sign constant on `(0, ν)` |
| "`M_ν(x)` (> 0), `N_ν(x)` (> 0)" | **`besselM_pos`**, **`besselN_pos`** (from the Wronskian 10.5.2, `im_conj_hankelH1_mul_deriv`: `ℑ(H̄H′) = 2/(πx)`) (`Section18.lean`) | |
| "continuous real functions of `ν` and `x`" | **`dlmf_10_18_continuous`** (`continuousOn_besselTheta₂`, `continuousOn_besselPhiD₂` on `[0, ∞) × (0, ∞)`) (`Section18Joint.lean`) | `J`, `Y` jointly continuous on `ℜz > 0` from Schläfli's 10.9.6–10.9.7 (dominated convergence, `continuousOn_schlafliT₂`), `H′ = (ν/x)H_ν − H_{ν+1}`; `θ_ν(x) = θ_ν(1) + ∫₁ˣ θ′` (parametric primitive with `t` clamped at `δ`, `besselTheta_eq_primitive`); `φ − θ = arg(H′/H)` (`besselPhiD_sub_eq_arg`, from `0 < φ − θ < π`) |
| 10.18.3 | **`dlmf_10_18_3`** | directions `H/M → −i`, `H′/N → i` (`tendsto_direction_neg_I`, `tendsto_direction_I`) from `J/Y → 0`, `Y < 0` (`besselJY_ratio`; §10.7 `tendsto_besselJ_mul`, `tendsto_besselY_mul_of_re_pos`, 10.7.1) and `J′/Y′ → 0`, `Y′ > 0` (`besselJY_deriv_ratio`, via 10.6.2 and `Γ(ν+1) = νΓ(ν)`) |
| 10.18.4, 10.18.5 | **`dlmf_10_18_4`**, **`dlmf_10_18_5`** | real and imaginary parts of 10.18.1–10.18.2 |
| 10.18.6 | **`dlmf_10_18_6`** (definitional; `besselM`, `besselN` from §10.3) | |
| 10.18.7 | **`dlmf_10_18_7`** (`θ = arctan(Y/J) + kπ` where `J ≠ 0`; likewise `φ`) | `Real.sin_eq_zero_iff` |
| 10.18.8 | **`dlmf_10_18_8`** (`hasDerivAt_besselTheta`, `hasDerivAt_besselPhiD`: FTC on the defining integrals) | |
| 10.18.9 | **`dlmf_10_18_9`** (both forms) (`Section18Identities.lean`) | real functions `besselJr`, `besselYr`, `besselJrD`, `besselYrD` with Bessel's equation (`hasDerivAt_besselJrD`) and the Wronskian (`besselJr_wronskian`); `M′ = R/M` (`hasDerivAt_besselM`, `R = JJ′ + YY′`); Lagrange's identity `M²N² = R² + (2/(πx))²` (`besselM_sq_mul_besselN_sq`) |
| 10.18.10 | **`dlmf_10_18_10`** (all real `ν`) | `N′ = (−N²/x − (1 − ν²/x²)R)/N` (`hasDerivAt_besselN`) |
| 10.18.11 | **`dlmf_10_18_11`** (both forms, where `M′ ≠ 0`) | `MN sin(φ − θ) = 2/(πx)`, `MN cos(φ − θ) = R` (`sin_cos_phi_sub_theta`) |
| 10.18.12 | **`dlmf_10_18_12`** | |
| 10.18.13 | **`dlmf_10_18_13`** (all real `ν`) | `M″` from `R′ = N² − R/x − (1 − ν²/x²)M²` (`deriv_deriv_besselM`) |
| 10.18.14 | **`dlmf_10_18_14`** (all real `ν`) | from 10.18.13 |
| 10.18.15 | **`dlmf_10_18_15`** (all real `ν`) | `w = x(J² + Y²)` polynomial in `J, Y, J′, Y′` (`besselW0`, `besselW1`, `besselW2`) |
| 10.18.16 | **`dlmf_10_18_16`** | `θ′ = (2/π)/w`, Lagrange's identity |
| 10.18.17 | **`dlmf_10_18_17`** (all real `ν`, `K` terms, error `O(x^{−2K−1})`; coefficients `besselM2CoeffR`, DLMF form `besselM2CoeffR_eq`) (`Section18Asymp.lean`) | `(πx/2)M² = \|√(πx/2)e^{−iω}H⁽¹⁾\|²` (`norm_hankNorm1_sq`), 10.17.5 on the reals (`hankNorm1_real_expansion`), Cauchy product (`norm_cauchy_trunc_sub_le`). Coefficients (`Section18Coeff.lean`): `c_p = ∑_{j+l=p} iʲ(−i)ˡaⱼaₗ` satisfy `4(p+2)c_{p+2} = (p+1)(μ − (p+1)²)c_p` (`convCoeff_rec`, from the antidiagonal sums `∑αβ`, `∑(j−l)αβ`, `∑(j−l)²αβ` and the first-order recurrence of `aₖ` only: `convA`, `convB`, `convCW`), hence `hankelConv_closed` |
| 10.18.18 | **`dlmf_10_18_18`** (`ν ≥ 0`, `K` terms, error `O(x^{−2K−1})`; coefficients `besselThetaCoeff`), printed coefficients **`dlmf_10_18_18_coeffs`** (`Section18ThetaAsymp.lean`, `Section18ThetaC.lean`) | `θ′ = 1/((πx/2)M²)`, reciprocal series (`recipCoeffR`, `recip_asymp`); `θ − x → C_ν` (`besselThetaC`); `e^{i(C_ν + νπ/2 + π/4)} = 1` from `N1 → 1` (`besselThetaC_mod`); `C_ν` continuous on `[0, ∞)` (`continuousOn_besselThetaC`: `θ_ν(1) = arctan(Y/J)` with `J_ν > 0` on `(0, 1]` by Poisson 10.9.4, dominated convergence with the uniform bound `besselThetaD_uniform`); `C_{1/2} = −π/2` (10.16.1), so `C_ν = −(ν/2 + ¼)π` (`besselThetaC_eq`) |
| 10.18.19 | **`dlmf_10_18_19`** (`K + 1` terms, error `O(x^{−2K−3})`, all real `ν`) (`Section18AsympN.lean`) | `F = x²N² + (x² − ν²)M²` has `F′ = 2xM²` (`hasDerivAt_besselF`, from 10.18.10); integration from `∞` by monotonicity (`abs_le_of_deriv_tail`); `F − 4x/π → 0` from the leading terms (`besselN_sq_leading`, via 10.17.11 with two terms); the coefficient identity `besselN2_sum_identity` |
| 10.18.20 | **`dlmf_10_18_20`** (`besselN2CoeffR`; DLMF's `k` is our `k + 1`), first terms `besselN2CoeffR_first` | `e_{k+1} = −d_{k+1}(2k+3)/(2k+1) + μd_k` (`besselN2CoeffR_rel`, DLMF's "can be verified via 10.18.10") |
| 10.18.21 | **`dlmf_10_18_21`** (`ν ≥ 0`, coefficients `besselPhiCoeff`), printed coefficients **`dlmf_10_18_21_coeffs`** (`Section18Phi.lean`) | generic `phase_expansion`; `φ′ = (1 − ν²/x²)/((πx/2)N²)` (`besselPhiDD_asymp`, from 10.18.19); `0 < φ − θ < π` (`besselPhiD_sub_mem`: 10.18.12 and `φ − θ → π` at `0+`); `e^{i(φ−θ)} = (H′/H)/\|H′/H\| → i` (`tendsto_deriv_div_hankelH1`, `H_{ν+1}/H_ν = −iN1_{ν+1}/N1_ν`), so `lim(φ − x) = C_ν + π/2` (`besselPhiC_eq`) |
| "In (10.18.17) and (10.18.18) the remainder after `n` terms does not exceed the `(n+1)`th term in absolute value and is of the same sign, provided that `n > ν − ½` for (10.18.17) and `−3/2 ≤ ν ≤ 3/2` for (10.18.18)" | **`dlmf_10_18_iii_M`** (real `ν`, `n > \|ν\| − ½`, `x > 0`) (`Section18Remainder.lean`); **`dlmf_10_18_iii_theta`**, **`dlmf_10_18_iii_theta_neg`** (every number of terms, `x > 0`) (`Section18NemesF.lean`, `Section18NemesK.lean`, `Section18Nemes.lean`, `Section18NemesBound.lean`) | `M²`: Nicholson 10.9.30; `cosh 2νt − cosh t∑_{k<n}c_k sinh^{2k}t` solves `G″ − 4ν²G = f` with `f` of one sign. `θ`: representation over the imaginary axis (Nemes 2021, as for 9.8.22), `F = (2z/π)^{½}e^zK_ν ∉ (−∞, 0]` for `\|ph z\| ≤ π` from the one-term Boyd representation; exceptional `ν` by continuity |

### §10.19 Asymptotic Expansions for Large Order (`Azurite/Texts/DLMF/Chapter10/Section19*.lean`) — COMPLETE 2026-12-21 (started 2026-12-20)

Stages: (1) §10.19(i) limiting forms 10.19.1–10.19.2; (2) Debye's expansions 10.19.3–10.19.7 (`U_k`, `V_k` from §10.41(ii) defined by DLMF's recurrence 10.41.9); (3) transition region 10.19.8–10.19.15 (Airy-type, coefficients `P_k`, `Q_k`, `R_k`, `S_k` to be derived and checked against the printed ones).

Stage 2 plan (Debye, real exponential side 10.19.3–10.19.4 first; started 2026-12-20): Liouville variable `s = ln z`, where `w(s) = 𝒞_ν(νe^s)` solves `w_ss = (ν²/p²)w` with `p = (1 + σe^{2s})^{−1/2}` (`σ = +1` for `I_ν`, `−1` for `J_ν`, `s < 0`), `p_s = −p(1 − p²)`, `ξ = 1/p + ½ ln|(1 − p)/(1 + p)|`, `ξ_s = 1/p`; `W = p^{−1/2}w` solves `W_ξξ = (ν² + ψ)W`, `ψ = −¼p²(1 − p²)(1 − 5p²)`; `A_k = U_k(p)` satisfies 2.8.13 by 10.41.9 (`dp/dξ = −p²(1 − p²)`). Sub-stages: (2a) `U_k`, `V_k` from 10.41.9 with 10.41.10–11; (2b) inverse `ξ ↦ s` (order isomorphisms), Liouville identity, `CaseIData` instances; (2c) real `I_ν` (`= e^{−iνπ/2}J_ν(ix)`), its ODE, `I_ν(x) ∼ (x/2)^ν/Γ(ν+1)` (`x → 0`) and `∼ e^x/(2πx)^{1/2}` (`x → ∞`, from 10.17.6 on `ph z = π/2`); (2d) the normalization: `I_ν(νz)` is `c·W₁` with `W₁` from 2.8.11; comparing `c` at both ends gives `∑ U_k(1)ν^{−k} = (1/Γ*(ν))(1 + O(ν^{−n}))` (Stirling ↔ `U_k(1)`); (2e) 10.19.3 for `J` (same constant at `z → 0`), `Y` via the dominant LG solution (2.8.12) plus a crude Schläfli bound; (2f) 10.19.4 (`V_k`, one extra term for the derivative bound); then the oscillatory 10.19.6–10.19.7 (needs complex-`u` LG).

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.19.1 | **`dlmf_10_19_1`** (`ν → ∞` real, `z ≠ 0` fixed, all branches principal) (`Section19.lean`) | `Γ(μ+1)E_μ(z) = 1 + O(1/μ)` from the series (`norm_besselG_sub_one_le`, via `\|Γ(μ+1)c_k(μ)\| ≤ 1/(k!(μ+1)^k)`); Stirling on the real line (`tendsto_gammaStarR`, `Gamma_add_one_mul_eq_gammaStarR`) |
| 10.19.2 | **`dlmf_10_19_2`** (all three: `Y`, `−iH⁽¹⁾`, `iH⁽²⁾` `∼ besselYLargeOrder`; `z ≠ 0`) | DLMF's derivation (10.2.3 + 10.8.1 for integers) is not uniform in `ν`; instead the cross product 10.5.2 telescopes `Y_μ/J_μ` in unit steps (`besselY_div_besselJ_telescope`), the last step `2/(πzJ_{ν−1}J_ν)` dominating since `J_{μ+2}/J_μ = O(1/μ²)` (`norm_besselJ_add_two_le`), the starting value bounded on `[T, T+1]` by continuity in `ν` (`tendsto_besselY_mul_besselJ_pred`) |
| 10.19.3 | **`dlmf_10_19_3_J`**, **`dlmf_10_19_3_Y`** (fixed `α > 0`, `n ≥ 1` terms, error `O(ν^{−n})` relative; `debyeT n ν (tanh α)⁻¹ = ∑_{k<n} U_k(coth α)/νᵏ`, `debyeTm` the alternating sum; `Y` with DLMF's/A&S's `(½πν tanh α)^{1/2}`) (`Section19Debye.lean`, `Section19DebyeY.lean`) | Liouville variable `s = ln z`, `q = (1 + σe^{2s})^{1/2}`, `ξ = q + s − ln(1 + q)` (`Section19Coord`: inverse via order isomorphisms, glued linear tail for `σ = −1`); `W = q^{1/2}w` solves `W_ξξ = (ν² + ψ)W` (`isLGSolution_debye`); `A_k = U_k(1/q)` satisfy 2.8.13 (`debye_recur`, from 10.41.9); `CaseIData` on `ℝ` (`σ = 1`) and `(−∞, ξ(s₂))` (`σ = −1`) (`Section19DebyeData`); recessive solutions are proportional (`lg_proportional`, Wronskian growth). **Constant without Stirling's series**: `I_ν(νz) = ℜ(e^{−iνπ/2}J_ν(iνz))` is `c_I W₁` on all of `ℝ`; its limits at `z → 0` (series) and `z → ∞` (Hankel 10.17.5–6 on `ph z = π/2`, `tendsto_besselJ_imag`) give `S = ∑U_k(1)ν^{−k} ≈ L₀/L∞`, which fixes `J`'s constant (`debye_const_algebra`). For `Y`: the Wronskian of the recessive/dominant LG solutions on `ℝ` compared at `p → 1` and `p → 0` gives `S·S⁻ = 1 + O(ν^{−n})` (`debye_alt_product`); `Y = aW₂ + bW₁` (`lg_decompose`), `a` from 10.7.4 at `z → 0`, `b` negligible by a crude Schläfli (10.9.7) bound at an interior point (`abs_besselY_sech_le`) |
| 10.19.4 | **`dlmf_10_19_4_J`**, **`dlmf_10_19_4_Y`** (same form as 10.19.3; `debyeVT`/`debyeVTm` = (alternating) sums of `V_k(coth α)/νᵏ`, prefactors `(4πν/sinh 2α)^{1/2}` and `(πν/sinh 2α)^{1/2}`) (`Section19DebyeD.lean`) | Differentiate the 10.19.3 representations in `ξ` (2.8.11/2.8.12 give `η′ = O(ν^{1−n})`, now exposed by `debye_side`/`debye_side2`); `xw′ = rG − (r⁴ − 1)/(2r⁵)·rw`, `r = q^{1/2}`; the coefficients regroup exactly into 10.41.9's `V_k` with a telescoping remainder `E_{n−1}/νⁿ` (`debyeVT_identity`, `debyeVTm_identity`); for `Y′` the dominant part is divided by `ν` and stays exponentially small |
| 10.19.5 | — (definition of `U_k`, `V_k` by reference to 10.41) | `debyeU`, `debyeV` (`Section41U`); at complex `p`: `debyeUC`, `debyeVC` = the polynomials (`debyeUPoly`, `debyeVPoly`) evaluated at `p` (`Section19OscU`) |
| 10.19.6 | **`dlmf_10_19_6_J`**, **`dlmf_10_19_6_Y`** (fixed `0 < β < ½π`, `n ≥ 1`; the even/odd sums over indices `< n`, `U_k(i cot β)` = `debyeUC k (i cot β)`; statements in `ℂ` since the odd sums are imaginary) (`Section19OscMain.lean`) | In `t = cot β`: `W = H⁽¹⁾_ν(νρ/t)/√t` solves `W_ξξ = (−ν² + ψ̃)W`, `ξ = tan β − β` (`Section19OscCoord`); coefficients `C_k(t) = (−i)ᵏU_k(it)` (real recurrence, `debyeUo`, identified via polynomials `debyeUo_eq_debyeUC`). **No constant to identify**: `Y = e^{−iνξ}W/c → 1` and `Y_ξ → 0` as `β → ½π` by Hankel's expansion at fixed `ν` (`tendsto_oscY`, `tendsto_oscYξ`, `Section19OscDebye`); the remainder `R = Y − ∑C_k/(iν)ᵏ` obeys `R_ξξ + 2iνR_ξ = ψ̃R + F` with `R, R_ξ → 0`, and the conserved quantities `R_ξe^{2iνξ} − ∫qe^{2iνξ}`, `R + R_ξ/(2iν) − ∫q/(2iν)` plus a sup argument give `|R| ≤ 2∫|F|/ν` (`osc_volterra`, `osc_bound`, `Section19Osc`); in `t` all integrands are smooth on `[0, cot β]`. `J`, `Y` = real/imaginary parts (`osc_parity_re`, `osc_parity_im`) |
| 10.19.7 | **`dlmf_10_19_7_J`**, **`dlmf_10_19_7_Y`** (prefactor `(πν/sin 2β)^{1/2}` moved to the left; `V_k(i cot β)` = `debyeVC k (i cot β)`) | `H′ = (√t/(νρ))(G − ½tρ²W)` gives `H′(πν/sin 2β)^{1/2}e^{−iξ} = i(Y + (Y_ξ − ½tρ²Y)/(iν))` (`deriv_hankelH1_oscX`, `oscPre_cot`); regrouping into `D_k(t) = (−i)ᵏV_k(it)` (`oscVT_identity`, `oscV_eq_debyeVC`); `J′`, `Y′` real on `(0, ∞)` (`deriv_im_eq_zero_of_real`) |
| 10.19.8 | **`dlmf_10_19_8_J`**, **`dlmf_10_19_8_Y`** (`a ∈ ℂ` fixed, `|ph ν| ≤ ½π − δ`, uniformly; `n` terms of each series, remainder `O(|ν|^{−(2n+1)/3})`; principal `ν^{1/3}`, `ν^{2k/3}`) (`Section19TransH2.lean`) | `J = (H⁽¹⁾ + H⁽²⁾)/2`, `Y = (H⁽¹⁾ − H⁽²⁾)/(2i)` from `transH1_airy`, `transH2_airy` (Stage 3 plan below) |
| 10.19.9 | **`dlmf_10_19_9_H1`** (`−½π + δ ≤ ph ν ≤ 3π/2 − δ`), **`dlmf_10_19_9_H2`** (`−3π/2 + δ ≤ ph ν ≤ ½π − δ`), on the log surface `ν = e^L`, `ν^{1/3} = e^{L/3}`, argument `transW L a = L + log(1 + ae^{−2L/3})`; principal-sector forms `dlmf_10_19_9_H1_sector`, `dlmf_10_19_9_H2_sector` (`Section19TransH1/H2/Sector/Band/Full.lean`) | saddle point on 10.9.18 (`|ph ν| ≤ ½π − δ`); `ph ν ≥ ½π + δ` via 10.11.5 + 10.4.6 and the rotation homogeneity of `P_k`, `Q_k` (`Section19TransHom`); the band `3π/8 ≤ ph ν ≤ 5π/8` by half-strip Phragmén–Lindelöf (`Section19TransPL`, `transH1L_band`); `H⁽²⁾` by conjugation |
| 10.19.10 | `transPq` (all `k`), **`transPq_vals`** (`P₀`–`P₄` = DLMF's printed values, kernel `decide`) (`Section19TransCoeff.lean`) | generating procedure (Stage 3 plan) |
| 10.19.11 | `transQq` (all `k`), **`transQq_vals`** (`Q₀`–`Q₃` incl. Janson's corrected `Q₃`, kernel `decide`) | as 10.19.10 |
| 10.19.12 | **`dlmf_10_19_12_J`**, **`dlmf_10_19_12_Y`** (`|ph ν| ≤ ½π − δ`, remainder `O(|ν|^{−(2n+2)/3})`) (`Section19TransDerivMain.lean`) | `H′ = (H_{ν−1} − H_{ν+1})/2` and 10.9.18 at `ν ∓ 1` (integrands `e^{±t}f`, difference `2 sinh t·f`); `trans_far_generic`; local expansion with the extra series of `sinh(s/w)` (`Section19TransDeriv`) |
| 10.19.13 | **`dlmf_10_19_13_H1`**, **`dlmf_10_19_13_H2`** (full sectors, log surface, derivative `hankD1L`/`hankD2L` = `e^{−w}∂_w`); principal-sector forms `dlmf_10_19_13_H1_sector`, `dlmf_10_19_13_H2_sector` (`Section19TransDFull.lean`) | as 10.19.9 (`hankD1L_eq`, `hankD1L_shift`, `transD1L_band`, `hankD2L_conj`) |
| 10.19.14 | `transRq` (all `k`), **`transRq_vals`** (`R₀`–`R₄`) | as 10.19.10 |
| 10.19.15 | `transSq` (all `k`), **`transSq_vals`** (`S₀`–`S₃`) | as 10.19.10 |
| (prose) | Closing notes of §10.19(ii)/(iii) are citations only (Olver 1952 incl. second-derivative expansions, Olver 1997b error bounds for 10.19.6, Watson §8.21, Temme 1997, Jentschura–Lötstedt 2012); no further claims. | — |

Stage 3 plan (transition region §10.19(iii), 10.19.8–10.19.15; planned 2026-12-21; route: saddle point on the Sommerfeld integral, Olver 1952; scope: DLMF's full sectors, complex `a` and `ν`). Exact TeX checked (first-pass page readings of `Q₁`, `S₁`, `S₂` were wrong; 10.19.9's argument is `e^{∓πi/3}2^{1/3}a`). Generating procedure VERIFIED in exact rationals against all 18 printed polynomials, incl. Janson's corrected `Q₃` (exact-rational script, 2026-12-21): in `H⁽¹⁾ = (πi)⁻¹∫e^{x sinh t − νt}dt` (10.9.18) at `x = ν + aν^{1/3}`, put `t = ν^{−1/3}s`: exponent `s³/6 + as + ∑_{j≥1}ν^{−2j/3}c_j`, `c_j = s^{2j+3}/(2j+3)! + a s^{2j+1}/(2j+1)!`; `exp(∑ε^jc_j) = ∑ε^k e_k(a,s)`; `∫s^m e^{s³/6+as} = ∂_a^m F`, `F = 2^{1/3}Ai(−2^{1/3}a)`, `F″ = −2aF` reduces `∂^m F = α_m F + β_m F′`; `P_k = A_k`, `Q_k = −B_{k+1}` (`A_k, B_k` = reduction of `e_k`); derivatives: extra factor `sinh t = ∑ν^{−(2m+1)/3}s^{2m+1}/(2m+1)!`, `R_k = B′_k`, `S_k = A′_{k+1}`.
Contours (numerically checked 2026-12-21): with `φ = ph ν`, `E₀ = e^{iφ}(sinh t − t)`; left part the negative real axis (`ℜE₀ = cos φ(sinh t − t) < 0`); right part from `0` along the local steepest ray `arg t = π/3 − φ/3` (`s`-valley `arg s = π/3`), then (i) `φ ≤ 0` (works to ≈ 88°): up to `ℑt = π`, then horizontal; (ii) `φ ≥ π/6`: up to `ℑt = π/2`, horizontal to `U(δ) = asinh(4π/tan δ) + 1`, vertical to `ℑt = π`, horizontal to `∞ + πi` — `ℜE₀ < 0` off the saddle uniformly for `|φ| ≤ ½π − δ` (checked to `δ = 0.1°`). `H⁽²⁾`: mirror `t ↦ t̄` (`φ ↦ −φ`).
Sub-stages: (3a) DONE 2026-12-21 (`Section19TransCoeff`: `transPq`, `transQq`, `transRq`, `transSq` for all `k`; `transPq_vals`, `transQq_vals`, `transRq_vals`, `transSq_vals` = DLMF's printed 10.19.10/11/14/15 by `decide +kernel`) coefficients `P_k, Q_k, R_k, S_k` for all `k` by the generating procedure (computable `ℚ`-polynomial lists), printed 10.19.10/11/14/15 by kernel `decide`; (3b) DONE 2026-12-21 (`Section19TransAiry`: `trRayI θ m a = ∫_0^∞ e^{iθ}(re^{iθ})^m e^{(re^{iθ})³/6 + are^{iθ}} dr`; `trRayI_rotate` (independent of `θ` while `cos 3θ < 0`: `∂_θ` of the integrand is `i ∂_r(z^{m+1}E)`); `hasDerivAt_trRayI` (`∂_a` raises `m`); `trRayI_zero_eq_airyRay` (`= 2^{1/3}R_ω(−2^{1/3}a)`, `ω³ = −1`); `trRayI_H1`/`trRayI_H2` (`= ±2^{1/3}πi(Ai ∓ iBi)(−2^{1/3}a)` from 9.5.4–9.5.5); `trRayI_ibp` (`½M₂ + aM₀ = −1`), `trRayI_sub_ode` (`G″ = −2aG`); `tlEval` lemmas, `iteratedDeriv_transAlBe`, `trRayIB_sub_eq_reduce` (ray integrals of any `e(a,s)` = `transReduce e` applied to `G`, `G′`)) Airy-contour integrals `∫ s^m e^{s³/6+as} ds` along valley rays = Airy derivatives (from 9.5.4), reduction via `Ai″ = zAi`; (3c) IN PROGRESS: `Section19TransBounds` DONE (`re_E0_ray_le`: `ℜE₀ ≤ −u³/20` on the steepest ray, `0 ≤ u ≤ π`, uniformly in `φ`, via `norm_sinh_tail_le` and `sinh π < 11.75`; `re_E0_rect` closed form on axis-parallel lines; `re_E0_neg`; `re_E0_vert_neg` (+ `vert_neg_margin` ≥ 1/8); `re_E0_half_pi_le` ≤ −1/4; `re_E0_vert_U` ≤ −1; `re_E0_tail_pos` ≤ −1 − (sin δ/2) sinh v; `re_E0_tail_neg` ≤ −1/8 − (sin δ/2) sinh v); (3c) DONE 2026-12-21: `Section19TransContour` (`integral_segment_primitive`, `sommerfeld_finite`, `deform_neg`, `deform_pos`: deformation via a global primitive) and `Section19TransFar` (`norm_transInt_le`: `|e^{x sinh t − νt}| ≤ exp(|ν|ℜE₀ + |a||ν|^{1/3} cosh ℜt)`; `norm_piece_le`, `trans_tail_bound`; `left_far`, `right_far_neg`, `right_far_pos`, `U(δ) = 2(π+1)/sin δ + 4`; **`transH1_far`**: for `|ph ν| ≤ ½π − δ`, `|ν| ≥ R`, `‖πi H⁽¹⁾_ν(ν + aν^{1/3}) − (∫_{−ρ}^0 + ∫_0^{ρe^{iψ}})‖ ≤ Ce^{−c|ν|}`); deformation via a global primitive (`Differentiable.isExactOn_univ`) instead of Cauchy on polygons; revised contour: ray to `|t| = 2` then vertical to `ℑt = π` (`φ ≤ 0`), ray to `ℑt = π/2` then horizontal to `U(δ)`, vertical, tail (`φ ≥ 0`) — contour deformation of 10.9.18 to the paths above (finite Cauchy polygons + tail decay), φ-uniform bounds `ℜE₀ ≤ −c` off `|t| ≤ ρ`; (3d) local expansion DONE in `Section19TransLocal` (`transE_recur`; `G = ∑ c_j εʲ` entire, `iteratedDeriv_transG`; `iteratedDeriv_transF`: `(e^G)⁽ᵏ⁾(0) = k! e_k` (Leibniz); `transF_expansion_bound` (Cauchy estimates on `R = λ/(1 + |s|²)`); `transG_exponent`: `w³(sinh t − t) + aw sinh t = s³/6 + as + G(w⁻²)`, `t = s/w`); assembly for `H⁽¹⁾` DONE 2026-12-21 (`Section19TransH1`: `transLoc_eq` (`t = s/w`), `transJ_sub_sum`/`transJ_expand` (local expansion + completed rays, uniform in `cos 3θ ≤ −κ`), `trRayIB_rotate_pi`, `transH1_raw` (`πiH⁽¹⁾ = w⁻¹∑_{k<N} ε^k (I_{π/3} − I_π)[e_k] + O(|w|^{−(2N+1)})`), `trRayI_H1_one`, `trRayIB_sum_eq`, `transH1_airy`, **`dlmf_10_19_9_H1_sector`**: 10.19.9 upper signs, `|ph ν| ≤ ½π − δ`, remainder `O(|ν|^{−(2n+1)/3})` uniformly); `H⁽²⁾`, `J`, `Y` DONE 2026-12-21 (`Section19TransH2`: `hankelH2_trans_eq_conj` (10.11.9), `transH2_airy`, `transJY`, **`dlmf_10_19_8_J`**, **`dlmf_10_19_8_Y`** (10.19.8 complete: DLMF's sector is `|ph ν| ≤ ½π − δ`), **`dlmf_10_19_9_H2_sector`**); remaining: 10.19.8 (`J = (H⁽¹⁾+H⁽²⁾)/2`, `Y`; 9.2.11 for `Ai(e^{∓πi/3}·)` ↔ `Ai ∓ iBi`); (3e) derivatives 10.19.12–13 DONE 2026-12-21 (`Section19TransDeriv`, `Section19TransDerivMain`: far lemmas generalized to any entire integrand (`trans_far_generic`); `H′ = (H_{ν−1} − H_{ν+1})/2` and 10.9.18 at `ν ∓ 1` (integrands `e^{±t}f`, difference `2 sinh t·f`, no infinite-integral integrability needed); `sinh(s/w) = w⁻¹∑ε^m s^{2m+1}/(2m+1)!`, Taylor coefficients `e′_k = transED k` by Leibniz; `transH1D_raw` (`O(|w|^{−(2N+2)})`), `trRayIB_sum_eq_D` (`R_k` from the `F′` part, `S_k` from the `F` part); **`dlmf_10_19_12_J`**, **`dlmf_10_19_12_Y`** (complete), **`dlmf_10_19_13_H1_sector`**, **`dlmf_10_19_13_H2_sector`**, remainder `O(|ν|^{−(2n+2)/3})`); (3f) IN PROGRESS 2026-12-21: f1 DONE (`Section19TransHom`: rotation homogeneity of `P_k`, `Q_k`, `R_k`, `S_k` for all `k`); f2 DONE for 10.19.9 `H⁽¹⁾` (`Section19TransSector`: log-surface formulation `ν = e^L`, `ν^{1/3} = e^{L/3}`, argument `transW L a = L + log(1 + ae^{−2L/3})`; `transH1L_principal`, `transH1L_upper`); f3 band DONE 2026-12-21 by Phragmén–Lindelöf instead of a new contour (`Section19TransPL`: half-strip PL from the maximum principle; `Section19TransBand`: `transH1L_band` on `3π/8 ≤ ℑL ≤ 5π/8`, edges = principal/upper with `δ = π/8`, holomorphy via the 10.9.10 integral differentiated in `L`, growth `exp(Be^{ℜL})`); f4 for 10.19.9 `H⁽¹⁾` DONE: **`dlmf_10_19_9_H1`** (full sector, log surface); `H⁽²⁾` full sector DONE (`Section19TransFull`, **`dlmf_10_19_9_H2`**); 10.19.13 full sectors DONE (`Section19TransDFull`: **`dlmf_10_19_13_H1`**, **`dlmf_10_19_13_H2`**; derivative on the log surface = `hankD1L`, identities via `hankelH1L_deriv` at `ν`, `ν + 1`). §10.19(iii) COMPLETE 2026-12-21 (10.19.8–10.19.15). Superseded contour plan for the band: 10.9.10 with `t ↦ t + iπ/2` gives `πiH⁽¹⁾ = ∫_{ℑt = π/2}` for `ℑx > 0`; contour = steepest rays at t-angles `(π − φ)/3`, `π − φ/3` (s-angles exactly `π/3`, `π`; `re_E0_ray_le` holds for every `φ`, `u ≤ π`) + connecting pieces + the line for `|ℜt| ≥ V` (numerics: ray to `r₁ = 1.2`, horizontal to `ℜt = 2.5`, vertical to `ℑt = π/2`: `ℜE₀ ≤ −0.28` uniformly; left side by the symmetry `E₀(π − φ, −t̄) = E₀(φ, t)`); the connecting pieces need `φ`-coupled bounds (a `φ`-free `ℑ − |ℜ|` bound fails at the band edges); f4: assembly (the three regions overlap for `δ' = min δ (π/4)`), then 10.19.13 the same way. Original note — extended Hankel sectors `−½π + δ ≤ ±ph ν ≤ 3π/2 − δ`: `ph ν ≥ ½π + δ` by continuation (`ν = μe^{πi}`: `H⁽¹⁾_ν(ν + aν^{1/3}) = −H⁽²⁾_μ(μ + ae^{−2πi/3}μ^{1/3})`, 10.11.5 on the log surface `hankelH1L` + 10.4.6); the band around `ph ν = ½π` needs a rotated-endpoint Sommerfeld representation (from 10.9.18 by analytic continuation in `x`) and the same saddle analysis.

### §10.20 Uniform Asymptotic Expansions for Large Order (`Azurite/Texts/DLMF/Chapter10/Section20*.lean`) — COMPLETE 2026-12-22 (started 2026-12-21)

Plan (2026-12-21). DLMF's own route is §2.8(iii) (Airy-type expansions at a turning point) applied to Bessel's equation in Liouville form with `ζ(z)`. Stages:
(1) `ζ(z)` on `(0, ∞)`: 10.20.1–10.20.3, `C^∞` through `z = 1` (unified form `ζ = (3/2)^{2/3} s G(s)^{2/3}`, `s = 1 − z²`, `G(s) = ∑ sⁿ/(2n+3)`, from the artanh/arctan series), monotone bijection onto `ℝ`, ODE; complex continuation and the geometry 10.20.15–10.20.18 (`τ₀`, `c`, domain `K`) for §10.20(ii).
(2) Coefficients 10.20.10–10.20.13 (both intervals, branch replacements), real and `C^∞` on `ℝ` (identification with the `C^∞` solutions of the 2.8.18 recurrences for Bessel's `ψ`), values 10.20.14 (cross-check: `A_k(0) = P_{3k}(0)` via 10.19.8 at `a = 0`; the homogeneity of `Section19TransHom` kills `P_k(0)` unless `3 | k`).
(3) DONE 2026-12-21: the §2.8(iii) existence theorem with error bounds (2.8.15–2.8.16, 2.8.22–2.8.23; Olver 1997b Ch. 11) on real intervals (`Section8CaseIIError`, see the §2.8 rows).
(4) 10.20.4–10.20.9 uniformly for `z ∈ (0, ∞)`. 10.20.4–10.20.14 DONE 2026-12-21; next §10.20(ii).
(5) §10.20(ii): `|ph z| ≤ π − δ`. Route chosen 2026-12-21 (user): **Olver's complex error bounds** (DLMF's cited proof, Olver 1997b Ch. 11 §§8–10, pp. 419–425). Stages:
  (G1) `ζ(z)` on the cut plane `ℂ \ (−∞, 0]`: right half-plane `ζ = (3/2)^{2/3}sG(s)^{2/3}`, `s = 1 − z²`, `G(s) = ∫₀¹ t²/(1 − st²)dt` (`G ∉ (−∞, 0]` off `[1, ∞)`, principal power); left half-plane via `(2/3)ζ^{3/2}(z) = (2/3)ζ^{3/2}(−z) ± πi`; analyticity, `(dζ/dz)² = (1 − z²)/(ζz²)`, `ζ(z̄) = conj ζ(z)`, univalence, boundary values on the cut (10.20.15), the curves 10.20.16–10.20.17, `τ₀`, `c` (10.20.18), the domain `K`, and `K = kapteynRegion` (deferred from 10.14.9).
  G1 progress 2026-12-21: **`zetaCut`** DONE (`Section20Cx`: `ucG(s) = ∫₀¹t²/(1 − st²)`, holomorphic on `ℂ \ [1, ∞)` (`dlmf_1_10_18`), values in the slit plane; `zetaRH = (3/2)^{2/3}sG(s)^{2/3}` on `ℜz > 0`, `zetaRH_ofReal`; `Section20CxZeta`: `φ = ln(1 + w) − ln z − w`, `ℑφ ≶ 0` off `ℜz > 0`, `ζ_RH³ = (9/4)φ²` on the overlap (identity theorem), glued zero-free `(ζ/(1 − z))³`, holomorphic log on the slit plane, `zetaCut = κ(1 − z)e^{L/3}`: `zetaCut_eq_zetaRH`, `zetaCut_ofReal`, `zetaCut_cube`). `Section20CxGeom`: `zetaCut_eq_zero_iff` (only `z = 1`), **`zetaCut_deriv_sq`** (10.20.1 on the cut plane, `ζ′²ζz² = 1 − z²`), `zetaCut_conj`. `Section20CxKap` (DONE 2026-12-21): Kapteyn modulus `F = |ze^w/(1 + w)| = e^{−ℜφ}`, radial `r∂_r log F = ℜw` (`kapF_ray_strictMono`), `F ≥ 1` on `|z| = 1` (`(ℜw)² = (|v| + ℜv)/2 ≥ |v|/2`), `F = 1` on real `|x| ≥ 1`, `F < 1` on `(−1, 1)`; `τ₀` (`kapH τ = τ sinh τ − cosh τ` strictly increasing, root bracketed `1.199678 < τ₀ < 1.199679` by Taylor bounds for `exp`), **`dlmf_10_20_17`** (`kapGamma` = the parametrized curves = `{F = 1, |z| ≤ 1}`; on the curves `w = τ − i s₁s₂xy/τ`, `|1 + w| = e^τ|z|` from `2 + coth τ + tanh τ = e^{2τ}(coth τ − tanh τ)`; converse by IVT on the first-quadrant arc + injectivity of `F` on rays), **`dlmf_10_20_18`** (`0.66274 < c < 0.66275`), `kapGamma_inter_imag` (`P₁, P₂ = ±ic`), **`domK`** = curve ∪ bounded components of its complement (DLMF's "closed domain bounded by"), `domK_eq` (`𝐊 = {F ≤ 1, |z| ≤ 1}`: `{F < 1}` star-shaped, every other point escapes along its ray). `Section20CxArg` (DONE 2026-12-21): **`zetaCut_im_neg`** (`ℑζ < 0` for `ℑz > 0`: right half-plane via `ℑG(s) < 0`, `ℑ(sG(s)) < 0` (integrands) ⇒ `arg ζ = arg s + (2/3)arg G ∈ (−π, 0)`; closed upper-left quadrant via `ζ/((3/2)^{2/3}φ^{2/3})` a continuous cube root of unity (`IsPrimitiveRoot.eq_pow_of_pow_eq_one`, `IsPreconnected.constant_of_mapsTo`), `= 1` at `z = i`), `zetaCut_eq_on_ucQ`, **`zetaCut_cpow_three_halves'`** (`ζ^{3/2} = (3/2)φ` off the real axis, principal powers; identity theorem on the upper half-plane, conjugation below), `phiC_conj`, `cw_conj`, **`re_zetaCut_cpow`** (`ℜ((2/3)ζ^{3/2}) = −log F`: with `kapF_le_smul`, radial paths `t ↦ tz` towards `0` are progressive for every non-real `z`). 10.20.15–10.20.16 DONE 2026-12-22 (`Section20CxCut`, see below); univalence not needed. Then: the mapping properties (`ℑζ < 0` on the upper half-plane, the image region, branch `ζ = (3/2)^{2/3}φ^{2/3}` on `K°`), 10.20.15–10.20.18, `K = kapteynRegion`.
  (G2) complex Airy weights and envelopes in the sectors `S₀, S±1` (Olver Ch. 11 §8): bounds for `Ai(e^{2πij/3}x)` by `exp(∓(2/3)ℜx^{3/2})` times envelopes, uniformly in sectors.
  REFINED PLAN 2026-12-21 (Olver text read: pdftotext of ~/azurite-sources/olver-asymptotics-and-special-functions.pdf, PDF page = book page + 13; Ch. 11 §8 pp. 413–416, §9 pp. 416–419, §10 pp. 419–425):
  - Paths: radial in `z` (`t ↦ tz`, `t ↓ 0`, i.e. `ζ → +∞`) are progressive for every non-real `z` (`re_zetaCut_cpow` + `kapF_le_smul`); for `ℑz > 0`, `ℑζ < 0` along the whole path, so `arg(ν^{2/3}ζ) ∈ (−π, 0)` where `E₋₁ = 1/E₀` (`E₀ = e^{ℜξ}`) and the kernel `Ai(u)Ai(ve^{2πi/3}) − Ai(ue^{2πi/3})Ai(v)` is bounded by `(E₀(v)/E₀(u))` × envelopes. `ℑz < 0` by conjugation (`J_ν(νz̄) = conj J_ν(νz)`).
  - G2a/G2b DONE 2026-12-21 (`Section20CxAiry`: `norm_airyAi_rot_le`, `norm_airyAiD_rot_le` (n = 0 of 9.7.5/9.7.6 in rotated sectors), `norm_airyAi_le_core`, `norm_airyAiD_le_core` (all `u ≠ 0`; 9.2.12 beyond `|ph u| > 2π/3`), **`airyAi_weighted`**, **`airyAiD_weighted`**, **`airy_partner_weighted`** (`Ai(ue^{±2πi/3})`, `Ai′(ue^{±2πi/3})` with weight `e^{ℜξ(u)}` for `∓ph u ≥ 0`)). G2a `|Ai(u)| ≤ Ce^{−ℜξ(u)}(1 + |u|)^{−1/4}`, `|Ai′(u)| ≤ Ce^{−ℜξ(u)}(1 + |u|)^{1/4}` for all `u` (`airyAi_rot_eq`/`airyAiD_rot_eq` with `n = 0`, `δ = π/3`; `θ = 4π/3` handles `Ai(ue^{−2πi/3})` for `arg u ∈ (−π, −2π/3)`; 9.2.12; compactness near `0`); G2b `|Ai(ue^{2πi/3})| ≤ Ce^{ℜξ(u)}(…)` for `arg u ∈ (−π, 0]` (`θ = 2π/3`); G2c Wronskian 9.2.8; G2d lower envelope `|Ai|² + |Ai′|²/(1 + |u|) ≥ ce^{−2ℜξ}(1 + |u|)^{−1/2}` (two-exponential asymptotics near the negative axis, parallelogram identity; no common zeros near `0`) — needed to put the complex result in the 2.8.15 form (`η₁, η₂` bounded) like the real `dlmf_10_20_4`.
  - G3 DONE 2026-12-21 (`Section20CxVolterra`, generic, path parameter `s ∈ [0, ∞)`, far end `s → ∞`): **`path_vop`** (`e(s) = ∫_s^∞ K(s, σ)g(σ)γ′(σ)dσ`, `K = (Y₁(s)Y₂(σ) − Y₂(s)Y₁(σ))/W`, from `e = AY₁ + BY₂` with boundary Wronskians `A = (eY₂′ − e′Y₂)/W → 0`, `B = (e′Y₁ − eY₁′)/W → 0`), **`path_vop_bound`** (`|K| ≤ κP(s)Q(σ)`, `|g| ≤ ψ|e| + F`, `|e|/P` bounded continuous ⇒ `|e(0)| ≤ P(0)·κ∫QF|γ′|·exp(κ∫PQψ|γ′|)`, via `backward_gronwall` after clamping to `[0, ∞)`). Original G3 note — a-priori route (no construction): for holomorphic `E` with `E″ = (ν²ζ + ψ)E + F` along a `C¹` path, variation of parameters with the Airy kernel + vanishing boundary Wronskians at the `ζ = +∞` end ⇒ backward Gronwall bound (complex analogue of `path_volterra`/`backward_gronwall` in `Section17Olver`).
  - G4a DONE 2026-12-21 (`Section20CxQ`): `qCut = −1/(zζ′)` holomorphic, zero-free on the cut plane (`deriv_zetaCut_ne_zero`: `ζ′(1) = −2^{1/3}` via `deriv_zetaCut_ofReal`), **`qCut_sq`** (`q²(1 − z²) = ζ`), `qCut_ofReal` (= real `unifQ`). G4b PROGRESS 2026-12-21: `Section20CxLiouville` (gate138: `deriv_zetaCut_eq` `ζ′zq = −1`, **`qCut_ode`** `−zqζq′ = q/2 − z²q⁴`, holomorphic `rC` with `r²q = 1`, `psiC = ¾(Dq/q)² − ½D²q/q`, **`liouville_bessel_cx`** `D(DY) = (ν²ζ + ψ)Y` for `Y = ru`, `D = −zq d/dz`); `Section20CxCoef` (gate139: `ucFun` evaluation of `UfQ` at `(ζ, ζ⁻¹, q)`, **`hasDerivAt_ucFun`** `d/dz = ζ′·ueD`, factoring through `ι` with `w = ζ^{1/2}` (`ufEvC_ueι`), `ucA`, `ucB`, `ucPsi`, **`ucAB_rec1`**, **`ucAB_rec2`** (2.8.17–18), **`psiC_eq_ucPsi`**). G4b DONE 2026-12-21: `Section20CxReg` (gate140–141: `exists_zeta_pow_mul_analytic`, `eventually_eq_pow_mul_of_real_bound`, `zetaCut_factor`, **`exists_holomorphic_ext`** (removable singularity), `ucFun_ofReal`, **`ucAh`**, **`ucBh`** holomorphic on the cut plane, `ucAh_ofReal` (= real `unifAc`), **`rC_ofReal`** (`q^{−1/2}` positive real on `(0, ∞)`; `rC` normalized by `rC_one`)); `Section20CxResid` (generic `CaseIIDataC` in a variable `z` with `ζ`-derivatives, `CaseIIDataC.formal`: the 2.8.15 residual, `c³ = u²`); `Section20CxData` (gate142: `dOp = −zq d/dz`, `ucAh_zero`, **`caseIIDataC_bessel`** — 2.8.17–18 on the whole cut plane incl. `z = 1`). G4c PROGRESS 2026-12-21 (gates 143–145). DESIGN CHANGE: the real `besselWJ_eq` only gives `|W − W_n| ≤ Cν^{1−2n}·env` (not recessive), so paths do NOT go to `z → 0`; instead `radArc r₀ r₁ θ₀` (`Section20CxPath`): radially from `z₀ = r₀e^{iθ₀}` to radius `r₁`, then along `|z| = r₁` to the real point `x₁ = r₁`, `C^∞` via `Real.smoothTransition`, constant for `t ≥ 2`; `log_kapF_radArc`: `F(z(σ)) ≤ e^{4r₁²}F(z(s))` for `s ≤ σ` (radial monotonicity + `log_kapF_circle`: on `|z| = r`, `F` varies by `≤ e^{4r²}`, from `|log F − log|z| − 1 + log 2| ≤ 2|z|²`); choose `r₁ ≤ ν^{−1/2}` so `M = e^{4νr₁²}` is bounded; boundary data at `x₁` from the real `besselWJ_eq` (values and `ζ`-derivatives), nonzero boundary Wronskians allowed (`path_vop_lim`, `path_vop_bound` with allowance `β·P(s)`). `Section20CxKernel`: `UpPt`, `exp_neg_re_airyZeta_scaled` (`e^{−ℜξ(ν^{2/3}ζ)} = F^ν`), `arg_scaled_zeta_nonpos`, **`airy_kernel_bound`**. `Section20CxBessel`: `besselJsc_ode`, `besselYc = q^{−1/2}J_ν(νz)`, `besselYc_liouville`, `besselYc_ofReal` (= real `W_J`), `dOp_ofReal`. `Section20CxErr`: `cN = ν^{2/3}`, `apprW`, `apprW1`, `remR`, `errE = Ŷ/Λ − W_n`, `hasDerivAt_errE(1)`, path objects `pY₁ pY₂ pY₁d pY₂d pW pe pe₁ pg pγ'`, **`errE_path_rep`** (`e(s) = A_T Y₁(s) + B_T Y₂(s) + ∫_s^∞ K g γ′`). DONE (gate147): **`errE_path_bound`** — for any `C¹` path in the closed upper half-plane (real points in `(0, 1)`), constant after `T ≥ 0`, with `F(z(σ))^ν ≤ M F(z(s))^ν` (`s ≤ σ`): `|E(z(0))| ≤ P(0)·(C₁|A_T| + C₂M²|B_T|F(z(T))^{−2ν} + κ∫QR|Ai||γ′|)·exp(κ∫PQ|ψ||γ′|)`, `P = (1+|u|)^{−1/4}F^ν`, `Q = (1+|u|)^{−1/4}F^{−ν}`, `κ = K₀(1+M²)/|W|`, `|W| = ν^{2/3}/(2π)` (path objects renamed `cxY₁ cxY₂ cxY₁d cxY₂d cxW cxE cxE₁ cxG cxγ' pathP pathQ`; `pP`/`pQ` clashed with Ch. 3 Weber). BOUNDARY TERMS DONE 2026-12-22 (gates 148–149): `Section20CxBdry` (**`airyBi_lower`** `Bi(u) ≥ c(1+u)^{−1/4}e^{ξ}` (9.7.7, n = 1 + compactness), **`eAi_le_weight`**, **`envAiD_le_weight`** (via Wronskian: `env Ai′ ≤ 2|Ai′| + 1/(πBi)`), `ucBh_ofReal`, `dOp_ucAh_ofReal`, `apprW_ofReal`, `apprW1_ofReal`, `besselYc_dOp_ofReal`, **`cx_boundary_terms`**: with `Λ = √2ν^{−1/3}(1+δ)`, both boundary Wronskians at real `x ∈ (0,1)` are `≤ Cβ/ν^{2n−1}` (B-term with `F(x)^{−2ν}`)); `Section20CxRad` (`contDiff_radArc`, `kapF_rpow_radArc`, **`errE_radArc_bound`**: for `νr₁² ≤ 1`, `|E(z₀)| ≤ P(0)((C₁+C₂e⁸)Cβ/ν^{2n−1} + κ₈∫QR|Ai||γ′|)exp(κ₈∫PQ|ψ||γ′|)`, `κ₈ = K₀(1+e⁸)/|W|`; `errE_path_bound` refactored with Airy constants in front). G4d DONE 2026-12-22 (gates 150–153): `Section20CxPt` (`ptC z = (q·cw, (q·cw)⁻¹, cw⁻¹)`, `cw = (1−z²)^{1/2}`, so `p → 1` at `z = 0`; **`psiC_eq_aeval`**, `ucAh_eq_aeval`, **`gC_eq_aeval`** (`ψA_k − A_k″ = ufGPoly k(ptC)`)); `Section20CxSize` (**`norm_phiC_far`** `|z|/2 ≤ |φ| ≤ 2|z|` for `|z| ≥ 10⁴`, **`norm_phiC_near`** `L/2 ≤ |φ| ≤ 2L`, `L = log(1/|z|)`, for `|z| ≤ e^{−16}`, `norm_zetaCut_rpow` `|ζ|^{3/2} = (3/2)|φ|`); `Section20CxWt` (**`norm_aeval_ptC_far`** for `UfWt (−3) (−4)`, **`norm_aeval_ptC_near`** for `UfWt 0 (−4) ∘ ufPi`: both `≤ C|ζ|^{−2}`); `Section20CxMaj` (**`integrand_majorant`**: `|H||ζ′| ≤ K(1+|log|z||)^{−5/3}/|z|` on `0 ≤ ph z ≤ π − δ` via `|ζ′|² = |1−z²|/(|ζ||z|²)`, compactness in `e^{−16} ≤ |z| ≤ 10⁴`); `Section20CxVar` (`gAnti` `C¹` antiderivative `sign(ℓ)(1−(1+|ℓ|)^{−2/3})`, `arg_radArc`, **`integral_le_majF_radArc`** `∫majF(ρ)|z′| ≤ 3 + θ₀`, `variation_radArc_le`); `Section20CxFin` (`pathP_mul_pathQ_le`, `pathQ_mul_cxY₁_le`, `gFun`, `norm_remR`, `psi_majorant`, `gFun_majorant`, **`errE_sector_bound`**: `|E(z₀)| ≤ K·P(z₀)/(ν^{2n−2}ν^{2/3})` along every `radArc` in the sector, no `|ζ|^{−1/2}` weight needed). STEP 1 DONE 2026-12-22 (gate154): `Section20CxCoefBd` (`norm_aeval_ptC_ends` weight `−k ≤ 0` via `·y^{4−k}`, **`sector_bound_of_wt`**, `ucBh_eq_aeval`, `UfWt.bkPoly_m1`, `ucAh_sector_bound` `A_k = O(1)`, `ucBh_sector_bound` `|ζ|^{1/2}B_k = O(1)`); `Section20CxNext` (`apprW_succ_sub`: `W_{n+1} − W_n = Ai·A_n/ν^{2n} + Ai′·B_{n−1}/(ν^{2n−2}c²)` — `W_n` carries `B_0..B_{n−2}`; `apprW_succ_sub_bound` `O(P/ν^{2n−1})`; **`errE_sector_bound_sharp`**: with `Λ = √2ν^{−1/3}(1+δ)`, `|δ| ≤ Cδ/ν^{2n+1}`, `|E_n(z₀)| ≤ K·P(z₀)/ν^{2n−1}` along every `radArc` in `0 < ph z ≤ π − δ`). COMPLEX 10.20.4 DONE 2026-12-22 (gate155): `Section20CxEnv` (**`kapF_eq_sqrt`** `F = |z|e^{a}/(1+2a+|1−z²|)^{1/2}`, `a = ((|v|+ℜv)/2)^{1/2}`, so **`continuous_kapF`** on all of `ℂ`; `envP ν z = (1+|ν^{2/3}ζ|)^{−1/4}F^ν`; `etaJ` defined by `J_ν(νz) = √2r⁻¹ν^{−1/3}(W_n + η)` (`besselJ_eq_etaJ`); **`conj_symm_of_real`** (identity theorem), `rC_conj`, `ucAh_conj`, `ucBh_conj`, `apprW_conj`, `etaJ_conj`, `envP_conj`); `Section20CxMain` (`airy_envP_bound`, **`apprW_sector_bound`** `|W_n| ≤ K envP`, `etaJ_eq_errE` `η = δ_ΛW_n + (1+δ_Λ)E_n`, **`etaJ_upper`** (`r₁ = min(|z|, ν^{−1/2}/2)`), **`etaJ_real`** (continuity from above — covers `z ≥ 1`, where the real η-form does NOT give the envelope), `prefC_pow_four` `(√2r⁻¹)⁴ = 4ζ/(1−z²)`, **`dlmf_10_20_4_complex`**: `|ph z| ≤ π − δ`, `z ≠ 0`, `|η| ≤ C(1+ν^{2/3}|ζ|)^{−1/4}F(z)^ν/ν^{2n−1}` — Olver's envelope form). NEXT: H⁽¹⁾/H⁽²⁾ (10.20.6 complex), derivatives 10.20.7–9 complex, G1 leftovers 10.20.15–16.
  - H PLAN (2026-12-22; Olver §10.5: `H^{(1)}`, `H^{(2)}` need SEPARATE identification — `H^{(2)} = 2J − H^{(1)}` fails where `H^{(2)}` is recessive): `H^{(1)}(νz)` is recessive as `z → i∞` (`ζ → ∞e^{−2πi/3}`, `F^{−ν} ≈ e^{−ν ℑz}`). Upper half-plane, a-priori route as for `J` but with the far end at `i∞`:
    (H1) approximant `W^H_n = 𝒜(u)∑A_s/ν^{2s} + 𝒜′(u)∑B_s/(ν^{2s}c²)`, `𝒜(x) = Ai(ωx)` (`CaseIIDataC.formal` is generic in `𝒜`), `Ŷ_H = r·H^{(1)}_ν(νz)` (`liouville_bessel_cx` is generic), `E_H = Ŷ_H/Λ₀ − W^H_n`, `Λ₀ = 2e^{−πi/3}√2ν^{−1/3}`; same Airy basis `(Ai(u), Ai(uω))`, kernel bound = `airy_kernel_bound` with `u ↔ v` (kernel antisymmetric), envelope `P_H = (1+|u|)^{−1/4}F^{−ν}`, `Q_H = (1+|u|)^{−1/4}F^{ν}`.
    (H2) paths: from `z₀ = r₀e^{iθ₀}` along `|z| = r₀` to `ir₀` (`∂_θ log F = −ℑw`: `F` increases towards the imaginary axis from both sides), then up the imaginary axis (`r∂_r log F = ℜw ≥ 0`); `F^{−ν}` non-increasing ⇒ `M = 1`; variation integrals: arc `≤ π`, ray `≤ 3` (`gAnti`).
    (H3) far end, FIXED `ν` (qualitative): `|Ŷ_H|, |W^H_n| ≤ C_ν P_H` near `i∞` (10.17.5 size bound, `|r| = |(1−z²)/ζ|^{1/4}`, `F(iy) ≤ e^{y+1}`, `airy_partner_weighted`), derivatives by Cauchy estimates ⇒ dominant boundary Wronskian `a = 0`; recessive one `B(z)` has a limit `b` along `i∞` (integrable derivative) — a single constant per `ν` (all paths share the final leg).
    (H4) Gronwall (`path_vop_bound`, allowance `|b|·|Y₂| ≤ |b|C P_H`) ⇒ `|E_H(z₀) − bY₂(z₀)| ≲ …`.
    (H5) `b = O(ν^{1−2n})` from the REAL `dlmf_10_20_6_H1_q` (n+1 terms) at `x₀ = 1/2` with `|Ai(ωu)| ≥ c P_H` for `u ≥ 0` (`airyBi_lower`).
    (H6) n+1 sharpening, real axis by continuity, lower half-plane: `H^{(1)} = 2J − H^{(2)}`, `H^{(2)}(z) = conj H^{(1)}(z̄)` (`hankelH1_conj`), approximants add up by 9.2.11 (`e^{∓πi/3} = −ω^{±1}`), envelope `(1+|u|)^{−1/4}(F^ν + F^{−ν})`; `H^{(2)}` by conjugation; `dlmf_10_20_6_complex`.
  - H DONE 2026-12-22 (gates 156–161): `Section20CxHAppr` (`besselYHc = r·H^{(1)}_ν(νz)`, `besselYHc_liouville`, `aiW`/`aiWD` = `Ai(xω)`, `ωAi′(xω)`, `apprWH`, `errEH`, derivative identities — `CaseIIDataC.formal` reused with `𝒜 = aiW`); `Section20CxHPath` (`arcUp`: arc to `ir₀` then up the imaginary axis, **`kapF_arcUp_mono`** via `d/dt(−ℜφ) = ℜ(wz′/z)`, `ℑw = −ℜzℑz/ℜw`); `Section20CxHEnv` (`envPH = (1+|u|)^{−1/4}F^{−ν}`, `aiW_envPH_bound`, `apprWH_sector_bound`); `Section20CxHFar` (`kapF_strip` `e^y/2 ≤ F ≤ e^{y+1}` for `|ℜw| ≤ 1`, `hankelH1_far` (10.17.5, n = 0), `norm_rC_pow_four`, `besselYHc_far`, `envPH_circle`, **`errEH_far`** — Cauchy estimates on unit circles for `DE_H`); `Section20CxHVar` (`integral_le_majF_arcUp` `≤ K(3+π)`, `integrableOn_of_le_majF_arcUp`); `Section20CxHRep` (`cxEH`, `cxGH`, `vopBH`, **`bH`** = limit of the dominant-basis Wronskian along `i∞` (path independent), `cxEH_bdd`, **`vopA_cxEH_tendsto`** (`→ 0` since `F → ∞`)); `Section20CxHBd` (**`errEH_arcUp_bound`**: `|E_H(z₀) − bH Ai(uω)| ≤ P_H κ(|bH|C_aK_ψ + C_aK_G/ν^{2n−2})(3+π)e^{κK_ψ(3+π)}`); `Section20CxHConst` (`lamH = 2e^{−πi/3}√2ν^{−1/3}`, `errEH_real` from the REAL 10.20.6, `aiW_lower` `|Ai(uω)| ≥ Bi(u)/2`, **`bH_small`** `|bH| ≤ Cν^{1/3}/ν^{2n−1}`); `Section20CxHMain` (`errEH_upper`, `apprWH_succ_sub_bound`, **`errEH_upper_sharp`**, `errEH_upper_closed`); `Section20CxHFinal` (`two_apprW_eq` by 9.2.12, `conj_apprWH`, **`dlmf_10_20_6_H1_complex`**, **`dlmf_10_20_6_H2_complex`**: `|ph z| ≤ π − δ`, `|η| ≤ C(1+ν^{2/3}|ζ|)^{−1/4}(F^ν + F^{−ν})/ν^{2n−1}`, recessive `F^{∓ν}` alone in the closed upper/lower half-plane). COMPLEX 10.20.7 DONE 2026-12-22 (gates 162–163): `Section20CxDVol` (`path_vop_deriv`: `e₁ = A(s)Y₁′ + B(s)Y₂′` with running Wronskians, `path_vop_deriv_bound`, **`errE1_path_bound`** — DE from a pointwise bound `|E| ≤ εP` along the path); `Section20CxDJ` (`bdA`/`bdB`, `errE_const_of`, `errE_radArc_of` (boundary bounds as hypotheses, one `Λ` for all paths — every path point starts its own `radArc` to the same `r₁`), `errE_radArc_pt`, **`errE1_radArc_bound`** `|DE| ≤ KP₁ν/ν^{2n−1}`, `P₁ = (1+|u|)^{1/4}F^ν`); `Section20CxDCoef` (`chiQ = Dq/(2q)` = `ufChiPoly(ptC)` via `ueD_P_eq`, `ucCh`/`ucDh`/`ucEh` = C_k, D_k (10.20.12–13), E_n holomorphic + `aeval` reps, sector bounds (`sector_bound_wt1` for weight +1), conj symmetry via `real_aeval_conj_symm`); `Section20CxDId` (`sum_identity_Cc`, `sum_identity_Dc`, `dOp_rC` `Dr = −χr`, **`besselYc_deriv_id`** `DŶ + χŶ = −zr⁻¹νJ′`); `Section20CxDMain` (`besselJ_deriv_eq` exact, `envP1`, `etaJD`, `etaJD_upper`); `Section20CxDFinal` (`etaJD_conj`, `etaJD_closed`, **`dlmf_10_20_7_complex`**: `|η| ≤ (C/ν^{2n})|(√2/z)r|ν^{−2/3}(1+ν^{2/3}|ζ|)^{1/4}F^ν`, envelope 2.8.22 form, n + 1 terms inside). COMPLEX 10.20.9 + 10.20.8 DONE 2026-12-22 (gates 164–165): `Section20CxDHVop` (`errEH_arcUp_vop` — the H representation package extracted from `errEH_arcUp_bound`; `pathQ1`; **`errE1H_arcUp_bound`**: `DE_H = e₁ + bH·Y₂′`, `|e₁|` by `path_vop_deriv_bound` with both Wronskian limits 0); `Section20CxDH` (`besselYHc_deriv_id`, `hankelH1_deriv_eq` exact, `envPH1`, `etaHD`, **`etaHD_upper`**); `Section20CxDHFinal` (`etaHD_closed`, `hankelH2_deriv_conj`, `hankel_deriv_sum`, **`etaHD_lower_eq`** `η_H(z) = 2η_J(z) − conj η_H(z̄)` by 9.2.12, **`dlmf_10_20_9_H1_complex`**, **`dlmf_10_20_9_H2_complex`**, envelope `(1+|u|)^{1/4}(F^ν + F^{−ν})`, recessive `F^{∓ν}` alone in the own closed half-plane); `Section20CxDY` (`besselY_deriv_eq`, `etaYD_eq` `η_Y = (η_H(z) − conj η_H(z̄))/(2i)` by 9.2.10, **`dlmf_10_20_8_complex`** — Y′ by connection, Olver §10.5). COMPLEX 10.20.5 DONE 2026-12-22 (gate166): `Section20CxY` (`besselY_eq_hankel`, `apprWH_sub_eq` — `(Λ₀W^H − Λ̄₀W^{H2})/(2i) = −√2ν^{−1/3}(Bi∑A + Bi′∑B)` by 9.2.10, **`dlmf_10_20_5_complex`**: `|η| ≤ C(1+ν^{2/3}|ζ|)^{−1/4}(F^ν + F^{−ν})/ν^{2n−1}`, from `|η_H(z)| + |η_H(z̄)|`). §10.20(ii) expansions 10.20.4–10.20.9 ALL COMPLEX. 10.20.15–16 DONE 2026-12-22 (gate168): `Section20CxCut` — **`dlmf_10_20_15`** (limits of `ζ` from above/below at `−x`, `0 < x ≤ 1`, are `(3/2)^{2/3}(τ ∓ πi)^{2/3}`, `τ = unifPhiP x`, via `zetaCut_eq_on_ucQ` + continuity of the principal `ln` from above; `unifPhiP_image`: `τ` runs over `[0, ∞)`); **`dlmf_10_20_16_upper/lower`** (`{z ∈ cut plane : ζ = e^{∓πi/3}τ, 0 ≤ τ ≤ (3π/2)^{2/3}} = BP₁E₁ \ {−1}`, resp. `BP₂E₂ \ {−1}`; `arg_zetaCut_eq_iff`: for `ℑz > 0`, `arg ζ = −π/3 ⇔ F = 1` via `ℜζ^{3/2} = −(3/2)ln F`; `|ζ| < (3π/2)^{2/3}` from `ℑφ > −π`, right half directly, left half by `φ(−z̄) = conj φ(z) − πi`). §10.20(ii) COMPLETE (the ζ-plane boundary beyond `E` (`z < −1`) is only in Fig. 10.20.2, not an equation).
  REMAINING (old list): (i) boundary data — bound `A_T`, `B_T` at the real end `x₁` from `besselWJ_eq` (`E(x₁) = W − W_n` with `Λ = √2ν^{−1/3}(1+δ)`, `DE(x₁)` via `dOp_ofReal`; real envelopes `eAi`, `envAiD` vs `(1+u)^{∓1/4}e^{−ξ}` for `u ≥ 0`); (ii) instantiate with `radArc r₀ r₁ θ₀` (`T = 2`, `M = e^{4νr₁²}`, `r₁ = min(r₀, ν^{−1/2}, 1/2)`); then G4d: uniform bounds of `∫|ψ||ζ|^{−1/2}|dζ|` and `∫|A″_{n−1} − ψA_{n−1}||ζ|^{−1/2}|dζ|` along `radArc` for `|ph z₀| ≤ π − δ` (needs complex decay of `ψ`, `A_k` as `z → 0, ∞`); boundary data bounds from `besselWJ_eq` (real envelope bounds `eAi`, `envAiD` vs `(1 + u)^{∓1/4}e^{−ξ}`). Original G4c note: along radial paths `t ↦ tz` build the Volterra data for `E = Y/(1 + δ) − W_n` (`W_n` = `CaseIIDataC.formal` approximant with `𝒜 = Ai`), kernel bounds from `airyAi_weighted`/`airy_partner_weighted` and `path_vop_bound`, uniform variation bounds. Original G4b plan: `d/dζ = −zq·d/dz`; the `q`-ODE `ζq_ζ = q/2 + ζq² − q⁴`; holomorphic `q^{−1/2}` (log via `exists_log_slitPlane`, positive on `(0, ∞)`); Liouville form `Y = q^{−1/2}J_ν(νz)` with `Y_ζζ = (ν²ζ + ψ)Y` (complex `liouville_bessel`); then complex `A_k`, `B_k` by evaluating `ueA`/`ueB` (`Section20Even`) at `(ζ, ζ⁻¹, q)` (derivation-intertwining as in `Section20Eval`), removable singularity at `z = 1` (meromorphic + bounded along the real axis), the recurrences 2.8.17–18 and the residual identity of `Section8CaseIIError` in complex form.
  - G4 along radial paths: `ψ`, `B₀`, forcing `F_n` written in `z` (`ζ^{1/2}B₀ = −5/(72φ) + 5/(24w³) − 1/(8w)` etc.), variations bounded uniformly for `|ph z| ≤ π − δ` (rays avoid `−1` by `sin δ`).
  - G5 `E = Y/(1 + δ) − Approx` with `Y` the normalized `J` in Liouville form and `δ` the real-case constant (`besselWJ_eq`); boundary Wronskians `W{E, Ai(·e^{2πi/3})}` → 0 as `z → 0` (fixed-`ν` small-`z` behaviour; holomorphic Wronskian derivative `(ψE + F)y`, limit equals the real-axis one, `0`); then `H⁽¹⁾`, `H⁽²⁾` with `α_{±1}` (`z → ±i∞`), derivatives (10.20.7–9).
  (G3) the complex turning-point existence theorem with error bounds (Olver Ch. 11 Thm 9.1): Volterra equations along `ζ`-progressive paths, variation of `|ζ|^{1/2}B` along paths.
  (G4) Bessel data: `ψ`, `A_s`, `B_s` analytic on the `ζ`-image of the cut plane (complex continuation of the even-ring expressions; removable singularity at `ζ = 0`), finite variations on the image of `|ph z| ≤ π − δ`.
  (G5) identification of the solutions with `H^{(1)}`, `H^{(2)}`, `J` (behaviour as `z → 0`, `∞`, continuity from the real axis), giving 10.20.4–10.20.9 for `|ph z| ≤ π − δ`.
(6) §10.20(iii): pointer to §10.41(v) only.

| DLMF | Lean | Notes |
|---|---|---|
| 10.20.1 | **`dlmf_10_20_1`** (`z > 0`, `z ≠ 1`; at `z = 1` the right side is `0/0`: `hasDerivAt_unifZeta_one`, `ζ′(1) = −2^{1/3}`) (`Section20Zeta.lean`) | `hasDerivAt_unifZeta_lt/gt` from the closed forms |
| 10.20.2 | **`dlmf_10_20_2`** (`0 < z ≤ 1`: `(⅔)ζ^{3/2} = ∫_z^1 √(1 − t²)/t dt = ln((1 + √(1 − z²))/z) − √(1 − z²)`) | FTC with `hasDerivAt_unifPhiP` |
| 10.20.3 | **`dlmf_10_20_3`** (`z ≥ 1`: `(⅔)(−ζ)^{3/2} = ∫_1^z √(t² − 1)/t dt = √(z² − 1) − arcsec z`, `arcsec z = arccos(1/z)`) | FTC with `hasDerivAt_unifPhiN` (via `arccos(1/z) = arctan √(z² − 1)`) |
| (prose) | `ζ` infinitely differentiable on `(0, ∞)` incl. `z = 1`: **`contDiffOn_unifZeta`**; `ζ = ∞, 0, −∞` at `z = 0, 1, ∞`: `tendsto_unifZeta_zero`, `unifZeta_one`, `tendsto_unifZeta_atTop`; `strictAntiOn_unifZeta` | unified form `unifZeta_eq_G` (artanh/arctan series `artanh_sub_eq`, `sub_arctan_eq`) |
| 10.20.10–10.20.11 (algebra) | In `Q = ℝ[w, y, p]/(wy − 1)` (`UfQ`; `w = ζ^{1/2}`, `y = ζ^{−1/2}`, `p = (1 − z²)^{−1/2}`) with the derivation `D = d/dζ` (`ufD`: `Dw = y/2`, `Dp = wp²(1 − p²)`): `ufAk`, `ufBk` are DLMF's formulas verbatim (`U_k` as polynomials `debyeUPoly`). **`ufAk_rec1`**, **`ufAk_rec2`**: they satisfy 2.8.17–2.8.18 (`B_k + 2ζB_k′ = ψA_k − A_k″`, `2A_{k+1}′ = −B_k″ + ψB_k`, `16ψ = 5ζ^{−2} + 4ζp²(1 − p²)(5p² − 1)`) for every `k`. Proof in `ε = 1/ν` power series over `Q` (`psDer`): Debye's series and the Airy series are formal solutions (`ufU_eq`, `ufA_eq`, `ufB_eq`), the formal Wronskian `a(ε)b(−ε) + a(−ε)b(ε) = 2` (`ufWronsk`, via `𝔇(⋯) = 0`), DLMF's `A_k`, `B_k` are the even/odd parts making `a𝒜 − εwb𝓑 = 𝒰` (`ufMatch`), the formal §2.8(iii) residual identity (`ufResid`), and injectivity by parity (`ufR1_eq_zero`, `ufR2_eq_zero`) (`Section20Formal.lean`) | `Derivation.liftOfSurjective`, `Derivation.map_aeval`, `PowerSeries.rescale` |
| 10.20.10–10.20.11 (functions) | `unifA k ζ`, `unifB k ζ` (`ζ ≠ 0`): **`unifA_eq_pos`**, **`unifB_eq_pos`** (`0 < z < 1`: DLMF's formulas verbatim, `ζ^{−3j/2}`, `U_m((1 − z²)^{−1/2})`), **`unifA_eq_neg`**, **`unifB_eq_neg`** (`z > 1`: DLMF's replacements `ζ^{1/2} → −i(−ζ)^{1/2}`, `ζ^{−1/2} → i(−ζ)^{−1/2}`, `ζ^{−3j/2} → i^{3j}(−ζ)^{−3j/2}`, `(1 − z²)^{−1/2} → i(z² − 1)^{−1/2}`; the complex expression equals the real `unifA`); 2.8.17–2.8.18 as ODEs **`unifAB_rec1`**, **`unifAB_rec2`**; prose "real and infinitely differentiable on `−∞ < ζ < ∞`": **`unifA_smooth`**, **`unifB_smooth`** (`C^∞` extensions across `ζ = 0`), `ψ` `C^∞` (`unifPsi_smooth`). Method: inverse `z(ζ)` and `q = −1/(zζ′(z)) = (ζ/(1 − z²))^{1/2}` `C^∞` on `ℝ` with `dz/dζ = −zq`, `ζq′ = q/2 + ζq² − q⁴` (`Section20Coord`); even subring `ℝ[ζ, ζ⁻¹, q]` with `ι` intertwining `d/dζ` (`ufD_ueι`), parity of `U_k` (`debyeUPoly_parity`) (`Section20Even`); evaluations `ueFun`, `ufEvPos`, `ufEvNeg` (`Section20Eval`); `ζ^N A_k ∈ C^∞`, `B + 2ζB′ = g` forces `B = regB g` (`eq_regB`, no `K\|ζ\|^{−1/2}`), equal constants across `0` (`exists_smooth_of_deriv`), Hadamard's lemma (`Section20Smooth`) | `orderIsoOfTendsto`, `Ideal.Quotient.ringHom_ext` |
| (Liouville form, variations) | **`liouville_bessel`**: if `z²u″ + zu′ + ν²(z² − 1)u = 0` (`z > 0`), then `W = q^{−1/2}u(z(ζ))` (`q^{−1/2} = ((1 − z²)/ζ)^{1/4}`) solves `W″ = (ν²ζ + ψ)W` on all of `ℝ`, `ψ = ¾(q′/q)² − ½q″/q` (`unifPsiL`, `C^∞`, `= ψ` of 10.20.10–11 off `0`: `unifPsiL_eq`); canonical `C^∞` coefficients `unifAc`, `unifBc` with 2.8.17–2.8.18 on `ℝ` (`unifABc_rec1/2`, `caseIIData_unif`) (`Section20Liouville`). Decay: `ψ`, `ψA_k − A_k″` are `O(\|ζ\|^{−2})` at `±∞` (weights `UfWt` in `ℝ[w, y, p]`, `d/dζ` lowers weight by 2; as `ζ → +∞` the `p = 1` projection `ufPi` intertwines `d/dζ` and `p − 1 = O(e^{−(4/3)ζ^{3/2}})` from 10.20.2; as `ζ → −∞` `\|p\| ≤ (3/2)\|ζ\|^{−3/2}` from 10.20.3) (`Section20Weight`), hence **`integrable_unifPsiL`**, **`integrable_unifG`**: `𝒱(\|ζ\|^{1/2}B₀)`, `𝒱(\|ζ\|^{1/2}B_k)` finite on `ℝ` (`Section20Decay`) | `HasDerivAt.rpow_const`, `MvPolynomial.eval_eq'`, `integrableOn_Ioi_rpow_of_lt` |
| 10.20.4 | **`dlmf_10_20_4_complex`** (2026-12-22, `|ph z| ≤ π − δ`: `J_ν(νz) = √2r(z)⁻¹ν^{−1/3}(Ai·∑A_kν^{−2k} + Ai′·∑B_kν^{−2k−4/3} + η)`, `|η| ≤ C(1+ν^{2/3}|ζ|)^{−1/4}F(z)^ν/ν^{2n−1}`, `(√2r⁻¹)⁴ = 4ζ/(1−z²)`, Olver Ch. 11 §§8–10 error bounds along `radArc`; see §10.20(ii) G4); **`dlmf_10_20_4`** (`z > 0`, `z ≠ 1`, DLMF's prefactor `(4ζ/(1 − z²))^{1/4}`), **`dlmf_10_20_4_q`** (all `z > 0`, prefactor `√2 q^{1/2}`, `q = (ζ/(1 − z²))^{1/2}`): for each `n ≥ 1`, `J_ν(νz) = (4ζ/(1 − z²))^{1/4}ν^{−1/3}[Ai(ν^{2/3}ζ)(∑_{k<n}A_kν^{−2k} + η₁) + Ai′(ν^{2/3}ζ)(∑_{k<n−1}B_kν^{−2k−4/3} + η₂)]`, `\|η_i\| ≤ Cν^{1−2n}` uniformly in `z` (the 2.8.15 form of "∼ uniformly"). Proof: §2.8 solution `W₁` (`bessel_W1`); `W_J = q^{−1/2}J_ν(νz(ζ))` is `O(ζe^{−(2/3)νζ^{3/2}})` with its derivative (`besselW_decay`), `W₁`, `W₁′` grow polynomially, so the Wronskian vanishes (`bessel_J_W1`) and `W_J = cW₁` (`ode_prop`); `c` from `ζ₀ = ζ(sech 1)`, `(2/3)ζ₀^{3/2} = 1 − tanh 1`: Debye 10.19.3 (`jQ_asymp`) and 9.7.5–9.7.6 inserted in `W₁(ζ₀)` (`jR_asymp`) expand to the same series (`ufMatch` evaluated at `ζ₀`, `jMatch`; `AsympTo` products), so `c = √2ν^{−1/3}(1 + O(ν^{1−2n}))` (`besselWJ_eq`); `A_k`, `B_k` bounded on `ℝ` (`unifAc_bounded`, `unifBc_bounded`) (`Section20JWr`, `Section20JConst`, `Section20Asymp`, `Section20Bound`) | `pow_left_inj₀`, `IsCompact.exists_bound_of_continuousOn`, `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` |
| 10.20.5 | **`dlmf_10_20_5`** (`z ≠ 1`), **`dlmf_10_20_5_q`** (all `z > 0`): `Y_ν(νz) = −(4ζ/(1 − z²))^{1/4}ν^{−1/3}[Bi(ν^{2/3}ζ)(∑_{k<n}A_kν^{−2k} + η₁) + Bi′(ν^{2/3}ζ)(∑_{k<n−1}B_kν^{−2k−4/3} + η₂)]`, `\|η_i\| ≤ Cν^{1−2n}`, all `ν ≥ 1`. Proof: the Bi-type §2.8 solution `W₂` with the error integrated from `ζ = −∞` (`dlmf_2_8_23_lower`, `bessel_W2`) has `(−ζ)^{1/4}W₂ + π^{−1/2}ν^{−1/6}sin(νξ − π/4) → 0` (`W2_atBot`: 9.7.11, `M(−s) ≤ π^{−1/2}s^{−1/4}`, `\|Bi′(−s)\| ≤ 2s^{1/4}`, `A_k → 0` for `k ≥ 1` and `B_k = O(\|ζ\|^{−2})` from `U_m(0) = 0`); `W_J`, `W_Y` have Hankel phases at `ζ → −∞` (`besselWJ_atBot`, `besselWY_atBot`, 10.7.8 at fixed `ν`); with `W(W_J, W_Y) = −2/π` write `W₂ = aW_J + bW_Y` (`ode_span`), and `trig_limit_zero` forces `a = 0`, so `W_Y = −√2ν^{−1/3}W₂` exactly (`besselWY_eq`) (`Section20YWr`, `Section20YAsymp`, `Section20YBi`, `Section20YConst`) | `tendsto_integral_filter_of_dominated_convergence`, `intermediate_value_Icc'`, `tendsto_finsetSum` |
| 10.20.6 | **`dlmf_10_20_6_H1_complex`**, **`dlmf_10_20_6_H2_complex`** (2026-12-22, `|ph z| ≤ π − δ`, envelope form; H^{(1)} identified by recessiveness at `i∞` along `arcUp`, normalization from the real result at `x = 1/2` (`bH_small`), lower half-plane via `2J − H^{(2)}` and 9.2.12); **`dlmf_10_20_6`** (`z ≠ 1`, both signs), **`dlmf_10_20_6_H1_q`**, **`dlmf_10_20_6_H2_q`** (all `z > 0`): `H^{(1),(2)}_ν(νz) = 2e^{∓πi/3}(4ζ/(1 − z²))^{1/4}ν^{−1/3}[Ai(e^{±2πi/3}ν^{2/3}ζ)(∑_{k<n}A_kν^{−2k} + θ₁) + e^{±2πi/3}Ai′(e^{±2πi/3}ν^{2/3}ζ)(∑_{k<n−1}B_kν^{−2k−4/3} + θ₂)]` with complex `\|θ_i\| ≤ Cν^{1−2n}`. Proof: `H^{(1)} = J + iY` from 10.20.4–5, 9.2.11 (`dlmf_9_2_11_lower`, `dlmf_9_2_11_lower_deriv`), `aη − ibη′ = (a − ib)θ` with `\|θ\| ≤ \|η\| + \|η′\|` since `\|a − ib\| = (a² + b²)^{1/2}` (`exists_complex_err`; `M, N > 0`); `H^{(2)} = conj H^{(1)}` on the real axis (`hankelH2_eq_conj`, `airyAi_conj`) (`Section20H`) | `Complex.exp_conj`, `Complex.norm_eq_sqrt_sq_add_sq` |
| 10.20.7–10.20.9 | **`dlmf_10_20_7`**, **`dlmf_10_20_8`** (`z ≠ 1`, DLMF's `(2/z)((1 − z²)/(4ζ))^{1/4}`), **`dlmf_10_20_7_q`**, **`dlmf_10_20_8_q`** (all `z > 0`, prefactor `(√2/z)q^{−1/2}`), **`dlmf_10_20_9`** (both `H`, `z ≠ 1`), **`dlmf_10_20_9_H1_q`**, **`dlmf_10_20_9_H2_q`**: for every `n`, `J_ν′(νz) + (2/z)(⋯)^{1/4}(Ai(ν^{2/3}ζ)ν^{−4/3}∑_{k<n}C_kν^{−2k} + Ai′(ν^{2/3}ζ)ν^{−2/3}∑_{k<n}D_kν^{−2k})` is `≤ Cν^{−2n}(2/z)(⋯)^{1/4}ν^{−2/3}env Ai′(ν^{2/3}ζ)` uniformly in `z` (the 2.8.22 form; an `(η₁, η₂)` form as for 10.20.4 cannot be uniform, since splitting `env Ai′` into `Ai·η₁ + Ai′·η₂` makes `η₁ ∼ \|x\|^{1/2}`); same for `Y′` (`Bi`, `env Bi′`) and `H′` (`env Ai′ + env Bi′`). Proof: `νu′(z) = −(W′ + χW)/(zq^{1/2})`, `χ = q′/(2q)` (`liouville_deriv`); the order-`(n+1)` §2.8 solutions with derivative bounds (`besselWJ_eq`, `besselWY_eq`); `χ𝒜 + 𝒜′ + ν^{4/3}ζ𝓑 = ∑C_kν^{−2k} + (A_n′ + χA_n)ν^{−2n}`, `χ𝓑 + ν^{2/3}𝒜 + 𝓑′ = ν^{2/3}∑_{k≤n}D_kν^{−2k}` (`sum_identity_C`, `sum_identity_D`); `\|Ai\|(1 + \|x\|^{1/2}) ≤ K env Ai′` (`airyAi_envD`, `Section20Env`); `deriv_core`; `H^{(1)′} = J′ + iY′` + 9.2.11 (`Section20JD`, `Section20HD`) | `HasDerivAt.unique`, `Real.inv_rpow` |
| 10.20.12–10.20.13 | **`unifCc_eq_pos`**, **`unifCc_eq_neg`**, **`unifDc_eq_pos`**, **`unifDc_eq_neg`** (DLMF's formulas with `V_k` on both branches, the `z > 1` branch with DLMF's replacements, values real), `unifCc`, `unifDc` `C^∞` on `ℝ`. Algebra (`Section20FormalD`): `C_k = A_k′ + ζB_k + χA_k`, `D_k = A_k + B_{k−1}′ + χB_{k−1}` (`ufCk_eq`, `ufDk_eq`) from `b𝒟 − εya𝒞 = 𝒱` (`ufMatchD`, Wronskian inversion as for 10.20.10–11) and its counterpart `ufMatchD'` obtained by differentiating `ufMatch` with `εa′ = w(a − b) + εy²a/4`, `εb′ = w(b − a) − εy²b/4` (`ufA_der`, `ufB_der`) and `𝒱 = 𝒰 − ε(½p(1 − p²)𝒰 + y𝒰′)` (`ufV_eq`, from 10.41.9); bounds by weights (`unifCc_bound`, `unifDc_bound`) (`Section20CD`) | sympy certificate |
| 10.20.14 | **`dlmf_10_20_14`**: all eight printed values (`B₃(0)` as corrected in V1.0.5), for the `C^∞` `A_k`, `B_k` of 10.20.10–11. Proof: `r = (1 − z²)^{1/2}`, `ζ = (3/2)^{2/3}r²G(r²)^{2/3}` (10.20.2, `unifZeta_eq_G`), so the `(3/2)ʲ` cancel and `A_k(ζ) = K(r)/(r^{6k}G^{2k})`, `B_k(ζ) = −(3/2)^{−1/3}G^{−1/3}K_B(r)/(r^{6k+4}G^{2k+1})` with `K = ∑_j v_jG^{2k−j}r^{3(2k−j)}U_{2k−j}(1/r)` (`unifAc_zetaR`, `unifBc_zetaR`); `U_m` as computable rational lists (`uL`, `debyeU_eq_qEval`, from the differentiated 10.41.9), `G` truncated at order `3k` (`3k + 2` for `B`) changes `K` by `O(r^{6k+2})`; the truncated `K` has vanishing coefficients below `r^{6k}` and the printed value (over `9ᵏ`, resp. `−2^{1/3}3^{2k+1}`) at `r^{6k}`, checked by the kernel (`vzKA_vals`, `vzKB_vals`, `decide +kernel`); `A_k`, `B_k` continuous at `0` (`unifAc_zero_of_lists`, `unifBc_zero_of_lists`) (`Section20ValuesU`, `Section20Values`) | `decide +kernel`, `hasSum_nat_add_iff'` |
| 10.20.4–10.20.9 (complex) | **`dlmf_10_20_{4,5,6_H1,6_H2,7,8,9_H1,9_H2}_complex`** (2026-12-22, `|ph z| ≤ π − δ`, Olver's envelope form; see (5) above) | `Section20Cx*` |
| 10.20.15 | **`dlmf_10_20_15`** (boundary values of `ζ` on `[−1, 0)` from above/below, `τ` onto `[0, ∞)`) | `Section20CxCut` |
| 10.20.16 | **`dlmf_10_20_16_upper`**, **`dlmf_10_20_16_lower`** (preimages of the segments = `BP₁E₁ \ {−1}`, `BP₂E₂ \ {−1}`) | `Section20CxCut` |
| 10.20.17 | **`dlmf_10_20_17`** (`kapGamma = {F = 1, |z| ≤ 1}`) | `Section20CxKap` |
| 10.20.18 | **`dlmf_10_20_18`** (`0.66274 < c < 0.66275`), `kapGamma_inter_imag` (`P₁, P₂ = ±ic`); `𝐊`: `domK_eq`, `kapteynRegion_eq_domK` | `Section20CxKap` |

### §10.21 Zeros (`Azurite/Texts/DLMF/Chapter10/Section21*.lean`) — IN PROGRESS (started 2026-12-22)

Source: dlmf.nist.gov/10.21 (V1.2.9), formulas checked against the per-equation TeX (E10a/b, E16, E21, E23–E45, E50). TeX corrections to a first page read: 10.21.23/24/28/29 use `−2^{1/3}α` (so `α = −2^{−1/3}a_m` gives argument `a_m`); prefactors are `(2/ν)^{p}/(πM(…))`, `/(πN(…))`; 10.21.44 divides by `ν^{1/3}`; 10.21.50 second term `(q − p²)/α³`; 10.21.21 cubic term `−(28μ²+424μ+1724)/(3(8c)³)`; `α′₂ = (3/10)α′² − (1/10)α′^{−1}`, `α′₃ = −(1/350)α′³ − 1/25 − (1/200)α′^{−3}`, `α′₄ = −(479/63000)α′⁴ + (509/31500)α′ + (1/1500)α′^{−2} − (1/2000)α′^{−5}`, `β₃ = −(88/315)α³ − 11/1575`, `β₄ = (79586/606375)α⁴ + (9824/606375)α`, `β′₂ = (9/350)α′² + (1/100)α′^{−1}`, `β′₃ = (89/15750)α′³ − 47/4500 + (1/3000)α′^{−3}`.

Route for the real zeros (`ν ≥ 0`): the §10.18 phases. `J + iY = Me^{iθ}`, `θ_ν` strictly increasing from `−π/2` (at `0+`) to `∞`, so `𝒞_ν = J cos πt + Y sin πt = M cos(θ − πt)` and **`ρ_ν(t) := θ_ν⁻¹(πt − π/2)`** (`t > 0`), `j_{ν,m} = ρ_ν(m)`, `y_{ν,m} = ρ_ν(m − ½)` — 10.21.8 and 10.21.12 hold by construction, and "the m-th positive zero" is a theorem (`cos θ = 0 ⇔ θ ∈ π/2 + πℤ`). Likewise `J′ + iY′ = Ne^{iφ}` for `σ_ν` (`φ` decreasing on `(0, ν)`, increasing after; needs `J′_ν ≠ 0` on `(0, ν]` for the count).

Stages:
1. §10.21(i)–(ii) real zeros via phases: `besselRho`, `besselSigma`, `j/y/j′/y′` as m-th positive zeros, 10.21.1, 10.21.4–10.21.9, 10.21.12–10.21.13; simplicity (ODE uniqueness); 10.21.10 (`dθ/dx = 2/(πxM²)`, inverse-function derivative), 10.21.11 (ODE for `ρ` from the ODE of `M²`); interlacing 10.21.2 (Rolle on `x^{∓ν}J_ν`, 10.6.6–7) and 10.21.3 (Wronskian/phase comparisons); `ν ≥ −1` ⇒ zeros of `J_ν` real (Lommel integral), `ν ≥ 0` ⇒ zeros of `J′_ν` real; no common zeros of `J_n` (Bourget — likely DEFER); complex-zero count `2⌊−ν⌋` for `ν < −1` (Hurwitz — likely DEFER); 10.21.14 (definitions only).
2. §10.21(vi) McMahon 10.21.19–10.21.20 (10.21.21 if `J″` zeros are cheap): reversion of the 10.18.18/10.18.21 phase expansions at `θ = πt − π/2`.
3. §10.21(iii) products 10.21.15–10.21.16: Hadamard for `z^{−ν}J_ν` (order 1, even) — check Mathlib; else via Mittag-Leffler for `J′/J` + growth.
4. §10.21(iv) 10.21.17–10.21.18 need `K₀` (§10.25) — DONE 2026-12-24; monotonicity in `ν` of `j_{ν,m}` etc., `j_{ν,m}/ν` decreasing.
5. §10.21(vii) large order 10.21.22–10.21.39 from §10.20 + §9.8 modulus/phase; coefficient reversion; 10.21.40 numerics (AzFloat `Encl`).
6. §10.21(viii) 10.21.41–10.21.45 uniform in `m` (Olver 1954) — hardest real part.
7. §10.21(ix) complex zeros: constants 10.21.46–47; asymptote claims (strings `ℑz = ±a/n`, `−d/n`), zeros near `∂𝐊` — assess after stage 5.
8. §10.21(x) cross-products 10.21.48–10.21.54 (phase differences, reversion).
9. §10.21(xi)–(xiv): prose/pointers; 10.21.55 Rayleigh function (definition + convergence from `j_{ν,m} ~ mπ`).

Stage 1 PROGRESS 2026-12-22 (gates 169–170): `Section21Rho` (`besselRho` = `ρ_ν`, `besselRho_spec`, `strictMonoOn_besselRho`, `continuousOn_besselRho`, `cylinderCt` (10.21.4), **`cylinderCt_eq_zero_iff`** (positive zeros of `𝒞_ν` = `ρ_ν(t + k)`), `besselJZero`/`besselYZero`, **`dlmf_10_21_i_J`**, **`dlmf_10_21_i_Y`** (m-th positive zeros), `dlmf_10_21_5`, `dlmf_10_21_6`, **`dlmf_10_21_i_simple`** (zeros of nontrivial `𝒞_ν` simple in the cut plane; of `𝒞′_ν` except `z = ±ν`), `dlmf_10_21_8`, `dlmf_10_21_12`, `hasDerivAt_besselRho`, `dlmf_10_21_10_rho`); `Section21Sigma` (**`besselJrD_pos`**: `J′_ν > 0` on `(0, ν]` and `ν < j_{ν,1}` via `(xJ′)′ = (ν²/x − x)J`; `φ_ν ∈ (−π/2, π/2)` on `(0, ν]`; `besselSigma` = `σ_ν` on the increasing branch `x > ν`, `continuousOn_besselSigma`; `besselJdZero`/`besselYdZero`; **`dlmf_10_21_i_Jd`** (m-th positive zero of `J′_ν`, `ν > 0`; `ν < j′_{ν,1}`); `besselYdZero_spec` (zeros, increasing — "all zeros" deferred); `besselPhiD_zero_eq` `φ_0 = θ_1 + π` ⇒ **`dlmf_10_21_1`**; `dlmf_10_21_9`, `dlmf_10_21_13`, `dlmf_10_21_10_sigma`). DEFERRED within Stage 1: 10.21.3 beyond `ν < j′_{ν,1}` and the enumeration of `y′_{ν,m}` — both ⇔ `φ_ν − θ_ν ∈ (π/2, π)` ⇔ `M_ν` decreasing (Nicholson's integral, `K₀`, with §10.25 / 10.9.30). Next in Stage 1: 10.21.2 (interlacing in `ν`), 10.21.11 (ODE for `ρ`), reality of zeros (Lommel), 10.21.14.
Stage 1 DONE 2026-12-22 (gates 169–173) apart from the deferrals: `Section21Interlace` (**`dlmf_10_21_2`**: `cylR` real `𝒞_ν`, `(x^{−ν}𝒞_ν)′ = −x^{−ν}𝒞_{ν+1}`, `(x^{ν+1}𝒞_{ν+1})′ = x^{ν+1}𝒞_ν`, Rolle both ways, `J_ν` zero in `(0, j_{ν+1,1})` via `x^{ν+1}J_{ν+1} → 0`, `besselYZero_one_lt` via `x^{ν+1}Y_{ν+1}` decreasing from `−2^{ν+1}Γ(ν+1)/π` while `Y_ν < 0`, counting induction `interlace_of`); `Section21RhoODE` (**`dlmf_10_21_11`**: `ρ′ = g(ρ)`, `g = (π²/2)x(J² + Y²)`, `rhoG_identity` ⇐ Lagrange `SU − T² = (2/(πx))²`); `Section21Lommel` (**`dlmf_10_21_i_real_J`** `ν ≥ −1`, **`dlmf_10_21_i_real_Jd`** `ν ≥ 0`: real Lommel function `lommelR = t^{2ν+2}ℑ(α²G′ conj G)`, `R′ = −2ℑ(α²)t^{2ν+1}|E_ν(αt)|²`, boundary term killed by `aE + bαE′ = 0`; imaginary axis by positivity of `E_ν(iy)` and `G′_ν = −G_{ν+1}`; `ν = −1` via 10.4.1); `Section21Delta` (**`dlmf_10_21_14`**, `besselRhoDiff`). DEFERRED from Stage 1: 10.21.3 beyond `ν < j′_{ν,1}` and the enumeration of `y′_{ν,m}` (⇔ `M_ν` decreasing; Nicholson/`K₀`, §10.25); complex zeros of `J_ν` for `ν < −1` (count `2⌊−ν⌋`, Hurwitz); no common zeros of `J_n` (Bourget); double zeros of `J′_ν`/`Y′_ν` (references only). NEXT: Stage 2 (McMahon).
Stage 2 DONE 2026-12-22 (gate174): `Section21McMahonRev` (generic reversion: `g = F + κ + O(x^{−9})`, `g(ρ) = a + κ`, `ρ → ∞` ⇒ `ρ = S(a) + O(a^{−9})` (`mcmahon_rev`); `S(F(1/r)) − 1/r = P(r) + r⁹·(exact binomial remainders)/Vⁿ` (`mcmSF_eq`), hypothesis `P(r) = r⁹N(r)`; `M` continuous near `0` ⇒ bounded (`mcmSF_bound`); MVT for `S`); `Section21McMahon` (`besselPhiCoeff_three` — the 4th `φ_ν` coefficient `(5μ⁴+2380μ³−88354μ²+629196μ−543483)/229376`, which DLMF does not print; `mcmP_theta`, `mcmP_phi` — the reversion identities, `N(r)` found by exact rational arithmetic (scratch Python) and checked by `ring`; **`dlmf_10_21_19_rho`**, **`dlmf_10_21_19`** (`j_{ν,m}`, `y_{ν,m}`), **`dlmf_10_21_20_sigma`**, **`dlmf_10_21_20`** (`j′_{ν,m}`, `y′_{ν,m}`): all printed terms, error `O(a^{−9})`; all eight printed McMahon coefficients agree with the reversion, no errata). Not done: the "−⋯" beyond the printed terms (a general-order reversion would need formal-series composition; the printed content is complete); 10.21.21 (`j″_{ν,m}`, Wong–Lang; needs a theory of the zeros of `J″_ν`) DEFERRED. NEXT: Stage 3 (products 10.21.15–16) or Stage 5 (large order).
Stage 3 DONE 2026-12-22 (gates 175–177): `Section21Prod` (**`even_entire_product`** — an even entire `D`, `D(0) ≠ 0`, simple zeros exactly `±a_k`, `|D′/D| ≤ B` on circles `a_N < R_N < a_{N+1}` ⇒ `D(z) = D(0)∏(1 − z²/a_k²)`; no Hadamard, no residue theorem: `D = ∏(ζ² − a_k²)H_N` via `dslope` (`exists_factor_pairs`), Cauchy's formula for `F = H_N′/H_N` with the rational parts integrating to `0` (`circleIntegral_rational_zero`, partial fractions) ⇒ `|F(z)| ≤ |z|B/(R_N − |z|)` (`logDerivH_bound`, exceptional points by continuity), Grönwall along `[0, z]` ⇒ `|H_N(z)/H_N(0) − 1| ≤ e^{|z|M} − 1` (`ratio_sub_one_le`)); `Section21ProdJ` (`E_ν′ = −(z/2)E_{ν+1}`; `besselJ_cos_asymp` (10.17.3 one term); **`norm_cos_omega_ge`** `|cos ω| ≥ (2/5)e^{|ℑζ|}` on `|ζ| = (n + ν/2 + 1/4)π`, `ℜζ ≥ 0`; `besselJ_ratio_bound` `|J_{ν+1}/J_ν| ≤ 10`; `besselE_logDeriv_bound` (left half by oddness); `besselJZero_lt_circle` via `θ_ν`; zeros of `E_ν` via Lommel reality; **`dlmf_10_21_15`** (`ν ≥ 0`, all `z`)); `Section21ProdJd` (`D_ν = (ν/2)E_ν − (z²/4)E_{ν+1}`, `J′_ν = (½z)^{ν−1}D_ν`, `D_ν(0) = 1/(2Γ(ν))`, simple zeros via `J″_ν(j′) ≠ 0`, `besselJd_ratio_bound` (`2J′ = J_{ν−1} − J_{ν+1}`, `√(πζ/2)J′ ≈ −cos ω_{ν+1}`), `logDeriv_besselJdE_eq` (Bessel's ODE), separation via `φ_ν`; **`dlmf_10_21_16`** (`ν > 0`, cut plane)). NEXT: Stage 4 (monotonicity; 10.21.17–18 need `K₀`) or Stage 5 (large order).
Stage 4 (provable part) DONE 2026-12-22 (gate178): `Section21Mono` (**`dlmf_10_21_iv_J`**: `j_{ν,m} < j_{μ,m}` for `0 ≤ ν < μ` — Sturm comparison with `W = x(J_ν′J_μ − J_νJ_μ′)`, `W′ = (ν² − μ²)J_νJ_μ/x` (`hasDerivAt_besselWr`), `W(0+) = 0` (`tendsto_besselWr_zero`), endpoint signs of `J_μ′` at zeros (`deriv_nonneg_of_zero_left`, `deriv_nonpos_of_zero_right`), `sturm_first`, `sturm_between`, counting induction). DEFERRED (need 10.21.17–18, i.e. `K₀`/Nicholson, §10.25): monotonicity of `y_{ν,m}` (the Sturm argument fails at `0`: `W → ±∞` for `Y`), `j′_{ν,m}`, `y′_{ν,m}`; `j_{ν,m}/ν`, `j′_{ν,m}/ν` decreasing; `j″_ν`, `j‴_ν` (need a theory of the zeros of `J″`, `J‴`). §10.21(v) has no equations.
Stage 4 REST + 10.21.3 DONE 2026-12-24 (gate227), from the two-order Nicholson formula `besselK_mul_boundary` (`Section9Nicholson`). `Section21Cross`: for real `|μ − ν| < 1`, `J_μY_ν − Y_μJ_ν = (4/π²) sin((μ−ν)π)∫₀^∞K_{μ−ν}(2x sinh t)e^{−(μ+ν)t} dt` (**`besselCross_eq`**: imaginary part, no `∂_λK_λ` needed), `x²(J′_μY′_ν − Y′_μJ′_ν)` = the same with weight `x² cosh 2t − μν` (**`besselCrossD_eq`**: `x∂_x` twice under the integral, dominated by `y|K′(y)| ≤ 2K(y/2)`), joint limits `tendsto_crossInt`. `Section21Nu`: **`dlmf_10_21_17`**, **`dlmf_10_21_18`** (every real `ν`, any continuous zero branch; the latter for `c′ > 0`, `c′² ≠ ν²`), **`dlmf_10_21_iv_exists`**, **`dlmf_10_21_iv_exists_deriv`** ("definable as continuous and increasing functions of `ν`"; `exists_continuous_zero`), `strictMonoOn_besselRho_nu`, `strictMonoOn_besselSigma_nu`, **`dlmf_10_21_iv_increasing`** (`j`, `y`, `j′`, `y′` on `ν ≥ 0`, including `j′_{0,1} = 0`). `Section21Ratio`: **`dlmf_10_21_iv_ratio`** (`j_{ν,m}/ν`, `j′_{ν,m}/ν`; `two_mul_integral_lt`, `besselWr_eq_integral`). `Section21Chain`: `strictAntiOn_besselM` (all real `ν`), `besselPhiD_sub_theta_mem` (`φ − θ ∈ (½π, π)`), **`dlmf_10_21_3`**, **`dlmf_10_21_i_Yd`** (all positive zeros of `Y′_ν`). Numerics (mpmath, `ν = 0.4, 1.7`, `m = 1, 2`): both derivative formulas agree with difference quotients to 8 digits. No errata. STILL DEFERRED in (i), (iv): complex zeros of `J_ν`, `ν < −1`; Bourget; zeros of `J″_ν`, `J‴_ν` (10.21.21 and their monotonicity).
Stage 5 PROGRESS 2026-12-22 (gate179; route chosen by user: uniform §10.19 refactor). 5a DONE: the transition expansions are now uniform for `‖a‖ ≤ A` — `transH1_far_unif`, `transJ_expand_unif` (majorants `tlAbs` (coefficient-abs of a `QPoly`), `trBU` for `trB`), `transH1_raw_unif`, `transH1_airy_unif` (the extra `‖D₀P_n(a)‖` bounded by compactness), `re_transX_pos_unif`, `hankelH2_trans_eq_conj_unif`, `transH2_airy_unif`, **`transJY_unif`** (10.19.8 uniform), and the derivative chain `transH1D_far_unif`, `transJD_expand_unif`, `transH1D_raw_unif`, `transH1D_airy_unif`, `hankelH2_trans_eq_conj_idx_unif`, `transH2D_airy_unif`, `slitPlane_transX_unif`, **`transJYD_unif`** (10.19.12 uniform); every old fixed-`a` theorem is now a one-line corollary (same names, same statements). Plan for the rest: with `B(a) = Ai(−2^{1/3}a)cos πt − Bi(−2^{1/3}a)sin πt` (`B″ = −2aB`), `C_ν(ν + aν^{1/3}) = 2^{1/3}ν^{−1/3}[F(a,ε) + O(ε^n)]`, `ε = ν^{−2/3}`, `F = B·∑P_kε^k − εB′·∑Q_kε^k`; `α` from `θ(−2^{1/3}α) = πt` (`airyTheta`); 5b: the formal solution `a = α + ∑γ_kε^k` (`γ_k ∈ ℚ[α]`, `α_{k+1} = γ_k`) computed exactly and checked against 10.21.25, `|F(S(ε),ε)| ≤ Kε^5` via Taylor of `B` at `α` (derivatives `= r_k(α)B′(α)` by the ODE) with the low-order cancellation checked computably (`QPoly`/`BPoly` + `decide +kernel`, as for `transPq_vals`); 5c: sign change of `C_ν` at `a = S(ε) ± Mε^5` (uniform expansion, `∂_aF ≈ B′(α)`), identification as `ρ_ν(t)` via `θ_ν(ν + aν^{1/3}) = θ(−2^{1/3}a) − π/2` (phase branch fixed at a point left of the turning point), ⇒ 10.21.22, 10.21.24–25, 10.21.32–33; 5d: `C′_ν(ρ_ν)` (10.21.23, 26, 34–35) from `transJYD_unif`; 5e: `σ_ν` (10.21.27–31, 36–39) with `φ`, `N` of §9.8; 5f: 10.21.40 numerics (AzFloat, Airy zeros of §9.9).
5b DONE 2026-12-22 (gate180): `Section21LargeCoeff` — computable `besselZeroA k` (`α_k`, general `k`, via `zGam`: `γ_{N+1} = −[ε^{N+1}] F_{N+1}(Δ_N)`, `F_N(Δ) = ∑_{m ≤ N} (1/m!) (∑_{j ≤ N} (Dᵐ(P_j, −Q_{j−1}))₂ εʲ) Δᵐ`, pair derivative `D(u,v) = (u′ − 2av, u + v′)`) and `besselZeroB k` (`β_k`, same series for `(εS_{j−1}, R_j)`); **10.21.25 and 10.21.26 checked by `decide +kernel`** (`besselZeroA_vals`, `besselZeroB_vals`, ≈ 10 s); formal solvability `zF_zDelta_dvd` (`X^{N+1} ∣ F_N(Δ_N)`) and `zFD_zDelta_sub_dvd` via the list → `(ℚ[X])[X]` bridge `tlP`/`tlPP` and the abstract `zFP_cong`/`zFP_step`. `Section21LargeRes` — `taylor_chain` (Taylor remainder along an explicit derivative chain), `evPP` bridge, **`zero_residual`**: for `B″ = −2aB`, `B(α) = 0`, `|α| ≤ A`, `a = α + δ_N`, `δ_N = ∑_{k<N} α_{k+2}(α) ε^{k+1}` (`zDeltaR_eq`): `‖B(a)∑_{k≤N}P_kεᵏ − εB′(a)∑_{k<N}Q_kεᵏ‖ ≤ LKε^{N+1}` and `‖B′(a)∑R_kεᵏ + εB(a)∑S_kεᵏ − B′(α)∑_{k≤N}β_kεᵏ‖ ≤ LKε^{N+1}`, uniform in `B` (`|B|,|B′| ≤ L` on `[−A−1, A+1]`). Next 5c: sign change of `𝒞_ν` at `a = α + δ_N ± Mε^{N+1}` (uniform 10.19.8 + this residual + `∂_aΦ ≈ B′(α) ≠ 0`), identification with `ρ_ν(t)` via phases.
5c DONE 2026-12-22 (gate181): `Section21LargeAiry` (**10.21.24** `dlmf_10_21_24`, `besselZeroAlpha` for all `t > 0` via `tendsto_airyTheta_atTop`; `besselZeroAlpha_nat/half` = `−a_m/2^{1/3}`, `−b_m/2^{1/3}`; `zB`/`zBD` chain; `zBD_besselZeroAlpha` = `2^{1/3}/(πM(−2^{1/3}α))` from the Wronskian), `Section21LargeExp` (`cyl_expansion`: `𝒞_ν(ν + aw) = 2^{1/3}w⁻¹Φ_N(a) + O(w^{−(2N+3)})` uniform in `|a| ≤ A`; `first_order_JY`; `bessel_airy_phase`: `|θ_ν(ν + aw) − θ(−2^{1/3}a) + π/2| < π/3`, branch fixed at `a = −A` where `x < ν < j_{ν,1}`), `Section21LargeZero` (`besselRho_large`: `ρ_ν(t) = ν + aw`, `|a − α − δ_N| ≤ Mε^{N+1}`; sign change of `𝒞_ν` at `α + δ_N ± Mε^{N+1}` (`zero_residual`, `Φ′ ≈ B′(α)` via `zChain_one_sub` + `norm_sub_le_of_deriv`), IVT, `k = 0` from the phase; **`dlmf_10_21_22`** (every `n`, error `Cν^{1−2n/3}`), **`dlmf_10_21_32`**, **`dlmf_10_21_33`**). `set_option maxHeartbeats 1000000` on `besselRho_large` (one long proof; `linarith only` throughout). Next 5d: `𝒞′_ν(ρ_ν(t))` (10.21.23, 10.21.34–35) from `transJYD_unif` + `zero_residual` second part (β_k); then 5e σ_ν.
5d DONE 2026-12-22 (gate182): `Section21LargeDeriv` — `transJYD_real`, `cylD_expansion` (`𝒞′_ν(ν + aw) = 2^{1/3}εΨ_N(a) + O(ε^{N+2})`, `Ψ_N = B′∑R_kεᵏ + εB∑S_kεᵏ`), `zChain_lipschitz`, `besselRhoD_large` (`𝒞′_ν(ρ_ν(t)) = 2^{1/3}εB′(α)∑_{k≤N}β_kεᵏ + O(ε^{N+2})`: `besselRho_large` zero + Lipschitz + β-residual), **`dlmf_10_21_23`**, **`dlmf_10_21_34`** (`𝒞_ν = (−1)^m J_ν` at `t = m`), **`dlmf_10_21_35`** (`𝒞_ν = (−1)^{m−1}Y_ν` at `t = m − ½`). Next 5e: `σ_ν` (10.21.27–31, 36–39) — needs uniform 10.19.12 for the zero of `𝒞′` (Φ-analogue with `Ψ`, `B′(α′) = 0`, `B″(α′) = −2α′B ≠ 0` for `α′ ≠ 0`; α′ from `φ(−2^{1/3}α′) = πt`, `N` of §9.8) and 10.19.8 for `𝒞_ν(σ_ν)`; note `α′_k` contain negative powers of `α′` (Laurent in α′).
5e DONE 2026-12-22 (gate183): `σ_ν` large order. `Section21LargeSigmaCoeff`: at fixed `α′ ≠ 0` the formal zero of `Ψ = B′∑R_kεᵏ + εB∑S_kεᵏ` (linear coefficient `−2α′`, normalized: `zcS`) by the `zFP` recursion over `ℝ[ε]` (`sDelta`, `sDelta_dvd`), `α′_k = besselZeroAD`, `β′_k = besselZeroBD` (general `k`; Laurent in `α′`); `zFP_unique` (formal uniqueness) + `sigmaPrint_check` (`decide +kernel`, numerators ×α⁵/α¹⁵) give **10.21.30** (`dlmf_10_21_30`) and **10.21.31** (`dlmf_10_21_31`) for `α′ ≠ 0`. `Section21LargeSigmaAiry`: **10.21.29** (`besselZeroAlphaD`, branch `ϕ` on `(−∞,0]`, `t ≥ 0`, `α′ > 0`), `B(α′) = 1/(πN)`. `Section21LargeSigmaRes`: `fixed_residual_gen`, `sigma_residual`. `Section21LargeSigmaExp`: `first_order_JYD`, `bessel_airy_phaseD` (branch at `a = 0`: `φ_ν(ν) ∈ (−π/2, π/2)`, `ϕ(0) = −π/6`). `Section21LargeSigmaZero`: `besselSigma_large` (Ψ′ ≈ −2α′/(πN)). `Section21LargeSigmaForms`: **`dlmf_10_21_27`**, `besselSigmaC_large`, **`dlmf_10_21_28`**, **`dlmf_10_21_36`**–**`dlmf_10_21_39`**. Scope note: DLMF states 10.21.27–28 for `t > −1/6`; here `t ≥ 0` (σ_ν defined for `t ≥ 0`, the `x > ν` branch). §10.21(vii) COMPLETE except that range. Next: 5f 10.21.40 numerics (AzFloat, Airy zeros), or §10.21(viii).
5f (10.21.40 numerics) DEFERRED 2026-12-22 by user until AzFloat has more support (Airy zero enclosures, M/N values, coefficient evaluation).

### §10.21(viii) uniform approximations (10.21.41–10.21.45) — STARTED 2026-12-22
Source text (DLMF 10.21.41–45, per-equation TeX): `j_{ν,m} = νz(ζ) + z(ζ)h(ζ)²B₀(ζ)/(2ν) + O(ν⁻³)`, `J′_ν(j_{ν,m}) = −(2/ν^{2/3}) Ai′(a_m)/(z(ζ)h(ζ)) (1 + O(ν⁻²))`, `ζ = ν^{−2/3}a_m`; `j′_{ν,m} = νz(ζ) + z h² C₀(ζ)/(2ζν) + O(ν⁻¹)`, `J_ν(j′_{ν,m}) = h(ζ)Ai(a′_m)/ν^{1/3} (1 + O(ν^{−4/3}))`, `ζ = ν^{−2/3}a′_m`; `h(ζ) = (4ζ/(1 − z²))^{1/4}`; "as ν → ∞ … uniformly for m = 1, 2, …"; `z(ζ)` inverse of 10.20.3, `B₀`, `C₀` of 10.20.11–12; Y-analogues by `j, J, Ai, Ai′, a_m, a′_m → y, Y, −Bi, −Bi′, b_m, b′_m`.
Route (Olver 1954; uniformity in m is the content): Liouville form `W = q^{−1/2}J_ν(νz(ζ))` with the ENVELOPE-form expansion `besselWJ_eq` (n = 3: error `Cν⁻⁵ env Ai(x)`, `x = ν^{2/3}ζ`; the published η-form of 10.20.4 is not enough since `Ai′/M ∼ |x|^{1/2}`). `F = Ai·S_A + Ai′·S_B + e`.
 V1 Airy facts on `x ≤ a_1`: `M² ≍ |x|^{−1/2}`, `N² ≍ |x|^{1/2}`, `MN` bounded, `|Ai′(a_k)| = 1/(πM(a_k))`, windows `|θ − kπ| ≤ ϑ` (`|Ai| ≤ M sin ϑ`, `|Ai′| ≥ 1/(2πM)`), `Ai‴ = Ai + xAi′`.
 V1′ coefficient bounds for `ζ ≤ 0`: `|B₀|, |B₁| ≤ C(1+|ζ|)^{−1/2}`, `|B₀′| ≤ C`, `A₁, A₂` bounded; `z′ = −zh²/2`, `|z′| ≤ C(1+|ζ|)^{1/2}`, `z″` bounded.
 V2 windows: outside them `F/M = sin θ + O(1/ν) ≠ 0`; inside, `W′` dominated by `ν^{2/3}Ai′` ⇒ exactly one zero; sign change at `a_k − B₀(ζ_k)ν^{−4/3} ± Kν^{−10/3}(1+|ζ_k|)^{−1/2}`; `x ∈ [a_1, 0]` and `ζ > 0` zero-free.
 V3 counting: zeros of `J_ν` on `(ν, ∞)` ↔ windows (two strictly increasing enumerations of one set agree) ⇒ the window-`m` zero is `j_{ν,m}`; then `νz(ζ)` Taylor ⇒ 10.21.41.
 V4 10.21.42 from the derivative envelope form (`W′`, `envAiD`) at the zero.
 V5 10.21.43–44 (windows around `a′_m`, `C₀` from 10.20.12); V6 Y-analogues via `besselWY_eq`.
V1–V3 DONE 2026-12-22 (gate186): `Section21UnifBound` (V1′: `unifBc_decay` via `UfWt.bkPoly'` weight −1, `deriv_unifBc_bound`, `deriv_unifAc_bound`, `zq_bound`, `unifQ_bound`, `deriv_zq_bound`, `unifZOf_taylor`), `Section21UnifAiry` (`airyM_sq_scale_upper/lower`, `airyN_sq_scale_upper`, `airyMN_le`, `eAi_le_sqrt_two_mul_airyM`, `envAiD_le_two_airyN`), `Section21UnifWindow` (`windowTheta`, `window_airyAi/AiD`, `off_window_airyAi`, `dist_le_theta`, `winL/winR`, `mem_win_iff`, `win_sub`), `Section21UnifJWin` (`UnifJData` = `besselWJ_eq` n = 3; `approx_Ai`, `approx_AiD`, `zeros` (IVT + Rolle), `deriv_lower`, `airy_second_order` (via `Ai″ = xAi`, no third derivative), `locate`), `Section21UnifJ` (`strictMono_eq_of_range_eq`, `unif_J_zeros`, **`dlmf_10_21_41`** uniformly in `m`, `unifH` = **10.21.45**, `unifH_sq`). Next V4: 10.21.42 `J′_ν(j_{ν,m}) = −(2/ν^{2/3})Ai′(a_m)/(z h)(1 + O(ν⁻²))` from `W′` at the zero (relative errors: `S_A − 1`, `S_B′`, `Ai(x*)ν^{4/3}ζS_B`, `Ai′(x*) − Ai′(a_m)`, `δ`, `q`/`z` at `ζ*` vs `ζ_m` — needs `q′/q` bounded); V5 10.21.43–44 (windows around `a′_m`, `C₀`, derivative data `besselWJd`); V6 Y-analogues via `besselWY_eq`.
V4 DONE 2026-12-22 (gate187): `Section21UnifJD` — **`dlmf_10_21_42`**: `‖J′_ν(j_{ν,m}) − P‖ ≤ (C/ν²)|P|`, `P = −(2/ν^{2/3})Ai′(a_m)/(z(ζ)h(ζ))`, `ζ = ν^{−2/3}a_m`, uniformly in `m`. Route: `unif_J_zeros_data` (refactored to export `W`, `W′`, `δ`, window membership, `W(ζ*) = 0`); `besselWJd_of_zero` + derivative uniqueness ⇒ `J′(j) = −√2(1+δ)W′(ζ*)/(ν^{4/3}z*q*^{1/2})`; `UnifJData.deriv_at_zero` (`|W′(ζ*) − ν^{2/3}Ai′(a_m)|M(a_m) ≤ K₄/ν^{4/3}`, six terms); `airyAiD_mul_airyM_zero`; `log_zq_lip` (via the `q` ODE); `unifH_eq`; `abs_prod_sub_one_le`. Next V5 (10.21.43–44) and V6 (Y-analogues).
V5 DONE 2026-12-22 (gate188): `Section21UnifDWindow`, `Section21UnifJDWin`, `Section21UnifJDZeros` — **`dlmf_10_21_43`** `|j′_{ν,m} − (νz(ζ) + z h² C₀(ζ)/(2ζν))| ≤ C/ν` and **`dlmf_10_21_44`** `‖J_ν(j′_{ν,m}) − h(ζ)Ai(a′_m)/ν^{1/3}‖ ≤ (C/ν^{4/3})|…|`, `ζ = ν^{−2/3}a′_m`, uniformly in `m`. Route: zeros of `J′_ν(νz)` = zeros of `U = W′ + χW` (`besselWJd_add_chi`); φ-windows around `a′_k` (no numerics: windows lie left of `X₀ = ϕ⁻¹(−π/12)` where `|ϕ′| ≥ c√(1 − t)`); `|U − ν^{2/3}Ai′S_A| ≤ K(M√(1−ζ) + N/ν^{4/3})`; existence by IVT, uniqueness in `t` by the sign of `J″` at zeros of `J′` (`J` keeps its sign on a window since `W ≠ 0`); coarse location from `|Ai′(x*)| ≥ (2/π)|ϕ − jπ|N` and `phi_dist`, then the fine one by Taylor at `a′` (`C₀ = ζB₀ + χ`, `C₀` Lipschitz via `UfWt.ckPoly_neg.dpoly`). Next V6 (Y-analogues via `besselWY_eq`).
V6 DONE 2026-12-23 (gate189): the `Y` analogues of 10.21.41–44, uniformly in `m` — **`dlmf_10_21_41_Y`** (`y_{ν,m}`, `b_m`, `O(ν⁻³)`), **`dlmf_10_21_42_Y`** (`Y′_ν(y_{ν,m})`, `Ai′ → −Bi′`), **`dlmf_10_21_43_Y`** (`y′_{ν,m}`, `b′_m`, `O(ν⁻¹)`), **`dlmf_10_21_44_Y`** (`Y_ν(y′_{ν,m}) = h(−Bi(b′_m))/ν^{1/3}(1 + O(ν^{−4/3}))`). Files `Section21UnifYWindow`, `…YWin`, `…Y`, `…YD`, `…YDWindow`, `…YDWin`, `…YDZeros` — `Bi`/`b_k`/`b′_k` copies of the `J` machinery (windows centered at `(k − ½)π`; `θ(−1) ≤ π/4 + 2/3 < π/2` from 9.8.22 keeps the `b_k` windows in `(−∞, −1)`; `env Bi′ ≤ KN` on `x ≤ 0` by compactness on `[c, 0]`). The counting needed `Y_ν`, `Y′_ν` zero-free on `(0, ν]`: for large `ν`, `Y_ν(ν) < 0 < Y′_ν(ν)` from the expansion at `ζ = 0`, then `(xY′)′ = (ν²/x − x)Y` (`besselYr_neg_deriv_pos_of`) — which also gives, for large `ν`, the deferred Stage 1 claims `ν < y_{ν,1}` and that `y′_{ν,m}` enumerates all positive zeros of `Y′_ν` (`besselYdZero_complete`). §10.21(viii) COMPLETE.

## §10.22 Integrals (started 2026-12-23)

Source: dlmf.nist.gov/10.22 (V1.2.x), fetched 2026-12-23; per-equation TeX (`10.22.E<n>.tex`) used for E5, E6, E15–E53, E59, E60, E62, E66, E71–E79 (E73 TeX 404 — taken from page text: `A = s(s−a)(s−b)(s−c)`, `s = ½(a+b+c)`). Notes: 10.22.20/21 have `2^{μ−1}` (TeX; flattened page text suggested `2^{2μ−1}`), 10.22.52 has `√π/(2p)`, 10.22.60 log argument is `a/(b + (b²−a²)^{1/2})`, 10.22.48 `ℜμ` bound to be re-read from TeX; 10.22.54–58, 61, 63–65, 67–70 read from page text only — re-check against TeX before formalizing. 10.22.72 carries Erratum (V1.0.21, normalization of `Q`). 10.22.78–79 added in V1.2.0.

Contents: (i) indefinite 10.22.1–7 (cylinder functions `𝒞_ν = AJ_ν + BY_ν`, `cylinderC`; 10.22.2 needs Struve `𝐇_ν`); (ii) finite intervals 10.22.8–38 (Neumann-type series 8–12; trigonometric arguments 13–26, incl. `I_ν` in 25; products 27–30; convolutions 31–35; fractional integral 36; orthogonality 37–38 — Lommel integrals, cf. `Section21Lommel`); (iii) `(x, ∞)` 10.22.39–40 (`γ`, `ψ`); (iv) `(0, ∞)` 10.22.41–75 (Mellin 41–45, `K_ν` in 46–47, 53, 68; Laplace 49–50; Gaussian 51–54 with `I_ν` and Kummer `𝐌`; orthogonality 55; Weber–Schafheitlin 56–65 with `𝐅` = regularized ₂F₁; double products 66–70 (Legendre `Q_{ν−1/2}` in 66, `I_ν`, `K_0`, `H^{(1)}`); triple products 71–75 (Ferrers `𝖯`, Legendre `Q` with Erratum, Heron `A`)); (v) Hankel transform and inversion 10.22.76–79 (Weber transform 78, 79); (vi) compendia (no formulas).

Prerequisites missing at start: `I_ν`, `K_ν` (§10.25 / 10.27 — define from DLMF's own formulas, then bridge), Struve `𝐇_ν` (11.2.1), Legendre/Ferrers `P`, `Q` (Ch. 14). Present: `cylinderC`, `hankelH1/2`, `kummerM` (Ch. 7), Mathlib `ordinaryHypergeometric`.

Plan: A (i) 10.22.1–7 (+ minimal Struve `𝐇` from 11.2.1 with 11.4.23–24-type recurrences); B (ii) series and products 8–12, 27–30, 36; C (ii) trigonometric arguments 13–26; D orthogonality 37–38, 55; E convolutions 31–35 (Laplace route, after F); F (iv) Mellin/Laplace/Gaussian 41–45, 49–54 (+ `I_ν`, `K_ν`), then (iii) 39–40; G Weber–Schafheitlin 56–65; H double/triple products 66–75 (Legendre functions — likely partly deferred); I Hankel inversion 76–79 (Titchmarsh-level analysis — likely deferred).
Stage A DONE 2026-12-23 (gate190): §10.22(i) complete — `Section22Indef` (**`dlmf_10_22_1`**, **`dlmf_10_22_3`**–**`dlmf_10_22_7`**, as `HasDerivAt` antiderivatives on the cut plane for `𝒞_ν = cylinderC A B ν`, `𝒟_μ = cylinderC A' B' μ`, arguments `az`, `bz` in the cut plane; helpers `hasDerivAt_cylinderC_sub`, `hasDerivAt_cylinderC_mul(_sub)`, `hasDerivAt_cpow_id`), `Section22Struve` (Struve `struveH` from **11.2.1** as `(½z)^{ν+1}G_ν(¼z²)`, `struveC_entire`, `hasDerivAt_struveH_sub` (`𝐇_ν′ = 𝐇_{ν−1} − (ν/z)𝐇_ν`), `hasDerivAt_struveH_pred` (`𝐇_{ν−1}′ = ((ν−1)/z)𝐇_{ν−1} + (½z)^{ν−1}/(√πΓ(ν+½)) − 𝐇_ν`), **`dlmf_10_22_2`** under `ν + ½ ∉ −ℕ` — DLMF states only `ν ≠ −½`, errata entry (imprecision)). Next: Stage B (10.22.8–12, 27–30, 36).
Stage B PROGRESS 2026-12-23 (gate192): `Section22Fin` (toolkit: `norm_inv_Gamma_shift` `‖1/Γ(ν+j+1)‖ ≤ B/(j−N)!`, `norm_besselE_le`, `norm_besselJ_ofReal_le`, `continuousOn_besselJ_Icc` (`ℜμ > 0`), `intervalIntegrable_besselJ` (`ℜμ > −1`), `integral_besselJ_sub` (`∫_0^x (J_{μ−1} − J_{μ+1}) = 2J_μ(x)`), `norm_besselJ_shift_le(_on)`, `tendsto_integral_besselJ_shift`, `summable_besselJ_shift`; **`dlmf_10_22_8`** (complex `ν`, `HasSum`), **`dlmf_10_22_9`**), `Section22Prod` (`intervalIntegrable_pow_besselJ_mul`, `summable_mul_pow_div_factorial_sub`, `besselJ_shift_control`; **`dlmf_10_22_27`**, **`dlmf_10_22_28`**, **`dlmf_10_22_29`**, **`dlmf_10_22_30`** (both equalities)), `Section22Pow` (`integral_cpow_besselJ_step` `bI(ν) = (ν+1)x^μJ_{ν+1}(x) + aI(ν+2)` without dividing by `ν+1`; **`dlmf_10_22_10_prod`** (coefficients `∏(a+j)/(b+j)`, all `ℜ(μ+ν+1) > 0`), **`dlmf_10_22_10`** (Γ form, needs `½ν − ½μ + ½ ∉ −ℕ`; otherwise DLMF's `Γ(a+k)/Γ(a)` is `(a)_k`)). Remaining in B: 10.22.11, 10.22.12 (harmonic-number identities `∑(−1)^{k−1}C(n,k)H_k = 1/n` + Cauchy products), 10.22.36 (fractional integral: termwise Beta integrals + a terminating Chu–Vandermonde sum).
Stage B continued 2026-12-23 (gate194): `Section22Psi` — harmonic identity `sum_choose_neg_one_pow_harmonic` (`∑_k C(n+1,k)(−1)^{n+1−k}H_k = (−1)^n/(n+1)`, by Pascal, no induction), `integral_one_sub_besselJ_zero_div` (**10.22.39**, second equality, as the power series `∑ g_n(x²/4)ⁿ`), **`dlmf_10_22_11`** (double series regrouped along antidiagonals with Chapter 8's `tsum_tsum_eq_tsum_antidiagonal`; `ψ(k+1) − ψ(1) = H_k` from `dlmf_5_4_14`); `Section22Frac` — `fallProdC_add` (falling-factorial Vandermonde), `chu_vandermonde` (`∑C(n,k)(−1)^k(α)_k(c+k)_{n−k} = (c−α)_n`), `integral_sub_cpow_mul_cpow` (scaled Beta), `hasSum_integral_frac_besselJ` (termwise integration by dominated convergence), **`dlmf_10_22_36`** (hypotheses as DLMF: `ℜα > 0`, `ℜν ≥ 0`). DEFERRED to §10.23: **10.22.12** — its second equality is `x = 2∑(2k+1)J_{2k+1}(x)` (Neumann), its first needs Neumann's expansion of powers `(½z)^ν = ∑(ν+2k)Γ(ν+k)/k! J_{ν+2k}(z)` plus `∑_{n=1}^m (−1)^{n−1}C(m,n)C(m+n,n)/n = 2H_m`. Stage B otherwise COMPLETE. Next: Stage C (10.22.13–26). Remaining part of 10.22.39 (the `∫_x^∞ J_0(t)/t dt + γ + ln(½x)` form) and 10.22.40 belong to Stage F.
Stage C DONE 2026-12-23 (gates 195–199): `Section22Trig` — **10.22.13** (from 10.9.26), **10.22.14–16** (folding `[0, π]` about `½π`), **10.22.17** (`ν ≠ 0`; via 10.2.3); **10.22.15** proved for `ℜν > −½` — DLMF's `ℜν > −1` is wrong unless `2μ ∈ ℤ` (ERRATUM). `Section22TrigY` — **10.22.18** as the limit `ν → 0` of 10.22.17: maximum-modulus bound `‖Y_{2ν}(2zc)‖ ≤ Kc^{−1/2}` (`‖ν‖ ≤ ¼`), dominated convergence, l'Hôpital by slopes; general `integral_besselY_zero_cos` (`= ½(∂_νJ_μ·J_{−μ} + J_μ·∂_νJ_{−μ})`). `Section22Sonine` — generic `hasSum_integral_besselJ_sin_cos`, **10.22.19**, **10.22.20** (duplication), `integral_besselJ_neg_sonine`; `Section22SonineY` — **10.22.21** (`μ ∉ ℤ` from 10.2.3; `μ = n` by continuity, maximum-modulus bound near `n`). `Section22Double` — engine `hasSum_integral_sin_cos_series` (power series in `sin^{2r}`, `cos^{2r}`, dominated convergence over `ℕ × ℕ`), **10.22.26** (binomial theorem; hypothesis `ζ² + z² ≠ 0`). `Section25Def` — `besselI` from **10.25.2** (definition only). `Section22Mixed` — **10.22.25** (Chu–Vandermonde). `Section22Square` — **10.22.22** (rising Vandermonde + duplication ×3). `Section22Rothe` — Hagen–Rothe convolution (periodic-polynomial argument), **10.22.24**, **10.22.23 at α = 0**; 10.22.23 for `α ≠ 0` is FALSE (ERRATUM, numerical + coefficient check). Next: Stage D.
Stage D DONE 2026-12-23 (gate200): `Section22Orth` — Lommel integrals on `[0, 1]` (`integral_mul_besselJ_mul_of_ne(_deriv)`, `integral_mul_besselJ_mul_self(_deriv)`, complex `ν`, `ℜν > −1`, from 10.22.4–5), **10.22.37** (any family of distinct positive zeros; `dlmf_10_22_37_besselJZero` for the §10.21 enumeration, `ν ≥ 0`), **10.22.38** (complex `a`, `b ≠ 0`, `ν`). `Section22OrthInf` — `exists_norm_besselJ_le_rpow` (`‖J_μ(t)‖ ≤ Kt^{−1/2}`, `t ≥ 1`), `tendsto_mul_besselJ_cross`, `integral_inv_mul_besselJ_mul` (`∫₀^∞ J_μJ_ρ dt/t = (2/π) sin(½(μ−ρ)π)/(μ²−ρ²)`), `integral_inv_mul_besselJ_sq` (`= 1/(2μ)`; limit `ρ → μ`, uniform bound `exists_norm_besselJ_add_le` from 10.9.6), **10.22.55** (complex `ν`, with absolute convergence). Next: Stage F (Stage E, convolutions 31–35, uses F's Laplace transforms).
Stage F DONE 2026-12-23 (gate201): `Section22Gauss` — `hasSum_integral_gauss` (termwise, entire in `b`), **10.22.51**, **10.22.54** (`kummerMReg` from 13.2.3; Kummer's transformation by Chu–Vandermonde), **10.22.52** (`e^{−x}I_κ(x)` coefficients by a telescoping recurrence); 52–54 need the branch `ℜp > 0` (errata, imprecision) and are stated for `ℜ(b/p) > 0`. `Section22Mellin` — **10.22.43** (strip of absolute convergence by Fubini with 10.22.51, then one integration by parts; conditional convergence as `lim ∫₀^R`), **10.22.41**, **10.22.45**. `Section22MellinY` — **10.22.44** (integer `ν` by continuity: two integrations by parts, maximum modulus in the order `exists_norm_besselY_le_of_circle`), **10.22.42**. `Section22Log` — **10.22.39**, **10.22.40** as `s → 0+` in the Mellin transforms. `Section25K` — `besselK` defined by 10.27.4, **10.27.1**. `Section22GaussY` — **10.22.53**. `Section22Hyp` — `hyp2F1Reg` (`𝐅` on the cut plane; continuation exists for all `a, b, c`), `pfaff_near_zero`. `Section22Laplace` — **10.22.49**, **10.22.50** (holomorphy in `a` on `ℜa > |ℑb|`). NOT ASSIGNED to any stage so far: 10.22.46–48 (46–47 need `K_ν`, now available). Next: Stage E (10.22.31–35).
10.22.46–48 DONE 2026-12-23 (gate202), closing the gap in the stage list: `Section32K` — `besselK_eq_hankelH1` (10.27.8), holomorphy of `K_ν(z)` in `z` (`ℜz > 0`) and `ν`, 10.27.3, 10.32.9, 10.32.10 (`integral_cpow_mul_exp_add_inv`), `K_{1/2}`, `integral_sq_sub_one_fubini`, 10.32.8. `Section22Lorentz` — **10.22.46** (Fubini with 10.22.51 for `b > 0`, holomorphy in `b`, one integration by parts for the conditionally convergent range). `Section22SonineInf` — **10.22.48** (`K_μ` version by Fubini, then `z → −ix`: `H^{(1)}`, conjugation, `J`). `Section22LorentzY` — 10.9.12 for `Y_ν`, `0 < ℜν < ½` (`integral_cos_mehlerSonine`), **10.22.47** (Fubini for `0 < ℜν < ½`, then holomorphy in `ν` of an absolutely convergent form after two integrations by parts). The deferred 10.9.5, 10.9.12, 10.9.21 now have their `K_ν` input (10.32.8). Next: Stage E (10.22.31–35).
Stage E DONE 2026-12-23 (gate203): `Section22Conv` — **10.22.34** (= 10.22.24 under `t = x sin²θ`; no Laplace transform needed), **10.22.35** (partial fractions), **10.22.31** (`C(μ) = 2J_{μ+ν+1}(x) − C(μ + 2)`, factorial decay of the remainder), **10.22.32**, **10.22.33** (10.12.3 at `θ = 0`). Next: Stage G (10.22.56–65).
Stage G DONE 2026-12-23 (gate204): `Section22WSTail` — uniform-in-order decay `exists_norm_besselJ_uniform` (energy estimate for `√tJ_μ(at)`), `wsValue` (one integration by parts), holomorphy in `λ` and `μ`, wrapper `differentiableOn_param_integral`. `Section22HypParam` — `differentiable_hypRegSeries_param`. `Section22WSK` — 10.43.19, `integral_wsK` (`K_ν(zt)J_μ(at)`, `ℜz > 0`), boundary values `z → ∓ib`, base region. `Section22WS` — **10.22.56** (continuation in `λ`, then `μ`; integer `ν` by continuity), 10.22.62–64 for `a ≠ b`. `Section22WSEq` — **10.22.57** (10.9.26 + 5.12.5), **10.22.62–64** at `a = b`. `Section22WSQuad` — 15.8.16 (`quadratic_transformation`), **10.22.58**. `Section22WSLog` — **10.22.65** (`λ → 1−`, then continuity in `b`, `c`). `Section22Exp` — **10.22.59–61** (Laplace transforms in closed form by 15.8.16, boundary `p → −ib`; `ExpAdm.boundary` for any cylinder function). ERRATUM 10.22.62 at `a = b` (needs `ℜν > ℜμ + 1`). Next: Stage H (10.22.66–75).
Stage H DONE 2026-12-23 (gate205): `Section22Weber` — **10.22.67** (termwise, Kummer, Cauchy product; `integral_gaussJJ`, `q = p²` complex). `Section22WeberMix` — **10.22.68** (derivative in the order at 0), `integral_mix_JJ` (10.22.67 against `u^{−m}e^{−x²/4u}`), **10.22.66**; `assocLegendreQ` = 14.3.7. `Section22Cauchy` — `cauchy_JH` (contour on the log surface, `|ℜν| < ℜμ + 2`, `b ≤ a`), **10.22.69** (also `a = b`), **10.22.70** + extension `ν + 2n − 3`; bounds `exists_norm_hankel_disk_le` near 0 for every `ν`, `exists_norm_hankelH1L_top`/`exists_norm_besselJL_top` on `0 ≤ ph z ≤ π`. `Section22TripTail` — explicit antiderivative for products of three Bessel pairs (exists iff `A ≠ 0`), `tendsto_tripVal`, holomorphy of `tripJ`. `Section22TripConv`, `Section22TripLap`, `Section22Trip` — Laplace transform in `a²` + uniqueness (`eq_of_laplace_line`), continuation in `μ`, `ν`: **10.22.71**, **10.22.72** (`ferrersP` = 14.3.1; `dlmf_10_22_72_reg` without `Q`). `Section22TripHeron` — **10.22.73**, **10.22.74** (`A > 0`, `A < 0`; `A = 0` for `ℜν > ½`; `dlmf_10_22_74_half`). `Section22TripH`, `Section22TripY` — **10.22.75** (`K_ν` integral, boundary value), for `|ℜν| < ½`. ERRATA 10.22.74 at `A = 0`; 10.22.72 at `μ − ν = 1, 2, …`. Next: Stage I (10.22.76–79, Hankel transform).
Stage I DONE 2026-12-23 (gate206), `ν` real, `f : ℝ → ℂ` integrable and of bounded variation near the point, value `½(f(x+) + f(x−))` as `lim_{R→∞}∫₀^R`: `Section22Inversion` — `transform_inversion` (Fubini + 1.14.3), `tendsto_osc` (Riemann–Lebesgue), `tendsto_dominated_error`. `Section22Quarter`, `Section22QuarterB` — quarter-circle contours (`Re` of the imaginary-axis part vanishes), `hankelH1_ne_zero_quad`. `Section22HankelK`, `Section22Hankel` — kernel `= (1/π)sin(R(y−x))/(y−x) +` oscillating `+` bounded error `→ 0`; **10.22.76**, **10.22.77** (`ν > −1`, DLMF's integrability conditions). `Section22HankelExt` — `inversion_of_perturb`; **10.22.79** (kernel of order `−ν` minus an `O(R^{−2ν})` term). `Section22WeberT` — **10.22.78** (Hankel kernel minus `Re((J_ν/H^{(1)}_ν)(at)·H^{(1)}_νH^{(1)}_ν)`). ERRATUM 10.22.77–79: integrability alone is not sufficient at every point (`dlmf_10_22_77_counterexample`). §10.22 is complete except 10.22.12 (with §10.23). Next: §10.23.

### §10.23 Sums

Source: dlmf.nist.gov/10.23 (V1.2.9), fetched 2026-12-23; transcription in `docs/dlmf_10_23_source.md`. No proofs of the general theorems on the page (Watson). Stages: A multiplication and Neumann addition theorems 10.23.1–5; B Graf 10.23.6–7; C Gegenbauer 10.23.8–9 (Gegenbauer polynomials 18.3 / 18.12.4); D Neumann's expansion 10.23.10–14; E examples 10.23.15–17, and the deferred 10.22.12; F Fourier–Bessel 10.23.18–21.
Stage A DONE 2026-12-23 (gate207): `Section23Mult` — `cylL` (`𝒞_ν` on the log surface, `hasDerivAt_cylL`, `cylL_rec`), `ladder_taylor` (Taylor series and Cauchy estimate for `F_k′ = cF_{k+1}`), **10.23.1** both signs (`t^{∓ν/2}𝒞_ν(zt^{1/2})` expanded at `t = 1`; `ℜλ > 0`), `𝒞 = J` without restriction (`dlmf_10_23_1_J`, `hasSum_mult_besselJ`), `exists_cylinderC_growth` (`‖𝒞_{ν±k}(z)‖ ≤ Mk!r^k`, `r > 2/|z|`). `Section23Neumann` — `neumann_core` (absolutely convergent double series grouped two ways), **10.23.2** both signs, `𝒞 = J` integer order unrestricted, **10.23.3–10.23.5**; `hasSum_int_split`. ERRATUM 10.23.1 (`λ` near `−1`). Next: Stage B (10.23.6–7).
Stage B DONE 2026-12-23 (gate208): `Section23Graf` — **10.23.6** (branches `grafW`, `grafChi` by logarithms, continuity in `v`, values at `v = 0`, real and nonnegative for `0 < v < u`, `0 ≤ α ≤ π`), `graf_expL` (`𝒞_ν(w)e^{iνχ} = ∑_k𝒞_{ν+k}(u)J_k(v)e^{ikα}` on the log surface: the two ladders of 10.23.1 in `1 − ve^{iα}/u`, `1 − ve^{−iα}/u`), **10.23.7** (`|ve^{±iα}| < |u|`, principal `𝒞_ν(w)`; automatic for `ℜu > 0`), `𝒞 = J` integer order without restriction (`dlmf_10_23_7_J`, by `laurent_unique` and 10.12.1). Next: Stage C (10.23.8–9).
Stage C DONE 2026-12-23 (gate209): `Section23GegPoly` — `gegC` = 18.5.10, `hasDerivAt_gegC` (18.9.19), 18.5.11 (`gegC_cos`), `exists_gegC_bound` (`|C_k^{(λ)}(cos α)| ≤ C(κR)^k`), `exists_geom_slack` (ratio `→ 1` gives `≤ Cκ^n`). `Section23GegSum` — `geg_finite` (`e_n = ∑_m C(n,m)(ν+2m)Γ(ν+m)/Γ(ν+n+m+1)s^me_{2m}` for `e_n + se_{n+2} = (ν+n+1)e_{n+1}`), `geg_zero_core`, `geg_master` (ladder `F_ν′ = 2F_{ν+1}` in `x = cos α`, values at `x = 0`, identity theorem on a strip in `α`). `Section23Gegenbauer` — **10.23.8** (`|ve^{±iα}| < |u|`, principal `w`; `𝒞 = J` unrestricted, any `w` with `w² = u² + v² − 2uv cos α`), **10.23.9**, and **10.23.15** (Stage E). Next: Stage D (10.23.10–14).
Stage D DONE 2026-12-23 (gate210): `Section23Expansion` — `bessel_regroup` (replace `z^m` in `∑ c_mz^m` by its Bessel series, collect `n = m + 2k`), `hasSum_neumann`; **10.23.12** with `neumannO` (**10.23.13**), **10.23.10** with `neumannCoeff` (**10.23.11**, any `0 < c′ < c`; `f` analytic in `|z| < c`), **10.23.14** (`ν ≠ 0, −1, …`; explicit coefficients in the Taylor coefficients `taylorC f`, since DLMF gives none). Next: Stage E (10.23.16–17, deferred 10.22.12; 10.23.15 done).
Stage E DONE 2026-12-23 (gate211): `Section23Examples` — `hasSum_besselJ_step2` (`∑β_kJ_{n+2k}` as a power series, coefficients against `stepT n j k = j!(n+j)!/((j−k)!(n+j+k)!)`), `sum_harmonic_stepT` (`∑_{k=1}^j (n+2k)/(k(n+k))·stepT = H_{n+j} − H_n`), `hasSum_besselJD_nat` (`∂J_ν/∂ν` at `ν = n` as a Bessel series); with 10.15.3 **10.23.17**, and **10.23.16**. **10.22.12** (both equalities; deferred from §10.22) by `sum_alt_harmonic_stepT`, so §10.22 is COMPLETE. Next: Stage F (Fourier–Bessel, 10.23.18–21).
Stage F DONE 2026-12-24 (gate212): `Section23FBContour` — `fb_contour`: `∑_{j<R} 2√(xt)J_ν(jx)J_ν(jt)/J_{ν+1}(j)² = ∫₀^R` (Hankel kernel) `+ Re ∫_{arc}` of `zJ_ν(xz)J_ν(tz)H^{(1)}_ν(z)/J_ν(z)`, by subtracting `∑ res·2z/(z²−j²)` (removable singularities) and the quarter circle (`re_integral_quarter_le`, generalized in `Section22Quarter`). `Section23FBZeros` — `IsBesselZeroSeq` (increasing enumeration of the positive zeros; exists for `ν > −1`, `= j_{ν,m}` for `ν ≥ 0`), radii `(k + ½ν + ¼)π` separate consecutive zeros for large `n`. `Section23FBWeak` — bounded kernels with vanishing interval integrals tend weakly to `0` on `L¹`. `Section23FBArc` — arc term bounded, `O(1/R)` against `t^{ν+½}`. `Section23FourierBessel` — **10.23.18–10.23.20** (`ν ≥ −½`, partial sums, value `½(f(x+) + f(x−))`), **10.23.21**. §10.23 is COMPLETE. Next: §10.24.

### §10.24 Functions of Imaginary Order (`Azurite/Texts/DLMF/Chapter10/Section24.lean`) — DONE 2026-12-24 (gate213)

Source: dlmf.nist.gov/10.24, fetched 2026-12-24. No errata.

| Item | Lean | Notes |
|---|---|---|
| 10.24.1 | `dlmf_10_24_1` (`J̃_ν`, `Ỹ_ν`), `dlmf_10_24_1_cylinderC` (`𝒞_{iν}`, complex `ν`, `z`) | |
| 10.24.2 | `besselJt`, `besselYt` (definitions) | |
| 10.24.3 | `gammaPhase` `= ℑ ln Γ(1+iν)`, `dlmf_10_24_3` (`ν ≠ 0`), `continuous_gammaPhase`, `gammaPhase_zero`, `gammaPhase_unique` | |
| 10.24.4 | `dlmf_10_24_4` | `J_{−iν}(x)`, `Y_{−iν}(x)` are the conjugates of `J_{iν}(x)`, `Y_{iν}(x)` |
| 10.24.5 | `dlmf_10_24_5`, `besselJt_besselYt_linearIndependent` | 10.5.1 and `ℜY_{iν} = coth(½πν)ℑJ_{iν}` (`besselY_imag_re`); `ν = 0` by 10.5.2 |
| 10.24.6 | `dlmf_10_24_6` | 10.17.3–4 with one term |
| 10.24.7–10.24.9 | `dlmf_10_24_7` (`ν ≠ 0`), `dlmf_10_24_7_zero` (`J_0 = 1 + O(x²)`), `dlmf_10_24_8`, `dlmf_10_24_9` | |
| Numerically satisfactory pairs | `tanh_mul_besselYt_small` (`tanh(½πν)Ỹ_ν` has the amplitude of `J̃_ν`, phase shifted by `½π`); large `x`: `dlmf_10_24_6` | the term itself is qualitative |
| Uniform expansions, zeros (Dunster 1990a) | reference only | |

### §10.25 Modified Bessel Functions: Definitions (`Azurite/Texts/DLMF/Chapter10/Section25.lean`; `Section25Def`, `Section25K`) — DONE 2026-12-24 (gate214)

Source: dlmf.nist.gov/10.25 (V1.2.9), fetched 2026-12-24. No errata.

| Item | Lean | Notes |
|---|---|---|
| 10.25.1 | `IsModBesselSol`, `dlmf_10_25_1` (`I_ν`, `K_ν`, cut plane), `dlmf_10_25_1_of_bessel` ("replacing `z` by `±iz`") | |
| "singularities of the same kind" | `dlmf_10_25_1_regular`, `dlmf_10_25_1_indices`, `dlmf_10_25_1_infinity` | as in §10.2(i) |
| 10.25.2 | `besselI` (`Section25Def`) | |
| `I_ν`: analytic, cut, entire in `ν` | `besselI_analytic`, `besselI_entire_int`, `besselI_cut`, `besselI_not_continuousAt_cut`, `besselIL_entire_nu` (every branch) | `besselIL`: `I_ν` on the logarithmic surface |
| 10.25.3 | `dlmf_10_25_3` (`\|ph z\| ≤ 3π/2 − δ`, error `O(1/z)`), `dlmf_10_25_3_principal`, `dlmf_10_25_3_unique` | `K_ν` is defined by 10.27.4 (`Section25K`); the uniqueness theorem shows it is the solution DLMF defines by 10.25.3 |
| `K_ν`: analytic, cut, branch point at `0` for all `ν`, entire in `ν` | `besselK_analytic`, `besselK_cut`, `besselKL_jump`, `besselK_branch_point`, `besselKL_entire_nu`, `besselK_entire_nu` | jump `−πi(I_ν + I_{−ν})` |
| real for `ν` real, `ph z = 0` | `besselI_besselK_ofReal_im`, `besselI_pos` (`ν > −1`) | |
| `𝒵_ν` | `modBesselZ`, `isModBesselSol_modBesselZ` | |
| Table 10.25.1 | **`dlmf_table_10_25_1`** (`ℜν ≥ 0`, all rows) (`Section25Table.lean`; 2026-12-31) | at `0`: constant Wronskian and `(I_ν, zI_ν′)` bounded; at `∞`: directions `(1, −1)`, `(1, 1)` of `K_ν(z)`, `K_ν(ze^{∓πi})` |
| 10.27.8 (first form) on the surface | `besselKL_eq_hankel` | for §10.27, §10.34, §10.40 |

Unblocked by `I_ν`, `K_ν`: 10.9.28, 10.9.30, 6.7.15–6.7.16 (all DONE 2026-12-24, gate226), 10.21.17–10.21.18 and 10.21.3 (DONE 2026-12-24, gate227; see §10.21).

### §10.26 Graphics (`Azurite/Texts/DLMF/Chapter10/Section26.lean`) — DONE 2026-12-24 (gate215); §10.26(iii) in §10.45

Source: dlmf.nist.gov/10.26 (V1.2.9), fetched 2026-12-24. Figures only; formalized is what they display (`x > 0`, `ν` real; `besselIr`, `besselKr` real-valued).

| Item | Lean | Notes |
|---|---|---|
| Figures 10.26.1, 10.26.3, 10.26.5 (`I_ν`, `I_ν′`) | `dlmf_figure_10_26_1_zero`, `besselIr_pos`, `deriv_besselIr_pos`, `besselIr_strictMonoOn`, `besselIr_lt_order` (decreasing in `ν ≥ 0`), `tendsto_besselIr_zero`, `tendsto_besselIr_besselKr_atTop` | order: `W = x(I_ν′I_μ − I_νI_μ′)`, `W′ = (ν² − μ²)I_νI_μ/x`; `I_μ/I_ν` increases to `1` |
| Figures 10.26.1, 10.26.4, 10.26.6 (`K_ν`, `K_ν′`) | `besselKr_pos`, `deriv_besselKr_neg`, `besselKr_strictAntiOn`, `besselKr_lt_order` (increasing in `ν ≥ 0`), `tendsto_besselKr_zero` | from `K_ν(x) = ½∫e^{−x cosh t}cosh νt dt` (`besselKr_integral`) |
| Figure 10.26.2 (scaled) | `exp_neg_mul_besselIr_zero_strictAntiOn`, `exp_mul_besselKr_strictAntiOn`, `tendsto_besselIr_scaled`, `tendsto_besselKr_scaled` | the maximum of `e^{−x}I_1(x)` is not formalized |
| §10.26(ii) (10.27.6, 10.27.8 applied to §10.3(ii)) | `besselI_eq_besselJ`, `besselK_eq_hankelH1_of_arg`, `norm_besselI_besselK` | upper signs, `−π < ph z ≤ ½π` |
| Figures 10.26.7–10.26.10 (`Ĩ_ν`, `K̃_ν`) | DONE in §10.45 (`besselIt_besselKt_zeros`, `besselKt_pos`, `besselKt_antitoneOn`) | defined in 10.45.2 |

Also: `hasDerivAt_besselI`, `hasDerivAt_besselK` (parts of 10.29.1–10.29.2, `ℜz > 0`); most of §10.37 (monotonicity).

### §10.27 Connection Formulas (`Azurite/Texts/DLMF/Chapter10/Section27.lean`; 10.27.1, 10.27.4 in `Section25K`) — DONE 2026-12-24 (gate216)

Source: dlmf.nist.gov/10.27 (V1.2.9), fetched 2026-12-24. No errata. Every formula is proved on the logarithmic surface for all `z = e^w` (suffix `_L`), then for principal values. DLMF's closed sectors: at an endpoint where `ze^{±½πi}` has phase `−π` the principal value is the one from the other side of the cut; those endpoints are covered by the surface versions.

| Item | Lean | Notes |
|---|---|---|
| `I_{−ν}`, `K_{−ν}` solve 10.25.1 | `isModBesselSol_neg` | |
| 10.27.1, 10.27.4 | `dlmf_10_27_1`, `dlmf_10_27_4` | |
| 10.27.2, 10.27.3 | `dlmf_10_27_2(_L)`, `dlmf_10_27_3(_L)` | all `ν`, `z ≠ 0` |
| 10.27.5 | `dlmf_10_27_5(_L)`, `dlmf_10_27_5_limit` | value, and limit of 10.27.4 |
| 10.27.6–10.27.8 | `dlmf_10_27_6`, `dlmf_10_27_7`, `dlmf_10_27_8` (and `_L`) | both signs; lower sign by 10.11.1, 10.11.5 |
| 10.27.9–10.27.11 | `dlmf_10_27_9`, `dlmf_10_27_10`, `dlmf_10_27_11` (and `_L`) | `besselKL_half_shift` |

### §10.28 Wronskians and Cross-Products (`Azurite/Texts/DLMF/Chapter10/Section28.lean`) — DONE 2026-12-24 (gate217)

Source: dlmf.nist.gov/10.28 (V1.2.9), fetched 2026-12-24. No errata.

| Item | Lean | Notes |
|---|---|---|
| 10.28.1 | `dlmf_10_28_1` (cut plane), `dlmf_10_28_1_cross` (cross-product, `z ≠ 0`) | 10.5.1 with 10.27.6 |
| 10.28.2 | `dlmf_10_28_2` (cut plane), `dlmf_10_28_2_cross` (cross-product, `z ≠ 0`) | 10.5.2 with 10.27.6, 10.27.8 |
| derivatives (10.29.2) | `besselI_deriv_add`, `besselI_deriv_sub`, `besselK_deriv_add` | continued from `ℜz > 0` |

### §10.29 Recurrence Relations and Derivatives (`Azurite/Texts/DLMF/Chapter10/Section29.lean`) — DONE 2026-12-24 (gate218)

Source: dlmf.nist.gov/10.29 (V1.2.9), fetched 2026-12-24. No errata. For `𝒵_ν = A I_ν + B e^{νπi}K_ν` (`modBesselZ A B`). The sentence after 10.29.3 (Onoe's modified quotients) is a literature pointer.

| Item | Lean | Notes |
|---|---|---|
| 10.29.1 | `dlmf_10_29_1` (`z ≠ 0`), `dlmf_10_29_1_deriv` (cut plane) | `besselI_rec`, `besselK_rec`: 10.6.1 with 10.27.6, 10.27.8 |
| 10.29.2 | `dlmf_10_29_2` | also `besselK_deriv_sub`, `hasDerivAt_modBesselZ` |
| 10.29.3 | `dlmf_10_29_3` | |
| 10.29.4 | `dlmf_10_29_4_pos`, `dlmf_10_29_4_neg` | `zdOp` iterated |
| 10.29.5 | `dlmf_10_29_5` | `choose_add_sum` |

### §10.30 Limiting Forms (`Azurite/Texts/DLMF/Chapter10/Section30.lean`) — DONE 2026-12-24 (gate219)

Source: dlmf.nist.gov/10.30 (V1.2.9), fetched 2026-12-24. No errata. `z → 0` along `𝓝[≠] 0`, principal values. The pointers after 10.30.3 (10.45.2, 10.45.7: imaginary order) belong to §10.45; after 10.30.5, `K_ν` is 10.25.3 (§10.25).

| Item | Lean | Notes |
|---|---|---|
| 10.30.1 | `dlmf_10_30_1` | series |
| 10.30.2, 10.30.3 | `dlmf_10_30_2`, `dlmf_10_30_3` | 10.7.7, 10.7.2 with 10.27.8 (`tendsto_nhdsNE_of_sectors`) |
| 10.30.4 | `dlmf_10_30_4_L` (`O(1/z)` relative error), `dlmf_10_30_4` (`∼`) | `besselIL_two_term` with 10.25.3 |
| 10.30.5 | `dlmf_10_30_5_L` (full sector, both signs), `dlmf_10_30_5` (principal values, `±ph z ≤ π`) | |

`pi_I_mul_besselIL` (`πi I_ν = e^{−νπi}K_ν(z) − K_ν(ze^{πi})`, and its mirror) is the case `m = ±1` of 10.34.2.

### §10.31 Power Series (`Azurite/Texts/DLMF/Chapter10/Section31.lean`) — DONE 2026-12-24 (gate220)

Source: dlmf.nist.gov/10.31 (V1.2.9), fetched 2026-12-24. No errata. `I_ν` is 10.25.2 with 10.27.1; `K_ν`, `ν ∉ ℤ`, is 10.27.4; negative `n` by 10.27.3.

| Item | Lean | Notes |
|---|---|---|
| 10.31.1 | `dlmf_10_31_1` | 10.27.5 with `hasDerivAt_besselI_nu`, `pseries_besselCD_neg_nat`, `tsum_digamma_add` |
| 10.31.2 | `dlmf_10_31_2` | `n = 0`; coefficients are `harmonic k` |
| 10.31.3 | `dlmf_10_31_3` | Cauchy product, `besselC_conv` (§10.8) |

### §10.32 Integral Representations (`Azurite/Texts/DLMF/Chapter10/Section32.lean`, `Section32K.lean`) — DONE 2026-12-24 (stages A–E, gate221–gate225)

Source: dlmf.nist.gov/10.32 (V1.2.9), fetched 2026-12-24.

Stages: A (from §10.9 and the loops) [done]; B: 10.32.6, 10.32.7, 10.32.11 (oscillatory integrals along the real line), 10.9.5, 10.9.12, 10.9.21 [done]; C: 10.32.14 (Mellin–Barnes, `|ph z| < 3π/2`) [done]; D: products 10.32.16–10.32.18 [done]; E: 10.32.19 (Mellin–Barnes for `K_μK_ν`) [done].

| Item | Lean | Notes |
|---|---|---|
| 10.32.1 | `dlmf_10_32_1` (three forms) | 10.32.2 at `ν = 0`; 10.9.1 |
| 10.32.2 | `dlmf_10_32_2_theta`, `dlmf_10_32_2_t` (both signs) | 10.9.4 at `iz` (`besselI_eq_of_besselJ`), `t = cos θ` |
| 10.32.3 | `dlmf_10_32_3` (`n ∈ ℤ`) | 10.9.2 at `−iz` |
| 10.32.4 | `dlmf_10_32_4` | `dlmf_10_9_13_ser` with `z = 0`, `ζ = z` |
| 10.32.5 | `dlmf_10_32_5` (both signs, `z ≠ 0`) | 10.9.3 at `±iz` with 10.27.8; `besselK_zero_eq_integral` on `[0, ½π]` |
| 10.32.6 | `dlmf_10_32_6` (both forms; limits of `∫₀^R`) | `Section32Osc`: 10.32.7 at `ν = 0`, `u = sinh t` |
| 10.32.7 | `dlmf_10_32_7_cos`, `dlmf_10_32_7_sin` (`ν ≠ 0`) | `Section32Osc`: contour shift to `ℑt = ∓½π`; `tendsto_integral_cos_sinh` without the divisions |
| 10.32.11 | `dlmf_10_32_11` (limit of `∫₀^R`) | `Section32Basset`: by parts, Fubini with the Gaussian sine integral, 10.32.10, continuation in `z` |
| 10.32.8 | `dlmf_10_32_8_t`, `dlmf_10_32_8_cosh` | `integral_exp_mul_sq_sub_one` (`Section32K`), `t = cosh` |
| 10.32.9 | `dlmf_10_32_9` | `besselK_eq_integral` |
| 10.32.10 | `dlmf_10_32_10` (`\|ph z\| < ¼π`) | real case continued (`differentiableOn_param_integral`) |
| 10.32.12 | `dlmf_10_32_12` (contour as in 10.9.17) | `zetaLoop_eq`, `zetaLoop_eq_ser` with `b = −z` |
| 10.32.13 | `dlmf_10_32_13` | 10.9.24 at `iz` |
| 10.32.14 | `dlmf_10_32_14_L` (`\|ph z\| < 3π/2`, log surface), `dlmf_10_32_14` (principal values), `dlmf_10_32_14_line_L` (`\|ℜν\| < ½`, a single line) | `Section32MB`: separating contour = line `ℜt = c < ½ − \|ℜν\|` with positive circles around the poles `0, …, −(M−1)` of `Γ(t)` to its right; Laplace integral (`besselK_laplace`) with `mbT_eq` (5.13.1 for `M = 0`, then integration in `x`), Fubini, continuation in `z` |
| 10.32.15 | `dlmf_10_32_15` (`z ≠ 0`) | 10.9.26 at `iz` |
| 10.32.16 | `dlmf_10_32_16` (both signs, DLMF's full range) | `Section32ProdJ`: loops of 10.9.17 and 10.32.12, tails `macKQ`, `macKR` of `∫_ℝ e^{−x cosh r − νr} dr`, for `ℜμ > \|ℜν\|`; then the recurrence `integral_macJ_rec` |
| 10.32.17 | `dlmf_10_32_17` (both signs) | `Section32Prod`: convolution (`besselK_mul_eq_conv`, `conv_same_eq`) |
| 10.32.18 | `dlmf_10_32_18` (`K_ν(zζ/t)` on the log surface), `dlmf_10_32_18_principal` | `Section32Prod`: Fubini for `z, ζ > 0`, continuation in `z` then `ζ`; `exists_norm_besselKL_le`. IMPRECISION (branch), see errata |
| 10.32.19 | `dlmf_10_32_19` | `Section32MBProd`: 10.32.13 in symmetric form (`besselK_mb_symm`) in 10.32.17, Fubini, 5.12.7 (`integral_cosh_mul_two_cosh_cpow`) |

Not formalized: the literature pointers after 10.32.19 (Paris and Kaminski, integrals for `J_νK_ν`, `I_νK_ν`) and §10.32(iv).

### §10.33 Continued Fractions (`Azurite/Texts/DLMF/Chapter10/Section33.lean`) — DONE 2026-12-25 (gate235)

Source: dlmf.nist.gov/10.33 (V1.2.9). As §10.10, from the recurrence 10.29.1. mpmath checks include a case with `I_{ν+1}(z) = 0`.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.33.1 | **`dlmf_10_33_1`** (`z ≠ 0`, `I_{ν−1}(z) ≠ 0`; `besselIKA`, `besselKB`) | `cfConverges_rec_one` with `σ = 1` |
| 10.33.2 | **`dlmf_10_33_2`** (`ν ≠ 0, −1, …`, `I_{ν−1}(z) ≠ 0`; `besselISA`, `besselSB`) | `cfConverges_rec_two` with `σ = 1`; `z = 0` included |

### §10.34 Analytic Continuation (`Azurite/Texts/DLMF/Chapter10/Section34.lean`) — DONE 2026-12-25 (gate236)

Source: dlmf.nist.gov/10.34 (V1.2.9). On the surface of `ln z` as §10.11 (`z e^{mπi}` ↦ `w + mπi`; `besselIL`, `besselKL` of §10.25). Checked numerically against ODE continuation around `z = 0`.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.34.1 | **`dlmf_10_34_1`** | `besselIL_shift` |
| 10.34.2 | **`dlmf_10_34_2`** (`ν ∉ ℤ`) | 10.27.4 |
| 10.34.3 | **`dlmf_10_34_3`** (all `ν`, both signs) | `pi_I_mul_besselIL` |
| 10.34.4 | **`dlmf_10_34_4`** (`ν ∉ ℤ`, both signs) | |
| 10.34.5, 10.34.6 | **`dlmf_10_34_5`**, **`dlmf_10_34_6`** (both signs); "limiting values": `dlmf_10_34_5_limit`, `dlmf_10_34_6_limit` | from 10.11.7 |
| 10.34.7 | **`dlmf_10_34_7`** (real `ν`, `ph z ≠ π`, `z ≠ 0`), **`dlmf_10_34_7_complex`** (`ν̄`), **`dlmf_10_34_7_surface`** | `besselIL_conj`, `besselKL_conj` |
| `m = ±1`, principal branch | `dlmf_10_34_1_principal`, `dlmf_10_34_2_principal` | `log_neg_of_arg` |

### §10.35 Generating Function and Associated Series (`Azurite/Texts/DLMF/Chapter10/Section35.lean`) — DONE 2026-12-25 (gate237)

Source: dlmf.nist.gov/10.35 (V1.2.9). §10.12 at `iz` with `J_m(iz) = i^m I_m(z)` (`besselJ_int_I_mul`). Series as `HasSum`, `I₀(z)` moved to the other side.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.35.1 | **`dlmf_10_35_1`** (`t ≠ 0`, all `z`) | 10.12.1 at `(iz, −it)` |
| 10.35.2 | **`dlmf_10_35_2`** (`z, θ ∈ ℂ`) | `hasSum_pairI` at `t = e^{iθ}` |
| 10.35.3 | **`dlmf_10_35_3`**; even/odd parts `cosh(z sin θ)`, `sinh(z sin θ)`: **`dlmf_10_35_3_parts`** | 10.12.2 at `iz` |
| 10.35.4 | **`dlmf_10_35_4`** | `θ = 0` |
| 10.35.5 | **`dlmf_10_35_5`** (both signs) | 10.35.2 at `θ = 0, π` |
| 10.35.6 | **`dlmf_10_35_6`** | 10.12.5 at `iz` |

### §10.36 Other Differential Equations (`Azurite/Texts/DLMF/Chapter10/Section36.lean`) — DONE 2026-12-25 (gate238)

Source: dlmf.nist.gov/10.36 (V1.2.9). `𝒵_ν = modBesselZ A B ν`, principal branch, arguments in the cut plane; proofs as §10.13 with 10.25.1. All equations checked numerically.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.13.1–10.13.6 with `λ² ↦ −λ²`, `𝒞 ↦ 𝒵` | **`dlmf_10_36_13_1`**, …, **`dlmf_10_36_13_6`** (10.13.4: `_upper`, `_lower`) | master `dlmf_10_36_13_5` (`modF`) |
| 10.13.8 with `λ² ↦ −λ²` | **`dlmf_10_36_13_8`** (`w^{(2n)} = λ^{2n}z^{−n}w`) | `hasDerivAt_modF_half`, `modPhi`, `modPsi` |
| 10.36.1 | **`dlmf_10_36_1`** (`w = 𝒵_ν′`) | |
| 10.36.2 | **`dlmf_10_36_2`** (both signs) | `modBesselZ_exp_ode` |
| products: 10.13.9–10.13.11 with `z ↦ iz` | **`dlmf_10_36_13_9`**, **`dlmf_10_36_13_10`**, **`dlmf_10_36_13_11`** | `ThetaJet` |

### §10.37 Inequalities; Monotonicity (`Azurite/Texts/DLMF/Chapter10/Section37.lean`) — DONE 2026-12-25 (gate239)

Source: dlmf.nist.gov/10.37 (V1.2.9).

| DLMF | Lean | Notes |
| --- | --- | --- |
| `I_ν(x)`, `K_ν(x)` for fixed `ν ≥ 0`, and for fixed `x > 0` | **`dlmf_10_37_x`**, **`dlmf_10_37_nu`** (`ν ∈ [0, ∞)`) | from §10.26 |
| 10.37.1 | **`dlmf_10_37_1`** (`0 ≤ ν < μ`, `|ph z| ≤ ½π`, `z ≠ 0`) | not Everitt–Jones' route: `|K_ν(z)|² = ½∫₀^∞ exp(−½t − ℜ(z²)/t)K_ν(|z|²/t)dt/t` (`norm_sq_besselK`, 10.32.18 with `ζ = z̄`) for `ℜz > 0`; Nicholson 10.9.30 on `ℜz = 0` (`norm_sq_hankelH1_ofReal`) |
| "10.37.1 holds for `|ph z| < π` … definitely not the case" | **`dlmf_10_37_1_sharp`** (fails on every ray `½π < |ph z| < π`) | `K_{3/2} = (1 + 1/z)K_{1/2}`; `besselK_three_half_lt`: reversed for nonreal `z`, `ℜz < −½` |
| Cited literature (Paris, Laforgia, Pal′tsev, Petropoulou, Segura, Gaunt) | pointers, not formalized | |

### §10.38 Derivatives with Respect to Order (`Azurite/Texts/DLMF/Chapter10/Section38.lean`) — DONE 2026-12-25 (gate240)

Source: dlmf.nist.gov/10.38 (V1.2.9). All formulas checked numerically.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.38.1 | **`dlmf_10_38_1`** (`z ≠ 0`, `ν ≠ −1, −2, …`), **`dlmf_10_38_1_neg`** (`ν ≠ 1, 2, …`) | `hasDerivAt_besselI_nu_qser` (all `ν`) |
| 10.38.2 | **`dlmf_10_38_2`** (`ν ∉ ℤ`) | `sin_mul_besselKD` (all `ν`) |
| 10.38.3, 10.38.4 | **`dlmf_10_38_3`**, **`dlmf_10_38_4`** (`n = 0, 1, …`) | 10.15.3, 10.15.4 at `σz`, `σ = ±i` (`ModRot`) |
| 10.38.5 | **`dlmf_10_38_5`** | `n = 0` |
| 10.38.6 | **`dlmf_10_38_6`**, **`dlmf_10_38_6_neg`** (`x > 0`) | analytic continuation of 10.15.6, 10.15.7 to `y = ix`: the entire functions `ordGe`, `ordG7e` vanish identically |
| 10.38.7 | **`dlmf_10_38_7`** (both signs) | 10.38.2 at `ν = ±½` |
| Brychkov–Geddes (2005) | pointer, not formalized | |

### §10.39 Relations to Other Functions (`Azurite/Texts/DLMF/Chapter10/Section39.lean`) — DONE 2026-12-25 (gate241) except 10.39.6, 10.39.8 (DEFERRED)

Source: dlmf.nist.gov/10.39 (V1.2.9). From `I_ν(z) = (½z)^ν E_ν(iz)` and §10.16. Checked numerically.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.39.1, 10.39.2 | **`dlmf_10_39_1`**, **`dlmf_10_39_2`** (`z ∉ (−∞, 0]`) | 10.39.2 from 10.27.2 |
| Airy functions | pointer to §9.6(i)–(ii) | |
| 10.39.3, 10.39.4 | **`dlmf_10_39_3_4`** (`z ≠ 0`, principal values) | in `Chapter12/Section7Bessel.lean` |
| 10.39.5 | **`dlmf_10_39_5`** (`2ν ≠ −1, −2, …`, both signs, all `z`) | `gamma_mul_besselE_eq` at `±iz` |
| 10.39.6 | DEFERRED (Ch. 13) | Kummer's `U`, with 10.16.6, 9.6.21–22 |
| 10.39.7 | **`dlmf_10_39_7`** (`2ν ≠ −1, −2, …`, `z ≠ 0`) | no restriction on `ph z` |
| 10.39.8 | DEFERRED (Ch. 13) | Whittaker's `W_{0,ν}`, with 10.16.8 |
| 10.39.9 | **`dlmf_10_39_9`** (`ν ≠ −1, −2, …`) | |
| 10.39.10 | **`dlmf_10_39_10`** (joint limit) | 10.16.10 at `iz` (`tendsto_olverF_besselE`) |

### §10.40 Asymptotic Expansions for Large Argument (`Azurite/Texts/DLMF/Chapter10/Section40.lean`, `Section40Nu.lean`, `Section40Prod.lean`, `Section40Real.lean`) — DONE 2026-12-25 (gate242)

Source: dlmf.nist.gov/10.40 (V1.2.9). `besselKN ν w = (2z/π)^{½}e^zK_ν(z)` is the normalized `H⁽¹⁾_ν` of §10.17 at `ze^{πi/2}`. On the log surface `z = eʷ` unless noted. Checked numerically (products, `ν`-derivative, §10.40(ii)).

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.40.1, 10.40.3 | **`dlmf_10_40_1`**, **`dlmf_10_40_3`** (principal, `|ph z| ≤ ½π − δ`) | 10.40.5 with the recessive term absorbed; `b_k` by 10.29.2 |
| 10.40.2, 10.40.4 | **`dlmf_10_40_2`**, **`dlmf_10_40_4`** (`|ph z| ≤ 3π/2 − δ`), `dlmf_10_40_2_principal` | 10.17.5, 10.17.11 |
| 10.40.5 | **`dlmf_10_40_5`** (both signs) | 10.34.3, `m = 0` (`besselIL_eq_KN`) |
| 10.40.6, 10.40.7 | **`dlmf_10_40_6`**, **`dlmf_10_40_7`** with general terms `besselM2Coeff`, `besselN2Coeff`; printed terms `dlmf_10_40_6_7_coeffs` | `d_{p+2} = c_{p+2} + (½(p+1)² − ν²)c_p` (`hankelConvB_add_two`), complex `ν` |
| 10.40.8 | **`dlmf_10_40_8`** (`|z| ≥ 1`) | Cauchy's estimate on `|μ − ν| = 1` for the remainder 10.40.10, uniform by 10.40.11 |
| 10.40.9 | `besselKalpha` (polynomial form), **`dlmf_10_40_9`** (as printed, no vanishing factor) | |
| §10.40(ii) | **`dlmf_10_40_ii`** (`ℓ ≥ \|ν\| − ½`; `ℓ ≥ 1` not needed) | 10.32.8 and the binomial remainder |
| 10.40.10–10.40.12 | **`dlmf_10_40_10`**, **`dlmf_10_40_11`**, **`dlmf_10_40_12`**; `I_ν`: `dlmf_10_40_iii_I` | paths with `ℜt` monotone (erratum: DLMF has `\|ℜt\|`) |
| 10.40.13, 10.40.14 | **`dlmf_10_40_13`** (`ℓ ≥ ℓ₀(ν)`), **`dlmf_10_40_14`** (`|ph z| < π`, open as 10.17.18) | |

### §10.41 Asymptotic Expansions for Large Order (`Azurite/Texts/DLMF/Chapter10/Section41*.lean`) — DONE 2026-12-25 (stage A gate243, stage B gate244, stage C gate245)

Source: dlmf.nist.gov/10.41 (V1.2.9). Stages: (A) §10.41(i)–(iii), 10.41.1–10.41.11 — DONE; (B) §10.41(iv), 10.41.12–10.41.13 and derivatives — DONE; (C) §10.41(v), 10.41.14–10.41.15: `z`-asymptotics of the Airy-type expansions of §10.20 — DONE.

Method (stage A), not the real-variable machinery of §10.19: with `w = ln z`, `dη/dw = q = (1+z²)^{½}` and `ℜq > 0` for `|ph z| < ½π`, so `ℜη` increases along every ray. `Y = ce^{±νη}q^{½}F(νz)` and the truncated series satisfy the same second-order system up to `−2(∓1)^{n−1}ν^{1−n}dU_n/dη` (`debyeC_residual`); a Gronwall bound along the ray (`debye_ray_volterra`) from `z = ∞` (`K_ν`, normalized by 10.40.2) or `z = 0` (`I_ν`). For `I_ν` the constant is `κ = 1 + O(ν^{−n})` by `z → +∞` and 10.40.1. No Stirling series.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.41.1, 10.41.2 | **`dlmf_10_41_1`**, **`dlmf_10_41_2`** (`z ≠ 0`, principal values) | 10.19.1, 10.19.2 at `±iz` (`exists_modRot_cpow`) |
| 10.41.3, 10.41.4 | **`dlmf_10_41_3`** (`ν ≥ ν₀`), **`dlmf_10_41_4`** (`ν ≥ 1`), uniformly for `|ph z| ≤ ½π − δ` | covers §10.41(ii) (`0 < z < ∞`) and (iii) |
| 10.41.5, 10.41.6 | **`dlmf_10_41_5`**, **`dlmf_10_41_6`** (same sector) | `debyeVT_identityC` |
| 10.41.7, 10.41.8 | `besselEta`; `p = (1 + z²)^{−½}` in the statements | |
| 10.41.9 | `debyeU`, `debyeV` (`Section41U`); complex `p`: `debyeUC`, `debyeVC` | |
| 10.41.10, 10.41.11 | **`dlmf_10_41_10`**, **`dlmf_10_41_11`** (`Section41U`, 2026-12-20) | |
| Figures 10.41.1, 10.41.2 | not formalized (mapping `z ↦ η`; `c`, `𝐊` are in §10.20) | |
| 10.41.12 | **`dlmf_10_41_12`** (`ν > 0`, `ℓ ≥ 1`, `|ph z| ≤ ½π − δ`, principal values); derivative **`dlmf_10_41_12_deriv`** | the error function of `K_ν` at `t = −1/z` (`debyeErr_neg`; `U_k(−p) = (−1)^kU_k(p)`) |
| 10.41.13 | **`dlmf_10_41_13`** (`|ph z| ≤ 3π/2 − δ`, log surface; `(1+z²)^{¼}`, `η`, `p` continued: `debyeSM`, `debyeSEta`, `debyeSP`, `debyeS_eq`), `dlmf_10_41_13_principal`; derivative **`dlmf_10_41_13_deriv`** | positive axis: `debye_compare_raw` with residual `O(p^{ℓ})` (`p^k \| U_k`); sector: with `t = 1/z` the error is (analytic in `t`) `+ O(t^ℓ)` by 10.40.2, and the real bound forces the analytic part to be `O(t^ℓ)` (`norm_le_of_real_bound`) |
| 10.41.14, 10.41.15 | **`dlmf_10_41_14`**, **`dlmf_10_41_15`** (`ν > 0`, `ℓ ≥ 0`, `\|ph z\| ≤ π − δ`; prefactor `2^{½}r(z)^{−1}`, `prefC_pow_four`; `A_k = ucAh k`, `B_k = ucBh k`); **`dlmf_10_41_v`**: the same two error terms serve `J`, `Y`, `H^{(1)}`, `H^{(2)}`, and the `B`-error is `O(ζ^{−3ℓ−2})` (DLMF: `O(ζ^{−3ℓ−1})`) | `H^{(1,2)}(νz)` by 10.41.13 at `ze^{∓πi/2}`, `Ai(e^{±2πi/3}ν^{2/3}ζ)` by 9.7.5–6 with the same exponential factor; `ufMatch` evaluated at `ζ^{½} = ±ic` and truncated (`match_trunc`); solved for the errors by the Wronskian 9.2.9 |
| §10.41(v), remaining prose | pointer only (failure as `z → 0+`; numerical use) | |

### §10.42 Zeros (`Azurite/Texts/DLMF/Chapter10/Section42.lean`) — DONE 2026-12-25 (gate246)

Source: dlmf.nist.gov/10.42 (V1.2.9); no numbered equations.

| DLMF | Lean | Notes |
| --- | --- | --- |
| zeros of `I_ν`, `K_ν` from those of `J_ν`, `H^{(1)}_ν` | **`dlmf_10_42_I`**, **`dlmf_10_42_K`** (surface and principal values) | 10.27.6, 10.27.8 |
| real zeros of `I_ν`, `ν` real | **`dlmf_10_42_real_zeros`** (`z ≠ 0`; exactly `±x₀` if `−2ℓ < ν < −(2ℓ−1)`, else none), every branch: `dlmf_10_42_real_zeros_branch` | `I_{−μ} = I_μ + (2/π) sin(μπ)K_μ`; `I_ν/K_ν` increasing by 10.28.2 |
| rotation through `−½π`; conjugate sector | **`dlmf_10_42_rotation`**, **`dlmf_10_42_conj`** | the plotted zeros (`n = 1, 5, 10`) not formalized |
| `K_ν ≠ 0` in `\|ph z\| ≤ ½π`, `ν` real | **`dlmf_10_42_K_ne_zero`** | `hankelH1_ne_zero_quad`, conjugation |
| number of zeros in `\|ph z\| ≤ π`; complex `ν` | references only (Watson pp. 511–513; Ferreira–Sesma) | optional: Watson's count by the argument principle |

### §10.43 Integrals (`Azurite/Texts/DLMF/Chapter10/Section43*.lean`) — DONE 2026-12-25 (stages A–E, gates 247–251)

Source: `docs/dlmf_10_43_source.md`. Stages: (A) §10.43(i) and 10.43.6–10 — DONE; (B) 10.43.4, 10.43.5 — DONE; (C) §10.43(iii) Bickley functions 10.43.11–17 — DONE; (D) §10.43(iv) 10.43.18–29 — DONE; (E) §10.43(v) Kontorovich–Lebedev transform 10.43.30–32, conditions (a) and (b) — DONE.

| DLMF | Lean | Notes |
| --- | --- | --- |
| 10.43.1, 10.43.3 | **`dlmf_10_43_1`**, **`dlmf_10_43_3`** (`HasDerivAt`, cut plane; `±` = `s` with `s² = 1`) | 10.29.2 |
| 10.43.2 | **`dlmf_10_43_2`** (`ν + ½ ∉ {0, −1, …}`, erratum as for 10.22.2) | `struveL` (11.2.2), `Section43Struve` |
| 10.43.4 | **`dlmf_10_43_4`**, **`dlmf_10_43_4_second`** (`HasSum`; integrability in `integral_besselI_zero_sub_one_div`) | 10.22.11–12 for complex `z` (`hasSum_harmonic_half_pow_besselJ`, `hasSum_harmonic_besselJ_odd_complex`) at `z = ix`, `Section43Log` |
| 10.43.5 | **`dlmf_10_43_5`** (`HasSum`; integrability and closed form in `integral_Ioi_besselK_zero_div`) | 10.43.19 as `s → 0+`; pole = `tendsto_mellinYPole` + `(1 − cos ½πs)/s² → ⅛π²` |
| 10.43.6 | **`dlmf_10_43_6`** (`x ≥ 0`) | induction on `n` for the derivative of the right side |
| 10.43.7–10.43.10 | **`dlmf_10_43_7`**–**`dlmf_10_43_10`** (complex `ν`, with integrability) | 10.43.3 and limits at `0`, `∞` (`tendsto_cpow_mul_besselK_zero`, `tendsto_cpow_succ_mul_besselK_zero`, `tendsto_besselK_scaled_atTop`) |

Bickley functions (`Section43Bickley`, `x > 0`):

| DLMF | Lean | Notes |
|---|---|---|
| 10.43.11 | **`dlmf_10_43_11`** (`ℜα > 0`), `bickleyKi_unique` ("analytic continuation elsewhere"), `differentiable_bickleyKi` | Fubini |
| 10.43.12 | `bickleyKi`, `dlmf_10_43_12` | the definition here; all `α ∈ ℂ` |
| 10.43.13–10.43.15 | **`dlmf_10_43_13`**–**`dlmf_10_43_15`** | `dKi_α/dx = −Ki_{α−1}` (`hasDerivAt_bickleyKi`) |
| 10.43.16 | **`dlmf_10_43_16`** (`ℜα > 0`), **`dlmf_10_43_16_continuation`** (`α ≠ 0, −2, …`) | 5.12.7; erratum (imprecision): `tendsto_bickleyKi_zero`, `tendsto_norm_bickleyKi_atTop` |
| 10.43.17 | **`dlmf_10_43_17`** (all `α`) | `d(sinh t (cosh t)^{−α}e^{−x cosh t})` |

Integrals over `(0, ∞)` (§10.43(iv)):

| Eq. | Lean | Notes |
| --- | --- | --- |
| 10.43.18, 10.43.19 | **`dlmf_10_43_18`**, **`dlmf_10_43_19`** (with integrability) | `integral_besselK_mellin`, reflection; `Section43Gauss` |
| 10.43.20, 10.43.21 | **`dlmf_10_43_20`**, **`dlmf_10_43_21`** (complex `a`, `\|ℑa\| < 1`, with integrability) | 10.43.26 at `μ = 0`, `ν = ∓½`, `λ = −½`; 15.4.5 = `mul_hyp2F1Reg_one_one`; `Section43KJ` |
| 10.43.22 | **`dlmf_10_43_22`** (`−1 < a < 1`), **`dlmf_10_43_22_legendre`** (`ℜa > 0`, `a ∉ (0, 1]`, principal values), **`dlmf_10_43_22_legendre_split`** (`ℜa > −1`, `a ∉ (−1, 1]`) | the split form reads `(a²−1)^e` as `(a−1)^e(a+1)^e`, which is needed for `a` on the negative imaginary axis; `Section43Legendre` |
| 10.43.23–10.43.25 | **`dlmf_10_43_23`** (all `b`), **`dlmf_10_43_24`**, **`dlmf_10_43_25`** | 10.22.51–52 at `ib`; 10.27.4; branches `ℜp > 0`, `ℜ(b/p) > 0` as for 10.22.52 |
| 10.43.26, 10.43.27 | **`dlmf_10_43_26`**, **`dlmf_10_43_27`** (complex `a`, `b ≠ 0`, with integrability) | termwise for `a > \|b\|`, then continuation in `a`; `norm_besselK_le_exp` |
| 10.43.28, 10.43.29 | **`dlmf_10_43_28`**, **`dlmf_10_43_29`** (`a, b > 0`), `…_complex` | `integral_gauss_JJ_complex` (10.22.67 for complex `a`, `b`); limit of `(I_{−s}² − I_s²)/sin sπ` |

Kontorovich–Lebedev transform (§10.43(v)):

| Eq. | Lean | Notes |
| --- | --- | --- |
| 10.43.30 | `klTransform`, `dlmf_10_43_30` | definition |
| 10.43.31 | **`dlmf_10_43_31_a`**, **`dlmf_10_43_31_b`** (value `½(g(x+) + g(x−))`; `…_continuousAt`), from **`kontorovich_lebedev`** (`∫\|g\|x^{−1}(1+x)^{1/2}dx < ∞`, bounded variation near `x`); the integral is `lim ∫₀^Y` | Christoffel–Darboux in the order (`kl_christoffel`) + Cauchy: `klS_eq`; uniform bound `exists_norm_klK_le`; `exists_klS_asymp` (Dirichlet kernel in `ln(ξ/x)`, error `O(1/ln Y)`); 1.14.3 |
| 10.43.32 | hypotheses of `dlmf_10_43_31_b`, absolutely convergent | erratum (imprecision): **`dlmf_10_43_32_conditional_false`** |

§10.43(vi) is references only.

### §10.44 Sums (`Azurite/Texts/DLMF/Chapter10/Section44*.lean`) — DONE 2026-12-25 (gate252)

Source: dlmf.nist.gov/10.44 (V1.2.9), fetched 2026-12-25. `𝒵_ν` is `modBesselZ A B ν`. Method: §10.23 at `±iz` on the logarithmic surface (`exists_modZL_eq_cylL`), the sign chosen so that `±iz` stays on the principal branch.

| Eq. | Lean | Notes |
| --- | --- | --- |
| 10.44.1 | **`dlmf_10_44_1_upper`**, **`dlmf_10_44_1_lower`** (`ℜλ > 0`, principal `𝒵_ν(λz)`), **`dlmf_10_44_1_I`** (`𝒵 = I`, all `λ ≠ 0`) | erratum (imprecision) as for 10.23.1: `dlmf_10_44_1_neg_one` |
| 10.44.2 | **`dlmf_10_44_2_I`**, **`dlmf_10_44_2_J`** (all `ν`, `z`) | 10.23.1 at `λ = i` |
| 10.44.3 | **`dlmf_10_44_3_add`**, **`dlmf_10_44_3_sub`** (principal `𝒵_ν(u ± v)`), `dlmf_10_44_3_of_re_pos`, **`dlmf_10_44_3_I`** (`𝒵 = I`, `ν ∈ ℤ`, all `u, v`) | Graf at `α = 0` |
| Graf, Gegenbauer (cited from Watson) | **`mod_graf`**, `mod_graf_I`, **`mod_gegenbauer`**, `mod_gegenbauer_I` | analogues of 10.23.7, 10.23.8; `Section44Add` |
| 10.44.4 | **`dlmf_10_44_4`** | `plane_zero` at `iz` |
| 10.44.5, 10.44.6 | **`dlmf_10_44_5`**, **`dlmf_10_44_6`** (`z ≠ 0`, with summability) | 10.23.17 at `±iz` |

§10.44(iv) is references only.

### §10.45 Functions of Imaginary Order (`Azurite/Texts/DLMF/Chapter10/Section45.lean`) — DONE 2026-12-25 (gate253)

Source: dlmf.nist.gov/10.45 (V1.2.9), fetched 2026-12-25. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.45.1 | **`dlmf_10_45_1`** (`Ĩ_ν`, `K̃_ν`), `dlmf_10_45_1_complex` (`𝒵_{iν}`, complex `ν`, `z`) | |
| 10.45.2 | `besselIt`, `besselKt` (definitions), `besselKt_eq` (`K_{iν}(x)` is real) | |
| 10.45.3 | **`dlmf_10_45_3`** | conjugation 10.34.7 |
| 10.45.4 | **`dlmf_10_45_4`**, `besselIt_besselKt_linearIndependent` | real part of 10.28.2 |
| 10.45.5 | **`dlmf_10_45_5`** | 10.40.1–2 with one term |
| 10.45.6 | **`dlmf_10_45_6`** (`ν ≠ 0`), `dlmf_10_45_6_zero` (`I_0 = 1 + O(x²)`) | `besselI_imag_small` |
| 10.45.7, 10.45.8 | **`dlmf_10_45_7`**, **`dlmf_10_45_8`** | `K̃_ν = −(π/sinh πν)ℑI_{iν}` (`besselKt_eq_im`); 10.31.2 |
| Numerically satisfactory pairs | `sinh_mul_besselKt_small` (`π^{−1}sinh(πν)K̃_ν` has the amplitude of `Ĩ_ν`, phase shifted by `½π`); large `x`: `dlmf_10_45_5` | the term itself is qualitative |
| Figures 10.26.7–10.26.10 | `besselIt_besselKt_zeros` (zeros accumulate at `0`, `ν ≠ 0`), `besselKt_pos`, `besselKt_antitoneOn` (`x ≥ \|ν\|`), `besselKt_atTop` | `x w w′` is nondecreasing for `x ≥ \|ν\|` |
| Uniform expansions, zeros (Dunster 1990a) | reference only | |

### §10.46 Generalized and Incomplete Bessel Functions; Mittag-Leffler Function (`Azurite/Texts/DLMF/Chapter10/Section46.lean`, `Section46Laplace.lean`) — DONE 2026-12-25 (gate254)

Source: dlmf.nist.gov/10.46 (V1.2.9), fetched 2026-12-25. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.46.1 | `wrightPhi` (definition), **`dlmf_10_46_1`** (convergence for all `β`, `z`), `wrightPhi_entire` | `ρ > −1`; for `ρ < 0` by reflection and `Γ(p)Γ(q) ≤ Γ(p+q)` (`Gamma_mul_Gamma_le`) |
| 10.46.2 | **`dlmf_10_46_2`**, `besselJ_eq_wrightPhi` | |
| 10.46.3 | `mittagLefflerE` (definition), **`dlmf_10_46_3`**, `mittagLefflerE_entire`; `mittagLefflerE_one_one`, `_two_one`, `_half_one` (`e^z`, `cosh`, `w(z)`) | 5.6.7 |
| Laplace transform of `φ` (no formula on the page) | **`laplace_wrightPhi`** (`ρ > 0`: `s^{−1}E_{ρ,β}(z/s)`, `ℜs > 0`), **`laplace_wrightPhi_neg`** (`−1 < ρ < 0`: `φ(ρ, β; −t)` has transform `E_{−ρ,β−ρ}(−s)`, all `s`) | termwise; Hankel’s loop 5.9.2 |
| Asymptotics (Wright, Wong–Zhao, Paris), incomplete Bessel functions (Cicchetti–Faraone) | reference only | |

### §10.47 Spherical Bessel Functions: Definitions and Basic Properties (`Azurite/Texts/DLMF/Chapter10/Section47.lean`) — DONE 2026-12-25 (gate255)

Source: dlmf.nist.gov/10.47 (V1.2.9), fetched 2026-12-25. No errata. Convention: `√(½π/z)` is read as `√(½π)z^{−1/2}`
(`sphPre`), principal `z^{−1/2}`. This is the principal `(½π/z)^{1/2}` off the cut (`sphPre_eq`); on the cut the latter
has the opposite sign (`half_pi_div_cpow_neg`) and the functions would not be one-valued there.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.47.1, 10.47.2 | **`dlmf_10_47_1`**, **`dlmf_10_47_2`** (all standard solutions, every `z ≠ 0`), `isSphBesselSol_sph`, `isModSphBesselSol_sph` | `sphW m z = ½√π(½z)^m E_{m+½}(z)`, `m = n, −n−1` |
| Singularities | **`dlmf_10_47_1_singularities`**, **`dlmf_10_47_2_singularities`** | indices `n`, `−n−1`; rank 1 at `∞` |
| 10.47.3–10.47.9 | `sphJ`, `sphY`, `sphH1`, `sphH2`, `sphI1`, `sphI2`, `sphK`; **`dlmf_10_47_3`**–**`dlmf_10_47_9`** (both forms) | `𝗃_n(0)`, `𝗂⁽¹⁾_n(0)` are the limits `δ_{n0}` |
| Entire functions | **`dlmf_10_47_entire`** (all seven), `sphJ_entire`, `sphI1_entire` | |
| (iii) Numerically satisfactory pairs | `sphJ_sphI1_at_zero`, `sphY_sphK_at_zero`, `sphK_at_infty`, `sphH1_at_infty`, `sphH2_at_infty` (`z → ∞` in any manner), `sphI1_at_infty` (`ℜz → +∞`), `sph_linearIndependent` | the term itself is qualitative; Table 10.2.1 as in §10.2 |
| 10.47.10–10.47.13 | **`dlmf_10_47_10`**–**`dlmf_10_47_13`** | `z ≠ 0` (10.47.12: every `z`) |
| 10.47.14–10.47.17 | **`dlmf_10_47_14`**–**`dlmf_10_47_17`** | `z ≠ 0` (10.47.14, 10.47.16: every `z`) |

Unblocked by this section, all DONE 2026-12-25: 8.7.5, 6.10.4–6.10.8, 7.6.8–7.6.11.

### §10.48 Graphs (`Azurite/Texts/DLMF/Chapter10/Section48.lean`) — DONE 2026-12-25 (gate257)

Source: dlmf.nist.gov/10.48 (V1.2.9), fetched 2026-12-25. Seven figures, no equations; formalized is what they display (`x > 0`), for
every `n` except where noted. No errata beyond DLMF's own (axis labels of Figure 10.48.5).

| Item | Lean | Notes |
| --- | --- | --- |
| Figures 10.48.1, 10.48.2 (`𝗃_n`, `𝗒_n`) | `dlmf_figure_10_48_1_zero`, `sphJr_pos_of_lt`, `sphYr_neg_of_lt`, **`sphJr_sphYr_zeros`**, **`sph_zeros_interlace`**, `tendsto_sphYr_zero`, `tendsto_sph_atTop` | zeros `j_{n+½,m}`, `y_{n+½,m}` of §10.21 |
| Successive extrema decrease | **`sph_extrema_lt`** (`𝗃_n`: all; `𝗒_n`: for `x² > n(n+1)`), `deriv_sphJ_pos` | Sonin's function (`sonin_lt`). Not proved: that the extrema of `𝗒_n` all lie beyond `√(n(n+1))` |
| Figure 10.48.3 (`√(𝗃_n² + 𝗒_n²)`) | `sphM_envelope`, **`sphM_strictAntiOn`**, `sphM_limits` | from `M_ν` decreasing (§10.21) |
| Figure 10.48.4 (`√(𝗃_5′² + 𝗒_5′²)`) | `sphN_envelope` (every `n`), **`sphN_five_sq`** (closed form), **`sphN_five`** (decreasing, limits) | monotonicity for `n = 5` only; numerically true for `n ≤ 12` |
| Figures 10.48.5–10.48.7 (`𝗂⁽¹⁾_n`, `𝗄_n`) | `dlmf_figure_10_48_5_zero`, `sphI1r_strictMonoOn`, `sphKr_strictAntiOn`, `sphI1r_sphKr_limits`, `sphI1r_sphKr_lt_order` | §10.26 |
| Figures 10.48.5–10.48.7 (`𝗂⁽²⁾_n`) | **`sphI2r_even`** (one minimum), **`sphI2r_odd`** (increasing from `−∞`, one zero), `tendsto_sphI2r_sub` | `𝗂⁽²⁾_n = 𝗂⁽¹⁾_n + (−1)ⁿ(2/π)𝗄_n` |

### §10.49 Explicit Formulas (`Azurite/Texts/DLMF/Chapter10/Section49.lean`) — COMPLETE 2026-12-25 (gate258)

Source: dlmf.nist.gov/10.49 (V1.2.9), fetched 2026-12-25. No errata. Every formula is proved for all `z ≠ 0`.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.49.1 | **`dlmf_10_49_1`**, `hankelA_order_rec` (`a_{k+1}(ν+1) = a_{k+1}(ν−1) + 2νa_k(ν)`), `sphT_rec` | `sphT n x = ∑_{k≤n} a_k(n+½)xᵏ` |
| 10.49.2, 10.49.4 | **`dlmf_10_49_2_4`** | second sum empty for `n = 0` |
| 10.49.3, 10.49.5 | **`dlmf_10_49_3`**, **`dlmf_10_49_5`** | |
| 10.49.6, 10.49.7 | **`dlmf_10_49_6`**, **`dlmf_10_49_7`** | induction with the recurrence relation (DLMF: 10.17 terminates) |
| 10.49.8–10.49.13 | **`dlmf_10_49_8`**–**`dlmf_10_49_13`** | §10.47 connection formulas |
| Bessel polynomials | `besselPoly`, `besselPoly_monic`, `sphK_eq_besselPoly`, `sphT_eq_besselYGen` (18.34.1 with `a = 2`) | |
| 10.49.14–10.49.16 | **`dlmf_10_49_14`**, **`dlmf_10_49_15`**, **`dlmf_10_49_16`** | `rayleigh_of` from `f_n′ = (n/z)f_n ± f_{n+1}` |
| 10.49.17 | `sphS` (definition) | |
| 10.49.18, 10.49.20 | **`dlmf_10_49_18`**, **`dlmf_10_49_20`**, `sphT_mul_neg` | product of the finite expansions, `hankelConv_closed` (10.18.17) |
| 10.49.19 | **`dlmf_10_49_19`** | |

### §10.50 Wronskians and Cross-Products (`Azurite/Texts/DLMF/Chapter10/Section50.lean`) — COMPLETE 2026-12-28 (gate310)

Source: dlmf.nist.gov/10.50 (V1.2.9), fetched 2026-12-28. No errata. Every formula is proved for all `z ≠ 0`.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.50.1, 10.50.2 | **`dlmf_10_50_1`**, **`dlmf_10_50_2`** | from the cross-products (DLMF: constants from limiting forms) |
| 10.50.3 | **`dlmf_10_50_3`** | induction with the recurrence relation |
| 10.50.4 | **`dlmf_10_50_4`** | from 10.49.2–10.49.5; second sum empty for `n = 0` |
| Results for `𝗂⁽¹⁾_n`, `𝗂⁽²⁾_n` (not printed) | `dlmf_10_50_3_modified`, `dlmf_10_50_4_modified_even`, `dlmf_10_50_4_modified_odd` | by 10.47.12 |

### §10.51 Recurrence Relations and Derivatives (`Azurite/Texts/DLMF/Chapter10/Section51.lean`) — COMPLETE 2026-12-28 (gate311)

Source: dlmf.nist.gov/10.51 (V1.2.9), fetched 2026-12-28. No errata. Every formula is proved for all `z ≠ 0`.

| Item | Lean | Notes |
| --- | --- | --- |
| Common form | `IsSphRec ε f`, `isSphRec_unmodified` (`ε = −1`), `isSphRec_modified` (`ε = 1`) | reusable for any family with these relations |
| 10.51.1–10.51.3 | **`dlmf_10_51_1`**, **`dlmf_10_51_2`**, **`dlmf_10_51_3`** | `f ∈ [𝗃, 𝗒, 𝗁⁽¹⁾, 𝗁⁽²⁾]` |
| 10.51.4–10.51.6 | **`dlmf_10_51_4`**, **`dlmf_10_51_5`**, **`dlmf_10_51_6`** | `g ∈ [𝗂⁽¹⁾, 𝗂⁽²⁾, (−1)ⁿ𝗄_n]` |

### §10.52 Limiting Forms (`Azurite/Texts/DLMF/Chapter10/Section52.lean`) — COMPLETE 2026-12-28 (gate312)

Source: dlmf.nist.gov/10.52 (V1.2.9), fetched 2026-12-28. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.52.1, 10.52.2 | **`dlmf_10_52_1`**, **`dlmf_10_52_2`** | `z → 0` from every direction; `cGamma_nat_add_half` |
| 10.52.3 | **`dlmf_10_52_3`**, `dlmf_10_52_3_bound` | any phase; one constant for all `\|z\| ≥ 1` |
| 10.52.4, 10.52.6 | **`dlmf_10_52_4`**, **`dlmf_10_52_6`** | `z → ∞` in any manner |
| 10.52.5 | **`dlmf_10_52_5`**, `dlmf_10_52_5_re` | sector; also as `ℜz → +∞` |

### §10.53 Power Series (`Azurite/Texts/DLMF/Chapter10/Section53.lean`) — COMPLETE 2026-12-28 (gate312)

Source: dlmf.nist.gov/10.53 (V1.2.9), fetched 2026-12-28. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.53.1, 10.53.3 | **`dlmf_10_53_1`**, **`dlmf_10_53_3`** | with convergence, every `z` |
| 10.53.2, 10.53.4 | **`dlmf_10_53_2`**, **`dlmf_10_53_4`** | infinite sums with `k = n + 1 + j` |

### §10.54 Integral Representations (`Azurite/Texts/DLMF/Chapter10/Section54.lean`, `Section54Legendre.lean`) — COMPLETE 2026-12-28 (gate313)

Source: dlmf.nist.gov/10.54 (V1.2.9), fetched 2026-12-28. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.54.1, 10.54.2 | **`dlmf_10_54_1`**, **`dlmf_10_54_2`** | every `z`; from 10.9.4, and from the primitive `legendreS` of `e^{wt}P_n(t)` |
| 10.54.3 | **`dlmf_10_54_3`** | `ℜz > 0`, with absolute convergence |
| 10.54.4 | **`dlmf_10_54_4`**, `integrableOn_legendreQ_ray` | `loopI`: from `i∞` around the circle `\|t\| = R`, any `R > 1`, and back |
| 10.54.5 | **`dlmf_10_54_5`**, `loopI_log` | loops of any radius `δ < 2` around `±1`; `Q_n` principal at the start and continued along the loop (`legendreQOne`, `legendreQNegOne`, `continuous_legendreQ_loops`) |
| `Q_n` (14.3.7, §14.21(i); `μ = 0`, `ν = n`) | `legendreQ`, `legendreQ_eq_hypRegSeries`, `legendreQ_eq_assocLegendreQ`, `differentiableAt_legendreQ` | closed form with the logarithm; to be reused in Ch. 14 |
| "Additional integral representations" (from §§10.9, 10.32) | — | only a pointer, no formulas |

### §10.55 Continued Fractions — nothing to formalize

Only a reference to Cuyt et al. (2008), without formulas (V1.2.9, fetched 2026-12-28).

### §10.56 Generating Functions (`Azurite/Texts/DLMF/Chapter10/Section56.lean`) — COMPLETE 2026-12-28 (gate314)

Source: dlmf.nist.gov/10.56 (V1.2.9), fetched 2026-12-28. Errata: imprecision (branch of the square root in 10.56.2, .4, .5).

| Item | Lean | Notes |
| --- | --- | --- |
| 10.56.1, 10.56.3 | **`dlmf_10_56_1`**, **`dlmf_10_56_3`** | principal value; true for either root |
| 10.56.2, 10.56.4, 10.56.5 | **`dlmf_10_56_2`**, **`dlmf_10_56_4`**, **`dlmf_10_56_5`** | root `sphRoot c z t = z(1 + 2ct/z)^{1/2}` |
| — as printed, principal value | `dlmf_10_56_2_sqrt`, `_4_sqrt`, `_5_sqrt` (`\|ph z\| ≤ ¼π`); `dlmf_10_56_2_false`, `_4_false`, `_5_false` | |
| Method | `hasSum_sphGen`, `iteratedDeriv_comp_sphRoot` | Taylor series at `t = 0` from 10.51.2, one proof for all five |

### §10.57 Uniform Asymptotic Expansions for Large Order (`Azurite/Texts/DLMF/Chapter10/Section57.lean`) — COMPLETE 2026-12-28 (gate315)

Source: dlmf.nist.gov/10.57 (V1.2.9), fetched 2026-12-28. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| Expansions of `𝗃_n`, `𝗒_n`, `𝗁⁽¹⁾_n`, `𝗁⁽²⁾_n` at `(n + ½)z` (prose) | `sphJ_uniform`, `sphY_uniform`, `sphH1_uniform`, `sphH2_uniform` | 10.20.4–10.20.6, `\|ph z\| ≤ π − δ`; `sphPre_order` |
| — of `𝗂⁽¹⁾_n`, `𝗄_n`, `𝗂⁽²⁾_n` (prose) | `sphI1_uniform`, `sphK_uniform`, `sphI2_uniform` | 10.41.3, 10.41.4, 10.47.11, `\|ph z\| ≤ ½π − δ` |
| 10.57.1 | **`dlmf_10_57_1`**, `dlmf_10_57_1_others` (the other six functions) | `z ∉ (−∞, 0]` |
| Expansion of `𝗃_n′` | `sphJ_deriv_uniform` | 10.57.1 with 10.20.7 and 10.20.4; the other derivatives in the same way (not written out) |

### §10.58 Zeros (`Azurite/Texts/DLMF/Chapter10/Section58.lean`) — COMPLETE 2026-12-28 (gate316)

Source: dlmf.nist.gov/10.58 (V1.2.9), fetched 2026-12-28. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| `a_{n,m}`, `b_{n,m}`, `a′_{n,m}`, `b′_{n,m}` (`a′_{0,1} = 0`) | `sphAZero`, `sphBZero`, `sphADZero`, `sphBDZero`; **`dlmf_10_58_zeros`**, **`dlmf_10_58_zeros_deriv`** | `nthPosZero` (least zero after the previous one), `nthPosZero_spec` |
| 10.58.1 | **`dlmf_10_58_1`** | |
| 10.58.2 | **`dlmf_10_58_2`** | |
| Properties from §10.21 (pointer) | `sphAZero_interlace` | the other results of §10.21 apply through 10.58.1 |
| Zeros of the derivatives | `sphADZero_zero` (`n = 0`: `a′_{0,m+1} = a_{1,m}`, `b′_{0,m} = b_{1,m}`) | asymptotic expansions: pointer to Olver (1960), not formalized |

### §10.59 Integrals (`Azurite/Texts/DLMF/Chapter10/Section59.lean`) — COMPLETE 2026-12-28 (gate318)

Source: dlmf.nist.gov/10.59 (V1.2.9), fetched 2026-12-28. Errata: imprecision (principal value for `b = ±1`).

| Item | Lean | Notes |
| --- | --- | --- |
| 10.59.1, `b ≠ ±1` | **`dlmf_10_59_1`** | improper integral, independent limits; right side `sphFourier n b` |
| 10.59.1, every `b` | **`dlmf_10_59_1_pv`** | principal value; from 10.54.2 and the inversion formula 1.14.3 for `P_n` on `[−1, 1]` |
| 10.59.1, `b = ±1` | `dlmf_10_59_1_diverges` | the integral over `(0, ∞)` diverges |
| Remaining prose | — | pointers (§1.17(ii), §§10.22, 10.43, papers). the integral representation of the Dirac delta is 1.17.14, `dlmf_1_17_14` |

### §10.60 Sums (`Azurite/Texts/DLMF/Chapter10/Section60.lean`, `Section60Dup.lean`, `Section60J0.lean`) — COMPLETE 2026-12-28 (gate322)

Source: dlmf.nist.gov/10.60 (V1.2.9), fetched 2026-12-28. No errata; all fourteen formulas also checked with mpmath.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.60.1, 10.60.3 | **`dlmf_10_60_1`**, **`dlmf_10_60_3`** | `\|ve^{±iα}\| < \|u\|`, `w = grafW u v α`; 10.23.8 with `ν = ½`, `gegC_half`; no phase condition (`grafW_neg`) |
| 10.60.2 | **`dlmf_10_60_2`**, `hasSum_sphJ_add` | all `u`, `v`, `α`, either root `w` |
| 10.60.4–10.60.6 | **`dlmf_10_60_4`**, **`dlmf_10_60_5`**, **`dlmf_10_60_6`** | `z ≠ 0`; own proof: induction on `n`, both sides satisfy `(zS_n′)′ = z(4S_n + (2n+1)(2n+2)S_{n+1})` |
| 10.60.7–10.60.9 | **`dlmf_10_60_7`**, **`dlmf_10_60_8`**, **`dlmf_10_60_9`** | from 10.23.9 |
| 10.60.10 | **`dlmf_10_60_10`** | `mean_legendre`: mean of `P_n(sin α cos φ)` = `P_n(0)P_n(cos α)` |
| 10.60.11 | **`dlmf_10_60_11`** | telescoping derivative of `z∑𝗃_n²` |
| 10.60.12, 10.60.13 | **`dlmf_10_60_12`**, **`dlmf_10_60_13`** | 10.60.2 at `u = v = z` |
| 10.60.14 | **`dlmf_10_60_14`** | `∂²/∂u∂v` of 10.60.2 |
| §10.60(iv) | — | references only |

### §10.61 Kelvin Functions: Definitions and Basic Properties (`Azurite/Texts/DLMF/Chapter10/Section61.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.61, fetched 2026-12-30. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| definitions | `kelvinBer`, `kelvinBei`, `kelvinKer`, `kelvinKei`; `kelvinJ`, `kelvinK` (`ber + i bei`, `ker + i kei`) | real `ν`, `x`; principal powers |
| 10.61.1 | **`dlmf_10_61_1`** | `x ≥ 0`, all four forms (log surface: `kelvin_L`) |
| 10.61.2 | **`dlmf_10_61_2`** | `x > 0` |
| 10.61.3 | **`dlmf_10_61_3`** | `x > 0`; `KelvinJet`, `kelvinJet_of_modBessel` |
| 10.61.4 | **`dlmf_10_61_4`** | `x > 0`, all eight functions; `KelvinJet.ode4` |
| 10.61.5 | **`dlmf_10_61_5`** | every real `x` |
| 10.61.6, 10.61.7 | **`dlmf_10_61_6`**, **`dlmf_10_61_7`** | from 10.27.2, 10.27.3 (`kelvinJ_neg`, `kelvinK_neg`) |
| 10.61.8 | **`dlmf_10_61_8`** | `ber`, `bei` for every real `x`; `ker`, `kei` for `x > 0` |
| 10.61.9–10.61.12 | **`dlmf_10_61_9`** … **`dlmf_10_61_12`** | from 10.39.1, 10.39.2 (DLMF: terminating forms of 10.67.1–4) |

### §10.62 Graphs (`Azurite/Texts/DLMF/Chapter10/Section62.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.62 (V1.2.9), fetched 2026-12-30. Four figures (order `0`), no equations; formalized is what they display.

| Item | Lean | Notes |
| --- | --- | --- |
| moduli (10.68.1, 10.68.2) | `kelvinM`, `kelvinN`; `kelvin_envelope` | real order |
| Figure 10.62.1 (`ber`, `bei`, derivatives) | **`dlmf_figure_10_62_1_zero`**, `kelvin_first_arc`, **`kelvin_ber_bei_interlace`**, **`kelvin_ber_bei_zeros`** | `x(ber bei′ − bei ber′)` has derivative `xM²` |
| Figure 10.62.2 (`ker`, `kei`, derivatives) | **`dlmf_figure_10_62_2_zero`**, **`dlmf_figure_10_62_2_deriv_zero`**, **`kelvin_ker_kei_interlace`**, **`kelvin_ker_kei_zeros`** | the last two for every real `ν` |
| Figure 10.62.3 (`e^{−x/√2}M`) | **`kelvinM_strictMonoOn`**, `kelvinM_scaled_le` (`≤ 1`), `tendsto_kelvin_scaled` (`→ 0`) | Not proved: that `e^{−x/√2}M(x)` is decreasing (numerically true) |
| Figure 10.62.4 (`e^{x/√2}N`) | **`kelvinN_scaled_strictAntiOn`**, `kelvinN_strictAntiOn`, `tendsto_kelvin_scaled` | every real `ν`; `N_ν² = ½∫e^{−xs/2}K_ν(x/s)ds/s` (`kelvinN_sq`) and `e^yK_ν(y)` decreasing |

### §10.63 Recurrence Relations and Derivatives (`Azurite/Texts/DLMF/Chapter10/Section63.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.63 (V1.2.9), fetched 2026-12-30. No errata (DLMF's own entry for §10.63(ii) concerns only the notation for conjugates).

| Item | Lean | Notes |
| --- | --- | --- |
| 10.63.1 | `kelvinPairs` | the four ordered pairs |
| 10.63.2 | **`dlmf_10_63_2`** | `x > 0`; from `kelvinJ_rec`, `kelvinK_rec` (`W_{ν−1} + W_{ν+1} = −(ν√2/x)(1+i)W_ν`, `W_ν′ = ((1−i)/√2)W_{ν+1} + (ν/x)W_ν`) |
| 10.63.3, 10.63.4 | **`dlmf_10_63_3`** (`x ≥ 0`), **`dlmf_10_63_4`** (`x > 0`) | |
| 10.63.5 | `kelvinCrossP`, `kelvinCrossQ`, `kelvinCrossR`, `kelvinCrossS` | for any pair `f, g` |
| 10.63.6, 10.63.7 | **`dlmf_10_63_6`** (`x > 0`), **`dlmf_10_63_7`** | all four pairs (DLMF: `ber, bei` and `ker, kei`) |

### §10.64 Integral Representations (`Azurite/Texts/DLMF/Chapter10/Section64.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.64 (V1.2.9), fetched 2026-12-30. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.64.1, 10.64.2 | **`dlmf_10_64_1`**, **`dlmf_10_64_2`** | every integer `n`, real `x`; 10.9.2 at `z = x(1 − i)` |
| real order (mentioned, not stated by DLMF) | `kelvin_schlafli` | `x > 0`; 10.9.6 at `z = x(1 − i)`; also checked with mpmath |
| `ν`-derivatives | — | references only |

### §10.65 Power Series (`Azurite/Texts/DLMF/Chapter10/Section65.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.65 (V1.2.9), fetched 2026-12-30. No errata. `ψ` on the reals is `psiR`.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.65.1 | **`dlmf_10_65_1`** | `x ≥ 0`, real `ν` (also negative integers); `kelvinJ_eq_pseries`, `kelvinJ_series` |
| 10.65.2 | **`dlmf_10_65_2`** | every real `x` |
| 10.65.3, 10.65.4 | **`dlmf_10_65_3`**, **`dlmf_10_65_4`** | `x > 0`; from 10.31.1 (`kelvinK_nat_series`) |
| 10.65.5 | **`dlmf_10_65_5`** | `x > 0`; `tsum_cos_half_pi` |
| 10.65.6 | **`dlmf_10_65_6`** | `x ≥ 0`, real `ν`; own proof: `altConv_rec`, `altConv_even`, then `pseries_mul_conj` |
| 10.65.7–10.65.9 | **`dlmf_10_65_7`**, **`dlmf_10_65_8`**, **`dlmf_10_65_9`** | `x > 0`, real `ν`; from 10.65.6, `p′ = 2r` and 10.63.6 |
| §10.65(iv) | — | references only |

### §10.66 Expansions in Series of Bessel Functions (`Azurite/Texts/DLMF/Chapter10/Section66.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.66 (V1.2.9), fetched 2026-12-30. No errata. Convergence is part of the statements (`HasSum`).

| Item | Lean | Notes |
| --- | --- | --- |
| 10.66.1 | **`dlmf_10_66_1`** | `x ≥ 0`, real `ν`; 10.23.1 at `λ = e^{3πi/4}`, 10.44.1 at `λ = e^{πi/4}` |
| 10.66.2 | **`dlmf_10_66_2`** | every integer `n`, real `x`; 10.23.2 with `u = −x`, `v = −ix` (`hasSum_kelvinJ_int`) |

### §10.67 Asymptotic Expansions for Large Argument (`Azurite/Texts/DLMF/Chapter10/Section67.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.67 (V1.2.9), fetched 2026-12-30. No errata; the 40 coefficients of 10.67.9–16 are verified in the proof.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.67.1, 10.67.2, 10.67.5, 10.67.6 | **`dlmf_10_67_1`**, **`_2`**, **`_5`**, **`_6`** | real `ν`, every truncation `n`, remainder `O(x^{−n})`; from 10.40.2, 10.40.4 (`besselK_ray_expansion`, `kelvin_expansion`) |
| 10.67.3, 10.67.4, 10.67.7, 10.67.8 | **`dlmf_10_67_3`**, **`_4`**, **`_7`**, **`_8`** | the terms in `ker_ν`, `kei_ν` (and derivatives) exact, by 10.34.3 (`kelvinPhi_eq_ray`) |
| "can be neglected" | **`kelvin_small`** | these terms are `O(x^{−n})` relative to `e^{x/√2}/√(2πx)`, every `n` |
| 10.67.9–10.67.12 | **`dlmf_10_67_9`** … **`dlmf_10_67_12`** | the five printed terms, remainder `O(x^{−5})`; `conj_mul_expansion`, `kelvinS_conv` |
| 10.67.13–10.67.16 | **`dlmf_10_67_13`** … **`dlmf_10_67_16`** | the same polynomials at `−1/x` |

### §10.68 Modulus and Phase Functions (`Azurite/Texts/DLMF/Chapter10/Section68Phase.lean`, `Section68.lean`, `Section68Branch.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.68 (V1.2.9), fetched 2026-12-30. One imprecision (`docs/dlmf_errata.md`): `M_ν(x) > 0` and the continuity of
`θ_ν(x)` fail for some non-integer `ν < −1`. The coefficients of 10.68.16–21 are verified in the proofs.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.68.1–10.68.7 | **`dlmf_10_68_1`** … **`dlmf_10_68_7`** | `θ_ν`, `φ_ν` (`kelvinTheta`, `kelvinPhaseN`) are the continuous phases on `[x, ∞)` with the branch of 10.68.18, 10.68.21; uniqueness `phaseOf_eq` |
| `M_ν(x) > 0`, `N_ν(x) > 0` | `kelvinJ_ne_zero`, `kelvinJ_int_ne_zero`, `kelvinK_ne_zero` | `M`: `ν ≥ −1` or `ν` an integer; `N`: every real `ν` |
| continuity in `x` and `ν` | **`continuousOn_kelvinTheta₂`**, `continuousOn_kelvinTheta_Ici`, **`continuousOn_kelvinPhaseN₂`** | jointly in `(ν, x)`; `θ`: for `ν` such that `ber_ν + i bei_ν` has no positive zeros |
| 10.68.8–10.68.14 | **`dlmf_10_68_8`** … **`dlmf_10_68_14`** | every real `ν`, `x > 0`; `_11` assumes `M_ν(x) ≠ 0`; `_12`, `_14` assume that `ber_ν + i bei_ν` has no zeros on `[x, ∞)` |
| 10.68.15, and 10.68.8–14 for `ker`, `kei`, `N`, `φ` | **`dlmf_10_68_15`**, **`dlmf_10_68_8_9_ker`** … **`dlmf_10_68_14_ker`** | every real `ν`; `KelvinFamily`: one proof for both families |
| 10.68.16, 10.68.19 | **`dlmf_10_68_16`**, **`dlmf_10_68_19`** | remainder `O(x^{−4})` |
| 10.68.17, 10.68.18, 10.68.20, 10.68.21 | **`dlmf_10_68_17`**, **`_18`**, **`_20`**, **`_21`** | remainder `O(x^{−5})`; the `x^{−4}` terms of `θ`, `φ` are `0` |
| §10.68(iv), `φ_1(0) = −¾π` | **`dlmf_10_68_iv`** | DLMF: "numerical tabulations show"; proved, with `φ_ν(0+) = −¾νπ` (`ν ≥ 0`), `θ_ν(0+) = ¾νπ` (`ν > −1`) (`tendsto_kelvinPhaseN_zero`, `tendsto_kelvinTheta_zero`) |

### §10.69 Uniform Asymptotic Expansions for Large Order (`Azurite/Texts/DLMF/Chapter10/Section69.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.69 (V1.2.9), fetched 2026-12-30. One imprecision, in the closing remark (`docs/dlmf_errata.md`).

| Item | Lean | Notes |
| --- | --- | --- |
| 10.69.1 | `kelvinXi` | `ξ² = 1 + ix²`, `ℜξ ≥ 1`, `ℑξ ≥ 0` (`kelvinXi_facts`) |
| 10.69.2–10.69.5 | **`dlmf_10_69_2`** … **`dlmf_10_69_5`** | `ν → ∞`, every truncation, remainder `O(ν^{−N−1})` uniformly for `0 < x < ∞`, principal values; 10.41.3–10.41.6 at `z = xe^{πi/4}` (`kelvin_transfer`) |
| "the same kind of double asymptotic property" | **`dlmf_10_69_2_large`** … **`dlmf_10_69_5_large`** | `ν > 0` fixed, `x → ∞`, remainder `O(x^{−ℓ})`; 10.41.12, 10.41.13 and their derivative versions |
| "exponentially-small contributions" | **`kelvin_small_uniform`**, **`kelvinPhi_uniform`**, **`kelvin_not_small`** | relative size `e^{−2νℜη}`: at most `Ce^{−νx/5}` for `x ≥ 1`, at least `¼e^{ν/2}` for `x ≤ ½`. The gain in accuracy itself (beyond all orders, with optimal truncation) is not formalized; checked numerically |

### §10.70 Zeros (`Azurite/Texts/DLMF/Chapter10/Section70.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.70 (V1.2.9), fetched 2026-12-30. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.70.1 | `kelvinZeroF` | the four printed terms; the coefficients are verified by the reversion of 10.68.18, 10.68.21 (`kelvin_revert`). The next six terms (MacLeod 2002a) are a reference only |
| 10.70.2 | **`dlmf_10_70_2_ber`**, **`_bei`**, **`_ker`**, **`_kei`** | every real `ν`: all large zeros, in increasing order, for consecutive `m`, error `O(t^{−5})` |
| `ν = 0`: the `m`-th zero | **`dlmf_10_70_nu_zero`** | DLMF: "numerical tabulations indicate"; proved, from the monotonicity of `θ_0`, `φ_0` and `θ_0(0+) = φ_0(0+) = 0` |
| — (not in DLMF) | **`kelvin_zeros_ber`**, **`_bei`**, **`_ker`**, **`_kei`** | `ν ≥ 0`: the positive zeros in increasing order correspond to the integers `m > ¾ν + ½` (`ber_ν`, `ker_ν`), `m > ¾ν` (`bei_ν`, `kei_ν`) |

### §10.71 Integrals (`Azurite/Texts/DLMF/Chapter10/Section71.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.71 (V1.2.9), fetched 2026-12-30. No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.71.1–10.71.7 | **`dlmf_10_71_1`** … **`dlmf_10_71_7`** | real `ν`, `x > 0`, any pairs of 10.63.1 (`kelvinPairs`), equal or not; `∫ φ dx = Φ` is `HasDerivAt Φ φ`; DLMF's second forms are part of the statements |
| 10.71.8 | **`dlmf_10_71_8`** | `M_ν` and `N_ν` |
| §10.71(ii), (iii) | — | references only |

### §10.72 Mathematical Applications (`Azurite/Texts/DLMF/Chapter10/Section72.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.72 (V1.2.9), fetched 2026-12-30. A survey with one equation, 10.72.1 (= 2.8.1, `IsParamSolution`). No errata.

| Item | Lean | Notes |
| --- | --- | --- |
| §10.72(i), simple turning points | §2.8(iii): `dlmf_2_8_15_22`, `dlmf_2_8_16_23`; **`dlmf_10_72_i_airy`** | `Ai(u^{2/3}x)` as a function of order `1/3` |
| §10.72(i), multiple and fractional turning points | **`dlmf_10_72_model`**, **`dlmf_10_72_model_cyl`**, **`dlmf_10_72_i`**, `dlmf_10_72_wronskian`; **`exists_transition_variable`**, **`dlmf_10_72_i_transition`** | order `1/(λ+2)`, and `(1+4ρ)^{1/2}/(λ+2)` for a double pole of `g`; change of variables with `ξ^λξ′² = f`. The uniform approximations are not formalized (DLMF: references only) |
| §10.72(ii), simple poles | **`dlmf_10_72_ii`**; §2.8(iv): `dlmf_2_8_25`, `dlmf_2_8_26`, `dlmf_2_8_29_35`, `dlmf_2_8_30_36` | the uniform expansions, real variables |
| §10.72(iii), double pole and movable turning point | **`dlmf_10_72_iii`** | the model `f = (z − α)/z²`: order `(1 + 4ρ − 4u²α)^{1/2}`. The approximations are not formalized (references only) |

### §10.73 Physical Applications (`Azurite/Texts/DLMF/Chapter10/Section73.lean`) — COMPLETE 2026-12-30

Source: dlmf.nist.gov/10.73 (V1.2.9), fetched 2026-12-30. One imprecision (time dependence in 10.73.2, `docs/dlmf_errata.md`). The formulas for `∇²` in 10.73.1 and 10.73.4 are 1.5.15 and 1.5.17.

| Item | Lean | Notes |
| --- | --- | --- |
| 10.73.1, solutions `e^{±inφ}e^{±κz}J_n(κr)` | **`dlmf_10_73_1`** (Cartesian, on all of `ℝ³`), **`dlmf_10_73_1_cyl`** (`r > 0`, any `𝒞_μ`) | `J_n(κr)e^{±inφ} = (½κ(x ± iy))ⁿΦ_n(−¼κ²r²)` (`cylMode_polar`) |
| Helmholtz's equation, 10.73.2 | **`dlmf_10_73_helmholtz`**, **`dlmf_10_73_2`** | time dependence `e^{±ickt}` |
| 10.73.3 | **`dlmf_10_73_3`** (`J_n`, `I_n`, on the whole plane), **`dlmf_10_73_3_cyl`** (`r > 0`: `J, Y, I, K`) | `λω = κ²` |
| 10.73.4 | **`dlmf_10_73_4`** | `𝗃_ℓ, 𝗒_ℓ, 𝗁⁽¹⁾_ℓ, 𝗁⁽²⁾_ℓ` times any eigenfunction of the angular part; `Y_{ℓ,m}` itself waits for §14.30, except the multiples `sin^ℓθ e^{±iℓφ}` of `Y_{ℓ,±ℓ}` (`sectoral_angular`) |
| §10.73(iii) | **`dlmf_10_73_iii`** | `∇²E = im²E` for `E = ber(mr) + i bei(mr)`; DLMF only names the application |
| §10.73(iv), (v) | — | references only |

### §10.74 Methods of Computation (`Azurite/Texts/DLMF/Chapter10/Section74.lean`) — DONE 2026-12-30

Source: dlmf.nist.gov/10.74 (V1.2.9), fetched 2026-12-30. No numbered equations. Formalized: what an implementation needs and earlier sections do not have. Plan for the implementation: `docs/azfloat_plan.md`, "Planned: the functions of DLMF Chapter 10".

| Item | Lean | Notes |
| --- | --- | --- |
| (i) power series | **`besselJ_series_tail`**, **`besselI_series_tail`**, **`besselJr_series_tail`**, **`digammaSeries_tail`** | tails of 10.2.2, 10.25.2 and of the `ψ`-series in 10.8.1, 10.31.1 |
| (i) asymptotic expansions | §10.17(iii), §10.40(ii); **`besselIr_asymptotic`** | explicit bound for `I_ν(x)`; expansions for large order have only existential constants |
| (ii), (iii), (v) | — | no formal content beyond §§10.2–10.33 |
| (iv) "Olver's algorithm … in conjunction with (10.12.4)" | **`dlmf_10_74_iv_J`**, **`dlmf_10_74_iv_I`**, `besselJ_isRecessive`, `besselI_isRecessive` | Miller's algorithm (§3.6(iii)) for all complex `z ≠ 0`; for the orders `ν + n`, `ν > 0`, normalized by 10.23.15: **`dlmf_10_74_iv_J_nu`** (`Section74MillerNu.lean`) |
| (vi) zeros | §10.21, §10.68–10.70 | index from the phase, see the plan |
| (vii), (viii) | — | references only |

Chapter 10 is complete (user, 2026-12-30); §10.75 has only references to tables.

## Chapter 11: Struve and Related Functions

§11.1 is notation only.

### §11.2 Definitions (`Azurite/Texts/DLMF/Chapter11/Section2.lean`, `Section2Surface.lean`) — DONE 2026-12-31 (§11.2(iii) as `z → ∞` with §11.6, `Section2Inf.lean`)

| Item | Lean | Notes |
|---|---|---|
| 11.2.1 | `struveH` (`Chapter10/Section22Struve`), **`dlmf_11_2_1`** | absolute convergence for every `z`; `struveC_entire` |
| 11.2.2 | `struveL` (`Chapter10/Section43Struve`), **`dlmf_11_2_2`** (series), **`dlmf_11_2_2_struveH`** (`−ie^{−πiν/2}𝐇_ν(iz)`, principal values, `ph z ≤ ½π`), **`struveLL_eq_HL`** (every `ph z`) | |
| "`z^{−ν−1}𝐇_ν(z)` and `z^{−ν−1}𝐋_ν(z)` are entire functions of `z` and `ν`" | **`dlmf_11_2_i_entire`** (`struveHE`, `struveLE` differentiable on `ℂ²`) | `hasFDerivAt_tsum_of_isPreconnected`; `1/Γ` and its derivative bounded on balls (`exists_norm_inv_Gamma_le_ball`, Cauchy) |
| 11.2.3, 11.2.4 | **`dlmf_11_2_3`**, **`dlmf_11_2_4`** (`HasSum`) | `Γ(n + 3/2) = √π(2n+1)!!/2^{n+1}` |
| 11.2.5, 11.2.6 | `struveK`, `struveM` (principal values), `struveKL`, `struveML` (surface) | |
| 11.2.7, 11.2.8 | **`dlmf_11_2_7`** (`\|ph z\| < π`), **`isSurfaceStruve_all`** (every `ph z`) | `hasDerivAt_struveH_sub`, `hasDerivAt_struveH_pred` |
| 11.2.9, 11.2.10 | **`dlmf_11_2_9`**, **`isSurfaceStruve_all`** | |
| 11.2.11, 11.2.12 (general solution on `0 < x < ∞`) | **`dlmf_11_2_11`** (every twice differentiable solution on `(0, ∞)`, any `ν`) | constancy of `x(hY′ − h′Y)`, `x(Jh′ − J′h)` |
| 11.2.13–11.2.17 (general solutions) | **`dlmf_11_2_13`**, **`dlmf_11_2_16`** (iff, on the surface, any `ν`) | `surface_general` (1.13.9), Wronskians `wronskian_surface` |
| (iii) "numerically satisfactory", `z → 0`: 11.2.11, 11.2.13, 11.2.14, 11.2.16 | **`dlmf_11_2_iii_zero`** (`ℜν ≥ 0`, every sector) | `NumSatInhom`: for fixed `A`, `B`, `w₀ + Aw₁ + Bw₂` with derivatives keeps a fixed proportion of the size of its three terms |
| (iii) `z → ∞`: 11.2.12, 11.2.15, 11.2.17 (`Section2Inf.lean`, with §11.6) | **`dlmf_11_2_iii_inf_real`**, **`dlmf_11_2_iii_inf`** (`\|ph z\| ≤ π − δ`, `≤ ½π − δ`), **`dlmf_11_2_iii_inf_closed`** (closed sectors, `ℜν ≥ ½`), **`dlmf_11_2_iii_inf_fails`** (closed sectors, `0 ≤ ℜν < ½`: false, errata) | `NumSatInhomJ`: value and two derivatives, since for `ℜν = ½` the pair (value, first derivative) can vanish; triples tend to `(1,0,0)`, `(1,∓1,1)` up to factors |

### §11.3 Graphics (`Azurite/Texts/DLMF/Chapter11/Section3.lean`, `Section3KM.lean`) — DONE 2026-12-31 (facts read from the figures)

The integrals 11.5.1 (first form), 11.5.2 and 11.5.4 were proved first (`Section5.lean`), since the facts for `𝐊_ν`, `𝐌_ν` rest on them.

| Figures | Lean | Notes |
|---|---|---|
| 11.3.4, caption: `𝐊_ν ≡ 0` for `ν = −½, −3/2, …` | **`struveK_neg_half_odd`** (every `z ≠ 0`) | `𝐇_{−n−½} = (−1)ⁿJ_{n+½}`, `𝐋_{−n−½} = I_{n+½}` (`struve_neg_half_odd`, 11.4.3, 11.4.4) |
| 11.3.2, 11.3.4, 11.3.6: sign, decrease, limits of `𝐊_ν(x)` | **`struveKr_sign`** (sign of `Γ(ν + ½)`), `struveKr_pos`, **`struveKr_strictAntiOn`** (`\|𝐊_ν\|`, `ν ≤ 1`), **`tendsto_struveKr_zero`** (`\|𝐊_ν\| → ∞` at `0+`), **`tendsto_struveKr_atTop`** (`0`, `2/π`, `∞` for `ν <, =, > 1`) | 11.5.2; `tendsto_struve_scaled`: leading term of 11.6.1 for real `ν`, `x` |
| 11.3.14, 11.3.18: `𝐌_ν(x)`, `ν > −½` | **`struveMr_neg`**, **`struveMr_mono`** (increasing for `ν ≤ 0`, decreasing for `ν ≥ 1`), `tendsto_struveKr_atTop`, `struveM_nat_zero` (`𝐌_0(0) = −1`) | 11.5.4 |
| 11.3.16: `𝐌_ν(x)`, `ν = −½, −1, −3/2` | **`struveMr_neg_half_odd`** (`(−1)^{n+1}(2/π)K_{n+½}`), **`struveMr_neg_one`** (`2/π + 𝐌_1`), **`dlmf_figure_11_3_16_erratum`** | the labels `−.5` and `−1` are interchanged in the figure (errata) |
| 11.3.1, 11.3.3, 11.3.13, 11.3.15 at `x = 0` | **`tendsto_struve_zero_scaled`**, **`struveHr_zero`**, **`struveLr_zero`** | `0`; `2/π` for `ν = −1`; `±∞` for `ν < −1` |
| 11.3.1, 11.3.5, 11.3.9: `𝐇_ν` | **`struveHr_pos`** (`ν > ½`), **`struveH_half_ofReal`**, **`struveH_half_eq_zero_iff`** (`𝐇_{1/2}` vanishes exactly at `2πn`) | 11.5.1, integration by parts |
| 11.3.13, 11.3.15, 11.3.17: `𝐋_ν` | **`struveLr_pos`** (`ν ≥ −3/2`), **`struveLr_strictMonoOn`**, **`tendsto_struveLr_atTop`** (`ν ≥ −1` or `−5/2 ≤ ν ≤ −3/2`) | termwise |
| 11.3.7, 11.3.8, 11.3.11, 11.3.12 | **`struveH_nat_neg`**, **`struveH_conj`**, **`struveK_nat_not_continuousAt_cut`** | |
| 11.3.1, 11.3.3: sign changes of `𝐇_ν` | **`struveHr_frequently`** (`Section3More.lean`, 2026-12-31) | all real `ν < ½`; also infinitely many zeros |
| 11.3.2, 11.3.6: minimum of `𝐊_ν`, `ν > 1` | **`struveKr_unique_min`**, `struveKr_exp_strictConvexOn` | `𝐊_ν(eᵘ)` is strictly convex, `ν > ½` |
| 11.3.16: signs of `𝐌_{−2}`, `𝐌_{−3}` | **`struveMr_neg_two`**, **`struveMr_neg_three`**, `struveMr_rec`, `struveMr_neg_int_eq` | |
| 11.3.9, 11.3.10, 11.3.19, 11.3.20: cuts | **`struveH_cut`**, **`struve_not_continuousAt_cut`** (`ν ∉ ℤ`), **`struve_half_not_continuousAt_cut`** | |
| Not done | `𝐋_ν(x)` decreasing in `ν` (11.3.13; numerically only for `ν ≥ 0`), the minimum of `𝐋_{−3}` | no proof idea for the first |

### §11.4 Basic Properties (`Azurite/Texts/DLMF/Chapter11/Section4.lean`, `Section4Series.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/11.4 (V1.2.9). `(2/(πz))^½` and `(z/(2π))^½` are principal values.

| Item | Lean | Notes |
|---|---|---|
| 11.4.1, 11.4.2 | **`dlmf_11_4_1`**, **`dlmf_11_4_2`** (`\|ph z\| < π`) | the first `n + 1` terms of `J_{−n−½}`, `I_{−n−½}`; the rest is `±𝐇_{n+½}`, `𝐋_{n+½}` (`besselC_neg_half_odd`) |
| 11.4.3, 11.4.4 | **`dlmf_11_4_3`** (every `z ≠ 0`) | proved in §11.3 |
| 11.4.5–11.4.12 | **`dlmf_11_4_5`** (5, 7), **`dlmf_11_4_6`** (6, 8), **`dlmf_11_4_9`** (9, 11), **`dlmf_11_4_10`** (10, 12) | 10.16.1, 10.39.1 and the recurrences |
| 11.4.13 | **`dlmf_11_4_13`** | §11.3 facts |
| 11.4.14, 11.4.15 | **`dlmf_11_4_14`** (`struveTheta`), **`dlmf_11_4_15`** (`z ≠ 0`), `norm_struveTheta_lt` | the minimum is over all `\|ν + 3/2 + j\|`; **`dlmf_11_4_15_erratum`**: false with the printed list, which skips `\|ν + 7/2\|` (errata) |
| 11.4.16, 11.4.17 | **`dlmf_11_4_16`** | on the surface of `ln z` |
| 11.4.18 | **`dlmf_11_4_18`** (`HasSum`) | also excludes `ν = −½, −3/2, …`, where the right-hand side is undefined; `sum_gegFin_alt_inv` |
| 11.4.19, 11.4.20 | **`dlmf_11_4_19`**, **`dlmf_11_4_20`** (`HasSum`) | one double series, `hasSum_struve_shift`; 11.4.20 excludes `ν = −½, −3/2, …`, as above |
| 11.4.21, 11.4.22 | **`dlmf_11_4_21_a`**, **`dlmf_11_4_22_a`** (every `z`), **`dlmf_11_4_21_b`**, **`dlmf_11_4_22_b`** (`z ≠ 0`) | second forms by `struveH_zero_eq_integral`, `struveH_one_eq_integral` and 10.9.26 |
| 11.4.23–11.4.26 | **`dlmf_11_4_23`** … **`dlmf_11_4_26`** | |
| 11.4.27–11.4.30 | **`dlmf_11_4_27`** (27, 29), **`dlmf_11_4_28`** (28, 30) | |
| 11.4.31 | **`dlmf_11_4_31`** (`𝐇` and `𝐋`) | `zdOp` of §10.6 |
| 11.4.32, 11.4.33 | **`dlmf_11_4_32`**, **`dlmf_11_4_33`** (every `z ∈ ℂ`) | `hasDerivAt_of_slitPlane` |
| (vi), (vii) | — | references only (Apelblat, Brychkov–Geddes, Steinig, MacLeod); no formulas on the page |

### §11.5 Integral Representations (`Azurite/Texts/DLMF/Chapter11/Section5.lean`, `Section5Real.lean`, `Section5MellinBarnes.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/11.5 (V1.2.9).

| Item | Lean | Notes |
|---|---|---|
| 11.5.1 | **`dlmf_11_5_1`** (`t`), **`dlmf_11_5_1_theta`** (`θ`), `z ≠ 0` | termwise; `t = cos θ` (`integral_poisson_cos_subst`) |
| 11.5.2 | **`dlmf_11_5_2`** (`ℜz > 0`, every `ν`), **`tendsto_struveK_boundary`** (also `ℜz = 0`, `z ≠ 0`, for `ℜν < ½`, improper) | contour rotation, continuation in `ν`; integration by parts |
| 11.5.3 | **`dlmf_11_5_3`** | `t = sinh u` |
| 11.5.4 | **`dlmf_11_5_4`** | |
| 11.5.5 | **`dlmf_11_5_5`** (every `z ∈ ℂ`) | |
| 11.5.6 | **`dlmf_11_5_6`** | also with `t`: `struveL_poisson` |
| 11.5.7 | **`dlmf_11_5_7`** | improper integral (absolutely convergent only for `ℜν < 0`); `besselI_neg_sub_struveL_surface`: `2i(I_{−ν} − 𝐋_ν)(z) = e^{iπν/2}𝐊_ν(ze^{−πi/2}) − e^{−iπν/2}𝐊_ν(ze^{πi/2})` for every `ν` and `ph z` |
| (ii), loop versions of 11.5.1, 11.5.2, 11.5.4, 11.5.7 | — | reference only (Babister) |
| 11.5.8 | **`dlmf_11_5_8`** | path `ℜs = −a`, `0 < a < 1`, `2a < 1 + ℜν` (possible iff `ℜν > −1`), with absolute convergence |
| 11.5.9 | **`dlmf_11_5_9`** | rectangular loop, `(−¼z²)^s` principal, with absolute convergence |
| (iii) Compendia | — | references only |

### §11.6 Asymptotic Expansions (`Azurite/Texts/DLMF/Chapter11/Section6.lean`, `Section6Int.lean`, `Section6Order.lean`, `Section6Large.lean`, `Section6L.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/11.6 (V1.2.9). Expansions are stated with explicit constants: for each number of terms, `∃ C R`, a bound for `|z| ≥ R` (or `|ν| ≥ R`) in the closed sector.

| Item | Lean | Notes |
|---|---|---|
| 11.6.1 | **`dlmf_11_6_1`** (every `ν`, `\|ph z\| ≤ π − δ`, remainder `O(z^{ν−2m−1})`) | Watson's lemma in the enlarged sector (`expansion_of_eq_laplace`) for 11.5.2 |
| — remainder for `ν` real, `z > 0`, `m + ½ − ν ≥ 0` | **`dlmf_11_6_1_remainder`** (`R_m = θT_m`, `0 < θ ≤ 1`, `θ < 1` if `m + ½ − ν > 0`) | binomial remainder as iterated integrals (`binRho`); "numerically less" fails for `m = ν − ½` (errata) |
| 11.6.2 | **`dlmf_11_6_2`** (every `ν`, `\|ph z\| ≤ ½π − δ`) | `struveM_eq_struveK`: `𝐊_ν(∓iz)` and an exponentially small `K_ν(z)` |
| re-expansions of the remainders | — | reference only (Dingle) |
| expansions of `𝐇_ν`, `𝐋_ν` | — | prose: combine with 10.17.4, 10.40.1 |
| 11.6.3, 11.6.4 | **`dlmf_11_6_3`**, **`dlmf_11_6_4`** (remainder `O(z^{−2m−2})`) | integrate the remainder of 11.6.1 (`isBigO_of_deriv_sector`); constant by Fubini and `Ein` (`tendsto_struveKF`) |
| 11.6.5 | **`dlmf_11_6_5`** (`z ≠ 0`) | the power is `exp(ν(1 + ln(½z) − ln ν))`, principal for `z > 0` (`struveOrderLead_ofReal`) |
| "generalized asymptotic expansions" | **`dlmf_11_6_5_generalized`** | §2.1(v); remainder `≤ e^{¼\|z\|²}` times the first neglected term |
| 11.6.6, 11.6.7 | **`dlmf_11_6_6`** (`λ > 1`), **`dlmf_11_6_7`** (`λ > 0`) | repeated integration by parts; no inverse function |
| 11.6.8 | **`dlmf_11_6_8`**; `struveCk λ k` for every `k` | `c_k(λ) = N_k(0)/(k!λ^{2k})`, `N_{k+1} = (N_k′s + tN_k)w − (2k+1)N_k s w′`, `s = 1 + t²`, `w = λs − 2t` |
| 11.6.9 | **`dlmf_11_6_9`** (`= 1 + O(ν^{−½})`) | Laplace's method at the interior maximum of `λt + ln(1 − t²)`, complex `ν` |

### §11.7 Integrals and Sums (`Azurite/Texts/DLMF/Chapter11/Section7.lean`, `Section7Mellin.lean`, `Section7Prod.lean`, `Section7Laplace.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/11.7 (V1.2.9).

| Item | Lean | Notes |
|---|---|---|
| 11.7.1–11.7.4 | **`dlmf_11_7_1`** (1, 3), **`dlmf_11_7_2`** (2, 4) | 11.4.27–11.4.30 |
| 11.7.5, 11.7.6 | `struveIntF`, **`dlmf_11_7_6`** (`\|ph z\| < π`, with `2^{−ν−1}z^{2ν+2}`), **`dlmf_11_7_6_printed`** (`(½z²)^{ν+1}` principal, `−½π < ph z ≤ ½π`) | along the segment |
| 11.7.7 | **`dlmf_11_7_7`** (`z ≠ 0`) | termwise, 5.12.2 |
| 11.7.8 | **`dlmf_11_7_8`** | absolutely convergent |
| 11.7.9 | **`dlmf_11_7_9`** | `lim ∫₀^T` |
| 11.7.10 | **`dlmf_11_7_10`** | `lim ∫₀^T` for `ℜν > −3/2`; absolutely convergent for `ℜν > −½` |
| 11.7.11 | **`dlmf_11_7_11`** (`μ ≠ 0`), `tendsto_struve_mellin` (every `\|ℜμ\| < 1`), `integral_struve_mellin` (absolutely convergent, `ℜν > ℜμ − ½`) | Poisson's integral and 5.9.7 for `ℜν > −½`, then integration by parts; right-hand side undefined at `μ = 0` (errata) |
| 11.7.12 | **`dlmf_11_7_12`** (with absolute convergence) | sine-transform Parseval (1.14.14) for `ℜμ, ℜν > 0`; continuation with `exists_poisson_decay` |
| 11.7.13–11.7.16 | **`dlmf_11_7_13`** … **`dlmf_11_7_16`** (`ℜa > 0`, `ℜa > 1`; principal values, `arcsinD`, `arctanD`) | real `a` by Fubini, then `eq_of_eq_real`; 1.14.27 for `𝐇₁`, `𝐋₁` |
| (iv), (v) | — | references only (Apelblat; compendia; sums: Hansen) |

### §11.8 Analogs to Kelvin Functions — nothing to formalize (one reference, McLachlan and Meyers)

### §11.9 Lommel Functions (`Azurite/Texts/DLMF/Chapter11/Section9.lean`, `Section9Series.lean`, `Section9Integral.lean`, `Section9Asymp.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/11.9 (V1.2.9). `LommelReg μ ν` is `μ ± ν ≠ −1, −3, −5, …`.

| Item | Lean | Notes |
|---|---|---|
| 11.9.1 | **`dlmf_11_9_1`** (`s`, `S`, regular), **`dlmf_11_9_1_S`** (`S`, all `μ, ν`) | `\|ph z\| < π` |
| 11.9.2 | **`dlmf_11_9_2`**, `dlmf_11_9_2_S` (with `S`, all `μ, ν`) | general solution, both directions |
| 11.9.3 | `lommels`, **`dlmf_11_9_3`** | absolute convergence |
| 11.9.4 | `lommelA`, **`dlmf_11_9_4`** | Pochhammer form |
| 11.9.5 | `lommelS`, **`dlmf_11_9_5`**; limiting form `tendsto_lommelS` (jointly), `tendsto_lommelS_mu`, `tendsto_lommelS_nu` | `lommelS_eq_lommelI` (`ℜμ < −½`), continued by `lommelS_eq_sub`; `continuous_lommelS`, entire in `μ` and in `ν` |
| 11.9.6 | **`dlmf_11_9_6_s`**, **`dlmf_11_9_6_S`** | no restriction |
| 11.9.7 | **`dlmf_11_9_7`** (`μ ≠ −1, −2, …`, `μ ± ν ≠ −1, −3, …`) | conditions on the page: errata |
| 11.9.8 | **`dlmf_11_9_8`** (`μ ± ν ≠ −1, −3, …`) | |
| 11.9.9 | **`dlmf_11_9_9`** (remainder after `m` terms `O(z^{μ−1−2m})` for `\|z\| ≥ 1`), **`dlmf_11_9_9_exact`** | `n` steps of the recurrence and the bound `S = O(z^μ)`, `ℜμ < −½` |
| `𝐇_ν`, `𝐊_ν` | `struveH_eq_lommels`, `struveK_eq_lommelS` | the case `μ = ν`; not on the page |
| rest of (iii), (iv) | — | references only (Olver, Nemes, Watson, …) |

### §11.10 Anger–Weber Functions (`Azurite/Texts/DLMF/Chapter11/Section10.lean`, `Section10Series.lean`, `Section10A.lean`, `Section10Fresnel.lean`, `Section10Prod.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/11.10 (V1.2.9).

| Item | Lean | Notes |
|---|---|---|
| 11.10.1, 11.10.2 | `angerJ`, `weberEc`; `differentiable_angerJ`, `differentiable_weberEc` | entire in `(ν, z) ∈ ℂ²`; `weberEc_ofReal` (`weberE`, §3.6(vi)) |
| 11.10.3 | **`dlmf_11_10_3`** | |
| 11.10.4 | `angerA`, **`dlmf_11_10_4`**; `continuousOn_angerA` (`ℜν > 0`, `ℜz ≥ 0`), `angerA_eq_angerAc`, `angerA_eq_angerAc_of_re_pos` | continuation `angerAc = (S_{0,ν} − νS_{−1,ν})/π` on `\|ph z\| < π` |
| 11.10.5–11.10.7 | **`dlmf_11_10_6`**, **`dlmf_11_10_7`** | `z ≠ 0` |
| 11.10.8–11.10.11 | `angerS1`, `angerS2`, **`dlmf_11_10_8`** … **`dlmf_11_10_11`** | 5.12.6; absolute convergence |
| (iv) Figures 11.10.1–11.10.4 | `angerJ_sq_add_weberE_sq_le` | `𝐉_ν(x)² + 𝐄_ν(x)² ≤ 1`, real `ν, x` |
| 11.10.12–11.10.14 | **`dlmf_11_10_12`** … **`dlmf_11_10_14`** | |
| 11.10.15, 11.10.16 | **`dlmf_11_10_15`**, **`dlmf_11_10_16`** (`ℜz > 0`), `dlmf_11_10_15_slit`, `dlmf_11_10_16_slit` (`\|ph z\| < π`) | 10.9.6, 10.9.7 |
| 11.10.17, 11.10.18 | **`dlmf_11_10_17`**, **`dlmf_11_10_18`** | `ν ∉ ℤ` |
| 11.10.19–11.10.21 | `angerFresnelP`, `angerFresnelM`, **`dlmf_11_10_19`**, **`dlmf_11_10_20`** | `z ≠ 0`, principal values; by 11.10.36 |
| 11.10.22–11.10.24 | **`dlmf_11_10_22`**, **`dlmf_11_10_23`** (`z ≠ 0`), **`dlmf_11_10_24`** | also `n = 0` |
| 11.10.25–11.10.29 | **`dlmf_11_10_25`** (`ν ≠ 0`; `dlmf_11_10_25_zero`) … **`dlmf_11_10_29`** | |
| 11.10.30, 11.10.31 | **`dlmf_11_10_30`**, **`dlmf_11_10_31`** | `z ≠ 0`; `hasSum_angerS1_prod`, `hasSum_angerS2_prod` |
| 11.10.32–11.10.37 | **`dlmf_11_10_32`** … **`dlmf_11_10_37`** | |
| (x) | — | references only |

### §11.11 Asymptotic Expansions of Anger–Weber Functions (`Azurite/Texts/DLMF/Chapter11/Section11*.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/11.11 (V1.2.9). `𝐀_ν` is `angerAc` on `\|ph z\| < π`, `angerAL ν w = 𝐀_ν(e^w)` on the log surface.

| Item | Lean | Notes |
|---|---|---|
| 11.11.1 | `angerF`, `angerG`, **`dlmf_11_11_1`** | |
| 11.11.2–11.11.4 | **`dlmf_11_11_2`**, **`dlmf_11_11_3`**, **`dlmf_11_11_4`** | from 11.9.9; remainder after `m` terms of both sums `O(z^{−2m−1})` |
| 11.11.5, 11.11.6 | **`dlmf_11_11_5`**, **`dlmf_11_11_6`** | `\|ν − n\| ≥ d` for all integers `n` |
| 11.11.7 | **`dlmf_11_11_7`** (first formula for `z ≠ 0`), `dlmf_11_11_7_bound` | |
| 11.11.8 | **`dlmf_11_11_8`** | `λ ≥ 1`: `\|ph ν\| ≤ π − δ`; `λ < 1`: corrected sector (errata) |
| 11.11.9, 11.11.9_5 | `angAk`, **`dlmf_11_11_9`**, **`dlmf_11_11_9_5`** | |
| 11.11.10, 11.11.14 | **`dlmf_11_11_10`**, **`dlmf_11_11_14`** | |
| 11.11.11, 11.11.15 | **`dlmf_11_11_11`**, **`dlmf_11_11_15`** | real `ν` from 10.19.3, then interpolation |
| 11.11.12, 11.11.13, 11.11.13_5 | `angMu`, `angBk`, **`dlmf_11_11_13`**, **`dlmf_11_11_13_5`** | `b_k` defined by 11.11.13_5 |
| 11.11.16, 11.11.17 | **`dlmf_11_11_16`**, **`dlmf_11_11_17`** (`\|ph ν\| ≤ 2π − δ`, log surface, uniform in `\|a\| ≤ M`), `dlmf_11_11_17_principal` | |
| 11.11.18, 11.11.19 | **`dlmf_11_11_18`**, **`dlmf_11_11_19`** | with errors `O(ν^{−1})` |
| rest | — | error bounds, exponentially improved and uniform expansions: references only (Meijer, Nemes, Olver) |

### §11.12 Physical Applications — nothing to formalize (references only)

### §11.13 Methods of Computation (`Azurite/Texts/DLMF/Chapter11/Section13.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/11.13 (V1.2.9). No numbered equations. Formalized: error bounds with computable constants that earlier sections do not have. Plan for the
implementation: `docs/azfloat_plan.md`, "Planned: the functions of DLMF Chapter 11".

| Item | Lean | Notes |
|---|---|---|
| (ii) series | **`struveH_series_tail`**, **`struveL_series_tail`**, **`struveHr_series_tail`** | complex `ν`, `z`; the last: partial sums bracket `𝐇_ν(x)`, real `ν > −3/2` |
| (ii) asymptotic expansions | **`lommelS_le`** (`lommelBd`, `lommelBd_ofReal`), **`lommelS_remainder_le`** (11.9.9), **`struveK_remainder_le`** (11.6.1), **`angerAc_remainder_le`** (11.11.4) | explicit constants, complex parameters, `\|ph z\| < π` |
| `𝐌_ν` | — | explicit version of 11.6.2 open (S2 in the design note) |
| (iii)–(v) | — | advice only; stability statements of (iv) not formalized |

### §§11.14–11.16 Tables, Approximations, Software — nothing to formalize (references only), 2026-12-31

No table, coefficient or formula is printed there. Certified tables of our own would come from the future `AzFloat` implementations
(`docs/azfloat_plan.md`, "Planned: the functions of DLMF Chapter 11").

**Chapter 11 complete (2026-12-31).** Next: Chapter 12 (parabolic cylinder functions).

## Chapter 12 — Parabolic Cylinder Functions

§12.1 is notation (`D_ν(z) = U(−ν − ½, z)` is 12.2.5).

### §12.2 Differential Equations (`Azurite/Texts/DLMF/Chapter12/Section2.lean`, `Section2Connection.lean`, `Section2Phase.lean`) — DONE 2026-12-31 except numerically satisfactory pairs at infinity

Source: dlmf.nist.gov/12.2 (V1.2.9). DLMF gives no other definition of `U`, `V` here; they are defined by their values at `0` (12.2.6–12.2.9, i.e. 12.4.1–12.4.2).
All formulas were checked numerically first (mpmath, real and complex `a`, both signs); no errata.

| Item | Lean | Notes |
|---|---|---|
| 12.2.1, "transformable into the others" | **`dlmf_12_2_1`**, **`dlmf_12_2_2_3`**, **`dlmf_12_2_4`**, `isEntireSol_affine` | 12.2.1 needs `a ≠ 0` (for `a = 0` it is Airy's equation or has constant coefficients) |
| 12.2.2–12.2.4 | `IsWeber`, `IsWeberW`, `IsWeberD`; `IsPCFOn` (with the derivative) | |
| 12.2.5, standard solutions | `whittakerD`, **`dlmf_12_2_i_solutions`** | `W(a, ±x)`: `isWeberW_pcfW` (§12.14) |
| "All solutions are entire functions of `z` and … `a` or `ν`" | **`dlmf_12_2_i_entire`**, `IsPCFOn.eq_comb` (local solutions are restrictions of entire ones), `pcf_unique` | |
| Numerically satisfactory pairs | **`dlmf_12_2_i_pair_real`**, **`dlmf_12_2_i_pair_complex`** (`Section9Growth.lean`, §12.9) | on the boundary rays of the half-planes: see §12.9; `W(a, ±x)`: **`dlmf_12_14_i_pair`** (§12.14) |
| 12.2.6–12.2.9 | **`dlmf_12_2_6`** … **`dlmf_12_2_9`** | by definition |
| 12.2.10–12.2.12 | **`dlmf_12_2_10`** … **`dlmf_12_2_12`** | `IsPCFOn.wronskian_const` |
| 12.2.13, 12.2.14 | **`dlmf_12_2_13`**, **`dlmf_12_2_14`** | |
| 12.2.15–12.2.20 | **`dlmf_12_2_15`** … **`dlmf_12_2_20`**, `pcfU_neg_mul_I` | upper/lower sign: `σ = ±1`; 12.2.17 needs `½ + a`, 12.2.18 `½ − a` off the poles of `Γ` |
| 12.2.21–12.2.23 | `pcfUbar`, `pcfF`, `pcfG`, `pcfTheta`, `pcfPsi`; **`dlmf_12_2_22`**, **`dlmf_12_2_23`** (`a < ½`, every real `x`), `pcfF_pos`, `pcfTheta_strictMono`, `pcfPsi_strictMonoOn` | DLMF leaves the multiple of `2π` open; chosen: `θ(a, 0) = π(½a + ¼)`, `ψ(a, 0) = π(½a − ¼)` (`pcfZ_zero`) |
| "asymptotically have the same envelope …" (large `\|a\|`) | **`pcfF_envelope`** (`Section10Relations.lean`): `F = 2g(μ)(1 − t²)^{−¼}(1 + O(μ^{−2}))`, uniformly for `\|t\| ≤ 1 − δ` | done with §12.10 |

The deferred 7.18.11, 10.39.3–10.39.4 were done with §12.7.

### §12.3 Graphics (`Azurite/Texts/DLMF/Chapter12/Section3.lean`, `Section3Modulus.lean`) — DONE 2026-12-31 (facts read from the figures)

Source: dlmf.nist.gov/12.3 (V1.2.9); the page has only figures. 12.5.1 and 12.8.2–12.8.3 were proved first (`Section5.lean`), and 12.12.4 for real `x`.

| Figures | Lean | Notes |
|---|---|---|
| 12.3.1–12.3.4, right ends | **`tendsto_pcfUr_atTop`** (`U, U′ → 0`), **`tendsto_pcfVr_atTop`** (`V → ∞`), `pcfUr_decay` (`O(e^{−cx²})`, `c < ¼`), `pcfUr_eventually` | every real `a`; downward induction on `a` with 12.8.1; `V` by the Wronskian |
| 12.3.1–12.3.4, left ends | **`pcfUr_atBot`** (sign of `Γ(½ + a)`; `0` for `a = −½, −3/2, …`), **`pcfVr_atBot`** (sign of `sin(πa)`; `0` for `a ∈ ℤ`) | 12.2.15, 12.2.16 |
| 12.3.1 | **`pcfUr_pos`** (`a > −½`), **`pcfUr_strictAnti`** (`a ≥ 0`), **`pcfUr_ratio_strictAnti`** (two curves meet at most once), **`pcfUr_lt_of_lt`** (`x ≥ 0`, `½ ≤ a < b`) | |
| 12.3.2 | **`pcfVr_pos`**, **`pcfVr_strictMonoOn`** (`x ≥ 0`, `a ≥ 0`), **`pcfVr_nat`** (`a = 0, 1, 2, …`) | parity for `a = ½, 7/2`: 12.2.14 |
| 12.3.3, 12.3.4, 12.3.10 | **`pcfU_neg_half`**, **`pcfU_neg_seven_half`** (zeros `0, ±√3`), **`pcfVr_neg_half`** | |
| 12.3.5, 12.3.6 | **`pcfF_even`**, **`pcfUbar_swap`** (`U(−8, −x) = Ū(−8, x)`), **`pcfF_sq_eq_integral`** (12.12.4), **`pcfF_strictMonoOn`**, **`pcfG_strictAntiOn`**, **`pcfG_strictMonoOn`** (`G′ = 0` at the turning point) | `pcf_third_order_unique` |
| 12.3.9, 12.3.10, symmetry in the real axis | `pcf_conj` (§12.2) | |
| Not done | number of real zeros for `a < −½` (12.3.3, 12.3.4), the zeros of `U(3.5, z)` near the negative axis (12.3.9): §12.11 | growth in complex directions: done in `Section9Growth.lean` |

### §12.4 Power-Series Expansions (`Azurite/Texts/DLMF/Chapter12/Section4.lean`) — COMPLETE 2026-12-31

Source: dlmf.nist.gov/12.4 (V1.2.9). No errata.

| Item | Lean | Notes |
|---|---|---|
| 12.4.1, 12.4.2 | **`dlmf_12_4_1`**, **`dlmf_12_4_2`** | by definition of `pcfU`, `pcfV` |
| "even and odd solutions of (12.2.2)" | **`dlmf_12_4_parity`** | |
| 12.4.3, 12.4.4 | **`dlmf_12_4_3`**, **`dlmf_12_4_4`** | Kummer series, `kmC_half_eq`, `kmC_three_half_eq` |
| 12.4.5, 12.4.6 | **`dlmf_12_4_5`**, **`dlmf_12_4_6`** | `u₁(a, z) = u₁(−a, iz)`, `u₂(a, z) = −iu₂(−a, iz)` (`pcu_mul_I`) |
| "converge for all values of `z`" | `HasSum` in 12.4.3–12.4.6 | |

### §12.5 Integral Representations (`Azurite/Texts/DLMF/Chapter12/Section5.lean`, `Section5Real.lean`, `Section5Contour.lean`, `Section5MellinBarnes.lean`) — COMPLETE 2026-12-31

Source: dlmf.nist.gov/12.5 (V1.2.9). 12.5.1–12.5.7 checked numerically first (mpmath). No errata.

| Item | Lean | Notes |
|---|---|---|
| 12.5.1 | **`dlmf_12_5_1`** | `pcfJ`: the integral solves 12.2.2, values at `0` |
| 12.5.2 | **`dlmf_12_5_2`** | `integral_subordinator` (10.32.10 for `K_½`) in 12.5.1, Fubini for `x > 0`, identity theorem |
| 12.5.3 | **`dlmf_12_5_3`** (`ℜa > −3/2`) | same derivative by 12.8.2 and 12.5.2 for `a + 1`; limit `z → 0+` |
| 12.5.4 | **`dlmf_12_5_4`** | 12.2.18, 12.5.1 |
| 12.5.5 | **`dlmf_12_5_5`**, `pcfLoop_eq` (every `a`, with `1/Γ(½ − a)`) | loop with circle of any radius `δ > 0`; collapse for `ℜa > −½`, entire in `a` |
| 12.5.6 | **`dlmf_12_5_6`** (every `a`, `c > 0`, absolutely convergent) | `t^{−a−½}` as a Laplace integral, Gaussian integral; entire in `a` |
| 12.5.7 | **`dlmf_12_5_7`** (every `a`, `c > 0`) | the lines are those of 12.5.6 for `U(−a, ∓iz)`; 12.2.20 |
| 12.5.8 | **`dlmf_12_5_8`**, `dlmf_12_5_8_line` (`ℜa > −½`) | contour as in 10.32.14: line `ℜt = c` and circles; exists for every `a ≠ −½, −3/2, …` (`exists_pcf_contour`); induction on the number of circles (`pcfMB_real`), then `\|ph z\| < ¾π` |
| 12.5.9 | **`dlmf_12_5_9`** | 12.5.8 for `U(−a, ±iz)`, 12.2.20 |
| §12.5(iv) Compendia | — | references only |

### §12.6 Continued Fraction — reference only

### §12.7 Relations to Other Functions (`Azurite/Texts/DLMF/Chapter12/Section7.lean`, `Section7Bessel.lean`, `Section7Kummer.lean`) — COMPLETE 2026-12-31

Source: dlmf.nist.gov/12.7 (V1.2.9). All formulas checked numerically first (mpmath). No errata.

| Item | Lean | Notes |
|---|---|---|
| 12.7.1, 12.7.2 | **`dlmf_12_7_1`**, **`dlmf_12_7_2`** | `Heₙ` is Mathlib's `Polynomial.hermite`, `Hₙ` is `physHermite`; `aeval_hermite_eq`; induction with 12.8.3 |
| 12.7.3 | **`dlmf_12_7_3`** | 12.2.20 with `1/Γ(−n) = 0` |
| 12.7.4, 12.7.5 | **`dlmf_12_7_4`**, **`dlmf_12_7_5`** | same equation, same values at `0` |
| 12.7.6 | **`dlmf_12_7_6`** | 12.8.2 |
| 12.7.7 | **`dlmf_12_7_7`** (`n ≥ −1`) | 12.8.1 (`pcfU_three_term`) and 7.18.7 |
| 12.7.8–12.7.11 | **`dlmf_12_7_8`** … **`dlmf_12_7_11`** (`−½π < ph z ≤ ½π`, `z ≠ 0`); every `ph z`: **`dlmf_12_7_10_L`**, **`dlmf_12_7_8_to_11_L`** | 12.7.10 from the series (`pcu_zero_eq_besselE`), the others by 12.8.1, 12.8.3 and `besselKL_deriv` |
| "corresponding results" (Miller) | **`pcfV_zero`** (`V(0, z)` by `I_{±¼}`), `pcfV_zero_L` | the other values of `a` are references only; they follow by 12.8.1 |
| 12.7.12, 12.7.13 | **`dlmf_12_7_12`**, **`dlmf_12_7_13`** | second forms: `pcu_mul_I` |
| 12.7.14 | **`dlmf_12_7_14`** (first form, `−½π < ph z ≤ ½π` or `z = 0`), **`dlmf_12_7_14'`** (the others, `z ≠ 0`); every `ph z`: **`dlmf_12_7_14_L`** | `kummerU` is 13.2.42 for `b ∉ ℤ`, the limit in `b` for `b ∈ ℤ`; `whittakerW` is 13.14.3 |
| "`z` cannot be replaced simply by `−z`" | **`dlmf_12_7_14_not_neg`** | principal values fail at `−x`, every `x > 0`, `a ≥ 0` |

For §13.2: `kummerU` for `b ∈ ℤ` (existence of the limit) and the characterization 13.2.6 are to be proved there; then 10.16.6, 10.16.8, 10.39.6, 10.39.8.

### §12.8 Recurrence Relations and Derivatives (`Azurite/Texts/DLMF/Chapter12/Section8.lean`) — COMPLETE 2026-12-31

Source: dlmf.nist.gov/12.8 (V1.2.9). 12.8.5–12.8.12 checked numerically first (mpmath). No errata.

| Item | Lean | Notes |
|---|---|---|
| 12.8.1–12.8.4 | **`dlmf_12_8_1`** … **`dlmf_12_8_4`** | from `pcfU_raise`, `pcfU_lower` (§12.5) |
| "also satisfied by `Ū(a, x)`" | **`dlmf_12_8_i_Ubar`** | `a ≠ ½` where `Ū(a − 1, x)` occurs, `a ≠ −½` where `Ū(a + 1, x)` occurs (`Ū(½, x)` is undefined) |
| 12.8.5–12.8.8 | **`dlmf_12_8_5`** … **`dlmf_12_8_8`** | `IsPCFOn.shift`, values at `0` (`pcfV_raise`, `pcfV_lower`) |
| 12.8.9–12.8.12 | **`dlmf_12_8_9`** … **`dlmf_12_8_12`** (every complex `a`) | induction on `m`, `iteratedDeriv_eq_of_step` |

### §12.9 Asymptotic Expansions for Large Variable (`Azurite/Texts/DLMF/Chapter12/Section9.lean`, `Section9Sectors.lean`, `Section9Growth.lean`) — DONE 2026-12-31 except the re-expansions of §12.9(ii)

Source: dlmf.nist.gov/12.9 (V1.2.9). 12.9.1, 12.9.3, 12.9.4 checked numerically first (mpmath). No errata in §12.9.

`z = eʷ`, so `ph z = ℑw` can exceed `π`; `~` is stated as: for every `N`, partial sum of `N` terms plus an error `≤ C|z|^{−2N}`, uniformly in the sector, `|z| ≥ 1`.

| Item | Lean | Notes |
|---|---|---|
| 12.9.1 | **`dlmf_12_9_1`**, `dlmf_12_9_1_L`, `exists_pcfUN_bound` | 12.5.1 with the path turned by `θ`, `\|θ\| < ¼π` (`pcfJ_rotate`), Taylor remainder; every `a` by 12.8.1 |
| 12.9.2 | **`dlmf_12_9_2`**, `dlmf_12_9_2_L` | 12.9.4, the second term is `O(z^{−2N})` relative to the first |
| 12.9.3, 12.9.4 | **`dlmf_12_9_3`**, **`dlmf_12_9_4`** | 12.2.19, 12.2.20; one error term for each series |
| `U(a, −z)`, `V(a, −z)` | **`dlmf_12_9_neg`** (`\|ph z\| ≤ ¼π − δ`) | 12.2.15, 12.2.16; `a ≠ −½, −3/2, …` for `U`, `a ∉ ℤ` for `V` |
| §12.9(ii), bounds | **`pcfUN_sub_le`** (`ℜa > −½`, `\|ph z\| < ¾π`), **`dlmf_12_9_ii`** (real `a > −½`, `\|ph z\| ≤ ¼π`: at most the first neglected term) | direct, without §13.7(ii) |
| §12.9(ii), re-expansions | DEFERRED to §13.7(iii) | reference only in DLMF |
| growth (§12.3) | **`tendsto_pcfU_zero`**, **`tendsto_norm_pcfU_atTop`**, **`tendsto_norm_pcfV_atTop`**, **`tendsto_norm_pcf_neg_atTop`** | |
| satisfactory pairs (§12.2(i)) | **`dlmf_12_2_i_pair_real`**, **`dlmf_12_2_i_pair_complex`** (closed subsectors of the half-planes), **`not_numSat_boundary`** | vectors `(w, 2w′/z)`. DLMF includes the boundary rays; there the pair fails `NumSat` for `ℜa > 0` (`j = 1`, `ph z = ¾π`): cancellation by the factor `\|z\|^{−2ℜa}` |

### §12.10 Uniform Asymptotic Expansions for Large Parameter (`Azurite/Texts/DLMF/Chapter12/Section10*.lean`, 20 files) — DONE 2026-12-31 except the radius of convergence of 12.10.41 and the exact degrees of `uₛ`, `vₛ`

Source: dlmf.nist.gov/12.10 (V1.2.9). The formulas were checked numerically first (mpmath). One erratum (§12.10(vi), see `docs/dlmf_errata.md`).
Method: 12.10.2 with `c = ±1` in the variables `ξ`, `p = t/(t² − 1)^{½}`; the exact solution is compared with the truncated expansion along horizontal half-lines from `∞`, for complex `t`
(`lg_compare`, no integral equation). This gives `U` and `ΓV ∓ iU` in the closed upper half-plane, hence all expansions in elementary functions. For the Airy expansions `𝒜`, `ℬ`, `𝒞`, `𝒟` are
defined exactly by the Wronskian inversion of 12.10.35–12.10.38; they are entire in `μ`-fixed `t` near `1` and real on the real axis, so the estimates on a circle around `t = 1` pass to the disk by the maximum principle.
Every "∼" is an inequality with a constant uniform in `t`, for every order `n`.

| Item | Lean | Notes |
|---|---|---|
| 12.10.1, 12.10.2 | **`dlmf_12_10_2`** | both signs (`σ = ±1`) |
| 12.10.3–12.10.6 | **`dlmf_12_10_3_4`**, **`dlmf_12_10_5_6`** | `t ≥ 1 + δ` |
| 12.10.7, 12.10.8 | `pcfξ`, `pcfcA`, `pcfcB` | |
| degrees of `uₛ`, `vₛ` | `pcfuP_degree` | `≤ 3s`, and `≤ 3s − 2` for even `s ≥ 2`. DEFERRED: equality for every `s` (for `uₛ` checked by exact computation for `s ≤ 30`) |
| 12.10.9–12.10.13 | **`dlmf_12_10_9`** … **`dlmf_12_10_13`** | |
| 12.10.14–12.10.17 | **`dlmf_12_10_14`**, `pcfh`, **`dlmf_12_10_16`**, **`dlmf_12_10_17`** | `g = h·½(1 + Γ(½ + ½μ²)/(√(2π)e^{−½μ²}(½μ²)^{½μ²}))` exactly (`pcfg`) |
| §12.10(iii), (viii) | from 12.2.15, 12.2.16 (`dlmf_12_2_15`, `dlmf_12_2_16`) by substitution | no separate statement, as in DLMF |
| 12.10.18–12.10.24 | **`dlmf_12_10_18_21`**, `pcfκ`, `pcfχ`, `pcfη`, `pcfcAt`, `pcfcBt` | `\|t\| ≤ 1 − δ` |
| 12.10.25–12.10.30 | **`dlmf_12_10_25_29`**, `pcfξb`, `pcfubP`, `pcfvbP`, **`dlmf_12_10_28`** | all real `t` |
| 12.10.31–12.10.34 | **`dlmf_12_10_31`**, `pcfτ`, **`dlmf_12_10_33`**, **`dlmf_12_10_34`**, `pcfTA_structure`, `exists_pcfTA_le` | error `O((μt)^{−2n})` for `μt ≥ M`: the double asymptotic property |
| size of `𝒜ₛ(t)` (vi) | **`exists_pcfcA_le`**, **`pcfcA_erratum`** | ERRATUM: even and odd interchanged |
| 12.10.35–12.10.38 | **`dlmf_12_10_35_37`**, **`dlmf_12_10_36_38`** | `t ≥ −1 + δ`; the same error terms for `U` and `V`; the error of `∑Cₛμ^{−4s}` is `O((1 + \|ζ\|^{½})μ^{−4n})`, since `Cₛ` can grow like `ζ^{½}` |
| 12.10.39, 12.10.40 | `pcfζ`, `pcfφ`, `pcfζc`, `pcfφc` (holomorphic at `t = 1`), `hasDerivAt_pcfζ` (`dζ/dt = φ^{−2}`) | |
| 12.10.41 | **`dlmf_12_10_41`** | all five printed coefficients, error `O(w⁶)` as `t → 1`. DEFERRED: convergence for `\|ζ\| < (¾π)^{⅔}` |
| 12.10.42, 12.10.43, 12.10.46 | `pcfAfm`, `pcfBfm`, `pcfCfm`, `pcfDfm`, `pcfα`, `pcfβ` | for `t ≠ 1`; `pcfAs'` … `pcfDs'` include the limit at `t = 1` |
| 12.10.44, 12.10.45 | **`dlmf_12_10_44`**, **`dlmf_12_10_45`** | `t ≠ 1`; `d/dζ` as `φ² d/dt` |
| "Modified Expansions" of (vii) | not stated | DLMF gives no formula, only a reference to Temme (2000) |

### §12.11 Zeros (`Azurite/Texts/DLMF/Chapter12/Section11*.lean`, 14 files; `Chapter9/AiryZeroOne.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/12.11 (V1.2.9). Checked numerically first (mpmath): 12.11.2 is wrong (erratum), 12.11.9 agrees.

| Item | Lean | Notes |
|---|---|---|
| (i), `a ≥ −½`: no real zeros | **`dlmf_12_11_i_ge`** | `U(a, x) > 0` |
| (i), `−3/2 < a < −½`: no positive zeros | **`dlmf_12_11_i_none`** | also `a = −3/2` |
| (i), `−2n − 3/2 < a < −2n + ½`: `n` positive zeros | **`dlmf_12_11_i_count`** | also `a = −2n − 3/2`, and `n = 0`. Phase 12.2.22: positive zeros are `θ = ½π − jπ`; `θ(a, x) → ½π` by continuity in `a` from `a = −½` (`pcfTheta_mem`) |
| (i), `a = −n − ½`: `n` zeros in `[−2√(−a), 2√(−a)]` | **`dlmf_12_11_i_hermite`** | in the open interval |
| (i), `V` | **`dlmf_12_11_i_V`** | |
| 12.11.1–12.11.3 | **`dlmf_12_11_1`**, `pczτ`, `pczLam` | zeros `z_s` for `s ≥ s₀` with the error `O(λ³τ^{−3})`; every zero of large modulus is a `z_s` or `conj z_s`. ERRATUM in 12.11.2 (**`dlmf_12_11_2_erratum`**) |
| approach to the ray `ph z = ¾π`, conjugate string | **`dlmf_12_11_ii_ray`**, `dlmf_12_11_1` | |
| `a = ½`: zeros of `erfc(z/√2)`; `z_{½,s}` is the `s`th zero | **`dlmf_12_11_ii_half`** | DLMF: "numerical calculations show"; proved from the exact index in 7.13.3 |
| 12.11.4–12.11.6 | **`dlmf_12_11_4`**, `pcft`, `pczP1` | all orders; `u_{a,s}` is the `s`th real zero in descending order (`IsNthZeroDesc`; exists and is unique for large `μ`); `p_k` independent of `s`, `C^∞` at `ζ = 0` |
| 12.11.7, 12.11.8 | **`dlmf_12_11_7`** | all orders; `ζ^{2k}q_k(ζ)` is `C^∞` at `0`; for fixed `s` the terms are of the order `μ^{−4k/3}`, and so is the error; also `q₁ = −φ²C₀/ζ` (not in DLMF) |
| 12.11.9 | **`dlmf_12_11_9`** | error `O(μ^{−8})`; the coefficients are explicit polynomials in `2^{−⅓}a₁` (`pczC`) and round to the printed ones |
| zeros of `V`, `V′` for large negative `a` | not stated | DLMF: "can be approximated by reversion", no formula |

### §12.12 Integrals (`Azurite/Texts/DLMF/Chapter12/Section12.lean`, `Section12Two.lean`, `Section12Three.lean`, `Section12Nicholson.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/12.12 (V1.2.9). Checked numerically first (mpmath, real and complex parameters). No errata.

| Item | Lean | Notes |
|---|---|---|
| 12.12.1 | **`dlmf_12_12_1`** | `ℜμ > 0`, every `a`. `ℜa > −½`: 12.5.1, Fubini and the Beta integral 5.12.3; then `(e^{−¼t²}U(a, t))′ = −e^{−¼t²}U(a − 1, t)` and continuation in `μ` |
| 12.12.2 | **`dlmf_12_12_2`** | `ℜa < −½`. `−3/2 < ℜa < −½`: `½∫₀^∞x^{a+½}(2x + 2)/(x² + 2x + 2)dx`; then continuation in `a` |
| 12.12.3 | **`dlmf_12_12_3`** | `ℜa < ½`, `x > 0`. The integral times `x^{a+3/2}e^{−¼x²}` solves 12.2.2 with `−a` and is recessive; the constant from 12.12.1 |
| 12.12.4 | **`dlmf_12_12_4`** | `ℜa < ½`, every complex `z`; continuation of `pcfF_sq_eq_integral` (§12.3), first in `z`, then in `a` |
| "When `z (= x)` is real the left-hand side equals `(F(a, x))²`" | **`dlmf_12_12_4_real`** | `a` real |
| §§13.10, 13.23 with 12.7.14; compendia | not stated | references only |

All integrals are stated with integrability.

### §12.13 Sums (`Azurite/Texts/DLMF/Chapter12/Section13.lean`, `Section13Add.lean`, `Section13Boundary.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/12.13 (V1.2.9). Checked numerically first (mpmath): 12.13.1–12.13.4 and 12.13.6 (in the corrected form of V1.2.9) agree; 12.13.5 is wrong (two errata).

| Item | Lean | Notes |
|---|---|---|
| 12.13.1–12.13.4 | **`dlmf_12_13_1`** … **`dlmf_12_13_4`** | Taylor series, 12.8.9–12.8.12; all complex `a`, `x`, `y` |
| 12.13.5 | **`dlmf_12_13_5`** | with the missing factor `(cos t)^{−a−½}`; `\|t\| < ¼π`, all complex `a`, `x`, `y`. `ℜa > −½` by 12.5.1 and the generating function of `U(−m − ½, y)`; other `a` by the recurrence 12.8.1, which both sides satisfy |
| 12.13.5, `t = ¼π` | **`dlmf_12_13_5_boundary`** | `ℜa ≤ −½`, `x ≥ 0`, `y` real; convergence of the partial sums. The terms are `O(1/m)`: Littlewood's theorem 1.15.54–1.15.55 |
| errata of 12.13.5 | **`dlmf_12_13_5_erratum`**, **`dlmf_12_13_5_diverges`** | |
| 12.13.6 | **`dlmf_12_13_6`** | the three parts satisfy the recurrence of `U(n + ½, z)` |
| (ii) other series | not stated | references only |

### §12.14 The function `W(a, x)` (`Azurite/Texts/DLMF/Chapter12/Section14*.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/12.14 (V1.2.9). Checked numerically first (mpmath): all formulas agree; no errata.

`pcfZW a z = √2e^{¼πa}e^{iρ}U(ia, ze^{−πi/4})` is `k^{−½}W(a, z) + ik^{½}W(a, −z)`, so every statement about `W(a, ±x)` is the real or imaginary part of one about `U(ia, ·)`. For the uniform
expansions the comparison lemmas of §12.10 (`Section10LG`, `Bound`, `Olver`, `Series`) were generalized from `c² = 1` to a pair `bc = 1`, `|c| = 1`; §12.14 uses `c = ±i`.

| Item | Lean | Notes |
|---|---|---|
| 12.14.1, 12.14.2 | `pcfWz`, `pcfWr`, **`dlmf_12_14_1_2`** | definition by the values at `0`; entire in `z`, `a` real |
| (i) numerically satisfactory pair | **`dlmf_12_14_i_pair`** | `x → ±∞`, vectors `(w, 2w′/x)` |
| 12.14.3 | **`dlmf_12_14_3`** | |
| (iii) graphs | **`pcfW_neg_pos`**, **`pcfW_amplitudes`**, **`pcfW_zeros`**, `hasDerivAt_pcfFt`, `tendsto_pcfFt` | `W(a, −x)` positive, increasing, convex on `[0, 2√a]`; amplitudes of `w` decrease and of `w′` increase beyond the turning point; infinitely many zeros |
| 12.14.4, 12.14.4_5, 12.14.6 | **`dlmf_12_14_4`**, `pcfZW_eq` | values at `0` by duplication and reflection of `Γ`, sign by continuity in `a` |
| 12.14.5 | `pcfk`, **`dlmf_12_14_5`** | |
| 12.14.7 | `pcfφ₂`, **`dlmf_12_14_7`** | with uniqueness of the continuous branch |
| 12.14.8–12.14.12 | **`dlmf_12_14_8`**, **`dlmf_12_14_9_10`**, `pcwα`, `pcwβ` | series for all complex `z` |
| (vi) integral representations | not stated | "follow from §12.5(ii)", by `dlmf_12_14_4` |
| 12.14.13, 12.14.14 | **`dlmf_12_14_13`**, **`dlmf_12_14_14`** | |
| 12.14.15, 12.14.16 | **`dlmf_12_14_15_16`** | complex `a`, `z` |
| 12.14.17–12.14.19 | **`dlmf_12_14_17`**, `pcfω` | identities for the exact `s₁ + is₂` (`pcfS`) |
| 12.14.20–12.14.23 | **`dlmf_12_14_20_21`**, **`dlmf_12_14_22`**, **`dlmf_12_14_23`** | errors `O(x^{−2N})`, `x ≥ 1` |
| 12.14.24 | `hasDerivAt_pcfLG` | 12.10.2 with `c = ±i` |
| 12.14.25–12.14.27 | **`dlmf_12_14_25_26`**, `pcfσ` | `t ≥ 1 + δ`, with the derivatives |
| 12.14.28 | `pcfl`, **`dlmf_12_14_28`** | `l(μ)` is complex, `\|l̄/l − 1\| ≤ 2e^{−πμ²}` (`pcfl_conj_bound`); the expansions are stated with `l(μ)` itself |
| 12.14.29, 12.14.30 | **`dlmf_12_14_29`**, **`dlmf_12_14_30`** | `∑lₛwˢ` is the square root of `½(1 + ∑(−4)ᵐγ₂ₘwᵐ)` |
| 12.14.31 | **`dlmf_12_14_31`** | `\|t\| ≤ 1 − δ`, with the derivative |
| 12.14.32, 12.14.33 | **`dlmf_12_14_32_33`** | `t ≥ −1 + δ`, including `t = 1` |
| 12.14.34–12.14.36 | **`dlmf_12_14_34_35`**, `pcfσb` | all real `t` |
| 12.14.37, 12.14.38 | **`dlmf_12_14_37`**, **`dlmf_12_14_38`**, **`dlmf_12_14_38'`** | every real `a`, `x`. In 12.14.38 `W′(a, −x)` is `d/dx W(a, −x)`, as in 12.14.14; with the other reading the phase changes its sign |
| derivatives of 12.14.32, 12.14.33; (xi) zeros | not stated | references to Olver (1959) only |

### §12.15 Generalized parabolic cylinder functions (`Azurite/Texts/DLMF/Chapter12/Section15.lean`, `Section15Large.lean`) — DONE 2026-12-31

Source: dlmf.nist.gov/12.15: one equation, the remark that it contains 12.2.4, and a reference to M. Faierman (1992), *Asymptotic Anal.* 5(6), 517–531, for "power series and asymptotic
expansions of a solution". The paper was not found; everything below is derived from the equation, so neither the normalization nor the form of the expansions is claimed to be Faierman's.
Real `λ > 0`, `κ = ν + 1/λ`. The series and the two asymptotic forms were checked numerically (mpmath).

| Item | Lean | Notes |
|---|---|---|
| 12.15.1 | `IsGW`, **`dlmf_12_15_1_series`** | `w_s = z^s∑c_{jk}z^{2j+k(λ+2)}`, `s = 0, 1`, `e(e − 1)c_{jk} = −κc_{j−1,k} + λ^{−2}c_{j,k−1}`; plane cut along `(−∞, 0]`, complex `ν`; Wronskian `1` |
| general solution | **`dlmf_12_15_1_general`** | connected open subsets of the cut plane |
| `λ = 2` is 12.2.4 | **`dlmf_12_15_1_two`** | the series are `u₁`, `u₂` at `a = −ν − ½` |
| `λ = 1`; `ν = −1/λ` | **`dlmf_12_15_1_one`**, **`dlmf_12_15_1_bessel`** | not in DLMF: Airy functions of `z − ν − 1`; cylinder functions of order `1/(λ + 2)` (10.13.3) |
| asymptotic form | **`dlmf_12_15_1_asymptotic`**, **`dlmf_12_15_1_asymptotic_explicit`** | 2.7.22. `f^{−¼}exp(−∫f^{½})(1 + O(x^{−½λ−1}))`; for `λ > 2` `x^{−¼λ}exp(−2x^{½λ+1}/(λ(λ+2)))(1 + O(x^{1−½λ}))` |
| the recessive solution | **`dlmf_12_15_1_recessive_unique`**, **`dlmf_12_15_1_recessive_sign`**, **`dlmf_12_15_1_recessive_two`**, **`dlmf_12_15_1_recessive_one`** | unique up to a factor; no zeros and decreasing modulus beyond the turning point; multiples of `D_ν(x)` (`λ = 2`) and `Ai(x − ν − 1)` (`λ = 1`) |
| not stated | | higher terms of the expansion; the connection coefficients from `w₀`, `w₁` to the recessive solution; eigenvalue problems (the paper's application) |

### §§12.16–12.21 — looked over 2027-01-01, nothing formalized

Source: dlmf.nist.gov/12.16 – 12.21 (V1.2.9).

| DLMF | Status |
|---|---|
| §12.16 Mathematical applications | prose and references, no equations |
| §12.17 Physical applications, 12.17.1–12.17.5 | not formalized (user, 2027-01-01). Separation of the Helmholtz equation in parabolic cylinder coordinates; the step from 12.17.5 to 12.2.2, 12.2.3 is `dlmf_12_2_1` |
| §12.18 Methods of computation | prose; design note in `docs/azfloat_plan.md`, "Planned: the functions of DLMF Chapter 12" |
| §12.19 Tables, §12.20 Approximations, §12.21 Software | references only |

Chapter 12 is complete apart from the items marked DEFERRED above.

## Chapter 13 Confluent Hypergeometric Functions

### §13.2 Definitions and Basic Properties (`Azurite/Texts/DLMF/Chapter13/Section2*.lean`, 14 files) — DONE 2027-01-01

Source: dlmf.nist.gov/13.2 (V1.2.9), 13.2.1–13.2.44. Functions: `kummerM` (13.2.2), `olverM` (`𝐌`, 13.2.3), `kummerUL a b w` (`U` on the surface of the logarithm, `z = eʷ`; 13.2.42, and its limit
in `b` for `b ∈ ℤ`), `kummerU a b z` (principal value, `kummerUL_log`). `ze^{±πi}` is `w ± πi`. Formulas are proved for `b ∉ ℤ` and extended by continuity in `b` (`eq_of_nonint`).

| DLMF | Lean | Notes |
|---|---|---|
| 13.2.1 | **`dlmf_13_2_1`** (`M`), `olverM_ode`, `kummerUL_ode`, **`dlmf_13_2_1_U`** (principal value) | the remark on the limit of the hypergeometric equation is not stated |
| 13.2.2–13.2.5 | **`dlmf_13_2_2`**, **`dlmf_13_2_i_entire`** (13.2.3), **`dlmf_13_2_4`**, **`dlmf_13_2_i_meromorphic`**, **`dlmf_13_2_5`**, **`dlmf_13_2_i_polynomial`** | `𝐌` is jointly continuous and holomorphic in each variable |
| 13.2.6 | **`dlmf_13_2_6`**, **`dlmf_13_2_6_unique`**, **`dlmf_13_2_6_principal`** | `kummerUL_expansion` is the whole expansion 13.7.3 for `\|ph z\| ≤ 3π/2 − δ`; `kummerUL_eq_integral` is 13.4.4 for `z > 0` |
| 13.2.7, 13.2.8, 13.2.10, 13.2.11 | **`dlmf_13_2_7`**, **`dlmf_13_2_7'`**, **`dlmf_13_2_7_polynomial`**, **`dlmf_13_2_8`**, **`dlmf_13_2_8'`**, **`dlmf_13_2_10`**, **`dlmf_13_2_11`** | the forms with `M` need `b`, resp. `1 − a − n`, `≠ 0, −1, −2, …` |
| 13.2.9 | **`dlmf_13_2_9`**, `kummerUL_logSeries` | derivative in `b` of 13.2.42, term by term |
| 13.2.12 | **`dlmf_13_2_12`** (`b ∉ ℤ`), **`dlmf_13_2_12_int`** (limit), **`dlmf_13_2_ii_entire`** | |
| 13.2.13–13.2.22 | **`dlmf_13_2_13`** … **`dlmf_13_2_22`** | `z → 0` in any sector `α ≤ ph z ≤ β`; only 13.2.19 needs the exclusion of `a = 0, −1, …` |
| 13.2.23 | **`dlmf_13_2_23`** | |
| 13.2.24, 13.2.25 | **`dlmf_13_2_24_25`** (sectors reduced by `δ`), **`not_numSat_edge`** | the closed sectors fail in general, see errata |
| 13.2.26–13.2.32 | **`dlmf_13_2_26`** … **`dlmf_13_2_32`** | `KummerPair` (fundamental pair) and `NumSatZero`; 27 and 29 are multiples of `U`, 28 by the recurrences of its coefficients |
| 13.2.33–13.2.38 | **`dlmf_13_2_33`** … **`dlmf_13_2_38`** | `wronskL` on the surface, `wronskL_log` for the cut plane, `dlmf_13_2_34_principal` |
| 13.2.39–13.2.44 | **`dlmf_13_2_39`** … **`dlmf_13_2_44`** | 13.2.41 and 13.2.43 with `𝐌 = M/Γ(b)`, so for every `b`; `dlmf_13_2_40_principal`, `dlmf_13_2_42_principal` |

Items deferred earlier for want of `U` that can now be done: 6.11.2, 6.11.3, 7.11.5, 8.5.3, 9.6.21, 10.16.6, 10.16.8, 10.39.6, 10.39.8 (by `kummerUL_unique`). Those with Whittaker functions
(8.5.5, 9.6.22, 2.11.29, 2.11.31) need §13.14 or §13.19.

