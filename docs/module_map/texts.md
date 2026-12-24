# Module map details: Formalized textbook content

The full entries behind the one-line rows of [`module_map.md`](../module_map.md).

<a id="texts-449"></a>
### `Theory/JordanCurve/Theorem`

**The Jordan curve theorem** `Azurite.JordanCurve.jordan_curve`: for a continuous injective `r : S¹ → ℝ²`, the complement of its image has exactly two connected components. Maehara's proof (Amer. Math. Monthly 1984) via the Brouwer fixed point theorem (`Theory/JordanCurve/Brouwer`, proven from the non-nullhomotopy of the circle through covering-space lifting; `Theory/JordanCurve/Arcs`, `Theory/JordanCurve/Counting`). **Third-party:** adapted from `jordan_pick` (<https://github.com/rkirov/jordan_pick>, commit b3c9b7c, Apache-2.0), ported to Azurite's toolchain with minimal imports; axioms `[propext, Classical.choice, Quot.sound]`. Used for Green's theorem (DLMF 1.6.44) on general regions via `Theory/JordanCurve/Interior`.

<a id="texts-450"></a>
### `Theory/JordanCurve/WindingNumber`

Closed piecewise-`C¹` paths `c : ℝ → ℂ` on `[a, b]` (`ClosedPiecewiseC1`: subdivision + `C¹` pieces), contour integral `∮_c f dz`, winding number `W_c(p) = (2πi)⁻¹ ∮ dz/(z − p)`: an integer (`exp (∮ dz/(z − p)) = 1`), locally constant off the curve (dominated convergence), constant on connected components of the complement, zero on unbounded components.

<a id="texts-451"></a>
### `Theory/JordanCurve/CauchyPompeiu`

The Cauchy–Pompeiu formula `∫ ∂̄g(p)/(p − z) dA(p) = −π g(z)` for `g : ℂ → ℂ` `C¹` with compact support (`dbar` = Wirtinger derivative); proof in polar coordinates around `z` (`Complex.integral_comp_polarCoord_symm`), the radial term by FTC on `(0, ∞)` and the angular term by periodicity.

<a id="texts-452"></a>
### `Theory/JordanCurve/Interior`

Interior/exterior of a closed curve in `ℂ` (`jordanInterior`/`jordanExterior`: unions of the bounded/unbounded complementary components, open). `IsJordanCurve` (continuous, injective on `[a, b)`, closed); the Jordan curve theorem transported from `Theory/JordanCurve/Theorem` (via `AddCircle.liftIco`, `AddCircle.homeomorphCircle`, `Arcs.circleHomeoSphere`, `Arcs.complexLIE`): the interior is the unique bounded component (nonempty, connected), the exterior the unique unbounded one. Winding number constant on the interior; `ClosedPiecewiseC1.IsPositivelyOriented` (`W = 1` on the interior), checkable at one point. Also `closure_jordanInterior_subset`, `jordanInterior_subset_closedBall`.

<a id="texts-453"></a>
### `Theory/JordanCurve/Orientation`

**Orientation of Jordan curves**: for a closed piecewise-`C¹` Jordan curve the winding number is `1` or `−1` on the interior (`exists_windingNumber_eq_one_or_neg_one`, `isPositivelyOriented_or_isNegativelyOriented`). Proof: a regular point of some piece (`exists_regular_point`); the winding numbers at `z₀ ± εiu` differ by a quantity tending to `1` (`tendsto_integral_jump`: rescaling `s = s₀ + ετ` and dominated convergence against `∫ dτ/(1 + τ²) = π`; other pieces contribute `O(ε)`), hence by exactly `1` (`exists_windingNumber_sub_eq_one`); one point is exterior. Reversal `ClosedPiecewiseC1.reverse` negates contour integrals and winding numbers, so every Jordan curve is positively oriented in one direction (`isPositivelyOriented_or_reverse`).

<a id="texts-454"></a>
### `Theory/JordanCurve/Green`

**Green's theorem for the winding number**: `∮_c g dz = 2i ∫ ∂̄g · W_c dA` for `C¹` `g` (Cauchy–Pompeiu + Fubini with the kernel integrability `integrable_kernel`, the curve is null `volume_curve`, bump-function cutoff for non-compact support); real form `∮ u dx + v dy = ∫ (∂ₓv − ∂ᵧu) W_c`; for positively oriented curves `∮ u dx + v dy = ∬_{interior} (∂ₓv − ∂ᵧu)` (`lineIntegralRe_eq_setIntegral_jordanInterior`). Feeds `dlmf_1_6_44`.

<a id="texts-455"></a>
### `Theory/CatalanIrrational/`

**The irrationality of Catalan's constant**, vendored: the import closure (489 files) of `OAI.InternalCatalan.catalan_irrational` from the OpenAI mathematics repository (<https://github.com/openai/math>, commit 4eaee87, family 005 "Catalan's constant is irrational", Apache-2.0), unchanged up to import paths, trailing whitespace and two deprecated lemma names; the upstream namespaces (`OAI`, `CatalanPNT`, `ZetaFivePNT`, …) are kept. `PNT/` is the weak prime number theorem (`θ(x) ~ x`) the proof uses, adapted upstream from the PrimeNumberTheoremAnd project (Kontorovich, Tao et al., commit c39a751); `ZetaFive/` seven supporting files; the other directories the determinant and energy estimates of the proof. First build ≈ 40 min at `-j 4` (cached afterwards). Entry point for Azurite: `Theory/Transcendental/CatalanIrrational`.

<a id="texts-456"></a>
### `Texts/DLMF/Chapter1/Section2`

- Formalization of the NIST *Digital Library of Mathematical Functions* (<https://dlmf.nist.gov>), one theorem `dlmf_C_S_N` per equation C.S.N, each a thin restatement of a Mathlib lemma (named in its docstring) or proven here; ledger `docs/dlmf_plan.md`. §1.2(i) Binomial coefficients, 1.2.1–1.2.9: `C(n, k) = n!/((n−k)! k!) = C(n, n−k)` (`Nat.choose_eq_factorial_div_factorial`, `Nat.cast_choose`, `Nat.choose_symm`), the binomial theorem (`add_pow`), `∑ C(n, k) = 2^n`, the vanishing alternating sum, the even-index sum `2^(n−1)` (proven from the two), the generalized `C(z, k)` for `z : ℂ` as Mathlib's `Ring.choose` with its three forms (falling product, `(−1)^k (−z)_k / k!`, `(−1)^k C(k − z − 1, k)`), Pascal's rule (`Ring.choose_succ_succ`), the hockey-stick sum `∑_{k ≤ m} C(z + k, k) = C(z + m + 1, m)` and the alternating sum `(−1)^m C(z − 1, m)` (both by induction). §1.2(ii) Finite series, 1.2.10–1.2.11: the arithmetic progression (`2 ∑ = 2na + n(n−1)d` in any commutative ring, the `/2` forms in a field of characteristic zero) and the geometric progression (`geom_sum_eq`). §1.2(iii) Partial fractions, 1.2.12–1.2.16: simple poles (`partialFractions_poly`, the polynomial identity `f = ∑ Aⱼ ∏_{k≠j} (X − αₖ)` by evaluation at the `n` poles, then `dlmf_1_2_13` with `Aⱼ = f(αⱼ)/∏_{k≠j}(αⱼ − αₖ)` and the existence form `dlmf_1_2_12`), an `n`-fold pole (`dlmf_1_2_15` with `Bⱼ = f^{(n−j)}(α)/(n−j)!` from the Taylor expansion `sum_taylor_eq`/`taylor_coeff`/`factorial_smul_hasseDeriv`, existence form `dlmf_1_2_14`), and mixed multiplicities (`dlmf_1_2_16` from Mathlib's `eq_quo_mul_prod_add_sum_rem_mul_prod` with the quotient shown to vanish by degrees). §1.2(iv) Means, 1.2.17–1.2.26: `arithMean`, `geomMean`, `harmMean`, the weights `IsWeights`, the weighted mean `weightedMean p a r` with the convention `M(r) = 0` for `r < 0` and a vanishing `aⱼ`; `M(r) → max` as `r → ∞` (a squeeze), `M(r) → min` as `r → −∞` (through the reciprocals), `M(1) = A`, `M(−1) = H` and `M(r) → G` as `r → 0` (the derivative of `log` of the weighted power sum at `0`) for the uniform weights. §1.2(v) Matrices, 1.2.27–1.2.37: `Matrix (Fin m) (Fin n) ℂ`, transpose, conjugate, Hermitian conjugate, scalar multiplication, the addition laws, the row-times-column rule, associativity, distributivity and `(AB)ᵀ = BᵀAᵀ` (all Mathlib restatements); 1.2.38–1.2.52: column and row vectors, the scalar product `⟨u, v⟩ = ∑ uᵢ v̅ᵢ = vᴴ u` with its conjugate symmetry, sesquilinearity and definiteness, orthogonality, the `ℓᵖ`, `ℓ¹`, `ℓ²`, `ℓ^∞` norms, conjugate exponents (`Real.HolderConjugate`), Hölder, Cauchy–Schwarz with its equality case, and the triangle inequality, through the bridge `toE` to `EuclideanSpace ℂ (Fin n)`. §1.2(vi) Square matrices, 1.2.53–1.2.69: the identity, diagonal (`Matrix.IsDiag`), real symmetric, Hermitian and tridiagonal matrices, the determinant in index form and the Leibniz formula (`Matrix.det_apply'`), the inverse (`A A⁻¹ = A⁻¹ A = I` for `det A ≠ 0`, uniqueness, cancellation and its failure for singular `A`), the linear system `A b = c` (unique solution `A⁻¹ c`; for `det A = 0` no solution or infinitely many, particular plus homogeneous), the trace and its linearity, `tr(AB) = tr(BA)`, the commutator, and the `ℓ²` operator norm (Mathlib's `Matrix.l2_opNorm_def`) as the maximum of `‖Ax‖/‖x‖` and of `‖Ax‖` on the unit sphere (attained by compactness), with `‖AB‖ ≤ ‖A‖ ‖B‖` and the triangle inequality; 1.2.70–1.2.77: eigenpairs (`Module.End.HasEigenvector (toLin' A)`), eigenvalues as roots of `det(A − λI) = 0` and of the characteristic polynomial, `IsNonDefective` (n linearly independent eigenvectors) ⇔ diagonalizable `Λ = S⁻¹ A S` with the columns of `S` as eigenvectors and the multiplicities as counts of equal diagonal entries, `det A = ∏ λᵢ` and `tr A = ∑ λᵢ` (through the similarity, and for every `A` via `charpoly.roots`), the matrix exponential series (`NormedSpace.exp`, in norm and entrywise) and `det(exp A) = exp(tr A)`, for non-defective `A` through the diagonalization and for every square matrix by Jacobi's formula along `t ↦ exp(tA)` (`det` as a continuous multilinear map of the rows, `d/dt det(exp(tA)) = tr(A) det(exp(tA))`, so `det(exp(tA)) exp(−t tr A)` is constant).

<a id="texts-457"></a>
### `Texts/DLMF/Chapter1/Section3`

- DLMF §1.3 Determinants, Linear Operators, and Spectral Expansions. §1.3(i) Determinants: elementary properties, 1.3.1–1.3.7 and the prose: the `2 × 2` and `3 × 3` determinants, `minor`/`cofactor` (the transpose of `Matrix.adjugate`), expansion by a row (`Matrix.det_succ_row`), the row/column operations (interchange changes sign, identical rows give `0`, a factor `μ`, adding `μ` times another row), `det Aᵀ = det A`, `det A⁻¹ = 1 / det A`, `det(AB) = det A det B`, and the determinant of upper/lower triangular (`Matrix.IsUpperTriangular`) and diagonal matrices as the product of the diagonal; Hadamard's inequality 1.3.8–1.3.10 for real matrices (`det A² ≤ ∏ⱼ ∑ₖ aⱼₖ²`, by Gram–Schmidt on the rows: `det A = ± ∏ ⟪eᵢ, aᵢ⟫` and Cauchy–Schwarz; equality iff the rows are orthogonal or one vanishes). §1.3(ii) Special determinants, 1.3.11–1.3.14: alternants, the Vandermonde determinant (`Matrix.det_vandermonde`), the Cauchy determinant `det [1/(aⱼ − bₖ)]` (proven by row and column operations and induction), the circulant (`∏ₖ ∑ₘ aₘ ωₖ^m` over the `n`-th roots of unity, by the eigenvector columns `(ωₖ^i)` and the Vandermonde matrix) and Krattenthaler's formula 1.3.16–1.3.17 (induction on `n` through the polynomial in `xₙ`, leading coefficient by column operations). §1.3(iii) Infinite determinants, 1.3.18–1.3.19: `Dₙ[a]`, convergence of `D_∞[a]`, Hill's type (`∑ |a_{j,k} − δ_{j,k}| < ∞`) and von Koch's theorem that Hill-type determinants converge (principal-minor expansion `det (1 + B) = ∑_S det B_S`, the bound `|det M| ≤ ∏ⱼ ∑ᵢ |Mᵢⱼ|`, and the summability of `∏_{j ∈ S} rⱼ` over finite `S ⊆ ℤ`). §1.3(iv) Matrices as linear operators, 1.3.20–1.3.21 and the prose: linearity, the adjoint `A* = Aᴴ` (unique; `Aᵀ` for real `A`), self-adjointness of Hermitian and real symmetric matrices, real eigenvalues and spectrum, the spectral theorem in DLMF form (orthonormal eigenvector columns, `S⁻¹ = Sᴴ`, `SᴴAS = [λᵢδᵢⱼ]`, orthogonal `S` in the real case), simultaneous orthonormal eigenvectors of commuting self-adjoint matrices, the orthonormal expansion `u = ∑ ⟨u, aᵢ⟩ aᵢ` and Parseval's equality.

<a id="texts-458"></a>
### `Texts/DLMF/Chapter1/Section4Olver`

DLMF §1.4(v), Olver (1997b) §11 exercises: variation of a holomorphic function along a piecewise-`C¹` path (§11.5) and its supremum characterization (Ex. 11.4), `𝒱(e^{iz})` along three paths (Ex. 11.3), `𝒱{sin²(nπx)} = 2|n|` and `𝒱{∫₀ˣ (t − 1)e^{−t} dt} = 2/e` (Ex. 11.2 (i), (iv)).

<a id="texts-459"></a>
### `Texts/DLMF/Chapter1/Section4`

- DLMF §1.4 Calculus of One Variable. §1.4(i) Monotonicity: nondecreasing, increasing, nonincreasing and decreasing functions as Mathlib's `MonotoneOn`, `StrictMonoOn`, `AntitoneOn`, `StrictAntiOn`, monotonic and strictly monotonic functions. §1.4(ii) Continuity, 1.4.1–1.4.3 and the prose: one-sided continuity `f(c±) = f(c)` and its `ε`–`δ` form, continuity at a point, `C(a, b)` and `C[a, b]`, removable singularities (the example `(sin x)/x` at `0`), simple discontinuities, and piecewise continuous functions (the unit step). §1.4(iii) Derivatives, 1.4.4–1.4.15: the derivative as a limit, sum/product/quotient rules, higher derivatives and `Cⁿ(I)`, `C^∞(I)`, the chain rule, `f'(c) = 0` at extrema, the mean value theorem and the sign of `f'`, Leibniz's formula, Faà di Bruno in DLMF's multiplicity form (sum over `m₁ + 2m₂ + ⋯ + nmₙ = n`, indexed by partitions and literally by tuples; also Mathlib's ordered-partition form and `n = 2, 3`), and L'Hôpital's rule in the `0/0` case and the `∞/∞` case (proven here via Cauchy's mean value theorem). §1.4(iv) Indefinite integrals, 1.4.16–1.4.17: antiderivatives up to an additive constant, integration by parts (indefinite and definite), `∫ xⁿ = xⁿ⁺¹/(n + 1)` and `∫ x⁻¹ = ln|x|`. §1.4(v) Definite integrals, 1.4.18–1.4.23: Riemann sums over tagged partitions and the Riemann integral (`HasRiemannIntegral`, unique), proven to exist and equal Mathlib's `∫ x in a..b, f x` for bounded functions continuous off a finite set (so for continuous and piecewise continuous functions), linearity, orientation and additivity, improper integrals at `±∞` and at a singular endpoint (agreeing with the Lebesgue integral for integrable `f`), and absolute convergence implying convergence; Stieltjes measures (Mathlib's `StieltjesFunction.measure`, Lebesgue measure as `dx`), Riemann–Stieltjes sums converging to `∫ f α'` for `C¹` `α`, absolutely continuous measures `dα = w dx` (1.4.23_1–1.4.23_2, `withDensity`), Heaviside jumps giving Dirac measures, and mixed measures `w dx + ∑ wₙ δ(x − xₙ)` (1.4.23_3); Cauchy principal values 1.4.24–1.4.25 (agreeing with the integral when it exists; `⨍ dx/x = 0`, `⨍ x dx = 0`), the fundamental theorem of calculus, change of variables, the first and second mean value theorems, Cauchy's formula for repeated integrals 1.4.31 (by induction with integration by parts), square-integrable functions (`MemLp f 2`), and functions of bounded variation 1.4.33–1.4.34 with Olver (1997b) §11.2–11.5: `𝒱_{a,b}(f)` is Mathlib's `eVariationOn`, Jordan decomposition `dlmf_1_4_v_jordan`, `olver_11_02`/`dlmf_1_4_34` (`𝒱 = ∫ ‖f'‖` on compact, open, half-infinite and whole-line intervals, `E`-valued; no Mathlib counterpart), Olver Ex. 11.1 (incl. `𝒱(|f|) = 𝒱(f)` for continuous `f`) and Ex. 11.2 (ii)–(iii) (the other exercises in `Section4Olver`). §1.4(vi) Taylor's theorem 1.4.35–1.4.37 (Lagrange and integral remainders for `f ∈ C^{n+1}[a, b]`, `taylorSum`); §1.4(vii) maxima and minima (second-derivative test, extrema on `[a, b]`); §1.4(viii) convex functions 1.4.38 (`ConvexOn`, `f'' ≥ 0` criterion, tangent-line criterion `convexOn_iff_tangent_le`).

<a id="texts-460"></a>
### `Texts/DLMF/Chapter1/Section5`

DLMF §1.5 Calculus of Two or More Variables. §1.5(i) Partial derivatives: continuity 1.5.1–1.5.2 (`f : ℝ → ℝ → ℝ` via `uncurry`), piecewise continuity in each variable, `partialX`/`partialY` 1.5.3–1.5.5, continuous differentiability ⇔ `C¹` and twice-continuous ⇔ `C²` (from continuous partials, `hasStrictFDerivAt_uncurry_coprod`), symmetry of mixed partials 1.5.6, chain rules 1.5.7–1.5.9, implicit function theorem with `g' = −F_x/F_y`. §1.5(ii) Coordinate systems: polar, cylindrical and spherical representations 1.5.10/1.5.14/1.5.16, polar partials 1.5.11–1.5.12, Laplacians in polar 1.5.13, cylindrical 1.5.15 and spherical 1.5.17 coordinates. §1.5(iii) Taylor's theorem 1.5.18 (Peano remainder, `(λ∂x + μ∂y)^k`) and the second-derivative test 1.5.19–1.5.21; §1.5(iv) Leibniz's rule 1.5.22 (variable limits, rectangle conditions) and for infinite integrals 1.5.23–1.5.24 (uniform convergence). §1.5(v) multiple integrals: double Riemann sums 1.5.25–1.5.27 (limit = Lebesgue double integral for continuous and for piecewise continuous `f`, `IsPiecewiseContinuousRect`), `f*` 1.5.28–1.5.29 (Riemann form proven for regions between graphs), regions between graphs 1.5.30–1.5.34, change of order 1.5.35, infinite double integrals 1.5.36 (Fubini), triple integrals 1.5.37. §1.5(vi) Jacobians 1.5.38–1.5.41 (polar `r`, spherical `ρ² sin θ`, = determinants of derivatives) and change of variables 1.5.42–1.5.43 (one-to-one off a null set).

<a id="texts-461"></a>
### `Texts/DLMF/Chapter1/Section6`

DLMF §1.6 Vectors and Vector-Valued Functions. §1.6(i) Vectors on `Fin 3 → ℝ`: dot product, Euclidean magnitude `vnorm` and angle `vangle` (via `EuclideanSpace`), unit vectors, cross products 1.6.7–1.6.9 (formal determinant, `‖a × b‖ = ‖a‖ ‖b‖ sin θ`, right-hand-rule normal), parallelogram area and parallelepiped volume, triple products 1.6.10–1.6.11. §1.6(ii) alternative notations: summation convention, `unitE`, Levi-Civita symbol `leviCivita` (= permutation sign), `εε = δδ − δδ`, cross product and volume via `ε`. §1.6(iii) vector-valued functions: `pd`, `grad3`, `div3`, `curl3` (Levi-Civita form), `lap3`, `vlap3`, and the identities 1.6.23–1.6.34 (first-order at a point; second-order for `C²` fields via symmetry of second derivatives). §1.6(iv) paths: length (= total variation), path and line integrals, reparametrization 1.6.39–1.6.41, gradient theorem 1.6.42, Green's theorem for rectangles, for regions between two `C¹` graphs, and (`dlmf_1_6_44`, `dlmf_1_6_44_nhds`) for the region bounded by any positively oriented closed piecewise-`C¹` curve with fields `C¹` on an open set containing `S ∪ C` (`planeInterior` = bounded complementary components); for simple closed curves with no orientation hypothesis (`dlmf_1_6_44_simple`, `dlmf_1_6_44_simple_or_reverse`: winding number `±1`, Jordan curve theorem), with area formulas.

<a id="texts-462"></a>
### `Texts/DLMF/Chapter1/Section6JordanBrouwer`

DLMF §1.6(v) support, Jordan–Brouwer separation (topological half, after Lima): a connected set locally separating into two sides has at most two complementary components, each with frontier the set; local graphs and regular level sets (implicit function theorem); in normed spaces of dimension ≥ 2 a unique unbounded component.

<a id="texts-463"></a>
### `Texts/DLMF/Chapter1/Section6Surfaces`

DLMF §1.6(v) Surfaces and Integrals over Surfaces (companion to `Section6`). Parametrized surfaces `Φ : ℝ × ℝ → ℝ³`, tangent vectors `T_u`, `T_v` (1.6.46–1.6.47), smoothness and the normal `T_u × T_v`, area 1.6.48–1.6.49 and its independence of the parametrization (`T_u × T_v` scales by the Jacobian of the change of parameters), sphere 1.6.50, graphs 1.6.51, surfaces of revolution 1.6.52–1.6.53, surface and flux integrals 1.6.54–1.6.55, orientation and 1.6.56. Stokes's theorem 1.6.57 for a surface parametrized over a region bounded by a positively oriented closed piecewise-`C¹` curve (pull-back to Green 1.6.44). Gauss's theorem 1.6.58 and Green's volume identities 1.6.59–1.6.60 for boxes (Mathlib's divergence theorem on boxes); general regions in `Section6Gauss`.

<a id="texts-464"></a>
### `Texts/DLMF/Chapter1/Section6Gauss`

DLMF 1.6.58–1.6.60 for a bounded region `V` bounded by a closed piecewise smooth surface `S` (`ClosedSurface`: pieces over Green regions with cancelling boundary curves). Solid-angle winding number `W_S`; `∬_S F · dS = ∭ (∇ · F) W_S` for compactly supported `C¹` `F`, via the Newton kernel identity (3D polar coordinates), the Newton field `K ⋆ ψ` with divergence `ψ`, the Poincaré lemma (divergence-free ⇒ curl), Stokes 1.6.57 on each piece, Fubini and mollification. With the outward orientation expressed as `W_S = 1_V` a.e. (`BoundsOutward`): Gauss `dlmf_1_6_58_general` and Green's volume identities `dlmf_1_6_59_general`, `dlmf_1_6_60_general` for fields `C¹`/`C²` near `V̄ ∪ S`.

<a id="texts-465"></a>
### `Texts/DLMF/Chapter1/Section6GaussExamples`

The general Gauss theorem exercised on a box and a sphere. Rectangles as Green regions (boundary path, interior = open rectangle, positive orientation via the winding-number Green theorem); the box as six affine faces with cancelling edges, its flux equal to Mathlib's box flux and its solid angle `1`/`0` (cut-off point source + Mathlib's box divergence theorem); the solid angle of any closed surface is continuous, locally constant and constant on connected sets off the surface, and decays like `R⁻²`; the sphere as one spherical-coordinate chart (poles + doubled meridian), solid angle `1` on the ball and `0` outside. `Box3.gauss`, `Sphere3.gauss` derive the divergence theorem for the box and the ball from `dlmf_1_6_58_general`.

<a id="texts-466"></a>
### `Texts/DLMF/Chapter1/Section6GaussOrientation`

The orientation hypothesis of DLMF 1.6.58–1.6.60 from geometry: if `V` is bounded with `frontier V = S`, connected interior and exterior, and one exterior-to-interior segment crosses `S` once against the normal, then the solid angle is `1_V` a.e. Inverse function theorem + change of variables at the crossing (the solid angle jumps by `1`), decay outside, null surface; Gauss and Green's identities for such outward boundaries.

<a id="texts-467"></a>
### `Texts/DLMF/Chapter1/Section7`

DLMF §1.7 Inequalities. §1.7(i) Finite Sums: Cauchy–Schwarz (via Lagrange's identity), Hölder and Minkowski, each with its equality case (stated exactly, plus DLMF's wording for `b ≠ 0`) and converse; reverse Minkowski for `0 < p < 1`. §1.7(ii) Integrals: the same three inequalities for integrals over `(a, b)` with endpoints in `[−∞, +∞]` (proved for arbitrary measures), equality iff `A f = B g` almost everywhere (everywhere on `(a, b)` for continuous functions), reverse Minkowski. §1.7(iii) Means: `H ≤ G ≤ A`, `min ≤ M(r) ≤ max`, monotonicity of `M(r)` (extended to `r = 0`), all with equality cases. §1.7(iv): Jensen's inequality on `[0, 1]` for a convex function on an open interval (supporting lines), `exp ∫ ln f ≤ ∫ f` with its equality case.

<a id="texts-468"></a>
### `Texts/DLMF/Chapter1/Section8`

DLMF §1.8 Fourier Series. §1.8(i): coefficients `aₙ`, `bₙ`, `cₙ` (linked to Mathlib's `fourierCoeffOn`), even/odd functions, pointwise Fourier series under summable coefficients, Parseval in all four forms, uniqueness, decay `o(n⁻ᵐ)` by integration by parts, Lebesgue constants and `Lₙ ∼ (4/π²) ln n`, Riemann–Lebesgue. §1.8(ii): Dirichlet's convergence theorem (partial sums → `½f(x−) + ½f(x+)`) and non-uniformity at jumps. §1.8(iii): term-by-term integration (1.8.12) and differentiation for periodic `C²` functions.

<a id="texts-469"></a>
### `Texts/DLMF/Chapter1/Section8Poisson`

DLMF §1.8(iv) Poisson's summation formula: 1.8.14 under DLMF's hypotheses (`f ∈ C²`, `f`, `f″` integrable), the 1.14.1 form of its integral, 1.8.15 for continuous integrable functions of bounded variation on `[0, ∞)` (through Jordan's test for the Dirichlet kernel), and the theta transformation 1.8.16.

<a id="texts-470"></a>
### `Texts/DLMF/Chapter1/Section10Laurent`

DLMF §1.10(iii) Laurent Series: Cauchy formula on an annulus, Laurent coefficients and their independence of the radius, Laurent expansion as a doubly-infinite series with uniform convergence on compacts, classification of isolated singularities (removable, poles, essential), removability from a limit, residues, meromorphic functions, singularities at infinity.

<a id="texts-471"></a>
### `Texts/DLMF/Chapter1/Section10Picard`

DLMF §1.10(iii) Picard's theorem: Schottky along circles, maximum principle on annuli, omitted values exclude essential singularities; great Picard (at most one omitted value; every other value taken infinitely often), little Picard; meromorphic functions with infinitely many poles have an essential singularity at ∞.

<a id="texts-472"></a>
### `Texts/DLMF/Chapter1/Section10Multivalued`

DLMF §1.10(vi) Multivalued Functions: branches and branch points, `√z` branches on the two cut planes, `(1 − z)^α (1 + z)^β` on the cut plane with branch points `±1`, continuation around closed curves multiplying by `e^{2πi𝒩(C,1)α} e^{2πi𝒩(C,−1)β}`; continuous logarithm lifts along closed curves.

<a id="texts-473"></a>
### `Texts/DLMF/Chapter1/Section10ContourIntegrals`

DLMF §1.10(viii) Functions Defined by Contour Integrals: analyticity of parameter integrals with differentiation under the integral sign (finite segments; infinite or singular endpoints under uniform convergence on compacts), the tail criterion 1.10.19 and the M-test.

<a id="texts-474"></a>
### `Texts/DLMF/Chapter1/Section9`

DLMF §1.9 Calculus of a Complex Variable. §1.9(i) Complex Numbers: Cartesian and polar forms, the principal phase by quadrant (via `arctan`), phases as a predicate (`IsPhase`) with the principal value and its jump on `(−∞, 0)`, conjugation, arithmetic, moduli, phase rules (general phases, principal values up to `2nπ`, counterexamples), binomial powers, De Moivre, triangle inequality. §1.9(ii): ε–δ continuity, point sets (limit points, polygonal connectedness of domains, boundary points, regions), the derivative as a limit, Cauchy–Riemann and its converse from continuous partials, analyticity, harmonicity of `ℜf`, `ℑf` in Cartesian and polar form.

<a id="texts-475"></a>
### `Texts/DLMF/Chapter1/Section9CauchyJordan`

DLMF 1.9.29–31 under DLMF's hypotheses (simple closed contour, `f` continuous on the closed region, analytic inside): smooth uniform approximation, Lipschitz smooth cutoff by convolution, Green's theorem with winding numbers, Minkowski area bound for neighbourhoods of piecewise-`C¹` curves.

<a id="texts-476"></a>
### `Texts/DLMF/Chapter1/Section9Conformal`

DLMF §1.9(iv) Conformal Mapping: extended plane as `OnePoint ℂ` with the disks `S_r` around `∞`, arithmetic with `∞` as limits, analyticity and derivative at `∞`, preservation of signed tangent angles, linear and bilinear (Möbius) transformations (pole/∞ values and limits, derivative, inverse, homeomorphism of `ℂ ∪ {∞}`, conformality), cross ratio invariance and limiting forms, extended to all of `ℂ ∪ {∞}` via homogeneous coordinates.

<a id="texts-477"></a>
### `Texts/DLMF/Chapter1/Section9Integration`

DLMF §1.9(iii) Integration: arcs and contours, contour integrals (1.9.28, with infinite contour integrals as limits), Jordan curve theorem with common frontier, Cauchy's theorem and integral formulas (1.9.29–31, homology form via winding numbers and Green), Liouville, winding number (1.9.32), mean value property (1.9.33), Poisson integral with harmonicity and boundary values (1.9.34).

<a id="texts-478"></a>
### `Texts/DLMF/Chapter1/Section9PowerSeries`

DLMF §1.9(vi) Power Series: radius and circle of convergence (convergence, divergence, uniform convergence, analytic sum), Taylor coefficients (1.9.48), Cauchy–Hadamard (1.9.49), sums and Cauchy products (1.9.50–52), reciprocal, logarithm and complex powers of a power series by coefficient recursions (1.9.53–62), term-by-term differentiation (1.9.63).

<a id="texts-479"></a>
### `Texts/DLMF/Chapter1/Section9Series`

DLMF §1.9(v) Infinite Sequences and Series: convergence via real and imaginary parts, series convergence by partial sums, absolute convergence, root and ratio tests, pointwise and uniform convergence (1.9.46–47), Weierstrass M-test, doubly-infinite series (convergent, and uniformly convergent, iff both halves are).

<a id="texts-480"></a>
### `Texts/DLMF/Chapter1/Section11`

DLMF §1.11 Zeros of Polynomials. §1.11(ii) Elementary properties: `n` zeros with multiplicity, real zeros of monic odd/even-degree polynomials, Descartes' rule of signs with the parity statement (not in Mathlib), example 1.11.8, reciprocal zeros, discriminant 1.11.9 (Mathlib's Sylvester-matrix `discr` = `aₙ^{2n−2} ∏_{j<k}(zⱼ − zₖ)²`), Vieta 1.11.10.

<a id="texts-481"></a>
### `Texts/DLMF/Chapter1/Section12`

DLMF §1.12 Continued Fractions, §1.12(i)–(ii): `C_n(w)`, convergents `Cₙ = Aₙ/Bₙ`, canonical numerators/denominators and their recurrences, the determinant formula and its consequences (1.12.7–14), equivalence transformations (1.12.15–17), series as continued fractions (1.12.18–19), fractional transformations (1.12.20–21).

<a id="texts-482"></a>
### `Texts/DLMF/Chapter1/Section13`

DLMF §1.13(i) Existence of Solutions: `w″ + f w′ + g w = 0` on a simply-connected domain — existence and uniqueness by Picard iteration along polygonal chains, fundamental pairs (1.13.2–3), the Wronskian (1.13.4, `n`-argument form), Abel's identity (1.13.5, also for `n`th-order equations via Jacobi's formula), and the equivalences 1.13.6.

<a id="texts-483"></a>
### `Texts/DLMF/Chapter1/Section13Change`

DLMF §1.13(iv) Change of Variables: the point at infinity (1.13.11–12), elimination of the first derivative by changing the dependent (1.13.13–15) or independent (1.13.16–17) variable, the Liouville transformation and Schwarzian derivative (1.13.18–20), Cayley's identities (1.13.21–22).

<a id="texts-484"></a>
### `Texts/DLMF/Chapter1/Section13SturmLiouville`

DLMF §1.13(viii) Sturm–Liouville and Liouville forms: Sturm–Liouville equation and boundary conditions (1.13.26–28), eigenvalues/eigenfunctions, the Liouville transformation (1.13.29–31) with global inverse `x(t)`, identical eigenvalues, equal zero counts, and transformed boundary conditions (un-mixed; periodic under matching endpoint data).

<a id="texts-485"></a>
### `Texts/DLMF/Chapter1/SetPartitionCount`

The number of set partitions of `Fin n` (Mathlib's `OrderedFinpartition n`) with block-size multiset `s` is `Multiset.bell s` (`cnt_eq_bell`, the counting interpretation Mathlib leaves as a TODO): block sizes `sizes`, the recursion `cnt_succ` from `OrderedFinpartition.extendEquiv` (new singleton block, or one block grown by one), the weight `wt M s = ∏ (j!)^{mⱼ} mⱼ!` with `cnt n s * wt = n!`; Faà di Bruno's formula regrouped as a sum over `Nat.Partition n` weighted by `Multiset.bell` (`iteratedDeriv_comp_eq_sum_partition`), and `bell_cast_eq`.

<a id="texts-486"></a>
### `Texts/DLMF/Chapter2/Section4Coalescing`

DLMF §2.4(v) coalescing saddle points (Chester–Friedman–Ursell): the cubic change of variable 2.4.18 as data, saddle points ↔ roots of `w² + 2aw + b`, coalescence ↔ `b = a²`, `f = q dt/dw` analytic at the saddle points and their confluence, the transformed integrals 2.4.19 and 2.4.21 (Airy-type kernel).

<a id="texts-487"></a>
### `Texts/DLMF/Chapter2/Section4CoalescingExists`

DLMF §2.4(v): existence of the cubic change of variable 2.4.18 for one value of the parameter, at the confluence (cube root), at a simple saddle point with a prescribed critical point (composition of analytic square roots and a local inverse), and for two separated saddle points with a common cubic.

<a id="texts-488"></a>
### `Texts/DLMF/Chapter2/Section4LaplaceMethod`

DLMF §2.4(iii) Laplace's method for contour integrals: the hypotheses (a)–(c) as `LaplaceContour`, the expansion 2.4.12 with coefficients `bₛ = gₛ/μ` and principal branches under 2.4.13, via the substitution `w = (t − a)P(t)^{1/μ}`, the ray deformation, Watson's lemma along the ray and exponentially small arc and tail.

<a id="texts-489"></a>
### `Texts/DLMF/Chapter2/Section4Saddle`

DLMF §2.4(iv) saddle points: the subdivision 2.4.14 at an interior simple saddle point into two integrals of the form 2.4.10 (directions `ω`, `ω + π`, branches `ω₀`, `ω₀ − 2π`), the coefficient relation `b⁻ₛ = (−1)^{s+1}b⁺ₛ`, the expansion 2.4.15 with the even terms doubled, `b₀` of 2.4.16, and the remark on `p′(t₀) ≠ 0`.

<a id="texts-490"></a>
### `Texts/DLMF/Chapter2/Section5Continuation`

DLMF §2.5(ii), 2.5.25–2.5.28: the meromorphic continuation of `𝓜f₁` to `ℂ` with simple poles `−αₛ` and principal parts `aₛ/(z + αₛ)` (explicit formula on `ℜz > −ℜα_N`, glued over `N`), the extended `𝓜f = 𝓜f₁ + 𝓜f₂` on `ℜz < b`, the continuation of `𝓜h₂` for `κ = 0` (poles `βₛ`, principal parts `−bₛ/(z − βₛ)`, by `t ↦ 1/t`) and `𝓜h = 𝓜h₁ + 𝓜h₂`. Generic gluing lemma for analytic functions along an exhaustion.

<a id="texts-491"></a>
### `Texts/DLMF/Chapter2/Section5Example`

DLMF §2.5(i) Example 2.5.8–2.5.16, the parts not needing Bessel functions: `𝓜f(1−z) = π/sin(πz)` (2.5.9), the residue of `x^{−z}G(z)` at a double pole with Laurent data `a/(z−n)² + b/(z−n)` (2.5.11, giving 2.5.11–2.5.13 once the coefficients are known) and the odd-term reindexing 2.5.15 → 2.5.16. Deferred: `J_ν`, its transform 2.5.10, the explicit coefficients and expansions, and complex Stirling 2.5.14.

<a id="texts-492"></a>
### `Texts/DLMF/Chapter2/Section5Expansion`

DLMF §2.5(ii), 2.5.32–2.5.36: `G_{jk}(z) = 𝓜f_j(1 − z) 𝓜h_k(z)`, the Parseval representation of `I_{jk}` (2.5.33), the shift of the line of integration to the right across finitely many poles under the decay condition 2.5.34 (`lineIntegral_shift`, `dlmf_2_5_35`), and the Riemann–Lebesgue estimate `E_{jk}(x) = o(x^{−q})` (2.5.36).

<a id="texts-493"></a>
### `Texts/DLMF/Chapter2/Section5Laplace`

DLMF §2.5(iii) Laplace transforms with small parameters, 2.5.37–2.5.40: the hypotheses (`LaplaceSmallSetup`: 2.5.18 at `+∞`, `h = O(t^c)` at `0+` with `c > −1`), `ζ ℒh(ζ) = I₁(1/ζ) + I₂(1/ζ)` with `I_j(x) = ∫₀^∞ e^{−t} h_j(xt) dt`, and the Parseval representations `I_j(x) = (2πi)⁻¹ ∫_{p_j} x^{−z} Γ(1 − z) 𝓜h_j(z) dz` (`−c < p₁ < 1`, `p₂ < min(1, ℜβ₀)`). Also `𝓜e^{−t} = Γ`, and the elementary bound `\|Γ(s)\| ≤ Γ(ℜs + k)/\|ℑs\|^k` with integrability of `Γ` on vertical lines.

<a id="texts-494"></a>
### `Texts/DLMF/Chapter2/Section5LaplaceExample`

DLMF §2.5(iii) Example, 2.5.46–2.5.47: `h(t) = 1/(1+t)` satisfies the hypotheses (`κ = 0`, `βₛ = s + 1`, `bₛ = (−1)^s`, `c = 0`); the continued `𝓜h₁ + 𝓜h₂ = π csc(πz)` on `ℂ ∖ ℤ` by the identity theorem; the double-pole residues `res_{z=k}[−ζ^{z−1}Γ(1−z)π csc(πz)] = (−ln ζ + ψ(k)) ζ^{k−1}/(k−1)!` (via `Γ(z)Γ(1−z) = π csc(πz)`, the Laurent factor `GammaNum` and its derivative `ψ(k)`·value) and `res_{z=1}[−ζ^{z−1}Γ(1−z)𝓜h₂(z)] = (−ln ζ − γ) − 𝓜h₁(1)`. Residues of `A(z)/(z−n)²` and additivity of residues.

<a id="texts-495"></a>
### `Texts/DLMF/Chapter2/Section5LaplaceExpansion`

DLMF §2.5(iii), 2.5.42–2.5.43: continuations of `𝓜h₂` (`MellinH₂Cont`, both cases of 2.5.27 qualify), the shift of `I₂` to `ℜz = ρ ∈ (1, 2)` across the poles with `ℜz ≤ 1` (2.5.42), the full expansion `ℒh(ζ) = ∑ res[−ζ^{z−1}Γ(1−z)𝓜h₁] + ∑ res[−ζ^{z−1}Γ(1−z)𝓜h₂] + (2πi)⁻¹∫_{L} ζ^{z−1}Γ(1−z)𝓜h(z) dz` (2.5.43), and the remainder `O(ζ^{L−1})` as `ζ → 0+`.

<a id="texts-496"></a>
### `Texts/DLMF/Chapter2/Section5LaplaceGrowth`

DLMF §2.5(iii): polynomial growth on vertical strips of the continued Mellin transforms (`StripData` instances): `𝓜h₁` is bounded; the entire continuation of `𝓜h₂` (`κ ≠ 0`) is `O((1 + \|w\|)^k)` after `k` integrations by parts; the meromorphic continuation (`κ = 0`, `mellinTrunc₂ContZero`) is bounded for `\|ℑz\|` large.

<a id="texts-497"></a>
### `Texts/DLMF/Chapter2/Section5LaplaceResidues`

DLMF §2.5(iii), 2.5.44: residues of `−ζ^{z−1} Γ(1 − z) A(z)` at the poles `n + 1` of `Γ(1 − z)` (`(−ζ)^n/n! · A(n+1)`) and at simple poles `β` of `A` (`b Γ(1 − β) ζ^{β−1}`), and the explicit expansion `ℒh(ζ) = ∑ bₙ Γ(1 − βₙ) ζ^{βₙ−1} + ∑ ((−ζ)^n/n!) 𝓜h(n + 1) + O(ζ^{L−1})` for `κ = 0` and no `βₙ` a positive integer.

<a id="texts-498"></a>
### `Texts/DLMF/Chapter2/Section5LaplaceShift`

DLMF §2.5(iii), 2.5.41: `I₁(x) = 𝓜h₁(1) x^{−1} + (2πi)⁻¹ ∫_{ρ} x^{−z} Γ(1 − z) 𝓜h₁(z) dz`, `1 < ρ < 2`. Residues of `A(z)/(z − n) + g(z)`; the Laurent data of `Γ` at `−m` (`GammaNum`, residue `(−1)^m/m!`); uniform bounds `\|Γ(σ + iy)\| ≤ M/\|y\|^k` on strips; `\|𝓜h₁(z)\| ≤ ∫₀¹ t^{a−1}\|h\|` for `ℜz ≥ a > −c`.

<a id="texts-499"></a>
### `Texts/DLMF/Chapter2/Section5LaplaceStrip`

DLMF §2.5(iii): the generic contour shift of `(2πi)⁻¹ ∫ x^{−z} Γ(1 − z) G(z) dz` across a strip, for `G` analytic off a set of poles with finitely many in each strip and polynomially bounded (`StripData`, `shift_Gamma_mul`), with isolating radii for the residues; residue algebra (`residue_congr`, `residue_const_mul`, independence of the radius).

<a id="texts-500"></a>
### `Texts/DLMF/Chapter2/Section5Oscillatory`

DLMF §2.5(ii), 2.5.27 for `κ ≠ 0`: `∫₁^∞ t^w e^{iκt^p} dt` continues to an entire function by iterated integration by parts (`oscInt_eq_succ`, `oscEntire`), and `𝓜h₂` continues to an entire function (`mellinTrunc₂Cont`, `dlmf_2_5_27_ne`); both cases combined in `HandelsmanLewSetup.exists_mellinTrunc₂_cont`.

<a id="texts-501"></a>
### `Texts/DLMF/Chapter2/Section5Truncation`

DLMF §2.5(ii) Extensions, 2.5.17–2.5.24 and 2.5.29–2.5.31: the hypotheses of Handelsman and Lew (`HandelsmanLewSetup`), the truncations `f₁, f₂, h₁, h₂` at `t = 1`, Table 2.5.1 (half-planes of convergence and analyticity of their Mellin transforms), Table 2.5.2 (domains `D_{jk}` of `G_{jk}`), `I = ∑ I_{jk}` and `I₂₁(x) = 0` for `x ≥ 1`.

<a id="texts-502"></a>
### `Texts/DLMF/Chapter2/Section6`

DLMF §2.6(i) Distributional Methods, Divergent Integrals: `S(x) = ∫₀^∞ dt/((1+t)^{1/3}(x+t))` and its convergence (2.6.1), the binomial expansion of `(1+t)^{−1/3}` for `t > 1` (2.6.2), divergence of the termwise integrals `∫₀^∞ t^{−s−1/3}/(x+t) dt` for `s ≥ 1` (2.6.3), the beta integral `∫₀^∞ t^{α−1}/(x+t)^{α+β} dt = Γ(α)Γ(β)/Γ(α+β) x^{−β}` (2.6.4), the generalized values `(2π/√3)(−1)^s x^{−s−1/3}` (2.6.5) and the (incorrect) formal expansion 2.6.6 as a termwise identity.

<a id="texts-503"></a>
### `Texts/DLMF/Chapter2/Section6Fractional`

DLMF §2.6(iii) Fractional Integrals, the convolution and the regularized 2.6.39: `convProd` (2.6.34), `I^μ f = (1/Γ(μ)) (t^{μ−1} ∗ f)` (2.6.35), the convolution integrals 2.6.36 (convergent only for `s = 0`, `α < 1`), the Taylor remainder `Kₙ(x,t)` of the kernel `(x−t)^{μ−1}` (`fracKer`, `fracKerUnit`, expansion, recursion, scaling, bounds, integrability, binomial expansion at `0+`), and the Hadamard-finite-part identity `∑_{i<n} binom(μ−1,i)(−1)^i x^{μ−s−α}/(i−s−α+1) + ∫₀^x Kₙ(x,t) t^{n−s−α} dt = Γ(μ)Γ(1−s−α)/Γ(μ+1−s−α) x^{μ−s−α}` (`dlmf_2_6_39_reg`), by the identity theorem in the exponent on `ℂ ∖ ℤ` (`fracKerCont`, continued through `mellinTrunc₁Cont`).

<a id="texts-504"></a>
### `Texts/DLMF/Chapter2/Section6FractionalExpansion`

DLMF §2.6(iii), the expansion 2.6.45 of `I^μ f(x)` for `f ∼ ∑ aₛ t^{−s−α}`, `0 < α < 1`, real `μ > 0`: the remainder `fracRem`/`fracRemDelta`, its recursion `fracRem_succ`, 2.6.45 in moment form and in DLMF's form with `cₛ` from 2.6.18 (`choose_div_Gamma`: `binom(μ−1,i)/Γ(μ) = 1/(i! Γ(μ−i))`), and the estimate `x^{−n} δₙ(x) = O(x^{μ−n−α})`.

<a id="texts-505"></a>
### `Texts/DLMF/Chapter2/Section6Regularization`

DLMF §2.6(iv) Regularization, 2.6.54–2.6.61: the hypotheses `MellinZeroSetup` (2.6.55 with `f = O(t^{−b})` at `∞`) and `MellinInfSetup` (2.6.56 with `h = O(t^c)` at `0+`), the identity 2.6.57, the divergence 2.6.58, the regularized `∫₀^∞ t^λ dt = 0` as the cancellation of the continued Mellin transforms of the two halves of `t^λ` (2.6.59), `𝓜f = 𝓜fₙ` for the continued transforms (2.6.60, and the `h`-analogue `mellinCont_eq_mellin_rem`), and the scaling `𝓜h_x(j+α) = x^{−j−α} 𝓜h(j+α)` (2.6.61, via `MellinInfSetup.comp_mul_left`).

<a id="texts-506"></a>
### `Texts/DLMF/Chapter2/Section6RegularizationExpansion`

DLMF §2.6(iv), the expansion 2.6.62 of `I(x) = ∫₀^∞ f(t) h(xt) dt` for `α ≠ β`, derived from §2.5(ii): the continued product `regG`, its analyticity off the poles `j+α`, `k+β`, the residues of `−x^{−z} G(z)` at both kinds of poles, the identification of the shifted line integral with `δₙ(x) = ∫₀^∞ fₙ(t) hₙ(xt) dt` by Parseval for `(fₙ, hₙ)`, and `δₙ(x) = o(x^{−q})`.

<a id="texts-507"></a>
### `Texts/DLMF/Chapter2/Section6Stieltjes`

DLMF §2.6(ii) Stieltjes Transform, definitions and convergence: `stieltjesT` (2.6.8), the hypotheses `StieltjesSetup` (2.6.9: `f` locally integrable on `[0,∞)`, `f ∼ ∑ aₛ t^{−s−α}` at `∞`, `0 < α ≤ 1`), remainders `stieltjesRem` (2.6.10), the distributional pairings 2.6.11–2.6.16 and 2.6.19 as definitions, the test functions `stieltjesTest` (2.6.22), the continued Mellin transform `mellinCont = 𝓜f₁ + [𝓜f₂]_cont` and the coefficients `stieltjesC` (2.6.18) with `mellinCont_eq_mellin_rem` (`𝓜f(z) = ∫₀^∞ t^{z−1} f_{n+1}` for `n+α < ℜz < n+1+α`), absolute convergence of `𝓢f(z)` and of `∫₀^∞ τⁿ fₙ/(τ+z)` for `\|ph z\| < π`, and 2.6.25 (`⟨f, φ_ε⟩ → 𝓢f(z)`) by dominated convergence.

<a id="texts-508"></a>
### `Texts/DLMF/Chapter2/Section6StieltjesExpansion`

DLMF §2.6(ii), the expansion 2.6.27 with remainder 2.6.30 for `0 < α < 1`: `∫₀^∞ τ^{−α}/(τ+z) dτ = (π/sin πα) z^{−α}` (`\|ph z\| < π`, from Table 1.14.5), `stieltjesR`, and `𝓢f(z) = (π/sin πα) ∑_{s<n} (−1)^s aₛ z^{−s−α} − ∑_{s=1}^n (s−1)! cₛ z^{−s} + Rₙ(z)` by induction on `n` (`stieltjesR_succ`), plus `Rₙ(x) = O(x^{−n−α})` along the positive axis.

<a id="texts-509"></a>
### `Texts/DLMF/Chapter2/Section6StieltjesOne`

DLMF §2.6(ii), the case `α = 1` (2.6.28–2.6.29): the logarithmic integrals `∫₀¹ dτ/(τ+z) = ln(1+z) − ln z` and `∫₁^∞ dτ/(τ(τ+z)) = ln(1+z)/z`, the constants `d̃ₙ = ∫₀¹ τⁿ fₙ + ∫₁^∞ τⁿ f_{n+1}` (`stieltjesDTilde`) and their identification with `lim_{z→n+1} (𝓜f(z) + aₙ/(z−n−1))` (under `f = O(t^c)`, `c > −1`, at `0+`), and `𝓢f(z) = ln z ∑_{s<n} (−1)^s aₛ z^{−s−1} + ∑_{s<n} (−1)^s d̃ₛ z^{−s−1} + Rₙ(z)` by induction (`stieltjesR_succ_one`, splitting at `τ = 1`).

<a id="texts-510"></a>
### `Texts/DLMF/Chapter2/Section7`

DLMF §2.7(i) Regular Singularities: Fuchs–Frobenius Theory, definitions and algebra: classification of a point of `w″ + f w′ + g w = 0` (2.7.1) as an ordinary point, a regular singularity or an irregular singularity (`classify_point`), analyticity of all solutions at an ordinary point (from §1.13), the data 2.7.2 (`FrobeniusData`: `f = (∑ fₛ (z−z₀)^s)/(z−z₀)`, `g = (∑ gₛ (z−z₀)^s)/(z−z₀)²` on a punctured ball) and their existence at a regular singularity, the indicial polynomial 2.7.3 and its two roots, the Frobenius coefficients 2.7.5 (`frobCoeff`, `frobCoeff_succ`), and the substitution `ζ = 1/z` for the point at infinity (`isODESolution_comp_inv`).

<a id="texts-511"></a>
### `Texts/DLMF/Chapter2/Section7Series`

Scalar power series with radius of convergence at least `R` (`HasRadiusGE a R`: `‖aₛ‖ ρ^s` bounded for every `ρ < R`): equivalence with absolute convergence on the ball, termwise differentiation (`shiftDeriv`, `HasRadiusGE.hasDerivAt`), the series for `(z−z₀) u′` and `(z−z₀)² u″`, and Cauchy products (`hasSum_mul_powerSeriesSum`); the toolkit behind the Frobenius solutions of §2.7(i).

<a id="texts-512"></a>
### `Texts/DLMF/Chapter2/Section8`

DLMF §2.8(i) Classification of Cases: the equation 2.8.1 with a parameter, transition points and Cases I–III, the Liouville transformation 2.8.2–2.8.4 (from §1.13(iv)), the choices 2.8.5–2.8.7 giving `ż² f = ξ^m`, the normal form 2.8.8, and the approximating equations (exponentials, Airy scaling, the Bessel form 2.8.9).

<a id="texts-513"></a>
### `Texts/DLMF/Chapter2/Section8Transition`

DLMF §2.8(i), property (a): in Cases I–III the variable `ξ` of 2.8.5–2.8.7 is analytic at the transition point with `ξ′ ≠ 0`, and `z` is an analytic function of `ξ`; built from analytic roots, power-series solutions of `(z − z₀)K′ + aK = k`, and the analytic inverse function theorem.

<a id="texts-514"></a>
### `Texts/DLMF/Chapter2/Section8Volterra`

DLMF §2.8(ii), the forced Volterra equation `y = y₀ − ½∫_{a₁}^{x}(1 − e^{2ξ(v)−2ξ(x)}) q y`: Picard iteration from a bounded continuous forcing `y₀` (`forcedIter`), the solution with `\|y − y₀\| ≤ M(e^{V/2} − 1)` and its derivative identities (`VolterraLG.exists_forced_solution`), built on the kernel lemmas of `Section7LGVolterra`.

<a id="texts-515"></a>
### `Texts/DLMF/Chapter2/Section9`

DLMF §2.9(i), 2.9.1–2.9.3: the three-term recurrence (`IsDiffSolution`), its forward-difference form 2.9.2 (`fwdDiff`), Poincaré expansions of sequences 2.9.3 (`IsAsympSeqDLMF`), and a calculus of asymptotic series along a filter (`HasAsympSeries`: sums, Cauchy products, multiplication by powers, binomial series of `(1 + kX)^β`).

<a id="texts-516"></a>
### `Texts/DLMF/Chapter2/Section9Coincident`

DLMF §2.9(ii), coincident characteristic values with `2g₁ = f₀f₁`: the indicial polynomial 2.9.11 and its roots, the coefficient table `T(s, 1) = 0`, `T(s, 2) = P(α − s)/2`, the coefficients and formal solutions 2.9.12 for both roots (or for `α₁` when `α₂ − α₁ ∈ ℕ`), and the corrected form of DLMF's remark on 2.9.7. The logarithmic solutions 2.9.13 are deferred.

<a id="texts-517"></a>
### `Texts/DLMF/Chapter2/Section9Formal`

DLMF §2.9(i), 2.9.4–2.9.7: the characteristic equation and the failure of the construction when `ρ₁ = ρ₂`, the exponent `α` and coefficients `aₛ` (`diffAlpha`, `diffCoeff`, DLMF's form `dlmf_2_9_7`), and the formal solutions: every truncation of `ρⁿ n^α ∑ aₛ/nˢ` solves 2.9.1 up to `ρⁿ n^α O(n^{−N−2})` (`dlmf_2_9_4`).

<a id="texts-518"></a>
### `Texts/DLMF/Chapter2/Section9Recessive`

DLMF §2.9(i), 2.9.8 and its consequences: solutions with leading behaviours `ρⱼⁿ n^{αⱼ}` (`HasLeading`) are linearly independent, the recessive/dominant classification by `\|ρⱼ\|` and `ℜαⱼ`, uniqueness of recessive solutions (via the Casoratian) and non-uniqueness of dominant ones. The existence of the solutions `wⱼ` (Wong and Li 1992b) is deferred.

<a id="texts-519"></a>
### `Texts/DLMF/Chapter2/Section9Sqrt`

DLMF §2.9(ii), coincident characteristic values with `2g₁ ≠ f₀f₁`: expansions in `n^{−1/2}`, the bracket `e^{κ(√(n+k)−√n)}(1 + k/n)^{α−s/2}` and its coefficient table, 2.9.10 as forced by formal substitution, the coefficients `cₛ` and formal solutions 2.9.9 (residual `O(n^{−(N+4)/2})`), and the sign symmetry `κ ↦ −κ`, `cₛ ↦ (−1)ˢcₛ`.

<a id="texts-520"></a>
### `Texts/DLMF/Chapter2/Section10`

DLMF §2.10(i), the Euler–Maclaurin formula 2.10.1, proved from scratch: the Bernoulli periodic function `periodicBernoulli`, repeated integration by parts on unit intervals (`em_base`, `em_step`, `em_iter`), the vanishing of odd Bernoulli numbers (`em_alt_sum`), and summation over `[t, t + N]` (`em_sum`).

<a id="texts-521"></a>
### `Texts/DLMF/Chapter2/Section10Darboux`

DLMF §2.10(iv), Darboux's method: Laurent expansion 2.10.25 and Cauchy's formula 2.10.26 on Jordan contours (via §1.10), the Fourier form of Laurent coefficients, `(f^{(m)})_k = (k+1)⋯(k+m) f_{k+m}`, condition (b´) (`DarbouxCond`, finitely many singularities on `\|z\| = r` with `O((z − zⱼ)^{σⱼ−1})`), the radial limit by dominated convergence (integrable bound `\|e^{iθ} − u\|^{σ−1}` via Jordan's inequality), and 2.10.28, 2.10.29 (Riemann–Lebesgue) and 2.10.31–2.10.32 (`o(r^{−n}\|n\|^{−m})` from the `m`-th derivatives).

<a id="texts-522"></a>
### `Texts/DLMF/Chapter2/Section10Entire`

DLMF §2.10(iii), `₀F₂(−; 1, 1; x) = ∑ xʲ/(j!)³` (2.10.19), the cot identities 2.10.21, and the asymptotics 2.10.24 `₀F₂ ∼ exp(3x^{1/3})/(2π√3 x^{1/3})`, proved by a real-variable argument: Poisson weights `e^{−y}yʲ/j!`, Stirling at integers, a cubic Taylor bound for `s ln s − s + 1` on the window `\|j − y\| ≤ y^{3/5}`, a Gaussian Riemann sum compared with `∫ e^{−u²} = √π`, and a convexity bound for the tails. The contour representation 2.10.20–2.10.23 is deferred (needs the complex Stirling bounds 5.11.7).

<a id="texts-523"></a>
### `Texts/DLMF/Chapter2/Section10Tail`

DLMF §2.10(i), Euler–Maclaurin with an infinite tail: the constant sign `(−1)^m` of `B̃_{2m} − B_{2m}` (from the Fourier series of `B_{2m}`), the tail form with constant `emConst` and remainder `emRem` (`em_tail`), `emRem → 0`, the sign of the remainder, and the bound "remainder ≤ first neglected term, same sign" (`remainder_bound`).

<a id="texts-524"></a>
### `Texts/DLMF/Chapter2/Section10Legendre`

DLMF §2.10(iv) Example: Legendre polynomials `Pₙ` (Bonnet recurrence), the generating function 2.10.33 (Taylor coefficients from a first-order ODE via the coefficient calculus of `laurentCoeff`), the comparison function 2.10.34 and its coefficients 2.10.35, condition (b´) for `f′ − g′` at `e^{±iα}`, and 2.10.36 (`o(n^{−1})`, via Darboux with `m = 1` and log-convexity bounds on `Γ(n+½)/n!`); erratum: `α ∈ (0, π)`, the statement fails for `π < α < 2π`.

<a id="texts-525"></a>
### `Texts/DLMF/Chapter2/Section10Parts`

DLMF §2.10(ii), summation by parts 2.10.9–2.10.10 and the example `S(α, β, n) = ∑ e^{ijβ} j^α` (2.10.11–2.10.18): power-sum bounds in the three cases `α < −1`, `α = −1`, `α > −1`, the Taylor bound 2.10.15 by two mean-value steps, and the refinements 2.10.16–2.10.18 with every `O(⋯)` as an explicit bound for all `n ≥ 1`.

<a id="texts-526"></a>
### `Texts/DLMF/Chapter2/Section11`

DLMF §2.11(i), the example `I(m) = ∫_0^π cos(mt)/(t² + 1) dt` (2.11.1): the derivatives of `1/(t² + 1)` as `(−1)^k k! ℑ((t − i)^{−k−1})` with bounds, the exact and Poincaré forms of 2.11.2 by repeated integration by parts on `[0, π]`, 2.11.3, the tail `∫_π^∞` and `I(m) + ∫_π^∞ = ½πe^{−m}`, the expansion of `I(m) − ½πe^{−m}` with a remainder on `[π, ∞)` only, and the non-uniqueness of the function represented by an asymptotic series.

<a id="texts-526a"></a>
### `Texts/DLMF/Chapter2/Section11ErfcLocal`

DLMF 2.11.15 near the Stokes line (Olver 1991a, §3, in the variable `τ`): Olver's (3.10) `∫_ℝ e^{−ay²}/(y + ic) dy = ∓πi e^{ac²} erfc(±√a c)` for `ℜc ≷ 0`, from the Faddeeva representation 7.7.2 (`integral_gauss_div_left/right`); the pole `τ₀ = −e^{iθ}` (`stokesTau0`) and the regular part `G(τ) = τ^α/(τ − τ₀) − τ₀^{α−1} τ w′(τ)/(w(τ) − w(τ₀))` (`stokesG`); the representation `F_q(ρe^{iθ}) − i e^{−πiq} ½ erfc(√(ρ/2) c(θ)) = P ∫_0^∞ e^{−ρτ}τ^{ρ−1} G(τ) dτ`, `P = e^{−z}e^{(1−q)iθ}/(2π)`, on both sides of `θ = π` (`stokes_repr`, via 2.11.12, the connection formula of the terminant and the substitution `u ↦ w(u)`); Laplace's method by moments: a Taylor remainder `O((u − 1)^{2K}(u^M + u^{−M}))` gives `μ_0 ∑_{s<K} λₛ/ρˢ + O(μ_0 ρ^{−K})` with constants depending only on the bounds (`laplace_moments`).

<a id="texts-526b"></a>
### `Texts/DLMF/Chapter2/Section11ErfcStokes`

DLMF 2.11.15 away from the Stokes line: the Gaussian factor `E = e^{iρ(π−θ)}e^{−ρ−z} = e^{−(√(ρ/2) c)²}` (`stokesE`), DLMF's coefficients 2.11.17 (`hFormula`), the truncated approximant (`stokesApprox`); the term-by-term match of the erfc expansion 7.12.1 with the `(2s − 1)!!/c^{2s+1}` part of `h_{2s}` (`stokes_alg`); 2.11.15 for `|θ| ≤ π − δ` (`stokesRem_left`, from 2.11.13) and `|θ − 2π| ≤ π − δ` (`stokesRem_right`, through the connection formula and `erfc(−ζ) = 2 − erfc ζ`); §2.11(iv): the erfc term is `O(E/√ρ)` for `|θ| ≤ π − δ` and `2 + O(E/√ρ)` for `π + δ ≤ θ ≤ 3π − δ`, `|E| ≤ e^{−ρ(1−cos δ)}` (`dlmf_2_11_iv_erfc_small`, `dlmf_2_11_iv_erfc_two`).

<a id="texts-526c"></a>
### `Texts/DLMF/Chapter2/Section11ErfcTaylor`

The regular part `G` near the saddle point `τ = 1`: a disc `|τ − 1| < R` on which `w` is analytic with `|w′ − 1| ≤ 1/2` (`StokesDisc`, two-sided Lipschitz bounds); the analytic continuation of `G` across the pole by difference quotients (`stokesGhat`, `stokesGhat_eq`, `differentiableOn_stokesGhat`); Taylor coefficients `stokesTc` and remainder `stokesTr` from Cauchy's formula on the circle `|ξ − 1| = r` (`stokesGhat_taylor`, `norm_stokesTc_le`, `norm_stokesTr_le`); joint continuity in `(θ, α, ξ)`, the uniform bound on the circle by compactness, continuity of the coefficients in `(θ, α)` (`continuousOn_stokesTc`); the bound `|G(u)| ≤ C(u^M + u^{−M})` away from `u = 1` (`stokesG_far_bound`, using `u w′(u) = (u − 1)/w(u)`) and the remainder bound on the whole positive axis (`exists_stokesG_rem_bound`).

<a id="texts-526d"></a>
### `Texts/DLMF/Chapter2/Section11ErfcUniform`

DLMF 2.11.15–2.11.18 and the conjugate result. Near `θ = π`: the local coefficients `κₛ = φ ∑_{j≤s} gⱼ λ_{s−j}` (`stokesKappa`, Stirling's `gⱼ`, phase `φ = e^{iθ + iα(π−θ)}`), `P μ_0 = e^{−πiq}E/√(2πρ) · φ Γ*(ρ)` (`stokes_pref_eq`), the uniform expansion for `0 < |θ − π| ≤ r₂` (`stokesLocal`) and at `θ = π` by continuity (`stokesNear`); uniqueness of asymptotic coefficients (`asymp_coeff_unique`) identifies `κₛ` with DLMF's `h_{2s}` off `π` (`stokes_coeff_eq`), and the removable singularity of 2.11.17 at `θ = π` (`stokesH`, `tendsto_hFormula_pi`). Main theorems `dlmf_2_11_15` (uniformly for `θ ∈ [−π + δ, 3π − δ]`, `|α| ≤ A`), `dlmf_2_11_17`, `dlmf_2_11_18`; the conjugation symmetry `terminant_conj` (from §8.11's `eiP_conj`) and `dlmf_2_11_15_conj` (`−3π + δ ≤ θ ≤ π − δ`).

<a id="texts-526e"></a>
### `Texts/DLMF/Chapter2/Section11ErfcW`

Olver's variable for 2.11.15: `w(τ) = (τ − 1)(2q(τ))^{1/2}` with `q = dslope (dslope (τ − ln τ − 1) 1) 1`, so `w²/2 = τ − ln τ − 1` (`stokesW_sq`) and `w w′ = 1 − τ⁻¹`; analytic on a neighbourhood of the positive axis (`stokesU`), real, increasing and onto `ℝ` there (`realW`, `strictMonoOn_realW`, `image_realW`), the substitution `∫ g(y) dy = ∫_0^∞ w′(x) g(w(x)) dx` (`integral_comp_realW`); near `τ = 1`, `|w(a) − w(b) − (a − b)| ≤ |a − b|/2` (`stokesW_sub_le`) and the branch `w(e^{i(θ−π)}) = −ic(θ)` (`stokesW_tau0`).

<a id="texts-527"></a>
### `Texts/DLMF/Chapter2/Section11Euler`

DLMF §2.11(vi), Euler's transformation: the real exponential integral `E₁` (6.2.1), the expansion 2.11.24 with exact signed remainder, a convergent Euler-constant-free evaluation of `E₁(a) − E₁(b)` with Taylor remainder bound, the AzBigExpFloat enclosure `e⁵E₁(5) ∈ [0.1704221463, 0.1704221770]`, and the kernel-computed decimals of 2.11.25, 2.11.27, 2.11.28 (exact rationals by `AzRat.toSci`)

<a id="texts-528"></a>
### `Texts/DLMF/Chapter2/Section11Expint`

DLMF §2.11(ii): the generalized exponential integral `E_p(z) = z^{p−1}∫_z^∞ e^{−t}t^{−p}dt` on the Riemann surface of `ln` (`z = e^w`; entire in `w`, via `Complex.wedgeIntegral`), 8.19.12 and the exact form of 2.11.6 by repeated integration by parts, decay on the principal sheet, and the connection formula 8.19.18 (`m = 1`) with constant `2πi e^{pπi}/Γ(p)` (reflection formula, recurrence in `p`, continuity).

<a id="texts-529"></a>
### `Texts/DLMF/Chapter2/Section11ExpintAsymp`

DLMF §2.11(ii): the ray representation of `∫_z^∞ e^{−t}t^{−p}dt` (path rotated so that it ends on the principal sheet) and its bound in `|ph z| ≤ 3π/2 − δ`; 2.11.6 with explicit remainder; 2.11.7 in `π/2 + δ ≤ ph z ≤ 7π/2 − δ`; the added term small where `cos(ph z) < 0`, dominant where `cos(ph z) > 0`.

<a id="texts-530"></a>
### `Texts/DLMF/Chapter2/Section11Levin`

DLMF §2.11(vi), Levin's transformation: the Whittaker-expansion terms 2.11.30, the transformation 2.11.32 over any field (homogeneous), Table 2.11.1 to 8D (exact rationals times the AzBigExpFloat enclosure of `e^{−1/2}`), and the accuracy claims for `s₄`, `d₁₀`, `d₂₀` against 2.11.31; the expansion 2.11.29 and the value 2.11.31 deferred to Chapter 13

<a id="texts-531"></a>
### `Texts/DLMF/Chapter2/Section11Resurgence`

DLMF §2.11(v), exponentially-improved expansions (continued): the remainders 2.11.19 and the re-expansions 2.11.20/2.11.21 of rank-one formal solutions in terminants; the terminant is `O(e^{−|z|−z})` uniformly in `|ph z| ≤ π` including the Stokes lines (pole–saddle coalescence handled by a logarithm, sharp Laplace bound `Γ(ρ+m)ρ^{−ρ−m} = O(e^{−ρ}ρ^{−1/2})`) and `O(1)` beyond; worked example `w″ + (1 + p/z)w′ = 0` (`w₁ = Γ(1−p, z)`, `w₂ = 1`, coefficients from 2.7.11, Stokes multipliers, exact 2.11.20, 2.11.22, 2.11.23); general 2.11.22/2.11.23 in `Section11ReexpGeneral`

<a id="texts-531b"></a>
### `Texts/DLMF/Chapter2/Section11ReexpGeneral`

DLMF 2.11.22–2.11.23 for the general rank-one equation (normalized `λ₂ − λ₁ = 1`; Olde Daalhuis and Olver 1994, Theorem 2.2), main theorem `RankOneData.dlmf_2_11_22_23`. Cauchy's integral formula on the half-strip `ℜζ > R₀`, `θ < ℑζ < θ + 2π` of the logarithmic variable with kernel `e^{ζ₀}/(e^ζ − e^{ζ₀})` (`cauchyK`, `rect_cauchy` via `dslope`, `halfstrip_cauchy`; kernel integrals `integral_cauchyK_left/right`, left-side cancellation `integral_pow_cauchyK_left`) gives their representation (3.9) of the remainder (`stripRem_repr`). The terminant as `∫ e^{qx − e^x}/(e^x + z) dx` (`integral_gexp_div`), the pole subtraction of their Lemma 6.1 as `|G(x) − G(ξ)| ≤ Ψ|e^{x−ξ} − 1|` (`pole_sub_bound`), and the growth bounds `superexp_le`, `gamma_rpow_le` give the abstract bound `reexp_bound` for `|ph z| < π` (their §6 contour rotation is replaced by continuity up to the Stokes lines). Applications `reexp_one_open/closed`, `reexp_two_open/closed`; beyond the Stokes lines by the connection formulas `reexpRem₁_conn`, `reexpRem₂_conn` with `m` terms of the other solution (no late-coefficient bounds needed): `reexp_one_beyond`, `reexp_two_beyond`.

<a id="texts-532"></a>
### `Texts/DLMF/Chapter2/Section11Stokes`

DLMF §2.11(iv), Stokes phenomenon: 2.11.6 and 2.11.7 both valid in `π/2 < ph z < 3π/2`; the function `c(θ)` of 2.11.16 (principal-root formula, square, continuity, `c(θ) ∼ π − θ`, uniqueness of the branch, right/left half-planes on either side of `θ = π`); the Gaussian factor of `erfc(√(ρ/2) c(θ))` has the size `|e^{−ρ−z}|`; the Stokes line `θ = π` as the ray of maximum dominance of `e^{−z}`.

<a id="texts-533"></a>
### `Texts/DLMF/Chapter2/Section11TerminantAsymp`

DLMF §2.11(iii), 2.11.13–2.11.14 by Laplace's method via moments: the Gamma-distribution moments `∫ e^{−ρu}u^{ρ+m−1}(u−1)^k du` (recursion by integration by parts, uniform `O(ρ^{−⌈k/2⌉})` bounds, polynomials `m_k(1/ρ)`), the binomial remainder of `u^α`, the uniform expansion of the rotated integral to all orders (prefactor `Γ(ρ)ρ^{−ρ}`), the coefficients `â_{2s}` with `â_0 = 1`, `a_2 = â_2 + 1/12`, and the exponential improvement of 2.11.10.

<a id="texts-534"></a>
### `Texts/DLMF/Chapter2/Section8CaseI`

DLMF §2.8(ii) Case I: No Transition Points: for `W″ = (u² + ψ)W` on a real interval, the solutions `W_{n,1} = e^{uξ}(∑ A_s/u^s + O(u^{−n}))` and `W_{n,2} = e^{−uξ}(∑ (−1)^s A_s/u^s + O(u^{−n}))`, uniformly and differentiably (2.8.11–2.8.12), the forced equation `η″ + 2uη′ − ψη = F` (`exists_forced_caseI`), and the coefficients 2.8.13 for `C^∞` `ψ` (`dlmfA`).

<a id="texts-535"></a>
### `Texts/DLMF/Chapter2/Section8CaseII`

DLMF §2.8(iii) Case II: Simple Turning Point: the coefficient `B_s` of 2.8.17 as `∫_0^1 g(ξσ²) dσ` (both of DLMF's one-sided formulas, smoothness through the turning point, `B + 2ξB′ = g`), the `C^∞` coefficient chain 2.8.18, the formal expansions 2.8.15–2.8.16 with their exact residual for any solution of Airy's equation, and the continuity of the envelopes 2.8.20–2.8.21. The error estimates (Olver Ch. 11) are in `Section8CaseIIError`.

<a id="texts-536"></a>
### `Texts/DLMF/Chapter2/Section8CaseIII`

DLMF §2.8(iv) Case III: Simple Pole: Bessel pairs from the recurrences of `I_ν`, `K_ν`, `J_ν`, `Y_ν` (any functions satisfying them), the formal expansions 2.8.25–2.8.26 and 2.8.29–2.8.30 with their exact residual, the coefficient `B_s` of 2.8.27 / 2.8.31 as a `C^∞` function through the pole, the coefficient chain 2.8.28, and the continuity of the envelopes 2.8.33–2.8.34. The error estimates (Olver Ch. 12) are deferred pending Bessel-function theory.

<a id="texts-537"></a>
### `Texts/DLMF/Chapter2/Section7Rank`

DLMF §2.7(ii) Irregular Singularities of Rank 1, classification: the rank of a singularity (`PoleOrderCond`, `HasRank`: `ℓ − 1` for the least `ℓ` with `(z−z₀)^ℓ f`, `(z−z₀)^{2ℓ} g` analytic), rank 0 versus regular singularities, the expansions 2.7.7 at infinity (`RankOneData`), the criterion "rank 1 at ∞ iff one of `f₀, g₀, g₁` is nonzero", the characteristic equation 2.7.9, `μ` of 2.7.10 and the failure criterion `λ₁ = λ₂ ⟺ f₀² = 4g₀`; power-series helpers (`seqTail`, analyticity and limits of `∑ cₙ ζⁿ`).

<a id="texts-538"></a>
### `Texts/DLMF/Chapter2/Section7Formal`

DLMF §2.7(ii), the formal solutions 2.7.8 and the recurrence 2.7.11: the coefficients `rankOneCoeff` in DLMF's form (`dlmf_2_7_11`), and the theorem that every truncation `w_N = e^{λz} z^μ ∑_{s≤N} aₛ z^{−s}` satisfies `w_N″ + f w_N′ + g w_N = e^{λz} z^μ O(z^{−N−2})` as `z → ∞` (`RankOneData.dlmf_2_7_8`), via the coefficient sequence of the bracket (`bracketSeq`) and the bound `HasRadiusGE.isBigO_pow`; sequence tools `seqConv`, `truncSeq`, `frobT`, `frobW`.

<a id="texts-538b"></a>
### `Texts/DLMF/Chapter2/Section7Ray`

Volterra integral equations along rays (Olver 1997b, Ch. 7, §2), the analytic engine of DLMF 2.7.14. A ray region `R` for a unit direction `e` is open, swept forward by `z + τe` (`τ ≥ 0`) and receding (`|z + τe|² ≥ |z|² + τ²`). For `ℜ(κe) ≤ 0` the operators `V[G](z) = −e∫₀^∞ (1 − e^{κτe})/κ · G(z + τe) dτ` and `V₁[G]` (kernel `e^{κτe}`) are holomorphic with `V[G]′ = V₁[G]`, `V₁[G]′ = G − κV₁[G]` (`RayRegion.hasDerivAt_rayV`, `RayRegion.hasDerivAt_rayV1`; Cauchy's estimate plus integration by parts along the ray). Picard iteration (`rayIter`, `rayIter_spec`) solves `δ″ + κδ′ = −ρ − Pδ′ − Qδ` with `|P|, |Q| ≤ β/|z|`, `|ρ| ≤ M|z|^{−q−1}` and the contraction condition `2Lβc_{q+1} ≤ ½`, `c_q = ∫₀^∞ (1 + s²)^{−q/2} ds → 0` (`tendsto_rayC`), giving `|δ|, |δ′| ≤ C|z|^{−q}` (`ray_volterra`). Uniqueness: a bounded solution of `ω′ = −(k + p)ω` with `|p| ≤ η < −ℜk` vanishes at `0` (`eq_zero_of_hasDerivAt_ray`), so two solutions with bounded Wronskian tending to `1` along rays coincide (`eqOn_of_ray`).

<a id="texts-538c"></a>
### `Texts/DLMF/Chapter2/Section7RankOne`

DLMF §2.7(ii), the normalized equation. For a root `λ` of 2.7.9 with `f₀ + 2λ ≠ 0`, `w = e^{λz}z^μ v` turns 2.7.1 into `v″ + (κ + P)v′ + Qv = 0` (`rkP`, `rkQ`, `κ = f₀ + 2λ`). The truncation `v_N = ∑_{s≤N} aₛ z^{−s}` (`rkV`, derivative `rkV1`) leaves the residual `rkRho`, the bracket series of 2.7.8 (`RankOneData.rkV_hasDerivAt`, `RankOneData.invSeries_bracket`), so `ρ_N = O(z^{−N−2})` (`RankOneData.exists_rkRho_bound`); `P = O(1/z)` and `Q = O(1/z²)` by 2.7.9–2.7.10 (`RankOneData.exists_rkP_bound`, `RankOneData.exists_rkQ_bound`). Combined with `ray_volterra`: for all large `N` there is a solution with `|u − v_N|, |u′ − v_N′| ≤ C|z|^{−N−1}` on every ray region far out (`RankOneData.exists_ray_solution`). Series helpers `invSeries`, `HasRadiusGE.isBigO_sub_sum`, `exists_bound_of_isBigO_cobounded`.

<a id="texts-538d"></a>
### `Texts/DLMF/Chapter2/Section7Solutions`

DLMF §2.7(ii), Olver's Theorem 2.1 (Ch. 7) in the logarithmic variable `z = e^ζ` (`logF`, `logG`; the transferred solution `rkW = e^{λz}(cz)^μ u`, `IsRkSolution.log`). With `u = e^{iθ₀}z`, `e^{iθ₀} = (λ₂ − λ₁)/|λ₂ − λ₁|`, the regions `ℜu > b`, `{ℑu > 0, |u| > b}`, `{ℑu < 0, |u| > b}` (`uRegion`, `rotRegion`) are ray regions; solutions there agree with each other and do not depend on `N` (`RankOneData.eqOn_of_bounds`, `RankOneData.glue`). The glued solution is extended to `ℜζ > ln a` (`logHalf`, simply connected) by §1.13 and the identity theorem, with `W = e^{λz}((λ₂ − λ₁)z)^μ(∑_{s<K} aₛz^{−s} + O(z^{−K}))`, `W′ = e^{λz}((λ₂ − λ₁)z)^μ(λz + O(1))` for `|ph((λ₂ − λ₁)z)| < π` (`RankOneData.exists_log_solution_open`) and, by continuity, for `|ph| ≤ π` (`RankOneData.exists_log_solution`).

<a id="texts-538e"></a>
### `Texts/DLMF/Chapter2/Section7Stokes`

DLMF 2.7.14–2.7.17 (Olver 1997b, Ch. 7, Theorems 2.1–2.2). Expansions in sectors `phSector ω lo hi` of the logarithmic variable (`HasExpansionOn`, recessive solutions `IsRecessiveOn`, exponential smallness `norm_rkE_le_of_cos`). The connection argument (`connection`): if `V` has an expansion in `|ph u| ≤ π` and `X` is recessive in `π/2 < ph u < 3π/2`, then `V(ζ) = e^{2πiμ}V(ζ − 2πi) + CX(ζ)` and the expansion persists to `ph u = 3π/2 − δ`. Main theorem `RankOneData.dlmf_2_7_14_17`: solutions `w₁`, `w₂` with `wⱼ ∼ e^{λⱼz}((λ₂ − λ₁)z)^{μⱼ}∑ a_{s,j}z^{−s}` in the sectors 2.7.15–2.7.16 (every `δ > 0`), unique, a fundamental pair, with the connection formulas 2.7.17. `IsODESolution.comp_log` returns to 2.7.1 on the cut annulus.

<a id="texts-538f"></a>
### `Texts/DLMF/Chapter2/Section7Late`

DLMF 2.7.12–2.7.13 and 2.7.18 (Olde Daalhuis and Olver 1994, Theorem 2.1). Gamma integrals in the logarithmic variable (`gexp`, `integral_gexp`, `integral_Ioi_gexp`, tail bound `norm_integral_Iic_gexp_le`), `exists_pow_le_Gamma`, `Gamma_re_le_norm` (from 5.6.7). `ray_gamma_asymp`: `∫_{X₀}^∞ e^{(s+κ)X − e^X}u(X)dX = ∑_{j<J}BⱼΓ(s+κ−j) + O(Γ(s+κ−J))` for `u ∼ ∑ Bⱼe^{−jX}`. `rect_coeff`: Cauchy on the rectangle `R₀ ≤ ℜζ ≤ R`, `θ ≤ ℑζ ≤ θ+2π` (the keyhole in `ζ = ln z`) gives `2πiAₛ` as the jump integral plus a left-side term. `late_coeff` combines them; `late_coeff_one`/`late_coeff_two` apply it to `w₁`, `w₂` with the connection formulas 2.7.17; main theorem `RankOneData.dlmf_2_7_12_13_18`.

<a id="texts-539"></a>
### `Texts/DLMF/Chapter2/Section7Fabry`

DLMF §2.7(ii), Fabry's transformation 2.7.19 for the case `f₀² = 4g₀`: the transformed equation (`isODESolution_fabry`, `fabry_inverse`), its coefficients again of the form 2.7.7 (`RankOneData.fabry`, via `evenSpread`/`oddSpread`), the dichotomy (`fabry_dichotomy`: regular-singularity condition at `t = ∞`, or rank 1 with unequal characteristic roots) and an example where `t = ∞` is an ordinary point (`fabry_example_ordinary`).

<a id="texts-540"></a>
### `Texts/DLMF/Chapter2/Section7Frobenius`

DLMF §2.7(i), the Frobenius solutions 2.7.4: the majorant bound `‖aₛ‖ ρ^s ≤ K` for every `ρ < R` (from `\|Q(α+s)\| ≥ s² − C₁ s − C₂`), hence convergence on the whole ball, the power-series identity `(z−z₀)² u″ + (2α + F)(z−z₀) u′ + (α(α−1) + αF + G) u = 0` (2.7.5 as a Cauchy-product identity), `w = (z−z₀)^α u` solving 2.7.1 on the slit ball (`FrobeniusData.dlmf_2_7_4`), and linear independence of `w₁, w₂` when `α₁ − α₂ ∉ ℤ` via the Wronskian (`dlmf_2_7_4_independent`, `dlmf_2_7_4_pair`). The logarithmic case 2.7.6 is deferred.

<a id="texts-541"></a>
### `Texts/DLMF/Chapter2/Section7LGVolterra`

DLMF §2.7(iii), the Volterra equation behind the Liouville–Green theorem: ends of an open interval (`ioLowerEnd`, `ioUpperEnd`, finite or infinite), primitives `∫_{a₁}^{x}` over `I ∩ (−∞, x]` (derivative, limit `0` at `a₁`), the variation `V(x) = ∫_{a₁}^{x} \|q\|`, and the solution of `u(x) = 1 − ½ ∫_{a₁}^{x} (1 − e^{2ξ(v)−2ξ(x)}) q(v) u(v) dv` by Picard iteration with `\|u − 1\| ≤ e^{V/2} − 1` and the derivative identities (`VolterraLG.exists_solution`).

<a id="texts-542"></a>
### `Texts/DLMF/Chapter2/Section7NumSat`

DLMF §2.7(iv) Numerically Satisfactory Solutions: the solutions `e^{±z}`, `cosh z`, `sinh z` of `w″ = w` (2.7.35), both fundamental pairs (2.7.36–2.7.37, with `ℂ` simply connected in the sense of §1.13), a cancellation ratio quantifying numerical cancellation (`cosh/sinh` with `C = D`: ratio `→ 0` as `ℜz → −∞`; `e^{±z}`: ratio `→ 1` as `ℜz → ±∞`), and the recessive/dominant behaviour of `e^{±z}`.

<a id="texts-543"></a>
### `Texts/DLMF/Chapter2/Section7LG`

DLMF §2.7(iii) Liouville–Green (WKBJ) Approximation: the equation 2.7.20 (`IsLGSolution`), the error-control integrand 2.7.24 (`lgControl`) and variations 2.7.25 (with the link to total variation), the theorem 2.7.21–2.7.23 (`LGSetup.dlmf_2_7_21`, `dlmf_2_7_22` by reflection), the asymptotics 2.7.26–2.7.27, the recessive/dominant comparison 2.7.30, and a counterexample to DLMF's unconditional uniqueness claim (`dlmf_2_7_26_not_unique`).

<a id="texts-544"></a>
### `Texts/DLMF/Chapter2/Section7LGExample`

DLMF §2.7(iii), Example 2.7.31–2.7.33: `w″ = (x + ln x) w` on `(1, ∞)`, why `f = x`, `g = ln x` fails, the expansion 2.7.32 of `f^{1/2}` with explicit remainder bounds, the normalized antiderivative `ξ`, the bound `\|F′\| ≤ (3/2) x^{−5/2}`, and the recessive solution `w₂ ∼ x^{−1/4−√x} exp(2x^{1/2} − ⅔ x^{3/2})`.

<a id="texts-545"></a>
### `Texts/DLMF/Chapter2/Section6StieltjesExample`

DLMF §2.6, the expansion 2.6.7 of `S(x) = ∫₀^∞ dt/((1+t)^{1/3}(x+t))` from 2.6.27 with `f = (1+t)^{−1/3}` (`cbrtInv`, `binomThird`, `cbrtInv_setup`): `𝓜f(w) = Γ(w)Γ(1/3−w)/Γ(1/3)` on the strip and for the continued transform (identity theorem on `ℂ∖(ℤ∪(ℤ+1/3))` + density at the integers), the coefficients `3^{s+1} s!/(2·5⋯(3s+2))` (`dlmfB`), `dlmf_2_6_7_remainder` (`O(x^{−n−1/3})` for every `n`), `dlmf_2_6_7` as a generalized asymptotic expansion with the interleaved scale `x^{−1/3}, x^{−1}, x^{−4/3}, …`, and `dlmf_2_6_6_false` (the formal expansion 2.6.6 is not an asymptotic expansion of `S`).

<a id="texts-546"></a>
### `Texts/DLMF/Chapter3/Section1`

DLMF §3.1(i), floating-point arithmetic: machine numbers (bits ↔ integer significands), machine epsilon, `N_min`/`N_max`, the IEEE binary32/64/128 formats and machine precisions, chopping and rounding to nearest bridged to Azurite's `precisionSet` rounding, sharp relative-error bounds (erratum)

<a id="texts-547"></a>
### `Texts/DLMF/Chapter3/Section2Cond`

DLMF §3.2(iii), condition of linear systems: vector `p`-norms (Mathlib `ℓ^p`), matrix `p`-norms 3.2.14 = operator norms, the 1-, ∞- and 2-norm formulas 3.2.15 (2-norm via the C*-identity and the spectral radius of `AAᴴ`), the condition number and `κ ≥ 1`, the a posteriori bound 3.2.17

<a id="texts-548"></a>
### `Texts/DLMF/Chapter3/Section2Eigen`

DLMF §3.2(iv)–(v), eigenvalues and their condition: right/left eigenvectors, characteristic polynomial and its zeros, multiplicity = number of eigenbasis vectors for nondefective matrices, the eigenvalue condition number 3.2.20 with `yᵀx ≠ 0` and `κ(λ) ≥ 1` for simple eigenvalues, `\|cos θ\|`, `κ = 1` for symmetric matrices

<a id="texts-549"></a>
### `Texts/DLMF/Chapter3/Section2Lanczos`

DLMF §3.2(vi), Lanczos tridiagonalization: the recursion 3.2.21 and its `S`-orthogonal form 3.2.24, orthonormality of the Lanczos vectors (no-breakdown hypothesis, erratum), `B = VᵀAV` with the same eigenvalues as `A`, the characteristic-polynomial recurrence 3.2.23 via a general tridiagonal determinant recurrence

<a id="texts-550"></a>
### `Texts/DLMF/Chapter3/Section3Inverse`

DLMF §3.3(v), inverse interpolation: Newton form in the divided differences of `x(f)` (3.3.39), error of the approximate zero via 3.3.5 for the inverse function, the Airy-zero Example's arithmetic on DLMF's printed numbers (errata: `x + 2.1` → `x + 2.2` in 3.3.41, missing minus sign)

<a id="texts-551"></a>
### `Texts/DLMF/Chapter3/Section4`

DLMF §3.4(i), numerical differentiation with equally-spaced nodes: `B_k^n = dA_k^n/dt` (3.4.2), the differentiated Lagrange formula 3.4.1, the derivative of the interpolation remainder for general nodes (`R′ = ω′ f^{(n+1)}(ξ₀)/(n+1)! + ω f^{(n+2)}(ξ₁)/(n+2)!`) and the corrected 3.4.3–3.4.4 (errata)

<a id="texts-552"></a>
### `Texts/DLMF/Chapter3/Section5ComplexGauss`

DLMF §3.5(viii), complex Gauss quadrature: the Bromwich integral 3.5.35 and its moments `1/Γ(s + k)`, the complex orthogonal polynomials `p_n(1/ζ) = ₂F₀(−n, s + n − 1; ; 1/ζ)` (3.5.37, = generalized Bessel polynomials), simple nonzero zeros (via their differential equation), nodes `ζ_k = 1/u_k`, weights `w_k = A(u_k)/p_n′(u_k)`, and exactness 3.5.36 for polynomials of degree `≤ 2n − 1` in `1/ζ`

<a id="texts-553"></a>
### `Texts/DLMF/Chapter3/Section5ComplexGaussExample`

DLMF §3.5(viii), Example (Laplace transform inversion): `\|J₀\| ≤ 1`, `ℒ[J₀](p) = 1/√(p² + 1)` for `ℜp > 0` (termwise for real `p > 1` with the binomial series, then analytic continuation), the inversion 3.5.39 for `σ > 0`, the substitution of 3.5.39 into 3.5.35, and 3.5.41

<a id="texts-554"></a>
### `Texts/DLMF/Chapter3/Section5ComplexGaussTable`

DLMF Table 3.5.18: the 5-point complex Gauss nodes and weights for `s = 1` certified correctly rounded and complete by exact Gaussian-rational arithmetic in the kernel (root disks from `P′/P = ∑ 1/(z − r)`, Lipschitz bounds, disjointness); positive real parts in this case

<a id="texts-555"></a>
### `Texts/DLMF/Chapter3/Section5Contour`

DLMF §3.5(ix): steepest descent for contour integrals; `erfc λ ∼ e^{−λ²}/(√πλ)` (3.5.43), the saddle point and steepest descent path `r = sec²(θ/2)` of `t − 2√t`, the path integral and 3.5.45 (`∫ e^{−λ²(1+s²)}/(1+s²) ds = π erfc λ`), the periodic `C^∞` extension and `O(hᵏ)` trapezoidal error; 3.5.46 (Hilbert transform as principal value)

<a id="texts-556"></a>
### `Texts/DLMF/Chapter3/Section5Eigen`

DLMF §3.5(vi), general theory: the three-term recurrence 3.5.30 of any monic orthogonal family (`α_n = ∫xp_n²w/h_n`, `β_n = h_n/h_{n−1} > 0`), `h_n = h_0β_1⋯β_n`, `γ_n = β_0⋯β_n` (3.5.33), the orthonormal recurrence 3.5.30_5, the Jacobi matrix 3.5.31 (its eigenvalues are exactly the Gauss nodes; eigenvectors `(q_0(x),…,q_{n−1}(x))`), and the weights `w_k = β_0 v_{k,1}²` (3.5.32)

<a id="texts-557"></a>
### `Texts/DLMF/Chapter3/Section5Gauss`

DLMF §3.5(v), Gauss quadrature: positive weights on finite or infinite open intervals, existence and uniqueness of the monic orthogonal polynomials, their `n` simple zeros in the interval, the Christoffel numbers 3.5.18 (= interpolatory weights, positive), exactness for degree `≤ 2n − 1` (3.5.20_1), discrete orthogonality 3.5.20_2, `γ_n` 3.5.20 and `γ_n = h_n/k_n²`

<a id="texts-558"></a>
### `Texts/DLMF/Chapter3/Section5GaussChebyshev`

DLMF §3.5(v), Gauss–Chebyshev 3.5.22–3.5.25: the four Chebyshev weights `(1 − x)^α (1 + x)^β`, `|α| = |β| = ½`, their monic orthogonal polynomials (`T_n`, `U_n`, `U_n ± U_{n−1}`), `γ_n`, and the explicit nodes and weights, by the substitution `x = cos θ` and aliasing-free trapezoidal sums; a general identification lemma for Gauss rules (`gauss_rule_eq`)

<a id="texts-559"></a>
### `Texts/DLMF/Chapter3/Section5GaussHermite`

DLMF §3.5(v), Gauss–Hermite 3.5.28: the weight `e^{−x²}` on `(−∞, ∞)`, integration by parts, the Hermite polynomials (Rodrigues' formula 18.5.5, 18.9.1, 18.9.25, parity), the monic Hermite polynomials `2^{−n} H_n`, orthogonality via `∫ p_n q w = 2^{−n} ∫ q^{(n)} w`, `γ_n = √π n!/2ⁿ`, and the weights `wₖ = √π/∑_{j<n} H_j(xₖ)²/(2^j j!)`

<a id="texts-560"></a>
### `Texts/DLMF/Chapter3/Section5GaussHermiteTables`

DLMF Tables 3.5.10–3.5.13: all Gauss–Hermite nodes and weights (n = 5, 10, 15, 20) certified correctly rounded and complete by exact integer arithmetic in the kernel (18.9.1 scaled to integers, sign changes, integer Lipschitz majorants on `[−R, R]`, a kernel-evaluated 128-bit enclosure of `π` for the factor `√π`); no errata

<a id="texts-561"></a>
### `Texts/DLMF/Chapter3/Section5GaussJacobi`

DLMF §3.5(v), Gauss–Jacobi 3.5.26: the weight `(1 − x)^α (1 + x)^β` (`α, β > −1`), Jacobi polynomials by Rodrigues' formula (18.5.5) with real parameters, orthogonality by integration by parts with integrable endpoint singularities, the monic Jacobi polynomials, `γ_n` via the real Beta integral

<a id="texts-562"></a>
### `Texts/DLMF/Chapter3/Section5GaussLaguerre`

DLMF §3.5(v), Gauss–Laguerre 3.5.27: the weight `x^α e^{−x}` on `(0, ∞)` (`α > −1`), moments `Γ(k + α + 1)`, the monic Laguerre polynomials (= `(−1)^n n! L_n^{(α)}`), orthogonality via forward differences, `γ_n = n! Γ(n + α + 1)`, and for `α = 0` the weights `wₖ = 1/∑_{j<n} L_j(xₖ)²`

<a id="texts-563"></a>
### `Texts/DLMF/Chapter3/Section5GaussLaguerreTables`

DLMF Tables 3.5.6–3.5.9: all Gauss–Laguerre nodes and weights (`α = 0`; n = 5, 10, 15, 20) certified correctly rounded and complete by exact integer arithmetic in the kernel (exact `L_j(m/D)`, sign changes, integer Lipschitz majorants on `[0, R]`); two last-digit errata in Table 3.5.7

<a id="texts-564"></a>
### `Texts/DLMF/Chapter3/Section5GaussLegendre`

DLMF §3.5(v), the Gauss–Legendre formula: Legendre polynomials by Rodrigues' formula, orthogonality on `[−1, 1]`, `γ_n` (3.5.21), parity, the three-term and Bonnet recurrences, and the weights `wₖ = 2/∑_{j<n}(2j+1)P_j(xₖ)²` (Christoffel function, for general weights from 3.5.20_2)

<a id="texts-565"></a>
### `Texts/DLMF/Chapter3/Section5GaussLegendreTables`

DLMF Tables 3.5.1–3.5.5: all Gauss–Legendre nodes and weights (n = 5, 10, 20, 40, 80) certified correctly rounded and complete by exact integer arithmetic in the kernel (Bonnet's recurrence scaled to integers, sign changes, integer Lipschitz majorants); three last-digit errata

<a id="texts-566"></a>
### `Texts/DLMF/Chapter3/Section5GaussLog`

DLMF §3.5(v), Gauss formula for the logarithmic weight 3.5.29: `ln(1/x)` on `(0, 1)` as a Gauss weight, the moments `1/(k + 1)²`, rational-coefficient polynomials with a kernel-checkable orthogonality certificate (`logOK`), `γ_m` exactly, the monic orthogonal polynomials and the weights `wₖ = 1/∑_{j<n} p_j(xₖ)²/γ_j`

<a id="texts-567"></a>
### `Texts/DLMF/Chapter3/Section5GaussLogTables`

DLMF Tables 3.5.14–3.5.17: the monic orthogonal polynomials `p_0, …, p_20` of `ln(1/x)` certified exactly, and all nodes and weights (n = 5, 10, 15, 20) certified correctly rounded and complete by exact rational arithmetic in the kernel (sign changes, Lipschitz bounds on `[−1, 1]`); no errata

<a id="texts-568"></a>
### `Texts/DLMF/Chapter3/Section5Interpolatory`

DLMF §3.5(iv), interpolatory quadrature rules: 3.5.15 (weights `∫ ℓₖ w` from Lagrange interpolation, their uniqueness, the error as `∫ (f − Lₙf) w`), closed and open rules (trapezoidal, Simpson, midpoint), Fejér's nodes as the extrema of `T_n`, and the Clenshaw–Curtis rule 3.5.16–3.5.17 (interpolatory, closed, positive weights)

<a id="texts-569"></a>
### `Texts/DLMF/Chapter3/Section5Oscillatory`

DLMF §3.5(vii), oscillatory integrals 3.5.34 and Longman's method: for `f` decreasing to `0`, `∫_0^∞ f(x) sin(ωx) dx` and `∫_0^∞ f(x) cos(ωx) dx` are alternating series of subintegrals between consecutive zeros, with decreasing magnitudes tending to `0`, convergent to the improper integral

<a id="texts-570"></a>
### `Texts/DLMF/Chapter3/Section5Romberg`

DLMF §3.5(iii), Romberg integration: the error expansion 3.5.9 of the composite trapezoidal rule (Euler–Maclaurin), the Romberg scheme 3.5.10–3.5.12 (3.5.10 corrected, with a counterexample to the printed labelling), the elimination of `c₁h², …, c_k h^{2k}` with `O(h^{2m+2})` remainder, the error formula 3.5.13 for `k = 0, 1`, and the Example's coefficient `(0.14…) × 10⁻¹³` via `B₁₆ = −3617/510`

<a id="texts-571"></a>
### `Texts/DLMF/Chapter3/Section6OlverError`

Olver (1967a) §§4–5, 7 for DLMF §3.6(v): the effect of `N → N + 1`, the truncation-error expansion `wₙ − wₙ^{(N)} = pₙ ∑_{s≥N} eₛ/(pₛp_{s+1})`, the series (5.03) and its partial sums (5.04), rounding-error propagation (7.01)–(7.02), the back-substitution factor, and what 3.6.9 guarantees

<a id="texts-572"></a>
### `Texts/DLMF/Chapter3/Section8AbelRuffini`

DLMF §3.8(iv) support: an algebraic number not expressible by radicals (`x⁵ − 4x + 2`, Galois group `S₅`). **Third-party:** vendored from Mathlib's `Archive/Wiedijk100Theorems/AbelRuffini.lean` (<https://github.com/leanprover-community/mathlib4>, commit d13f23b, Apache-2.0, © 2021 Thomas Browning), since the Archive is not importable; namespace moved under `Azurite`.

<a id="texts-573"></a>
### `Texts/DLMF/Chapter3/Section9Hankel`

Hankel determinants (DLMF 3.9.10) and the determinant identities behind Wynn's epsilon algorithm: the Desnanot–Jacobi identity (Schur complements), row/column-difference lemmas, Sylvester's identity for Hankel-bordered matrices, and the two Hankel identities relating `H(u)`, `H(Δu)`, `H(Δ²u)`

<a id="texts-574"></a>
### `Texts/DLMF/Chapter3/Section11Pade`

DLMF §3.11(iv): Padé forms and approximants over a field (existence, uniqueness, 3.11.23, Maclaurin agreement), the Padé table and duality, Shanks' identification `[(n+k)/k]_f = t_{n,2k} = ε_{2k}^{(n)}`, Wynn's cross rule 3.11.25 in the whole table, Laplace inversion of partial fractions

<a id="texts-575"></a>
### `Texts/DLMF/Chapter3/Section11Remez`

DLMF §3.11(i): local quadratic convergence of the Remez iteration — uniform invertibility of the Remez system near the nodes, unique perturbed critical points near nondegenerate extrema, the quadratic error bound and convergence of the iterates and levelled errors; 3.11.5 in correction form

<a id="texts-576"></a>
### `Texts/DLMF/Chapter3/Section8Bairstow`

DLMF §3.8(iv) Bairstow's method: 3.8.10–3.8.11, the quotient identity, factor iff `F(s, t) = 0`, Bairstow = Newton for `F` (Jacobian `[[r₂, r₃], [tr₃, r₂ − sr₃]]`), `r₂² − ℓr₃ = Q(z₁)Q(z₂)`, local quadratic convergence (general normed-space Newton estimate), Example `z⁴ − 2z² + 1` and Table 3.8.3 certified

<a id="texts-577"></a>
### `Texts/DLMF/Chapter4/Section21`

DLMF §4.21 Identities: §4.21(i) addition formulas, `A cos u + B sin u` in amplitude–phase form, sum-to-product, sums of `tan`, `cot`; §4.21(ii) squares and products; §4.21(iii) multiples of the argument, half angles, De Moivre (with erratum), `sin(nz)` as a product, the `tan(z/2)` substitution; §4.21(iv) real and imaginary parts, moduli

<a id="texts-578"></a>
### `Texts/DLMF/Chapter4/Section23`

DLMF §4.23 Inverse Trigonometric Functions: §4.23(i) general `Arctan` as a path integral (values = solutions of `tan w = z`), multivaluedness, branch points (no continuous branches; extra branch point `0` of `Arccsc`, `Arcsec`); §4.23(ii) principal values: two-valued on cuts, real parts, analyticity off the cuts; §4.23(iii) reflection formulas; §4.23(iv) logarithmic forms (also on the cuts); §4.23(v) fundamental property (general solutions of `sin w = z`, `cos w = z`, `tan w = z`); §4.23(vi) real and imaginary parts; §4.23(vii) special values (Table 4.23.1) and interrelations (via Table 4.16.3)

<a id="texts-579"></a>
### `Texts/DLMF/Chapter4/Section23Gudermannian`

DLMF §4.23(viii) Gudermannian function: real-variable inverse hyperbolic functions from the 4.37 integrals (bridged to Mathlib), `gd` and `gd⁻¹` as integrals, their closed forms (4.23.40, 4.23.42, with the `arccos`/`arcsec` and `arccosh`/`arcsech` forms corrected to `\|x\|`), inverse property

<a id="texts-580"></a>
### `Texts/DLMF/Chapter4/Section24`

DLMF §4.24 Inverse Trigonometric Functions: Further Properties: §4.24(i) power series of `arcsin` (`\|z\| ≤ 1`), `arccos` about `1` (`\|1 − z\| ≤ 2`, incl. the cut), `arctan` (`\|z\| ≤ 1`, at `∞`, and Euler's transformed series for `ℜ(z²) > −½`), all from the 4.23(i) integrals; §4.24(ii) derivatives of the six principal values (the `±` of 4.24.10–4.24.11 from the branch switch of `(z² − 1)^{1/2}`); §4.24(iii) addition formulas as identities between sets of general values (4.24.13 and the second form of 4.24.16 hold in one direction only)

<a id="texts-581"></a>
### `Texts/DLMF/Chapter4/Section26`

DLMF §4.26 Integrals of trigonometric functions: §4.26(i)–(ii) indefinite integrals 4.26.1–4.26.8, for real variables on DLMF's intervals and their complex extensions with principal branches; §4.26(iii) definite integrals 4.26.9–4.26.13 (orthogonality, Dirichlet, Fresnel); §4.26(iv) integrals of the principal inverse trigonometric functions 4.26.14–4.26.21

<a id="texts-582"></a>
### `Texts/DLMF/Chapter4/Section29InvHyp`

Principal inverse hyperbolic functions from DLMF 4.37.1–4.37.3, 4.37.7–4.37.9 (`arcsinhD`, `arccoshD`, `arctanhD`, `arccschD`, `arcsechD`, `arccothD`): `arcsinh`, `arctanh` through `arcsin`, `arctan`; the branch `coshRoot`, closed form of `arccosh` (FTC with an integrable endpoint singularity); limits on the cuts

<a id="texts-583"></a>
### `Texts/DLMF/Chapter4/Section37`

DLMF §4.37 Inverse Hyperbolic Functions: §4.37(i) general values from the 4.37.1–4.37.6 integrals (characterized as the solutions of `sinh w = z`, `cosh w = z`, `tanh w = z`), multivaluedness, branch points; §4.37(ii) principal values (two-valued on the cuts, real on the axis, 4.37.7–4.37.9, analytic in the cut planes); §4.37(iii) reflection formulas (4.37.11, 4.37.14 corrected)

<a id="texts-584"></a>
### `Texts/DLMF/Chapter4/Section37Log`

DLMF §4.37(iv) Logarithmic Forms: 4.37.16–4.37.25 (`arcsinh`, `arctanh` from §4.23(iv) at `iz`; `arccosh` directly, incl. the sign of the square root by `ℜz ≷ 0`, Kahan's form 4.37.21 and the one-sided limits on the cut, 4.37.22–4.37.23), and the analogous forms and cut values for `arccsch`, `arcsech`, `arccoth` via 4.37.7–4.37.9

<a id="texts-585"></a>
### `Texts/DLMF/Chapter4/Section38`

DLMF §4.38 Inverse Hyperbolic Functions: Further Properties: §4.38(i) power series 4.38.1–4.38.8 (4.38.1, 4.38.5–4.38.7 from §4.24 at `iz`; the large-`z` expansions 4.38.2–4.38.3 by term-by-term integration of the series of `ln((1 + (1 + w)^{1/2})/2)`; 4.38.4 via `arccosh z = 2 arcsinh(((z − 1)/2)^{1/2})`; values on the cuts); §4.38(ii) derivatives 4.38.9–4.38.14 (square-root branches identified on connected regions); §4.38(iii) addition formulas 4.38.15–4.38.19 for the general values (4.38.15 and the second equality of 4.38.18 corrected to one inclusion)

<a id="texts-586"></a>
### `Texts/DLMF/Chapter4/Section42`

DLMF §4.42 Solution of Triangles: planar right and general triangles (Mathlib's `EuclideanGeometry.angle`, laws of sines/cosines, 4.42.6, area `½bc sin A` and Heron via `Affine.Simplex.volume` / Lebesgue measure in `ℝ²`); spherical triangles with unit-vector vertices and tangent-vector angles `sphAngle` (4.42.8–4.42.12)

<a id="texts-587"></a>
### `Texts/DLMF/Chapter5/Section2`

DLMF §5.2 Definitions: Euler's integral for `Γ` and `Γ` as the unique analytic continuation off the poles `0, −1, −2, …` (5.2.1), meromorphic with no zeros, simple poles of residue `(−1)ⁿ/n!`, `1/Γ` entire with simple zeros; `ψ = Γ′/Γ` (5.2.2) with simple poles of residue `−1`; Euler's constant as `lim (Hₙ − ln n)` with 20 decimals (5.2.3); Pochhammer's symbol (5.2.4–5.2.8) and the Lah-number conversions between rising and falling factorials (5.2.9, `lah`).

<a id="texts-588"></a>
### `Texts/DLMF/Chapter5/Section3`

DLMF §5.3 Graphics (figure content): sign pattern of `Γ` on the real axis and the zeros of `1/Γ`, the unique minimum `x₀ ∈ (1, 3/2)` of `Γ` on `(0, ∞)` with `Γ(x₀) < 0.89` and `ψ(x₀) = 0` (uniqueness by the identity theorem), convexity of `ln Γ`, `ψ` real and nondecreasing on `(0, ∞)`, conjugate symmetry of `|Γ|`, `1/|Γ|`, `|ψ|`; the caption decimals `x₀ = 1.46…`, `Γ(x₀) = 0.88…` deferred to §5.4(iii).

<a id="texts-589"></a>
### `Texts/DLMF/Chapter5/Section4`

DLMF §5.4 Special Values and Extrema: `Γ(1)`, `n! = Γ(n + 1)`, double factorials (5.4.1–5.4.2), `|Γ(iy)|`, `Γ(½ ± iy)`, `Γ(¼ + iy)Γ(¾ − iy)` from the reflection formula (5.4.3–5.4.5), `Γ(½) = √π`, `Γ′(1) = −γ`; `ψ(1)`, `ψ(½)`, `ψ′(1) = π²/6` and `ψ′(½) = π²/2` by differentiating the duplication and reflection formulas, `ψ(n + 1)`, `ψ(n + ½)`, `ℑψ` on `ℜz = 0, ½, 1` (5.4.12–5.4.18). Numerical values (5.4.6–5.4.10 decimals, Table 5.4.1) noted for backfill in `docs/dlmf_plan.md`. 5.4.19–5.4.20 in `Section4Gauss`/`Section4Zeros`.

<a id="texts-590"></a>
### `Texts/DLMF/Chapter5/Section5`

DLMF §5.5 Functional Relations: recurrence (5.5.1–5.5.2), reflection (5.5.3–5.5.4), duplication (5.5.5), Gauss's multiplication formula on `ℂ` (5.5.6, via Bohr–Mollerup on `(0, ∞)` and the identity theorem) with `∏ Γ(k/n) = (2π)^{(n−1)/2} n^{−1/2}` (5.5.7, via `∏ 2 sin(πk/n) = n`), the `ψ` duplication and multiplication formulas (5.5.8–5.5.9), and the Bohr–Mollerup theorem (§5.5(iv)).

<a id="texts-591"></a>
### `Texts/DLMF/Chapter5/Section7`

DLMF §5.7(ii) series for `ψ`: 5.7.6 `ψ(z) = −γ + ∑ (1/(k + 1) − 1/(k + z))` on all of `ℂ` off the poles (analytic series + identity theorem), 5.7.7 (conditionally convergent alternating series, as a limit of partial sums), 5.7.8 `ℑψ(1 + iy)`, 5.7.4 `ψ(1 + z) = −γ + ∑ (−1)ᵏ ζ(k) z^{k−1}` (`|z| < 1`, double series over `ℕ × ℕ`).

<a id="texts-592"></a>
### `Texts/DLMF/Chapter5/Section10Orth`

Monic orthogonal polynomials of an even weight on `ℝ` (`SymWeight`): orthogonality, Markov's formula, the error bound `\|G − Qₙ/Pₙ\| ≤ 1/(\|ℑζ\| Sₙ)`, Christoffel–Darboux, Carleman's inequality; convergence of the continued fraction off `ℝ` under `m_{2n} ≤ K (Cn)^{2n}` (`tendsto_qz_div_pz`).

<a id="texts-593"></a>
### `Texts/DLMF/Chapter5/Section14Range`

DLMF 5.14.4 on the full range `ℜc > −min(1/n, ℜa/(n−1), ℜb/(n−1))` (`dlmf_5_14_4_full`): convergence by Landau's theorem for Laplace transforms of positive measures (`integrable_exp_of_taylor`: nonnegative Taylor coefficients at `c = 1` + Tonelli), holomorphy of the closed form on the range, continuation in `c`.

<a id="texts-594"></a>
### `Texts/DLMF/Chapter5/Section14Carlson`

Carlson's theorem (`carlson`): holomorphic on `ℜz > −δ`, exponential type, type `< π` on the imaginary axis, zero at `0, 1, 2, …` ⇒ zero on `ℜz ≥ 0`; via `f/sin(πz)` (removable singularities, `|sin πu| ≥ 2|u|`, maximum principle on discs) times `e^{−κ(z+1)log(z+1)}` and Mathlib's Phragmén–Lindelöf superexponential-decay theorem.

<a id="texts-595"></a>
### `Texts/DLMF/Chapter5/Section14Good`

Good's proof of Dyson's constant-term identity as a torus integral (`good_identity`): exponent `0` integrates out (`∫ P(e^{−it}) = 2πP(0)`, Fubini via `piFinSuccAbove`), Lagrange interpolation recursion, multinomial recursion; Dyson's integral at nonnegative integers (`integral_dysonF_nat`).

<a id="texts-596"></a>
### `Texts/DLMF/Chapter5/Section17Numerics`

DLMF 5.17.6, the decimals (2026-11-20): **`dlmf_5_17_6_numerics`** — `1.28242712910062263687 < A < 1.28242712910062263688` — from `glaisherKinkelinEnds_data` (the enclosure `glaisherKinkelinCore 72` of AzBigExpFloat's Glaisher–Kinkelin constant, evaluated in the kernel) and `glaisherKinkelinCore_spec`.

<a id="texts-597"></a>
### `Texts/DLMF/Chapter6/Section2`

DLMF §6.2(i): `E₁` (6.2.1, horizontal ray; path independence for contours to `∞` off the cut, two boundary values on the cut), 6.2.2, `Ein` (6.2.3, segment integral = power series, entire), `E₁ = Ein − ln − γ` (6.2.4), `Ei` as a principal value (6.2.5–6.2.7), `li = Ei ∘ ln` (6.2.8, §4.10's `li`); a contour FTC `contourIntegral_eq_sub_of_hasDerivAt`.

<a id="texts-598"></a>
### `Texts/DLMF/Chapter6/Section2Sine`

DLMF §6.2(ii): `Si`, `si`, `Ci`, `Cin`, `Shi`, `Chi` (6.2.9–6.2.16) — closed forms in `Ein`, entire/odd/even, path independence, `si = Si − π/2` for every `z`, `Ci = −Cin + ln + γ` and its cut values, `Si(x) → π/2`, `Ci(x) → 0`; tools `segment_eq_sub`, `integral_shift_eq_sub`, `tendsto_of_vertical`, `norm_expIntE₁_le`.

<a id="texts-599"></a>
### `Texts/DLMF/Chapter6/Section3`

DLMF §6.3 (graphics): shapes of `E₁`, `Ei` (monotonicity, convexity, the inflection of `Ei` at `1`, its unique positive zero in `(0, 1)`, the unique crossing), of `Si`, `Ci` (real, monotone pieces, alternating extrema around `π/2` and `0`, positivity and maximum of `Si`, the zeros of `Ci`), and of `\|E₁(x + iy)\|` (symmetry, logarithmic growth at `0`); `alternating_bounds`.

<a id="texts-600"></a>
### `Texts/DLMF/Chapter6/Section4`

DLMF §6.4: general values of `E₁`, `Ci`, `Chi`, `f`, `g` as entire functions of a logarithm `w` of `z` (`E1Gen`, `CiGen`, `ChiGen`, `fGen`, `gGen`), unique continuation from the strip `\|ℑw\| < π`, 6.4.1–6.4.7, branch points of `E₁` at `0` and `∞` (`IsBranchPointInfty`), principal values real on `(0, ∞)` and two-valued on `(−∞, 0)`.

<a id="texts-601"></a>
### `Texts/DLMF/Chapter6/Section9`

DLMF §6.9: the continued fraction 6.9.1 for `E₁` converges on `\|ph z\| < π` (no zero denominators): `\|x\| e^{−x²}` as a `SymWeight` with recurrence coefficients `1, 1, 2, 2, …` (Laguerre in `x²`), its Cauchy transform `= −i√z eᶻE₁(z)`, and the contraction of the J-fraction to the S-fraction.

<a id="texts-602"></a>
### `Texts/DLMF/Chapter6/Section12`

DLMF §6.12(i): the asymptotic expansion 6.12.1 of `E₁` on `\|ph z\| ≤ 3π/2 − δ` (bridge `genExpInt 1 = E1Gen` to §2.11), its remainder bounds (first neglected term for `\|ph z\| ≤ π/2`, same sign at `ph z = 0`, `csc \|ph z\|` times it off the real axis), 6.12.2 for `Ei` with Olver's `(1 + χ(n+1))` remainder bound (Ex. 13.5 of his Ch. 6; Lemma 13.1 via the Beta integral), and the expansion of `li`.

<a id="texts-603"></a>
### `Texts/DLMF/Chapter6/Section12Sine`

DLMF §6.12(ii): the expansions 6.12.3–6.12.4 of the auxiliary functions `f`, `g` on `\|ph z\| ≤ π − δ` (from 6.12.1 via `g ± i f = e^{∓iz}E₁`), the Laplace-integral remainders 6.12.5–6.12.8, and their bounds (first neglected term for `\|ph z\| ≤ π/4`, same sign at `ph z = 0`, `csc(2\|ph z\|)` times it for `π/4 ≤ \|ph z\| < π/2`) by rotating the Laplace ray.

<a id="texts-604"></a>
### `Texts/DLMF/Chapter6/Section13`

DLMF §6.13: the unique real zero of `Ei`; the zeros `c_k` of `Ci` and `s_k` of `si` (`ciZero`, `siZero`: ascending, exhaustive); 6.13.2 `c_k, s_k = α + 1/α − 16/(3α³) + 1673/(15α⁵) − 507746/(105α⁷) + O(α^{−9})` (residual of `f sin(x − α) = g cos(x − α)` at the expansion, mean value theorem).

<a id="texts-605"></a>
### `Texts/DLMF/Chapter4/Section2Pow`

DLMF §4.2(iv): powers — general value `genPowSet` (single-valued iff `a ∈ ℤ`), principal value `cpow` (analytic off the cut, discontinuous on it unless `a ∈ ℤ`), the closed principal value `closedPowSet` (two-valued on the cut), modulus and phase 4.2.29–4.2.31, `e^z` 4.2.32–4.2.34, inversion 4.2.35–4.2.36, and `√(z²)` 4.2.37 with the closed and open definitions

<a id="texts-606"></a>
### `Texts/CrandallPomerance/Chapter2`

Formalization of Crandall & Pomerance, *Prime Numbers: A Computational Perspective* (2nd ed.), Chapter 2 (number-theoretical tools), as the primality-proving arc reaches back for them. `Theorem_2_1_6.lean`: **the Chinese remainder theorem in the book's explicit form** — for positive pairwise coprime moduli `m_0, …, m_(r−1)` with product `M` and residues `n_i`, the system `n ≡ n_i (mod m_i)`, `0 ≤ n < M` has a unique solution (`theorem_2_1_6`), given explicitly by the least nonnegative residue mod `M` of `Σ n_i v_i M_i` where `M_i = M/m_i` and `v_i M_i ≡ 1 (mod m_i)` (`theorem_2_1_6_explicit` — the CRT analogue of Lagrange interpolation; Mathlib carries only the list-iterated two-moduli construction). The inverses exist because `M_i` is the product of the moduli other than `m_i` (`exists_crt_inverse`); uniqueness via the reusable `modEq_prod_iff` (congruence mod a pairwise-coprime product ⟺ congruence mod each factor, Fin-indexed). `Algorithm_2_1_7.lean`: **Garner's CRT reconstruction with preconditioning** — the proven reference rail for the limb-level `AzNat.garner`/`AzNat.invMod` (see the algorithm table), including `invMod_unique` (the reduced inverse is unique below the modulus — how differently-computed Bézout pairs are reconciled).

<a id="texts-607"></a>
### `Texts/CrandallPomerance/Chapter4`

- Formalization of Crandall & Pomerance, *Prime Numbers: A Computational Perspective* (2nd ed.), Chapter 4, toward a verified APR-CL primality proving algorithm.
- `Theorem_4_1_2.lean`: **the Pépin test** (`theorem_4_1_2`) — for `k ≥ 1`, the Fermat number `F_k = 2^(2^k) + 1` is prime **iff** `3^((F_k−1)/2) ≡ −1 (mod F_k)`.
- Sufficiency is Mathlib's `Nat.pepin_primality'` (Lucas's theorem with witness 3); the NECESSITY direction is ours (`pepin_necessity`): `F_k ≡ 5 (mod 12)` (`fermatNumber_mod_twelve`, via `2^(2^k) = 4^(2^(k−1))` and `4^m ≡ 4 (mod 12)`), so `F_k ≡ 1 (mod 4)` flips quadratic reciprocity sign-free and `F_k ≡ 2 (mod 3)` reduces the Legendre symbol to `(2|3) = −1`; Euler's criterion (`legendreSym.eq_pow`) pins the half-exponent power.
- The `k ≥ 1` hypothesis is needed only for necessity (`F_0 = 3` is prime but `3 ≡ 0 (mod 3)`).
- The book's Theorem 4.1.1 (Lucas) is Mathlib's `lucas_primality`, already load-bearing in `AzNat/Equiv/Prime/Pratt`.
- `Theorem_4_1_3.lean`: **Pocklington's theorem** (`pocklington`) — if `n − 1 = F·R` and a witness satisfies `a^(n−1) = 1` in `ZMod n` with `a^((n−1)/q) − 1` a **unit** of `ZMod n` (the structural form of `gcd(·, n) = 1`) for every prime `q ∣ F`, then every prime factor of `n` is `≡ 1 (mod F)` — the workhorse of partial-factorization `n−1` tests and the ancestor of the APR-CL divisor-confinement idea.
- Proof by transport along `ZMod.castHom` to `ZMod p`: for each `q^e ∥ F` the element `b^((n−1)/q^e)` has order exactly `q^e`, so `F` divides `orderOf b`, which divides `p − 1` by Fermat.
- `Corollary_4_1_4.lean`: **the Pocklington certificate** (`corollary_4_1_4`) — add `n ≤ F²` (i.e. `F ≥ √n`) and `n` is prime outright (every prime factor exceeds `F ≥ √n`, but a composite `n` has one with `p² ≤ n`, Mathlib's `Nat.minFac_sq_le_self`); so a PARTIAL factorization of `n−1` past `√n` suffices.
- Worked example: `97` certified prime through the corollary with `96 = 32·3`, witness `5`, kernel-checked power conditions.
- `Theorem_4_1_5.lean`: **the Brillhart–Lehmer–Selfridge test** (`theorem_4_1_5`) — with the Pocklington conditions and only a CUBE-ROOT-sized factored part (`F² < n ≤ F³`), write `n = c₂F² + c₁F + 1` in base `F`; then `n` is prime **iff** `c₁² − 4c₂` is not a square (over `ℤ`).
- Forward: a square discriminant makes `x² − c₁x + c₂` factor with integer roots `u, v ≥ 1` (parity + `c₂ ≥ 1` from `F < √n`), giving `n = (uF+1)(vF+1)`.
- Converse: a composite `n` has EXACTLY two prime factors (each `≡ 1 (mod F)` exceeds `F`, and `n ≤ F³ < (F+1)³`), and the base-`F` digits of `n − 1` match `(ab, a+b)` — the boundary `a+b = F` is killed by `c₂ < F` — so the discriminant is `(a−b)²`.
- Worked example: `191` prime via `190 = 10·19` (Pocklington's corollary does NOT apply at `F = 10 < √191`), witness `7`, discriminant `77`.
- `Theorem_4_1_6.lean`: **the Konyagin–Pomerance test** (`theorem_4_1_6`) — for `n ≥ 214` with the Pocklington conditions and a factored part of only exponent-3/10 size (`F³ < n`, `n³ ≤ F¹⁰`), primality is equivalent to (1) the six shifted discriminants `(c₁+tF)² + 4t − 4c₄` (`t ≤ 5`) all non-square, and (2) a cubic built from a rational approximation `u/v` of `c₁/F` (any pair with `v²n < F⁴` and `(uF−c₁v)²F² ≤ n` — the book's continued-fraction convergent qualifies) having no integer root giving a nontrivial factor `xF+1`.
- The composite direction runs the book's argument integer-natively: digit matching forces `t ≥ 6`, the estimate `2|DF − c₄v| < F` (via `9X²F⁸ ≤ n³ ≤ F¹⁰` and `36Y²v²F¹²n < F¹⁴n`) pins `D = a₁u + a₁tv` to the nearest integer `d = ⌊c₄v/F + 1/2⌋`, and `a₁` becomes a root of the cubic.
- `n ≥ 214` enters as `214³ > 5¹⁰ ⟹ F ≥ 6`. Reusable `not_isSquare_intCast_of_lt_of_lt` (strictly between consecutive squares).
- Worked example: `223` prime via `222 = 6·37`, `F = 6` (below both Pocklington-corollary and BLS reach), witness `3`, `u/v = 0/1`, cubic `x³ − x² − 1`.
- `theorem_4_1_6'` restates KP with condition (2) replaced by the bounded divisor condition its proof delivers (no `(u,v)` pair or cubic; scan range `~n^(1/10)`) — the form the computable checker discharges.
- **Algorithm 4.1.7 (the n−1 test)** is implemented and proven sound at the limb level in `AzNat/Prime/NMinusOneTest` (see the algorithm table).
- `LucasSequences.lean` opens §4.2: the Lucas sequences `(U_k), (V_k)` for `f(x) = x² − ax + b` (defined by the recurrence, manifestly integers and computable), with the book's `ℤ[x]/(f)` formulation (4.13) recovered as a theorem — Binet in an arbitrary commutative ring (`lucasU_spec`/`lucasV_spec`: `U_k(α−β) = α^k − β^k`, `V_k = α^k + β^k` whenever `α+β = a`, `αβ = b`; no division, no separability), specialized to `AdjoinRoot` with `α, β` the images of `x, a−x`; `(α−β)² = Δ` (`sub_sq_eq_disc`); rank of appearance `r_f(n)` (Def 4.2.1) as an `sInf` with membership/minimality lemmas.
- `Theorem_4_2_2.lean`: the addition formula `U_{m+1+n} = U_{m+1}U_{n+1} − bU_mU_n`, **`(U_k)` is a divisibility sequence** (`lucasU_dvd_lucasU`), consecutive terms share no divisor coprime to `b`, and the **rank characterization** `n ∣ U_j ↔ r_f(n) ∣ j` (`dvd_lucasU_iff_rankApp_dvd`, for `gcd(n,b) = 1`).
- **Theorem 3.6.3** (`theorem_3_6_3`): `p ∣ U_{p−(Δ/p)}` for `p ∤ 2bΔ` — split case by Fermat on the explicit roots `(a ± √Δ)/2` in `ZMod p`; inert case in `GF(p²) = AdjoinRoot` via Frobenius swapping the roots (`α^p = β`, with the fixed-point exclusion by root-counting `X^p − X`).
- **Theorem 4.2.2** (`theorem_4_2_2`): `r_f(p) ∣ p − (Δ/p)`. `Theorem_4_2_3.lean`: **Morrison's n+1 test** — under `gcd(n,2b) = 1`, Jacobi `(Δ/n) = −1`, `F ∣ n+1`, `U_{n+1} ≡ 0 (mod n)`, and `gcd(U_{(n+1)/q}, n) = 1` for primes `q ∣ F`, every prime `p ∣ n` has `p ≡ (Δ/p) (mod F)` (`theorem_4_2_3`; via the Pocklington-style valuation climb showing `F ∣ r_f(p)`, then Thm 4.2.2); with `n < (F−1)²` (i.e. `F > √n + 1`), `n` is prime (`morrison_test`).
- Worked example: `13` proven prime via Fibonacci with `F = 7`. `Theorem_4_2_4.lean`: **the density theorem** (C&P's exercise, our proof) — for odd `p`, the pairs `(a,b) ∈ (ZMod p)²` with `(Δ/p) = −1` and `r_f(p) = p+1` number exactly `(p−1)φ(p+1)/2` (`theorem_4_2_4`, stated as `2N = (p−1)·φ(p+1)`).
- Proof in a constructed `GF(p²) = AdjoinRoot (X² − c)`: the rank is the multiplicative order of `α^{1−p}` (`rankApp_eq_orderOf`), discrete logs reduce the condition to `gcd(p+1, i) = 1` (`card_units_orderOf_pow_sub_one`), and trace/norm is 2-to-1 onto the pairs.
- Reusable: Frobenius-fixed-points-are-the-prime-field descent (`mem_range_algebraMap_of_pow_card`), quadratic root existence in `GF(p²)` via GG Thm 14.2 (`exists_root_of_irreducible_quadratic`), Euler nonsquare criterion (`legendreSym_disc_eq_neg_one`), block-counting of coprime residues (`card_range_mul_filter_coprime`).
- `Theorem_4_2_5.lean`: **Morrison's test in V-form** (the version binary Lucas chains compute) — with `F` an EVEN divisor of `n+1`, `V_{F/2} ≡ 0 (mod n)`, and `gcd(V_{F/2q}, n) = 1` for odd primes `q ∣ F`, every prime `p ∣ n` has `p ≡ (Δ/p) (mod F)` (`theorem_4_2_5` — here the rank equals `F` *exactly*), and `n < (F−1)²` gives primality (`morrison_test_V`).
- Supporting ℤ-elementary Lucas identities in `LucasSequences.lean`: `V_m = 2U_{m+1} − aU_m`, the norm invariant `U_{m+1}² − aU_{m+1}U_m + bU_m² = b^m` (one-step induction), `V_m² − ΔU_m² = 4b^m`, and the doubling `U_{2m} = U_mV_m`.
- Worked example: `13` prime via `x² − x + 2` with `F = 14`. `Theorem_4_2_6.lean`: **the Lucas–Lehmer test** (`theorem_4_2_6`) — for odd prime `p`, the Mersenne number `M_p = 2^p − 1` is prime **iff** `v_{p−2} ≡ 0 (mod M_p)`, where `v_0 = 4`, `v_{k+1} = v_k² − 2` (stated with Mathlib's `LucasLehmer.s`; Mathlib has only sufficiency — the NECESSITY direction is ours, `s_of_mersenne_prime`).
- Take `f = x² − 4x + 1`, `Δ = 12`; the V-doubling `V_{2m} = V_m² − 2b^m` (`lucasV_two_mul`) at `b = 1` gives `V_{2^k}(4,1) = v_k` (`lucasV_two_pow_eq_s`), and `M_p ≡ 3 (mod 4)`, `≡ 1 (mod 3)` give `(12/M_p) = −1` by Jacobi reciprocity (`jacobiSym_twelve`).
- Sufficiency (`mersenne_prime_of_s`) is Theorem 4.2.5 with `F = 2^(p−1)` — the odd-prime gcd conditions are vacuous.
- Necessity: in `GF(M²) = AdjoinRoot (x² − 4x + 1)` with `α^M = β = 4 − α` (Frobenius), `(α−1)² = 2α` plus Euler's criterion for `2` (`M ≡ 7 (mod 8)`) evaluates `(α−1)^(M+1)` two ways to `2·α^((M+1)/2) = −2`, so `α^((M+1)/2) = β^((M+1)/2) = −1`; hence `M ∣ U_{2^(p−1)}` but `M ∤ U_{2^(p−2)}` (else `−1 = (αβ)^(2^(p−2)) = 1`), and `U_{2m} = U_mV_m` forces `M ∣ V_{2^(p−2)} = v_{p−2}`.
- Worked instances: `M_7 = 127` proven prime, and `M_11 = 2047 = 23·89` proven COMPOSITE from `2047 ∤ v_9` via the necessity direction.
- **Algorithm 4.2.7 (the Lucas–Lehmer test)** is implemented and proven correct at the limb level in `AzNat/Prime/LucasLehmerTest` (see the algorithm table).
- `Theorem_4_2_8.lean`: **the cube-root `n+1` test** (`theorem_4_2_8`, the `n+1` analogue of BLS) — under the Morrison hypotheses with `n + 1 = (r₁F + r₀)·F`, `r₀ < F`, and `F > n^(1/3) + 1` (integer form `n < (F−1)³`), `n` is prime **iff** neither `x² + r₀x − r₁` nor `x² + (r₀−F)x − r₁ − 1` has a positive integral root; contains `morrison_test` (when `R < F`, `r₁ = 0` kills both quadratics).
- Composite direction: two prime factors `p = cF+1`, `q = dF−1` with split Jacobi signs and `1 ≤ c,d ≤ F−1`, then base-`F` digit-matching of `R = cdF + (d−c)` makes `c` a root.
- Prime direction: a root `c` rebuilds `n = (cF+1)((c+r₀−iF)F−1)` exactly, uniformly in `i`.
- Worked instances: `127` prime via Fibonacci `F = 8` (below `morrison_test`'s `√n`-reach), and `119 = 7·17` — which PASSES the Morrison conditions for `x² − 3x − 1`, `F = 8` — caught by the `i = 1` quadratic, whose root `c = 2` reveals the factor `17`.
- `Theorem_4_2_9.lean`: **the Konyagin–Pomerance-style `n+1` test** (`theorem_4_2_9`) down to `F ≥ n^(3/10)` — the book leaves the proof as a “completely analogous to 4.1.6” exercise; the proof is ours, and the formalization uncovered TWO ERRORS in the book's statement.
- (i) The stated band `F ≤ n^(1/3)+1` is too generous: for the PRIME `n = 223`, `F = 7` (in band, `c₄ = 4`) the `t = 4` discriminant is `32²` — the trivial split `1·n` masquerades as a factorization and condition (1) fails for a prime; the corrected hypothesis is `6 ≤ c₄` (automatic when `F³ < n`).
- (ii) The book's second cubic `vx³ + (uF−c₁v)x² − (c₄v + dF + u)x + d` has a sign error; the correct one is `vx³ + (uF−c₁v)x² + (dF − c₄v − u)x − d` (both verified numerically).
- Statement: under (4.14) with `n + 1 = c₄F² + c₁F`, `c₁ < F`, `6 ≤ c₄`, `n³ ≤ F¹⁰`, any `(u,v)` with `v²n < F⁴`, `(uF−c₁v)²F² ≤ n`, and `d = ⌊c₄v/F + 1/2⌋`: prime ⟺ the ELEVEN discriminants `(c₁+tF)² − 4t + 4c₄` (`|t| ≤ 5`) are non-squares AND neither cubic has a root giving a nontrivial `xF+1` / `xF−1` factor.
- Composite direction: divisors are `≡ ±1 (mod F)` so `n = (xF+1)(yF−1)` splits off the least prime factor directly (no two-prime-count needed); `t := c₄ − xy`; `|t| ≤ 5` → disc `= (x+y)²`; `t ≥ 6` → `D := x(u+tv)` pinned to `d` by the budget `6(5xW) + 2(15x²v) + 5(6tv) ≤ 13(F−1)`; `t ≤ −6` → `F ≥ 124` forced (kernel check of 118 cube inequalities), `D := y(−tv − u)` pinned, `y` roots cubic 2.
- Worked instance: `251` prime via `(1,2)`, `Δ = −7`, `F = 6`, cubics `x³ − x + 1`, `x³ − x − 1` rootless.
- `Theorem_4_2_10.lean`: **the Brillhart–Lehmer–Selfridge COMBINED `n−1`/`n+1` test** — with the Pocklington conditions (4.3) at `F₁ ∣ n−1` and the Morrison conditions (4.14) at `F₂ ∣ n+1`, every prime factor of `n` is `≡ 1` or `≡ n (mod lcm(F₁,F₂))` (`theorem_4_2_10`; case `(Δ/p) = 1` puts `p ≡ 1` mod both parts, case `(Δ/p) = −1` puts `p ≡ n` mod both since `n ≡ 1 (mod F₁)`, `≡ −1 (mod F₂)`); and if `lcm(F₁,F₂) > √n` with `n mod lcm` not a nontrivial factor, `n` is prime (`bls_combined_test`) — partial factorizations past `n^(1/4)` on EACH side suffice, doubling the one-sided reach.
- Worked instance: `199` prime from `198 = 9·22` (witness `2`) + `200 = 8·25` (Lucas `(2,−2)`, `Δ = 12`), `lcm(9,8) = 72 > √199`, `199 mod 72 = 55` not a factor — neither one-sided √-test applies.
- `Theorem_4_2_12.lean`: **Lenstra's divisors-in-residue-classes** (Algorithm 4.2.11 / Theorem 4.2.12) — `d ∣ n ∧ d ≡ r (mod s)` ⟺ `d = xs + r` from a nonnegative solution of (4.16) with `xaᵢ + ybᵢ` in the `i`-th window (`theorem_4_2_12`), plus the congruence (4.20) `xaᵢ + ybᵢ ≡ cᵢ (mod s)` (`lenstra_congruence`) that drives the enumeration.
- The Euclidean chain (`lchain`/`lA`/`lB`/`lC`/`lT`, kernel-computable structural iteration, fuel-based step count — no WF recursion) alternates floor and ceiling-minus-one quotients; sign pattern (4.19) and alternating identity (4.18) proven from `q ≥ 1`; the window-walk finds the discrete sign change of `S_{2k}`.
- TWO MORE BOOK ERRATA (validated over 466k divisor instances): (i) the odd window must be CLOSED (`2aᵢbᵢ ≤ c`) — the book's strict `<` misses e.g. the divisor `5` of `50` at `(r,s) = (1,4)`, its printed algorithm returning only `{1, 25}`; (ii) the book's `c₁ = (nr* − ra₁)/s mod s` is wrong whenever `s ∤ r'r*` — the correct initialization is `c₁ = r*(n − rr')/s mod s` (book off by `r⌊r'r*/s⌋`).
- Also noted: the statement needs `s ∤ n` (else `a₁ = 0` and the chain cannot start).
- Worked instance: `(91, 2, 5)`, chain `a = (5,4,1,1,0)`, `b = (0,1,−1,4,−5)`, divisor `7` caught at `i = 2`.
- **The executable algorithm** (`lenstraDivisors n r s rs`, same file) enumerates window candidates `c ≡ cᵢ (mod s)` per index and solves (4.16) via the quadratic `aᵢu² − Ru + bᵢn = 0` in `u = xs + r` (discriminant necessarily `(2aᵢu − R)²`, located by an integer sqrt test; linear at `i = t`); every candidate is VERIFIED before reporting, so soundness is by construction and completeness comes from 4.2.12 + (4.20) + root-location exactness: `mem_lenstraDivisors : d ∈ lenstraDivisors n r s rs ↔ d ∣ n ∧ d % s = r`.
- Kernel-checked guards include `(50,1,4) → {1,5,25}` (finding the `5` the book's printed window loses) and `1001 = 7·11·13` at `(1,10)`.
- **The limb-level port** lives in `AzNat/Factor/LenstraDivisors` (see the algorithm table): the whole pipeline on `AzNat`/`AzInt`, with `map_toNat_lenstraDivisors` transporting it onto the reference list so the spec transfers verbatim (`AzNat.mem_lenstraDivisors`).
- `Definition_4_3_1.lean` opens §4.3: the book's coprimality definition for `Z_n[x]` is verbatim Mathlib's `IsCoprime`; its accompanying remark (“every ideal in `Z_n[x]` is principal iff `n` prime”) is FALSE — the FIFTH erratum of this chapter: `Z_6[x]` is a principal ideal ring (`(2,x) = (3x+4)`; CRT product of PIRs).
- The corrected statement is formalized: **`Z_n[x]` is a principal ideal ring ⟺ `n` is squarefree** (`polynomial_zmod_isPrincipalIdealRing_iff`).
- Forward via the general `isReduced_of_polynomial_isPrincipalIdealRing` — over ANY commutative ring, `R[X]` PIR forces `R` reduced, by a four-line coefficient computation on a putative generator of `(ε, x)` for square-zero `ε` — plus Mathlib's `isReduced_zmod`; backward by strong induction, CRT, and the splitting `(R × S)[X] ≅ R[X] × S[X]` + product-of-PIRs (both proved here).
- Examples: `Z_6[x]` PIR; `Z_4[x]`, `Z_12[x]` not. `Algorithm_4_3_2.lean`: **finding a principal generator** (`gcdOrFactor`) — the Euclidean algorithm in `Z_n[x]`, where the only obstruction is inverting a leading coefficient `c`, and any failure to invert exhibits the nontrivial factor `gcd(c, n)` of `n` (since `c ≠ 0` forces `gcd(c,n) ≤ c < n`); the Euclid step is division with remainder by a monic polynomial, which needs no invertibility at all.
- Specification split: `gcdOrFactor_factor` (a factor verdict is a nontrivial divisor), `gcdOrFactor_gcd` (a gcd verdict is monic and generates the pair ideal — the two Euclidean moves preserve `(f, g)`), `isCoprime_iff_of_gcdOrFactor` (coprime ⟺ the generator is a unit, tying back to Definition 4.3.1), `gcdOrFactor_ne_inl_of_prime` (over a prime modulus the algorithm never fails).
- WF recursion on `deg f`; proofs by the functional induction principle. **The computable rail** lives in `AzPolynomial/GcdOrFactor` (see the algorithm table).
- `Theorem_4_3_3.lean`: **Lenstra's divisor-confinement theorem** (`theorem_4_3_3`) — the engine of the finite field primality test: with `F ∣ n^I − 1` and `f, g ∈ Z_n[x]` (`f` monic of positive degree — a STATEMENT GAP implicit in the book: without it `f = g = 1` satisfies the hypotheses vacuously) such that (1) `f ∣ g^(n^I−1) − 1`, (2) `g^((n^I−1)/q) − 1` coprime to `f` for primes `q ∣ F`, (3) the `I` elementary symmetric polynomials in `g, g^n, …, g^(n^(I−1))` are constants mod `f`, every prime factor `p` of `n` is `≡ n^j (mod F)` for some `j < I`.
- Proof in `K = Z_p[x]/(f₁)`: (1)+(2) force `ord(ḡ)` to be a multiple of `F` via the Pocklington valuation climb — extracted as the reusable monoid lemma `dvd_orderOf_of_pow_eq_one` (third appearance, after 4.1.3/4.2.3); (3) + Vieta (`Multiset.prod_X_sub_C_coeff`) make `h(T) = ∏(T − ḡ^(n^j))` Frobenius-fixed, so `h(ḡ^p) = Frob(h(ḡ)) = 0` and the factored form pins `ḡ^p = ḡ^(n^j)`; orders determine exponents mod `F`.
- Worked instance: `n = 7`, `F = 6`, `f = x`, `g = 3`. `Algorithm_4_3_4.lean`: **the finite field primality test — witnesses and soundness**.
- Witnesses exist for prime `n` (the book's pre-algorithm discussion): condition (1) for irreducible `f` and `f ∤ g` is Lagrange in the order-`n^I` field `K = Z_n[x]/(f)` (`cond1_of_prime`); condition (3) holds for EVERY `g` (book asks `f ∤ g`; unnecessary) since Frobenius permutes `g, g^n, …, g^(n^(I−1))` cyclically, so the symmetric functions are fixed and land in the prime field (`cond3_of_prime`, via `mem_range_algebraMap_of_pow_card` + Vieta); the degree-`< I` representative of any cyclic generator of `K*` satisfies (1) and (2) for every prime `q ∣ n^I − 1` (`exists_lenstra_witness`; book slip: step 2 says `g` MONIC of degree `< I`, but its own analysis says nonzero — at `I = 1` the only monic choice is `g = 1`).
- Soundness of the "prime" verdict (`prime_of_lenstra_conditions`): `F ≥ √n` + verified (1)(2)(3) + the step-4 divisor search empty on `n^j mod F` (`1 ≤ j < I`) ⟹ `n` prime — a composite `n` has a prime factor `p ≤ √n ≤ F` confined by 4.3.3; class `j = 0` gives the absurd `F ∣ p − 1 < F`, `p = F` gives `F ∣ gcd(n^j, n^I−1) = 1`, else `p = n^j mod F` is a proper factor step 4 catches.
- Composite verdicts: `gcdOrFactor_factor` + contrapositives of `cond1_of_prime`/`cond3_of_prime`.
- Worked instance: `3` proven prime via `I = 1`, `F = 2`, `f = x`, `g = 2`. **Step 1's computable rail** — the optimistic irreducibility test over `Z_m[x]` for `m` of unknown primality — lives in `AzPolynomial/IrreducibleOrFactor` (see the algorithm table), built on the **Ben-Or criterion** added to GG land (`GG.irreducible_iff_isCoprime_X_pow_card_pow_sub_X`: monic `f` of positive degree is irreducible ⟺ `x^(q^i) − x` coprime to `f` for `1 ≤ i ≤ ⌊deg f/2⌋`; from GG Theorem 14.2's divisibility criterion).), and the **full certificate checker** `AzPolynomial.lenstraTest` (steps 1–4 for given witnesses) with both verdicts PROVEN: `some true` ⟹ prime (discharging `prime_of_lenstra_conditions` from the run's own checks), `some false` ⟹ composite. Guards: `3` certified prime through a genuine `GF(9)` certificate; `15` composite by Fermat; the pseudoprime `341` correctly inconclusive at base 2. **The complete probabilistic test** `AzPolynomial.finiteFieldTest` wraps the checker in the hybrid random-then-exhaustive witness search (both verdicts proven by pass-through); its guards certify `3` and `7` prime via RANDOM `GF(9)`/`GF(49)` certificates and catch `341` with a random witness.

<a id="texts-608"></a>
### `Texts/BrentZimmermann/Chapter2`

- Formalization of Brent & Zimmermann, *Modern Computer Arithmetic*, §2.3 (the Fourier transform), toward the Schönhage–Strassen integer multiplication that tops the Toom–Cook ladder (`docs/fft_plan.md`).
- `DFT.lean` (§2.3.1): `IsPrincipalRoot ω K` (`ω^K = 1` and vanishing geometric sums, the right notion in rings with zero divisors such as `ℤ/(2^N+1)`), its inverse `ω^(K−1)` (`IsPrincipalRoot.inv`), the transform `dft ω a` on `Fin K → R`, `dft_dft` (twice forward = `K` times the index-negated vector) and `dftInv_dft` (the backward transform inverts up to the factor `K`).
- `FFT.lean` (§2.3.2): the recursive decimation-in-frequency FFT `fftRec`/`fft` for `K = 2^k` (sums `a_j + a_{j+m}`, twiddled differences `ω^j (a_j + ω^m a_{j+m})`, two half-size transforms at `ω²`), with `fft_eq_dft` under the sole hypothesis `ω^K = 1`; the butterfly form `fftRecSub` (`ω^j (a_j − a_{j+m})`, one twiddle multiplication per pair) with `fftRecSub_eq_dftNat` under `ω^{K/2} = −1`, and `IsPrincipalRoot.pow_half_eq_neg_one` deriving that sign flip from principal-ness when `K/2` is a unit; MCA Algorithm 2.2 `forwardFFT` (decimation in time, bit-reversed output) with Theorem 2.1 `forwardFFT_eq_dftNat` / `forwardFFT_eq_dft`, and `bitrev` with `bitrev_lt`, `bitrev_two_mul`, `bitrev_two_mul_add_one`, `bitrev_bitrev`; Algorithm 2.3 `backwardFFT` (bit-reversed input, normal-order output, twiddles `ω^{K−j}`) with Theorem 2.2 `backwardFFT_eq_dftNat` and the round trip `backwardFFT_forwardFFT` (forward then backward is `K · x`, no explicit bit reversal).
- `FFTMulMod.lean` (§2.3.3, the mathematics of Algorithm 2.4): `IsPrincipalRoot.of_pow_two_pow_eq_neg_one` (`ω^{K/2} = −1` makes `ω` principal, `K` a power of two), the Convolution Theorem `dft_cyclicConv`, the weighted negacyclic convolution `cyclicConv_weight` (`θ^K = −1`), the ring-level heart of Theorem 2.3 `dftInv_dft_weight_mul` / `backwardFFT_forwardFFT_weight_mul` (`= K θ^i c_i`), equation (2.2) as `sum_weight_mul_sum_weight` with `two_pow_eq_neg_one_zmod`, the coefficient bounds `negacyclicConv_bounds` and the residue recovery `int_recover_of_mem_window`.

<a id="texts-609"></a>
### `Texts/BrentZimmermann/Chapter4`

- Formalization of MCA Chapter 4 (elementary and special functions), theory first (`docs/azfloat_plan.md`, Chapter 4 ledger).
- `Newton.lean` (§4.2 opening): Taylor's theorem with the Lagrange remainder between any two points in either order, `taylor_one`/`taylor_two`/`taylor_three` (via the Cauchy mean value theorem `exists_uIoo_ratio_eq`); the iteration `newtonStep`/`newtonSeq` (4.2); (4.1) rearranged as `newtonStep_sub_root` (`x₁ − ζ = (x₀ − ζ)² f''(ξ) / (2 f'(x₀))`); the quadratic bound `abs_newtonStep_sub_root_le` (`|e₁| ≤ M/(2m) · e₀²`); `newtonSeq_bounds` (iterates stay in the interval, errors at least halve, `K|eₙ| ≤ (K|e₀|)^(2^n)` once `K|e₀| ≤ 1/2`), `abs_newtonSeq_sub_root_le`, `tendsto_newtonSeq`; (4.3) with an explicit constant, `newtonStep_sub_root_cubic` (`|e₁ − f''(ζ)/(2f'(ζ)) e₀²| ≤ (7M₃/(6m) + M₂²/(2m²)) |e₀|³`).
- `InverseRoot.lean` (§4.2.1): `f(x) = y − x^(−m)` with its first two derivatives (`hasDerivAt_inverseRootFun`, `hasDerivAt_inverseRootFun'`), the division-free step (4.4) `inverseRootStep m y x = x + x(1 − xᵐy)/m` with `newtonStep_inverseRootFun` (it is Newton's step at every `x ≠ 0`), the zero `y^(−1/m)` (`inverseRootFun_root`, `rpow_neg_inv_pow_mul`), the relative-error form `inverseRootStep_rel` (`ζ(1+ε) ↦ ζ(1+ε)(1 + (1 − (1+ε)ᵐ)/m)`), and local convergence `exists_tendsto_inverseRootSeq` (a `δ > 0` such that the iterates of (4.4) from within `δ` of the zero stay within `ζ/2`, are Newton's iterates, and converge).
- `Reciprocal.lean` (§4.2.2): the reciprocal iteration (4.5) `reciprocalStep y x = x + x(1 − xy)` (= (4.4) at `m = 1`), the error `recipError y x = 1 − xy` with `recipError_reciprocalStep` (4.6: `u_{j+1} = u_j²`), `recipError_reciprocalSeq` (4.7: `u_j = u_0^(2^j)`), `reciprocalSeq_sub_inv`; `abs_recipError_lt_one_iff` (`|u_0| < 1 ↔ x_0 y ∈ (0,2)`) and `tendsto_reciprocalSeq_iff` (convergence to `1/y` iff `|u_0| < 1`); bit doubling `abs_recipError_reciprocalSeq_le` and the iteration count `abs_recipError_reciprocalSeq_le_of_le`; `recipError_one_le_half` (start `x_0 = 1` for `y ∈ [1/2,1)`); the computational-issues paragraph as exact perturbation identities, `recipError_reciprocalStep_perturbed` (`1 − x̃y = u² − θu(xy)` for (4.5)) against `recipError_reciprocalStep'_perturbed` (`u² − θ(1 − u²)` for the factored form (4.8)), with `abs_recipError_reciprocalStep_perturbed_le` (`|u|, |θ| ≤ ε ≤ 1 ⇒ |u'| ≤ 3ε²`). `InverseSqrt.lean` (§4.2.3): the reciprocal square root iteration (4.9) `rsqrtStep y x = x + x(1 − x²y)/2` (= (4.4) at `m = 2`), the error `rsqrtError y x = 1 − x²y` with the exact recurrence `rsqrtError_rsqrtStep` (`u' = u²(3 + u)/4`), `abs_rsqrtError_rsqrtStep_le` (`|u| ≤ 1 ⇒ |u'| ≤ u²`), `abs_rsqrtError_rsqrtSeq_le` (`|u_j| ≤ |u_0|^(2^j)`), `rsqrtStep_rel` (`ε' = −(3ε² + ε³)/2`), `rsqrtSeq_pos` and `tendsto_rsqrtSeq` (from any `x_0 > 0` with `x_0² y < 2` the iterates converge to `(√y)⁻¹`), `inv_sqrt_eq_rpow`; the one-multiplication square root `sqrt_eq_mul_inv_sqrt` with exact relative-error preservation `mul_inv_sqrt_rel`; Heron's iteration (4.10) `heronStep y x = (x + y/x)/2` as Newton's step for `x² − y` (`newtonStep_sq_sub`), its exact error `heronStep_sub_sqrt` (`(x − √y)²/(2x)`), `sqrt_le_heronStep`, `heronStep_le`, `heronStep_sub_sqrt_le` (`e' ≤ e²/(2√y)`, `e' ≤ e/2`) and `tendsto_heronSeq` (convergence from every `x_0 > 0`). `FormalPowerSeries.lean` (§4.2.4): the reciprocal iteration and (4.6)/(4.7) over any commutative ring (`ringReciprocalStep`, `ringRecipError_step`, `ringRecipError_seq`), the worked example `ringReciprocalSeq_one_sub` (`y = 1 − z`, `x_0 = 1` gives `x_j = ∑_{n<2^j} zⁿ` and `(1 − z)x_j = 1 − z^(2^j)`), in `R⟦X⟧` the error `powerSeriesReciprocalSeq_sub_inv` (`x_j − ∑Xⁿ = −X^(2^j)·∑Xⁿ`) with `order_powerSeriesReciprocalSeq_sub_inv` (order exactly `2^j`: quadratic convergence of formal series), the formal derivative in the text's indexing `coeff_derivative'`, and the formal integral `integral` over a field of characteristic zero with `derivative_integral` and `integral_derivative` (`= A − a_0`). `FunctionalInverse.lean` (§4.2.5): the functional-inverse iteration `inverseStep g g' y x = x + (y − g x)/g' x` as Newton's step for `y − g` (`inverseStep_eq_newtonStep`), its local quadratic convergence to the preimage of `y` (`tendsto_inverseSeq`, with halving errors); the exponential from the logarithm (4.11) `expStep y x = x + x(y − ln x)` (`inverseStep_log`), its relative-error form `expStep_rel` and bound `abs_expStep_relError_le` (`|ε'| ≤ (9/4)ε²` for `|ε| ≤ 1/2`); Algorithm 4.1 `LiftExp` with its precisions as perturbations, `liftExp_rel` and `abs_liftExp_relError_le` (`n/2`-bit input, `n`-bit log, `n/2`-bit products ⇒ relative error `≤ 9η²`, `η = 2^(−n/2)`); the Taylor bound `abs_log_one_add_sub_le` (`|ln(1+ε) − (ε − ε²/2)| ≤ 2|ε|³`). `HigherOrder.lean` (§4.2.6): the generic cubic step `cubicStep` with its two instances `cubicStep_inverseRootFun_one` (= (4.13)) and `cubicStep_log` (= (4.14)); the `k`-th order reciprocal iteration (4.15) `recipOrderStep k y x = x ∑_{m<k} εᵐ` over any commutative ring with `recipOrderStep_two`/`_three`, `ringRecipError_recipOrderStep` (`ε' = ε^k`), `ringRecipError_recipOrderSeq` (`ε_j = ε_0^(k^j)`) and `inv_eq_mul_tsum_geometric`; the `k`-th order exponential iteration (4.16) `expOrderStep k y x = x ∑_{m<k} εᵐ/m!` with `expOrderStep_two`/`_three`, `exp_eq_mul_exp_sub_log`, `exp_eq_mul_tsum` and the order-`k` bound `abs_expOrderStep_sub_exp_le` (`|x' − e^y| ≤ x|ε|^k(k+1)/(k!k)` for `|ε| ≤ 1`, from `Real.exp_bound`). `ArgumentReduction.lean` (§4.3 introduction): the reduce/evaluate/reconstruct scheme as a structure `ArgumentReduction f` with its correctness field; the addition formulae (4.17) (`exp_add'`, `log_mul'`, `sin_add'`, `tan_add'` under `cos x, cos y, 1 − tan x tan y ≠ 0`), doubling/tripling (`exp_two_mul'` (4.18), `sin_two_mul'`, `sin_three_mul'`, `sin_add_pi_div_two'`), the multiplicative reduction `exp_eq_pow_two_pow` (`exp x = exp(x/2^k)^(2^k)`) and the additive `sin_sub_int_mul_two_pi`/`cos_sub_int_mul_two_pi`, the instances `expHalving`, `sinPeriodic`, `sinTripling`, `sinToCos`, and the Gamma increase `Gamma_add_nat` (`Γ(x+n) = Γ(x)∏_{i<n}(x+i)`, `x > 0`). `RepeatedDoubling.lean` (§4.3.1–4.3.2): the faster series convergence at `x/2^k` (`abs_exp_sub_sum_div_two_pow_le`); the error of the `k` reconstructing squarings as an exact model `squareSeq` (`s_{i+1} = s_i²(1+θ_i)`, closed form `squareSeq_eq`) with `abs_squareSeq_sub_exp_le` (relative error `≤ 2(2^k|ε| + ∑2^(k−1−i)|θ_i|)`, about `k+1` bits lost), via the generic `abs_one_add_pow_sub_one_le`, `abs_prod_one_add_pow_sub_one_le`, `prod_one_add_abs_pow_le_exp`, `exp_sub_one_le_two_mul`; the loss of precision in alternating series: the terms `expTerm` grow until `m+1 ≥ |x|` then shrink (`expTerm_le_succ`, `expTerm_succ_le`, `expTerm_neg_eq`), per-term relative perturbations move a sum by `η∑|t_m|` (`abs_sum_perturbed_le`, `sum_abs_expTerm_le`), which is relative `η` for `x ≥ 0` (`abs_sum_perturbed_le_of_nonneg`) but `η exp(2|x|)` for `x < 0` (`relative_loss_of_neg`; `exp_twenty_gt`: `exp 20 > 10^8` for the `x = −10` example), and the cure `exp_eq_inv_exp_neg`. `GuardDigits.lean` (§4.3.3): `1 + t(1+ε)` against `1 + t` has absolute error `≤ 2^(−(n+k))` and relative error `≤ 2^(1−(n+k))` (`abs_one_add_mul_sub_le`, `relError_one_add_le`: the `n + k` bits), compounding with a rounding `abs_mul_one_add_sub_one_le`; the squaring model with a uniform per-operation bound `abs_squareSeq_sub_exp_le_of_uniform` (`≤ 2^(k+3)η`) and its two readings `forwardSummation_bits` (working precision `n` ⇒ `n − k − 3` bits) and `backwardSummation_bits` (working precision `n + k` ⇒ `n − 3` bits); `expm1` with the doubling formula `expm1_two_mul` (`expm1(2x) = expm1 x·(expm1 x + 2)`), its perturbed form and relative-error bound `2|ε| + ε²` for `x ≥ 0`, and the loss of significance it avoids: `relError_expm1_of_exp_ge` (`exp x − 1` from a rounded `exp x` has relative error `≥ |ρ|/x`). `DoublingTripling.lean` (§4.3.4): the `sinh` formulae `sinh_two_mul'`, `sinh_two_mul_sqrt` (`2 sinh x √(1 + sinh²x)`, via `cosh_eq_sqrt`), `sinh_three_mul'` ((4.19) `sinh x(3 + 4 sinh²x)`); `three_pow_lt_four_pow` (two doublings beat one tripling); the cancellation in `(e^x − e^(−x))/2`: `sinh_of_exp_perturbed` (error `ρ cosh x`), `sinh_le_mul_exp`, `relError_sinh_of_exp_ge` (relative error `≥ |ρ|/(2x)`); and (4.20) `sinh_eq_expm1` with `relError_sinh_expm1_le` (same-sign terms, relative error `≤ η`). `PowerSeriesEval.lean` (§4.4 introduction): the expansions `hasSum_exp_series`, `hasSum_log_one_add_series`; the remainder of the exponential series (4.21) `abs_exp_sub_sum_le` (`|R_d(x)| ≤ |x|^d/d!·exp|x|`, all `x`, by splitting the `tsum` tail and `d!·n! ≤ (n+d)!`), `abs_exp_sub_sum_le_of_abs_le_one` (`≤ e/d!`), `exp_series_terms_suffice` (`2^n e ≤ d!`), the stopping rule `exp_series_stop` (`|t_d| < 2^(−n)/e ⇒ |R_d| < 2^(−n)`); forward summation with rounding: `roundedExpTerm` (`t̂_j = (t̂_{j−1}x/j)(1+θ_j)`, closed form, `|t̂_j − t_j| ≤ 6jε|t_j|`), `roundedSum` (`Ŝ_{j+1} = (Ŝ_j + t̂_{j+1})(1+σ_{j+1})`) with the generic bound `roundedSum_sub_le` (`|Ŝ_d − S_d| ≤ (1+ε)^d(η∑|t_j| + dε(M + (1+η)T))`), the exponential instance `exp_roundedSum_error` (`|x| ≤ 1`, `6dε ≤ 1 ⇒ ≤ 46dε`) and `exp_guard_digits` (`ε ≤ 2^(−n)/(46d) ⇒ ≤ 2^(−n)`: the `lg n` guard digits), `guard_digits_of_neg` (`logb 2 (exp 2|x|) = 2|x|/log 2`). `CoefficientRatio.lean` (§4.4, assumption on the coefficients and radius of convergence): `RationalRatio a δ` (the term ratio `a_{j+δ}/a_j` is a quotient of polynomials in `j`) with the sequential evaluation `eq_mul_prod` (`a(δk+r) = a_r ∏_{i<k} R(δi+r)`), the limits of the ratio from the degrees (`tendsto_zero_of_degree_lt`, `tendsto_leadingCoeff_div_of_degree_eq`, `tendsto_ratio_of_degree_eq`); the instances `expRatio` (`1/(j+1)`), `logRatio` (`−(j+1)/(j+2)` on `(−1)^j/(j+1)`), `arctanRatio` (`δ = 2`, `−j/(j+2)`), `arctanCompressedRatio`; the ratio test `summable_of_ratio_tendsto`/`not_summable_of_ratio_tendsto` (radius `1/|L|`; `summable_of_ratio_tendsto_zero` is the entire case) and radius exactly `1` for `ln(1+x)` (`summable_logCoeff_of_abs_lt_one`, `not_summable_logCoeff_of_one_lt_abs`, `not_summable_logCoeff_neg_one` — the harmonic series) and for `arctan` (`not_summable_arctanCompressedCoeff_of_one_lt_abs`). `SeriesReduction.lean` (§4.4.1–4.4.2): the tail bound `abs_tail_le_of_abs_le` (`|∑_{j≥d} a_j x^j| ≤ A|x|^d/(1−|x|)`), `terms_suffice_direct` (`|x| ≤ 1/2`: `n + O(1)` terms), `terms_suffice_reduced` (`|x| ≤ 2^(−k)`: `kd ≥ n + 1 + lg A` terms), `exp_terms_suffice_reduced` (`kd ≥ n + 2`), `two_sqrt_le_add_div` (`2√n ≤ k + n/k`, the optimum `k ~ √n`); the three reductions `exp_eq_sq_exp_half`, `log_one_add_eq_two_mul_log_one_add` (`ln(1+x) = 2 ln(1 + x/(1+√(1+x)))`, `x > −1`) with `div_one_add_sqrt_lt_half`, `arctan_eq_two_mul_arctan` (half-angle formula through `tan(θ/2) = sin θ/(1 + cos θ)`) with `abs_div_one_add_sqrt_sq_le_half`, the instances `expHalf`, `arctanHalf`; the symmetric log series `symmetricLogVar` (`y = x/(2+x)`), `one_add_div_one_sub_eq`, `abs_symmetricLogVar_lt_one`, `hasSum_log_one_add_symmetric` (`ln(1+x) = 2∑ y^(2j+1)/(2j+1)` for `x > −1`), `symmetricLogVar_lt_half`. `RectangularSplitting.lean` (§4.4.3, classical splitting): `polyEval`/`innerPoly` with the splitting identity `polyEval_split` (`P(x) = ∑_{ℓ<j} (x^k)^ℓ P_ℓ(x)`, `d = jk`, any commutative semiring), `hornerEval`/`hornerEval_eq`/`polyEval_eq_horner` (outer Horner in `y = x^k`), `pow_two_mul_eq_sq` (even powers by squaring); the non-scalar count `classicalNonscalar j k = (k−1)+(j−1)` with `classicalNonscalar_le_horner` (`≤ d − 2` for `j,k ≥ 2`), `classicalNonscalar_example` (`3·4`: 5 vs 10) and `two_sqrt_le_classicalNonscalar_add_two` (`≥ 2√d − 2`); the modular (transposed) splitting `modularPoly`, `polyEval_modular_split` (`P(x) = ∑_{ℓ<j} x^ℓ P_ℓ(x^j)`), `polyEval_eq_horner_modular`, and its count `modularNonscalar j k = (j−1)+(k−2)+(j−1)` with `modularNonscalar_example` (6) and `modularNonscalar_eq` (classical `+ (j − 2)`). `SplittingComplexity.lean` (§4.4.3, complexity): the cost `splitCost n d M = (n/d)M + √d·M + dn` with `splitCost_ge` (`≥ n^(1/3)M` for all `d ≥ 1`), `splitCost_le_case1` (`d = n^(2/3)`, `M ≥ n^(4/3)`: `≤ 3n^(1/3)M`), `splitCost_le_case2` (`d = √M`, `n ≤ M ≤ n^(4/3)`: `≤ 3n√M`), `rpow_three_halves_le_mul_sqrt`; `four_thirds_lt_logb_iff` (`4/3 < log_b a ↔ b⁴ < a³`) and the exponents `karatsuba_exponent`, `toom3_exponent` … `toom6_exponent` (above `4/3`), `toom7_exponent` (below). `AsymptoticExpansion.lean` (§4.5 introduction): the exponential integral `expIntegral` (`E₁(x) = ∫_x^∞ e^(−u)/u`) and the tails `expTail k x = ∫_x^∞ e^(−u)/u^(k+1)` with integrability, positivity and the bound `≤ e^(−x)/x^(k+1)`; the integration by parts `expTail_succ`; the asymptotic expansion (4.27) `exp_mul_expIntegral_eq` with `asymptoticTerm`/`asymptoticRemainder` (4.28); `abs_asymptoticRemainder_le` (`≤ k!/x^(k+1)`, the first omitted term, `abs_asymptoticRemainder_le_abs_term`), `tendsto_asymptoticRemainder_atTop`, divergence `not_summable_asymptoticTerm` (the series (4.29) is asymptotic), `sign_asymptoticRemainder` (`(−1)^k`) and `between_partialSums` (value between consecutive partial sums); the Stirling upper bound `factorial_le_stirling_upper` (`k! ≤ e√k(k/e)^k`, from the antitone Stirling sequence) and (4.30) `abs_asymptoticRemainder_self_le` (`|R_k(k)| ≤ e·e^(−k)/√k`). `AsymptoticExamples.lean` (§4.5, Euler's constant and ζ): (4.31) `tendsto_harmonic_sub_log'` with the slow-convergence bound `harmonic_sub_log_sub_gamma_bounds` (`0 < H_N − ln N − γ ≤ 1/N`); `zetaReal` (= `riemannZeta` on the real axis, `zetaReal_eq_riemannZeta`), the tail `zetaTail` with the integral bracket `zetaTail_bounds` (`p^(1−s)/(s−1) ≤ ∑_{j≥p} j^(−s) ≤ p^(1−s)/(s−1) + p^(−s)`, by `AntitoneOn.integral_le_sum`/`sum_le_integral` and limits), (4.34) at `m = 0` `abs_zetaReal_sub_euler_maclaurin_zero_le` (`≤ p^(−s)/2`), `zeta_tail_le_of_pow` (`p ≥ 2^(n/s)`), and the Euler–Maclaurin terms (4.35) `zetaEMTerm` with `zetaEMTerm_one` (`s p^(−s−1)/12`). `ErrorFunction.lean` (§4.5, the error function): `gaussTail k x = ∫_x^∞ e^(−u²)/u^(2k)`, `erfc`, `erf = 1 − erfc`; integrability, positivity, the integration by parts `gaussTail_succ` and `gaussTail_le`; the coefficients `erfcCoeff j = (2j)!/(j!4^j)` with `erfcCoeff_succ`; the asymptotic expansion (4.37) `erfc_eq_sum_add_rem` with `abs_erfcRem_le_abs_term` (error ≤ next term), `sign_erfcRem`, and the bracket `erfc_le_leading`/`leading_mul_le_erfc` (`L(1 − 1/(2x²)) ≤ erfc x ≤ L`, `L = e^(−x²)/(x√π)`); the term behaviour `erfcTermMag_succ_lt` (decreasing while `2j+1 < 2x²`), `pow_div_factorial_le_succ` ((4.22)'s terms increase while `j+1 ≤ x²`), `erfcCoeff_le_stirling` and `erfcTermMag_le` (`≤ (e/√π)(j/(ex²))^j`, `≤ (e/√π)e^(−j)` for `j ≤ x²`); Algorithm 4.2's bookkeeping `erfSeriesTerm_le_two_pow` (the `j₀` criterion `n ln 2 ≤ j(ln j − 2 ln x − 1)`), `erf_error_of_erfc`, `asymptotic_gives_bits` (`(m+4) ln 2 ≤ x²` ⇒ relative error `≤ 2^(−m)` with `⌊x²⌋` terms). `StirlingLogGamma.lean` (§4.5, Stirling's expansion of `ln Γ`): the terms `stirlingTerm k x = B_{2k}/(2k(2k−1)x^(2k−1))`, `stirlingApprox`, `stirlingRem` (definitions; the remainder bound of (4.38) itself is not proven); the Bernoulli numbers through the even zeta values, `zetaReal_two_mul_eq`, `bernoulli_two_mul_eq_zeta` (`B_{2k} = (−1)^(k+1) 2(2k)! ζ(2k)/(2π)^(2k)`), `one_le_zetaReal_two_mul`, `zetaReal_two_mul_le` (`≤ π²/6`), `sign_bernoulli_two_mul`; the term sizes `abs_stirlingTerm_eq` (`2(2k−2)! ζ(2k)/((2π)^(2k) x^(2k−1))`), `stirlingTerm_ratio_bounds` (the ratio is `≈ (k/(πx))²` within a factor 2), `abs_stirlingTerm_lt_succ` (growth once `2(2πx)² < (2k)(2k−1)`), `abs_stirlingTerm_ge` (every term `≥ e^(−2πx)/(2π²x)`: the attainable accuracy is about `2πx` nats) via `mul_log_ge_neg_inv_exp` and `div_pow_self_ge`; and the shift `log_Gamma_eq_log_Gamma_add_sub` (`ln Γ(x) = ln Γ(x+δ) − ∑_{i<δ} ln(x+i)`). `ContinuedFraction.lean` (§4.6 introduction, on Mathlib's `GenContFract`): `contFrac a b` (head `b₀`, pairs `(a_{j+1}, b_{j+1})`) with `contFrac_get?/head/tail`; the approximants `approximant a b k = f_k` (4.41) by nested evaluation, `approximant_zero/one/succ` (the nesting `f_{k+1}(a,b) = b₀ + a₁/f_k(a',b')`), `HasContFracValue`; the continuants `nums_zero/one`, `dens_zero/one`, `nums_recurrence'`, `dens_recurrence'` and `approximant_eq_convs` (positive coefficients: `f_k = A_k/B_k`); the coefficient sequences of Euler's fraction (4.39) `eulerNum`/`eulerDen` and of (4.40) `erfcCFNum`/`erfcCFDen`, their first approximants, and the consistency check `erfcCF_approximant_two_mem` (the second approximant of (4.40) lies in the (4.37) bracket). `ContinuedFractionEval.lean` (§4.6, evaluation; Theorem 4.1): the tails `tailFrac a b k j = a_j/b_j+ … a_k/b_k` with `tailFrac_shift`, `approximant_eq_tailFrac`, `tailFrac_nonneg`; the backward recurrence (4.43) `backR` with `backR_self`, `backR_pred_self`, `backR_of_lt`, `backR_pos`, the invariant `backR_pred` (`R_{j−1} = (b_j + T_{j+1}) R_j`) / `backR_div` (`R_j/R_{j−1} = 1/b_j+ a_{j+1}/b_{j+1}+ … a_k/b_k`) and `approximant_eq_backR` (`y = b₀ + a₁R₁/R₀`); the forward recurrence (4.44) as Mathlib continuants with `dens_pos`; the differences `diff a b k = f_k − f_{k−1}` (4.45) with the determinant identity `det_succ`, `diff_eq_det_div`, `diff_one`, `diff_succ` (4.46); Theorem 4.1: `sign_diff` (`D_{j+1}` has sign `(−1)^j`), `abs_diff_succ_lt`, `diff_odd_pos`, `diff_even_neg`, `approximant_even_strictMono`, `approximant_odd_strictAnti`, `approximant_even_lt_odd`, and for a convergent fraction `approximant_even_lt`, `lt_approximant_odd` (`f_{2k} < f < f_{2k+1}`) and `abs_sub_midpoint_lt` (`|f − (f_{m−1}+f_m)/2| < |f_m − f_{m−1}|/2`). `Bessel.lean` (§4.7 intro): Bessel functions of integer order from first principles (Mathlib has none): `besselJ ν x` by the series (4.48) (`besselJTerm`; Mathlib's `Γ = 0` at non-positive integers gives the standard convention for `ν < 0`), `summable_besselJTerm`, the factorial form `besselJNat n x = ∑ (−1)^j/(j!(n+j)!) (x/2)^(2j+n)` with `besselJ_natCast`, `besselJ_neg` (`J_{−n} = (−1)^n J_n`), `besselJ_zero_left`, `besselJ_zero_of_ne`; the majorant `besselBound` with `abs_besselCoeff_mul_le`; the generating function (4.47) `hasSum_besselJ_generating` (`HasSum` over `ℤ` via `pairEquiv : ℕ × ℕ ≃ ℤ × ℕ` and `HasSum.prod_fiberwise`); Bessel's equation (4.50) `hasDerivAt_besselJNat`, `hasDerivAt_besselJNat'` (termwise differentiation via `hasDerivAt_tsum_of_isPreconnected`), `bessel_ode_series`, `besselJNat_ode`, `besselJ_ode`; `besselJReal` (real order, `rpow`) and `besselY` ((4.49) as a `limUnder`, existence not proven). `BesselRecurrence.lean` (§4.7.1): the recurrence (4.51) `besselJNat_recurrence`, `besselJ_recurrence` (`x(J_{ν−1}+J_{ν+1}) = 2νJ_ν` for all `ν ∈ ℤ`), `besselJ_recurrence'`; the ratio fraction (4.52): `besselJ_ratio_step`, `besselRatioCF` (k-fold nested fraction with tail), the exact finite identity `besselJ_ratio_eq_cf`, coefficient sequences `besselCFNum`/`besselCFDen` and `approximant_besselCF`; (4.54): `hasSum_besselJ_int` (`∑_ℤ J_ν = 1`), `hasSum_neg_one_zpow_besselJ`, `hasSum_two_mul_besselJ_even`, `besselJ_even_sum`; Miller's algorithm (4.53): `millerSeq` (backward recurrence from `f_{N+1}=0, f_N=1`), `millerSeq_rec`, the exact Casoratian identity `millerSeq_casoratian` (`f_νJ_{ν+1} − f_{ν+1}J_ν = J_{N+1}(x)`) and `millerSeq_div_sub`; the solution space `IsBesselRecSol` (`add`, `smul`, `casoratian`, `eq_of_init`, `exists_eq_comb`, `isBesselRecSol_besselJ`); the `J` half of (4.55) as inequalities `abs_besselJNat_le` (`(|x|/2)^n/n!·e^(x²/4)`), `abs_besselJNat_le_stirling` (`e^(x²/4)/√(2πn)·(e|x|/(2n))^n`), `tendsto_besselJNat_atTop`. `BernoulliRecurrence.lean` (§4.7.2): the scaled Bernoulli numbers `scaledBernoulli k = B_{2k}/(2k)!` (`C_k`); the generating functions (4.56) (Mathlib's `bernoulliPowerSeries_mul_exp_sub_one`) and (4.57) (`scaledBernoulliPowerSeries = bernoulliPowerSeries ℚ + C(1/2) X` with `coeff_…_even/odd`, `scaledBernoulliPowerSeries_mul_exp_sub_one`, and the real identity `div_exp_sub_one_add_half`: `x/(e^x−1) + x/2 = (x/2)/tanh(x/2)` via `tanh_half_eq`); the recurrences (4.58) `bernoulli_recurrence`, (4.59) `scaledBernoulli_rec` (`k ≥ 1`, coefficient extraction through `coeff_scaledBernoulliPowerSeries_mul` and the even/odd split `sum_range_two_mul`) and the stable (4.60) `scaledBernoulli_rec_stable` (from `scaledBernoulliPowerSeries_mul_sinh`, i.e. (4.57) times `2 sinh(x/2)` as power series); the size `scaledBernoulli_eq_zeta` (`C_k = (−1)^(k+1) 2ζ(2k)/(2π)^(2k)`) and `abs_scaledBernoulli_le`. `TangentNumbers.lean` (§4.7.2, tangent numbers): the derivative polynomials `tanDerivPoly n` (`P_n`, `Dⁿ tan = P_n(tan)`) with the recurrence (4.63) `coeff_tanDerivPoly_succ_zero`/`coeff_tanDerivPoly_succ`, nonnegativity, parity (`coeff_tanDerivPoly_eq_zero_of_even`), degree `n+1` with leading coefficient `n!`, the Leibniz identity `tanDerivPoly_succ_eq_sum`; `iteratedDeriv_tan` (`Dⁿ tan x = P_n(tan x)` for `cos x ≠ 0`) and `iteratedDeriv_tan_zero`; `tangentNumber j = p_{2j−1,0}` with `tangentNumber_one/two/three` (1, 2, 16); the formal series `tanDerivSeries` (solves `y' = 1 + y²`), the hyperbolic series `expNeg`, `coshSeries`, `sinhSeries`, `tanhSeries` (`derivative_tanhSeries`, `coshSeries_sq_sub_sinhSeries_sq`), `X_mul_tanhSeries` (`x tanh x = S(4x) − S(2x)`), `coeff_tanhSeries_odd/even`, the sign-twisted `tanSeries` with `derivative_tanSeries`, the uniqueness `eq_of_derivative_eq_one_add_sq`, and hence (4.62) `tangentNumber_eq_bernoulli`, `bernoulli_two_mul_eq_tangentNumber`, `tangentNumber_pos`, `bernoulli_den_dvd`, `odd_prime_dvd_den_bernoulli`. `TangentAlgorithm.lean` (§4.7.2, Algorithm 4.3 and growth): a `ℕ`-level model of Algorithm TangentNumbers (`tangentInit`, `tangentStep`, `tangentPass`, `tangentOuter`, `tangentNumbersModel`) with the loop invariant `tangentPass_spec`/`tangentOuter_spec` and correctness `tangentNumbersModel_eq` (`= tangentNumber j` for `1 ≤ j ≤ m`); the odd zeta function `oddZeta` with `one_sub_two_rpow_neg_mul_zetaReal`; (4.64) `tangentNumber_div_factorial_eq_zeta` (and `_eq_oddZeta`), (4.65) `neg_one_pow_mul_bernoulli_div_factorial`, `zetaReal_two_mul_sub_one_le` (`ζ(2k) − 1 ≤ 8/4^k`), `tendsto_zetaReal_two_mul`, and the asymptotic equivalences (4.66) `abs_bernoulli_isEquivalent` and `tangentNumber_isEquivalent` (`T_k ∼ 2(2k−1)!(2/π)^(2k)`). `AGM.lean` (§4.8 intro): the AGM iteration `agmStep`/`agmSeq`/`agmA`/`agmB` for positive reals: positivity, the AM–GM sandwich `agmB_le_agmA_succ`, monotonicity from index 1, the gap identity `agm_gap_succ` (`(√a_j − √b_j)²/2`), the linear and quadratic gap bounds `agm_gap_succ_le_half`/`agm_gap_succ_le_sq`, `agm_gap_le_half_pow`, the generic `quadratic_decay` and `agm_gap_le` (`≤ 8b_1((a_1−b_1)/(8b_1))^(2^j)`); the limit `AGM a b` with `tendsto_agmA`/`tendsto_agmB`, the bracket `agmB_le_AGM`/`AGM_le_agmA`, `min_le_AGM`/`AGM_le_max`, `AGM_comm`, `AGM_self`, `AGM_step` (invariance under one step), `AGM_smul` (homogeneity); the iteration count `agm_gap_le_two_pow`/`agm_iterations` (`Nat.clog 2 n + 1` steps give `8b_1/2^n`). `EllipticIntegrals.lean` (§4.8.1): `ellipticK`, `ellipticE` (θ-forms of (4.67)), `ellipticK_zero`, `ellipticE_zero`, `ellipticE_le_pi_div_two`, `pi_div_two_le_ellipticK`, the two-sided (4.69) bound `ellipticK_bounds`; **Gauss's theorem (4.68)**: `agmIntegral a b = ∫_0^∞ dt/√((t²+a²)(t²+b²))` with `agmIntegral_self` (`π/(2c)`), the Landen–Gauss substitution `landen`/`agmIntegral_landen` (via `integral_image_eq_integral_abs_deriv_smul`), `agmIntegral_agmSeq`, `agmIntegral_eq_pi_div_AGM` (`J(a,b) = π/(2 AGM(a,b))`), the `t = tan θ` substitution `agmIntegral_one_eq`, `integral_inv_sqrt_eq_pi_div_AGM` (`∫_0^{π/2} dθ/√(a²cos²θ+b²sin²θ) = π/(2 AGM(a,b))`) and `one_div_AGM_one` (`1/AGM(1,k) = (2/π) K(√(1−k²))`). `AGMLog.lean` (§4.8.2): `agmLog x = (π/2)/AGM(1, 4/x)` with the exact identities `agmLog_eq_ellipticK` (`= K(√(1 − 16/x²))` for `x ≥ 4`) and `agmLog_eq_integral`; argument expansion `log_two_pow_mul`, `log_pow_two_pow` and the error transport `abs_agmLog_two_pow_mul_sub`/`abs_agmLog_pow_sub`; the iteration count: `agm_ratio_succ` (`√(b_j/a_j) ≤ b_{j+1}/a_{j+1}`), `agm_ratio_rpow_le`, `agmSeq_shift`, `agm_ratio_one_half_le` and `agm_log_iterations` (`2⌈lg n⌉ + 1` steps give `a_j − b_j ≤ 8/2^n` for `AGM(1,k)`, `2^(−n) ≤ k ≤ 1`). `ThetaFunctions.lean` (§4.8.3): `theta3`, `theta4` (ℤ-sums), `theta2`; summability for `|q| < 1`; one-sided forms `theta3_eq_one_add`/`theta4_eq_one_add`, `theta4_eq_theta3_neg`, `theta2_eq_tsum_int`; the parity split of `ℤ²` (`evenEquiv`, `oddEquiv`, `tsum_prod_int_split`, `flipEquiv`, `tsum_eq_zero_of_neg_comp`) and the two AGM identities `theta3_mul_theta4` (`θ₃θ₄ = θ₄²(q²)`) and `theta3_sq_add_theta4_sq` (`(θ₃²+θ₄²)/2 = θ₃²(q²)`); bounds `one_le_theta3`, `theta3_sub_one_le`, `one_sub_theta4_le`, `theta4_le_theta3`, `theta4_pos`; `AGM_theta_step`, `AGM_theta_pow`, `AGM_theta` (`AGM(θ₃²(q), θ₄²(q)) = 1`), `nomeK`/`nomeK'`, `AGM_one_nomeK'` (`AGM(1,k') = 1/θ₃²`) and (4.77) `ellipticK_nome` (`K(√(1−k'²)) = (π/2)θ₃²(q)`). `ThetaModular.lean` (§4.8.3 continued): `theta2Int q = ∑_ℤ q^{a(a+1)}` (`θ₂ = q^{1/4}·theta2Int`), the Landen-type identities `θ₃² − θ₄² = 2q·θ₂Int(q²)²` and `θ₂Int(q)² = 2θ₃(q²)θ₂Int(q²)`, hence **Jacobi's identity** `theta2_pow_four_add_theta4_pow_four` (`θ₂⁴ + θ₄⁴ = θ₃⁴`), `nomeK_sq_add_nomeK'_sq`, `ellipticK_nomeK` (`K(k) = (π/2)θ₃²(q)`, (4.77) in textbook form); the bridge to Mathlib's `jacobiTheta₂` at `τ = is` for `q = nome s = exp(−πs)` (`theta3_nome_eq`, `theta4_nome_eq`, `theta2_nome_eq`) and Jacobi's imaginary transformation `θ₃(e^{−π/s}) = √s θ₃(e^{−πs})`, `θ₂ ↔ θ₄` (`theta3_nome_inv`, `theta2_nome_inv`, `theta4_nome_inv`) from `jacobiTheta₂_functional_equation`; (4.78) `log_inv_nome` (`π K(k')/K(k) = ln(1/q)`) and (4.79) `sasaki_kanada` (`ln(1/q) = π/AGM(θ₂²(q), θ₃²(q))`). `AGMLogBound.lean` (§4.8.2 continued): the error bound (4.73) by an elementary split of Gauss's integral `∫_0^∞ dt/√((1+t²)(k²+t²))` at `t = 1` (`integral_inv_sqrt_sq_add` = `arsinh(1/k)`, `integral_agmLogPhi`, `integral_inv_mul_sqrt_Ioi` = `arsinh 1`, remainders `agmLogRem` with `0 ≤ r₂ ≤ min(t/2, k²/(4t))` and `0 ≤ r₁ ≤ k²/(2t³)`): `abs_pi_div_AGM_sub_log_le` (`|(π/2)/AGM(1,k) − ln(4/k)| ≤ (k²/4)(2 − ln k)` on `(0,1]`), the textbook form `abs_pi_div_AGM_sub_log_le_bz` (`≤ 4k²(8 − ln k)`), `abs_agmLog_sub_log_le` (`|agmLog x − ln x| ≤ (4/x²)(2 + ln(x/4))` for `x ≥ 4`), and (4.71) explicitly, `pi_div_AGM_eq_log_mul` (`= ln(4/k)(1 + ε)`, `|ε| ≤ k²/2`); (4.70) to first order, `abs_ellipticK_sqrt_sub_log_le` (`|K(k') − ln(4/k)| ≤ (k²/4)(2 − ln k)`).
- Deferred-proof sweep (2026-10-17): `RectangularSplitting.lean` gains the transposition identity `classical_split_eq_modular_transpose`; `StirlingRefinement.lean`: `factorial_le_stirling_refined` (`n! ≤ √(2πn)(n/e)^n e^{1/(12n)}`, from Mathlib's exact series for `log s_n − log s_{n+1}`); `AsymptoticExamples.lean` gains `harmonic_sub_log_sub_gamma_ge` (`H_N − ln N − γ ≥ 1/(8(N+1))`, so (4.31) is `Θ(1/N)`); `ErrorFunctionSeries.lean`: `erf_eq_integral` (`erf x = (2/√π)∫_0^x e^{−u²}`), `erf_neg`, (4.22) `hasSum_erf_series`, (4.23) `hasSum_erf_exp_series`/`erf_eq_exp_mul_erfExpSum` (`erf x = (2/√π)e^{−x²}∑ 2^j x^{2j+1}/(2j+1)‼`, via the ODE `S' = 1 + 2xS` of the series); `LegendreRelation.lean`: derivatives of `K`, `E` in the modulus (`hasDerivAt_ellipticK/E`, differentiation under the integral), `k E' = E − K`, `k k'² K' = E − k'² K`, and the **Legendre relation** (4.72) `legendre_relation` (`E K' + E' K − K K' = π/2`, `0 < k < 1`) with `legendre_relation_sqrt_half` (`2EK − K² = π/2` at `k = 1/√2`).
- `ErrorFunctionSeriesTail.lean` (2026-12-13, §4.5 continued): the truncation error of the positive series (4.23) for `x ≥ 0`: term ratio `erfExpTerm_succ` (`t_{j+1} = t_j·2x²/(2j+3)`), `erfExpRatio N x = 2x²/(2N+3)`, the geometric domination `erfExpTerm_add_le` (`t_{N+k} ≤ t_N r^k`), the tail `erfExpSum_tail_le` (`∑_{j≥N} t_j ≤ t_N/(1 − r)` for `r < 1`), the brackets `erfExpSum_bracket` and `erf_bracket` (`(2/√π)e^{−x²}∑_{j<N} t_j ≤ erf x ≤ (2/√π)e^{−x²}(∑_{j<N} t_j + t_N/(1 − r))`); the size of the omitted term through `two_pow_mul_factorial_le_doubleFactorial` (`2^N N! ≤ (2N+1)‼`), `erfExpCoeff_le_inv_factorial`, `erfExpTerm_le_pow_div_factorial` (`t_N ≤ x·x^{2N}/N!`), and Algorithm 4.2's `j₀` criterion for this series, `erfExpSum_tail_le_two_pow` (`∑_{j≥N} t_j ≤ x·2^{−n}/(1 − r)`).
- `SecondAGMLog.lean` (§4.8.4): every `q ∈ (0,1)` is a nome (`nome_log`), Sasaki–Kanada for all `0 < q < 1` (`sasaki_kanada'`), the second AGM logarithm `log_eq_pi_div_four_div_AGM` (`ln x = (π/4)/AGM(θ₂²(q⁴), θ₃²(q⁴))`, `q = 1/x`), `theta2_pow_four` (`θ₂(q⁴) = q·θ₂Int(q⁴)`), generic sparse-series tails (`tsum_pow_le_of_le`, `theta3_trunc`, `theta2Int_trunc`) and the §4.8.4 truncations `theta3_pow_four_trunc` (`1 + 2q⁴ + 2q¹⁶ + O(q³⁶)`), `theta2_pow_four_trunc` (`2q + 2q⁹ + 2q²⁵ + O(q⁴⁹)`) with explicit tails, the precision condition `x ≥ 2^{n/36}` ⇒ tails `≤ 2·2^{−n}/(1 − q⁴)` (`theta3/theta2_pow_four_error_le`), and the AGM start `AGM_sq_sq` (`AGM(a², b²) = AGM(a² + b², 2ab)/2`) with Ex. 4.45's identities.
- `ComplexAGM.lean` (§4.8.5): `arctan_eq_im_log` (`arctan x = ℑ ln(1 + ix)`), `arcsin_eq_arctan'`, `arccos_eq_arctan`, Euler `exp_mul_I_eq`, the Karatsuba identities `complex_mul_three_products`/`complex_sq_two_products`, and the FFT transform-count model `fftCost` with the first four rows of Table 4.1 (`2/3`, `1`, `2`, `4/3`).
- `BinarySplitting.lean` (§4.9 intro): the arctan series `arctanTerm`/`hasSum_arctanTerm` (Mathlib `Real.hasSum_arctan`) with the tail bound `abs_arctan_sub_sum_le` and `abs_arctan_sub_sum_le_two_pow` (`|x| ≤ 1/2`, terms `j ≤ n/2` ⇒ error `≤ 2^{−n}`); the exact rational `arctanNum`/`arctanDen` (`sum_arctanTerm_div_eq`, `Q = q^{2N+1}∏(2j+1)`) with `log_arctanDen_le` (`O(n log n)`) and `log_factorial_mul_pow_le` (exp: `O(n)`); the divide-and-conquer identities `div_add_div_eq`, `sum_div_eq_sum_mul_prod_erase_div`; the cost (4.80) in the quasi-linear model `quasiLinearCost m = m lg m`: `two_pow_mul_quasiLinearCost_div_le`, `binary_splitting_cost_le`, `clog_le_logb_add_one`, and `binary_splitting_cost` (`∑_{k≤⌈lg n⌉} 2^k M(n lg n/2^k) ≤ 4 (lg n)² M(n)`, i.e. `α = 2`).
- `ArctanBinarySplitting.lean` (§4.9, repeated application): `arctan_sub_arctan`, the reduction `arctan_eq_arctan_rat_add` (`arctan x = arctan(p/q) + arctan((qx − p)/(q + px))`) with `delta_nonneg_le`, `delta_lt_inv` (`0 ≤ δ ≤ x − p/q`, `δ < 1/q`); the iteration `bitBurstQ i = 2^{2^{i+1}}`, `bitBurstRem`, `bitBurstNum` with invariants `bitBurstRem_bounds` (`0 ≤ r_i < 1/Q_i`), `bitBurstNum_lt` (`p_i < Q_i = √Q_{i+1}`), `bitBurstNum_div_lt`; `arctan_eq_sum_bitBurst`, `arctan_le_self`, `arctan_bitBurstRem_lt`, `abs_arctan_sub_sum_bitBurst_le`/`_clog_le` (`⌈lg n⌉` rationals give `2^{−n}`), and the `α+1` cost `repeated_binary_splitting_cost` (`≤ 8 (lg n)³ M(n)`).
- `SinCosBinarySplitting.lean` (§4.9.1, Algorithm SinCos as theorems): the block digits `sinCosDigit` (`0 ≤ p_i < 2^{2^i}`, `sum_sinCosDigit_div` = the `2^{k+1}`-bit truncation, error `< 2^{−2^{k+1}} ≤ 2^{−n}`), `tailSum` (`x_j = y_j + x_{j+1}`), step 6 as the complex product `sinCosProd c s k j = ∏_{i≥j}(c_i + i s_i)` (`sinCosProd_re/_im` are the two formulae, `sinCosProd_exact : = exp(i x_j)`, so `S_j = sin x_j`, `C_j = cos x_j`), the perturbation lemma `norm_prod_sub_prod_le` and the error theorem `sinCos_error` (`|S₀ − sin x| ≤ 2(k+1)ε(1+2ε)^{k+1}`), `pow_lt_two_pow_of_digit`.
- `Holonomic.lean` (§4.9.2 intro): `IsHolonomic` (polynomial-coefficient ODE), `IsPRecursive` (polynomial-coefficient recurrence), examples `isHolonomic_exp/sin/cos/log`, `RationalRatio.isPRecursive` (hypergeometric ⇒ P-recursive); the algebraic theory in a differential field extension `B/A` (Mathlib `Differential`/`DifferentialAlgebra`): `iterDeriv`, `derivSpan`, `IsDFinite` (derivatives span a f.g. `A`-module), closure `IsDFinite.add`/`IsDFinite.mul`, and the equivalence with a linear ODE over `A` (`IsDFinite.exists_relation`, `isDFinite_of_relation`).
- `BitBurst.lean` (Theorem 4.2's skeleton): bit blocks `blockNum`/`bitBlock` (bits `a+1..b`, `< 2^{b−a}`, `< 2^{−a}`), Theorem 4.2's `burstBlock x i` (numerator `< 2^{2^i}`, value `< 2^{1−2^i}`, `sum_burstBlock` = the `2^k−1`-bit truncation, exact for `n`-bit `x`), the telescoping `sum_shift_sub`/`eq_sum_shift_sub` (`f(x) = ∑ f_i^*(r_{i+1})`), `iteratedDeriv_comp_const_add`, `IsHolonomic.comp_const_add` (translation), `isHolonomic_of_inhomogeneous` (`b′E − bF`), `isHolonomic_arctan`, the translated arctan coefficient recurrence for formal power series `arctan_shift_coeff_recurrence`, `arctan_v_recurrence`, `arctan_s_recurrence`, the 3×3 `arctanStepMatrix` with `arctan_step_matrix_eq`, and (4.81) `matProd`/`vec_eq_matProd_mulVec`.
- `ContourIntegration.lean` (§4.10): (4.83) `hasSum_cauchy_coeff` (Cauchy's coefficient formula on the unit disc, from Mathlib's `cauchyPowerSeries`), the discrete sums `aliasSum` (4.84) with roots-of-unity orthogonality `sum_zpow_primitiveRoot`, the aliasing identity (4.85) `aliasSum_eq_tsum`/`aliasSum_sub_eq` (`S_{j,k} − a_j = ∑_{m≥1} a_{j+mk}`), the geometric error `norm_aliasSum_sub_le`, and the Bernoulli instance (4.86)/(4.87): `bernoulliCoeff` (`= B_l/l!`, `l ≠ 1`), `norm_bernoulliCoeff_le` (`≤ (π²/3)(2π)^{−l}`), `bernoulli_aliasSum_sub_eq`, and the relative error `norm_bernoulli_aliasSum_sub_le` (`O((2π)^{−k})`).
- `Exercises.lean` (MCA Ch. 4 exercises, formal parts; prose answers in the ledger's exercises section): Ex. 4.1 — the formal logarithm `logSeries A = ∫ A′A⁻¹` (`derivative_logSeries`, `logSeries_unique`, `logSeries_one`, `logSeries_exp`, `logSeries_mul`), the truncation locality `X_pow_dvd_logSeries_sub` (`A ≡ B mod X^{n+1}` ⇒ `ln A ≡ ln B`), `integral_add/sub/zero`, `X_pow_dvd_integral`, and the Newton doubling cost `sum_cost_le` (`M(2m) ≥ 2M(m)` ⇒ `∑_{k<L} M(2^k) ≤ M(2^L)`); Ex. 4.2 — the odd–even reciprocal: `coeff_odd_mul_rescale_neg_one` (`s(x)s(−x)` is even), `oddEvenT`, `mul_rescale_neg_one_eq_expand` (`s(x)s(−x) = t(x²)`), `inv_eq_rescale_mul_expand_inv` (`1/s = s(−x)(1/t)(x²)`), `X_pow_dvd_inv_sub_oddEven` (precision doubling), `cost_recurrence_le` (`T(n) ≤ T(n/2) + cM(n)` ⇒ `T ≤ T(1) + 2cM(n)`); Ex. 4.3 — the order-`k` Taylor iteration `taylorInverseStep` with the Lagrange remainder `taylorInverseStep_sub`, the bounds `abs_sub_taylorInverseStep_le`, `taylorInverseStep_order` (`|x − x_{j+1}| ≤ (ML^k/k!)|x − x_j|^k`), and the generic convergence `iterate_le_of_order`; Ex. 4.4 — the forward Horner scheme `forwardHorner` (`T_{j+1} = T_j y + a_{j+1}`, `y = 1/x`, `∑_{i≤j} a_i x^i = x^j T_j`), the tail bounds `abs_tsum_sub_sum_le_two_mul`/`abs_tsum_sub_sum_le_term` (tail ≤ last term for decreasing `|a_i|`, `|x| < 1/2`), and the stopping criterion `stop_criterion_iff`, `abs_tsum_sub_forwardHorner_le`; Ex. 4.5 — `exp_series_terms_of_small` (`|r| ≤ 2^{−m}`, `md ≥ n+2` ⇒ `2^{−n}`), the doubling/series cost `doubling_cost_ge` (`n/m + m ≥ 2√n`) and `doubling_cost_sqrt` (optimum `m = k − j = √n`); Ex. 4.6 — `exp` from `ln` by the order-`k` iteration `expViaLogStep k x z = z ∑_{m<k}(x − ln z)^m/m!` (`= taylorInverseStep exp log`), `abs_log_sub_log_le`, the relative error `expViaLogStep_relative_error` (`ρ' ≤ (3·2^{k−1}/k!) ρ^k`), and the cost sum `geometric_cost_le` (`∑ T(n/k^i) ≤ T(n)·k/(k−1)`); Ex. 4.7 — the `k`-bit loss of `k` squarings: `two_pow_mul_le_one_add_pow_sub_one` (`2^k ε ≤ (1+ε)^{2^k} − 1`), `one_add_pow_sub_one_le_two_mul` (`≤ 2·2^k ε`), `logb_one_add_pow_sub_one_ge` (bits lost ≥ `k`); Ex. 4.8 — `expm1` doubling without loss: the sharp step bound `abs_expm1_relError_step_le` (factor `1 + expm1 x`), `expm1DoublingSeq`/`_exact`, `prod_one_add_le_exp_sum`, `sum_expm1_two_pow_le`, and `expm1DoublingSeq_relError` (amplification `∏(1 + expm1(r2^i)) ≤ exp(xeˣ)`); Exercise 4.9: `log1p`, `log1p_reduction` (`log1p x = 2 log1p (x/(1+√(1+x)))`), `div_one_add_sqrt_eq` (reduced argument `= √(1+x) − 1`), `sqrt_sub_one_le_half`, `reduced_relError_le` (reduction does not amplify relative error), and `relError_sub_one` (forming `y − 1` from rounded `y` costs `−log₂(y−1)` bits); Exercise 4.10: `sinhExpm1 u = u(2+u)/(2(1+u))`, `sinh_eq_sinhExpm1`, `sinhExpm1_eq` (`(u + u/(1+u))/2`), `sinh_eq_sign_mul_sinh_abs` (`sinh x = ±sinhExpm1 (expm1 |x|)`, one `expm1`, no cancellation), `cosh_eq_expm1`, `sinhExpm1_mono`, `mul_sinhExpm1_le`, and `sinhExpm1_relError_le` (well conditioned in `u`); Exercise 4.11: `exp_eq_sinh_add_sqrt` (White's `exp x = sinh x + √(1+sinh²x)`), `hasSum_sinh_series`/`hasSum_sinh_series'` (odd part of the exp series, in powers of `x²`), `sqrt_sub_eq_inv`, `exp_eq_inv_sinh_abs_add_sqrt` (stable form for `x ≤ 0`), `sinh_add_sqrt_relError_le` (`s ↦ s + √(1+s²)` well conditioned for `s ≥ 0`), and `exp_eq_tanh_half` (`exp x = (1+tanh(x/2))/(1−tanh(x/2))`); Exercise 4.12: the counting monad `Counted` (`nsMul`/`nsSq` cost 1, scalar ops free), `powersC`/`hornerC`/`binPowC` with value and cost lemmas, `classicalEvalC`/`modularEvalC` proven equal to `polyEval` with *derived* non-scalar counts `j + k − 2` (`classicalEvalC_total`) and `j + k − 3 + ⌊log₂ j⌋ + popcount j − 1` (`modularEvalC_total`, `≤ modularNonscalar` by `log_add_digits_sum_le`), `digits_sum_le_log_add_one`, and `splitting_example` (`12 = 3·4`: 5 and 6); Exercise 4.13: `ratioHorner`/`ratioHorner_eq` (Horner in the ratio direction over stored powers), `coeff_eq_prod_ratio`, `coeff_shift_eq_prod_ratio`, `innerPoly_eq_ratioHorner`, `scaledHornerC` (outer Horner carrying block ratios), `prod_range_mul_eq`, and `ratioEvalC` with `ratioEvalC_val` (`= polyEval` when `a_{i+1} = r_i a_i`) and `ratioEvalC_mul`/`_sq` (same non-scalar cost as classical); Exercise 4.14: `wordsOf` (`⌈b/w⌉`), `ratioScalarWords`/`naiveScalarWords` (explicit `c(d)` as word counts), `ratio_multiplier_size`, `ratioScalarWords_eq_one` (`c(d) = 1` for `d < 2^w`), `size_factorial_gt`/`size_factorial_le` (`size(d!) = Θ(d log d)`); Exercise 4.15: `exp_mul_expIntegral_eq_text` ((4.27) in the text's `j = 1..k` indexing), `expTail_lt`, `abs_asymptoticRemainder_lt` (the strict `|R_k| < k!/x^(k+1)` of (4.28)); Exercise 4.16: the entire function `Ein` (`EinTerm`, `summable_EinTerm`, `hasDerivAt_Ein` with `EinDeriv z = (1−e^(−z))/z`, `hasSum_EinDerivTerm`), its real restriction `EinR` (`Ein_ofReal`, `hasDerivAt_EinR`, `EinR_eq_integral` = `∫_0^x (1−e^(−t))/t`), and the principal-value-free definitions `E1Ein z = −γ − Log z + Ein z` (`hasDerivAt_E1Ein`) and `EiEin x = γ + ln|x| − Ein(−x)` (`hasDerivAt_EiEin`); Exercise 4.17: `exp_mul_expIntegral_bounds` (`1/x − 1/x² < e^x E₁(x) < 1/x`); Exercise 4.18: `egf` (exponential generating function over a `ℚ`-algebra), `binomialTransform`, `algebraMap_inv_factorial_mul_choose`, `egf_binomialTransform` (`S = e^z s`), `egf_eq_exp_neg_mul` (`s = e^(−z) S`); Exercise 4.19: `choose_div_succ_eq`, `sum_choose_alt_div_succ` (`∑ C(m,l)(−1)^l/(l+1) = 1/(m+1)`), `sum_choose_alt_div_eq_harmonic` (binomial transform of `(−1)^(j−1)/j` is `H_n`), `einCoeff`, `exp_mul_egf_ein` (formal `e^z Ein = ∑ H_j z^j/j!`), `harmonic_le_self`, `sum_antidiagonal_exp_EinTerm`, `hasSum_exp_mul_Ein` (the identity as convergent series on `ℂ`); Exercise 4.20: `altOddSum` (`∑ C(n,j)(−1)^j/(2j+s)`), `altOddSum_succ`, `altOddSum_eq` (closed form `2^n n!/∏(s+2i)`), `prod_odd_eq_doubleFactorial`, `altOddSum_one`, `exp_mul_egf_erf` (formal), `sum_antidiagonal_erf_exp`, `erf_eq_exp_mul_erfExpSum'` ((4.23) from (4.22) by Cauchy product); Exercise 4.21: `Gamma_eq_exp_stirling_div` (`Γ(x) = e^(L+R)/∏(x+i)`), `Gamma_stirling_relError` (dropping `|R| ≤ ε` costs relative `2ε`), `abs_prod_one_add_sub_one_le` (product of `δ` rounded factors: relative `≤ e^(δη) − 1`), `shift_necessary` (`2^(−n)` accuracy needs `2πx' + ln(2π²x') ≥ n ln 2`); Exercise 4.22: `inv_Gamma_eq_prod_mul_inv_Gamma_add` (`1/Γ(z) = ∏(z+i)/Γ(z+δ)` for all `z`), `inv_Gamma_eq_Gamma_one_sub_mul_sin` (reflection for `1/Γ`), `inv_Gamma_approx_relError`, `norm_prod_one_add_sub_one_le_prod`/`norm_prod_one_add_sub_one_le` (complex product rounding), `Gamma_I_mul_mul_Gamma_neg`, `norm_Gamma_I_mul_sq` (`|Γ(iy)|² = π/(y sinh πy)`), `norm_Gamma_I_mul_sq_le` (`≤ 4π e^(−πy)/y`), `norm_Gamma_half_add_I_mul_sq` (`|Γ(1/2+iy)|² = π/cosh πy`); Exercise 4.23: `stirling1` (unsigned Stirling numbers of the first kind, three-term recurrence), `sum_stirling1_mul_pow` (generating function `∏(x+i)`), `sum_stirling1` (`= n!`), `stirlingC` (the `c_k` of (4.88)), `stirlingC_one`, `stirlingC_ge` (`≥ k!/(4k(k+2))`), `convergentTerm` (+ `_pos`), `pow_div_ge_exp_neg`, `convergentTerm_ge` (`≥ e^(−2N)/(4K(K+2))` for `K ≤ N`), `convergentTerm_gt_stirling_floor` (the convergent series cannot beat (4.38)'s `e^(−2πN)` with `K ≤ N` terms); Exercise 4.25: `finiteFrac_eq_backR` ((4.43) with `b₀ = 0`: `a₁/b₁+⋯a_k/b_k = a₁R₁/R₀`), `backR_sub_two`, `finiteFrac_two_eq` (the proof itself is `approximant_eq_backR` in `ContinuedFractionEval.lean`); Exercise 4.26: `tailFracX` (tail with terminal value `x`, `tailFracX_zero`, `tailFracX_succ`, `tailFracX_nonneg`), `tailFracX_eq_nums_dens` (the hint: `b₀ + y_k(x) = (P_k + P_{k−1}x)/(Q_k + Q_{k−1}x)`), `approximant_eq_nums_div_dens` ((4.44), independent of Mathlib's `convs_eq_convs'`); Exercise 4.27: `cfStep` (`[[b_j,1],[a_j,0]]`), `cfProdRange`/`cfProd` (ordered products), `cfProdRange_add` (segments compose: parallel/binary-splitting evaluation), `cfProd_zero` (`P_{−1} = 1, Q_{−1} = 0`), `cfProd_eq` (`M_1⋯M_k = [[Q_k,Q_{k−1}],[P_k,P_{k−1}]]`), `approximant_eq_cfProd`; Exercise 4.28: `det_cfStep` (`= −a_j`), `det_cfProdRange`, `det_cfProd` (`= (−1)^k a_1⋯a_k`), `det_continuants` (`Q_kP_{k−1} − P_kQ_{k−1} = (−1)^k a_1⋯a_k`); Exercise 4.29: `diff_eq_prod_div` (closed form `D_k = (−1)^{k−1}a_1⋯a_k/(Q_kQ_{k−1})`), `diff_succ'` ((4.46) rederived; the original proof is `diff_one`/`diff_succ` in `ContinuedFractionEval.lean`); Exercise 4.30: `approximant_between_consecutive` and `theorem_4_1` (Theorem 4.1 packaged from the §4.6 lemmas); Exercise 4.31: `erfcCF_pos`, `erfcCFDen_zero`, `erfcCF_prod_num` (`a₁⋯a_{k+1} = k!/2^k`), `erfcCF_dens_ge` (`Q_j ≥ x^j`), `erfcCF_abs_diff_le` (`|D_{k+1}| ≤ k!/(2^k x^(2k+1))`), `factorial_sq_mul_two_pow_le_factorial`, `erfcCF_abs_diff_le_erfcTermMag` (the fraction's step is at most the asymptotic series' term); Exercise 4.32: `cfStep_entry_le`, `cfProdRange_entry_le` (entries of `n` bounded-integer step matrices `≤ (2B)^n`), `splitting_levels_cost_le` (product-tree levels cost `≤ 8 L M(m)` in the quasi-linear model); Exercise 4.33: `abs_sum_perturbed_sub_le` (linear normalization: error `≤ ε∑|t|`), `abs_sum_sq_perturbed_sub_le` (squares of nonnegative terms: relative `≤ 2ε+ε²`), `sum_abs_le_sqrt_card_mul_sum_sq` (Cauchy–Schwarz `∑|t| ≤ √(N∑t²)`); Exercise 4.34: `IsConstRecSol` (`f_ν + f_{ν+2} = 2K f_{ν+1}`), `isConstRecSol_pow`, `IsConstRecSol.add/smul/eq_of_init/exists_eq_comb` (general solution `Aλ^ν + Bμ^ν` for distinct roots), `roots_of_one_lt` (`K > 1`: real roots `K ± √(K²−1)`, product 1), `roots_of_lt_one` (`0 < K < 1`: conjugate roots `K ± i√(1−K²)` on the unit circle); Exercise 4.35: `bernoulliKernel` (`κ_k = (2−4^k)C_k`, coefficients of `x/sinh x`), `kernel_mul_sinh` (`(2S(x) − S(2x))(e^x − e^(−x)) = 2x`), `coeff_even_mul`, `coeff_sinhSeries`, `kernel_conv_eq` (`κ` inverts `1/(2m+1)!`), `error_propagation` (`e = ρ ∗ κ`), `abs_scaledBernoulli_ge`, `abs_bernoulliKernel_eq/_le`, `kernel_amplification_ge` ((a): `≥ (4^k−2)·6/π²`), `kernel_amplification_le` ((b): `≤ π⁴/18`); Exercise 4.36: `div_exp_sub_one_add_half_even` (`x/(e^x−1) + x/2` is even), `bernoulli_odd_eq_zero'`, `scaledBernoulliPowerSeries_eq` ((4.57) packaged), `tangentNumber_eq_bernoulli'` ((4.62) in the text's indexing `T_j = (−1)^(j−1)2^(2j)(2^(2j)−1)B_{2j}/(2j)`); Exercise 4.37: `abs_bernoulli_two_mul_eq`, `abs_tangentNumber_eq` (`|T_k| = 2(4^k−1)(2k−1)!ζ(2k)/π^(2k)`), `abs_tangentNumber_bounds`, `log_factorial_bounds` (Stirling two-sided), `log_abs_tangentNumber_bounds` (`2k ln k − 4k − ln 2k ≤ ln|T_k| ≤ 2k ln k + 3`), `log_bernoulli_den_le` (`≤ 4k ln 2`), `log_bernoulli_num_den_bounds` (`2k ln k − 8k ≤ ln|num| + ln den ≤ 2k ln k + 6k + 3`); Exercise 4.38: `tangentStep_eq_coeff` (one update of Algorithm TangentNumbers = one instance of (4.63)), `algorithm_tangentNumbers_correct` (packaging `tangentNumbersModel_eq`); Exercise 4.39: `eval_one_tanDerivPoly_nonneg`, `eval_one_tanDerivPoly_le` (`P_n(1) ≤ 2^n(n+1)!`), `coeff_tanDerivPoly_le_eval_one`, `size_coeff_tanDerivPoly_le` (entries have `≤ 2m(lg 2m + 2)` bits), `tangentAlgorithmBits` (bit-cost model), `tangentAlgorithmBits_le` (`≤ m²·2m(lg 2m + 2) = O(m³ log m)`); Exercise 4.40: the secant polynomials `secDerivPoly` (`Dⁿ sec = Q_n(tan) sec`, `iteratedDeriv_sec`, `iteratedDeriv_sec_zero`), coefficient recurrence `coeff_secDerivPoly_succ`/`_succ_zero`, `_nonneg`, `_eq_zero_of_lt`, `_top` (`q_{n,n} = n!`), `secantNumber` (`S_k = q_{2k,0}`; `1, 1, 5`), the in-place model `secantInit`/`secantStep`/`secantPass`/`secantOuter`/`secantNumbersModel`, `secantStep_eq_coeff`, `secantPass_spec`, `secantOuter_spec`, `secantNumbersModel_eq` (correctness), `secantNumbersModel_three` (`1, 1, 5, 61` by `decide`); Exercise 4.41: `recipSeries` (`∑ x^k/(k+1)!`), `X_mul_recipSeries`, `bernoulliPowerSeries_mul_recipSeries` ((4.56) as a reciprocal), `newton_reciprocal_step`/`_dvd` (Newton doubling for reciprocals), `scaled_coeff_eq_num` (`(B_k/k!)·k!·den B_k = num B_k`), `logb_two_le_self`, `quasiLinearCost_sq_log_le` (`M(n² lg n) ≤ 3n²(lg n)²`); Exercise 4.42: `seriesExp` (Algorithm SeriesExponential, `k b_k = ∑ j a_j b_{k−j}`), `derivative_mk_seriesExp` (`B' = A'B`), `logSeries_mk_seriesExp` (`log B = A`: (a)), `stirlingLogCoeff`, `stirlingTerm_eq_stirlingLogCoeff` ((4.38) terms as `a_j/x^j`), `stirlingCoeff` with `_zero/_one/_two/_three` (`1, 1/12, 1/288, −139/51840`), `bernoulli_four'`; Exercise 4.43: `second_order_deduction` (algebra of (4.69)+(4.70) ⇒ `ln(4/k) = (1−k²/4)K' + k²/4 + O(k⁴ ln(4/k))` with explicit constants), `second_order_expansion` (with the proven `A = 3π/16`), `agmLog2`, `abs_agmLog2_sub_log_le` (transport of an effective bound to `x`), `agmLog2_precision` (`x⁴ ≥ 256(c₁ ln x + c₂)2^n` gives `n` bits); Exercise 4.44: `abs_two_mul_log_mul_AGM_sub_pi` (`|2 ln(4/k) AGM(1,k) − π| ≤ (k²/2)(2 − ln k)`), `abs_pi_approx_exp` (`π ≈ 2j AGM(1, 4e^(−j))`), `abs_log_two_approx` (`ln 2 ≈ (π/2)/(m AGM(1, 2^(2−m)))`), `pi_div_two_div_le_AGM`, `abs_log_two_approx_of_pi` (error propagation from an approximate `π`); Exercise 4.45: `methodA_eq`/`methodB_eq` (the two ways to get `2θ₂θ₃`, `θ₂²+θ₃²` from two products), `methodA_relError_le` (amplification `≤ 3`), `methodB_amplification` (relative error `ε(a²+b²)/(2ab) ≥ εb/(2a)`), `theta2_le_two_rpow_div` (`θ₂(q) ≤ 2q^(1/4)/(1−q)`); Exercise 4.46: `fftCost_complex_mul_eq_two_mul`/`_sq_eq_two_mul` (doubling principle), `complex_reciprocal_via_norm`/`complex_sqrt_via_norm` (Table 4.1's `31/9`, `16/3` re-derived), `complex_reciprocal_improved` (`26/9`), `complex_division_improved` (`10/3`), `complex_sqrt_improved` (`8/3`), `complex_agm_iteration_improved` (`4`), `complex_log_improved` (`8 lg n`).
- Exercise 4.47: (4.80) for `M(m) = m^c`, `1 < c ≤ 2` — level costs are geometric with ratio `2^(1−c)` (`two_pow_mul_div_rpow`, `binary_splitting_cost_pow`), `N = n lg n` gives `(lg n)^c M(n)` (`binary_splitting_cost_pow_eq`), so `α = c ≤ 2` (`rpow_logb_le_sq`).
- Exercise 4.48: `IsHolonomicOn`; Salvy's `exp(x²) + x/(1−x²)` is holonomic (`salvyFun_ode`, `salvyFun_isHolonomicOn`: explicit second-order annihilator; `exp_sq_ode`, `ratPart_ode` for the summands).
- Exercise 4.49: bit-burst cost `O(M(n) log² n)` — per-step root sizes `burstStepSize n i = n + n lg n/2^i` sum geometrically (`quasiLinearCost_add_le`, `quasiLinearCost_div_two_pow_le`, `sum_quasiLinearCost_burstStepSize_le`), total `≤ 56 (lg n)² M(n)` (`bit_burst_cost`).
- Exercise 4.50: partial fractions `1/(z^k−1) = (1/k)∑ w^m/(z−w^m)` (`sum_primitiveRoot_div_eq`), `S_{j,k}` as a contour integral (`aliasSumFun`, `aliasSumFun_eq_circleIntegral`), Cauchy coefficients (`cauchyCoeff`, `hasSum_cauchyCoeff`), and (4.85) from the contour integral by dominated convergence (`aliasSumFun_sub_cauchyCoeff`, `hasSum_circleIntegral_div_pow`, `aliasSumFun_sub_cauchyCoeff_eq_tsum`).
- Exercise 4.51: sample reductions for `S_{2j,k}` of (4.86) — conjugation to `r ≤ k/2` (`sample_reduce_conj`), evenness to `r ≤ k/4` for even `k` (`exp_two_pi_div_pow_half`, `sample_reduce_even`); odd `k`: `S_{2j,k} = S_{2j,2k}` (`bernoulli_aliasSum_odd`) and the `O((2π)^(−2k))` bound (`norm_bernoulli_aliasSum_sub_le_odd`).
- `EllipticEAGM.lean` (§4.8.2, towards Brent–Salamin): Gauss's formula for the second-kind integral along the AGM — `agmK`/`agmE` (`I(1,x)`, `J(1,x)`), `agmK_landen` (`f(x) = (2/(1+x)) f(2√x/(1+x))`), `agmE_eq_sub_deriv` (`g = x²f − (1−x²)x f'`), `agmE_landen`, `agmJ`/`agmJ_landen` (`J(a,b) = 2J(a₁,b₁) − ab·π/(2AGM)`), `agmDeficit_succ`/`agmDeficit_zero_eq` (telescoping), `agmDeficit_bounds`, `tendsto_two_pow_mul_agm_gap`, `summable_agm_c_sq`, and `agmJ_eq_tsum`: `J(a,b) = (a² − ∑ 2^(j−1) c_j²) π/(2AGM(a,b))`, `ellipticE_eq_AGM_sum`: `E(k) = (1 − ∑ 2^(j−1) c_j²) K(k)`.
- `BrentSalamin.lean` (§4.8.2): `agmCsq` (`c_j² = a_j² − b_j²`, `agmCsq_succ`: `c_{j+1} = (a_j − b_j)/2`), `salaminB0 = 1/√2` (self-complementary, `ellipticK_salaminB0`: `K = π/(2AGM)`), `salaminSum = ∑_{j≥1} 2^(j+1) c_j²`, `salamin_identity` (`π(1 − T) = 4AGM²`), `salamin_denominator_pos`, and **Salamin's formula** `salamin_formula`: `π = 4 AGM(1, 1/√2)²/(1 − ∑_{j≥1} 2^(j+1) c_j²)`; the iterate `salaminS` (`s_N = 1/2 − ∑_{j≤N} 2^j c_j²`, `salaminS_succ`), `salaminApprox N = 2a_{N+1}²/s_N`, tail decomposition `salaminS_eq`/`salaminTail_le` (`r_N ≤ (4/7)2^N (a_N−b_N)²`), `salaminS_limit_gt` (`s_∞ > 1/3`), one-sided bounds `salaminApprox_sub_pi_le`/`le_salaminApprox_sub_pi`, the self-validating bound `abs_salaminApprox_sub_pi_le`: `|π_N − π| ≤ 7·2^N (a_N − b_N)²` (`N ≥ 1`), and `tendsto_salaminApprox`.
- `PiBinarySplitting.lean` (§4.9.1 applied, for the `AzBigExpFloat` constant `π`): `atanTerm q k = 1/((2k+1) q^(2k+1))`, the pairs `atanPair q j = atanTerm q (2j) − atanTerm q (2j+1) ≥ 0`, `sum_atanPair_eq` (`N` pairs = `2N` terms), `hasSum_atanTerm` (DLMF 4.24.3 at `1/q`, from `Real.hasSum_arctan`), the alternating-series bounds `∑_{j<N} atanPair ≤ arctan(1/q) ≤ ∑_{j<N} atanPair + atanTerm q (2N)` (`arctan_inv_bounds`, from `Antitone.alternating_series_le_tendsto`), `atanTerm_le_half_pow` (`≤ 2^(−w−5)` once `(4N+1) b ≥ w+5`, `2^b ≤ q`) and Machin's formula `pi_eq_machin` (`Real.four_mul_arctan_inv_5_sub_arctan_inv_239`).
- `Ln2BinarySplitting.lean` (§4.9.1 applied, for the `AzBigExpFloat` constant `ln 2`): `atanhTerm q k = 1/((2k+1)q^(2k+1))`, `atanhInv q = atanh(1/q) = ln((q+1)/(q−1))/2` (`atanhInv_eq`, from Mathlib's `hasSum_log_one_add_inv`), the exact bracket `0 ≤ atanhInv q − ∑_{k<N} t_k ≤ (4/3) t_N` for `q ≥ 2` (`sum_le_atanhInv`, `atanhInv_sub_sum_le`), `t_N ≤ (1/q)^(2N+1)`, exact rational partial sums `atanhNum/atanhDen` (`sum_atanhTerm_eq_div`, `atanhDen q N = q^(2N+1) ∏(2j+1)`), the Machin-like identity `ln 2 = 18 atanh(1/26) − 2 atanh(1/4801) + 8 atanh(1/8749)` (`log_two_eq_atanh`, via the rational equation `(27/25)^9 (8750/8748)^4/(4802/4800) = 2`), and the bracket `log_two_mem_Icc` of width `(4/3)(18t₁ + 2t₂ + 8t₃)` (`log_two_bracket_width`).

<a id="texts-610"></a>
### `Texts/CohenLenstra/`

- Formalization of H. Cohen & H. W. Lenstra, Jr., *Primality Testing and Jacobi Sums* (Math. Comp. 42 (1984)) — the APR-CL paper proper, successor to the `Texts/CrandallPomerance/Chapter4` arc (namespace `Azurite.CL`).
- `Proposition_4_1.lean` (paper §4, selection of auxiliary numbers): **the function `e(t)`** (computable; `e(t) = 2` for odd `t`, `2·∏_{q prime, q−1∣t} q^(v_q(t)+1)` for even `t`; exact prime factorization proven: `v_p(e t) = v_p(t)+1` iff `p−1 ∣ t` for odd `p`, `v_2(e t) = v_2(t)+2`; Table 1 guards `e(2)=24`, `e(12)=65520`, `e(60)=6814407600`) and **Proposition (4.1)**: the paper's condition (2.3) — `a^t ≡ 1 (mod s)` for all `a` coprime to `s` — holds **iff `s ∣ e(t)`** (`proposition_4_1` on the unit group + coprime-naturals corollary).
- Proof as in the paper: odd `t` via `a = −1`; even `t` by CRT-splitting the unit group (`unitsCRT`, `Nat.recOnPosPrimePosCoprime`) down to prime powers, with Mathlib's cyclicity of `(ZMod (p^k))ˣ` for odd `p` and, at `p = 2`, the element `5` of order `2^(k−2)` against an elementary two-adic bound `a^(2^(k−2)) ≡ 1 (mod 2^k)` for odd `a`.
- Also the paper's §4 growth bound `e_le`: `e(t) ≤ 2t·∏_{d∣t}(d+1)`, plus a wholesale Table 2 guard (`e(5040)` = its full 27-prime factorization).
- `Characters.lean` (paper §6): **(6.1) characters mod `q` separate points of `(ℤ/q)ˣ`** (`eq_6_1`, via Mathlib's `MulChar` duality; `card_mulChar_eq`: the character group has order `q−1`) and **(6.2) the set `Y_q`** — for each prime `p ∣ q−1` a character `χ_{p,q}` of order exactly `p^(v_p(q−1))` exists (`exists_mulChar_orderOf_eq`) and any set containing one for each `p` generates the full character group (`closure_eq_top_of_forall_orderOf`), by the general finite-group fact `closure_eq_top_of_forall_exists_orderOf` (a subset with an element of order `p^(v_p(|G|))` for each prime `p` generates `G`, by Lagrange).
- `Theorem_6_3.lean`: **Theorem (6.3), the master reduction** — if `t, s` satisfy (2.3), `gcd(n, st) = 1`, and for every prime `r ∣ n` and prime `p ∣ t` there is an exponent `l` with `χ_{p,q}(r) = χ_{p,q}(n)^l` (all `q ∣ s` with `p ∣ q−1`) and `r^(p−1) ≡ (n^(p−1))^l mod p^(v_p(s))` (the paper's p-adic (6.4)/(6.5) at finite level), then **(2.5)**: every divisor `r ∣ n` is `≡ n^i (mod s)` with `i < t` (`theorem_6_3`; CRT exponent + closure induction over `X_q` + separation + prime-power lift via the unit `r·n^(−l)`).
- Reusable: `pow_eq_pow_of_modEq` (monoid exponent-killing), `pow_pow_modEq_one` (`a ≡ 1 mod p ⟹ a^(p^k) ≡ 1 mod p^(k+1)`), `units_pow_prime_pow_eq_one`, `sub_one_dvd_of_dvd_e`/`dvd_of_two_le_factorization_e` (primes in `e(t)`), `modEq_prod_of_pairwise_coprime`.
- `Lemma_7_3.lean` (paper §7): **Lemma (7.3), the Gauss-sum Frobenius congruence** — for prime `n` with `q ∤ n` and any characters `χ`/`ψ` of `ℤ/q` into a commutative ring, `χ(n)^n·τ(χ,ψ)^n ≡ τ(χ^n,ψ) (mod nR)` (`lemma_7_3`; the paper's `τ(χ)^(n−σ_n) ≡ χ(n)^(−n) mod nB` multiplied free of units, with the Galois twist eliminated via `σ_n(τ(χ)) = τ(χ^n)` — no Galois action or localization needed; quotient-ring Frobenius + `gaussSum_mulShift`).
- `Corollary_7_5.lean`: **Corollary (7.5)** — (7.3) raised to a group-ring exponent `β = Σ ν(x)·σ_x`: `∏_x (χ^x(n)^n·τ(χ^x,ψ)^n)^ν(x) ≡ ∏_x τ((χ^x)^n,ψ)^ν(x) (mod nR)` (`corollary_7_5`; σ_x-twists = instances at `χ^x`, β-powers = products with multiplicities) + ideal form `corollary_7_5_mem` (any ideal containing `n`) + reusable `dvd_prod_sub_prod` (congruences multiply).
- `Lemma_7_17.lean`: **roots of unity separated by `𝔯 = rB + 𝔫`** (`lemma_7_17`: `ζ ≡ 1 mod I + (r)` forces `ζ = 1`, via `∏(1−ζ') = p^k` and `I ∩ ℤ ⊆ nℤ`).
- `Theorem_7_8.lean`: **Theorem (7.8), the converse** — a verified congruence `u^n ≡ ζ^(e₀)·σ(u) (mod I)` (the paper's (7.9), unit-free, with `σ_n` an abstract endomorphism the models provide) plus the finite (6.4)-data forces `χ(r) = ζ^(f·m)` = the paper's `χ(r) = η^(l_p(r))` (`theorem_7_8`; both telescopings (7.11)/(7.13), the period (7.12), unit-cancellation mod `I + (r)` via the Gauss-sum product formula, root separation via (7.17), and ℤ-divisibility exponent arithmetic).
- This is the theorem that turns one Gauss-sum test per pair `(p,q)` into the character condition feeding Theorem (6.3).
- `Proposition_7_18.lean`: **the finite (5.1) engine** — lifting-the-exponent for odd `p` (`dvd_pow_p_sub_one_step`/`dvd_pow_p_pow_sub_one`: `v_p(A^(p^j)−1) = c+j` exactly) and `exists_pow_modEq_of_exact` (if `v_p(a−1) = c ≥ 1` exactly and `p^c ∣ b−1`, then `b` is a power of `a` mod `p^D` for every `D`, by digit-lifting); **Proposition (7.18)**: `p ≥ 3` and `n^(p−1) ≢ 1 mod p²` imply (6.4) at every depth (`proposition_7_18`, the engine at `c = 1` + Fermat).
- **Theorem (7.19)** (in `Theorem_7_8.lean`): if (7.9) passes with a *primitive* `p^k`-th root (`p ∤ e₀`), then (6.4) holds (`theorem_7_19`; order analysis of `u = τ(χ)^β` mod `𝔯` giving the paper's (7.22), then LTE + the engine — no (5.2)/p-th-root step needed).
- `Lemma_7_23.lean` (the `p = 2` methods; engine's 2-adic branch `exists_pow_modEq_of_exact_two` with exact `c ≥ 2` in `Proposition_7_18.lean`): **Lemma (7.23)** — `a^((n−1)/2) ≡ −1 mod n` forces `v_2(r−1) ≥ v_2(n−1)` for every prime `r ∣ n`, equality iff Legendre `(a/r) = −1` (`lemma_7_23`; order analysis + Euler's criterion); **Proposition (7.24)** — `n ≡ 1 mod 4` + such a witness give (6.4) at `p = 2` (`proposition_7_24`); **Proposition (7.25)** — `n ≡ 3 mod 8` + `2^((n−1)/2) ≡ −1 mod n` give (6.4) at `p = 2` (`proposition_7_25`; supplementary law forces `r ≡ 1` or `n mod 8`, engine with base `n²`, unit-division by `n` in the second case).
- `Equation_8_2.lean` (paper §8 opening): **(8.2)/(8.3) unit-free** — `τ(χ^(a+b),ψ)·j(χ^a,χ^b) = τ(χ^a,ψ)·τ(χ^b,ψ)` for `a+b ≢ 0 mod p^k` (`eq_8_2`, via Mathlib's `jacobiSum_mul_nontrivial`) + **`jacobiSum_pow_mem`** (Jacobi sums of the χ-power family lie in `ℤ[μ]` for a primitive `p^k`-th root `μ` — the fact that makes the Jacobi-sum reformulation computable without `ζ_q`).
- `Theorem_8_5.lean`: **Theorem (8.5), the Jacobi-sum test** — defs `Mset`/`minv`/`mAct`/`αc`/`βc` ((8.4)/(8.11); nonneg coefficients per Remark (8.9a)); the (8.12)-identity coefficient-wise (`exponent_identity`, floor arithmetic) and at product level (`tau_product_identity` via `Pprod_reindex`); the chain `j^α = τ^((n−σ_n)β)` as the unit-free `j^α·σ(u_β) = u_β^n` (`jacobi_tau_identity`); and **`theorem_8_5`**: the congruence (8.8) `∏ j(χ^(a·x*),χ^(b·x*))^(αc x) ≡ ζ' mod I` implies hypothesis (7.9) of Theorems (7.8)/(7.19) for the family `(M, βc∘minv)` with the same `ζ'` — the whole §7 converse machinery driven by a test inside `ℤ[ζ_{p^k}]`.
- **Lemma (8.12) fully proven** (`lemma_8_12`): the (7.6)-condition for β from (8.6), via the ring hom `σ_x ↦ x^p mod p^(k+1)` (`pow_p_modEq_lift`), the division-algorithm identity (8.14) (`eq_8_14_coeff`), the sum-reindexing (`sum_mAct_pow_modEq`), and the (8.16) valuation `T ≡ (p−1)p^(k−1) mod p^k` (`sum_pow_M_modEq`, generator-enumeration + block-split + 1-units sum) — so the whole soundness pipeline (8.8) ⟹ (8.5) ⟹ (7.8)/(7.19) ⟹ (6.3) ⟹ (2.5) is sorry-free.
- `Theorem_9_1.lean` (paper §9, `p = 2` tests, `β = 1`): **(9.1)** `k = 1`: `q^((n−1)/2) ≡ ζ' mod I` ⟹ (7.9) with root `χ(−1)^((n−1)/2)·ζ'` (`theorem_9_1`, via `gaussSum_sq`); **(9.3)** `k = 2, n ≡ 1 mod 4`: `j(χ,χ)^((n−1)/2)·q^((n−1)/4) ≡ ζ'` ⟹ (7.9) same `ζ'` (`theorem_9_3`, via (8.2) + `τ(χ²)² = q`); **(9.5)** `k = 2, n ≡ 3 mod 4`: `j(χ,χ)^((n+1)/2)·q^((n−3)/4) ≡ ζ'` ⟹ (7.9) with `χ(−1)·ζ'` (`theorem_9_5`, + same-ψ (7.2) `tau_mul_tau_inv` and one domain-cancellation of `q`).
- Reusable: `isQuadratic_of_orderOf`, `chi_neg_one_sq`. `Theorem_9_10.lean` (paper §9, `k ≥ 3`): **Theorem (9.10), the triple-Jacobi-sum test** — index set `M2set` = {x : 1 ≤ x < 2^k, x ≡ 1 or 3 mod 8} ((9.9); a subgroup of `(ℤ/2^k)ˣ` mod `2^k`, closure needing `8 ∣ 2^k`: `mAct2_mem`/`minv2_residue`/`minv2_mem`); the per-exponent (9.8) `τ(χ^(3m))·(j(χ^m,χ^m)·j(χ^m,χ^(2m))) = τ(χ^m)³` from two applications of (8.2) (`eq_9_8`; (9.7)'s triple Jacobi sum inlined as the product of two Jacobi sums); the (9.13) identity `(n−σ_n)β = (3−σ₃)α` coefficient-wise (`eq_9_13_coeff`, just two Euclidean decompositions — no guards) and at product level (`tau_product_identity_M2`), assembled into the unit-free `j^α·σ(u_β) = u_β^n` (`jacobi_tau_identity_M2`); and **`theorem_9_10`**: the congruence (9.11) `∏ (j(χ^(x*),χ^(x*))·j(χ^(x*),χ^(2x*)))^(αc x) ≡ ζ' mod I` implies (7.9) for the family `(M2set, [3·minv(·)/2^k])` with the same `ζ'`.
- **The (7.6)-condition (9.14) fully proven** (`eq_9_14`): summing Euclidean decompositions over `M` and reindexing along the action of 3 (the paper's `σ_x ↦ 1` hom, (9.15)–(9.17)) gives `Σ_{x∈M} [3x/2^k] = 2^(k−2) − 1` (`eq_9_18`, via the block-of-eight enumeration `Σ_{x∈M} x = 2^(k−1)(2^(k−2)−1)`, `sum_M2`), which is odd — so the whole `p = 2, k ≥ 3` soundness pipeline (9.11) ⟹ (7.8) ⟹ (6.3) is sorry-free.
- `Theorem_9_19.lean` (paper §9, `k ≥ 3`, `n ≡ 5, 7 mod 8`): **Theorem (9.19), the companion test** — (9.20) `∏(j·j')^{αc}·j(φ,φ³)² ≡ ζ' mod I` (φ = χ^{2^{k−3}}, order 8 at every level) implies (7.9) for the same `(M2set, [3·minv/2^k])` family with root `χ(−1)·ζ'` (`theorem_9_19`), via the unit-free (9.21) (`jacobi_tau_identity_M2_neg`).
- Ingredients: the `(n+σ_{−n})β = (3−σ₃)α + 2Σσ` identity coefficient-wise (`eq_9_13_coeff_neg`, with a nonneg representative `nneg ≡ −n`; negation-floor helper `div_add_div_of_add_eq`: `[A/N]+[B/N]+1 = m` when `A+B = mN`, `N∤A`) and at product level (`tau_product_identity_M2_neg`); the (7.2)-pairing `σ_n(u)·σ_{−n}(u) = χ(−1)·q^{2^{k−2}−1}` (`sigma_pair_M2`, via `tau_mul_tau_inv` + (9.18), odd exponent collapses the sign); and **(9.22)** `(∏_{x∈M}τ(χ^x))² = q^{2^{k−2}−1}·j(φ,φ³)²` by induction on k (`eq_9_22`; base = (8.2) + `τ(χ⁴)² = q`; step pairs with the χψ-twist via **Hasse–Davenport (9.23)** `χ(4)·τ(χ)·τ(χψ) = τ(χ²)·τ(ψ)` (`eq_9_23`) and doubles down a level (`M2set_succ`, `card_M2set`), the χ(4)-factor dying by (9.17)).
- (9.23) reduces to `j(χ,ψ) = χ(4)·j(χ,χ)` (`jacobiSum_quadratic`), proved by the [5, §20.4] counting argument: substitution `s = 1−2x` + fiber count `#{s : s² = w} = 1 + ψ(w)` (`card_sq_fiber`), with the abstract order-2 character identified with Mathlib's `quadraticChar` on a generator (`psi_eq_quadraticChar`, plus `q_ne_two`).
- Reusable: `orderOf_pow_odd`, `chi_neg_one_pow_odd`. Remarks (9.24a/b) recorded as blueprint prose.
- **All of §9 is now formalized** — `p = 2` coverage: k = 1 (9.1), k = 2 (9.3/9.5), k ≥ 3 (9.10/9.19).
- `Method_10_2.lean` (paper §10, choice of the ideal): **Method (10.2)** — `𝔪 = (n, h(ζ))` for monic `h` with `(h mod n) ∣ (Φ_m mod n)`, over the reused CP model `CycM m = ℤ[x]/(Φ_m)` at general coprime m: `sigmaN` (the endo σ_n : ζ ↦ ζ^n via `AdjoinRoot.lift`, ζ^n again primitive) with `map_sigmaN_eq_of_mem` (any stability inclusion upgrades to the (10.1)-equality since σ_n^{φ(m)} = id, Euler); **`mIdeal_natCast_imp_dvd`** (`𝔪 ∩ ℤ = nℤ` in theorem_7_8's exact hIZ shape: lift to `a = U·n + V·h + W·Φ` in ℤ[X], reduce mod n, monic degree-≥1 `h̄` divides a constant — degree count by monicity alone, no NoZeroDivisors, so composite n is fine); **`mIdeal_sigmaN_mem`/`mIdeal_sigmaN_map_eq`** (σ-stability from the paper's checkable "ζ̄^n is a zero of h mod n" = `h(ζ^n) ∈ 𝔪`); **`sigmaN_sub_pow_mem`/`map_sigmaN_eq_of_prime`** (the (1.3)-Frobenius `σ_n(α) ≡ α^n mod n`: freshman's dream in (ℤ/n)[X] via `map_frobenius_expand` + identity Frobenius of ZMod n, pulled back along `aeval ζ` — so for prime n EVERY ideal ∋ n is σ-stable); `mIdeal_eq_span_natCast` (deg h = φ(m) degenerates to 𝔪 = nℤ[ζ]; uniqueness awaits (10.5)).
- Berlekamp is inessential: h-finding is generator-side, and the verified Cantor–Zassenhaus rail (`EqualDegreeSplitting`/`Factorization`) is the natural fit — for prime n, `Φ_{p^k} mod n` is squarefree with all factors of degree exactly f (pure equal-degree case).
- `Method_10_3.lean` (**Method (10.3)**, the kernel construction — avoids (10.2)'s large-coefficient h): abstract CommRing `F` (⊇ ℤ/n; the paper's `(ℤ/n)[T]/(g)`), endo ρ, and β passing the (10.4)-checks `β^{n^f−1} = 1`, `β^{(n^f−1)/p} − 1 ∈ F^*`, `ρ(β) = β^n` ⟹ `ζ̄ = β^{(n^f−1)/p^k}` kills `Φ_{p^k}` (**`eval₂_cyclotomic_prime_pow_eq_zero`**: geometric sum × the UNIT `ζ̄^{p^{k−1}} − 1` = `ζ̄^{p^k} − 1 = 0`, via `cyclotomic_prime_pow_eq_geom_sum` + `geom_sum_mul` — the unit demand, not mere nonvanishing, is load-bearing in rings with zero divisors); `lambdaHom` (λ : ℤ[ζ_m] → F by `AdjoinRoot.lift`), `mKernel = ker λ` with `natCast_mem_mKernel`/`mKernel_natCast_imp_dvd` (𝔪 ∩ ℤ = nℤ from the two F-side facts `(n:F) = 0` and `(a:F) = 0 → n ∣ a`), the intertwining `lambdaHom_sigmaN` (λ∘σ_n = ρ∘λ from `ρ(z) = z^n`, via `rho_pow`), and `mKernel_sigmaN_mem`/`mKernel_sigmaN_map_eq` (σ-stability; equality by (10.2)'s finite-order upgrade — the paper's "as before").
- Congruence-checking mod 𝔪 = apply λ, compare in F (no generators needed). Surjectivity of λ (ℤ[ζ]/𝔪 ≅ F) deferred to (10.5); computable F/ρ/β rail (AzPolyMod, `gcdOrFactor` unit-recognition-or-factor, Ben-Or `irreducibleOrFactor`) is §12–13 material.
- Reusable: `ringHom_aeval` (any RingHom commutes with ℤ-polynomial evaluation). `Proposition_10_5.lean` (**Proposition (10.5)**: every (10.1)-ideal has quotient ≥ n^f — the Methods' ideals are largest possible even for composite n): formalized as the independence statement `proposition_10_5` (Σ_{i<f} a_i ζ^i ∈ 𝔪 with n^j distinct mod m ⟹ n ∣ a_i ∀i): σ^j-translates give (10.6), `isUnit_one_sub_zetaBar_pow` (1 − ζ̄^x unit mod 𝔪 for m ∤ x, from ∏_{0<x<m}(1−ζ^x) = m + m invertible mod n), Vandermonde determinant = ∏(ζ̄^{n^j} − ζ̄^{n^i}) unit (`Matrix.det_vandermonde`), adjugate kills the coefficients (`Matrix.adjugate_mul`).
- Reusable: `intCast_mem_imp_dvd` (hIZ ℕ→ℤ). `Proposition_10_7.lean` (**Propositions (10.7)+(10.8)** — the (6.4)-dividend of the second method, and **the n ≡ 7 mod 8 gap-filler**): `proposition_10_7` = the confinement-to-(6.4) bridge (the [16, Thm 8.4]-role is played by our CP `theorem_4_3_3`): r ≡ n^i mod s (s = p-part of n^f−1) ⟹ engine of Prop (7.18) at b = r·n^{f−i}, a = n^f (2-adic branch needs v_2 ≥ 2 = the paper's k ≥ 2 proviso) ⟹ ∀D ∃l, r ≡ n^l mod p^D, with an Euler-totient exponent shift avoiding inverses; **`proposition_10_8`**: n ≡ 3 mod 4, F = (ℤ/n)[T]/(T²−uT−1), hypothesis `(X²−uX−1) ∣ X^{n+1}+1` (= ξ^{n+1} = −1, polynomial-level) ⟹ (6.4) at p = 2 — all (10.4)-checks and 4.3.3's symmetric-function condition DERIVED from ξ^{n+1} = −1 (ξ^{n²−1} = 1, half-power = −1 so the unit −2, e₁ = ξ+ξ^n = u, e₂ = ξ^{n+1} = −1).
- **p = 2 (6.4)-coverage now complete for every odd n** (n ≡ 1 mod 4: (7.24); n ≡ 3 mod 4: (10.8)); the deferred (7.26) is superseded, per the paper's own recommendation.
- **All of §10 formalized.** `Algorithm_11_1.lean` (paper §11, the central stage, opening): the (a)(b)(c)-outline mapped onto the formal inventory (blueprint), plus the step-(a) fallback formalized: **the trivial ideal `nℤ[ζ_m]` always satisfies (10.1)** (`span_natCast_natCast_imp_dvd` via model faithfulness, `span_natCast_sigmaN_mem`, `span_natCast_sigmaN_map_eq` via the finite-order upgrade) — no luck required, at the price of the largest quotient.
- `Procedure_11_2.lean` (**Procedure (11.2)**, odd-p (6.4)-dispatch): pass-branches = instantiations of the proven (7.18)/(7.19)/(8.5)/(10.7) (blueprint dispatch map); new formal content = **step (c) soundness `not_prime_of_eq_pow`** (n = a^k, k ≥ 2, n > 1 ⟹ composite).
- Computable p-th-root extraction (for the step-(c) test) DEFERRED to the §12–13 rail (user to supply the algorithm; naive bisection declined in favor of AzNat Newton-style at rail time).
- `Remark_11_4.lean` (**Remarks (11.4)**): the composite-verdict core **`isPrimitiveRoot_chi_natCast`** — for χ of order p^k mod q with q ∤ n, condition (11.3) `n^{(q−1)/p} ≢ 1 mod q` forces χ(n) to be a PRIMITIVE p^k-th root (n = g^j, (11.3) ⟺ p ∤ j, χ(g) of order p^k); with the (7.5)-completeness half (prime n passes (7.9) with primitive ζ — deferred to model instantiation), a primitive-ζ failure proves n composite, justifying both (11.2)(e)-verdicts.
- (11.4)(a) density-1/p + GRH least-q bound and (11.4)(c) practical speedups: blueprint prose (generator-side).
- `Procedure_11_5.lean` (**Procedure (11.5) + Remarks (11.6)**, the p = 2 (6.4)-dispatch): pass-branches = (7.24) (n ≡ 1 mod 4, Solovay–Strassen witness) and (10.8) (n ≡ 3 mod 4, ξ-test); both composite-verdicts PROVEN: **`euler_verdict_of_prime`** (prime n + Jacobi (a/n) = −1 ⟹ a^{(n−1)/2} ≡ −1, via `legendreSym.eq_pow` + Legendre–Jacobi at primes) and **`xi_pow_eq_neg_one_of_prime`** (prime n + ((u²+4)/n) = −1 ⟹ (X²−uX−1) ∣ X^{n+1}+1: nonsquare discriminant ⟹ irreducible (degree-2 no-root criterion) ⟹ F = 𝔽_{n²}; Frobenius sends ξ to the other root u−ξ — cannot fix ξ, else X^n − X of degree n has the n+1 distinct roots 𝔽_n ∪ {ξ} — so ξ^{n+1} = ξ(u−ξ) = −1).
- (11.6): u-existence (least-nonresidue + CRT) + GRH bounds + the runtime remark: blueprint prose; computable Jacobi symbol noted as a §12–13 rail item.
- **§11 procedures done through (11.6)**. `Algorithm_12_1.lean` (paper §12, detailed description, Step 1 — table preparation): the blueprint maps (a) onto our `e(t)` (Table 1 = our guards), (b1)/(b2) onto the test-theorem products; the correctness content **`jacobiSum_eq_sum_gen_pow`** — for a generator g with index table `1 − g^x ≡ g^{f(x)}` and ANY exponents (a,b): `j(χ^a,χ^b) = Σ_{x=1}^{q−2} χ(g)^{a·x+b·f(x)}` — identifies ALL the paper's table sums with formal Jacobi sums at once ((b2b) at (1,1); (b2f)'s j* second factor at (2,1); j# at (3·2^{k−3}, 2^{k−3})).
- The tabulated θ/α-powers are definitionally the (8.8)/(9.11)/(9.20)-products of Theorems (8.5)/(9.10)/(9.19); the coefficient-vector representation is `cycMBasis`.
- Step 2 (preliminary tests): (c) small divisors/MR = our `isPrime`; (d) gcd(t·e(t), n)-check supplies the central stage's coprimality; (e) the replacement `t' := least with s ∣ e(t')` — the paper's parenthetical proven: **`dvd_e_iff_exponent_dvd`** (Prop (4.1) in exponent form: s ∣ e(t') ⟺ exponent((ℤ/s)ˣ) ∣ t') and **`dvd_e_exponent_least`** (the least admissible t' IS the unit-group exponent, divides the old t, and divides everything admissible).
- Step 3 (Jacobi-sum tests): (f) λ_p init = the (7.18)-branch; (h1) the table identity **`alphac_decomp`/`prod_pow_alphac_decomp`** — with n = u·p^k + v the exponent splits EXACTLY as α(n) = u·θ + α(v) (coefficient-wise [nx/p^k] = ux + [vx/p^k]), so `j^{α(n)} = j₀^u·j_v` and the Step-1 tables assemble the (8.8)/(9.11)/(9.20)-test quantities (one generic CommMonoid lemma covers all three); verdict ≡ ζ^h = the ζ'-hypothesis of Theorems (8.5)/(9.x); (h2) h ≢ 0 mod p ⟹ primitive root ⟹ (7.19) (odd p) / (7.24)-witness at a = q (p^k = 2); (h3) = the deferred (7.26) as a pure optimization (non-load-bearing — λ₂ comes from (11.5)/(10.8) regardless).
- Step 4 (additional tests, = (11.2)(d)/(e) computationally): every branch maps onto proven inventory (`not_prime_of_eq_pow`, `isPrimitiveRoot_chi_natCast`, `alphac_decomp`, (11.4)(b)-verdicts, (7.19)/(7.24)); the "unable"-halt is the unconditional algorithm's honest incompleteness, never met by a certificate checker.
- FORK NOTED: for p = 2, n ≡ 3 mod 4 the (12.1)-algorithm routes through the deferred (7.26) (k = 2, q ≡ 1 mod 4), while §11's Procedure (11.5) used the proven (10.8)/ξ-route — our cert design resolves the fork toward (10.8).
- Step 5 (final trial divisions — the (2.5)-consumer): `not_prime_of_dvd_lt` ((l3)-verdict), `pow_t_mod_eq_one` (loop termination by (2.3)), and the capstone **`step5_prime`** — n < s², (6.3)'s (2.5)-conclusion, a clean sweep of `n^j mod s` for j ≤ i, and `n^i mod s = 1` imply n PRIME (composite n would have a prime divisor ≤ √n < s pinned to a tested candidate via the n^i ≡ 1-cycle).
- **The abstract soundness chain is now complete end-to-end: Jacobi-sum congruences ⟹ (7.9) ⟹ (7.8) ⟹ (6.5) ⟹ (6.3) ⟹ (2.5) ⟹ n.Prime.** (12.2): (a) the (a,b) = (1,1) choice needs `2^p ≢ 2 mod p²` (non-Wieferich, cf. our `bValue` guards) — a per-p checker verification; (b) §10/older-test improvements = the improvements paper's territory.
- `Implementation_13.lean` (paper §13, implementation notes — **the 1984 paper is now fully processed, §§4–13**): capacity guards `e(5040) > 1.5·10^52` (104 digits) and `e(55440) > 4.9·10^106` (213 digits) certified against our computable `e` (interpreter guards, like the Table 1/2 guards); rail-design notes recorded (per-p^k multiplication kernels — p^k = 16: 27/64 mults, 18-squaring; per-n table recomputation; f = 1-only §10 usage in 1984 vs our general formalization; the n²−1/[16 §8] Lucas combination).
- **Improvements paper opened** (Cohen–A.K. Lenstra 1987, blueprint chapter cli.tex): `Impl_1_1.lean` — table preparation deltas vs 1984 (tables store only RAW Jacobi sums, θ/α-powering moves to test time; 1987's j* = j(χ²,χ) and j# = j(φ³,φ) unsquared, still instances of `jacobiSum_eq_sum_gen_pow` at (2,1) and (3·2^{k−3}, 2^{k−3})); the incremental vector algorithm's correctness core **`zeta_pow_eq_neg_sum`** (for any root z of Φ_{p^k}: `z^l = −Σ_{i=1}^{p−1} z^{l−i·p^{k−1}}` for l ≥ φ(p^k)) — the reduction rule and the spec for the computable Φ_{p^k}-reduction kernel.
- `Impl_1_3.lean` ((1.3)(d)–(f)): flags `n ≡ 1 mod p^k` = §10's f = 1 route (β_{p^k} zeros of Φ_{p^k} in ℤ/n = our `lambdaHom`-data at F = ZMod n); the (4.4) Lucas–Lehmer stage's four outcomes incl. the give-up branch and outright BLS-primality; **`pow_even_modEq_one_mul`** — the (f)-claim `n^t ≡ 1 mod s₁s₂` (s₁ ∣ (n−1)(n+1)-side needs t EVEN — the (1.1)(a)-delta explained — + Prop (4.1) s₂-side + coprime CRT).
- (g)–(i3): λ_p for ODD p only (n^{p−1} ≢ 1 mod p² OR p ∣ f⁻f⁺; no λ₂ — f⁻ holds the full 2-power); per-n recomputed θ/α-products = our (8.5)/(9.10)/(9.19)-shapes; **(i1c) corrects a 1984-erratum** ((12.1)(b2e) had j₃ = j, correct is j² — `b2e_erratum_exponents` verifies the corrected exponents against (9.6); our (9.5)-formalization never inherited the error); (i2a) flagged p^k: test collapses into ℤ/n via λ(ζ) = β — exactly our `mKernel`/(10.3)-design.
- (j)–(l) + (1.4)/(1.5) — **§1 of the improvements paper complete**: additional tests always at k = 1, odd p only (the 1984 (7.26)-fork retired; our odd-p `theorem_7_19` covers everything; Fortran give-up caps: search from 20p+1, ≤ 50 candidates); final trial division = 1984 Step 5 verbatim (`step5_prime` et al. apply as-is); **(1.5): the unimplemented [6]-improvement is our proven `lenstraDivisors`** — the N^{1/3}-variant (320 digits at t = 55440) is available to our implementation at no new proof cost.
- `Impl_2_1.lean` (§2, trial division): **`trial_division_detect`** (one reduction `(n+1) mod p` classifies p ∣ n−1 / n / n+1 — one division serves n³−n) and **`prime_dvd_e_le`** (primes of e(t) are ≤ t+1, so B ≥ t+1 subsumes the gcd-screen, Remark (2.2)); (2.3)/(2.4) micro-optimization and Pollard notes recorded as rail/generator options. §3 ((3.1)–(3.8), prose): the MR-witness test = our proven-sound MR rejector; the 2^m-ary exponentiation of (3.6)–(3.8) = subsumed by our proven `slidingWindowPow` (already the npow of the Az-types), whose Mul+Square-genericity is exactly Remark (3.8)'s swap-the-routines design.
- `Impl_4_2.lean` (§4, Lucas–Lehmer stage, Test (4.2) = the n−1 side): **`zmod_mul_ne_zero_of_prime`** (the `prod`-verdict: a vanishing product of nonzero residues convicts n) and **`beta_zero_of_cyclotomic`** (the hand-off to step (i2a): the certified data p^l ∣ n−1, x^(n−1) = 1, x^((n−1)/p) − 1 a unit make β = x^((n−1)/p^l) a zero of Φ_{p^l} in ℤ/n — Test (4.2) IS Method (10.3)'s check-suite at f = 1, so `lambdaHom` instantiates verbatim); the (4.1) early-exit bound deferred to Remark (4.5).
- `Impl_4_3.lean` (Test (4.3) = the n+1 side): the quadratic ring `QuadRing` = (ℤ/n)[T]/(T² − uT − a) with norm form `quadNorm` (= product with the conjugate, `mul_conj_eq_quadNorm`); **`quad_irreducible`** (Jacobi symbol ((u²+4a)/n) = −1 ⟹ irreducible over 𝔽_n), **`root_pow_card_eq_conj`** (Frobenius swaps the roots: α^n = u − α; generalizes the a = 1 engine of (11.5)), **`pow_card_succ_eq_quadNorm`** (x^(n+1) = N(x) for every x ∈ A, prime n) and the verdict **`quadNorm_one_pow_eq_one`** (norm-one x with x^(n+1) ≠ 1 convicts n).
- `Impl_4_4.lean` (the Lucas–Lehmer test (4.4)): the final gcd check (f) is what certifies the unit conditions — **`isUnit_of_val_coprime`** + **`isUnit_of_isUnit_prod`** (every factor of a unit product is a unit) discharge the `hunit` of `beta_zero_of_cyclotomic`; **`jacobiSym_c1_of_euler`** ((c1): a^((n−1)/2) ≡ −1 ⟹ ((4a)/n) = −1, so Test (4.3)'s soundness applies to (ℤ/n)[T]/(T² − a)); **`beta_two_zero_of_cyclotomic`** ((c1) hands over the p = 2 flag data β_{2^l} = a^((n−1)/2^l) with no gcd, since −2 is a unit); **`root_pow_card_succ_eq_neg`** ((c2) verdict: α^(n+1) = −a for prime n) and **`root_pow_eq_neg_one_iff_dvd`** (a (c2) pass IS Proposition (10.8)'s hypothesis — why the 1987 algorithm has no λ₂).
- `Impl_4_5.lean` (Remarks (4.5)–(4.8)): the Lucas–Lehmer test's by-products as condition (6.4) — **`cond_6_4_two_of_c1`** ((c1) + Proposition (7.24)), **`cond_6_4_two_of_c2`** ((c2) + Proposition (10.8)), **`cond_6_4_of_test_4_2`** (odd p ∣ f⁻: Test (4.2)'s data is a Pocklington certificate for p^(v_p(n−1)), fed to (10.7) at f = 1 — the λ_p-initialization of (1.3)(g)); the f⁺-half and the (4.1) bound await (5.2).
- `Impl_4_9.lean` (Remarks (4.9)–(4.12), the arithmetic specs of A for the rail): coordinate element `quadElt u a x₀ x₁ = x₀ + x₁α`; **`quadElt_mul`** (general product), **`quadElt_mul_c1`**/**`quadElt_mul_c2`** (the three-multiplication Karatsuba schemes for u = 0 / a = 1), **`quadNorm_mul_coords`** (norm multiplicative ⟹ norm one preserved), **`quadElt_sq_of_quadNorm_one`** (two-multiplication combined squaring for norm-one elements), `quadNorm_root_sq_c2` + `root_pow_succ_eq_sq_pow` (α^(n+1) = (α²)^((n+1)/2) with α² norm one); (4.10) **`norm_one_candidate_spec`** ((α+m)/(ᾱ+m) = ((m²+a) + (2m+u)α)/(m(m+u)−a)), **`quadNorm_norm_one_candidate`**, **`norm_one_denominator_isUnit`** (denominator a unit for prime n — a non-unit convicts).
- `Impl_5_1.lean` (§5 opening, (5.1) = the p-adic form of (6.4), our finite-level rendering; the cost model): computable **`qCost`** (w(q) = Σ_{p ∣ q−1} c_{p^(v_p(q−1))} for a cost table c; guarded), and the `B ≥ 11` consequence of the standing assumption v_p(f⁻f⁺) = v_p(n²−1) for p ∣ 55440 (guarded).
- `Impl_5_2.lean` ((5.2)–(5.5)): the moduli **`s1`** (= ½∏_{p∣F} p^(v_p(t')+v_p(F)), `two_mul_s1`) and **`s2`** (per-q-prime parts `s2Part`, = the paper's (5.4)); lifting-the-exponent **`pow_prime_pow_modEq_one_lift`**; **`pow_modEq_one_s1_mul_s2`** (n^t' ≡ 1 mod s₁s₂ — exactly the exponents (5.2)/(5.4) support; with `coprime_s1_s2`); and the **(5.5) selection at spec level** (`procedure_5_2`, greedy `prune`, `totalCost`, `selection_5_5`; guarded on n = 1000003).
- `Impl_5_3.lean` (B1, the Lucas–Lehmer confinement at base level): the structure of A_r = (ℤ/r)[T]/(T²−uT−a) for prime r ∣ n by discriminant type (**`normOne_pow_cases`**: inert x^(r+1) = 1, split x^(r−1) = 1 via jointly injective evaluations, ramified x^(2r) = N(x) via a nilpotent), and **`test_4_3_confinement`**: Test (4.3)'s certified data gives r ≡ n^ε(r) mod p^v for every odd p with p^v ∣ n+1, ε(r) = [Δ inert mod r] independent of p; the 2-adic side `c1_two_adic`/`c2_two_adic` pins the parity to the same ε(r).
- `Theorem_6_3_LL.lean` (B2): **`theorem_6_3_LL`**, the generalized Theorem (6.3) for s = s₁s₂ — characters at the s₂-primes, the Lucas–Lehmer base congruence r ≡ n^ε(r) mod p (with the 2-adic exponent's parity = ε(r)) at the s₁-primes, `n^t' ≡ 1 mod s` in place of condition (2.3); conclusion (2.5) for the final trial division.
- The unit-order endgame is factored out as `modEq_pow_of_modEq_of_pow_modEq`. `Impl_5_3_Lift.lean`: **`cond_6_4_of_test_4_3`** (the f⁺ half of Remark (4.5): Test (4.3) data ⟹ (6.4) at odd p ∣ n+1 for every depth, via (10.7)) and the parity lemmas **`c1_parity`/`c2_parity`** (any 2-adic exponent taken at depth ≥ v+1 has parity ε(r)), which discharge the coherence hypothesis of `theorem_6_3_LL`.
- `Alignment.lean` (B3, Jacobi side): **`chi_eq_chi_pow`** turns Theorem (7.8)'s outputs χ(r) = ζ^(f·m_r) into Theorem (6.3)'s χ(r) = χ(n)^(m_r) with the same (6.4) exponent, via n = ∏ r^e and the order bound on n^(p−1) mod p^D (`pow_dvd_of_pow_modEq_one_odd`/`_two`, lifting the exponent).
- `Impl_5_6.lean` (Remarks (5.6)–(5.9)): **`step5_prime_sqrt`** (the size-tested final trial division of (5.6)/(5.9) — divide only when r² ≤ n — is sound) and **`remark_5_7`** (v_p(s₁s₂) = v_p(t') + v_p(n^(p−1)−1) for odd p ∣ t' dividing s, via `padicValNat_s1`/`padicValNat_s2` and the lifting-the-exponent equality `padicValNat_pow_sub_one_eq_sq`).
- `Impl_6.lean` (§6 opening, the computation ring): `CycModN m n` = (ℤ/n)[X]/(Φ_m), **`cycM_quot_equiv`** (ℤ[ζ_m]/(n) ≃+* CycModN m n — the abstract model's congruences ARE equalities in the computation ring), `cycModN_dim` (power basis of size (p−1)p^(k−1) = the vector encoding), `mk_mul_modByMonic` (multiplication = polynomial product mod the modulus), `cyclotomic_prime_pow_eq_sum` (Φ_{p^k} = Σ_{i<p} X^(i·p^(k−1))).
- `Impl_6_1.lean` ((6.1)/(6.2) + the λ-route): `karatsuba_identity` (the Appendix's generating identity); **`sigmaInv_spec`** (the (6.1) algorithm for σ_x⁻¹ on coefficient vectors is correct for any root of Φ_{p^k}: fold the corrections via the vanishing `sum_pow_root_cyclotomic_eq_zero`, reduce exponents, reindex by `sum_range_mul_mod`) and its model form `sigmaN_sigmaInv`; **(6.2) with an ERRATUM found**: the second pattern (−1 at l + j·p^(k−1)) is ζ^(l+m), not ζ^l as printed — `negPattern_sum`, computable `findH` with the corrected value and soundness `findH_spec` (guarded); `lambdaHom_sum` + `sub_mem_mKernel_iff` (the (i2a) comparison in ℤ/n IS the (10.3) congruence).
- `Impl_7.lean` (§7 test vectors): the 247-digit factor of 2^892+1 (`prime247_2_892`) and the 180-digit Table-4 prime, with every checkable §7 claim guarded against our definitions — divisibility, l∓, the eight flags, the q-prime set, and the "just sufficient" s₁s₂ > √n via `s1`/`s2`/`bigEnough` (failing without the largest q-prime).
- **The 1987 paper is now fully processed (§§1–7).** Implementation plan: `docs/aprcl_implementation_plan.md`.
- **Phase A1 DONE** — `AzPolyMod/Cyclotomic.lean` + `Equiv/Cyclotomic.lean`: the computable cyclotomic ring `CycT n p k = AzPolyMod (cyclotomicPrimePow (AzZMod n) p k)` with `sigmaT`/`sigmaInvT` ((6.1)), `findHT` ((6.2), corrected), `lambdaT` (Horner λ), all proven against the abstract model through **`reduceCycT : CycM (p^k) →+* CycT n p k`** (`reduceCycT_eq_iff`: congruence mod n in ℤ[ζ] IS equality in `CycT`).
- **Phase A4 DONE** — `Texts/CohenLenstra/Tables.lean`: q-primes, certified generators and index tables, and the Jacobi-sum vectors `jacobiSumT`, proven equal to the reduction of the abstract Jacobi sums (`jacobiSumT_eq_reduce`).
- **Phase A3 DONE** — `AzNat/JacobiSym.lean` + `Equiv/JacobiSym.lean`: the binary Jacobi symbol on `AzNat`, proven equal to Mathlib's `jacobiSym`.
- **Phase A2 DONE** — `AzZMod/Quad.lean` + `Equiv/Quad.lean`: the quadratic ring `QuadT n u a` with norm-one shortcut squaring, (4.10) candidates and `tryInv`, proven through the injective `toQuad`; the (4.3)/(4.4)/(4.10) verdict lemmas now take `u a : ZMod n` with a nonsquare-discriminant hypothesis (`not_isSquare_disc` recovers the Jacobi-symbol form).
- Further computable implementation until the paper is finished, per plan.

<a id="texts-611"></a>
### `Primality/APRCL/`

The certificate-and-checker implementation of the APR-CL test (namespace `Azurite.APRCL`): stage `Outcome`, the Lucas–Lehmer certificate `LLCert`/`llCheck`, the per-`(p,q)` Jacobi tests `jTest` in `CycT`, the full certificate `Cert` with checker `aprclCheck` and generator `generate`, `aprclTest : AzNat → Option Bool`; `Equiv/` proves both verdicts (`llCheck_true/false`, `aprclCheck_true/false`) via the common-ring chains (`JacobiChain`), the ℂ-alignment (`JacobiAlign`) and `theorem_6_3_LL`.

<a id="texts-612"></a>
### `Texts/GathenGerhard/Chapter14`

- Formalization of von zur Gathen & Gerhard, *Modern Computer Algebra* (3rd ed.), Chapter 14, toward polynomial factorization over finite fields — the consumer of the exhaustive polynomial generators (deterministic candidate streams in place of randomization, termination by theorem).
- `Theorem_14_2.lean`: **GG Theorem 14.2** — for `d ≥ 1`, `X^(q^d) − X ∈ F[X]` is the product of all monic irreducible polynomials of degree dividing `d` (`X_pow_card_pow_sub_X_eq_prod` over the duplicate-free factor set, membership characterized by `mem_normalizedFactors_X_pow_card_pow_sub_X_iff`), via the divisibility criterion `irreducible_dvd_X_pow_card_pow_sub_X_iff` (`f ∣ X^(q^d) − X ↔ deg f ∣ d`, hypothesis-free — both sides trivial at `d = 0`).
- The forward direction was already in Mathlib (`Irreducible.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X`); the REVERSE is ours: Fermat in `AdjoinRoot f` (a field with `q^n` elements) gives `a^(q^d) = a`, and `minpoly.dvd` + `AdjoinRoot.minpoly_root` absorb the book's gcd-descent (GG Example 6.19).
- Squarefreeness via separability (`galois_poly_separable`), replacing the book's double-root argument.
- `DistinctDegree.lean`: the **distinct-degree decomposition** `(g_1, …, g_s)` of nonconstant `f` — `ddFactor f i` = product of the degree-`i` slice of `f`'s prime-factor SET (`UniqueFactorizationMonoid.primeFactors`, each irreducible once regardless of multiplicity), `ddLength` = largest factor degree, `distinctDegreeDecomposition` the sequence.
- Proven: each part monic (`ddFactor_monic`) and dividing `f` (`ddFactor_dvd`, slice ⊆ factor set whose product is the radical), degree-`0` part `= 1` (`ddFactor_zero`), last part `≠ 1` (`ddFactor_ddLength_ne_one`), and for monic squarefree `f` the parts multiply back to `f` (`prod_distinctDegreeDecomposition`, fiberwise partition of the factor set by degree).
- The book's `F_3` example — `x(x+1)(x²+1)(x²+x+2)` decomposes as `(x²+x, x⁴+x³+x+2)` — is guard-verified on `AzPolynomial (AzZMod 3)`, with the quadratics' irreducibility checked by evaluating over the exhaustive enumeration of `F_3`.
- `Algorithm_14_3.lean`: **GG Algorithm 14.3 (distinct-degree factorization) + Theorem 14.4 (correctness)**, both rails, both with the book's **early abort** (once `deg f_i < 2(i+1)`, `f_i` is irreducible — `ddTail_early_abort`: the degree-`> i` factor set is a singleton — so the loop stops and emits `(1, …, 1, f_i)`, capping iterations at `max(m₁/2, m₂) ≤ (deg f)/2`).
- Abstract `distinctDegreeFactorization` (fuel-recursive `dddLoop`, fuel `deg f`); the computable rail lives in `AzPolynomial/DistinctDegreeFactorization.lean` (see the algorithm table).
- Both rails power `h_i` **mod the current `f_(i-1)`, not mod `f`** (the book's other remark; new reusable modular exponentiation `AzPolynomial.powModByMonic` in `AzPolyMod f_i`) — the invariant is the congruence `f_i ∣ h − x^(q^i)` (`dvd_powModByMonic_sub_pow`), descending along `f_(i+1) ∣ f_i`.
- Correctness `theorem_14_4` (= `distinctDegreeDecomposition`, one fuel induction over the invariants: `ddTail f i` closed-form loop variable, peeling `ddTail_succ`, termination `ddTail_eq_one_iff`, crux `gcd_X_pow_card_pow_sub_X_ddTail` = `gcd(x^(q^(i+1))−x, f_i) = g_(i+1)` via Theorem 14.2) transported to the Az rail by `map_toPoly_distinctDegreeFactorization` (representative-level `AzPolyMod` pow bridge `toPoly_val_pow` via the `AdjoinRoot` isomorphism), and instantiated at concrete prime moduli by `map_toPoly_distinctDegreeFactorization_azZMod` (over `AzZMod p`, `q = p` itself — via the new `Fintype (AzZMod m)` instance with `card_eq : card = m.toNat` in `AzZMod/Fintype.lean`).
- Guards run the book's `F_3` example plus abort-exercising cases (gapped `(x, 1, x³+2x+1)`, quartic tail skipping two rounds).
- `Lemma_14_6.lean`: **GG Lemma 14.6** — for `k ∣ q−1`, the k-th powers `kthPowers F k := (powMonoidHom k).range ≤ Fˣ` have order `(q−1)/k` (`card_kthPowers`) and equal `{a : a^((q−1)/k) = 1}` = `rootsOfUnity ((q−1)/k) F` (`mem_kthPowers_iff_pow_eq_one`); byproduct `card_rootsOfUnity_eq` (exactly `k` k-th roots of unity); book-faithful proof (roots bound `card_rootsOfUnity` + Fermat + homomorphism theorem `index_ker`/`index_mul_card` sandwich); field-level power-residue test `exists_pow_eq_iff_pow_card_sub_one_div_eq_one` — the counting fact behind equal-degree splitting (Cantor–Zassenhaus).
- `Lemma_14_7.lean`: **GG Lemma 14.7** (odd `q`, `k = 2` specialization) — the squares `kthPowers F 2` (= Mathlib `IsSquare`, `mem_kthPowers_two_iff_isSquare`) form a subgroup of order `(q−1)/2` (`lemma_14_7_card`), are exactly `{a : a^((q−1)/2) = 1}` (`lemma_14_7_mem`), and every unit lands in `{1, −1}` under `^((q−1)/2)` (`lemma_14_7_pow_eq_one_or_neg_one`); field-level Euler's criterion `isSquare_iff_pow_card_sub_one_div_two_eq_one` + dichotomy `pow_card_sub_one_div_two_eq_one_or_neg_one` — the even-split fact behind Cantor–Zassenhaus.
- `Algorithm_14_8.lean`: the **output contract of equal-degree splitting** (`equalDegreeSplittingStep_correct`/`equalDegreeSplitting_correct`) — any `some g` is a proper monic factor of `f` (monic, `∣ f`, `≠ 1`, `≠ f`), needing only `f` monic + `deg a < deg f` (equal-degree hypotheses govern the success probability, Thm 14.9, not the validity of a success); computable algorithm + hybrid candidate stream in `AzPolynomial/EqualDegreeSplitting.lean` (see the algorithm table).
- `Algorithm_14_13.lean`: spec-level lemmas for the complete factorization — generalized crux `gcd_X_pow_card_pow_sub_X_eq_prod_filter` (the 14.3 crux WITHOUT squarefreeness of the target — the left argument `x^(q^i)−x` supplies the gcd's squarefreeness, so `v` may carry multiplicities), subset-product toolkit, leaf criterion `irreducible_of_natDegree_eq_of_factors`.
- The algorithm bridges live with the other correctness proofs in `AzPolynomial/Equiv/Factorization.lean`: **`factorization_correct`/`canonicalFactorization_correct`** — for monic `f`, `q = card K`, the output pairs are (monic irreducible, multiplicity ≠ 0) with strictly increasing factors and `∏ uᵢ^eᵢ = f`; for arbitrary `f` the leading coefficient comes out front (`f = C(lc)·∏uᵢ^eᵢ`, the associate representatives being the monic polynomials); no oddness of `q` needed.
- Stack: sweep completeness `exists_sweepCandidate_toPoly` + `equalDegreeSplittingStep_isSome_of_factor` ⟹ `edsSearch_isSome` (provable termination), fuel inductions, and the proof-transparent canonicalization (`runLengths_prod_map`/`runLengths_mem`/`runLengths_chain'_lt` + `mergeSort` permutation).

<a id="texts-613"></a>
### `Texts/BasuPollackRoy/Chapter1/Section1_3`

Projection theorem for constructible sets (in progress). Specialization `P_y(X)` of a polynomial in `C[Y₁,…,Y_k,X]` at `y ∈ C^k` (`specialize`, `eval_specialize`). Projection `Formula.proj` and fiber `Formula.fiber` of a formula-defined set in `C^{k+1}`. Signed pseudo-remainder `PRem(P, Q)` with scaling exponent `pRemExp`. Truncation `Tru_i(Q) = b_i X^i + ⋯ + b_0` (Notation 1.16) with coefficient characterization.

<a id="texts-614"></a>
### `Texts/BasuPollackRoy/Chapter2/Section2_1`

Ordered fields (Notation 2.3: sign, absolute value), ordered field examples (ℚ, ℝ), Exercise 2.3 (ℂ not orderable), Proposition 2.4 (sign preservation for large inputs), infinitesimal/unbounded elements over an ordered field extension. Cones (Def 2.6, `IsCone`/`IsProperCone`), Proposition 2.6, Lemma 2.9 (cone extension), Proposition 2.8 (Zorn-based extension to total proper cone), Theorem 2.7 (characterizations of real fields). **Notation 2.18**: `Ri R = R[T]/(T²+1)`, imaginary unit `Ri.i`, conjugation `Ri.conj`, `normSq`/`normSqR`, modulus `|z| = √(a²+b²)`.

<a id="texts-615"></a>
### `Texts/BasuPollackRoy/Chapter2/Theorem_2_11*`

**Theorem 2.11**: For an ordered field R, TFAE: (a) R is real closed, (b) R[i] is algebraically closed, (c) R has the intermediate value property, (d) R is real with no non-trivial real algebraic extension. Split across files `Theorem_2_11_a_b`, `_b_c`, `_b_d`, `_c_a`, `_d_a`; combined TFAE in `Theorem_2_11`. Key helpers: `conj_pair_dvd_map`, `quad_of_conj_pair`, `dvd_of_map_dvd_monic`, `irred_degree_eq_two`.

<a id="texts-616"></a>
### `Texts/BasuPollackRoy/Chapter2/Proposition_2_20`

**Proposition 2.20**: Over an ordered field R with the intermediate value property, if `P ∈ R[X]` does not vanish on `(a, b)` then `P` has constant sign on `(a, b)` (everywhere positive or everywhere negative). Real-closed-field corollary `proposition_2_20_of_isRealClosed`.

<a id="texts-617"></a>
### `Texts/BasuPollackRoy/Chapter2/Proposition_2_21`

**Proposition 2.21**: If `r` is a root of `P ≠ 0` of multiplicity `µ` in a real closed field `R`, then the sign of `P` to the right of `r` equals `sign(P^{(µ)}(r))` and the sign to the left equals `(−1)^µ · sign(P^{(µ)}(r))`. Helper lemmas: `hasSignRight_of_eval_ne_zero`, `hasSignLeft_of_eval_ne_zero` (constant sign at non-vanishing points); `exists_no_root_Ioo_right/left` (non-vanishing intervals around non-roots). Real-closed-field corollaries `proposition_2_21_right/left_of_isRealClosed`. **Proposition 2.22 (Rolle's theorem)**: If `P(a) = P(b) = 0` with `a < b`, then `P'` has a root in `(a, b)`. Proved via factorization `P = (X−a)^m (X−b)^n Q`, derivative sign analysis of `Q₁ = m(X−b)Q + n(X−a)Q + (X−a)(X−b)Q'`, and reduction to closest root. Real-closed corollary `proposition_2_22_of_isRealClosed`. **Corollary 2.23 (Mean Value Theorem)**: For `P ∈ R[X]` and `a < b`, there exists `c ∈ (a,b)` with `P(b) − P(a) = (b − a) · P'(c)`. Proved by applying Rolle to `Q(X) = (P(b)−P(a))(X−a) − (b−a)(P(X)−P(a))`. Real-closed corollary `corollary_2_23_of_isRealClosed`. **Corollary 2.24**: If `P' > 0` (resp. `< 0`) on `(a,b)`, then `P` is strictly increasing (resp. decreasing) on `[a,b]`. Proved via MVT. Real-closed corollaries `corollary_2_24_increasing/decreasing_of_isRealClosed`.

<a id="texts-618"></a>
### `Texts/BasuPollackRoy/Chapter2/SignCondition`

**Definition 2.25**: Sign conditions. `SignCondition ι = ι → SignType`, `IsStrict` (values in `{1, −1}`), `IsRealizedBy` (a family of values realizes a sign condition when each value's sign matches), `realization` (the set of points realizing `σ`), `IsRealizable` (realization is non-empty). Generic over any evaluation; for polynomials use `σ.realization (fun i x => (Q i).eval x)`. **Notation 2.26**: `der P` is the list `[P, P', …, P⁽ᵖ⁾]` of successive derivatives.

<a id="texts-619"></a>
### `Texts/BasuPollackRoy/Chapter2/Proposition_2_27`

**Proposition 2.27 (Basic Thom's Lemma)**: Let `P ∈ R[X]` with `natDegree P ≤ n` and `σ` a sign condition on the first `n + 1` derivatives. Then the realization `{x | ∀ i ≤ n, sign(P⁽ⁱ⁾(x)) = σ(i)}` is either empty, a singleton, or an open interval. Proved by induction on `n`, using MVT (Cor 2.23), monotonicity from derivative sign (Cor 2.24), and IVP. Defines `IsOpenInterval` (nonempty, ord-connected, no min/max), `derReali` (derivative realization set). Helper lemmas: `sign_filter_mono/anti` (sign filtering preserves the trichotomy for monotone/antitone functions). Real-closed corollary `proposition_2_27_of_isRealClosed`.

<a id="texts-620"></a>
### `Texts/BasuPollackRoy/Chapter2/Proposition_2_28`

**Proposition 2.28 (Thom Encoding)**: Let `P ∈ R[X]` be non-zero of degree `p`, and let `x, x'` realize sign conditions `σ, σ'` on `Der(P)`. **Part 1 (Root injectivity)**: If `σ = σ'` and `σ(P) = 0`, then `x = x'`. Proved by showing the realization set is either empty, a singleton (done), or an open interval (contradicts finiteness of roots). **Part 2 (Comparison)**: If `σ ≠ σ'`, let `j` be the largest index where they differ. Then `σ(j+1) = σ'(j+1) ≠ 0`, and `x < x'` is determined by `σ(j+1)` and the ordering of `σ(j)` vs `σ'(j)`. Proved using Proposition 2.27, strict monotonicity/antitonicity from derivative sign, and Part 1 for the non-zero claim. Real-closed corollaries `proposition_2_28_part1/part2_of_isRealClosed`. **Definition 2.29 (Thom encoding)**: A sign condition `σ` on `Der(P)` is a Thom encoding of `x` if `σ(P) = 0` and `derReali P n σ = {x}`. `IsThomEncoding P n σ x`. Theorem `isThomEncoding_of_mem`: any root realization gives a Thom encoding (immediate from Part 1). Real-closed corollary `isThomEncoding_of_mem_of_isRealClosed`. **Example 2.30**: Roots of `X² − 2` are distinguished by derivative sign: `r² = s² = 2` and `sign(r) = sign(s)` imply `r = s`.

<a id="texts-621"></a>
### `Texts/BasuPollackRoy/Chapter2/Section2_2`

- **Notation 2.32 (Sign variations)**: `Var(a)` counts the number of adjacent pairs of opposite signs in a finite sequence `a : List R` over an ordered ring `R`, after dropping all zeros.
- Helper `varNonzero` implements the pairwise recursion on zero-free lists (`varNonzero_cons_cons` unfolding lemma).
- `Var` extends this by filtering zeros (`Var_eq_varNonzero_filter`, `Var_of_forall_ne_zero`).
- Sign-helper lemmas: `varNonzero_eq_zero_of_forall_nonneg/nonpos`, `Var_eq_zero_of_forall_nonneg/nonpos` (a list of same-signed entries has zero variations), `Var_zero_cons` (prepending a zero is a no-op).
- **`Var(P)` and `pos(P)`**: `varPoly P = Var(a₀, …, aₚ)` is the sign variations in the coefficient sequence of `P = aₚ Xᵖ + ⋯ + a₀`.
- `posRoots P` is the number of positive real roots of `P` counted with multiplicity (via `Polynomial.roots.filter (0 < ·)`).
- **Notation 2.34 (Sign variations at a point)**: `varAt P a` is `Var(P₀(a), …, P_d(a))` for `P : List R[X]` at `a : ExtendedPoint R` (an element of `R ∪ {−∞, +∞}`).
- At `±∞` the sign comes from the leading monomial per Proposition 2.4: `evalPoly P posInf = leadingCoeff P`, `evalPoly P negInf = (−1)^natDegree · leadingCoeff P`.
- Unfolding lemmas `varAt_finite/posInf/negInf/nil`. **`Var(P; a, b)`**: `varBetween P a b = varAt P a − varAt P b : ℤ`.
- **`num(P; (a, b])`**: `numRoots P a b : ℕ` is the multiplicity-weighted root count of `P` in the half-open interval `(a, b]`, pattern-matched over `a, b : ExtendedPoint R` (empty when `a = +∞` or `b = −∞`; total roots when `(−∞, +∞)`).

<a id="texts-622"></a>
### `Texts/BasuPollackRoy/Chapter2/CauchyIndex`

- **BPR Definition 2.53 (Cauchy index)**: `cauchyIndexOn Q P a b` for `a, b : ExtendedPoint R` is the number of jumps of `Q/P` from `−∞` to `+∞` minus the number from `+∞` to `−∞` on the open interval `(a, b)`.
- `cauchyIndex Q P := cauchyIndexOn Q P .negInf .posInf` is the full-line version.
- Helper `ExtendedPoint.openInterval` exposes `(a, b) ⊆ R` as a `Set R`. **Bounds:** `cauchyIndexOn_le_card_roots_toFinset` and `cauchyIndexOn_le_natDegree`.
- **Extraction:** `cauchyIndexOn_eq_natDegree_extract` — when the index attains `P.natDegree`, then `P.roots.toFinset.card = P.natDegree`, `P.roots.Nodup`, every distinct `P`-root lies in `(a, b)` and produces a `−∞ → +∞` jump, and none produces a `+∞ → −∞` jump.
- **Sign-analysis machinery:** `derivative_eval_at_root_of_splits`, `sign_prod_sub`, `sign_derivative_at_simple_root`, `sign_eval_at_non_root`.
- **Combinatorial machinery:** `card_filter_gt_Q_eq_P`, `P_root_not_Q_root`. **Composite jump lemmas:** `jumps_at_P_root` (every `P`-root produces a `−∞ → +∞` jump under the structural conditions), `exists_Q_root_in_gap` (Q has a root between consecutive P-roots, via Prop 2.21 + IVP).
- Includes `Interlacing P Q` predicate. **Remark 2.55(a) (fully proven, both directions):** with `0 < P.natDegree` and `Q.degree < P.degree`, `cauchyIndexOn Q P a b = P.natDegree` iff `Q.natDegree + 1 = P.natDegree`, leading-coefficient signs of `P` and `Q` agree, all roots of `P` and `Q` are simple and lie in `(a, b)`, and `P, Q` interlace.
- The proof uses the IVP hypothesis to apply Proposition 2.21 (left/right) for sign analysis, plus an explicit bijection from non-max P-roots to `Q.roots.toFinset` for the cardinality and interlacing arguments.
- The leading-coefficient sign claim uses `hasSignAtPosInfty_leadingCoeff` plus IVP-driven constancy of `Q · P` past `max_P`.
- **Remark 2.55(b) (fully proven)** (`cauchyIndexOn (Q % P) P a b = cauchyIndexOn Q P a b`, taking IVP as a hypothesis): the proof reduces via `Finset.filter_congr` to a per-root jump-iff and uses several proven helpers — `rootMultiplicity_mod_lt_iff_of_mod_ne` (the multiplicity-equivalence `Q.rootMul x < µ_P ↔ (Q%P).rootMul x < µ_P` with mults equal under either, via the proven `Polynomial.rootMultiplicity_add_of_lt` and `Polynomial.rootMultiplicity_neg`), and `hasSignRight_mod_iff_of_mod_ne` (sign agreement on the right of any `P`-root, using Proposition 2.21 + uniqueness of `HasSignRight` to reduce to comparing the canonical `(D^k)`-derivative signs, with the `K · P²`-difference contributing nothing via the helper `eval_iterate_derivative_eq_zero_of_lt_rootMultiplicity` proved by Leibniz expansion of `p = (X − Cx)^µ · q`).

<a id="texts-623"></a>
### `Texts/BasuPollackRoy/Chapter2/Jumps`

**BPR Chapter 2.2 jump predicates**: `JumpsFromNegInfToPosInf Q P x` and `JumpsFromPosInfToNegInf Q P x` capture when the rational function `Q/P` jumps from `−∞` to `+∞` (resp. `+∞` to `−∞`) at a root `x` of `P`. Both require `P.rootMultiplicity x > Q.rootMultiplicity x` with odd difference; the two differ in the right-hand sign of `Q · P` (`+1` vs `−1`). **Implied facts:** sign of `Q · P` flips across `x` over any ordered field with the IVP (`hasSignLeft`); over `ℝ`, `Q/P` actually tends to `±∞` from each side via `Filter.Tendsto … atTop` / `atBot` (`tendsto_atTop_nhdsGT`, `tendsto_atBot_nhdsLT`, `tendsto_atBot_nhdsGT`, `tendsto_atTop_nhdsLT`). The `ℝ` proof uses the factorisation `Q · P = (X − C x)^(m+n) · R` and `P = (X − C x)^m · P̃` together with `Polynomial.continuous`, `Tendsto.inv_tendsto_nhdsGT_zero` / `nhdsLT_zero`, and `Tendsto.atTop_mul_pos` / `atBot_mul_pos`.

<a id="texts-624"></a>
### `Texts/BasuPollackRoy/Chapter2/SturmSequence`

**Sturm sequence** (BPR Chapter 2.2 definition): `sturmSequence P = SRemS P P.derivative`, the signed remainder sequence of `P` and its derivative (Definition 1.7 specialized to `Q = P'`). Defined for any field; the "non-zero `P` over a real closed field" hypothesis is a precondition for downstream theorems, not for the definition. Includes unfolding lemmas `sturmSequence_zero` (`= P`) and `sturmSequence_one` (`= P.derivative`).

<a id="texts-625"></a>
### `Texts/BasuPollackRoy/Chapter2/TarskiQuery`

**BPR Tarski-query**: `tarskiQueryOn Q P a b` for `a, b : ExtendedPoint R` is `∑_{x ∈ (a, b), P(x) = 0} sign(Q(x)) : ℤ`, summing over `P.roots.toFinset` filtered by membership in the open interval. `tarskiQuery Q P := tarskiQueryOn Q P .negInf .posInf` is the full-line version. Includes the simp unfolding `tarskiQuery_eq_tarskiQueryOn_negInf_posInf` and the equivalent root-count form `tarskiQueryOn_eq_card_pos_sub_card_neg`: `tarskiQueryOn Q P a b = #{x ∈ (a, b) ∩ P.roots | Q(x) > 0} − #{x ∈ (a, b) ∩ P.roots | Q(x) < 0}`.

<a id="texts-626"></a>
### `Texts/BasuPollackRoy/Chapter2/Lemma_2_60`

- **BPR Lemma 2.60 (fully proven)**: Cauchy index of `Q/P` vs `−R/Q` (where `R = P % Q`) under one SRemS step.
- Statement: `2 · (Ind(Q/P; a, b) − Ind(−R/Q; a, b)) = σ(b) − σ(a)` where `σ(t) = sign(P(t)·Q(t))` (assumed nonzero at `a` and `b`), under the `a < b` hypothesis encoded as `ExtendedPoint.Lt a b` (matching BPR's explicit "for `a < b`" assumption).
- Equivalently: `Ind(Q/P) = Ind(−R/Q)` when `σ(a) = σ(b)`, and `Ind(Q/P) = Ind(−R/Q) + σ(b)` when `σ(a) ≠ σ(b)`.
- **Components:** `ExtendedPoint.Lt` (strict order on extended endpoints, defined by case analysis: false for empty-interval pairs, true for ordered finite/infinite pairs); `cauchyIndexOn_neg_left` (`Ind(−Q/P) = −Ind(Q/P)`); `cauchyIndexOn_neg_mod` (`Ind(−(P%Q)/Q) = −Ind(P/Q)`); the leading-factor factorization `divByMonic_pow_mul_eq_mul` (`(P·Q)~(x) = P̃(x) · Q̃(x)`); jump-zero helpers `jumpContrib_eq_zero_of_rootMultiplicity_zero` and `jumpContrib_eq_zero_of_le`; the per-jump-formula helper `jumpContrib_eq_sign_leading_factor` (when `µ_P > µ_Q` and the diff is odd, `jumpContrib Q P x = sign((Q·P)~(x))`, proved via Prop 2.21 + uniqueness); `per_root_jump_sum_eq_signFlip` (per-root identity `jumpContrib Q P x + jumpContrib P Q x = signFlipAt (P·Q) x`, with both even-sum and odd-sum cases handled); `cauchyIndexOn_eq_sum_jumpContrib` (rewriting `cauchyIndexOn` as a `jumpContrib` sum); `cauchyIndexOn_swap_sum` (combines the per-root identity with `Finset.sum_union_eq_left/right` and `cauchyIndexOn_eq_sum_jumpContrib` to derive `2 · (Ind(Q/P) + Ind(P/Q)) = σ(b) − σ(a)`); the final `lemma_2_60` derived from `cauchyIndexOn_swap_sum` plus `cauchyIndexOn_neg_mod`.
- Sub-helpers: `sign_jump_at_root_eq_signFlipAt` (single-root jump = `2 · signFlipAt F r`); `sign_eval_eq_of_no_root_Ioo` (finite no-root interval has constant sign); `roots_filter_eq_empty_of_no_root`; `sign_eval_eq_canonical_left/right` (`sign(F(a)) = canonical s_left/right at adjacent root r`); `running_sign_flip_count_finite` (finite-endpoint version, by strong induction on root count picking `Finset.min'`); `running_sign_flip_count` (ExtendedPoint version, dispatched by case analysis on `(a, b) ∈ {finite, posInf, negInf}²`: non-empty cases reduce to the finite version via `exists_finite_left_of_negInf` / `exists_finite_right_of_posInf`; empty-interval cases dismissed by `Lt`-derived contradictions).
- Helper definitions: `signFlipAt`, `jumpContrib`, `sigmaPQ`.

<a id="texts-627"></a>
### `Texts/BasuPollackRoy/Chapter2/Lemma_2_59`

**BPR Lemma 2.59 (fully proven)**: Var of the signed remainder sequence at a single SRemS step. With `R' = P % Q` and `Q ≠ 0`: at any `x : ExtendedPoint K` where `evalPoly P x ≠ 0` and `evalPoly Q x ≠ 0`, `varAt (SRemSList P Q (n+2)) x = varAt (SRemSList Q (-R') (n+1)) x + (1 if (P·Q)(x) < 0 else 0)` (`lemma_2_59_pointwise`). The interval-difference form `lemma_2_59` follows by subtraction at `a` and `b`. Key infrastructure: `SRemSList P Q n = (List.range n).map (SRemS P Q)`, head decomposition `SRemSList_succ` (needs `Q ≠ 0`) and `SRemSList_head_decomp` (no hypothesis), tail identity `SRemS_succ` (`SRemS P Q (i+1) = SRemS Q (-(P%Q)) i` for `Q ≠ 0`), generic `Var_cons_cons_of_ne_zero` (`Var (a::b::L) = Var (b::L) + [a*b<0]` when `a, b ≠ 0`), and its `varAt` specialisation.

<a id="texts-628"></a>
### `Texts/BasuPollackRoy/Chapter2/Theorem_2_58`

**BPR Theorem 2.58 (fully proven)**: `Var(SRemS(P, Q); a, b) = Ind(Q/P; a, b)` for `P ≠ 0` over a real closed field, under `ExtendedPoint.Lt a b` and the "no-root-on-SRemS" hypothesis (`a` and `b` are not roots of any nonzero polynomial in the signed remainder sequence). Proven by strong induction on the truncation index `n` (with `SRemS P Q n = 0`): the `n = 0` case contradicts `P ≠ 0`; the `n = 1` case forces `Q = 0`, so both sides vanish (`varAt [P]` is `Var [P(x)] = 0` by `Var_singleton`, and `cauchyIndexOn 0 P a b = 0` by `cauchyIndexOn_zero_left` since `JumpsFrom...0 P x` is impossible); the `n + 2` case splits on `Q = 0` (`SRemSList P 0 (n+2) = [P, 0, …, 0]` reduces by `varAt_singleton_with_trailing_zeros`) versus `Q ≠ 0` (combine Lemma 2.59, Lemma 2.60, and the IH applied to the tail `(Q, -R)` at index `n + 1` via the tail identity `SRemS Q (-R) i = SRemS P Q (i+1)`). The σ-correction algebra uses `two_mul_indicator_eq` (`2·(if P·Q < 0 then 1 else 0) = 1 - sigmaPQ`, by trichotomy of `sign`). Helper lemmas: `varNonzero_eq_zero_of_length_le_one`, `Var_singleton`, `varAt_singleton_with_trailing_zeros`, `not_jumpsFromNegInfToPosInf_zero`, `not_jumpsFromPosInfToNegInf_zero`, `cauchyIndexOn_zero_left`.

<a id="texts-629"></a>
### `Texts/BasuPollackRoy/Chapter2/Proposition_2_57`

**BPR Proposition 2.57 (fully proven)**: `tarskiQueryOn Q P a b = cauchyIndexOn (P.derivative * Q) P a b`, taking IVP as a hypothesis. The proof goes via per-root iffs `jumpsFromNegInfToPosInf_derivative_iff_pos` (`JumpsFromNegInfToPosInf (P'·Q) P x ↔ 0 < Q(x)`) and `jumpsFromPosInfToNegInf_derivative_iff_neg` (`JumpsFromPosInfToNegInf (P'·Q) P x ↔ Q(x) < 0`). Key helpers: `rootMultiplicity_derivative` (`P'.rootMul x + 1 = P.rootMul x` when `µ ≥ 1`, via the factorization `P' = (X−Cx)^{µ−1} · g` with `g(x) = µ · P̃(x) ≠ 0` using char-0); `derivative_ne_zero_of_mem_roots` (in char 0, P-with-a-root has nonzero derivative); `hasSignRight_derivative_mul_self` (when `Q(x) ≠ 0`, `P'·Q·P` has sign `sign(Q(x))` on the right of `x`, via the factorization `P'·Q·P = (X−Cx)^{2µ−1} · (g · Q · P̃)` whose value at `x` is `µ · P̃(x)² · Q(x)`, plus IVP). The main theorem combines these via `Finset.filter_congr` after rewriting `tarskiQueryOn` as a difference of root counts. **Corollary `cauchyIndexOn_derivative_self_eq_card_roots_in_openInterval`** specialises `Q = 1` to recover the number-of-distinct-roots formula: `#{x ∈ P.roots.toFinset | x ∈ (a, b)} = cauchyIndexOn P' P a b`.

<a id="texts-630"></a>
### `Texts/BasuPollackRoy/Chapter2/Theorem_2_33`

**Theorem 2.33 (Descartes' rule of signs, fully proven)**: Over a real closed field `R`, for `P ∈ R[X]`, `Var(P) ≥ pos(P)` and `Var(P) − pos(P)` is even. Stepping-stone identity `varPoly_eq_varBetween_der` proves `Var(P) = Var(Der(P); 0, +∞)` via two fully-formalized helpers: `varAt_der_posInf` (leading coeffs of successive derivatives all share the sign of `leadingCoeff P`, using `coeff_iterate_derivative_at_natDegree_sub` and `natDegree_and_leadingCoeff_iterate_derivative`) and `varAt_der_finite_zero` (derivative-at-zero equals `i! · aᵢ`, so positive scaling preserves `Var`, via `varNonzero_map_mul_pos` and `Var_map_range_scale_eq`). The main theorem `descartes_rule_of_signs` reduces via `varPoly_eq_varBetween_der` and `posRoots_eq_numRoots` to `budan_fourier_posInf` on the half-open interval `(0, +∞)`.

<a id="texts-631"></a>
### `Texts/BasuPollackRoy/Chapter2/Exercise_2_11`

**Exercise 2.11**: The real algebraic numbers `ℝ_alg = algebraicClosure ℚ ℝ` are real closed. Proves `IsRealClosed R_alg` by establishing: (1) `IsSemireal` — sums of squares transfer along the embedding to ℝ, ruling out `−1`; (2) `isSquare_or_isSquare_neg` — for nonneg `x`, `√x` is algebraic via `p.comp(X²)` witness using `leadingCoeff_comp`; (3) `exists_isRoot_of_odd_natDegree` — odd-degree real polynomials have roots by strong induction on degree using `Irreducible.natDegree_le_two`, then roots of polynomials with algebraic coefficients are algebraic by `IsIntegral.trans_isAlgebraic`.

<a id="texts-632"></a>
### `Texts/BasuPollackRoy/Chapter2/Theorem_2_31`

**Theorem 2.31**: Every algebraically closed field of characteristic zero contains a real closed subfield. Proves existence of a maximal semireal intermediate field `R` over `ℚ` via Zorn's lemma (`zorn_le₀`), using `Subfield.mem_sSup_of_directedOn` for chain completeness and `IsAlgClosed.lift` to show maximality implies `HasNoNontrivialRealAlgebraicExtension`, then applies Theorem 2.11 (d⇒a).

<a id="texts-633"></a>
### `Texts/BasuPollackRoy/Chapter8/Section8_1`

Complexity structures (D₀–D₇), bitsize of integers and rationals, bitsize bounds for sums and products, monomial counting (Lemma 8.6 with `MonicMonomial` bridge), bitsize of polynomial addition/multiplication. Notation 8.7 (Horner polynomials with sum/eval identities), Algorithm 8.7 (polynomial evaluation), Algorithm 8.8 (special evaluation with `horSpecial` sum characterization, field identity, and bitsize bound `τ + iτ' + bit(p+1)`), Algorithm 8.9 (translation), Algorithm 8.10 (special translation). Cross-references to Azurite implementations of Algorithms 8.1–8.10.

<a id="texts-634"></a>
### `Texts/BasuPollackRoy/Chapter8/Section8_2`

- §8.2.1 **Proposition 8.12 (Hadamard's inequality)**: `\|det(M)\| ≤ ∏ᵢ ‖cᵢ‖` for the columns `cᵢ` of an integer matrix `M`.
- Via Gram–Schmidt (Proposition 4.41): square-root-free core `det_sq_le_prod_dotProduct_col` (`det(M)² ≤ ∏ᵢ (cᵢ·cᵢ)` over any ordered field, change of basis `W = M·Cᵀ` with `C` unit lower-triangular plus `WᵀW = diag(‖wᵢ‖²)`), euclidean-norm form `abs_det_le_prod_euclideanNorm_col` over a real closed field, then `proposition_8_12` for ℤ-matrices by casting to ℝ.
- **Corollary 8.13 (bitsize of a determinant)**: for entries of bitsize ≤ τ, `\|det(M)\| < 2^{n(τ + bit(n)/2)}` (`corollary_8_13`); square-root-free ℕ core `corollary_8_13_sq` (`\|det(M)\|² < 2^{n(2τ + bit(n))}`).
- **Proposition 8.14 (degree of a determinant)**: `det(M)` of a matrix of polynomials in `Y₁…Y_k` of total degree ≤ d has total degree ≤ `d·n` (`proposition_8_14`); via the Leibniz expansion + `totalDegree` of sum/product/sign.
- **Proposition 8.15 (degree + bitsize)**: for `ℤ[Y₁…Y_k]` entries of degree ≤ d and coefficient bitsize ≤ τ, `det(M)` has degree ≤ `d·n` and coefficient bitsize ≤ `n(τ + bit(n) + k·bit(d+1))` (`proposition_8_15`, n ≥ 1); via Remark 8.10 (per-product coeff bitsize) + `Int.size_finset_sum_le'` over the `n!` Leibniz terms (`bit(n!−1) ≤ n·bit(n)`). §8.2.3 **Proposition 8.16 (characteristic polynomial)**: coefficients of `charpoly M` (for `ℤ[Y₁…Y_k]` entries of degree ≤ d, bitsize ≤ τ) have degree ≤ `d·n` and coefficient bitsize ≤ `n(τ + bit(n) + k·bit(d+1) + 1)` (`proposition_8_16`, n ≥ 1); via `Matrix.charpoly_coeff_eq_sum_minors` (coeff = ±sum of principal minors) + Prop 8.15 per minor (reindexed `↥s`→`Fin c`) + `Int.size_finset_sum_le'` over `C(n,c) ≤ 2ⁿ` minors. §8.2.4 **Proposition 8.24 (signature via Descartes)**: for a symmetric matrix `M` over a real closed field, `Sign(M) = Var(1,a_{n-1},…,a₀) − Var((−1)ⁿ,…,a₀)` where the `aᵢ` are the charpoly coefficients (`proposition_8_24`, stated as `Sign (quadraticForm M) = varPoly M.charpoly − varPoly (M.charpoly.comp (−X))`); since all eigenvalues are real (Theorem 4.43), Descartes' rule is exact (Remark 2.38), so `varPoly = posRoots` (new `varPoly_eq_posRoots_of_all_roots_real`, the `(0,∞)` specialization in `Section2_2/Remark_2_38`), and `Sign = #pos − #neg roots` is Corollary 4.45 (with `roots_comp_neg_X` mapping `−X`'s positive roots to `M`'s negative ones).
- **Algorithm 8.18 (Signature Through Descartes)**: the computable `AzMatrix.signature M = Var(1,a_{n-1},…,a₀) − Var((−1)ⁿ,…,a₀)` (in `Section8_2/Algorithm_8_18`, namespace `Azurite.AzMatrix`), reading the charpoly coefficients off `charPoly` (Alg 8.17) and counting sign variations with `Azurite.BPR.Var`; over an ordered field (`AzRat`), tested by `#guard`.
- **Proven correct** (`signature_eq_Sign`: `M.signature = Sign (quadraticForm (toMat M))` for symmetric M over a real closed field) via `toPoly_charPoly` (Alg 8.17 correctness) + the new `Azurite.BPR.Var_reverse` (reversal-invariance of `Var`, linking the decreasing-degree algorithm lists to the increasing-degree `varPoly` of Prop 8.24) + `proposition_8_24`.
