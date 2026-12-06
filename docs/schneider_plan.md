# Irrationality of the AGM of rational numbers (Schneider's period theorem, rational case)

Started 2026-12-02.  Goal: remove the fuel from `agm`, `agmRat`, `agmFloatRat` at distinct
positive arguments (item 2.1 of `docs/open_problems.md`).  The bracket convergence is already
proven (`agmApprox_bracketConv` and its two variants, `AzBigExpFloat/Equiv/AgmWidth.lean`), so the only
missing statement is

> **Target.**  For rational `0 < b < 1`, `AGM 1 b` is irrational.
> (By homogeneity `AGM a b = a · AGM 1 (b/a)`: `AGM a b` is irrational for distinct positive
> rationals `a`, `b`.)

This is the special case "curve and `ω/π` over `ℚ`" of Schneider's theorem that `ω/π` is
transcendental; only Gaussian integers occur, as in the quadratic Gelfond–Schneider proof.

## The proof

Suppose `AGM 1 b = r ∈ ℚ`.  Put `b′ = √(1 − b²)` and `t = AGM(1, b) / AGM(1, b′)`.

**E (elliptic side).**  Let `Λ = ℤ + itℤ`, `e₁ = ℘(1/2)`, `e₂ = ℘((1 + it)/2)`, `e₃ = ℘(it/2)`.

* E1. `Λ` is stable under conjugation, so `℘` is real on `ℝ`, on `iℝ` and at the three half
  periods (`RealStructure`, `AxisODE` with `v = 1`, `v = I`).
* E2. On `(0, 1/2]` the function `℘(x)` decreases from `+∞` to `e₁`, hence `e₁` is the largest
  real root of `4x³ − g₂x − g₃`; on the imaginary axis `−℘(iy)` decreases from `+∞` to `−e₃`,
  hence `e₃` is the smallest root.  So `e₃ < e₂ < e₁`.
* E3. `half_period_integral` on both axes and the substitutions `x = e₁ + s²`, `x = −e₃ + s²`:
  `1/2 = J(√(e₁−e₃), √(e₁−e₂))` and `t/2 = J(√(e₁−e₃), √(e₂−e₃))`, where
  `J = agmIntegral = π / (2·AGM)` (Gauss, formalized in `BrentZimmermann/Chapter4`).  With
  `a = √(e₁−e₃)`, `β = √(e₁−e₂)/a ∈ (0, 1)`: `AGM(1, β) = π/a` and
  `t = AGM(1, β)/AGM(1, √(1−β²))`.
* E4. `x ↦ AGM(1, x)/AGM(1, √(1 − x²))` is strictly increasing on `(0, 1)` (monotonicity of the
  AGM), so `β = b`.  Hence `a = π/r`, and `e₁ = a²(1 + b²)/3`, `e₂ = a²(1 − 2b²)/3`,
  `e₃ = a²(b² − 2)/3`: `g₂ = a⁴·γ₂`, `g₃ = a⁶·γ₃` with `γ₂, γ₃ ∈ ℚ`.

No continuity in the modulus, no theta functions and no uniformization are needed: the lattice is
defined from `b` and the monotonicity identifies its invariants.

**Functions.**  `f(z) = ℘(z/a)/a²` and `g(z) = e^{2riz}`.  Then `f′² = 4f³ − γ₂f − γ₃`
(rational coefficients), `g′ = 2ri·g`, both have the period `a = π/r`, and at
`z₀ = a/2`: `f(z₀) = (1 + b²)/3`, `f′(z₀) = 0`, `g(z₀) = e^{iπ} = −1`.  So every derivative
of a polynomial in `f`, `g` with coefficients in `ℚ(i)` is in `ℚ(i)` at `z₀`, and the same at all
`z₀ + ma` (`m ∈ ℤ`) by periodicity.  (Working with `℘(u)` and `e^{2πiu}` on the unit lattice and
`D = d/du` is equivalent; then the derivation multiplies by powers of `a = π/r` and the values
are in `aⁿ·ℚ(i)` — decide in T1 which normalization is lighter.)

**T (transcendence core, Gelfond's method with one point modulo the period).**

* T1. Derivation on `ℤ[i][X, Y, Y′]`-polynomials (`X = g`, `Y = f`, `Y′ = f′`), common
  denominator and size of `F⁽ˢ⁾(z₀)` for `F = Σ_{i,j<q} c_ij f^i g^j`: an element of
  `d^{-O(s+q)}·ℤ[i]` of size `≤ H·(Cq)^{s}·s!`-type (as `Chudnovsky/Derivation.lean`).
* T2. Siegel's lemma (Mathlib): `q²` unknowns, `2T` equations (`F⁽ˢ⁾(z₀) = 0`, `s < T`), `T ≈
  q²/4`, integer `c_ij` with `log H = O(T log T)`.
* T3. Analysis: `E(z)^{2q}·F(z)` with `E = ∏_{l ∈ Λ, |l| ≤ R}(z − l)` is holomorphic on a
  parallelogram `U_K`; `F` vanishes to order `T` at the `≈ K` points `z₀ + m` (unit-lattice
  normalization), all inside.  Schwarz lemma with zeros (`Chudnovsky/Schwarz.lean`) and Cauchy:
  `|F⁽ᵀ′⁾(z₀)| ≤ exp(C·q·K² log K − c·T·K)`.  With `K ≈ q/(C′ log q)` this beats the size
  bound `exp(C″·T′ log T′)` of T1, so `F⁽ᵀ′⁾(z₀) = 0` (a nonzero Gaussian integer has norm ≥ 1).
* T4. Induction on `T′`: all derivatives vanish at `z₀`, so `F ≡ 0`.
* T5. Independence: `Σ c_ij f^i g^j ≡ 0` forces `c = 0` — translate by the second period
  (`f` invariant, `g` multiplied by `e^{−2πt}`, not a root of unity), Vandermonde, then `f` is
  not constant.

## What exists

| Need | Where |
|---|---|
| `℘`, `℘′`, ODE, `g₂`, `g₃`, lattice | Mathlib `PeriodPair` |
| conj symmetry, axis functions and their ODE, pole at 0, non-constancy | `Chudnovsky/RealStructure`, `AxisODE` (general lattice) |
| half period = integral | `Chudnovsky/HalfPeriod.half_period_integral` (generic real lemma) |
| substitution to `agmKernel` | pattern in `Chudnovsky/PeriodI` (special case) |
| `agmIntegral`, Gauss's formula, AGM basics | `Texts/BrentZimmermann/Chapter4` |
| Schwarz lemma with zeros on bounded open sets, removable singularities | `Chudnovsky/Schwarz` (general) |
| pole canceller `poleE`, extension of `E²℘` | `Chudnovsky/AuxFunction` (general lattice) |
| parallelograms, `℘` bounded away from the lattice | `Chudnovsky/Bounds` — **assumes `‖τ‖ = 1`, `|Re τ| ≤ 1/2`**; needs a version for `τ = it` |
| polynomial derivation and degree/size bounds | `Chudnovsky/Derivation` (pattern; variables differ) |
| Siegel's lemma, `ℤ[i]` coordinates, parameter-inequality pattern | Mathlib; `Transcendental/GelfondSchneider` |
| bracket convergence for the AGM loops | `AzBigExpFloat/Equiv/AgmWidth` |

## Milestones

* M1. E1–E4: `Azurite/Theory/Schneider/Rectangular.lean`, `Modulus.lean` — the lattice of `b`,
  its invariants in terms of `π/AGM(1, b)`.
* M2. `Bounds` for rectangular lattices (parallelograms are rectangles; `℘` bounded on the far
  set).
* M3. T1 (derivation, values at `z₀`, sizes).
* M4. T2 + T3 + T4 (auxiliary function, extrapolation, induction), parameters.
* M5. T5 and the theorem `irrational_AGM_one_rat`, `irrational_AGM_of_rat`.
* M6. AzBigExpFloat: `zivLoopCertified` in `agmPrecRound`, `agmRatPrecRound`,
  `agmFloatRatPrecRound` at distinct positive arguments; unconditional specs; `ZivSpec`s; tests;
  docs (`open_problems.md` 2.1, `azfloat_plan.md`, module map).

## Log

* 2026-12-02: plan written after a survey of the Chudnovsky and Gelfond–Schneider files.
* 2026-12-02: **M1 DONE** (`Azurite/Theory/Schneider/`):
  * `Injective.lean` — `eventually_eq_zero_of_second_order` (analytic `d″ = h·d`,
    `d(p) = d′(p) = 0` ⇒ `d ≡ 0` near `p`, by comparing meromorphic orders),
    `mem_lattice_of_eventually_eq` (a local period of `℘` is a lattice point),
    `sub_mem_lattice_of_eq`, `add_mem_lattice_of_eq` (`℘`, `℘′` determine the point modulo
    `Λ`), `two_mul_mem_lattice_of_deriv_eq_zero` (zeros of `℘′` are half periods).  General
    lattices; replaces zero counting.
  * `CubicPeriod.lean` — `period_integral_of_ne_zero` (half-period integral from "`f′` has no
    zero", also gives the positivity of the cubic above the end value),
    `integral_cubic_eq_agmIntegral` (`y = e₁ + s²`).
  * `Rectangular.lean` — `rect ht` (periods `1`, `it`), `e1`, `e2`, `e3` real, distinct,
    `e_sum`, `g₂_rect`, `g₃_rect`, `e_lt` (`e₃ < e₂ < e₁`), **`AGM_real`**:
    `AGM(√(e₁−e₂), √(e₁−e₃)) = π`, **`AGM_imag`**: `t·AGM(√(e₂−e₃), √(e₁−e₃)) = π`.
  * `Modulus.lean` — `AGM_one_lt` (strict monotonicity, from Gauss's integral), `modT`,
    `modT_injOn`, **`rect_invariants`**: for `0 < b < 1` and `t = modT b`, with
    `a = π/AGM(1, b)`: `e₁ = a²(1+b²)/3`, `e₂ = a²(1−2b²)/3`, `e₃ = a²(b²−2)/3`.
  Deviation from the plan: the ordering of the roots needed no separate argument for double
  roots — the three half-period values are distinct by `sub_mem_lattice_of_eq`, and a root of
  the cubic cannot lie where the cubic is positive.
* 2026-12-02: **M2–M5 DONE — the theorem is proven.**
  `Azurite.Schneider.irrational_AGM_one : 0 < b → b < 1 → Irrational (AGM 1 b)` (`b : ℚ`) and
  `irrational_AGM : 0 < x → 0 < y → x ≠ y → Irrational (AGM x y)` (`Theorem.lean`).  Files:
  * `RectBounds.lean` (M2) — rectangles `Upar (rectTau ht) K`, `FarD τ δ`, `farD_of_frontier`,
    `norm_sub_ge_of_frontier`, `exists_weierstrassP_bound_rect`.
  * `Derivation.lean` (M3) — variables `P, P′, E, I`; `sD B c` (`P ↦ P′`, `P′ ↦ 6P² − B`,
    `E ↦ c·I·E`); `spt L a u = (℘/a², ℘′/a³, e^{2πiu}, i)`; `iteratedDeriv_aeval_spt`
    (`sD` is `a⁻¹ d/du` when `g₂ = 2a⁴B`, `2π = ac`); Gaussian integer values at `(A, 0, −1, i)`
    (`gpt`, `toComplex_aeval`, `one_le_norm_toComplex`, `norm_gval_mono_le`).
    Normalization: unit lattice, `a` rescaled by the common denominator so that `A`, `B`, `c` are
    integers — no denominators anywhere in the arithmetic.
  * `AuxFunction.lean` — `PhiS`, `exists_psiS`, `schwarz_PhiS`, `cauchy_PhiS` (zeros
    `1/2 + k`, `|k| ≤ J`; rectangle `K` with `2(J+1) ≤ min(1,t)(K − J)`; gain `2^(−N(2J+1))`).
  * `Start.lean` — `SData` (`℘(1/2) = a²A`, `g₂ = 2a⁴B`, `2π = ac`), `gval`,
    `iteratedDeriv_PhiS` (`PhiS⁽ˢ⁾(1/2 + k) = aˢ·gval s`), `exists_coeffs` (Siegel, `q = 2κ`,
    `T = κ²`).
  * `Parameters.lean` — `star_holds`, `expo_lt`, `pure_ineq` (everything in powers of two).
  * `Core.lean` — `Consts` (one exponent `l` above all constants), `stage` (vanishing to order
    `2^e` ⇒ order `2^(e+1)`; `g = 4l + 40`, `J = 4(l + e + 2)`, `K = N₀(J+1) + J`),
    `gval_eq_zero`.
  * `Theorem.lean` — `coeff_eq_zero_of_PhiS` (independence: translation by `it`, Vandermonde,
    `℘` unbounded), `SData.false`, the two theorems.
  Deviations from the plan: stages are powers of two with `J` growing linearly in the stage
  (the factor `n!` of Cauchy's estimate needs `J ≳ log n`), not a fixed `K ≈ q/log q`.
  M6 was open at this point.
* 2026-12-02: **M6 DONE — `agm`, `agmRat`, `agmFloatRat` are fuel-free.**  (A first version
  wrapped the functions with fuel from outside; at the user's request the functions with fuel,
  their `ZivSpec`s and the loop-case predicates were then removed.)  Final layout:
  * `AzBigExpFloat/AgmBracket.lean` — the bracket (`agmStep` … `agmFloatRatApprox`, `agmFuel`), the
    former `AzBigExpFloat/Agm.lean` without the functions; imported by `LnBracket`, `PiBracket`,
    `AgmConstants`.  `AzBigExpFloat/Equiv/AgmBracket.lean` — `Spec.agm` and the enclosure proofs (the
    former `Equiv/Agm.lean` without the function theorems); imported by `AgmWidth`, `FloorGe`,
    `GaussConstant`, `ConstantKernel`, `DirectedRounding`, `GammaConstantsEncl`.
  * `AzBigExpFloat/Equiv/AgmCertificate.lean` — `irrational_AGM_of_isDyadic`; `agm_vals`,
    `agmRat_vals`, `agmFloatRat_vals` (the negated branch conditions give finite, positive,
    distinct values); the certificates `agmApprox_cert`, `agmRatApprox_cert`,
    `agmFloatRatApprox_cert` (irrationality + `…_bracketConv`).
  * `AzBigExpFloat/Agm.lean` — `agmPrecRound`, `agmRatPrecRound`, `agmFloatRatPrecRound` with dependent
    branches and `zivLoopBacked … (cert)` in the last one (at `p = 0`, where nothing is
    specified, the plain fuel loop as before).  Same names and module as before for the oracle.
  * `AzBigExpFloat/Equiv/Agm.lean` — **`agmPrecRound_eq_liftVal₂`**, **`agmRatPrecRound_eq_liftVal₀`**,
    **`agmFloatRatPrecRound_eq_roundVal`**, unconditional.
  * Removed: `agmPrecRoundFuel`, `agmRatPrecRoundFuel`, `agmFloatRatPrecRoundFuel`,
    `Equiv/AgmSpec.lean` (three `ZivSpec`s, `isDyadic_of_agm`), the `…_eq_or(_loop)` theorems.
  UNTIMED (no change expected: the certified loop does not run on the normal path).
