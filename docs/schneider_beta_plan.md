# Schneider's Beta theorem

Started 2026-12-03.  Goal: no fuel for `beta`, `betaRat`, `betaFloatRat` (and the `ln` forms where
applicable) at rational non-integer `a`, `b` with `a + b` not an integer — item 2.3 of
`docs/open_problems.md`.

> **Theorem (Schneider 1941).**  `B(a, b)` is transcendental for rational `a`, `b` with
> `a`, `b`, `a + b ∉ ℤ`.

Only "not a dyadic rational" is needed; irrationality is what is proven.

## Survey (2026-12-03)

**The general theorem has no elliptic shortcut.**  `B(r/N, s/N)` is a period of a differential on
the Fermat curve of degree `N`; the factor of its Jacobian that carries it has complex
multiplication by `ℚ(ζ_N)` and dimension `φ(N)/2`.  When the CM type is primitive (first for
`N = 5`, then `7, 9, 10, 11, 13, 16, …`) the proof needs abelian functions of `φ(N)/2` variables:
the Schneider–Lang method in several variables on the period lattice (a Cartesian product in
suitable coordinates, thanks to the CM action), a field of abelian functions with a derivation
structure over a number field, sizes in `ℚ(ζ_N)`.  Mathlib has none of the geometry (no theta
functions in several variables, no Jacobians).

**But two denominators reduce to elliptic curves**, because every CM type of `ℚ(ζ₈)` and of
`ℚ(ζ₁₂)` is induced from an imaginary quadratic field.  Checked by reducing every `Γ(k/N)` to a
monomial with the reflection and multiplication formulas (scratch computation, exponents modulo
algebraic factors):

| `N` | basis | the values `B(a/N, b/N)` (`a + b ≢ 0`) are algebraic multiples of |
|---|---|---|
| 12 | `π`, `Γ(1/3)`, `Γ(1/4)` | `Γ(1/3)³/π`, `π²/Γ(1/3)³`, `Γ(1/4)²/√π`, `π^{3/2}/Γ(1/4)²` — 15 pairs each |
| 8 | `π`, `Γ(1/8)`, `Γ(1/4)` | `Γ(1/4)²/√π`, `π^{3/2}/Γ(1/4)²` (5 pairs each), `W = Γ(1/8)²/Γ(1/4)`, `π/W` (7 pairs each) |

* `N = 12`: every value is a **pure** power of one constant times a power of `π` — never a
  product of `Γ(1/3)` and `Γ(1/4)` — so all of them are irrational by what is already formal
  (`Chudnovsky/GammaValues`: `π` and `Γ(1/4)`, `π` and `Γ(1/3)` algebraically independent).
  New work: the identities for `Γ(1/12)`, `Γ(5/12)` (duplication and triplication) and the
  bookkeeping.  `betaRatSpecial` today excludes the mixed denominators (`{2, 4}` with
  `{2, 3, 6}`) and the denominator 12.
* `N = 8`: `W` is an algebraic multiple of the period `ω₈` of the CM curve with `τ = i√2`
  (`B(1/8, 3/8) = Γ(1/8)Γ(3/8)/√π`, Chowla–Selberg for discriminant `−8`).  So the eighths need
  **Chudnovsky's theorem for the lattice `ℤ + i√2·ℤ`**: `π` and `ω₈` algebraically independent.
  The formal core (`Chudnovsky/Core`, `CMData`) is written for `‖τ‖ = 1`, `|p|, |q| ≤ 1`
  (`τ = i`, `ρ`); it has to be generalized (rectangular bounds exist now:
  `Schneider/RectBounds`), and the period of this lattice computed as a Beta value
  (`Schneider/Rectangular` gives the half periods as AGM integrals).
  `Γ(1/8)` itself stays out of reach (`Γ(1/8)² = alg·W·Γ(1/4)` mixes two curves).

## Stages

* **Stage 0 — twelfths.**  `B(a, b)` irrational for `12a, 12b ∈ ℤ`, `a, b, a + b ∉ ℤ`.  No new
  transcendence.  Then `betaRatSpecial` accepts every pair of denominators dividing 12.
* **Stage 1 — eighths.**  Chudnovsky for `τ = i√2`; `W`, `π/W` irrational; all
  `B(a/8, b/8)`.  Then `betaSpecial` (floats) and `betaRatSpecial` accept the eighths: for
  floats this is every argument `k/8`.
* **Stage 2 — the general theorem** (first case `N = 5`, an abelian surface; floats need
  `N = 16`, dimension 4).  Abelian functions in several variables.  Chosen by the user on
  2026-12-03; source and design below.

## Stage 2: reading of Schneider's paper (2026-12-03)

Source: Th. Schneider, *Zur Theorie der Abelschen Funktionen und Integrale*, J. reine angew.
Math. 183 (1941), 110–128; 19 pages, German, read in full.  File:
`~/azurite-sources/schneider-zur-theorie-der-abelschen-funktionen-und-integrale.pdf`.

**Statements.**  Curve `F(x, y) = 0` of genus `p` with algebraic coefficients; `p` independent
integrals of the first kind with algebraic integrands; `𝔘 = Σ_{l≤p} ∫_{c_l}^{(x_l,y_l)} ℜ dx`
(Jacobi inversion).  An *A-function* is a symmetric rational function (algebraic coefficients)
of the `p` upper limits, as a function of `𝔘`: meromorphic on `ℂ^p`, `2p`-fold periodic.

* Satz I: `p + 1` A-functions with `p` common `ℂ`-independent periods are algebraically
  dependent.  (Not needed for Beta.)
* **Satz II** (sharp form, p. 113): let `(ω_kl)` be the periods of the `p` first-kind integrals,
  `D(ω_kl)_{k,l≤p} ≠ 0`, and `J` an integral of the first or second kind with algebraic
  coefficients, `η_l` its period along the `l`-th cycle.  Then `η₁, …, η_p` are **not all
  algebraic**.
* Beta (p. 113–114, after Siegel): every period of `∫ x^{a−1}(1−x)^{b−1} dx` is an algebraic
  multiple of `B(a, b)` (integrals between the branch points `0, 1, ∞`, roots of unity,
  `B(1−a−b, b) = (sin aπ / sin (a+b)π)·B(a, b)`); first kind for `a + b < 1`, second kind for
  `a + b > 1` (`0 < a, b < 1`).  So `B(a, b)` algebraic contradicts Satz II.

**§2 (arithmetic of the expansions).**  Base points `c_l` algebraic, generic.
Hilfssatz 1: the integrands expand in `s_l = x_l − c_l` with coefficients in a number field
`K₁`, houses `< e^{O(ν)}`, denominators dividing `γ₁^ν` (Eisenstein).  Hilfssatz 2: termwise
integration (denominators `ν·γ₁^{ν−1}`).  Hilfssatz 3: the inverse series `s_l(𝔙)` has
coefficients in `K₁`, houses `e^{O(μ)}`, denominators dividing `(2μ)!·γ₁^{μ−1}` (induction on the
total degree `μ`; the combinatorial point is `(2ν)!/((2μ)!·∏ν_{lj})` integral).  Hilfssatz 5:
the same for an A-function `A(𝔘) = Σ a_(μ) 𝔘^μ`.  Hilfssatz 6: the same for
`B(𝔘) = J` as a function of `𝔘` (`dJ = Σ A_i d𝔘_i` with A-functions `A_i`);
`B(𝔘 + ω_l) = B(𝔘) + η_l`.

**§3, proof of Satz II.**  `z` with `U_k = Σ ω_kl z_l` (first `p` period columns become the
unit vectors).  Assume `η₁, …, η_p` algebraic; `A₁, …, A_p` algebraically independent
A-functions.  `L = Σ_{ν ≤ n} C_ν A₁^{ν₁}⋯A_p^{ν_p} B^{ν_{p+1}}`, `(n+1)^{p+1}` unknowns.
Conditions: all `𝔘`-derivatives of order `≤ r` vanish at the points `z = g`,
`g ∈ {1, …, [log r]}^p` — the values there are those at `0` (periodicity) with `B` shifted by
`Σ g_l η_l`, so they lie in a number field.  `r = γ·[n^{(p+1)/p}/log n]`; Siegel's lemma gives
`C_ν` with houses `< r^{3r}e^{O(r)}`.  Extrapolation: with a theta function `Θ` making every
`Φ_kΘ`, `ΨΘ` entire, `P = Θ^{n(p+1)}`, `Q(z) = ∏_k ∏_{g_k ≤ m} (z_k − g_k)^{σ_k+1}`,
`m = [log σ]`, Cauchy's formula on the polydisc `|z_l| ≤ m²` gives
`|Λ^{(σ+1)}(t)| < e^{−γ σ log σ log log σ}` against the size `e^{O(σ log σ)}` of the algebraic
number: the gain is only the factor `log log σ`.  Double induction: raise the order at all
points with `z_l ≤ [log σ]`, and extend the set of points to `z_l ≤ [log σ] + 2`.
Conclusion: `L ≡ 0`, so `B` is algebraic over the `A_i`, hence `2p`-periodic, hence all `η_l`
vanish — impossible.

**What the paper takes from the classical theory, without proof:** (G1) the periods and the
`ℂ`-independence of `p` period columns; (G2) Jacobi inversion: the A-functions are meromorphic
and periodic on `ℂ^p`; (G3) every abelian function is a quotient of theta functions — entire, of
order 2, used for the growth of `P` and for lower bounds of `P` at the lattice points; (G4)
`p` algebraically independent A-functions.  None of this is in Mathlib.

## Stage 2: the first target

For `N = 5` and `N = 10` the values `B(a/N, b/N)` (`a + b ≢ 0`) fall into exactly four classes
modulo algebraic factors (scratch computation, basis `π, Γ(1/5), Γ(2/5)`), and these are the
four eigen-periods `B(k/5, 1 − 2k/5)`, `k = 1, …, 4`, of the genus-2 curve

  **`y² = x⁵ + 1`**   (`∫ x^{k−1} dx / y`; first kind for `k = 1, 2`, second kind for `k = 3, 4`).

So **Satz II for this one curve gives every Beta value with denominators 5 and 10.**  (For a
prime `N = q`, `y² = x^q + 1` gives the classes of `B(k/q, k/q)`; `N = 16` for floats needs a
curve of genus 4.)

## Stage 2: architecture

* **T — the transcendence core, abstract.  DONE 2026-12-03** (`SatzData.contradiction`; see the
  log: the final route is Schneider–Lang for Cartesian products, not §3 of the paper).
* **A — arithmetic of power series.**  Not needed: replaced by a differential system with
  integer coefficients inside the data of T.
* **G — geometry for `y² = x⁵ + 1`**: supply a `SatzData` (list below).  Ideas: additivity of
  the integral sums under the group law in Mumford coordinates (Lagrange interpolation
  identity `Σ h(x_i)/F′(x_i) = 0`); meromorphic continuation of the local inverse to `ℂ²` by
  duplication; periods from 2-torsion (Beta integrals times fifth roots of unity; their
  independence is a Vandermonde determinant).  The denominator `Θ` now only needs finite order
  and nonvanishing at the grid points.
* **B — Beta.**  The periods of the four eigen-differentials as Beta values; the classes of
  all `B(a/5, b/5)`, `B(a/10, b/10)`; AzBigExpFloat predicates.

Scale: this is a multi-session program, larger than everything in `Theory/Schneider`,
`Theory/Chudnovsky` and `Theory/Feldman` together.  Order: T first (certain to be needed,
independent of G3), then G with A, then B.

## Log

* 2026-12-03: survey; the table above computed; stages fixed.
* 2026-12-03: user chose stage 2 directly and supplied Schneider's paper; read in full, notes
  above; first target `y² = x⁵ + 1`; architecture T / A / G / B; G3 open.
* 2026-12-03: **Part T DONE — Schneider's Satz II, abstractly** (`Azurite/Theory/SchneiderBeta/`,
  gate 212).  The route is not Schneider's §3 but the Schneider–Lang argument for Cartesian
  products, which is simpler on every count:
  * Schneider's formula (49) (division by `∏_k∏_g (z_k − g_k)^{σ_k+1}` for one split `(σ_k)`) is
    not right as printed, and the correct Schwarz lemma for products is not needed either: a
    derivative of order `s` along the period directions has one direction occurring `≥ s/p`
    times; after taking the other derivatives, the restriction to the line in that direction
    is a function of **one** variable with `m` zeros of order `≥ s/p` (`extrapolate`).
  * The grid is **fixed**: `m` points per direction, `m` a constant depending on `p`, the degree
    of `K` and the order of growth (`m = 2κ(1 + p(d(4p+9) + 2p + 11))`, `κ = (ϱ+1)(p+1)`).  One
    takes the least order `s ≥ r` of a nonvanishing derivative at a grid point and lets the
    radius grow like `s^{1/κ}`; no induction over stages, no `log log` margin.  Every quantity
    is `≤ (s^s)^{const}` (`Parameters.lean`).
  * Consequently **G3 is relaxed**: the denominator `Θ` only needs *some finite order* of growth
    and `Θ ≠ 0` at the grid points — no lower bounds elsewhere.
  * **Part A disappears**: instead of Hilfssätze 1–6 (Eisenstein, denominators `(2μ)!γ^μ`), the
    data carry an algebraic differential system with coefficients in the integers of `K`
    (`∂f_i/∂U_k = gen k i (f)`, values at `0` integers), as in the AGM proof; derivatives at
    the grid points are then integers of `K` with no denominators at all.
  Files: `Directional.lean` (directional derivatives `dd`, `ddw` of analytic functions on a
  complex normed space: linearity, product rule with zeros `ddw_mul_of_vanish`, commutation
  `ddw_perm`, lines, Cauchy estimates `norm_ddw_le`, change of directions
  `norm_ddw_le_of_basis`, identity theorem `eventually_zero_of_ddw`), `Extrapolation.lean`
  (`norm_iteratedDeriv_le_of_zeros`, **`extrapolate`**), `PolySize.lean` (`pl1`, `Dw`,
  `pl1_Dw_le`, `norm_eval_le` over any ring with a map to `ℂ`), `LocalSystem.lean` (`ev`,
  **`ddw_ev`**, `canon`), `Arithmetic.lean` (`one_le_norm_mul_pow`, **`exists_siegel`** — Mathlib's
  number-field Siegel lemma padded to exponent 1; its constant is private in Mathlib and is
  only used existentially), `Parameters.lean` (`exists_root`, `Eb`, `sizes_le`, **`final_lt`**),
  `Data.lean` (**`SatzData K p N`**, `shift_grid`, `PC`, `L`, `α`, **`ddw_L`**, `F`),
  `Sizes.lean` (`ent`, `norm_ent_le`, **`exists_coeffs`**), `Core.lean`
  (**`SatzData.contradiction : False`**).
  (`Padic.lean`, the one-variable expansion in powers of `∏(z − g)` written first for the
  product Schwarz lemma, was removed again: not needed.)

## Stage 2: what part G must supply (the fields of `SatzData K p N`)

For `y² = x⁵ + 1`, `p = 2`, assuming for contradiction that one Beta value of the family is
algebraic (then all four eigen-periods' algebraic multiples needed below are in a number field
`K`, embedded by `φ₀`):

* `f : Fin N → ℂ² → ℂ` near `0`, `gen`, `a` — the local system.  Base divisor
  `(c₁, c₂) = ((0, 1), (1, √2))`; `U_k = Σ_l ∫_{c_l}^{(x_l,y_l)} x^{k−1} dx / y`; generators
  `x₁, x₂, y₁, y₂, w = 1/(x₁ − x₂)`, the symmetric functions used as `Φ`, and the integral of the
  second kind `B`; `∂x₁/∂U₁ = x₂y₁w'`, … (inverse of the matrix `(x_l^{k−1}/y_l)`), all
  polynomial; rescale `U` and the functions by powers of 2 to make every coefficient and value
  an algebraic integer.  Needs only the inverse function theorem in `ℂ²` and one-variable
  integrals.
* `Ψ`, `Θ` entire of finite order with `Ψ_j/Θ = f_{idx j}` near `0` — **the hard part**
  (meromorphic continuation of the Jacobi inversion to `ℂ²` with an entire denominator).
* `per`, `η`, `hper` — two independent periods and the quasi-periods of `B`, the latter
  algebraic multiples of the Beta value; `hΘ0`: `Θ ≠ 0` on `ℕϖ₁ + ℕϖ₂`.
* `hindep` — `x₁ + x₂`, `x₁x₂`, `B` algebraically independent: the first two are local
  coordinates; `B` is not algebraic over them because it is not periodic (a nonzero
  quasi-period).

## Log (continued)
* 2026-12-03: **analysis of part G** (no code).  Certain and local: the system at the base
  divisor (inverse function theorem), the periods as Beta integrals along explicit closed paths
  (`2∫_{e_i}^{e_j}`, `∫_0^{e_i} x^{k−1}dx/y = e_i^k·B(k/5, 1/2)/5`), the path identity
  (`F(∫_γ ω) = sym(γ(1))` by continuation along `γ`) giving periodicity.  The obstacle is the
  field `Θ`: a **global entire denominator**.  Routes considered:
  1. *Theta series for the period lattice + Riemann's vanishing theorem* — needs the canonical
     dissection of the curve and the bilinear relations; real Riemann-surface theory.
  2. *Theta series for the CM lattice first, curve afterwards* — the identification with the
     curve (and so with Beta values) is Shimura–Taniyama/Chowla–Selberg territory.  No.
  3. *Continuation by the addition theorem* (`F(U) = R(F(U/2 + a), F(U/2 − a))`, the genus-2
     group law in Mumford coordinates, Abel's theorem locally by the Lagrange identity): gives
     `F` meromorphic on `ℂ²` as local quotients, periodic for the full lattice — but **not** a
     global entire denominator (that is Cousin II on `ℂ²`), and the denominators it does give
     on balls have no usable lower bounds at the grid points.
  4. *Weaken the core to "tube data"*: the proof only evaluates `F` near the complex lines
     `t + ℂϖ_k`; it would suffice to have, for each large `R`, a denominator holomorphic on a
     tube around the disc of radius `R` in such a line, with upper bounds `e^{cR^ϱ}` and lower
     bounds `e^{−cR^ϱ}` at the grid points.  (Blaschke factors in one variable alone do not
     work: differentiating `s` times in the other directions multiplies the pole orders by
     `s`.)  Such tube denominators are Weierstrass polynomials in the line variable with
     coefficients holomorphic in the transversal variable; building them from route 3 needs
     coherent local denominators (reduced representations, i.e. Weierstrass preparation in two
     variables) plus pole counting by compactness of the torus.  Elementary but long.
  Also: the **general** theorem (all denominators `N`) needs Jacobians of dimension `φ(N)/2`
  for every `N`; explicit genus-2 formulas do not scale, so beyond fifths and tenths it means
  general Riemann-surface/abelian-variety theory.  Decision put to the user.
* 2026-12-03: **user's decision: the general proof, via Riemann-surface theory** (route 1).

## Stage 2, general: roadmap (route 1)

Goal: Satz II for the Jacobian of an arbitrary curve `F(x, y) = 0` over `ℚ̄` (then
`y^N = x^a(1−x)^b` gives every `B(a/N, b/N)`), by producing a `SatzData` with `p = g`.
Mathlib (v4.36) has: manifolds and holomorphic maps, the one-variable Jacobi theta, the
one-variable Cauchy theory.  It has **no** Riemann surfaces, no several-variable complex
analysis (no Osgood/Hartogs, no analyticity of locally uniform limits beyond `ℂ`), no Siegel
half-space, no theta functions in `g` variables.

* **R1 — theta functions in `g` variables.**  `ϑ(z, Ω) = Σ_{n∈ℤ^g} exp(πi nᵀΩn + 2πi nᵀz)` for
  symmetric `Ω` with `Im Ω > 0`: convergence, **analyticity on `ℂ^g`** (needs a lemma on
  series of analytic functions in several variables: sum the power series), quasi-periodicity
  for `ℤ^g + Ωℤ^g`, growth of order 2, characteristics.  Self-contained analysis; gives the
  fields `Θ`, `hΘ`, `hgrowΘ` of `SatzData`.
* **R2 — the Riemann surface of a curve**, concretely enough to integrate on: holomorphic
  differentials, integrals along paths, the period lattice.  Design question: Mathlib's
  abstract complex manifolds versus an explicit sheeted model over the cut plane.
* **R3 — Riemann's bilinear relations**: a canonical dissection, symmetric normalized period
  matrix with positive imaginary part (so that R1 applies).
* **R4 — Riemann's vanishing theorem and Jacobi inversion**: zeros of `ϑ(u(P) − e)` by the
  argument principle on the dissected surface; the symmetric functions of the `g` points are
  theta quotients.
* **R5 — algebraic structure**: the local differential system over the integers of a number
  field, values at the base divisor, independence; assemble `SatzData`.
* **R6 — Beta**: periods of `x^{a−1}(1−x)^{b−1}dx` as algebraic multiples of `B(a, b)`; the
  theorem; AzBigExpFloat predicates.

Order: R1 first (independent of every design question).  R2–R4 are the bulk — a formalization
of the classical theory of compact Riemann surfaces up to Jacobi inversion; no shortcut is
known to me.  Many sessions.
* 2026-12-03: **R1 started.**  `Azurite/Theory/Theta/AnalyticSeries.lean`:
  **`hasFPowerSeriesOnBall_tsum`** — a normally convergent series of analytic functions on a
  complex normed space is analytic (sum of the power series; hypotheses `‖p i n‖·rⁿ ≤ u i`,
  `u` summable).  Next: the theta series — terms `exp(πi nᵀΩn + 2πi nᵀz)` expanded at `0` with
  `(expSeries).compContinuousLinearMap`, bound `|c_n|·e^{‖ℓ_n‖r}`, Gaussian summability over
  `ℤ^g` from `Im Ω > 0`; then quasi-periodicity and the growth bound.
* 2026-12-03: **R1 core DONE** (gate 214).  `Theta/Gaussian.lean` (`summable_gaussian`:
  `Σ_{ℤ^g} exp(−a|n|² + b|n|₁)`), `Theta/ExpLinear.lean` (`expLin`, the power series of
  `C·exp(ℓ z)` with `‖p_k‖rᵏ ≤ |C|e^{‖ℓ‖r}`), `Theta/Riemann.lean`: `ThetaData g` (symmetric
  `Ω`, `c|x|² ≤ xᵀ(Im Ω)x`), `theta`, **`contDiffAt_theta`** (entire), `theta_add_single`,
  **`theta_add_col`** (`ϑ(z + Ωe_k) = exp(−πiΩ_kk − 2πiz_k)ϑ(z)`), **`norm_theta_le`**
  (`|ϑ(z)| ≤ S·exp(2πg‖z‖²/c)`).  Still to add when R4 needs them: the formula for a general
  period `m + Ωn`, characteristics.  Next: R2, starting with its design question.
* 2026-12-03: **user's decision for R2: the concrete model.**  Design worked out (no code yet),
  next section.

## Stage 2, general: the concrete model (Fermat curves on strips)

**Curve.**  All `B(r/N, s/N)` are periods of the Fermat curve `u^N + v^N = 1` (`x = u^N`,
`ω_{rs} = x^{a−1}(1−x)^{b−1}dx`, `a = r/N`, `b = s/N`; first kind for `r, s ≥ 1`, `r + s < N`:
index set `T`, `|T| = (N−1)(N−2)/2 = g`).  It is `N²` sheets over
`D = ℂ ∖ ((−∞,0] ∪ [1,∞))`, indexed by `G = (ℤ/N)²`; on the sheet `(i, j)` every form is
`χ_{rs}(i,j) = ζ^{ir+js}` times its principal branch.  With `x = sin²φ` the sheet is the strip
`Σ = {0 < Re φ < π/2}` and `ω⁰_{rs} = 2 sin^{2a−1}φ cos^{2b−1}φ dφ` (principal powers: `sin φ`,
`cos φ` have positive real part on `Σ`), analytic on a neighbourhood of `Σ̄ ∖ {0, π/2}`,
integrable at the two corners, exponentially small at `±i∞`.  Gluing = identities between
boundary values: `iy` on the sheet `g` ~ `−iy` on `g + (1,0)`; `π/2 + iy` on `g` ~ `π/2 − iy` on
`g − (0,1)` (`y > 0`).  **The surface is never built as a space**: the proof only uses the `N²`
strips, these boundary identities, and one residue theorem on the strip (from
`rectBoundary_eq_sum_residues`, DLMF §2.5 rectangle file, by `ε → 0`, `Y → ∞`).

**Primitives.**  `u⁰(φ) = ∫_0^φ ω⁰`; `u⁰(±iy) = e^{±iπa}I_{a,b}(y)`,
`u⁰(π/2 ± iy) = B(a,b) − e^{∓iπb}I_{b,a}(y)`, `I_{a,b}(y) = 2∫_0^y sinh^{2a−1}cosh^{2b−1}`,
`I_{a,b}(∞) = B(a, 1−a−b) = B(a,b)·sin πb / sin π(a+b)`.
`U_{(i,j)} = χ(i,j)·u⁰ + (1 − χ(0,j))·B` (vector in `V = ℂ^T`).  Jumps: none across the left
line; across the right line `c_g = U_g(π/2+iy) − U_{g−(0,1)}(π/2−iy) = Σ_{k<i} λ_{(k,j−1)}`,
where `λ_g = χ(g)·((1−ζ^r)(1−ζ^s)B_{rs})_{rs}`; `Λ = span_ℤ{λ_g}`.  Edge increments
`D_g = ∫_0^∞ ω_g(π/2+iy) i dy = −χ(g)·(e^{−iπb}B(b, 1−a−b))_{rs}`.

**Polarization, explicitly.**  `E(v,w) = Im Σ_k h_k v_k conj(w_k)`,
`h_{rs} = sin π(a+b) / (N² sin πa sin πb B_{rs}²)`.  Then (numerically checked, `N = 3, 4, 5`,
scratch `fermat/key.py`) `E(λ_g, λ_{g'}) ∈ {0, ±1}` (six neighbours: the function
`ζ^{r+s} − ζ^{−r−s} − ζ^r + ζ^{−r} − ζ^s + ζ^{−s} = −8i sin πa sin πb sin π(a+b)` is a sum of six
characters) and

  **(KEY)  `Σ_{g∈G} E(v, c_g)·D_g = v` for all `v ∈ V`.**

Both are finite character sums plus the reflection formula — *Riemann's bilinear relations for
this curve need no Stokes theorem*.  (KEY) also shows that `Λ` is `E`-total.

**Theta function for `(Λ, E)`.**  Frobenius: a finitely generated subgroup with integral
alternating form has `e_i, f_i` with `E(f_j, e_i) = δ_{ij}`, isotropic, `Λ ⊂ span_ℤ{e,f}`
(minimal positive value of `E`, induction on the real rank).  From `H > 0`: the `e_i` are a
`ℂ`-basis, `f_j = Σ Ω_{jk}e_k`, `Ω` symmetric, `Im Ω = H(e_i,e_k)^{−1} > 0`.
`θ(z) = ϑ(ζ(z), Ω)` (`ζ` = `e`-coordinates, `ϑ` from R1):
`θ(z+λ) = exp(2πi(ℓ_λ(z) + q_λ))θ(z)`, `ℓ_λ = Σ_j E(e_j, λ)ζ_j`, so `ℓ_λ(w) = E(w, λ)` on
`span_ℝ{e_i}` and by (KEY) **`Σ_g ℓ_{c_g}(z)·D_g = z`**.  No unimodularity, no genus formula.

**Master formula.**  For a form `σ` single-valued on the curve (boundary identities
`σ_g(iy) = −σ_{g+(1,0)}(−iy)`, `σ_g(π/2+iy) = −σ_{g−(0,1)}(π/2−iy)`), `e` with
`m_g = θ(U_g − e) ≠ 0` on all boundaries (corners and ends included; the set `𝒢` of such `e`),
`F_{g,k} = (∂_kθ/θ)(U_g − e)`:  `(1/2πi)Σ_g ∮_{∂Σ} σ_g F_{g,k} = Σ_g (ℓ_{c_g})_k ∫_0^∞ σ_g(π/2+iy) i dy`.
Consequences: (a) the number of zeros of the `m_g` is `tr(id) = g`; (b) `S(e) = Σ_zeros U(Z)`
has `∂S/∂e = id` (differentiate the contour integral, integrate by parts; no logarithms, no
winding numbers), so `S(e) = e + κ` locally; (c) for `h` with simple poles at interior points
`Q`: `Σ_i h(Z_i(e)) = C_h − Σ_Q Res_Q(h)·(d/dφ) log θ(U(φ) − e)|_Q` — an entire function over
`∏θ(U(Q) − e)`; (d) second kind: replace `J = ∫ω_{rs}` (`r + s > N`, poles at `∞`) by
`J − c·u^r v^s/(x − x₀)` (poles over an interior point `x₀` only) and compute the gradient of
`Σ J̃(Z_i)` by the same formula.  All poles are kept in the interiors: no corner residues.

**Genericity.**  Only `𝒢 ≠ ∅` and one `e ∈ 𝒢` with simple zeros are needed.  `𝒢 ≠ ∅`: the
complement is `K − Z_θ`, `K` a finite union of `C¹` arcs; `Z_θ ⊂ ∪_β {∂^βθ = 0, ∇∂^βθ ≠ 0}`
(countably many smooth hypersurfaces), graphs by the inverse function theorem, Lindelöf,
and Mathlib's Sard (`addHaar_image_eq_zero_of_det_fderiv_eq_zero`).  Simple zeros: a multiple
zero puts `e + κ` in the image of a `(g−1)`-dimensional family.  Then `Z(e)` is analytic near
such an `e`, `dU(Z)·dZ = id` (nonspecial for free), and a nearby `e₀` has algebraic `x(Z_i)`.

**Assembly.**  Local system in `x_i, u_i, v_i, 1/x_i, 1/(1−x_i), 1/det`; rescaling to integers;
`A_k = Σ_i 1/(x(Z_i) − x_k)`; first kind (`a + b < 1`): the extra function is the coordinate
`e_{rs}` itself; periods `λ_{g_l}` for `g` group elements with `det χ_k(g_l) ≠ 0`.

### Milestones (Fermat)

* F1. R1 complements: `ϑ(z + m + Ωn)`, `ϑ ≢ 0`.
* F2. `Theta/Symplectic.lean` (Frobenius), `Theta/Polarized.lean` (`θ` for `(Λ, H)`, `ℓ_λ`).
* F3. `Fermat/Strip*.lean`: powers of `sin`, `cos` on the strip, `u⁰`, boundary values, Beta.
* F4. `Fermat/Lattice.lean`: `λ_g`, `c_g`, `D_g`, integrality of `E`, (KEY).
* F5. Strip residue theorem; master formula; (a), (b), (c).
* F6. Genericity.
* F7. Local system, `SatzData`, **`B(a, b)` transcendental for `a + b < 1`**.
* F8. Second kind (`a + b > 1`); reduction of all rational arguments; AzBigExpFloat predicates.

### Log (Fermat)

* 2026-12-03: **F1, F2, F4 DONE** (gate 216).
  * `Theta/Period.lean`: `per m n = m + Ωn`, **`theta_add_per`**, **`exists_theta_ne_zero`**
    (mean over the real unit cube = coefficient of `n = 0`).
  * `Theta/Symplectic.lean`: **`exists_symplectic`** (Frobenius, any subgroup of a
    finite-dimensional real space with integral alternating form; radical allowed).
  * `Theta/Polarized.lean`: `herm`, `altForm` (any finite index type),
    `exists_quadratic_lower_bound`, **`exists_theta_of_polarization`** (`Fin g`),
    `sum_ell_smul`, **`exists_thetaFn`** (any finite index type: `θ` entire, `‖θ z‖ ≤ C·e^{C‖z‖²}`,
    `θ ≢ 0`, quasi-periodic with linear exponents `ell x`, and
    `Σ_t ell (c t) z • D t = z` from `Σ_t E(v, c_t)·D_t = v`).
  * `Fermat/Characters.lean`: `Grp N`, `Idx N`, `psi`, `chi`, `sum_psi`, orthogonality.
  * `Fermat/Lattice.lean`: `ea`, `eb`, `PeriodData N` (`B`, `B'`, `hB : 0 < B k`,
    `hrel : B'·sin π(a+b) = B·sin πa` — the only relation between the Beta values that is
    used), `hw`, `beta`, `lam`, `cj`, `Dv`, `Λ`, `cj_mem`, **`key`**, `Ffun`, `nbr`,
    `altForm_lam` (`E(lam g, lam g') = nbr (g − g')`), **`integral`**, `total`,
    **`PeriodData.exists_theta`**.

### Design of F3 (one form on the strip), worked out 2026-12-03

For real `α, β ∈ (−1, 1)` with `α + β < 0` (`α = 2a − 1`, `β = 2b − 1`):
`s(φ) = 2 sin^α φ cos^β φ`, analytic on
`S' = {−π/2 < Re φ < π} ∖ ((−π/2, 0] ∪ [π/2, π))` (there `sin φ`, `cos φ ∈ slitPlane`), which is
open, contains `Σ̄ ∖ {0, π/2}` and is star-shaped about `π/4`.

* Primitive: general lemma *holomorphic on an open star-convex set ⇒
  `F(z) = (z − c)∫_0^1 f(c + t(z − c))dt` is a primitive* (differentiate under the integral,
  `d/dt[t·f(c + t(z − c))]`).  `u = F − F(0)`.  Symmetry `u(conj φ) = conj u(φ)` is immediate.
* Bounds, sign-free: for `0 < lo ≤ r ≤ hi`, `κ = max(−α, 0)`: `r^α ≤ lo^{−κ} + hi`.
  `|sin(t+iy)|² = sin²t + sinh²y`, `|cos(t+iy)|² = cos²t + sinh²y`.  Zone `Re φ ≤ π/3`:
  `|cos φ| ≥ 1/2`; for `|y| ≥ 1`: both moduli in `[cosh y/2, cosh y]`, so
  `|s| ≤ 32·e^{(α+β)|y|}`.  Continuity of `u` at the corners: dominated convergence in `t`
  (`|sin ψ| ≥ (1−t)/2` on the segment from `π/4`).
* Gluing = reflection: `s(−iy) = −e^{−2πia}s(iy)`, `s(π/2 − iy) = −e^{2πib}s(π/2 + iy)`
  (`y > 0`; `(−w)^α = e^{∓iπα}w^α`), hence (derivative zero + continuity)
  `u(−iy) = e^{−2πia}u(iy)`, `u(π/2 − iy) − B = e^{2πib}(u(π/2 + iy) − B)`, `B = u(π/2) > 0`.
* Ends: `L⁺ = lim_{y→∞} u(t + iy)` uniformly in `t`, `L⁻ = conj L⁺`.  From the two relations
  at `y → ∞`: `e^{−iπa}L⁺ =: A'` and `−e^{iπb}(L⁺ − B) =: B'` are **real**, and
  `e^{iπa}A' = B − e^{−iπb}B'` gives `B'·sin π(a+b) = B·sin πa` — **`hrel` without the Gamma
  function**.  (`B = B(a, b)` is only needed in the final statement.)

### Design of F5 (strip residue theorem), F6

* SR: `G` holomorphic on `Σ ∖ P` (`P` finite), continuous on `Σ̄ ∖ ({0, π/2} ∪ P)`,
  `‖G(t + iy)‖ ≤ m(y)` (`m` integrable on `ℝ`) for `t` within `ε₀` of the boundary, `y ≠ 0`,
  and `sup_t ‖G(t + iy)‖ → 0` as `|y| → ∞`.  Then
  `∫_ℝ G(π/2 + iy) i dy − ∫_ℝ G(iy) i dy = 2πi Σ_P res`.  (Rectangles
  `[ε, π/2 − ε] × [−Y, Y]`, `rectBoundary_eq_sum_residues`, `Y → ∞`, then `ε → 0` by dominated
  convergence.)
* Master formula and (a), (b), (c) as in the section above; in (b) the boundary terms of the
  integration by parts cancel because `U_g F_{g,k}` has the same limits at `±i∞` on both
  lines.
* F6: `Z_θ ⊂ ∪_{w, j} {ddw w θ = 0, ddw (j::w) θ ≠ 0}` (`eventually_zero_of_ddw`); each piece
  is locally a graph (inverse function theorem for `z ↦ z` with `j`-th coordinate replaced by
  `ψ(z)`); `{γ(t) − z}` is the image of a differentiable self-map of `ℂ^g` with singular
  derivative (it does not depend on `Im w_j`) — Sard; Lindelöf.  Boundary = four `C¹` arcs and
  four points per sheet (a point is a constant arc).  Simple zeros: `S − id` is locally
  constant on `𝒢`, so has countable range; a multiple zero puts `e` in a countable union of
  images of maps that ignore one variable.
* 2026-12-03: **F3 DONE** (gate 217 pending at the time of writing).
  * `Fermat/Primitive.lean`: `segInt`, **`hasDerivAt_segInt`** (primitives on open star-convex
    sets).
  * `Fermat/StripForm.lean`: `Sdom`, `sF α β`, `uF α β`, `hasDerivAt_uF`.
  * `Fermat/StripBounds.lean`: `rpow_le_add`, `norm_sF_le_exp`, `cS`, `mF`, `norm_sF_le_mF`,
    `integrable_mF`.
  * `Fermat/StripContinuity.lean`: `norm_sF_seg_le`, `segInt_reflect`, **`continuousOn_uF`**.
  * `Fermat/StripLines.lean`: `vl t y = t + iy`, `uF_conj`, `hasDerivAt_uF_vl/hl`,
    `neg_cpow_of_im_pos/neg`, **`uF_left_reflect`**, **`uF_right_reflect`**.
  * `Fermat/StripEnds.lean`: `exists_end`, **`exists_strip_constants`** (`L`, `B > 0`, `B'`,
    `L − B = −e^{−iπb}B'`, `B' sin π(a+b) = B sin πa`, exponential convergence at both ends).
  * `Fermat/StripResidue.lean` (written, not yet compiled): `oS`, **`strip_residue`**.

### Design of F5b (sheets), worked out 2026-12-03

For `k : Idx N`: `α_k = 2·ea k − 1`, `β_k = 2·eb k − 1`; uniform `κ = 1 − 1/N`, `δ = 2/N`.
`U g φ k = chi k g · uF α_k β_k φ + (1 − chi k (0, g.2))·B_k`.  From the reflections:
`U g (vl 0 y) = U (g + (1,0)) (vl 0 (−y))`,
`U g (vl (π/2) y) − U (g − (0,1)) (vl (π/2) (−y)) = cj g` (`y ≥ 0`), ends
`χ(g)L + C_g` and `χ(g)·conj L + C_g`, and `χ_k(g)(L_k − B_k) = Dv g k`.
`𝒢 = {e : θ(U g φ − e) ≠ 0 on both boundary lines and at both ends, all g}`.

For `e ∈ 𝒢`, `m_g = θ(U g · − e)`:
1. the zeros of `m_g` in the open strip are finitely many (compactness; `m_g ≢ 0`), with
   orders `n_s`;
2. count: `Σ n_s = |Idx N|` — `strip_residue` for `m_g'/m_g`, the boundary integrals pair off
   by the gluing relations, leaving `Σ_g ell (cj g) (Dv g) = tr(id)`;
3. Abel: `S(e) = Σ n_s·U g s` equals a contour expression `T(e)` (weighted logarithmic
   residue — needs `residue_mul_logDeriv` with a weight that is only holomorphic near the
   point: generalize the hypothesis `Differentiable ℂ φ` of the DLMF lemma to
   `DifferentiableOn ℂ φ (ball t R)`), and `dT = id` (differentiate under the integral,
   integrate by parts, gluing) — so `S − id` is locally constant on `𝒢`;
4. for `h` with simple poles: `Σ n_s h(s) = C_h − Σ_Q Res`.

Why 3 cannot be replaced by the simple-zero computation alone: "generic `e` has only simple
zeros" is *not* a general fact about zero sets (it fails for `θ²`); it follows from the count
and `S = id + κ` (a multiple zero puts `e` in a `(g−1)`-dimensional family).

F6 then needs no Hurwitz theorem: near an `e₁ ∈ 𝒢` with `g` simple zeros the implicit function
theorem gives `g` analytic branches of zeros, and by the count there are no others.

### Revised design of F5b/F6 ("plan Y", 2026-12-03) — replaces item 3 above

The contour function `T(e)` over the whole boundary (differentiation under an integral over
`ℝ`, integration by parts through the corners, countable range of `S − id`, Sard for the
multiple-zero locus) is avoided:

* **Master formula** (one general lemma): for forms `σ_g : ℂ → V` with the sign gluing
  (`σ_{g+(1,0)}(−iy) = −σ_g(iy)`, `σ_{g−(0,1)}(π/2 − iy) = −σ_g(π/2 + iy)`), holomorphic on the
  open strip off finitely many points, with the majorant and decay of `strip_residue`:
  `Σ_g Σ_s res_s[ld(U g φ − e)(σ_g φ)] = I·Σ_g ell (cj g) (∫_0^∞ σ_g(π/2 + iy) dy)`, where
  `ld z = (θ z)⁻¹ • fderiv θ z`, `ld(z + λ) = ld z + 2πi·ell λ`.  Uses: `σ = dU` (count; the
  right side is `Σ_g ell (cj g) (Dv g) = tr id = |Idx N|`), `σ = (dU)_j • v` (below),
  `σ = h·dU` (functions with simple poles).
* **Simple zeros without Sard.**  `ν(e)` = number of distinct zeros, `≤ g`; take `e₁ ∈ 𝒢`
  with `ν` maximal.  Small squares `Q_a` around the zeros `z_a` (orders `n_a`); for `e` near
  `e₁` the count in `Q_a` is constant (the rectangle integral of `m'/m` is continuous in `e` and
  integer valued), so by maximality each `Q_a` contains exactly one zero `z_a(e)`, of order
  `n_a`.  `z_a(e) = (1/n_a)(1/2πi)∮_{∂Q_a} φ·m'/m` is differentiable;
  `W_{a,j}(e) = (1/2πi)∮_{∂Q_a} U_j·m'/m = n_a·U_j(z_a(e))` (weighted logarithmic residue, weight
  holomorphic near the square) has `DW_{a,j}(v) = (1/2πi)∮_{∂Q_a} (dU)_j·ld(U − e)(v)`
  (differentiate under the integral, integrate by parts on the *closed* contour).  Summing over
  `a` and using the master formula: `Σ_a n_a·dU(z_a) ⊗ Dz_a = id_V`.  A sum of `r` rank-one
  maps is the identity of a `g`-dimensional space only if `r ≥ g`; with `Σ n_a = g` all
  `n_a = 1`.  The same identity is the nonspeciality `dU(Z)·DZ = id` needed for the local
  system — no separate implicit function theorem.
* Still needed from the old F6: `𝒢 ≠ ∅` (Sard-lite for `K − Z_θ`).
* For `e ∈ 𝒢` (compactness): `∃ ε₀, Y₀, c > 0` with `|θ(U g φ − e)| ≥ c` for
  `Re φ ≤ ε₀`, `Re φ ≥ π/2 − ε₀` or `|Im φ| ≥ Y₀`; hence finitely many zeros, all in a compact
  rectangle, and `ld` is bounded near the boundary.
* 2026-12-03: **F5 (count) DONE** (gate 218 pending at the time of writing).
  * `Fermat/StripResidue.lean`: `oS`, **`strip_residue`**.
  * `Texts/DLMF/Chapter1/Section10Residue.lean`: new
    `residue_mul_logDeriv_of_differentiableOn` (weight holomorphic on the disc only); the old
    `residue_mul_logDeriv` is now a corollary.
  * `Fermat/Sheets.lean`: `eα`, `eβ`, `κN`, `Kend`, `Lc`, `Bc`, `Bc'`, `consts_spec`, **`PD N`**,
    `U`, `dU`, `hasDerivAt_U`, `continuousOn_U`, **`U_left`**, **`U_right`**, `dU_left`,
    `dU_right`, `Lp`, `Lm`, `norm_U_sub_Lp_le`, `norm_U_sub_Lm_le`, **`Lp_sub`**.
  * `Fermat/LogDeriv.lean`: `FermatTheta N` (bundled `θ`, `ell`), `exists_fermatTheta`, `ld`,
    **`ld_add`**, `ld_sub`, **`sum_ell_cj_Dv`** (`= |Idx N|`).
  * `Fermat/Good.lean`: `exists_margin_of_compact`, `rectS`, `exists_bound_U`, `Good`,
    **`Good.margin`** (uniform in nearby parameters).
  * `Fermat/Master.lean`: `exists_bound_fderiv`, `Aint`, `IsForm`, **`master`**.
  * `Fermat/Count.lean`: `residue_congr`, `exists_radii`, `isForm_dU`, `integral_dU`, `mθ`,
    `Good.finite_zeros`, **`Good.count`** — *for a good parameter, `θ(U − e)` has exactly
    `|Idx N| = (N−1)(N−2)/2` zeros on the Fermat curve, counted with multiplicity.*

  Next (plan Y): (1) openness of `Good` from `Good.margin`; (2) local count in a square and
  its stability in `e`; (3) maximal number of distinct zeros ⇒ one zero per square, of constant
  order; (4) `z_a(e)`, `W_{a,j}(e)` and `Σ_a n_a·dU(z_a) ⊗ Dz_a = id` via `master` with
  `σ_g = (dU g)_j • v` (an `IsForm`: same bounds as `dU`, gluing by `dU_left/right`);
  (5) rank argument ⇒ simple zeros; then F6 (`Good` nonempty: Sard-lite), F7 (functions with
  simple poles, local system, `SatzData`).

### Plan Y, decomposed (2026-12-03)

Let `e₁` be good with the maximal number `ν` of distinct zeros, `z_a` (`a ∈ A`, on the sheets
`g_a`, orders `n_a`, `Σ n_a = |Idx N| = g`), and `Q_a ⊂ oS` disjoint closed rectangles around
them.

* P1. Parametric rectangle integrals: if `F t φ` and `∂_t F` are continuous on
  `[−τ, τ] × ∂Q`, then `t ↦ rectBoundary (F t) p q` is differentiable with derivative
  `rectBoundary (∂_t F t) p q` (four applications of
  `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, constant bound);
  continuity in a parameter likewise.
* P2. `rectBoundary (deriv H) p q = 0` for `H` holomorphic near the boundary (FTC on the four
  sides); hence integration by parts on the closed contour.
* P3. Mixed partials: for `m_t(φ) = θ(U g φ − e − t·v)`,
  `∂_t(∂_φ m/m) = ∂_φ(∂_t m/m)` (`ContDiffAt.isSymmSndFDerivAt` for `θ`), and
  `∂_t m/m = −ld(U g φ − e_t)(v)`.
* P4. Weighted count in a rectangle: `rectBoundary (w·m'/m) = 2πi·Σ_{zeros in Q} n·w(z)` for
  `w` holomorphic near `Q` (`rectBoundary_eq_sum_residues`,
  `residue_mul_logDeriv_of_differentiableOn`); with `w = 1` it is integer valued.
* P5. Stability: there is a ball `W ∋ e₁` of good parameters (`Good.margin`) on which no
  `m_e` vanishes on any `∂Q_a`; the count in `Q_a` is continuous and integer valued, hence
  `n_a`; by `Good.count` there are no zeros outside the `Q_a`; by maximality of `ν` each `Q_a`
  contains exactly one zero `z_a(e)`, of order `n_a`.
* Abel on `W`: `T_j(e) = Σ_a (2πi)⁻¹ rectBoundary_{Q_a} (U_j·m_e'/m_e) = Σ_a n_a U_j(z_a(e))`
  (P4); along `e_t = e + t·v`: `dT_j/dt = Σ_a (2πi)⁻¹ rectBoundary (dU_j · ld(U − e_t)(v))`
  (P1, P3, P2) `= Σ_g Σ_s res = v_j` (`master` with `σ_g = (dU g)_j • v`, then `hkey`).  So
  `Σ_a n_a U(z_a(e)) = e + κ` on `W`.
* P6. If `|A| < g`: `W + κ` lies in the image of
  `w ↦ Σ_a n_a U_{g_a}(w_{ι a})` (`ι : A ↪ Idx N`), a differentiable self-map of `ℂ^{Idx N}`
  which ignores one coordinate; by Sard (`addHaar_image_eq_zero_of_det_fderiv_eq_zero`) the
  image is null — contradiction.  Hence `|A| = g`, all zeros of `e₁` are simple, and
  `Z(e) = (z_a(e))` inverts `e ↦ Σ U(z_a) − κ` on `W`.
* 2026-12-03: plan Y, **P1, P2, P4 DONE** (gate 219).  `Fermat/RectCount.lean`: `cRect`, `oRect`,
  **`rectBoundary_deriv_eq_zero`**, `exists_radii_of_isOpen`, **`rectBoundary_mul_logDeriv`**
  (`∮_{∂Q} w·m'/m = 2πi·Σ n_z·w(z)`).  `Fermat/RectParam.lean`: `bRect`,
  `hasDerivAt_pathIntegral`, **`hasDerivAt_rectBoundary`**.  Next: P3 (symmetry of
  `D(z)(h)(w) = fderiv (fun z => ld z w) z h` from `ContDiffAt.isSymmSndFDerivAt`), P5, Abel on
  `W`, P6.
* 2026-12-03: plan Y, **P3 DONE** (compiled; in `Azurite.lean`, not yet gated/staged):
  `Fermat/LdDeriv.lean`: `ldD z h w`, **`ldD_symm`**, `hasFDerivAt_ld_apply`,
  `hasDerivAt_ld_comp` (complex curve), `hasDerivAt_ld_comp_real`.  With
  `ζ_t(φ) = U g φ − e − t•v`: `∂_t[ld(ζ)(dU g φ)] = ldD ζ (−v) (dU g φ)` and
  `∂_φ[ld(ζ)(v)] = ldD ζ (dU g φ) v`, equal up to sign by `ldD_symm` (and linearity of `ldD` in
  its second argument: `ldD z (−v) w = −ldD z v w`, still to state).
  Remaining for plan Y: P5 (stability; needs `Good` open from `Good.margin`, continuity of the
  rectangle count in `e` — `hasDerivAt_rectBoundary` gives it along lines, or a direct
  continuity lemma — and the choice of `e₁` with the maximal number of distinct zeros), the
  Abel identity on `W`, P6.

### Plan Y′ (2026-12-03) — simpler than P5/P6 above: one big rectangle per sheet

`Good.margin` at `e₁` gives `ε₀, Y₀, c, r`; let `W = ball e₁ r` and
`Q = [ε₀, π/2 − ε₀] × [−Y₀, Y₀]` (the same rectangle on every sheet).  For `e ∈ W`:
`|θ(U g φ − e)| ≥ c` outside the interior of `Q`, so `e` is good (`Good.of_dist_lt`: the two
ends are limits of points of the zone) and all zeros of all `m_{e,g}` lie in the interior of
`Q`.  No maximality of the number of distinct zeros and no small squares are needed for:

* **Y′2, Abel on `W`.**  `S_j(e) := Σ_g Σ_zeros n·U g z j = Σ_g (2πi)⁻¹ rectBoundary_Q (U_j·m'/m)`
  (`rectBoundary_mul_logDeriv`, `V = oS`).  Along `e_t = e + t•v` inside `W`:
  `d/dt` of the right side `= Σ_g (2πi)⁻¹ rectBoundary_Q (U_j·ldD ζ_t (−v) (dU))`
  (`hasDerivAt_rectBoundary`, `hasDerivAt_ld_comp_real`)
  `= Σ_g (2πi)⁻¹ rectBoundary_Q ((dU)_j·ld ζ_t v)` (`ldD_symm`, `hasDerivAt_ld_comp`,
  `rectBoundary_deriv_eq_zero` for `H = U_j·ld ζ_t v`)
  `= Σ_g Σ_s res_s (Aint T e_t σ g)` (`rectBoundary_eq_sum_residues`, `U = oS`, `S` = all zeros
  of the sheet) `= v_j` (`master` with `σ_g φ = (dU g φ)_j • v`, `integral_dU`, `hkey`).
  Hence `S(e) − e` is constant on `W`.
* **Y′3, simple zeros.**  If `e ∈ W` has a multiple zero, the number of distinct zeros is
  `≤ g − 1` and `e + κ = Σ_{distinct} n_a·U_{g_a}(z_a)` lies in the image of one of finitely
  many maps `w ↦ Σ_{k ≠ k₀, p k = some (g, n)} n·U g (w k)` (`p : Idx N → Option (Grp N × Fin (g+1))`),
  each a differentiable self-map of `ℂ^{Idx N}` ignoring the coordinate `k₀`: null image
  (`addHaar_image_eq_zero_of_det_fderiv_eq_zero`).  `W` has positive measure, so some
  `e₂ ∈ W` has `g` simple zeros.
* **Y′4, stability near `e₂`** with small squares `Q_a` around the zeros (any prescribed
  size): for `e` near `e₂`, `m_e ≠ 0` on `∂Q_a` (`exists_margin_of_compact`), the count in
  `Q_a` is `1` (integer valued and continuous along segments by `hasDerivAt_rectBoundary`),
  and by `Good.count` there are no other zeros.  So `e ↦ z(e) ∈ ∏ Q_a`, `Σ_a U_{g_a}(z_a(e)) = e + κ`.
* **Y′5, nonspecial point and analytic inverse.**  `Σ(w) = Σ_a U_{g_a}(w_a)` is analytic on
  `∏ oS`; its image contains the open set `{e + κ}`; by Sard there is `e₃` near `e₂` with
  `dΣ(z(e₃))` invertible; the inverse function theorem (`ContDiffAt.to_localInverse`) gives
  an analytic `Z` near `e₃ + κ` with `Σ ∘ Z = id`, and `z(e) = Z(e + κ)` for `e` near `e₃`
  (Y′4 with squares inside the injectivity neighbourhood).
* Then F6 (`Good` nonempty) and F7 as planned.
* 2026-12-03: plan Y′, preparations DONE (gate 220): `rectBoundary_deriv_eq_zero` now only needs
  holomorphy near `bRect` (`bRect`, `hor_mem_bRect`, `ver_mem_bRect` moved to
  `RectCount.lean`); `Fermat/GoodOpen.lean`: `tendsto_U_Lm`, **`Good.exists_ball`**,
  `isForm_dU_smul`, `integrableOn_dU`, `integral_dU_smul`; `Fermat/AbelAux.lean`:
  `rectBoundary_congr`, `rectBoundary_sub`, `continuous_fderiv_fderiv`, `ldD_neg_left`,
  `continuousOn_ld`, `continuousOn_ldD`.  Next: `Fermat/Abel.lean` — Y′2 exactly as written
  above (corners `pQ = vl ε₀ (−Y₀)`, `qQ = vl (π/2 − ε₀) Y₀`; `F_g t z = U g z j * ld (U g z − e_t) (dU g z)`,
  `F'_g t z = U g z j * ldD (U g z − e_t) (−v) (dU g z)`; conclude with
  `IsOpen.is_const_of_deriv_eq_zero` on `{t | e + t•v ∈ W}`).
* 2026-12-03: **Y′2 DONE — Abel's theorem for the Fermat curve** (gate 221).
  `Fermat/Abel.lean`: `pQ`, `qQ`, `FermatTheta.Margin T W ε₀ Y₀ c` (a set of good parameters
  with a common margin; `Good.exists_ball` provides a ball), `Margin.rect_wsum_eq`,
  **`Margin.hasDerivAt_wsum`** (`d/dt Σ_g ∮_{∂Q} U_j·ld(U − e − t•v)(dU) = 2πi·v_j`), and
  **`Margin.abel`**: for `e, e'` in a convex open `W` with a margin,
  `Σ_g Σ_{zeros of e'} n·U g s j − Σ_g Σ_{zeros of e} n·U g s j = e' j − e j`
  (zero sets given as finsets `Z g`, `Z' g` with `z ∈ Z g ↔ z ∈ oS ∧ mθ e g z = 0`).
  Next: Y′3 (simple zeros by Sard), Y′4, Y′5, then F6 (`Good` nonempty), F7.
* 2026-12-03: **Y′3 DONE — parameters with simple zeros** (gate 222).  `Fermat/Simple.lean`:
  `patMap p w = Σ_k n_k • U g_k (w k)` (pattern `p k = (g_k, n_k)`), `patD`,
  `hasFDerivAt_patMap`, **`volume_image_patMap`** (Sard: null image when some `n_{k₀} = 0`),
  `exists_pattern`, **`Margin.exists_simple`**: a nonempty convex open `W` with a margin
  contains `e` with `(analyticOrderAt (mθ e g) s).toNat = 1` at every zero.
  Next: Y′4 (stability near such an `e₂` with small squares: `exists_margin_of_compact` on the
  boundaries, count in a square continuous along segments by `hasDerivAt_rectBoundary` and
  integer valued, `Good.count` excludes other zeros), Y′5 (`patMap` with all `n_k = 1` is the
  map `Σ`; Sard gives a parameter where `patD` is invertible; `ContDiffAt.to_localInverse`),
  F6, F7.

### Design of F6 (`Good` is nonempty), worked out 2026-12-03

The complement of `Good` is, for every sheet, the union of `{γ(y) − z : y ∈ I, θ z = 0}` for the
two boundary lines (`γ(y) = U g (vl t y)`, `I = {y ≠ 0}`, differentiable by `hasDerivAt_U`) and
for four constant curves (`U g 0`, `U g (π/2)`, `Lp g`, `Lm g`).  General statement, in
`E = ι → ℂ`:

* **S1.**  `ψ` holomorphic, `v ∈ E`, `M = {ψ = 0 ∧ fderiv ψ z v ≠ 0}`, `γ` differentiable on an
  open `I ⊂ ℝ`.  Then `{γ t − z : t ∈ I, z ∈ M}` is null.  Proof: `λ` a linear functional with
  `λ v = 1`; `Υ z = z + (ψ z − λ z)•v` has invertible derivative where `fderiv ψ z v ≠ 0`
  (inverse function theorem, `ContDiffAt.toOpenPartialHomeomorph`), and `ψ z = 0 ⟺ λ(Υ z) = 0`.
  Near `z₀ ∈ M` the set is contained in the image of
  `P u = γ(Re λ u) − Υ⁻¹(u − λ(u)•v)`, which satisfies `P(u + i·s•v) = P u`: singular
  derivative, null image (`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`).  Countably many
  such neighbourhoods cover `M` (`TopologicalSpace.countable_cover_nhdsWithin`).
* **S2.**  `θ` analytic, not identically zero: every zero `z` has a word `w` in the basis
  directions and a basis vector `b` with `ddw w θ z = 0`, `dd b (ddw w θ) z ≠ 0` (a
  nonvanishing word of minimal length, `ddw_append`, `ddw_eq_zero_of_basis`,
  `eventually_zero_of_ddw`, identity theorem).  Hence `Z_θ ⊂ ⋃_{w, b} M_{w,b}`, a countable
  union.
* Then the complement of `Good` is null, so `Good` is nonempty (even dense).
* 2026-12-03: **F6 DONE — good parameters exist** (gate 223).  `Theta/ZeroNull.lean`:
  `volume_curve_sub_local`, `volume_curve_sub_regular` (S1), `exists_word_of_zero` (S2),
  **`volume_curve_sub_zero`**.  `Fermat/GoodExists.lean`: `differentiableAt_U_vl`,
  **`exists_good`**, **`exists_simple_good`** (`e`, a ball `ball e r` with a `Margin`, all zeros
  of `e` simple).  Everything up to here is unconditional.  Next: Y′4, Y′5, F7.
* 2026-12-03: **Y′4, Y′5 DONE — local Jacobi inversion** (gate 224).
  * `Fermat/Simple.lean` refactored: `Margin.exists_kappa` (the Abel constant `κ`),
    `Margin.count_eq`, **`Margin.volume_multiple`** (parameters with a multiple zero are null).
  * `Fermat/RectCont.lean`: `continuousOn_rectBoundary`, `eq_of_continuousOn_natCast`.
  * `Fermat/Regular.lean`: `volume_image_patMap_crit`, **`Margin.exists_regular`** (simple zeros
    enumerated by `(γ k, w k)`, `patD (fun k => (γ k, 1)) w` injective).  The route differs from
    the plan: no stability is needed to find the regular parameter, because almost every
    parameter of `W` is simple *and* regular (two null sets).
  * `Fermat/Stable.lean`: **`Margin.stable_square`**.
  * `Fermat/LocalInverse.lean`: `contDiffAt_patMap`, `Margin.patMap_eq`,
    **`Margin.exists_local`**: `e₀ ∈ W`, `γ`, `κ`, analytic `Zf` on `ball e₀ r₀ ⊆ W` such that
    for `e` in the ball the zeros are exactly the simple zeros `(γ k, Zf e k)` and
    `patMap (fun k => (γ k, 1)) (Zf e) = e + κ`.
  Lean note: `Σ` cannot occur in identifiers.  Next: F7.

### Design of F7 (assembly), worked out 2026-12-03

Case `a + b < 1` (`k₀ : Idx N`): assume `Bc k₀` algebraic, build a `SatzData` with `p = |Idx N|`.

* **F7.1.**  Strengthen `Margin.exists_local`: also
  `∃ V ∈ 𝓝 (Zf e₀), ∀ w ∈ V, patMap p w − κ ∈ ball e₀ r₀ ∧ Zf (patMap p w − κ) = w`
  (the image of `Zf` is open), so the base parameter can be moved to make the zeros special.
* **F7.2, functions with a simple pole.**  For `φ₁ ∈ oS`:
  `h(φ) = 1/(sin²φ − sin²φ₁)` (on the strip `sin²` is injective: `cos 2φ = cos 2φ₁`,
  `Complex.cos_eq_cos_iff`); `σ_g = h • dU g` is an `IsForm` with `P g = {φ₁}`.
  `master` + residues (`residue_mul_logDeriv_of_differentiableOn`: at a zero with weight `h`;
  at `φ₁` with `f = sin² − sin²φ₁`, `n = 1`, weight `(m'/m)/f'`) give, when no zero is `φ₁`:
  `Σ_k h(Zf e k) = C − Σ_g ld(U g φ₁ − e)(dU g φ₁) / sin 2φ₁`,
  `C = i·Σ_g ell (cj g) (∫_0^∞ h·dU g)`.
* **F7.3, global form.**  `Θ₁(e) = ∏_g θ(U g φ₁ − e)`,
  `Ψ₁ = C·Θ₁ − Σ_g fderiv θ(U g φ₁ − e)(dU g φ₁/sin 2φ₁)·∏_{g' ≠ g} θ(…)`: entire, order 2
  (`norm_dd_le` for the derivative).  Periodicity for `λ ∈ Λ`: the shift of `ld` is
  `2πi·ell λ (Σ_g dU g φ₁) = 0` because `Σ_g χ_k(g) = 0` — the functions are honestly periodic.
  Extra function (first kind): the coordinate `B(e) = (e − e_b)_{k₀}`, quasi-periods
  `(lam g)_{k₀} = χ(1−ζ^r)(1−ζ^s)·Bc k₀`.
* **F7.4, base point.**  Move `e_b` in the ball so that the `x_i = sin²(Zf e_b i)` are distinct
  Gaussian rationals (F7.1 and density); choose poles `φ_m` with `sin²φ_m` Gaussian rational,
  so close to the zero `Zf e_b m` that `(1/(x_i − ξ_m)²)` is strictly diagonally dominant
  (`det_ne_zero_of_sum_row_lt_diag`) — this is the algebraic independence of the `A_m`.
* **F7.5, local system** (no determinants): unknowns `s_i = sin^{2/N}`, `c_i = cos^{2/N}`
  (`s^N + c^N = 1`, `x_i = s_i^N`), their inverses `si_i`, `ci_i`, the entries of
  `Y = Mx⁻¹`, `Mx_{ki} = χ_k(γ_i) s_i^{r_k} c_i^{s_k} si_i^N ci_i^N`, `t_{im} = 1/(x_i − ξ_m)`,
  `A_m = Σ_i t_{im}`, `B`.  In the direction `l`: `∂x_i = Y_{il}`,
  `∂s_i = s_i si_i^N Y_{il}/N`, `∂c_i = −c_i ci_i^N Y_{il}/N`, `∂si_i = −si_i^{N+1}Y_{il}/N`,
  `∂ci_i = ci_i^{N+1}Y_{il}/N`, `∂Mx_{ki} = Mx_{ki} q_{ki} Y_{il}` with
  `q_{ki} = ((r_k − N) si_i^N + (N − s_k) ci_i^N)/N`,
  `∂Y_{im} = −Σ_{k,i'} Y_{ik} Mx_{ki'} q_{ki'} Y_{i'l} Y_{i'm}`, `∂t_{im} = −t_{im}² Y_{il}`,
  `∂A_m = −Σ_i t_{im}² Y_{il}`, `∂B = δ_{l k₀}`.  `Mx·Y = 1` is the derivative of
  `patMap (Zf e) = e + κ`.
* **F7.6, integrality.**  Values in a number field `K`; with `D` clearing the values and the
  coefficients: `f̃ = D·f`, `z = τ·z̃`, `τ = D^{deg}·(denominators)`; periods `per/τ`.
  Independence: a polynomial relation among the `A_m` vanishes on an open set (local
  diffeomorphism) so is zero; with `B`, continue along `e + t·λ` and use `B(e + nλ) = B(e) + nη`.
* **F7.7.**  `Bc k = ∫_0^{π/2} 2 sin^{2a−1}cos^{2b−1} = B(a, b)`; the theorem.

* 2026-12-03: **F7 DONE — `B(a, b)` is transcendental for rational `a, b > 0`, `a + b < 1`**
  (gates 225, 226).  The route follows the design above with these changes: `ξ_m` is not an
  unknown (it does not occur in the derivatives); the integrality rescaling is generic.
  * `SchneiderBeta/Algebraic.lean`: `SatzAlg ι σ` (finite index types, system over `ℤ`,
    algebraic values and quasi-periods, independence over `ℂ`), **`SatzAlg.contradiction`**
    (adjoin the values, `exists_common_multiple`, `exists_homog`, change of variable
    `z = D^n·z̃`).
  * `SchneiderBeta/Indep.lean`: `exists_entire_mul`, `eval_eq_zero_of_eventually`,
    **`indep_of_shift`** (periodic independent functions + one function with a nonzero
    quasi-period), `eq_zero_of_eventually_nhds`.
  * `Fermat/Pole.lean`: `hP φ₁ φ = 1/(sin²φ − sin²φ₁)`, `eq_of_sin_sq_eq`, `exists_isForm_hP`,
    **`Good.pole_sum`** (master formula with a simple pole).
  * `Fermat/ThetaQuot.lean`: `Den`, `Num`, `Num_div_Den`, `quot_add`, `exists_growth`.
  * `Fermat/BasePoint.lean`: `exists_injective_choice`, `infinite_algebraic` (open mapping),
    **`Margin.exists_base`**, **`exists_poles`** (Gershgorin).
  * `Fermat/OneVar.lean`: `sg`, `cg`, `dx`, `mkv`, `qv`, `dU_eq`, derivatives in the form
    `value·(algebraic)·dx` (`hasDerivAt_pow_log`, `…_mul_log`, `…_inv_log`).
  * `Fermat/System.lean`: `LocalInv γ κ Z O`, `xf`, `sum_mkv_mul`, `Var N`, `Fv`, `genv`,
    **`LocalInv.hode`**.
  * `Fermat/Values.lean`: `mem_of_mul_eq_one`, **`LocalInv.isAlgebraic_Fv`**,
    **`LocalInv.indep_A`**.
  * `Fermat/Periods.lean`: `sum_chi`, `sum_dU`, `beta_ne_zero`, `span_lam`,
    **`exists_period_basis`**, `isAlgebraic_lam`.
  * `Fermat/Assembly.lean`: `sum_zeros_eq`, `Good.pole_sum_enum`, `false_of_isAlgebraic`,
    **`transcendental_Bc`**.
  * `Fermat/BetaValue.lean`: `Bc_eq_dlmfBeta` (DLMF 5.12.2; integrability from the value of the
    integral being nonzero), `transcendental_dlmfBeta_nat`, **`transcendental_beta_of_rat`**.
  Lean notes: `derive_fintype%` needs `set_option synthInstance.maxSize 1000`; `eq_intCast`
  rewrites `MvPolynomial.C n`; dot notation fails on `HasDerivAt` (an abbreviation);
  `Finset.prod_le_prod₀`; `Set.Infinite.sdiff`; root-level `mul_eq_one_comm`,
  `det_ne_zero_of_sum_col_lt_diag`.

### Design of F8 (second kind), worked out 2026-12-03

Goal: `π/B(a, b)` transcendental for `a + b < 1`; then `B(1 − a, 1 − b)` by the reflection
`B(a,b)·B(1−a,1−b) = π·sin π(a+b)/((1−a−b)·sin πa·sin πb)`, and all rational arguments with
`a, b, a + b ∉ ℤ` by the recurrences.  No integrals of the second kind and no multivalued
functions are needed:

* `k̄ = (r, s) ∈ Idx N`, `χ′ = conj χ_{k̄}` (the character of the second-kind class
  `(N − r, N − s)`), `f = sF(α′, β′)` with `α′ = 1 − 2r/N`, `β′ = 1 − 2s/N`.
* **F8.1.**  Expose `ell` explicitly in `FermatTheta` (conjugate-linear diagonal form in the
  period).  Then `Σ_g χ′(g)·ell (cj g) v = 0` (orthogonality), and the quasi-period
  `ell (lam g) (e_{k̄})` is explicit.
* **F8.2.**  The forms `σ_g(φ) = (χ′(g)·f(φ)·hP φ₁ φ) • v` are `IsForm`s (decay
  `e^{(α′+β′−2)|y|}`, `α′ + β′ < 2`).
* **F8.3.**  `master` for `σ`: at a simple zero the residue of `ld(U − e)(v)·h` is
  `h(Z_i)·DZ_i(v)` (implicit differentiation of `mθ e (γ i) (Zf e i) = 0`); at `φ₁` it is
  `χ′(g) f(φ₁)/dx(φ₁) · ld(U g φ₁ − e)(v)`; the right-hand side vanishes by F8.1.  Hence
  `Σ_g χ′(g) ld(U g φ₁ − e)(v) = −(dx/f)(φ₁) Σ_i χ′(γ_i)(f/dx)(Z_i)·t_i(φ₁)·dx_i(v)`
  for all `φ₁` near the pole.
* **F8.4.**  Differentiate in `φ₁`: with `R(e) = Σ_g χ′(g) ld(U g φ₁ − e)(dU g φ₁)`,
  `∂_v R = Σ_i χ′(γ_i)(f/dx)(Z_i)·dx_i(v)·[(dx/f)′(φ₁) t_i + (dx/f)(φ₁) dx(φ₁) t_i²]`.
  `R` is a theta quotient (`Num/Den`) with quasi-periods `2πi·N²·sF_{k̄}(φ₁)·ell λ (e_{k̄})`.
* **F8.5.**  Add the unknown `E = R − R(e_b)` (and two algebraic constants) to the system;
  `χ′(γ_i) = χ_{k̄}(γ_i)^{N−1}`; take `φ₁ = φ_{k₀}`.
* **F8.6.**  Contradiction from `π/Bc k̄` algebraic; **F8.7.** reflection, recurrences, the full
  theorem; AzBigExpFloat predicates.

* 2026-12-03: **F8 DONE — Schneider's theorem in full: `Fermat.transcendental_beta`**
  (`B(a, b)` transcendental for rational `a, b` with `a, b, a + b ∉ ℤ`; gate 227).
  * `Theta/Hermitian.lean`: `exists_thetaFn_herm` — the theta function renormalized by
    `exp(−πi·B(z, z))`, exponents `H(z, λ)/(2i)`; `hermL`, `sum_herm_smul`.
    `FermatTheta` has the new field `hell : ell x z = herm hw z x / (2i)`.
  * `Fermat/SecondForm.lean`: `fS k = sF(−α_k, −β_k)`, `norm_fS_le`, **`exists_isForm_fS`**.
  * `Fermat/SecondSum.lean`: `sum_conj_chi_ell_cj` (the right-hand side of the master formula
    vanishes), `ell_lam_single`, `deriv_mθ_ne_zero`, **`Good.conj_sum`**.
  * `Fermat/Assembly.lean` refactored: `structure Setup T` (`exists_setup`), `Setup.ΨA`,
    `ΨA_germ`, `ΨA_shift`, `exists_growthA`, `indepA`; shared by both kinds.
  * `Fermat/SecondKind.lean`: `Setup.fderiv_theta_eq` (implicit differentiation),
    `conj_sum_enum`, `wS = dx/fS`, `sum_ld_eq`, `sum_ldD` (derivative in the pole),
    **`Setup.dd_Rf`**.
  * `Fermat/SecondAssembly.lean`: `gen2`, `Setup.f2`, `hode2` (unknowns `Var N ⊕ Bool`),
    `ΨE`, `ηE`, `isAlgebraic_ηE`, **`transcendental_pi_div_Bc`**.
  * `Fermat/BetaTheorem.lean`: `transcendental_pi_div_beta_of_rat`, `dlmfBeta_one_sub`
    (reflection), `exists_gamma_shift`, **`transcendental_beta`**,
    `transcendental_betaIntegral`.
  The design above was followed except that the quasi-periods are used directly (no linear
  correction: in the Hermitian normalization the boundary constants vanish).
  Next: AzBigExpFloat Beta predicates without fuel (replace the Chudnovsky certificates of
  `betaRat` etc. by `transcendental_beta`).

* 2026-12-03: **AzBigExpFloat predicates DONE** (gate 228).  `irrational_beta_of_den_ne_one` (real
  Gamma form) in `BetaTheorem.lean`; `betaSpecial`, `betaRatSpecial` accept every pair of
  non-integers (details in `docs/azfloat_plan.md`, last entry).  The arc is complete.
