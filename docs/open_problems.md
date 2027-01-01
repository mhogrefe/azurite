# Open problems whose resolution would benefit Azurite

Started 2026-11-23.  A correctly rounded function needs no fuel when its value is known **not to
be a dyadic rational** (a rounding boundary at precision `p` is one).  Irrationality is the usual
way to know that, but it is more than is needed: for every item below the weaker statement
"the value is not in `ℤ[1/2]`" would already remove the fuel.  Each entry names the functions
that are still on fuel (their `ZivSpec` has the argument outside its `N` set) and what a proof
would have to deliver.  Statuses are to the best of my knowledge and should be checked against
the literature before work starts.

## 1. Irrationality: genuinely open

| # | Statement (enough: "not dyadic") | Removes the fuel in | Notes |
|---|---|---|---|
| 1.1 | `γ` (Euler's constant) is irrational | `eulerGamma`; then, with 2.2, `ψ` at every rational | The classic.  Known: a rational `γ` has an astronomically large denominator (continued fraction), nothing more. |
| 1.2 | `ln A` / `A` (Glaisher–Kinkelin) is irrational; equivalently `ζ′(−1)`, or `ζ′(2)/π²` given 1.1 and 1.3 | `glaisherKinkelin` | `ln A = 1/12 − ζ′(−1)`. |
| 1.3 | `ln π` is irrational (**claimed proved 2026-12-12, §4**) | `lnGamma` at half-integers (`ln Γ(1/2) = ½ ln π`), `lnAbsGamma`, `lnBeta` at such arguments | Open although `π` is transcendental; follows from Schanuel. |
| 1.4 | `Γ(a/q)` is irrational for a denominator `q ∉ {1, 2, 3, 4, 6}` (**settled for Azurite 2026-12-30: a kernel-checked proof is vendored, `Azurite.irrational_gamma_rat`, and `gamma`, `reciprocalGamma`, `gammaRat`, `reciprocalGammaRat` no longer depend on fuel anywhere: §5**) | `gamma`, `reciprocalGamma`, `gammaRat` there; for floats this is every argument `k/8`, `k/16`, … | First cases `Γ(1/5)`, `Γ(1/8)`.  Known for `q = 5`: two of `π, Γ(1/5), Γ(2/5)` are algebraically independent, which does not settle `Γ(1/5)` alone.  The general statement is part of the Rohrlich–Lang conjecture. |
| 1.5 | `B(a, n)` at an integer `n` beyond the exact values (`n > 64`, or a long `a`) (**settled 2026-12-30: `beta`, `betaRat`, `betaFloatRat` no longer depend on fuel anywhere**) | `beta`, `betaRat`, `betaFloatRat` | For `a`, `b` not integers: `π / sin (π a)` times a rational when `a + b ∈ ℤ`, Schneider's theorem (2.3) otherwise (2026-12-03).  At an integer the value is rational, and `Theory/Transcendental/BetaIntDyadic.lean` says when it is dyadic: for a dyadic `a` only on the lines `a = 1`, `b = 1` and at `B(−1/2, 2) = −4`; for any rational `a` only for `n ≤ 6` and a short `a`, or with more bits than the precision. |
| 1.6 | `Γ(x + y)/Γ(x)` where none of `x`, `y`, `x + y` is an integer | `genPochhammer`, `genPochhammerRat` | Reduces to 1.4/1.5 in the rational case.  Settled (2026-12-31): an integer `y` (the value is rational; Pochhammer's symbol and the falling factorial need no fuel), and a positive integer `x` or `x + y` (irrational, by the transcendence of `Γ` at rationals). |
| 1.7 | `ψ(a/q)` is irrational | `digamma`, `digammaRat` | By Gauss's formula `ψ(a/q) = −γ − (elementary terms)`; needs 1.1 and 2.2.  Known: `ψ(a/q) + γ` is transcendental (2.2). |
| 1.8 | `ψ⁽ⁿ⁾(a/q)` for even `n` at `q ∉ {1, 2, 3, 4, 6}`, and for odd `n` off the certified cases | `polygamma`, `polygammaRat` | Even `n` at `q ∈ {1, 2, 3, 4, 6}`: **certified 2026-12-29** (`Azurite.irrational_polygammaR_div_two_all`, `Azurite.irrational_polygammaR_rat`) from the algebraic independence of `π` and the odd zeta values (`Azurite.algebraicIndependent_pi_oddZeta`, vendored, §4); `n = 2` at `q ≤ 2` also by Apéry's theorem, **formalized 2026-12-03** (`Azurite.Apery.irrational_zeta3`, `docs/apery_plan.md`).  Even `n` at `q = 5, 8, …`: `L`-values of even characters.  Odd `n` at `q = 4`: e.g. `ψ′(1/4) = π² + 8G` needs the linear independence of `1, π², G`, more than the irrationality of Catalan's `G`. |
| 1.9 | The zeros `xₙ` of `ψ` are irrational; `Γ(xₙ)` is irrational | `psiZero`, `gammaExtremum` | Nothing known, to my knowledge. |
| 1.10 | `G(a/q)` (Barnes) is irrational at a non-integer | `barnesG`, `barnesGRat` | `G(1/2) = 2^(1/24) e^(1/8) π^(−1/4) A^(−3/2)`: needs 1.2 and more.  `G(1/4)` also involves Catalan's constant and `Γ(1/4)`. |
| 1.11 | `ln Γ(a/q)` is irrational | `lnGamma`, `lnGammaRat` | Follows from the transcendence of `Γ(a/q)` only via a statement of Schanuel type. |
| 1.12 | `Γ_q(x)` is not dyadic for a rational (or dyadic) base `q ≠ 1` and a rational non-integer `x` | `qGamma`, `qGammaRat`, `qGammaFloatRat`, `qGammaRatFloat` | `Γ_q(x) = (1 − q)^(1−x) (q; q)_∞/(q^x; q)_∞`.  For a rational `q = 1/b` the values `(q; q)_∞` are of the kind covered by Nesterenko's theorem on modular functions (`η` at algebraic nome is transcendental), but the quotient with `(q^x; q)_∞` and the algebraic factor is not; irrationality results for `q`-series (Borwein, Bézivin, Bundschuh–Väänänen) treat `q`-logarithms and `q`-exponentials at `q = 1/b`, not this quotient, to my knowledge.  At a positive integer `x` the value is a known rational (exact above a size bound it goes through the loop: there one would want "the `q`-factorial is no `p + 1`-bit number", an elementary statement about its odd part). |
| 1.13 | `ln \|Γ_q(x)\|` is not dyadic for a rational (or dyadic) base `q ≠ 1` and a rational `x` that is no integer, and at the integers `n ≥ 3` beyond the size bound of the exact `q`-factorials | `lnAbsQGamma`, `lnQGamma` and their `Rat`, `FloatRat`, `RatFloat` variants | At an integer `n ≥ 3` the value is `ln` of a rational above `1`, irrational by Lindemann (formalized: `irrational_log_rat`), and the functions are fuel-free there as long as the `q`-factorial is formed; lifting the size bound only needs the bracket to certify "the value is not `0`", an engineering matter, not an open problem.  At a non-integer `x` the statement is of Schanuel type on top of 1.12, as 1.11 is on top of 1.4.  The one exceptional kind of point: a non-integer `x < 0` with `\|Γ_q(x)\| = 1` (they exist between the poles) has the dyadic value `0`; such `x` are presumably never rational, a statement of the kind of 1.9. |
| 1.14 | `B_q(a, b)` is not dyadic for a rational (or dyadic) base `q ≠ 1` and rational `a`, `b` off the integers and off the zeros and poles | `qBeta` and its five variants (`qBetaRat`, `qBetaFloatFloatRat`, …) | `B_q(a, b) = (1 − q) (q; q)_∞ (q^(a+b); q)_∞ / ((q^a; q)_∞ (q^b; q)_∞)`.  **Not true without exceptions**: for a positive integer `a = n` the value is `Γ_q(n) (1 − q)^n / ∏_{k<n} (1 − q^(b+k))`, algebraic in `q^b`, and it is rational where `q^b` is (`B_{1/4}(1, 1/2) = 3/2`).  So the statement to prove has two parts: (i) an elementary one — for an integer argument, decide when that algebraic number is dyadic (this would let the function answer without fuel there: a closed-form path, not written); (ii) off the integers, a statement about quotients of `q`-Pochhammer values of the kind of 1.12, open to my knowledge.  As for `B` (1.5), a classical transcendence theorem may cover part of (ii): `q`-analogues of Schneider's theorem on `B(a, b)` are not known to me. |
| 1.15 | `ln \|B_q(a, b)\|` is not dyadic for a rational (or dyadic) base `q ≠ 1` and rational `a`, `b` off the integers, the zeros and the poles | `lnAbsQBeta`, `lnQBeta` and their five variants each | At positive integers the value is `ln` of a positive rational, irrational unless that rational is `1` (formalized; the functions are fuel-free there while the rational is formed).  For an integer argument `n` and a rational `b` the value is `ln` of an algebraic number (see 1.14): irrational by Lindemann–Weierstrass unless that number is `1` — a known theorem in its general form (`ln` of an algebraic number `≠ 0, 1` is transcendental), **not formalized here beyond rationals**; it belongs in §2.  Off the integers: a statement of Schanuel type on top of 1.14.  Exceptional points with `\|B_q(a, b)\| = 1` (value `0`) exist on curves in the `(a, b)` plane; whether rational points lie on them is of the kind of 1.9. |
| 1.16 | `erf r` is not dyadic for a rational (or dyadic) `r ≠ 0`; the same for `erfc`, the Fresnel integrals `C(r)`, `S(r)`, `iⁿerfc(r)`, and `inverf`/`inverfc` at rational arguments | the planned `erf`, `erfc`, `gaussP`/`gaussQ`, `fresnelC`/`fresnelS`, `ierfc`, `inverf` (`docs/azfloat_plan.md`, "Planned: the functions of DLMF Chapter 7") | **Not a Siegel–Shidlovskii consequence (checked 2026-12-13).**  `f(z) = ∫₀^z e^{−t²} dt` has exponential order 2, so neither it nor `e^{−z²}` is an E-function; what is one is `φ(w) = M(½, 3/2, −w) = ∑ (−w)ⁿ/(n!(2n+1))`, with `f(z) = z φ(z²)` and `φ + 2wφ′ = e^{−w}`.  Siegel–Shidlovskii (Beukers's form) at the algebraic point `w = α² ≠ 0` gives: `f(α)` and `e^{−α²}` are algebraically independent over `ℚ̄` (the functions `φ`, `e^{−w}` are algebraically independent over `ℚ̄(w)`, since otherwise `∫e^{−t²}` would be elementary).  But `erf α = (2/√π) f(α)`, so "`erf r` not dyadic" is the statement `f(r) ∉ √π·ℚ`, an algebraic independence of `f(r)` and `π`: `π` is not a value of an E-function at an algebraic point, and no such independence is known to me — a Schanuel-type question, like 1.3 and 1.11.  The same `√π` (or `π` in the argument, for `C`, `S`) blocks the whole family.  A 2021 arXiv preprint claiming irrationality of expressions in `erf(1/2)`, `erf(1/√2)` (2109.11346) has an unjustified prime-gap step and is not usable. |
| 1.17 | `P(a, x)` (equivalently `Q`, `γ(a, x)`, `Γ(a, x)`) is not dyadic for rational non-integer `a > 0` and rational `x > 0`; likewise `E_p(x)` for rational `p`, `x > 0` (including integer `p`, through `E₁`) | the planned incomplete gamma functions (design note in `docs/azfloat_plan.md`, Chapter 8) | Integer `a ≥ 1` is settled by Lindemann (`transcendental_exp_rat`): the value is `e^{−x}` times a nonzero rational, up to an added rational. `a = 1/2` is 1.16 (`erfc √x`). |
| 1.18 | `Ai(r)`, `Ai′(r)`, `Bi(r)`, `Bi′(r)` are not dyadic for a dyadic (or rational) `r ≠ 0`; the same for the Scorer functions `Gi`, `Hi` and their derivatives, and for the real zeros `a_k`, `a′_k`, `b_k`, `b′_k` | the planned Chapter 9 functions (`docs/azfloat_plan.md`, "Planned: the functions of DLMF Chapter 9") | **At `r = 0` it is settled** (formalized Chudnovsky: `π`, `Γ(1/3)` algebraically independent; the eight values at `0` are algebraic multiples of `π^a Γ(1/3)^b`, `b ≠ 0`). **For `r ≠ 0` it is not a Siegel–Shidlovskii consequence** (checked 2026-12-16): `f(z) = ₀F₁(;2/3;z³/9)` and `g(z) = z ₀F₁(;4/3;z³/9)` are E-functions, so for algebraic `r ≠ 0` the values `f(r)`, `g(r)`, `f′(r)` are algebraically independent over `ℚ̄` (transcendence degree 3; `W(f, g) = 1` removes the fourth). But `Ai(r) = c₁f(r) − c₂g(r)` with `c₁ = 3^{−2/3}/Γ(2/3)`, `c₂ = 3^{−1/3}/Γ(1/3)`, `c₁c₂ = 1/(2√3π)`, so "not dyadic" needs the independence of `{π, Γ(1/3)}` from `{f(r), g(r)}`, which `π`, `Γ(1/3)` not being E-function values at algebraic points puts out of reach (Schanuel type, as for `erf`, 1.16). `Hi(r)` adds the `Γ(2/3)` series; the zeros are values of an inverse function and nothing is known about them. |
| 1.19 | The real and the imaginary part of the complex `AGM(a, b)` ("right choice" of the square roots) are not dyadic for Gaussian rationals `a`, `b` with `ab(a + b) ≠ 0` and `b/a` no positive rational, unless the part is `0` | the complex `agmPrecRound`, `agmGaussianRatPrecRound` (both complex float types) | **Settled if `b/a` is a positive rational**: the parts are real AGMs times signs, so `Azurite.Schneider.irrational_AGM` applies (2.1).  In general `M = AGM(a, b)` is `π/ω`, up to an algebraic factor, for a period `ω` of an elliptic curve `E` with algebraic invariants, so `M` itself is transcendental by Schneider's theorem, but that says nothing about `Re M = (M + M̄)/2`: `M̄` belongs to the conjugate curve `Ē`, and `Re M ∈ ℚ` is a relation of degree 2 between `π` and the periods `ω`, `ω̄` of `E` and `Ē`.  If `E` and `Ē` are not isogenous, this needs the algebraic independence of numbers from two different curves (the period conjecture for `E × Ē`); Chudnovsky's theorem gives two independent numbers among the periods and quasi-periods of one curve, and Wüstholz's analytic subgroup theorem linear relations only, and Schanuel's theorem does not contain elliptic periods.  The period conjecture for abelian varieties claimed on 2026-12-12 (§4) would presumably settle it; not checked.  Also open: which pairs have a part `0`, besides `b = ±ā` and the pairs with `b/a > 0` on an axis. |
| 1.20 | `Y_n(r)`, `K_n(r)` are not dyadic for an integer `n` and a rational `r > 0`; `J_ν(r)`, `I_ν(r)`, `Y_ν(r)`, `K_ν(r)` for a rational `ν` with `2ν` no integer | the planned Chapter 10 functions (`docs/azfloat_plan.md`, "Planned: the functions of DLMF Chapter 10") | Integer order of `J`, `I`: see 2.8. For `Y_n`, `K_n` the logarithmic term brings in `γ + ln(r/2)`, and `Y_n` also `1/π`; for non-integer `ν` the factor `(r/2)^ν/Γ(ν + 1)` multiplies an E-function value. Siegel–Shidlovskii says nothing about these products. `2ν` odd: elementary functions, settled by Lindemann–Weierstrass (spherical Bessel functions) and by Schanuel's theorem (the extra `π^{−1/2}`), not yet derived. Status "open" is to our knowledge, not checked in the literature. |
| 1.21 | `𝐇_n(r)`, `𝐋_n(r)`, `𝐄_n(r)` are not dyadic for an integer `n` and a rational `r ≠ 0`; the same for `𝐊_ν`, `𝐌_ν` (`r > 0`) and for rational `ν` with `2ν` no odd integer | the planned Chapter 11 functions (`docs/azfloat_plan.md`, "Planned: the functions of DLMF Chapter 11") | `(π/2)𝐇_n(z)` is a power series with rational coefficients solving an inhomogeneous Bessel equation, the setting of Siegel–Shidlovskii (cf. 2.8), but the value wanted has the extra factor `1/π`, so its transcendence alone does not suffice. Literature not searched. `ν = n + ½` is elementary: `𝐊_{n+½}(r)` from the transcendence of `π`, the others from Schanuel's theorem (vendored). |
| 1.22 | `U(a, r)`, `V(a, r)`, `W(a, r)` are not dyadic for rational `a`, `r`, outside the settled cases | the planned Chapter 12 functions (`docs/azfloat_plan.md`, "Planned: the functions of DLMF Chapter 12") | **Settled for half odd integers of one sign**: `U(−n − ½, r) = e^{−r²/4}Heₙ(r)`, `r ≠ 0`, is `0` or transcendental (Lindemann), and `V(n + ½, r)` is `√(2/π)e^{r²/4}` times a rational number (the vendored Schanuel theorem). `U(½, r)` is `erfc` (1.16). Otherwise the value is a combination of two Kummer functions at `½r²` with coefficients that contain `Γ` at two different arguments, a power of `2` and `√π`; even at `r = 0`, where one term is left, we know of no theorem for general `a`. |

## 2. Known theorems that are not formalized

These are not open, but each is the missing step for some fuel, and a formalization is the same
kind of work as a new proof.

| # | Theorem | Removes the fuel in | Notes |
|---|---|---|---|
| 2.1 | Schneider (1937): a nonzero period `ω` of an elliptic curve with algebraic invariants is transcendental, and so is `ω/π` | the general `agm`, `agmRat`, `agmFloatRat` (`AGM(1, b) = π / (2 K(k′))`) | **The case needed is formalized (2026-12-02):** `Azurite.Schneider.irrational_AGM` — the AGM of two distinct positive rationals is irrational (`Azurite/Theory/Schneider/`, ledger `docs/schneider_plan.md`).  The three functions are fuel-free since then (`agmPrecRound_eq_liftVal₂`, `agmRatPrecRound_eq_liftVal₀`, `agmFloatRatPrecRound_eq_roundVal`).  Algebraic irrational arguments and transcendence are not covered (not needed: floats and `AzRat`s are rational). |
| 2.2 | Baker's theorem on linear forms in logarithms (**implied by a 2026-12-12 claim, §4**) | `ψ(a/q) + γ` transcendental (Murty–Saradha); with 1.1 this is 1.7 | The quadratic Gelfond–Schneider case is formalized; Baker is the general tool. |
| 2.3 | Schneider (1941): `B(a, b)` is transcendental for rational `a`, `b`, `a + b` not integers | `beta`, `betaRat`, `betaFloatRat` at all such arguments | **Formalized 2026-12-03:** `Azurite.Fermat.transcendental_beta` (`Azurite/Theory/Fermat/BetaTheorem.lean`, ledger `docs/schneider_beta_plan.md`); `betaSpecial` and `betaRatSpecial` now accept every pair of non-integers. |
| 2.4 | Gelfond–Schneider in general (beyond the quadratic case) (**implied by a 2026-12-12 claim, §4**) | nothing on fuel at present | For completeness; needed if `pow` ever takes algebraic irrational arguments. |
| 2.5 | Nesterenko (1996): `π`, `e^π`, `Γ(1/4)` are algebraically independent | nothing on fuel at present | Would give mixed values such as `Γ(1/4) e^π`. |
| 2.6 | Lindemann–Weierstrass (or just Lindemann's theorem for algebraic arguments): `ln α` is transcendental for an algebraic `α ≠ 0, 1` (**implied by a 2026-12-12 claim, §4**) | `lnAbsQBeta`/`lnQBeta` at an integer argument (1.15), once a closed-form path for an integer argument exists; `lnAbsQGamma` nowhere new | Only the rational case (`irrational_log_rat`) is formalized. |
| 2.7 | Siegel–Shidlovskii (1956; Beukers 2006) for the Kummer function `M(½, 3/2, −w)` and `e^{−w}`: for an algebraic `α ≠ 0`, `∫₀^α e^{−t²} dt` and `e^{−α²}` are algebraically independent over `ℚ̄`; likewise `∫₀^α e^{t²} dt` and `e^{α²}` | the `π`-free values: Dawson's `F(r) = e^{−r²}∫₀^r e^{t²}` (planned `dawson`), `√π/2 · erf r`, `e^{r²}∫_r^∞ e^{−t²}` (i.e. `(√π/2) erfcx r`), and the unnormalized Fresnel integrals `∫₀^r cos t²`, `∫₀^r sin t²` (DLMF's `C₁`, `S₁` up to `√(2/π)`) — none of them is a Chapter 7 function as DLMF normalizes it, except Dawson | Not formalized anywhere, to my knowledge (no Lean/Isabelle/Coq formalization of E-functions or Siegel's method found 2026-12-13).  A self-contained modern proof is Adamczewski–Faverjon, "The Siegel–Shidlovskii method revisited" (arXiv 2611.02907); the statement with its hypotheses (`α T(α) ≠ 0`) is Theorem 1 of Adamczewski–Rivoal, arXiv 1708.00217.  A formalization is a project of the size of the Schneider/Apéry ones; it would make `dawson` fuel-free and nothing else in Chapter 7. |
| 2.8 | Siegel (1929): for a rational `ν` with `2ν` no odd integer, and an algebraic `α ≠ 0`, the numbers `E(α)`, `E′(α)` with `E(z) = Γ(ν + 1)(z/2)^{−ν}J_ν(z)` are algebraically independent over `ℚ` (`ν` no negative integer) | the planned `J_n(x)`, `I_n(x)` (integer `n`, rational `x ≠ 0`), the ratios `J_{ν+1}/J_ν`, `I_{ν+1}/I_ν`, and the zeros `j_{ν,m}` (not `y_{ν,m}`) | Not formalized. The special case of 2.7 for one equation of order 2, where Siegel's original argument is self-contained. It would settle a zero `j_{ν,m}` as well: at an algebraic zero `E(α) = 0`. |

## 3. Not irrationality, to be extended

* **Worst-case precision** (the table maker's dilemma): an effective bound on how close a value
  can be to a `p`-bit rounding boundary would replace the Ziv loop by one evaluation at a known
  precision, for every function at once.  The known effective measures (Baker type) are far too
  weak to be useful; a bound of `p + O(log p)` extra bits is conjectured on probabilistic
  grounds.
* Constants and functions not yet in Azurite whose arithmetic nature is open (`ζ(5)`, `ζ(3)`
  beyond irrationality, Khinchin's constant, …) belong here when they are implemented.

## 4. Claimed resolutions (OpenAI, 2026-12-12) — unreviewed

On 2026-12-12 OpenAI added to [`openai/math`](https://github.com/openai/math/blob/main/CONTENTS.md)
(family 382, "Arithmetic tensor geometry, periods and transcendence"; manuscripts dated
2026-12-11) claimed proofs of Schanuel's conjecture (complex and `p`-adic), the four exponentials
conjecture (also its strong form), the algebraic independence over `ℚ̄` of `ℚ`-linearly independent
logarithms of algebraic numbers, the joint algebraic independence of `π, ζ(3), ζ(5), …` over `ℚ̄`
(with the Hoffman basis / Zagier dimension formula for multiple zeta values), and the period
conjecture for abelian varieties (called "Mumford–Tate" there).  Lean declarations are registered
for their Comparator checker (Lean v4.34.1, library `OAI`), except for the abelian-variety result,
which the scope note (`lean/docs/382.md`) excludes.  The manuscripts are AI-generated and not
independently reviewed; the same release claims the Riemann hypothesis and abc.  Nothing here is
used in Azurite yet, except Schanuel's conjecture: vendoring was deferred (decision 2026-12-12) to
give the proofs time to be checked, shortened and their corollaries worked out, and on **2026-12-25
the proof of Schanuel's conjecture was vendored** (`Azurite/Theory/Schanuel/`, `Azurite.schanuel`),
from the trimmed port to Lean 4.36 in <https://github.com/b-mehta/OpenAIproofs> (commit 3a83dd7,
1052 files; the Lean proof was reported independently checked).  On **2026-12-29 the independence
of `π` and the odd zeta values was vendored** too (`Azurite/Theory/OddZeta/`,
`Azurite.algebraicIndependent_pi_oddZeta`): the import closure of the Hoffman basis theorem (706
files, `openai/math` commit 0364b3e), ported here from Lean 4.34 to Lean 4.36, with the consequences
for 1.8 derived in `Theory/Transcendental/PolygammaEven` and `OddZeta`.  The other results are still not
vendored; the port leaves out the independence of logarithms, a corollary of Schanuel.  Derived in
Azurite so far (`Theory/Transcendental/SchanuelCorollaries`): `ln π` is transcendental (1.3, not yet
used in `lnGamma`), and the parts of `z^w` for complex powers.  Read only: the listing, the scope notes and
the Comparator statements, not the papers or proofs.

What would follow, if the claims hold:

| Item | Consequence | In their Lean statements? |
|---|---|---|
| 1.3 | `ln π` transcendental (`e, π, ln π, e^π, π^e` jointly algebraically independent).  Also `ln Γ(n + 1/2) = ln r + ½ ln π` is not dyadic (a dyadic value would make `π` algebraic over `ℚ(e)`), so `lnGamma`, `lnAbsGamma`, `lnBeta` become fuel-free at half-integers. | Schanuel and the independence of `e` and `π`: yes |
| 1.8, even `n`, `q ≤ 2` | `ζ(5), ζ(7), …` irrational: `polygamma`/`polygammaRat` fuel-free at the positive integers and half-integers for every even `n`. | Yes (irrationality of every odd `ζ` value).  **Vendored and used 2026-12-29.** |
| 1.8, even `n`, `q ∈ {3, 4, 6}` | `ψ⁽ⁿ⁾(a/q)` is a rational multiple of `ζ(n + 1)` plus an algebraic multiple of `π^(n+1)` (the characters mod `q` are trivial or odd), so the independence of `π` and `ζ(n + 1)` over `ℚ̄` makes it irrational.  This deduction is ours; **formalized 2026-12-29** (`Theory/Transcendental/PolygammaEven`, by the reflection and multiplication formulas instead of characters). | Independence of `π` and the odd `ζ` values: yes |
| 2.2, 2.4, 2.6 | Baker's theorem, Gelfond–Schneider in general, and transcendence of `ln α` for algebraic `α ≠ 0, 1` all follow from the independence of logarithms (e.g. `a^b` algebraic would give the `ℚ̄`-linear relation `log(a^b) − b log a = 0`).  For 1.15 this covers `lnAbsQBeta`/`lnQBeta` at an integer argument, once a closed-form path exists. | Yes |
| 1.4, 1.6 | The period conjecture for CM abelian varieties of Fermat type should give the Rohrlich–Lang statements.  **A preprint now derives them, and they do isolate every single value; the single-value statement is formalized upstream and vendored here (2026-12-30): §5.** | The single values `Γ(a/q)`: yes |

Not affected: 1.1 (`γ`, hence 1.7 and 1.10), 1.2 (`ln A`, `ζ′(−1)`), 1.8 for odd `n` (e.g.
`ψ′(1/4) = π² + 8G` needs `1, π², G` linearly independent; Catalan's `G` is outside the multiple
zeta values) and for even `n` at `q = 5, 8, …` (`L`-values of even characters), 1.9, 1.11
(`ln Γ(1/4)` etc.: Schanuel alone does not suffice, a joint period–exponential statement would be
needed), 1.12–1.15 (`q`-Gamma family), 1.16 (`erf` family: `∫₀^r e^{−t²}dt` is an exponential period, not an exponential of anything, so Schanuel gives no relation between it and `π`; Siegel–Shidlovskii gives its independence from `e^{−r²}` only, and the two results have no common number to join on — the relevant conjecture is the period conjecture for exponential motives, not claimed).  For §3, they also prove irrationality exponent `2` for
`π` and other curve periods, but only for sufficiently large denominators, with no explicit
threshold, which does not bound the Ziv loop.

**Comparator statements read 2026-12-13** (`lean/ComparatorChallenges/*.lean`, each a `sorry`-stub whose
`.json` names the solution module and permits exactly `propext`, `Quot.sound`, `Classical.choice`;
`ℚ̄` is `algebraicClosure ℚ ℂ`; toolchain `leanprover/lean4:v4.34.1`, Mathlib commit `d13f23b7`
of 2026-09-24, two releases behind the v4.36.0 we used then):

| File | Statement | Fit for us |
|---|---|---|
| `HoffmanBasis.lean` | `algebraicIndependent_pi_oddZeta : AlgebraicIndependent ℚ̄ (fun \| none => (π : ℂ) \| some n => riemannZeta (2n+3))` | Exactly the form 1.8 needs: `r ζ(n+1) + β π^{n+1} ∈ ℚ` with `r ∈ ℚ^×`, `β ∈ ℚ̄` is a nonzero polynomial relation over `ℚ̄`, so the value is irrational.  Covers `q ∈ {1, 2, 3, 4, 6}` for every even `n ≥ 2`.  Also `hoffman_basis_rat/alg : HoffmanBasisOver ℚ / ℚ̄` (own `mzv` definition by a `tsum` over strictly monotone tuples). |
| `RiemannZetaValues.lean` | `irrational_odd (n) (0 < n) : ∃ x, Irrational x ∧ riemannZeta (2n+1) = x`; `transcendental_three : Transcendental ℚ (riemannZeta 3)`; `irrational_seven/nine/eleven` | The `q ≤ 2` case of 1.8 alone (a rational multiple of `ζ(n+1)`). |
| `Schanuel.lean` | `schanuel (n) (z : Fin n → ℂ) (LinearIndependent ℚ z) : n ≤ Algebra.trdeg ℚ (adjoin ℚ (range z ∪ range (cexp ∘ z)))` | Gives 1.3 (`z = ![iπ, log π]`) after a short deduction; `trdeg` over `ℚ`, not `ℚ̄`. |
| `AlgebraicIndependenceEPi.lean`, `AlgebraicIndependenceExpPi.lean` | `AlgebraicIndependent ℚ ![e, π]`; `AlgebraicIndependent ℚ̄ ![cexp β, π]` for algebraic `β ≠ 0`; `![e + π, eπ]` | `cexp β ⊥ π` is the Nesterenko-type input minus `Γ(1/4)`; nothing on fuel needs it now. |
| `ComplexLogarithms.lean` | `algebraicIndependent_logarithms : ∀ ι (ℓ : ι → ℂ), (∀ i, cexp (ℓ i) ∈ ℚ̄) → LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ`; `π ⊥ {log p}` | Baker / Gelfond–Schneider / Lindemann (2.2, 2.4, 2.6) in one statement.  Note the `attribute [-instance] instCommCStarAlgebraComplex` the stub needs to match the solution's instance path. |

Nothing in the statements touches 1.16 (`erf`), as expected.  The solution module behind
`HoffmanBasis` (`OAI/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean`) imports the
`MixedTate` tree (58 entries), `PadicLogarithms`, and the shared `Proofs/*` of a 65-entry
`Transcendence/` directory inside a 52 000-file `OAI` library with eleven external `require`s;
the closure for the `π ⊥ ζ` statement alone is unknown without a build and is unlikely to be
small.  Only the statements and import lines were read.

**When vendoring** (as for Catalan's constant, `Azurite/CatalanIrrational/`): port from Lean
v4.34.1, pass the three-axiom check, and take first the odd-`ζ` irrationality and the `π`/odd-`ζ`
independence (`polygamma`), then Schanuel (`ln Γ` at half-integers).

## 5. Claimed proof of the Rohrlich–Lang conjecture (Goel, 2026-12-13) — conditional, unreviewed

D. Goel, *The Rohrlich–Lang Conjecture Holds; Abelian and Mixed Tate Periods Are Disjoint*, Hexagon
preprint [2612.01638](https://hexagonmath.org/2612.01638v2) (v1 2026-12-13; the current "v2" is the
author's fifth TeX version, 2026-12-23).  Read 2026-12-30: the whole TeX source of v2 and the first
40 % of v1 (the theorem statements are the same), through a fetch tool, so quotations should be checked
against the source; none of the inputs was read.

**The claim** (Theorem 1.2(1)).  For every `n ≥ 3`, with `Lₙ = ℚ̄(π, Γ(1/n), …, Γ((n−1)/n))`,

* `trdeg_ℚ̄ Lₙ = 1 + φ(n)/2`;
* the Gamma values at any `φ(n)/2` arguments whose classes form a `ℚ`-basis of the odd part of the
  universal distribution of level `n` are algebraically independent over `ℚ̄(π)`;
* the relations among the `Γ(a/n)` are generated by binomials from the reflection and multiplication
  formulas **and their square roots** (`2·Sat(Rₙ) ⊆ Rₙ`): at `n = 12`,
  `Γ(1/12) Γ(1/2) = c Γ(1/4) Γ(1/3)` with `c² = 2·3^(3/4) sin(5π/12)` is not in the ideal of the
  formulas themselves.

**What it gives for 1.4** (our deduction; the paper states no such corollary, only the sets
`{π, Γ(1/5), Γ(2/5)}`, `{π, Γ(1/8), Γ(1/4)}`, `{π, Γ(1/3), Γ(1/4)}` and Chudnovsky's cases).  Every
`Γ(a/n)` at a rational non-integer is transcendental:

1. `Γ(x + 1) = x Γ(x)` reduces to `0 < a < n` in lowest terms; `n = 2` is `√π`.
2. For `n ≥ 3` the class of `a/n` in the odd part is not `0`: a monomial `∏ Γ(aᵢ/n)^{mᵢ}` is in `ℚ̄ π^ℚ`
   by the standard relations only if `∑ mᵢ (⟨u aᵢ/n⟩ − 1/2)` does not depend on the unit `u` mod `n`
   (Koblitz–Ogus), and for a single `a/n` the units `u = ±1` give `⟨a/n⟩ = 1/2`, that is `n = 2`.
3. So `a/n` extends to a basis, and `π`, `Γ(a/n)` are algebraically independent.

Every non-integer float is `m/2^k`, so this would make **`gamma`, `reciprocalGamma`, `gammaRat`,
`reciprocalGammaRat` fuel-free at every argument** (done 2026-12-30, see the end of this section), and
with them 1.6 in the rational case.  It does not touch 1.11 (`ln Γ(a/q)`: Theorem 1.2(2), the linear disjointness of
the Gamma field from the mixed Tate periods, is about `ζ` values and logarithms of algebraic numbers,
not about `ln Γ`), 1.7 (`ψ`, `γ`), 1.10, or the complex functions (a part of `Γ(a + ib)` is no period
of this kind).

**How it is proved.**  A squeeze `1 + φ(n)/2 = dim MT(Aₙ) = trdeg ℚ̄(periods of Aₙ) ≤ trdeg Lₙ ≤ 1 + φ(n)/2`
for `Aₙ` the product of the Jacobians of `y^d = x(1 − x)`, `3 ≤ d ∣ n`:

| Step | Source |
|---|---|
| the periods of `Aₙ` are Beta values, so lie in `Lₙ`; `dim MT(Aₙ) = 1 + φ(n)/2` (CM theory, `L(1, χ) ≠ 0`) | classical (Gross–Rohrlich, Pohlmann, Yu) |
| `trdeg Lₙ ≤ 1 + φ(n)/2` (universal distribution is free of rank `φ(n)`) | classical (Kubert, Lang) |
| `trdeg(periods) ≤ dim MT` | Deligne 1982 |
| **`trdeg(periods) ≥ dim MT`** — the period conjecture for these CM abelian varieties | **OpenAI, "Monodromy and algebraic relations among periods" (2026-12-11), Thm 7.3**, in `openai/math` (`preprints/…/paper.pdf`) |

So for our purpose the whole content is the last line: the same release as §4, the result that its scope
note **excludes from the Lean statements**.  The paper says its theorems are proved "building on the
cited recent preprints" (v1: "assuming the cited unrefereed preprints").

**Status.**  AI-generated ("None of this contribution has been checked and understood by any human", the
record says); unrefereed; conditional on an unrefereed, unformalized input.  Lean: the paper reports 24
checked statements, 13 unconditional and 11 conditional, and names as *not* formalized the monodromy and
motivic inputs, the geometry of the curves, **the specialization to actual Gamma values**, and the step to
all rationals; M. Kosters' Lean 4 formalization (`michielkosters/lean`, `Rohrlich/Main.lean`) is said to
give the multiplicative conjecture up to a power and the transcendence degree *from the hypotheses of the
OpenAI preprint*.  A second preprint (Z. Wang, arXiv:2612.21122) is said to derive the same formula.

**Correction, same day: the Lean proof we need exists.**  Looking in the repositories instead of the
papers: `openai/math` (commit 0364b3e, the one already used for §4) contains

```lean
theorem OAI.NumberTheory.Transcendence.Exponential.EP.GammaLabels.assembled : EP.GammaLabels
-- structure GammaLabels : Prop where …
--   gamma (x : ℚ) : (¬ ∃ n : ℤ, x = n) → Gamma x ∈ C ∧ mclass (Gamma x) ≠ 0 ∧ (the Galois labels)
```

(`Proofs/ExponentialIndependence.lean`; the structure in `Exponential/Fields/EPSpec.lean`).  `mclass t` is
the class of `log t` modulo the logarithms of algebraic numbers, so `mclass (Γ(x)) ≠ 0` says that
**`Γ(x)` is not algebraic, for every rational non-integer `x`** — item 1.4 outright, with no hypothesis
argument.  Next to it: `EP.GammaApplications.assembled` (`Γ(x)` and `sin b`, `cos b`, `tan b` algebraically
independent for a real algebraic `b ≠ 0`; `e^β` and `Γ(x)` dependent for at most one `x ∈ (0, 1)`),
`EP.Labels.assembled` (the transcendence degree is the rank of the labels), `CMTheory.assembled`.  This is
the CM case, by another route than the general period theorem that the scope note excludes; M. Kosters'
`Rohrlich/` takes exactly these three declarations as hypotheses and derives the saturated Rohrlich
statement and `trdeg = 1 + φ(N)/2`.  There is no Comparator challenge for them.

**Vendored, 2026-12-30.**  The part of `openai/math` (commit 0364b3e) that `EP.GammaLabels.assembled`
needs rests on 669 modules of `Azurite/Theory/OddZeta/` and 34 of `Azurite/Theory/Schanuel/` (§4), and
on 482 further files, now in `Azurite/Theory/GammaValues/`, ported from Lean 4.34 to 4.36 (no statement changed; one instance body,
`MixedTate/AV/Basic.lean`, and proof repairs), plus `Theory/GammaValues/Assembled.lean` with the 57
assembly steps that upstream keeps in `Proofs/ExponentialIndependence.lean` (a file whose own import
closure is 1551 modules, most of them for other theorems).  `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound`.  The statement is about `Complex.Gamma ↑x` for `x : ℚ`, and
`mclass t = 0 ↔ t ∈ ℚ̄` is a three-line lemma of the same tree, so there is no gap between it and

```lean
theorem Azurite.transcendental_gamma_rat (x : ℚ) (hx : ¬ ∃ n : ℤ, x = n) :
    Transcendental ℚ (Complex.Gamma (x : ℂ))
theorem Azurite.irrational_gamma_rat (q : ℚ) (hq : q.den ≠ 1) : Irrational (Real.Gamma (q : ℝ))
```

(`Theory/Transcendental/GammaRational.lean`).  As for §4: the kernel checks the proof; the manuscripts are
AI-written and unreviewed, and there is no Comparator challenge for this statement.

**Used.**  `gammaPrecRound`, `reciprocalGammaPrecRound`, `gammaRatPrecRound`, `reciprocalGammaRatPrecRound`
are correctly rounded at every argument (`gammaPrecRound_eq`, `reciprocalGammaPrecRound_eq`,
`gammaRatPrecRound_eq`, `reciprocalGammaRatPrecRound_eq`): the loop of the last branch is the fuel loop
backed by a certified one (`gammaApprox_cert_nonint`, `gammaRatApprox_cert_nonint`).  The closed forms for
the denominators 2, 3, 4, 6 stay, as the faster path.  Not yet used: 1.6 in the rational case (the
Pochhammer family needs quotients `Γ(x + y)/Γ(x)`, which `EP.Labels.assembled` would give — its closure
is larger), and the algebraic independence statements `EP.GammaApplications.assembled`.

