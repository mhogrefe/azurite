# Apéry's theorem: `ζ(3)` is irrational

Started 2026-12-03.  Goal: `Irrational (∑' n, 1/(n+1)³)`, then no fuel for `polygamma` and
`polygammaRat` of order 2 at the integers and half-integers (`ψ″(1) = −2ζ(3)`,
`ψ″(1/2) = −14ζ(3)`; item 1.8 of `docs/open_problems.md`).

A Lean 4 formalization exists (Liu, Zhang, Zhi, arXiv:2503.07625, repository
`ahhwuhu/zeta_3_irrational`): Beukers's integrals, with the prime number theorem from a separate
project.  Not vendored: it would bring a second analytic library and a port across Mathlib
versions, and Mathlib now has the prime number theorem (`Chebyshev.tendsto_psi_div_atTop`).  The
proof here is Apéry's own, by recurrences — no integrals at all.

## The proof (van der Poorten, "A proof that Euler missed…", 1979)

Over `ℚ`: `t(n,k) = C(n,k)·C(n+k,k)`, `a(n,k) = t(n,k)²`,

  `c(n,k) = Σ_{m=1}^{n} 1/m³ + Σ_{m=1}^{k} (−1)^{m−1} / (2m³·t(n,m))`,

`a_n = Σ_{k≤n} a(n,k)`, `b_n = Σ_{k≤n} a(n,k)·c(n,k)`, `P(n) = 34n³ + 51n² + 27n + 5`.

* **F1/F2 (recurrences).**  `(n+1)³u_{n+1} − P(n)u_n + n³u_{n−1} = 0` for `u = a` and `u = b`.
  Certificates (creative telescoping):
  `B(n,k) = 4(2n+1)(k(2k+1) − (2n+1)²)·a(n,k)`,
  `A(n,k) = B(n,k)·c(n,k) + 5(2n+1)(−1)^{k−1}k/(n(n+1))·t(n,k)`, with
  `(n+1)³a(n+1,k) − P(n)a(n,k) + n³a(n−1,k) = B(n,k) − B(n,k−1)` and the same with
  `a·c` and `A`.  Ingredients: the ratios of `t` at neighbouring indices, and
  `c(n+1,k) − c(n,k) = (−1)^k / ((n+1)²(n+1−k)·t(n+1,k))` (`k ≤ n`).
  **Checked with exact rationals** for `n ≤ 8`, all `k ≤ n + 2`, with Lean's convention
  `1/0 = 0` (scratch `apery_check.py`).
* **F3.**  `a_nb_{n−1} − a_{n−1}b_n = −6/n³` (Casoratian; `a₀ = 1, b₀ = 0, a₁ = 5, b₁ = 6`).
* **F4.**  `|c(n,k) − H_n⁽³⁾| ≤ 1/(n+1)` (`t(n,m) ≥ n + 1`), so `b_n/a_n → ζ(3)`.
* **F5.**  `ζ(3) − b_n/a_n = Σ_{k>n} 6/(k³a_ka_{k−1})`, hence `0 < a_nζ(3) − b_n ≤ 6/a_n`;
  `a` is increasing and `a_n ≥ 25·a_{n−1}` for `n ≥ 6` by F1.
* **F6 (integrality).**  `a_n ∈ ℤ` and `2d_n³b_n ∈ ℤ`, `d_n = lcm(1, …, n)`:
  `C(n+k,k)/C(n+m,m) = C(n+k,k−m)/C(k,m)`, and `m·C(n,m) ∣ d_n` (from
  `1/(m·C(n,m)) = Σ_j (−1)^j C(n−m,j)/(m+j)`).
* **F7.**  `d_n³ ≤ e^{3ψ(n)} ≤ 24ⁿ` eventually (prime number theorem, `ψ(n)/n → 1`,
  `e^{3.15} < 24`), and `24 < 25`.
* **Conclusion.**  If `ζ(3) = p/q` then `2q·d_n³(a_nζ(3) − b_n)` is a positive integer
  `≤ 12q·d_n³/a_n → 0`.

## Milestones

* M1. `Azurite/Theory/Apery/Defs.lean` (definitions, ratios of `t`), `Certificate.lean` (F1, F2).
* M2. `Casoratian.lean` (F3–F5).
* M3. `Integrality.lean` (F6), `Lcm.lean` (F7).
* M4. `Theorem.lean`: `irrational_zeta_three`, bridges to `riemannZeta 3` and `ψ″`.
* M5. AzBigExpFloat: certificates for `polygamma 2` at integers and half-integers, specs, tests, docs.

## Log

* 2026-12-03: plan; certificates verified numerically.
* 2026-12-03: **M1–M5 DONE — the theorem is proven and `polygamma 2` is fuel-free at the
  integers and half-integers.**
  * `Theory/Apery/Defs.lean`: `tN`, `t`, `a`, `c`, `aN`, `bN`, `P`; `t_ratio_n`, `t_ratio_k`
    (for all `n`, `k`, with rational subtraction).
  * `Certificate.lean`: `Bc`, `Ac`, `c_sub`, `a_mul_c_down`, `a_cert_zero/succ/last`,
    `b_cert_zero/succ/last`, **`aN_rec`**, **`bN_rec`**.  Each certificate identity is
    `field_simp; ring` after substituting the solved ratios; all went through as checked
    numerically.
  * `Casoratian.lean`: `aN_zero/one`, `bN_zero/one`, `casoratian`, `ratio_succ`,
    `abs_bN_sub_le`, `aN_mono`, `aN_growth`, `pow_le_aN` (`25ⁿ ≤ aN (n+5)`).
  * `Integrality.lean`: `altSum_mul`, **`mul_choose_dvd_lcmUpto`**, `choose_mul_choose_sub`,
    `IsInt`, `isInt_aN`, **`isInt_bN`**.
  * `Theorem.lean`: `zeta3`, `tendsto_ratio`, **`apery_bounds`** (constant 12 instead of 6:
    the tail of `Σ 1/k³` is bounded by 2), `exp_le_twenty_four`, `eventually_lcm_cube_le`
    (`Chebyshev.tendsto_psi_div_atTop`), **`irrational_zeta3`**, `riemannZeta_three`,
    `irrational_riemannZeta_three`.
  * `Theory/Transcendental/PolygammaValues.lean`: the passage from `ψ⁽ⁿ⁾(1)` to the integers
    and half-integers generalized (`…_of_one`); `polygammaR_two_one` (`ψ″(1) = −2ζ(3)`),
    `irrational_polygammaR_two_one`, `irrational_polygammaR_div_two'` (`n` odd or `n = 2`).
  * AzBigExpFloat: `polygammaSpecial`, `polygammaRatSpecial` accept `n = 2`; the certificates
    (`Equiv/PolygammaCertificate`, `PolygammaRatCertificate`) use the primed theorem; the specs
    and `ZivSpec`s refer to the predicates and did not change.  Tests: `ψ″` at `1`, `1/2`,
    `−3/2`, `5` and (rational) `1`, `3/2` at fuel `0`.
