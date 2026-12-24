# DLMF §10.23 Sums — source transcription

Source: dlmf.nist.gov/10.23 (V1.2.9), fetched 2026-12-23, from the page's TeX.

## (i) Multiplication theorem
- 10.23.1 (|λ²−1| < 1): `𝒞_ν(λz) = λ^{±ν}Σ_{k≥0} (∓1)^k(λ²−1)^k(½z)^k/k!·𝒞_{ν±k}(z)`. If `𝒞 = J` and the upper signs are taken, the restriction on λ is unnecessary.

## (ii) Addition theorems
- 10.23.2 (|v| < |u|): `𝒞_ν(u±v) = Σ_{k∈ℤ} 𝒞_{ν∓k}(u)J_k(v)`. The restriction is unnecessary when `𝒞 = J` and ν is an integer.
- 10.23.3: `J_0²(z) + 2Σ_{k≥1}J_k²(z) = 1`.
- 10.23.4 (n ≥ 1): `Σ_{k=0}^{2n}(−1)^kJ_k(z)J_{2n−k}(z) + 2Σ_{k≥1}J_k(z)J_{2n+k}(z) = 0`.
- 10.23.5: `Σ_{k=0}^nJ_k(z)J_{n−k}(z) + 2Σ_{k≥1}(−1)^kJ_k(z)J_{n+k}(z) = J_n(2z)`.
- 10.23.6: `w = √(u²+v²−2uv cos α)`, `u − v cos α = w cos χ`, `v sin α = w sin χ`; branches continuous, `w → u`, `χ → 0` as `v → 0`.
- 10.23.7 (|ve^{±iα}| < |u|): `𝒞_ν(w){cos,sin}(νχ) = Σ_{k∈ℤ}𝒞_{ν+k}(u)J_k(v){cos,sin}(kα)`. Unrestricted when `𝒞 = J` and ν is an integer.
- 10.23.8 (ν ≠ 0,−1,…; |ve^{±iα}| < |u|): `𝒞_ν(w)/w^ν = 2^νΓ(ν)Σ_{k≥0}(ν+k)·𝒞_{ν+k}(u)/u^ν·J_{ν+k}(v)/v^ν·C^{(ν)}_k(cos α)`. Unrestricted when `𝒞 = J`.
- 10.23.9 (ν ≠ 0,−1,…): `e^{iv cos α} = Γ(ν)/(½v)^ν·Σ_{k≥0}(ν+k)i^kJ_{ν+k}(v)C^{(ν)}_k(cos α)`.

## (iii) Series expansions of arbitrary functions
- 10.23.10 (|z| < c): `f(z) = a_0J_0(z) + 2Σ_{k≥1}a_kJ_k(z)`, c = distance from 0 of the nearest singularity.
- 10.23.11 (0 < c′ < c): `a_k = (2πi)^{−1}∫_{|t|=c′}f(t)O_k(t)dt`.
- 10.23.12 (|z| < |t|): `1/(t−z) = J_0(z)O_0(t) + 2Σ_{k≥1}J_k(z)O_k(t)`.
- 10.23.13: `O_0(t) = 1/t`; (n ≥ 1) `O_n(t) = ¼Σ_{k=0}^{⌊n/2⌋}(n−k−1)!n/k!·(2/t)^{n−2k+1}`.
- 10.23.14: `z^νf(z) = a_0J_ν(z) + 2Σ_{k≥1}a_kJ_{ν+k}(z)` (reference only).
- 10.23.15 (ν ≠ 0,−1,…): `(½z)^ν = Σ_{k≥0}(ν+2k)Γ(ν+k)/k!·J_{ν+2k}(z)`.
- 10.23.16: `Y_0(z) = (2/π)(ln(½z)+γ)J_0(z) − (4/π)Σ_{k≥1}(−1)^kJ_{2k}(z)/k`.
- 10.23.17: `Y_n(z) = −n!(½z)^{−n}/π·Σ_{k=0}^{n−1}(½z)^kJ_k(z)/(k!(n−k)) + (2/π)(ln(½z) − ψ(n+1))J_n(z) − (2/π)Σ_{k≥1}(−1)^k(n+2k)J_{n+2k}(z)/(k(n+k))`.
- 10.23.18: `∫_0^1t^{1/2}|f(t)|dt < ∞`; 10.23.19 (ν ≥ −½): `a_m = 2/J_{ν+1}(j_{ν,m})²·∫_0^1tf(t)J_ν(j_{ν,m}t)dt`.
- 10.23.20 (0 < x < 1, f BV on [a,b], 0 < a < x < b < 1): `½f(x−)+½f(x+) = Σ_{m≥1}a_mJ_ν(j_{ν,m}x)`.
- 10.23.21 (ν > 0, 0 ≤ x < 1): `x^ν = Σ_{m≥1}2J_ν(j_{ν,m}x)/(j_{ν,m}J_{ν+1}(j_{ν,m}))`.
