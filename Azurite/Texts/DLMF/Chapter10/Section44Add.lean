/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section44

@[expose] public section

/-!
# DLMF §10.44(ii): addition theorems for modified Bessel functions

**10.44.3** (Neumann), and the analogues of Graf's theorem 10.23.7 (`mod_graf`) and of Gegenbauer's theorem
10.23.8 (`mod_gegenbauer`), which DLMF cites from Watson §§11.3, 11.41 without stating them. All three
come from §10.23 at `±iu`, `±iv`; `w` and `χ` are the branches of 10.23.6, unchanged by `u, v ↦ ±iu, ±iv`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

theorem graf_mul_of {c : ℂ} (hc0 : c ≠ 0) (u v α : ℂ) :
    grafP (c * u) (c * v) α = grafP u v α ∧ grafQ (c * u) (c * v) α = grafQ u v α := by
  simp only [grafP, grafQ, mul_assoc, mul_div_mul_left _ _ hc0, and_self]

theorem GrafCond.mul_of {u v α c : ℂ} (hc : c = I ∨ c = -I) (h : GrafCond u v α) :
    GrafCond (c * u) (c * v) α := by
  have hn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  obtain ⟨h1, h2⟩ := h
  constructor <;> rw [mul_assoc, norm_mul c, norm_mul c, hn, one_mul, one_mul] <;> assumption

/-! ### Graf's theorem -/

/-- Graf's theorem for `𝒵_ν` in exponential form, on the logarithmic surface:
`𝒵_ν(w)e^{iνχ} = ∑_{k∈ℤ} (−1)^k𝒵_{ν+k}(u)I_k(v)e^{ikα}`. -/
theorem mod_graf_expL (A B ν : ℂ) {u v α : ℂ} (h : GrafCond u v α) :
    HasSum (fun k : ℤ => (-1) ^ k * modBesselZ A B (ν + k) u * besselI k v * cexp (I * (k * α)))
      (modZL A B ν (log u + (log (grafP u v α) + log (grafQ u v α)) / 2) *
        cexp (I * (ν * grafChi u v α))) := by
  have hu := h.ne
  obtain ⟨c, s, A', B', hc, hs, hl, hZ⟩ := exists_modZL_eq_cylL A B ν hu
  have hc0 := ne_zero_of_I hc
  have hE := Complex.exp_ne_zero (ν * s)
  have h1 := (graf_expL A' B' ν (h.mul_of hc)).mul_left (cexp (ν * s))⁻¹
  obtain ⟨p1, p2⟩ := graf_mul_of hc0 u v α
  have p3 : grafChi (c * u) (c * v) α = grafChi u v α := by rw [grafChi, grafChi, p1, p2]
  have e0 := hZ 0 (log u + (log (grafP u v α) + log (grafQ u v α)) / 2)
  simp only [Int.cast_zero, add_zero, zpow_zero, mul_one] at e0
  rw [p1, p2, p3, hl, add_right_comm, e0, mul_assoc, inv_mul_cancel_left₀ hE] at h1
  refine h1.congr_fun fun k => ?_
  have e1 := hZ k (log u)
  rw [← hl, cylL_log _ _ _ (mul_ne_zero hc0 hu), modZL_log _ _ _ hu] at e1
  rw [e1, besselJ_int_mul_of hc, ← zpow_mul_self_of hc]
  linear_combination (-(c ^ k * c ^ k * modBesselZ A B (ν + k) u * besselI k v * cexp (I * (k * α)))) *
    inv_mul_cancel₀ hE

theorem graf_modZL_log {u v α : ℂ} (h : GrafCond u v α)
    (harg : arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 ∈ Ioc (-π) π) (A B ν : ℂ) :
    modZL A B ν (log u + (log (grafP u v α) + log (grafQ u v α)) / 2) =
      modBesselZ A B ν (grafW u v α) := by
  have hu := h.ne
  set X := (log (grafP u v α) + log (grafQ u v α)) / 2 with hX
  have hw0 : grafW u v α ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
  have him : (log u + X).im = arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 := by
    rw [hX, add_im, show (log (grafP u v α) + log (grafQ u v α)) / 2 =
      ((1 / 2 : ℝ) : ℂ) * (log (grafP u v α) + log (grafQ u v α)) by push_cast; ring, im_ofReal_mul,
      add_im, log_im, log_im, log_im]; ring
  have hlog : log (grafW u v α) = log u + X := by
    rw [grafW, ← hX]
    nth_rewrite 1 [← Complex.exp_log hu]
    rw [← Complex.exp_add]
    exact Complex.log_exp (by rw [him]; exact harg.1) (by rw [him]; exact harg.2)
  rw [← hlog, modZL_log _ _ _ hw0]

/-- Graf's addition theorem for modified Bessel functions (the analogue of 10.23.7), `|ve^{±iα}| < |u|`:
`𝒵_ν(w)cos(νχ) = ∑_{k∈ℤ} (−1)^k𝒵_{ν+k}(u)I_k(v)cos(kα)`, and the same with `sin`, with `w`, `χ` the
branches of 10.23.6; the argument condition says that `𝒵_ν(w)` is the principal value. -/
theorem mod_graf (A B ν : ℂ) {u v α : ℂ} (h : GrafCond u v α)
    (harg : arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 ∈ Ioc (-π) π) :
    HasSum (fun k : ℤ => (-1) ^ k * modBesselZ A B (ν + k) u * besselI k v * cos (k * α))
      (modBesselZ A B ν (grafW u v α) * cos (ν * grafChi u v α)) ∧
    HasSum (fun k : ℤ => (-1) ^ k * modBesselZ A B (ν + k) u * besselI k v * sin (k * α))
      (modBesselZ A B ν (grafW u v α) * sin (ν * grafChi u v α)) := by
  have h1 := mod_graf_expL A B ν h
  have h2 := mod_graf_expL A B ν h.neg
  have harg' : arg u + (arg (grafP u v (-α)) + arg (grafQ u v (-α))) / 2 ∈ Ioc (-π) π := by
    rw [show grafP u v (-α) = grafQ u v α by rw [grafP, grafQ, mul_neg],
      show grafQ u v (-α) = grafP u v α by rw [grafP, grafQ, mul_neg, neg_neg],
      add_comm (arg (grafQ u v α))]
    exact harg
  rw [graf_modZL_log h harg] at h1
  rw [graf_modZL_log h.neg harg', (graf_neg u v α).1, (graf_neg u v α).2, mul_neg] at h2
  exact graf_cos_sin h1 h2

/-- The analogue of 10.23.7 for `ℜu > 0`. -/
theorem mod_graf_of_re_pos (A B ν : ℂ) {u v α : ℂ} (h : GrafCond u v α) (hu : 0 < u.re) :
    HasSum (fun k : ℤ => (-1) ^ k * modBesselZ A B (ν + k) u * besselI k v * cos (k * α))
      (modBesselZ A B ν (grafW u v α) * cos (ν * grafChi u v α)) ∧
    HasSum (fun k : ℤ => (-1) ^ k * modBesselZ A B (ν + k) u * besselI k v * sin (k * α))
      (modBesselZ A B ν (grafW u v α) * sin (ν * grafChi u v α)) :=
  mod_graf A B ν h (graf_arg_of_re_pos h hu)

/-- The analogue of 10.23.7 for `𝒵 = I`, `ν = n ∈ ℤ`: no restriction on `u, v, α`, and any `w, χ` satisfying
10.23.6. -/
theorem mod_graf_I (n : ℤ) {u v α w χ : ℂ} (h1 : u - v * cos α = w * cos χ)
    (h2 : v * sin α = w * sin χ) :
    HasSum (fun k : ℤ => (-1) ^ k * besselI (n + k) u * besselI k v * cos (k * α))
      (besselI n w * cos (n * χ)) ∧
    HasSum (fun k : ℤ => (-1) ^ k * besselI (n + k) u * besselI k v * sin (k * α))
      (besselI n w * sin (n * χ)) := by
  have hI : (I = I ∨ I = -I) := Or.inl rfl
  have h := dlmf_10_23_7_J n (u := I * u) (v := I * v) (α := α) (w := I * w) (χ := χ)
    (by linear_combination I * h1) (by linear_combination I * h2)
  have hn : (I : ℂ) ^ n ≠ 0 := zpow_ne_zero _ I_ne_zero
  have key : ∀ (k : ℤ) (x : ℂ), (I ^ n)⁻¹ * (besselJ (n + k) (I * u) * besselJ k (I * v) * x) =
      (-1) ^ k * besselI (n + k) u * besselI k v * x := fun k x => by
    have e := besselJ_int_mul_of hI (n + k) u
    push_cast at e
    rw [e, besselJ_int_mul_of hI, zpow_add₀ I_ne_zero, ← zpow_mul_self_of hI]
    field_simp
  refine ⟨?_, ?_⟩
  · have h3 := h.1.mul_left (I ^ n)⁻¹
    rw [besselJ_int_mul_of hI, mul_assoc, inv_mul_cancel_left₀ hn] at h3
    exact h3.congr_fun fun k => (key k _).symm
  · have h3 := h.2.mul_left (I ^ n)⁻¹
    rw [besselJ_int_mul_of hI, mul_assoc, inv_mul_cancel_left₀ hn] at h3
    exact h3.congr_fun fun k => (key k _).symm

/-! ### Neumann's theorem -/

/-- **DLMF 10.44.3** (Neumann's addition theorem), lower sign, `|v| < |u|`:
`𝒵_ν(u − v) = ∑_{k∈ℤ} (−1)^k𝒵_{ν+k}(u)I_k(v)`; `ph u + ph(1 − v/u) ∈ (−π, π]` says that `𝒵_ν(u − v)` is the
principal value. -/
theorem dlmf_10_44_3_sub (A B ν : ℂ) {u v : ℂ} (h : ‖v‖ < ‖u‖)
    (harg : arg u + arg (1 - v / u) ∈ Ioc (-π) π) :
    HasSum (fun k : ℤ => (-1) ^ k * modBesselZ A B (ν + k) u * besselI k v)
      (modBesselZ A B ν (u - v)) := by
  have hc : GrafCond u v 0 := by simpa [GrafCond] using h
  have hu := hc.ne
  have p1 : grafP u v 0 = 1 - v / u := by simp [grafP]
  have p2 : grafQ u v 0 = 1 - v / u := by simp [grafQ]
  have hne : 1 - v / u ≠ 0 := slitPlane_ne_zero (ball_one_slit (graf_mem h))
  have hw : grafW u v 0 = u - v := by
    rw [grafW, p1, p2, add_self_div_two, Complex.exp_log hne]; field_simp
  have h1 := (mod_graf A B ν hc (by rw [p1, p2, add_self_div_two]; exact harg)).1
  have hχ : grafChi u v 0 = 0 := by rw [grafChi, p1, p2, sub_self, zero_div]
  simpa [hw, hχ] using h1

/-- **DLMF 10.44.3**, upper sign, `|v| < |u|`: `𝒵_ν(u + v) = ∑_{k∈ℤ} 𝒵_{ν+k}(u)I_k(v)`. -/
theorem dlmf_10_44_3_add (A B ν : ℂ) {u v : ℂ} (h : ‖v‖ < ‖u‖)
    (harg : arg u + arg (1 + v / u) ∈ Ioc (-π) π) :
    HasSum (fun k : ℤ => modBesselZ A B (ν + k) u * besselI k v) (modBesselZ A B ν (u + v)) := by
  have h1 := dlmf_10_44_3_sub A B ν (u := u) (v := -v) (by rwa [norm_neg])
    (by rwa [neg_div, sub_neg_eq_add])
  rw [sub_neg_eq_add] at h1
  refine h1.congr_fun fun k => ?_
  rw [besselI_int_neg]
  linear_combination (-(modBesselZ A B (ν + k) u * besselI k v)) * neg_one_zpow_sq k

/-- 10.44.3 for `ℜu > 0`. -/
theorem dlmf_10_44_3_of_re_pos (A B ν : ℂ) {u v : ℂ} (hu : 0 < u.re) (h : ‖v‖ < ‖u‖) :
    HasSum (fun k : ℤ => modBesselZ A B (ν + k) u * besselI k v) (modBesselZ A B ν (u + v)) ∧
    HasSum (fun k : ℤ => (-1) ^ k * modBesselZ A B (ν + k) u * besselI k v)
      (modBesselZ A B ν (u - v)) := by
  refine ⟨dlmf_10_44_3_add A B ν h (neumann_arg_of_re_pos hu h), dlmf_10_44_3_sub A B ν h ?_⟩
  have := neumann_arg_of_re_pos (v := -v) hu (by rwa [norm_neg])
  rwa [neg_div, ← sub_eq_add_neg] at this

/-- **DLMF 10.44.3**, `𝒵 = I`, `ν = n ∈ ℤ`: the restriction `|v| < |u|` is unnecessary. -/
theorem dlmf_10_44_3_I (n : ℤ) (u v : ℂ) :
    HasSum (fun k : ℤ => besselI (n + k) u * besselI k v) (besselI n (u + v)) ∧
    HasSum (fun k : ℤ => (-1) ^ k * besselI (n + k) u * besselI k v) (besselI n (u - v)) := by
  have key : ∀ v : ℂ, HasSum (fun k : ℤ => (-1) ^ k * besselI (n + k) u * besselI k v)
      (besselI n (u - v)) := fun v => by
    simpa using (mod_graf_I n (u := u) (v := v) (α := 0) (w := u - v) (χ := 0) (by simp) (by simp)).1
  refine ⟨?_, key v⟩
  have h1 := key (-v)
  rw [sub_neg_eq_add] at h1
  refine h1.congr_fun fun k => ?_
  rw [besselI_int_neg]
  linear_combination (-(besselI (n + k) u * besselI k v)) * neg_one_zpow_sq k

/-! ### Gegenbauer's theorem -/

theorem besselI_div_cpow (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    besselI (ν + k) z / z ^ ν = (2 ^ ν)⁻¹ * (1 / 2 * z) ^ k * besselE (ν + k) (I * z) := by
  have h2v : (1 / 2 * z) ^ ν = (2 ^ ν)⁻¹ * z ^ ν := by
    rw [show (1 / 2 : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
      ofReal_pos_mul_cpow (by norm_num), ofReal_inv, inv_cpow _ _ (by
        rw [arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne)]
    push_cast; rfl
  have n1 : z ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hz
  rw [besselI_eq_mul_besselE, cpow_add _ _ (mul_ne_zero (by norm_num) hz), cpow_natCast, h2v]
  field_simp

/-- Gegenbauer's addition theorem for modified Bessel functions (the analogue of 10.23.8),
`ν ≠ 0, −1, …`, `|ve^{±iα}| < |u|`:
`𝒵_ν(w)/w^ν = 2^νΓ(ν)∑_{k≥0} (−1)^k(ν+k)(𝒵_{ν+k}(u)/u^ν)(I_{ν+k}(v)/v^ν)C^{(ν)}_k(cos α)`, with `w` from
10.23.6 (the argument condition says that `𝒵_ν(w)`, `w^ν` are principal values). -/
theorem mod_gegenbauer (A B : ℂ) {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {u v α : ℂ} (h : GrafCond u v α)
    (hv : v ≠ 0) (harg : arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 ∈ Ioc (-π) π) :
    HasSum (fun k : ℕ => 2 ^ ν * Gamma ν * ((-1) ^ k * (ν + k) * (modBesselZ A B (ν + k) u / u ^ ν) *
      (besselI (ν + k) v / v ^ ν) * gegC ν k (cos α)))
      (modBesselZ A B ν (grafW u v α) / grafW u v α ^ ν) := by
  have hu := h.ne
  obtain ⟨c, s, A', B', hc, hs, hl, hZ⟩ := exists_modZL_eq_cylL A B ν hu
  have hc0 := ne_zero_of_I hc
  have hE := Complex.exp_ne_zero (ν * s)
  have h1 := (geg_addL A' B' hν (h.mul_of hc)).mul_left ((u ^ ν)⁻¹ * (cexp (ν * s))⁻¹)
  obtain ⟨p1, p2⟩ := graf_mul_of hc0 u v α
  have e0 := hZ 0 (log u + (log (grafP u v α) + log (grafQ u v α)) / 2)
  simp only [Int.cast_zero, add_zero, zpow_zero, mul_one] at e0
  rw [gegLam, p1, p2, hl, add_right_comm, e0, graf_modZL_log h harg] at h1
  have hw : grafW u v α ^ ν = u ^ ν * cexp (ν * ((log (grafP u v α) + log (grafQ u v α)) / 2)) := by
    set X := (log (grafP u v α) + log (grafQ u v α)) / 2 with hX
    have hw0 : grafW u v α ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
    have him : (log u + X).im = arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 := by
      rw [hX, add_im, show (log (grafP u v α) + log (grafQ u v α)) / 2 =
        ((1 / 2 : ℝ) : ℂ) * (log (grafP u v α) + log (grafQ u v α)) by push_cast; ring, im_ofReal_mul,
        add_im, log_im, log_im, log_im]; ring
    have hlog : log (grafW u v α) = log u + X := by
      rw [grafW, ← hX]
      nth_rewrite 1 [← Complex.exp_log hu]
      rw [← Complex.exp_add]
      exact Complex.log_exp (by rw [him]; exact harg.1) (by rw [him]; exact harg.2)
    rw [cpow_def_of_ne_zero hw0, hlog, add_mul, Complex.exp_add, ← cpow_def_of_ne_zero hu, mul_comm X]
  have n2 : (2 : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 two_ne_zero
  have n3 : u ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hu
  convert h1 using 1
  · funext k
    have e1 := hZ k (log u)
    rw [← hl, cylL_log _ _ _ (mul_ne_zero hc0 hu), modZL_log _ _ _ hu] at e1
    push_cast at e1
    have e2 : (1 / 2 * (c * v)) ^ k * c ^ k = (-1) ^ k * (1 / 2 * v) ^ k := by
      rw [← mul_pow, ← mul_pow]; congr 1; linear_combination (1 / 2 * v) * sq_eq_neg_one_of hc
    rw [besselI_div_cpow ν hv, gegT, gegQ, e1, besselE_mul_of hc, zpow_natCast]
    generalize besselE (ν + k) (I * v) = E
    field_simp
    linear_combination (-(Gamma ν * (ν + k) * modBesselZ A B (ν + k) u * E * gegC ν k (cos α))) * e2
  · rw [hw, Complex.exp_neg]
    field_simp

/-- The analogue of 10.23.8 for `ℜu > 0`. -/
theorem mod_gegenbauer_of_re_pos (A B : ℂ) {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {u v α : ℂ}
    (h : GrafCond u v α) (hv : v ≠ 0) (hu : 0 < u.re) :
    HasSum (fun k : ℕ => 2 ^ ν * Gamma ν * ((-1) ^ k * (ν + k) * (modBesselZ A B (ν + k) u / u ^ ν) *
      (besselI (ν + k) v / v ^ ν) * gegC ν k (cos α)))
      (modBesselZ A B ν (grafW u v α) / grafW u v α ^ ν) :=
  mod_gegenbauer A B hν h hv (graf_arg_of_re_pos h hu)

/-- The analogue of 10.23.8 for `𝒵 = I`: no restriction on `u, v ≠ 0` and `α`, and any `w ≠ 0` with
`w² = u² + v² − 2uv cos α`. -/
theorem mod_gegenbauer_I {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {u v w α : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hw2 : w ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * cos α) :
    HasSum (fun k : ℕ => 2 ^ ν * Gamma ν * ((-1) ^ k * (ν + k) * (besselI (ν + k) u / u ^ ν) *
      (besselI (ν + k) v / v ^ ν) * gegC ν k (cos α))) (besselI ν w / w ^ ν) := by
  have h1 := (geg_addE hν (I * u) (I * v) α).mul_left (2 ^ ν)⁻¹
  have n2 : (2 : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 two_ne_zero
  convert h1 using 1
  · funext k
    have e : (1 / 4 * (I * u * (I * v))) ^ k = (-1) ^ k * (1 / 2 * u) ^ k * (1 / 2 * v) ^ k := by
      rw [← mul_pow, ← mul_pow]; congr 1; linear_combination (1 / 4 * u * v) * I_sq
    rw [besselI_div_cpow ν hu, besselI_div_cpow ν hv, gegT, gegQJ, e]
    field_simp
  · have h2 := besselI_div_cpow ν hw 0
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at h2
    rw [h2]
    congr 1
    rw [besselE, pseries]
    refine tsum_congr fun k => ?_
    congr 2
    linear_combination (1 / 4 * I ^ 2) * hw2

end Azurite.DLMF
