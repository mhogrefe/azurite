/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schneider.Start
public import Azurite.Theory.Schneider.Parameters

@[expose] public section

/-!
# The stage induction

`SData.Consts`: one exponent `l` with `2^l` above all the constants of the data (`exists_consts`).

`SData.stage`: for `q = 2^(g+1)`, `g = 4l + 40`, a stage `e ≥ 2g`, coefficients bounded as in
Siegel's lemma: if the Gaussian integer values `gval s` vanish for `s < 2^e`, they vanish for
`s < 2^(e+1)` — by `cauchy_PhiS` with `J = 4(l + e + 2)`, `K = N₀(J + 1) + J`, the bounds of
`Parameters.lean`, and `1 ≤ ‖gval‖` for a nonzero Gaussian integer.

`SData.gval_eq_zero`: hence all values vanish, for the coefficients of `exists_coeffs`.
-/

namespace Azurite.Schneider

open Azurite.Chudnovsky

theorem four_mul_add_one_le (m : ℕ) (hm : 3 ≤ m) : 4 * m + 1 ≤ 2 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

theorem exists_two_pow_ge (x : ℝ) : ∃ n : ℕ, x ≤ 2 ^ n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x (one_lt_two (α := ℝ))
  exact ⟨n, hn.le⟩

namespace SData

variable (D : SData)

/-- One exponent above all the constants. -/
structure Consts (C₁ : ℝ) (N₀ l : ℕ) : Prop where
  hC₁ : ∀ z, FarD (rectTau D.ht) (min 1 D.t / 8) z → ‖(rect D.ht).weierstrassP z‖ ≤ C₁
  hN₀ : 2 / min 1 D.t ≤ N₀
  hl : 1 ≤ l
  h1 : 8 / (min 1 D.t * D.a) ≤ 2 ^ l
  h2 : 4 / min 1 D.t * (2 * (1 + D.t) * (N₀ + 1)) ≤ 2 ^ l
  h3 : 2 * (N₀ + 1) ≤ 2 ^ l
  h4 : max 1 (C₁ / D.a ^ 2) ≤ 2 ^ l
  h5 : Real.exp (2 * Real.pi * D.t * (N₀ + 1)) ≤ 2 ^ l
  h6 : sK D.B D.c ≤ 2 ^ l
  h7 : max |(D.A : ℝ)| 1 ≤ 2 ^ l

theorem exists_consts : ∃ (C₁ : ℝ) (N₀ l : ℕ), D.Consts C₁ N₀ l := by
  have hμ0 : 0 < min 1 D.t := lt_min one_pos D.ht
  obtain ⟨C₁, -, hC₁⟩ := exists_weierstrassP_bound_rect D.ht (δ := min 1 D.t / 8) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / min 1 D.t)
  obtain ⟨n1, h1⟩ := exists_two_pow_ge (8 / (min 1 D.t * D.a))
  obtain ⟨n2, h2⟩ := exists_two_pow_ge (4 / min 1 D.t * (2 * (1 + D.t) * (N₀ + 1)))
  obtain ⟨n3, h3⟩ := exists_two_pow_ge ((2 * (N₀ + 1) : ℕ) : ℝ)
  obtain ⟨n4, h4⟩ := exists_two_pow_ge (max 1 (C₁ / D.a ^ 2))
  obtain ⟨n5, h5⟩ := exists_two_pow_ge (Real.exp (2 * Real.pi * D.t * (N₀ + 1)))
  obtain ⟨n6, h6⟩ := exists_two_pow_ge (sK D.B D.c)
  obtain ⟨n7, h7⟩ := exists_two_pow_ge (max |(D.A : ℝ)| 1)
  set l := 1 + n1 + n2 + n3 + n4 + n5 + n6 + n7 with hl
  have hmono : ∀ {x : ℝ} {n : ℕ}, x ≤ 2 ^ n → n ≤ l → x ≤ 2 ^ l := fun hx hn =>
    hx.trans (pow_le_pow_right₀ one_le_two hn)
  refine ⟨C₁, N₀, l, hC₁, hN₀, by omega, hmono h1 (by omega), hmono h2 (by omega), ?_,
    hmono h4 (by omega), hmono h5 (by omega), hmono h6 (by omega), hmono h7 (by omega)⟩
  have := hmono h3 (by omega : n3 ≤ l)
  exact_mod_cast this

variable {D}

/-- **A stage of the induction.** -/
theorem stage {C₁ : ℝ} {N₀ l : ℕ} (hC : D.Consts C₁ N₀ l) {g e : ℕ} (hg : g = 4 * l + 40)
    (he : 2 * g ≤ e) (cf : ℕ → ℕ → ℤ)
    (hcf : ∀ i j, |(cf i j : ℝ)|
      ≤ ((2 * 2 ^ g) * (2 * 2 ^ g) : ℕ) * D.entryBound (2 * 2 ^ g) (2 ^ g * 2 ^ g))
    (hvan : ∀ s < 2 ^ e, D.gval (2 * 2 ^ g) cf s = 0) {n : ℕ} (hn : n < 2 ^ (e + 1)) :
    D.gval (2 * 2 ^ g) cf n = 0 := by
  by_contra hne
  set q := 2 * 2 ^ g with hq
  set T := 2 ^ g * 2 ^ g with hT
  set m := l + e + 2 with hm
  set J := 4 * m with hJ
  set K := N₀ * (J + 1) + J with hK
  set μ := min 1 D.t with hμ
  have hμ0 : 0 < μ := lt_min one_pos D.ht
  have ha := D.ha
  have hl := hC.hl
  have hg2 : 2 ≤ g := by omega
  have hm3 : 3 ≤ m := by omega
  have hqpow : q = 2 ^ (g + 1) := by rw [hq, pow_succ]; ring
  have hTpow : T = 2 ^ (2 * g) := by rw [hT, two_mul, pow_add]
  set Hb : ℝ := ((q * q : ℕ) : ℝ) * D.entryBound q T with hHb
  have hH : ∀ i j, ‖((cf i j : ℤ) : ℂ)‖ ≤ Hb := fun i j => by
    rw [Complex.norm_intCast]
    exact hcf i j
  have hNμ : 2 ≤ μ * N₀ := by
    have := hC.hN₀
    rw [div_le_iff₀ hμ0] at this
    linarith
  have hKcast : (K : ℝ) = N₀ * ((J : ℝ) + 1) + J := by rw [hK]; push_cast; ring
  have hKJ : 2 * ((J : ℝ) + 1) ≤ μ * (K - J) := by
    rw [hKcast]
    have : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
    nlinarith
  have hZ : ∀ k : ℤ, |k| ≤ J → ∀ ν < 2 ^ e,
      iteratedDeriv ν (PhiS (rect D.ht) D.a q (fun i j => (cf i j : ℂ))) (1 / 2 + k) = 0 := by
    intro k _ ν hν
    rw [D.iteratedDeriv_PhiS, hvan ν hν, map_zero, mul_zero]
  have hcauchy := cauchy_PhiS D.ht hC.hC₁ q (fun i j => (cf i j : ℂ)) hH J K (2 ^ e) hKJ hZ n
  have hd0 := D.iteratedDeriv_PhiS q cf n 0
  rw [Int.cast_zero, add_zero] at hd0
  rw [hd0, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, ← hμ]
    at hcauchy
  have hg1 : 1 ≤ ‖GaussianInt.toComplex (D.gval q cf n)‖ := one_le_norm_toComplex hne
  -- the individual bounds
  set c1 : ℝ := 8 / (μ * D.a) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  have hpow8 : (8 / μ) ^ n = c1 ^ n * D.a ^ n := by
    rw [← mul_pow, hc1]
    congr 1
    field_simp
  have b1 : ((n.factorial : ℕ) : ℝ) ≤ 2 ^ ((e + 1) * 2 ^ (e + 1)) := by
    have h1 : n.factorial ≤ 2 ^ ((e + 1) * 2 ^ (e + 1)) :=
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ (e + 1)) ^ n := Nat.pow_le_pow_left hn.le n
        _ ≤ (2 ^ (e + 1)) ^ 2 ^ (e + 1) := Nat.pow_le_pow_right (Nat.two_pow_pos _) hn.le
        _ = 2 ^ ((e + 1) * 2 ^ (e + 1)) := by rw [← pow_mul]
    exact_mod_cast h1
  have b2 : c1 ^ n ≤ 2 ^ (l * 2 ^ (e + 1)) :=
    calc c1 ^ n ≤ ((2 : ℝ) ^ l) ^ n := pow_le_pow_left₀ hc10 hC.h1 n
      _ ≤ ((2 : ℝ) ^ l) ^ 2 ^ (e + 1) := pow_le_pow_right₀ (one_le_pow₀ one_le_two) hn.le
      _ = 2 ^ (l * 2 ^ (e + 1)) := by rw [← pow_mul]
  have hJ1 : (J : ℝ) + 1 ≤ 2 ^ (m + 1) := by
    have := four_mul_add_one_le m hm3
    rw [hJ]
    exact_mod_cast this
  have hK1 : (K : ℝ) + 1 = (N₀ + 1) * ((J : ℝ) + 1) := by rw [hKcast]; ring
  have hX : 4 / μ * (2 * (1 + D.t) * (K + 1)) ≤ 2 ^ (2 * m) := by
    rw [hK1]
    calc 4 / μ * (2 * (1 + D.t) * ((N₀ + 1) * ((J : ℝ) + 1)))
        = (4 / μ * (2 * (1 + D.t) * (N₀ + 1))) * ((J : ℝ) + 1) := by ring
      _ ≤ 2 ^ l * 2 ^ (m + 1) := mul_le_mul hC.h2 hJ1 (by positivity) (by positivity)
      _ = 2 ^ (l + (m + 1)) := (pow_add (2 : ℝ) l (m + 1)).symm
      _ ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
  have hE : (2 * K + 1) ^ 2 * (2 * q) ≤ 2 ^ (2 * l) * (4 * m + 1) ^ 2 * (2 * q) := by
    refine Nat.mul_le_mul_right _ ?_
    have h1 : 2 * K + 1 ≤ 2 ^ l * (4 * m + 1) := by
      calc 2 * K + 1 ≤ 2 * (N₀ + 1) * (J + 1) := by rw [hK]; ring_nf; omega
        _ ≤ 2 ^ l * (4 * m + 1) := Nat.mul_le_mul hC.h3 (by rw [hJ])
    calc (2 * K + 1) ^ 2 ≤ (2 ^ l * (4 * m + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (2 * l) * (4 * m + 1) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm l 2]
  have hX0 : 0 ≤ 4 / μ * (2 * (1 + D.t) * (K + 1)) := by
    have := D.ht
    positivity
  have b3 : (4 / μ * (2 * (1 + D.t) * (K + 1))) ^ ((2 * K + 1) ^ 2 * (2 * q))
      ≤ 2 ^ (2 * m * (2 ^ (2 * l) * (4 * m + 1) ^ 2 * (2 * q))) :=
    calc (4 / μ * (2 * (1 + D.t) * (K + 1))) ^ ((2 * K + 1) ^ 2 * (2 * q))
        ≤ ((2 : ℝ) ^ (2 * m)) ^ ((2 * K + 1) ^ 2 * (2 * q)) := pow_le_pow_left₀ hX0 hX _
      _ ≤ ((2 : ℝ) ^ (2 * m)) ^ (2 ^ (2 * l) * (4 * m + 1) ^ 2 * (2 * q)) :=
          pow_le_pow_right₀ (one_le_pow₀ one_le_two) hE
      _ = _ := by rw [← pow_mul]
  have b4 : (q : ℝ) ^ 2 ≤ 2 ^ (2 * g + 2) := by
    rw [hqpow]
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hqT : 2 * q + T ≤ 2 ^ (2 * g + 1) := by
    have h1 : 2 * q ≤ T := by
      rw [hqpow, hTpow, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ, ← hTpow]
    omega
  have hK6 : 6 ≤ sK D.B D.c := by
    unfold sK
    linarith [abs_nonneg (D.B : ℝ), abs_nonneg (D.c : ℝ)]
  have b5 : Hb ≤ 2 ^ ((2 * g + 2) + (l + 2 * g + 1) * 2 ^ (2 * g) + l * 2 ^ (2 * g + 1)) := by
    rw [hHb, entryBound]
    have hqq : ((q * q : ℕ) : ℝ) ≤ 2 ^ (2 * g + 2) := by
      have : q * q = 2 ^ (2 * g + 2) := by rw [hqpow, ← pow_add]; congr 1; ring
      rw [this]
      push_cast
      exact le_rfl
    have hcast : ((2 * q + T : ℕ) : ℝ) ≤ 2 ^ (2 * g + 1) := by exact_mod_cast hqT
    have h1 : (sK D.B D.c * (2 * q + T : ℕ)) ^ T ≤ 2 ^ ((l + 2 * g + 1) * 2 ^ (2 * g)) :=
      calc (sK D.B D.c * (2 * q + T : ℕ)) ^ T ≤ ((2 : ℝ) ^ l * 2 ^ (2 * g + 1)) ^ T :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul hC.h6 hcast (by positivity) (by positivity)) T
        _ = 2 ^ ((l + 2 * g + 1) * 2 ^ (2 * g)) := by
            rw [← pow_add, ← pow_mul, hTpow]
            congr 1
    have h2 : (max |(D.A : ℝ)| 1) ^ (2 * q + T) ≤ 2 ^ (l * 2 ^ (2 * g + 1)) :=
      calc (max |(D.A : ℝ)| 1) ^ (2 * q + T) ≤ ((2 : ℝ) ^ l) ^ (2 * q + T) :=
            pow_le_pow_left₀ (by positivity) hC.h7 _
        _ ≤ ((2 : ℝ) ^ l) ^ 2 ^ (2 * g + 1) := pow_le_pow_right₀ (one_le_pow₀ one_le_two) hqT
        _ = _ := by rw [← pow_mul]
    have h3 : (0 : ℝ) ≤ (sK D.B D.c * (2 * q + T : ℕ)) ^ T := by positivity
    have h4 : (0 : ℝ) ≤ (max |(D.A : ℝ)| 1) ^ (2 * q + T) := by positivity
    calc ((q * q : ℕ) : ℝ) * ((sK D.B D.c * (2 * q + T : ℕ)) ^ T
          * (max |(D.A : ℝ)| 1) ^ (2 * q + T))
        ≤ 2 ^ (2 * g + 2) * (2 ^ ((l + 2 * g + 1) * 2 ^ (2 * g)) * 2 ^ (l * 2 ^ (2 * g + 1))) :=
          mul_le_mul hqq (mul_le_mul h1 h2 h4 (by positivity)) (mul_nonneg h3 h4) (by positivity)
      _ = _ := by
          rw [pow_add (2 : ℝ) ((2 * g + 2) + (l + 2 * g + 1) * 2 ^ (2 * g)) _,
            pow_add (2 : ℝ) (2 * g + 2) _, mul_assoc]
  have hY0 : 0 ≤ max 1 (C₁ / D.a ^ 2) := le_trans zero_le_one (le_max_left _ _)
  have b6 : (max 1 (C₁ / D.a ^ 2)) ^ q ≤ 2 ^ (l * q) :=
    calc (max 1 (C₁ / D.a ^ 2)) ^ q ≤ ((2 : ℝ) ^ l) ^ q := pow_le_pow_left₀ hY0 hC.h4 q
      _ = _ := by rw [← pow_mul]
  have hW : Real.exp (2 * Real.pi * D.t * (K + 1)) ≤ 2 ^ (l * (4 * m + 1)) := by
    have e1 : 2 * Real.pi * D.t * ((K : ℝ) + 1)
        = ((J + 1 : ℕ) : ℝ) * (2 * Real.pi * D.t * (N₀ + 1)) := by
      rw [hK1]; push_cast; ring
    rw [e1, Real.exp_natCast_mul]
    calc Real.exp (2 * Real.pi * D.t * (N₀ + 1)) ^ (J + 1) ≤ ((2 : ℝ) ^ l) ^ (J + 1) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hC.h5 _
      _ = 2 ^ (l * (4 * m + 1)) := by rw [← pow_mul, hJ]
  have b7 : (Real.exp (2 * Real.pi * D.t * (K + 1))) ^ q ≤ 2 ^ (l * (4 * m + 1) * q) :=
    calc (Real.exp (2 * Real.pi * D.t * (K + 1))) ^ q ≤ ((2 : ℝ) ^ (l * (4 * m + 1))) ^ q :=
          pow_le_pow_left₀ (Real.exp_pos _).le hW q
      _ = _ := by rw [← pow_mul]
  -- the exponents
  have hstar : 2 ^ (2 * l + 2) * 36 * m ^ 2 * 2 ^ g ≤ 2 ^ e := by
    have := star_holds l e (by omega)
    rw [hm, hg]
    exact this
  have hexpo := expo_lt hqpow hm hg2 he hstar
  have hZeq : 2 ^ e * (2 * J + 1) = 2 ^ e * (8 * m + 1) := by rw [hJ]; ring
  have hHb0 : 0 ≤ Hb := (norm_nonneg _).trans (hH 0 0)
  have hpure := pure_ineq (Z := 2 ^ e * (2 * J + 1)) b1 b2 b3 b4 b5 b6 b7 (by positivity)
    (pow_nonneg hX0 _) (by positivity) hHb0 (pow_nonneg hY0 _) (by positivity)
    (by rw [hZeq]; exact hexpo)
  -- conclusion
  have han : 0 < D.a ^ n := by positivity
  have hlow : D.a ^ n ≤ D.a ^ n * ‖GaussianInt.toComplex (D.gval q cf n)‖ :=
    le_mul_of_one_le_right han.le hg1
  have hup := hlow.trans hcauchy
  rw [hpow8] at hup
  have : D.a ^ n * ((n.factorial : ℝ) * c1 ^ n * ((1 / 2) ^ (2 ^ e * (2 * J + 1))
      * ((4 / μ * (2 * (1 + D.t) * (K + 1))) ^ ((2 * K + 1) ^ 2 * (2 * q))
        * (q ^ 2 * (Hb * (max 1 (C₁ / D.a ^ 2)) ^ q
          * (Real.exp (2 * Real.pi * D.t * (K + 1))) ^ q))))) < D.a ^ n * 1 :=
    mul_lt_mul_of_pos_left hpure han
  nlinarith

/-- **All values vanish.** -/
theorem gval_eq_zero {C₁ : ℝ} {N₀ l : ℕ} (hC : D.Consts C₁ N₀ l) {g : ℕ} (hg : g = 4 * l + 40)
    (cf : ℕ → ℕ → ℤ)
    (hcf : ∀ i j, |(cf i j : ℝ)|
      ≤ ((2 * 2 ^ g) * (2 * 2 ^ g) : ℕ) * D.entryBound (2 * 2 ^ g) (2 ^ g * 2 ^ g))
    (hvan : ∀ s < 2 ^ g * 2 ^ g, D.gval (2 * 2 ^ g) cf s = 0) (s : ℕ) :
    D.gval (2 * 2 ^ g) cf s = 0 := by
  have hall : ∀ e, 2 * g ≤ e → ∀ s < 2 ^ e, D.gval (2 * 2 ^ g) cf s = 0 := by
    intro e he
    induction e, he using Nat.le_induction with
    | base =>
      intro s hs
      refine hvan s ?_
      rwa [two_mul, pow_add] at hs
    | succ e he ih =>
      intro s hs
      exact stage hC hg he cf hcf ih hs
  exact hall (max (2 * g) s) (le_max_left _ _) s
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))

end SData

end Azurite.Schneider
