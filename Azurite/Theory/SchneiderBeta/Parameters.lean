/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Tactic

@[expose] public section

/-!
# The parameters of the transcendence core

`docs/schneider_beta_plan.md`, part T.  Pure inequalities between natural numbers.  With
`W = s^s`, every quantity of the proof is at most a fixed power of `W` once `s` exceeds all
constants, and the number `m` of grid points per direction is chosen above the sum of the
exponents.

* `exists_root`: `R^κ ≤ s < (R + 1)^κ`.
* `Eb`: the size of a matrix entry; `Eb_le`.
* `sizes_le`: the sizes of the conjugates and of the entire function.
* **`final_lt`**: the inequality that contradicts the extrapolation.
-/

namespace Azurite.SchneiderBeta

theorem exists_root {κ : ℕ} (hκ : 0 < κ) (s : ℕ) : ∃ R : ℕ, R ^ κ ≤ s ∧ s < (R + 1) ^ κ := by
  have h0 : (0 : ℕ) ^ κ ≤ s := by rw [zero_pow hκ.ne']; exact Nat.zero_le s
  refine ⟨Nat.findGreatest (fun R => R ^ κ ≤ s) s, Nat.findGreatest_spec (P := fun R => R ^ κ ≤ s) (Nat.zero_le s) h0, ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : Nat.findGreatest (fun R => R ^ κ ≤ s) s + 1 ≤ s :=
    (Nat.le_self_pow hκ.ne' _).trans hcon
  have := Nat.le_findGreatest (P := fun R => R ^ κ ≤ s) h1 hcon
  omega

theorem sum12_bounds {S a b c d e f g h i j k l : ℕ}
    (hS : S = a + b + c + d + e + f + g + h + i + j + k + l) :
    a ≤ S ∧ b ≤ S ∧ c ≤ S ∧ d ≤ S ∧ e ≤ S ∧ f ≤ S ∧ g ≤ S ∧ h ≤ S ∧ i ≤ S ∧ j ≤ S ∧ k ≤ S
      ∧ l ≤ S := by
  omega

/-- The size of a matrix entry after a word of length at most `L`. -/
def Eb (Kg Bβ Xa e Dg L : ℕ) : ℕ :=
  (Kg * (Dg + e * L + 1)) ^ L * Bβ ^ Dg * Xa ^ (Dg + e * L)

section

variable {s : ℕ}

theorem pow_self_le_W {A : ℕ} (h : A ≤ s) : A ^ s ≤ s ^ s := Nat.pow_le_pow_left h s

theorem le_W (hs : 1 ≤ s) : s ≤ s ^ s := Nat.le_self_pow (by omega) s

theorem one_le_W (hs : 1 ≤ s) : 1 ≤ s ^ s := Nat.one_le_pow _ _ hs

theorem pow_mul_le_W {A k : ℕ} (h : A ^ k ≤ s) {j : ℕ} (hj : j ≤ k * s) (hA : 1 ≤ A) :
    A ^ j ≤ s ^ s :=
  calc A ^ j ≤ A ^ (k * s) := Nat.pow_le_pow_right hA hj
    _ = (A ^ k) ^ s := pow_mul A k s
    _ ≤ s ^ s := Nat.pow_le_pow_left h s

theorem Eb_le {Kg Bβ Xa e Dg L p c₃ c₄ : ℕ} (hs : 1 ≤ s) (hL : L ≤ p * s) (hDg : Dg ≤ c₃ * s)
    (hc₄ : c₄ = c₃ + e * p + 1) (hK : Kg * c₄ ≤ s) (hB : Bβ ^ c₃ ≤ s) (hX : Xa ^ c₄ ≤ s)
    (hB1 : 1 ≤ Bβ) (hX1 : 1 ≤ Xa) : Eb Kg Bβ Xa e Dg L ≤ (s ^ s) ^ (2 * p + 2) := by
  have heL : e * L ≤ e * p * s := by rw [mul_assoc]; exact Nat.mul_le_mul_left e hL
  have h1 : Dg + e * L + 1 ≤ c₄ * s := by
    have : c₄ * s = c₃ * s + e * p * s + s := by rw [hc₄]; ring
    omega
  have h2 : Kg * (Dg + e * L + 1) ≤ s * s :=
    calc Kg * (Dg + e * L + 1) ≤ Kg * (c₄ * s) := Nat.mul_le_mul_left Kg h1
      _ = Kg * c₄ * s := (mul_assoc _ _ _).symm
      _ ≤ s * s := Nat.mul_le_mul_right s hK
  have h3 : (Kg * (Dg + e * L + 1)) ^ L ≤ (s ^ s) ^ (2 * p) :=
    calc (Kg * (Dg + e * L + 1)) ^ L ≤ (s * s) ^ L := Nat.pow_le_pow_left h2 L
      _ = s ^ (2 * L) := by rw [← pow_two, ← pow_mul]
      _ ≤ s ^ (s * (2 * p)) := Nat.pow_le_pow_right hs (by nlinarith)
      _ = (s ^ s) ^ (2 * p) := pow_mul s s (2 * p)
  have h4 : Bβ ^ Dg ≤ s ^ s := pow_mul_le_W hB hDg hB1
  have h5 : Xa ^ (Dg + e * L) ≤ s ^ s := pow_mul_le_W hX (by omega) hX1
  calc Eb Kg Bβ Xa e Dg L ≤ (s ^ s) ^ (2 * p) * s ^ s * s ^ s :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
    _ = (s ^ s) ^ (2 * p + 2) := by ring

end

/-- **The sizes**, as powers of `W = s^s`. -/
theorem sizes_le {p ϱ₁ κ m x n r s R Dg e Kg Bβ Xa cS V cg c₃ c₄ c₅ c₆ ρ : ℕ}
    (hp : 1 ≤ p) (hκ : κ = ϱ₁ * (p + 1))
    (hx : 1 ≤ x) (hr : r = x ^ (p + 1)) (hn : n + 1 = 2 * m ^ p * x ^ p)
    (hDg : Dg = (p + 1) * n) (hrs : r ≤ s) (hRκ : R ^ κ ≤ s)
    (hR1 : 1 ≤ R) (hρ : ρ = (p * m + R + 1) * V)
    (hc₃ : c₃ = 2 * (p + 1) * m ^ p) (hc₄ : c₄ = c₃ + e * p + 1)
    (hc₅ : c₅ = 1 + ((p * m + 2) * V) ^ ϱ₁) (hc₆ : c₆ = c₃ * cg * c₅)
    (hB1 : 1 ≤ Bβ) (hX1 : 1 ≤ Xa)
    (h2 : 2 ≤ s) (h3 : (2 * m ^ p) ^ (p + 1) ≤ s) (h4 : p ≤ s)
    (h5 : Kg * c₄ ≤ s) (h6 : Bβ ^ c₃ ≤ s) (h7 : Xa ^ c₄ ≤ s) (h8 : cS ≤ s) (h9 : 3 ^ c₆ ≤ s) :
    Dg ≤ c₃ * s ∧
    (n + 1) ^ (p + 1) * (cS * (n + 1) ^ (p + 1) * Eb Kg Bβ Xa e Dg (p * r))
      * Eb Kg Bβ Xa e Dg s ≤ (s ^ s) ^ (4 * p + 9) ∧
    (n + 1) ^ (p + 1) * (cS * (n + 1) ^ (p + 1) * Eb Kg Bβ Xa e Dg (p * r))
      * 3 ^ (Dg * cg * (1 + ρ ^ ϱ₁)) ≤ (s ^ s) ^ (2 * p + 8) := by
  have hs1 : 1 ≤ s := by omega
  have hsW := le_W hs1
  -- the degree
  have hxp : x ^ p ≤ r := by rw [hr]; exact Nat.pow_le_pow_right hx (Nat.le_succ p)
  have hDgx : Dg ≤ c₃ * x ^ p := by
    rw [hDg, hc₃]
    have : (p + 1) * n ≤ (p + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
    rw [hn] at this
    calc (p + 1) * n ≤ (p + 1) * (2 * m ^ p * x ^ p) := this
      _ = 2 * (p + 1) * m ^ p * x ^ p := by ring
  have hDgs : Dg ≤ c₃ * s := hDgx.trans (Nat.mul_le_mul_left c₃ (hxp.trans hrs))
  -- the entries
  have hE1 := Eb_le (Kg := Kg) (Bβ := Bβ) (Xa := Xa) (e := e) hs1
    (Nat.mul_le_mul_left p hrs) hDgs hc₄ h5 h6 h7 hB1 hX1
  have hE2 := Eb_le (Kg := Kg) (Bβ := Bβ) (Xa := Xa) (e := e) hs1
    (Nat.le_mul_of_pos_left s hp) hDgs hc₄ h5 h6 h7 hB1 hX1
  -- the number of unknowns
  have hN : (n + 1) ^ (p + 1) ≤ (s ^ s) ^ 2 := by
    have e1 : (n + 1) ^ (p + 1) = (2 * m ^ p) ^ (p + 1) * r ^ p := by
      rw [hn, hr, mul_pow, ← pow_mul, ← pow_mul, mul_comm p (p + 1)]
    rw [e1, pow_two]
    exact Nat.mul_le_mul (h3.trans hsW)
      ((Nat.pow_le_pow_left hrs p).trans (Nat.pow_le_pow_right hs1 h4))
  -- the growth exponent
  have hxR : x ^ p * R ^ ϱ₁ ≤ s := by
    have e1 : (x ^ p * R ^ ϱ₁) ^ (p + 1) = r ^ p * R ^ κ := by
      rw [hr, hκ, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm p (p + 1)]
    have e2 : (x ^ p * R ^ ϱ₁) ^ (p + 1) ≤ s ^ (p + 1) := by
      rw [e1, pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hrs p) hRκ
    exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero p)).mp e2
  have hρR : ρ ≤ (p * m + 2) * V * R := by
    rw [hρ]
    have h0 : p * m ≤ p * m * R := Nat.le_mul_of_pos_right _ hR1
    have : p * m + R + 1 ≤ (p * m + 2) * R := by rw [Nat.add_mul]; omega
    calc (p * m + R + 1) * V ≤ (p * m + 2) * R * V := Nat.mul_le_mul_right V this
      _ = (p * m + 2) * V * R := by ring
  have hρϱ : 1 + ρ ^ ϱ₁ ≤ c₅ * R ^ ϱ₁ := by
    have hRϱ : 1 ≤ R ^ ϱ₁ := Nat.one_le_pow _ _ hR1
    have e1 : ρ ^ ϱ₁ ≤ ((p * m + 2) * V) ^ ϱ₁ * R ^ ϱ₁ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hρR ϱ₁
    rw [hc₅, Nat.add_mul, one_mul]
    omega
  have hexp : Dg * cg * (1 + ρ ^ ϱ₁) ≤ c₆ * s :=
    calc Dg * cg * (1 + ρ ^ ϱ₁) ≤ c₃ * x ^ p * cg * (c₅ * R ^ ϱ₁) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right cg hDgx) hρϱ
      _ = c₆ * (x ^ p * R ^ ϱ₁) := by rw [hc₆]; ring
      _ ≤ c₆ * s := Nat.mul_le_mul_left c₆ hxR
  have h3exp : 3 ^ (Dg * cg * (1 + ρ ^ ϱ₁)) ≤ s ^ s := pow_mul_le_W h9 hexp (by norm_num)
  -- in terms of `W`
  obtain ⟨W, hW⟩ : ∃ W, W = s ^ s := ⟨_, rfl⟩
  obtain ⟨E1, hE1def⟩ : ∃ E1, E1 = Eb Kg Bβ Xa e Dg (p * r) := ⟨_, rfl⟩
  obtain ⟨E2, hE2def⟩ : ∃ E2, E2 = Eb Kg Bβ Xa e Dg s := ⟨_, rfl⟩
  obtain ⟨N1, hN1def⟩ : ∃ N1, N1 = (n + 1) ^ (p + 1) := ⟨_, rfl⟩
  obtain ⟨T3, hT3def⟩ : ∃ T3, T3 = 3 ^ (Dg * cg * (1 + ρ ^ ϱ₁)) := ⟨_, rfl⟩
  rw [← hW, ← hE1def] at hE1
  rw [← hW, ← hE2def] at hE2
  rw [← hW, ← hN1def] at hN
  rw [← hW, ← hT3def] at h3exp
  rw [← hW] at hsW
  rw [← hW, ← hE1def, ← hE2def, ← hN1def, ← hT3def]
  have hHC : cS * N1 * E1 ≤ W ^ (2 * p + 5) :=
    calc cS * N1 * E1 ≤ W * W ^ 2 * W ^ (2 * p + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (h8.trans hsW) hN) hE1
      _ = W ^ (2 * p + 5) := by ring
  refine ⟨hDgs, ?_, ?_⟩
  · calc N1 * (cS * N1 * E1) * E2 ≤ W ^ 2 * W ^ (2 * p + 5) * W ^ (2 * p + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hN hHC) hE2
      _ = W ^ (4 * p + 9) := by ring
  · calc N1 * (cS * N1 * E1) * T3 ≤ W ^ 2 * W ^ (2 * p + 5) * W :=
          Nat.mul_le_mul (Nat.mul_le_mul hN hHC) h3exp
      _ = W ^ (2 * p + 8) := by ring

/-- **The final inequality.** -/
theorem final_lt {p d κ m a_ b s R Dg cmax T₀ c₃ HA MM : ℕ}
    (hκ1 : 1 ≤ κ)
    (hb : b = p * (d * (4 * p + 9) + 2 * p + 11)) (ha : a_ = κ * (b + 1)) (hm : m = 2 * a_)
    (hsR : s < (2 * R) ^ κ) (hDgs : Dg ≤ c₃ * s) (hT1 : 1 ≤ T₀)
    (hHA : HA ≤ (s ^ s) ^ (4 * p + 9)) (hMM : MM ≤ (s ^ s) ^ (2 * p + 8))
    (h1 : p * cmax ≤ s) (h2 : 2 ≤ s) (h10 : T₀ ^ (c₃ * p) ≤ s)
    (h11 : (6 * m) ^ (2 * κ) ≤ s) :
    ((p * cmax) ^ s * HA ^ d * T₀ ^ Dg * (2 * s) ^ s * MM) ^ p * (3 * m) ^ (m * s)
      < R ^ (m * s) := by
  have hs1 : 1 ≤ s := by omega
  have hq1 : (p * cmax) ^ s ≤ s ^ s := pow_self_le_W h1
  have hq2 : (2 * s) ^ s ≤ (s ^ s) ^ 2 := by
    have : 2 * s ≤ s * s := Nat.mul_le_mul_right s h2
    calc (2 * s) ^ s ≤ (s * s) ^ s := Nat.pow_le_pow_left this s
      _ = (s ^ s) ^ 2 := by ring
  have hq3 : (T₀ ^ Dg) ^ p ≤ s ^ s := by
    rw [← pow_mul]
    refine pow_mul_le_W h10 ?_ hT1
    calc Dg * p ≤ c₃ * s * p := Nat.mul_le_mul_right p hDgs
      _ = c₃ * p * s := by ring
  obtain ⟨W, hW⟩ : ∃ W, W = s ^ s := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q1 = (p * cmax) ^ s := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2, Q2 = (2 * s) ^ s := ⟨_, rfl⟩
  obtain ⟨Q3, hQ3⟩ : ∃ Q3, Q3 = T₀ ^ Dg := ⟨_, rfl⟩
  rw [← hW] at hHA hMM
  rw [← hW, ← hQ1] at hq1
  rw [← hW, ← hQ2] at hq2
  rw [← hW, ← hQ3] at hq3
  rw [← hQ1, ← hQ2, ← hQ3]
  have hY : (Q1 * HA ^ d * Q3 * Q2 * MM) ^ p ≤ W ^ (b + 1) := by
    have e1 : (Q1 * HA ^ d * Q3 * Q2 * MM) ^ p = (Q1 * HA ^ d * Q2 * MM) ^ p * Q3 ^ p := by ring
    have e2 : Q1 * HA ^ d * Q2 * MM ≤ W ^ (d * (4 * p + 9) + 2 * p + 11) :=
      calc Q1 * HA ^ d * Q2 * MM ≤ W * (W ^ (4 * p + 9)) ^ d * W ^ 2 * W ^ (2 * p + 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1
              (Nat.pow_le_pow_left hHA d)) hq2) hMM
        _ = W ^ (d * (4 * p + 9) + 2 * p + 11) := by ring
    rw [e1]
    calc (Q1 * HA ^ d * Q2 * MM) ^ p * Q3 ^ p
        ≤ (W ^ (d * (4 * p + 9) + 2 * p + 11)) ^ p * W :=
          Nat.mul_le_mul (Nat.pow_le_pow_left e2 p) hq3
      _ = W ^ (b + 1) := by rw [hb]; ring
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = (Q1 * HA ^ d * Q3 * Q2 * MM) ^ p := ⟨_, rfl⟩
  rw [← hYdef] at hY ⊢
  have hYκ : Y ^ κ ≤ s ^ (a_ * s) :=
    calc Y ^ κ ≤ (W ^ (b + 1)) ^ κ := Nat.pow_le_pow_left hY κ
      _ = s ^ (a_ * s) := by
          rw [hW, ha, ← pow_mul, ← pow_mul]
          congr 1
          ring
  have h6m : ((6 * m) ^ κ) ^ (m * s) ≤ s ^ (a_ * s) :=
    calc ((6 * m) ^ κ) ^ (m * s) = ((6 * m) ^ (2 * κ)) ^ (a_ * s) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          rw [hm]
          ring
      _ ≤ s ^ (a_ * s) := Nat.pow_le_pow_left h11 _
  have ha1 : 1 ≤ a_ := by rw [ha]; exact Nat.mul_pos hκ1 (Nat.succ_pos b)
  have hms : m * s ≠ 0 := by
    have : 1 ≤ m * s := Nat.mul_pos (by omega) hs1
    omega
  have hlt : s ^ (m * s) < ((2 * R) ^ κ) ^ (m * s) := Nat.pow_lt_pow_left hsR hms
  have hsplit : s ^ (m * s) = s ^ (a_ * s) * s ^ (a_ * s) := by
    rw [← pow_add]
    congr 1
    rw [hm]
    ring
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (3 * m) ^ (m * s) := ⟨_, rfl⟩
  have h6eq : ((6 * m) ^ κ) ^ (m * s) = Z ^ κ * 2 ^ (κ * (m * s)) := by
    rw [hZ, show 6 * m = 2 * (3 * m) by ring, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      ← pow_mul, mul_comm (m * s) κ, mul_comm]
  have hRe : ((2 * R) ^ κ) ^ (m * s) = (R ^ (m * s)) ^ κ * 2 ^ (κ * (m * s)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m * s) κ, mul_comm]
  rw [← hZ]
  have hkey : (Y * Z) ^ κ * 2 ^ (κ * (m * s)) < (R ^ (m * s)) ^ κ * 2 ^ (κ * (m * s)) :=
    calc (Y * Z) ^ κ * 2 ^ (κ * (m * s)) = Y ^ κ * ((6 * m) ^ κ) ^ (m * s) := by
          rw [h6eq, mul_pow, mul_assoc]
      _ ≤ s ^ (a_ * s) * s ^ (a_ * s) := Nat.mul_le_mul hYκ h6m
      _ = s ^ (m * s) := hsplit.symm
      _ < ((2 * R) ^ κ) ^ (m * s) := hlt
      _ = (R ^ (m * s)) ^ κ * 2 ^ (κ * (m * s)) := hRe
  have hpow := Nat.lt_of_mul_lt_mul_right hkey
  exact lt_of_pow_lt_pow_left₀ κ (Nat.zero_le _) hpow

end Azurite.SchneiderBeta
