/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter3.Section5GaussLaguerreTables
public import Azurite.Texts.DLMF.Chapter3.Section5RombergExample

@[expose] public section

/-!
# DLMF §3.5(iii), Example: the 20-point Gauss–Laguerre formula

"(With the 20-point Gauss–Laguerre formula (§3.5(v)) the same precision can be achieved with 15 function evaluations.)" The 15 smallest of the
20 nodes are those `< 30`; the terms of the Gauss–Laguerre sum for `∫₀^∞e^{−t}J₀(t)dt` at these nodes add up to `1/√2` with an error
`≈ −1.0 × 10^{−14}` (`dlmf_3_5_iii_example_laguerre`).

The nodes and weights are those of Table 3.5.9 (`dlmf_table_3_5_9`), `J₀` is evaluated by `abs_besselJ0_sub_hor_le` and `|J₀′| ≤ 1`.
-/

open Finset MeasureTheory

namespace Azurite.DLMF

/-- `|J₀′(t)| ≤ 1`, from `J₀² + J₀′² ≤ 1`. -/
theorem abs_deriv_besselJ0_le_one {t : ℝ} (ht : 0 ≤ t) : |BZ.besselJNat' 0 t| ≤ 1 := by
  set E : ℝ → ℝ := fun x => besselJ0 x ^ 2 + BZ.besselJNat' 0 x ^ 2
  have hE : ∀ x, HasDerivAt E (2 * besselJ0 x * BZ.besselJNat' 0 x + 2 * BZ.besselJNat' 0 x * BZ.besselJNat'' 0 x) x := fun x => by
    have h1 := (hasDerivAt_besselJ0 x).pow 2
    have h2 := (BZ.hasDerivAt_besselJNat' 0 x).pow 2
    convert h1.add h2 using 1
    push_cast; ring
  have hanti : AntitoneOn E (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ => (hE x).continuousAt.continuousWithinAt)
      (fun x _ => (hE x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    rw [(hE x).deriv]
    have h1 : x * (x * BZ.besselJNat'' 0 x + BZ.besselJNat' 0 x + x * besselJ0 x) = 0 := by linear_combination besselJ0_ode x
    have h1' := (mul_eq_zero.mp h1).resolve_left hx.ne'
    have h2 : BZ.besselJNat'' 0 x = -(BZ.besselJNat' 0 x / x) - besselJ0 x := by field_simp; linear_combination h1'
    have : 0 ≤ BZ.besselJNat' 0 x ^ 2 / x := by positivity
    have e : 2 * besselJ0 x * BZ.besselJNat' 0 x + 2 * BZ.besselJNat' 0 x * (-(BZ.besselJNat' 0 x / x) - besselJ0 x) =
        -(2 * (BZ.besselJNat' 0 x ^ 2 / x)) := by ring
    rw [h2, e]; linarith
  have h0 : E 0 = 1 := by simp [E, besselJ0_zero, besselJNat'_zero_zero]
  have hle := hanti Set.self_mem_Ici ht ht
  rw [h0] at hle
  refine (sq_le_one_iff_abs_le_one _).mp ?_
  have := sq_nonneg (besselJ0 t)
  simp only [E] at hle; linarith

theorem abs_besselJ0_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |besselJ0 s - besselJ0 t| ≤ |s - t| := by
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := besselJ0) (f' := BZ.besselJNat' 0) (C := 1)
    (fun x _ => (hasDerivAt_besselJ0 x).hasDerivWithinAt) (fun x hx => abs_deriv_besselJ0_le_one hx) ht hs
  rwa [one_mul] at this

/-- Table 3.5.9. -/
def lag20 : List (ℕ × ℕ × ℕ × ℕ) := [
  (705398896919887533667, 22, 168746801851113862149, 21),
  (372126818001611443794, 21, 291254362006068281717, 21),
  (916582102483273564668, 21, 266686102867001288550, 21),
  (170730653102834388069, 20, 166002453269506840031, 21),
  (274919925530943212965, 20, 748260646687923705401, 22),
  (404892531385088692237, 20, 249644173092832210728, 22),
  (561517497086161651410, 20, 620255084457223684745, 23),
  (745901745367106330977, 20, 114496238647690824204, 23),
  (959439286958109677247, 20, 155741773027811974780, 24),
  (120388025469643163096, 19, 154014408652249156894, 25),
  (148142934426307399785, 19, 108648636651798235148, 26),
  (179488955205193760174, 19, 533012090955671475093, 28),
  (214787882402850109757, 19, 175798117905058200358, 29),
  (254517027931869055035, 19, 372550240251232087263, 31),
  (299325546317006120067, 19, 476752925157819052449, 33),
  (350134342404790000063, 19, 337284424336243841237, 35),
  (408330570567285710620, 19, 115501433950039883096, 37),
  (476199940473465021399, 19, 153952214058234355346, 40),
  (558107957500638988908, 19, 528644272556915782880, 44),
  (665244165256157538186, 19, 165645661249902329591, 48)]

/-- The value of `J₀` at the printed node `X/10^{sx}`. -/
def lagJ (p : ℕ × ℕ × ℕ × ℕ) : ℚ :=
  ((hor (p.1 ^ 2) (4 * 10 ^ (2 * p.2.1)) 64 (1, 1)).1 : ℚ) / (hor (p.1 ^ 2) (4 * 10 ^ (2 * p.2.1)) 64 (1, 1)).2

/-- The term of the sum at a printed row. -/
def lagTerm (p : ℕ × ℕ × ℕ × ℕ) : ℚ := p.2.2.1 / 10 ^ p.2.2.2 * lagJ p

theorem abs_lagTerm_sub_le {p : ℕ × ℕ × ℕ × ℕ} {x w : ℝ} (hx0 : 0 ≤ x) (hx : |x - p.1 / 10 ^ p.2.1| ≤ 1 / 10 ^ 18)
    (hw : |w - p.2.2.1 / 10 ^ p.2.2.2| ≤ 1 / 10 ^ 18) (h30 : (p.1 : ℝ) / 10 ^ p.2.1 ≤ 30) (hw1 : (p.2.2.1 : ℝ) / 10 ^ p.2.2.2 ≤ 1) :
    |w * besselJ0 x - ((lagTerm p : ℚ) : ℝ)| ≤ 3 / 10 ^ 18 := by
  set X := (p.1 : ℝ) / 10 ^ p.2.1 with hX
  set W := (p.2.2.1 : ℝ) / 10 ^ p.2.2.2
  have hX0 : 0 ≤ X := by positivity
  have hW0 : 0 ≤ W := by positivity
  have h1 := abs_besselJ0_sub_hor_le (t := X) (a := p.1 ^ 2) (D := 4 * 10 ^ (2 * p.2.1)) (by positivity) (by
    rw [hX, mul_comm 2 p.2.1]; push_cast; rw [pow_mul]; field_simp; ring) (by
      calc (X / 2) ^ 2 ≤ (30 / 2) ^ 2 := by gcongr
        _ = 225 := by norm_num)
  have eJ : ((lagJ p : ℚ) : ℝ) = ((hor (p.1 ^ 2) (4 * 10 ^ (2 * p.2.1)) 64 (1, 1)).1 : ℝ) / (hor (p.1 ^ 2) (4 * 10 ^ (2 * p.2.1)) 64 (1, 1)).2 := by
    rw [lagJ]; push_cast; rfl
  rw [← eJ] at h1
  have h2 := (abs_besselJ0_sub_le hx0 hX0).trans hx
  have h3 := abs_besselJ0_le_one hx0
  have e : w * besselJ0 x - ((lagTerm p : ℚ) : ℝ) = (w - W) * besselJ0 x + W * ((besselJ0 x - besselJ0 X) + (besselJ0 X - (lagJ p : ℚ))) := by
    have : ((lagTerm p : ℚ) : ℝ) = W * (lagJ p : ℚ) := by rw [lagTerm]; push_cast; rfl
    rw [this]; ring
  rw [e]
  have i1 : |(w - W) * besselJ0 x| ≤ 1 / 10 ^ 18 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h3).trans hw
  have i2 : |W * ((besselJ0 x - besselJ0 X) + (besselJ0 X - (lagJ p : ℚ)))| ≤ 1 / 10 ^ 18 + 1 / 10 ^ 28 := by
    rw [abs_mul, abs_of_nonneg hW0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans ((abs_add_le _ _).trans (add_le_add h2 h1))
  refine (abs_add_le _ _).trans ((add_le_add i1 i2).trans ?_)
  norm_num

theorem lagTerm_check : 100 / 10 ^ 16 ≤ 707106781186547524 / 10 ^ 18 - ((lag20.take 15).map lagTerm).sum ∧
    707106781186547524 / 10 ^ 18 - ((lag20.take 15).map lagTerm).sum ≤ 1012 / 10 ^ 17 := by
  decide +kernel

/-- Simple facts about the printed table: digits, gaps, and which nodes are `< 30`. -/
theorem lag20_check : lag20.Nodup ∧ lag20.length = 20 ∧
    (∀ p ∈ lag20, 19 ≤ p.2.1 ∧ 19 ≤ p.2.2.2 ∧ p.2.2.1 ≤ 10 ^ p.2.2.2) ∧
    (∀ p ∈ lag20, ∀ q ∈ lag20, p ≠ q → 1 / 100 ≤ |(p.1 : ℚ) / 10 ^ p.2.1 - q.1 / 10 ^ q.2.1|) ∧
    (∀ p ∈ lag20.take 15, (p.1 : ℚ) / 10 ^ p.2.1 ≤ 2994 / 100) ∧ (∀ p ∈ lag20.drop 15, 35 ≤ (p.1 : ℚ) / 10 ^ p.2.1) ∧
    ∀ p ∈ lag20, 1 / 100 ≤ (p.1 : ℚ) / 10 ^ p.2.1 := by
  decide +kernel

theorem abs_list_sum_sub_le {α : Type*} (f g : α → ℝ) {ε : ℝ} (l : List α) (h : ∀ p ∈ l, |f p - g p| ≤ ε) :
    |(l.map f).sum - (l.map g).sum| ≤ l.length * ε := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun p hp => h p (List.mem_cons_of_mem a hp)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    calc _ = |(f a - g a) + ((l.map f).sum - (l.map g).sum)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **DLMF §3.5(iii), Example**: 15 of the 20 Gauss–Laguerre nodes are `< 30`, and the terms of the 20-point formula for
`∫₀^∞e^{−t}J₀(t)dt = 1/√2` at these 15 nodes give the integral with the error `≈ −1.0 × 10^{−14}`. -/
theorem dlmf_3_5_iii_example_laguerre : #{x ∈ lagNodes 20 | x < 30} = 15 ∧
    ∑ x ∈ lagNodes 20 with x < 30, lagWeight 20 x * besselJ0 x - 1 / √(1 ^ 2 + 1) ∈ Set.Ioo (-1.02e-14 : ℝ) (-0.99e-14) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := lag20_check
  have hT : LagTableSpec 20 lag20 := dlmf_table_3_5_9
  choose! x hx using hT.1
  have hsm {n : ℕ} (hn : 19 ≤ n) : (5 : ℝ) / 10 ^ (n + 1) ≤ 1 / 10 ^ 18 := by
    calc (5 : ℝ) / 10 ^ (n + 1) ≤ 5 / 10 ^ 20 := by gcongr <;> first | omega | norm_num
      _ ≤ _ := by norm_num
  have hxb (p) (hp : p ∈ lag20) : |x p - p.1 / 10 ^ p.2.1| ≤ 1 / 10 ^ 18 := (hx p hp).2.1.trans (hsm (c3 p hp).1)
  have hwb (p) (hp : p ∈ lag20) : |lagWeight 20 (x p) - p.2.2.1 / 10 ^ p.2.2.2| ≤ 1 / 10 ^ 18 := (hx p hp).2.2.trans (hsm (c3 p hp).2.1)
  have hs18 : (1 : ℝ) / 10 ^ 18 ≤ 1 / 1000 := by norm_num
  have hinj : Set.InjOn x (lag20.toFinset : Set (ℕ × ℕ × ℕ × ℕ)) := fun p hp q hq hpq => by
    by_contra hne
    have hp' : p ∈ lag20 := by simpa using hp
    have hq' : q ∈ lag20 := by simpa using hq
    have h1 := (Rat.cast_le (K := ℝ)).2 (c4 p hp' q hq' hne)
    push_cast at h1
    have h2 := hxb p hp'
    have h3 := hxb q hq'
    rw [hpq, abs_sub_comm] at h2
    have h4 := abs_sub_le ((p.1 : ℝ) / 10 ^ p.2.1) (x q) (q.1 / 10 ^ q.2.1)
    have : (1 : ℝ) / 100 ≤ 1 / 1000 + 1 / 1000 := by linarith
    norm_num at this
  have hnodes : lag20.toFinset.image x = lagNodes 20 := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      exact (hx p (List.mem_toFinset.1 hp)).1
    · rw [card_lagNodes, card_image_of_injOn hinj, List.toFinset_card_of_nodup c1, c2]
  have ht : ∀ p ∈ lag20.take 15, p ∈ lag20 := fun p hp => List.mem_of_mem_take hp
  have hlow (p) (hp : p ∈ lag20.take 15) : (p.1 : ℝ) / 10 ^ p.2.1 ≤ 2994 / 100 := by
    have := (Rat.cast_le (K := ℝ)).2 (c5 p hp); push_cast at this; exact this
  have hfil : {y ∈ lagNodes 20 | y < 30} = (lag20.take 15).toFinset.image x := by
    ext y
    rw [mem_filter, ← hnodes, mem_image, mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h30⟩
      have hp' := List.mem_toFinset.1 hp
      refine ⟨p, List.mem_toFinset.2 ?_, rfl⟩
      rw [← List.take_append_drop 15 lag20, List.mem_append] at hp'
      refine hp'.resolve_right fun hd => ?_
      have h1 := (Rat.cast_le (K := ℝ)).2 (c6 p hd)
      push_cast at h1
      have h2 := (abs_le.1 (hxb p (List.mem_of_mem_drop hd))).1
      linarith
    · rintro ⟨p, hp, rfl⟩
      have hp' := List.mem_toFinset.1 hp
      refine ⟨⟨p, List.mem_toFinset.2 (ht p hp'), rfl⟩, ?_⟩
      have h1 := hlow p hp'
      have h2 := (abs_le.1 (hxb p (ht p hp'))).2
      linarith
  have hnd : (lag20.take 15).Nodup := c1.sublist (List.take_sublist 15 lag20)
  have hinj' : Set.InjOn x ((lag20.take 15).toFinset : Set (ℕ × ℕ × ℕ × ℕ)) := hinj.mono fun p hp => by
    have : p ∈ lag20.take 15 := by simpa using hp
    simpa using ht p this
  have hlen : (lag20.take 15).length = 15 := by rw [List.length_take, c2]; rfl
  rw [hfil]
  refine ⟨by rw [card_image_of_injOn hinj', List.toFinset_card_of_nodup hnd, hlen], ?_⟩
  rw [sum_image hinj', List.sum_toFinset _ hnd]
  have hsum := abs_list_sum_sub_le (fun p => lagWeight 20 (x p) * besselJ0 (x p)) (fun p => ((lagTerm p : ℚ) : ℝ)) (lag20.take 15) fun p hp => by
    have hpos : 0 ≤ x p := by
      have h1 := (Rat.cast_le (K := ℝ)).2 (c7 p (ht p hp))
      push_cast at h1
      have h2 := (abs_le.1 (hxb p (ht p hp))).1
      linarith
    refine abs_lagTerm_sub_le hpos (hxb p (ht p hp)) (hwb p (ht p hp)) ((hlow p hp).trans (by norm_num)) ?_
    have h1 := (c3 p (ht p hp)).2.2
    rw [div_le_one (by positivity)]
    exact_mod_cast h1
  rw [hlen] at hsum
  have hcast : ((lag20.take 15).map fun p => ((lagTerm p : ℚ) : ℝ)).sum = ((((lag20.take 15).map lagTerm).sum : ℚ) : ℝ) := by
    rw [Rat.cast_list_sum, List.map_map]; rfl
  rw [hcast] at hsum
  obtain ⟨k1, k2⟩ := lagTerm_check
  generalize ((lag20.take 15).map lagTerm).sum = g at hsum k1 k2
  have k1' := (Rat.cast_le (K := ℝ)).2 k1
  have k2' := (Rat.cast_le (K := ℝ)).2 k2
  push_cast at k1' k2'
  obtain ⟨h1, h2⟩ := abs_le.1 hsum
  have hq : (1 : ℝ) / √(1 ^ 2 + 1) = √(1 / 2) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; norm_num
  have q1 : (0.707106781186547524 : ℝ) < √(1 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have q2 : √(1 / 2) < (0.707106781186547525 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hq]
  generalize ((lag20.take 15).map fun p => lagWeight 20 (x p) * besselJ0 (x p)).sum = G at h1 h2 ⊢
  generalize √(1 / 2) = r at q1 q2 ⊢
  norm_num at q1 q2 k1' k2' h1 h2 ⊢
  constructor <;> linarith

end Azurite.DLMF
