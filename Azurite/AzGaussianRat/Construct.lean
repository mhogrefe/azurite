/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Basic
public import Azurite.AzInt.Add
public import Azurite.AzNat.Div
public import Azurite.AzNat.Equiv.Basic
public import Azurite.AzNat.Equiv.Gcd
public import Azurite.AzNat.Equiv.Div.DivMod

@[expose] public section

/-!
# Constructing `AzGaussianRat`s

* the constants `0`, `1` and `i`, and `ofAzGaussianInt` (denominator `1`);
* `ofNumDen n d`, the reduced Gaussian rational `n/d` from any numerator `n = a + bi` and nonzero
  denominator `d`: with `g = gcd(|a|, |b|, d)`, it divides the three by `g` (one gcd of three
  numbers, `gcd(gcd(|a|, |b|), d)`). A zero denominator gives `0`, as in `mkRat`.
-/

namespace Azurite.AzGaussianRat

theorem reduced_of_den_one (n : AzGaussianInt) :
    AzNat.coprime (AzNat.gcd n.re.abs n.im.abs) 1 = true :=
  (AzNat.coprime_iff _ _).mpr (by rw [AzNat.toNat_one]; exact Nat.coprime_one_right _)

/-- A Gaussian integer as a Gaussian rational (denominator `1`). -/
def ofAzGaussianInt (n : AzGaussianInt) : AzGaussianRat :=
  ⟨n, 1, by decide, reduced_of_den_one n⟩

instance : OfNat AzGaussianRat 0 := ⟨ofAzGaussianInt 0⟩

instance : Zero AzGaussianRat := ⟨0⟩

instance : OfNat AzGaussianRat 1 := ⟨ofAzGaussianInt 1⟩

instance : One AzGaussianRat := ⟨1⟩

instance : Inhabited AzGaussianRat := ⟨0⟩

/-- The imaginary unit `i`. -/
def i : AzGaussianRat := ofAzGaussianInt AzGaussianInt.i

/-- `a / g` for an integer `a`, dividing the magnitude (exact when `g ∣ |a|`). -/
def divAbs (a : AzInt) (g : AzNat) : AzInt := AzInt.mkNorm a.sign (a.abs / g)

theorem abs_mkNorm (s : Bool) (a : AzNat) : (AzInt.mkNorm s a).abs = a := by
  unfold AzInt.mkNorm
  split
  · rename_i h; exact h.symm
  · rfl

theorem abs_divAbs (a : AzInt) (g : AzNat) : (divAbs a g).abs = a.abs / g :=
  abs_mkNorm _ _

/-- The reduced Gaussian rational `n/d`: numerator and denominator are divided by
`gcd(|a|, |b|, d)` for `n = a + bi`. A zero denominator gives `0`. -/
def ofNumDen (n : AzGaussianInt) (d : AzNat) : AzGaussianRat :=
  if hd : d = 0 then 0
  else
    let g := AzNat.gcd (AzNat.gcd n.re.abs n.im.abs) d
    have hgN : g.toNat = Nat.gcd (Nat.gcd n.re.abs.toNat n.im.abs.toNat) d.toNat := by
      show (AzNat.gcd (AzNat.gcd n.re.abs n.im.abs) d).toNat = _
      rw [AzNat.toNat_gcd, AzNat.toNat_gcd]
    have hd' : d.toNat ≠ 0 := fun h => hd (AzNat.toNat_injective (h.trans AzNat.toNat_zero.symm))
    have hg : 0 < Nat.gcd (Nat.gcd n.re.abs.toNat n.im.abs.toNat) d.toNat :=
      Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd')
    { num := ⟨divAbs n.re g, divAbs n.im g⟩
      den := d / g
      den_nz := fun h => by
        have h0 := congrArg AzNat.toNat h
        rw [AzNat.toNat_div, hgN, AzNat.toNat_zero] at h0
        exact absurd h0 (Nat.ne_of_gt (Nat.div_pos
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hd') (Nat.gcd_dvd_right _ _)) hg))
      reduced := (AzNat.coprime_iff _ _).mpr (by
        rw [AzNat.toNat_gcd, abs_divAbs, abs_divAbs, AzNat.toNat_div, AzNat.toNat_div,
          AzNat.toNat_div, hgN]
        set A := n.re.abs.toNat
        set B := n.im.abs.toNat
        set D := d.toNat
        have hA : Nat.gcd (Nat.gcd A B) D ∣ A :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
        have hB : Nat.gcd (Nat.gcd A B) D ∣ B :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        rw [Nat.gcd_div hA hB]
        exact Nat.coprime_div_gcd_div_gcd hg) }

end Azurite.AzGaussianRat
