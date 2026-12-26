/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.GaussianRatPow
public import Azurite.AzComplexBigExpFloat.PowComplex
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat
public import Azurite.AzBigExpFloat.Equiv.GammaExtremumCertificate
public import Azurite.AzGaussianRat.Equiv.Pow
public import Azurite.AzNat.Equiv.PerfectPower

@[expose] public section

/-!
# Which parts of `z ^ w` are rational, for Gaussian rationals

The tests for a Gaussian rational `z ≠ 0` and `u = m / n` in lowest terms:

* `octant? z` is the `k` with `arg z = k π / 4`, if `z` is on an axis or a diagonal.
* `axisClass? sn k m n` is `(σ, 4c²)` for the cosine (the sine for `sn`) `c = ±|c|` of `m/n · kπ/4`, if `4c²` is one of `0`,
  `1`, `2`, `3`, `4`.
* `ratRoot? q n` is the `n`-th root of a rational `q ≥ 0`, if it is rational.
* `gaussRoot? z n` is the principal `n`-th root of `z`, if it is in `ℚ(i)`.  If `z = N/D`, then `D z^(1/n)` would be a
  Gaussian integer.  It is enclosed in a small rectangle, and the only candidate is tested by exact arithmetic.
-/

namespace Azurite

open Complex

/-! ### Values in `ℂ` -/

/-- `ℚ(i)` in `ℂ`. -/
noncomputable def gaussianRatHom : GaussianRat →+* ℂ where
  toFun z := ⟨(z.re : ℝ), (z.im : ℝ)⟩
  map_one' := by
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    apply Complex.ext <;> simp
  map_zero' := by apply Complex.ext <;> simp
  map_mul' x y := by apply Complex.ext <;> simp ; ring
  map_add' x y := by apply Complex.ext <;> simp

namespace AzGaussianRat

theorem toComplex_eq_hom (z : AzGaussianRat) : z.toComplex = gaussianRatHom z.toGaussianRat := by
  apply Complex.ext
  · show ((AzRat.toRat z.re : ℚ) : ℝ) = _; rw [toRat_re]; rfl
  · show ((AzRat.toRat z.im : ℚ) : ℝ) = _; rw [toRat_im]; rfl

theorem toComplex_zpow (z : AzGaussianRat) (k : ℤ) : (z.zpow k).toComplex = z.toComplex ^ k := by
  rw [toComplex_eq_hom, toGaussianRat_zpow, map_zpow₀, ← toComplex_eq_hom]

theorem toComplex_one : (1 : AzGaussianRat).toComplex = 1 := by
  rw [toComplex_eq_hom, toGaussianRat_one, map_one]

theorem toComplex_ofParts (x y : AzRat) : (ofParts x y).toComplex = ⟨(x.toRat : ℝ), (y.toRat : ℝ)⟩ := by
  apply Complex.ext
  · show ((AzRat.toRat (ofParts x y).re : ℚ) : ℝ) = _; rw [re_ofParts]
  · show ((AzRat.toRat (ofParts x y).im : ℚ) : ℝ) = _; rw [im_ofParts]

theorem toComplex_mem (z : AzGaussianRat) : z.toComplex ∈ gaussField := ⟨_, _, rfl⟩

theorem toRat_absSquared_eq (z : AzGaussianRat) : ((absSquared z).toRat : ℝ) = ‖z.toComplex‖ ^ 2 := by
  rw [toRat_absSquared, QuadraticAlgebra.norm_def, ← normSq_eq_norm_sq, normSq_apply, toComplex_eq_hom]
  show _ = (z.toGaussianRat.re : ℝ) * z.toGaussianRat.re + (z.toGaussianRat.im : ℝ) * z.toGaussianRat.im
  push_cast; ring

end AzGaussianRat

/-! ### The octant -/

/-- The integer `k` from `−3` to `4` with `arg z = k π / 4`, for `z ≠ 0`, if there is one. -/
def octant? (z : AzGaussianRat) : Option ℤ :=
  let a := z.num.re
  let b := z.num.im
  if b.abs = 0 then (if a.sign then some 0 else some 4)
  else if a.abs = 0 then (if b.sign then some 2 else some (-2))
  else if a.abs = b.abs then
    (if a.sign then (if b.sign then some 1 else some (-1)) else (if b.sign then some 3 else some (-3)))
  else none

theorem _root_.Azurite.AzInt.sign_cases (a : AzInt) : (a.abs = 0 ∧ a.toInt = 0) ∨
    (a.abs ≠ 0 ∧ a.sign = true ∧ 0 < a.toInt ∧ a.toInt = a.abs.toNat) ∨
      (a.abs ≠ 0 ∧ a.sign = false ∧ a.toInt < 0 ∧ a.toInt = -a.abs.toNat) := by
  have h : a.toInt = if a.sign then (a.abs.toNat : ℤ) else -(a.abs.toNat : ℤ) := rfl
  by_cases h0 : a.abs = 0
  · left
    refine ⟨h0, ?_⟩
    rw [h, h0, AzNat.toNat_zero]; simp
  · right
    have h1 : 0 < a.abs.toNat := Nat.pos_of_ne_zero (AzGaussianRat.toNat_ne_zero_of_ne h0)
    cases hs : a.sign
    · right
      rw [hs] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨h0, rfl, by omega, h⟩
    · left
      rw [hs] at h
      simp only [↓reduceIte] at h
      exact ⟨h0, rfl, by omega, h⟩

/-- `arg (r e^(iθ)) = θ`. -/
theorem arg_of_polar {x y r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) (hx : x = r * Real.cos θ)
    (hy : y = r * Real.sin θ) : arg ⟨x, y⟩ = θ := by
  have e : (⟨x, y⟩ : ℂ) = (r : ℂ) * (Complex.cos θ + Complex.sin θ * I) := by
    rw [hx, hy, ← ofReal_cos, ← ofReal_sin]
    apply Complex.ext <;> simp [-ofReal_cos, -ofReal_sin]
  rw [e, arg_mul_cos_add_sin_mul_I hr hθ]

theorem octant?_some {z : AzGaussianRat} (h0 : z.toComplex ≠ 0) {k : ℤ} (h : octant? z = some k) :
    arg z.toComplex = k * Real.pi / 4 := by
  have hd := AzComplexBigExpFloat.den_pos z
  have hx := AzComplexBigExpFloat.toComplex_re_eq z
  have hy := AzComplexBigExpFloat.toComplex_im_eq z
  have hpi := Real.pi_pos
  have e : z.toComplex = ⟨z.toComplex.re, z.toComplex.im⟩ := rfl
  have h34c : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have h34s : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h22' : ∀ x : ℝ, x = x * √2 * (√2 / 2) := fun x => by rw [mul_assoc, ← mul_div_assoc, h22]; ring
  unfold octant? at h
  dsimp only at h
  rcases AzInt.sign_cases z.num.im with ⟨b0, b1⟩ | ⟨b0, b1, b2, b3⟩ | ⟨b0, b1, b2, b3⟩
  · -- the real axis
    rw [ite_eq_left b0] at h
    rw [b1, Int.cast_zero, zero_div] at hy
    rcases AzInt.sign_cases z.num.re with ⟨a0, a1⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩
    · rw [a1, Int.cast_zero, zero_div] at hx
      exact absurd (Complex.ext hx hy) h0
    · rw [ite_eq_left a1] at h
      obtain rfl := (Option.some.inj h).symm
      have hp : 0 < z.toComplex.re := by rw [hx]; exact div_pos (by exact_mod_cast a2) hd
      rw [e]
      exact arg_of_polar hp (by constructor <;> push_cast <;> linarith) (by simp) (by rw [hy]; simp)
    · rw [ite_eq_right (by rw [a1]; simp)] at h
      obtain rfl := (Option.some.inj h).symm
      have hp : 0 < -z.toComplex.re := by rw [hx, ← neg_div]; exact div_pos (by exact_mod_cast neg_pos.mpr a2) hd
      have e4 : ((4 : ℤ) : ℝ) * Real.pi / 4 = Real.pi := by push_cast; ring
      rw [e, e4]
      exact arg_of_polar hp (by constructor <;> linarith) (by simp) (by rw [hy]; simp)
  all_goals
    rw [ite_eq_right b0] at h
    rcases AzInt.sign_cases z.num.re with ⟨a0, a1⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩
  · rw [ite_eq_left a0, ite_eq_left b1] at h
    obtain rfl := (Option.some.inj h).symm
    rw [a1, Int.cast_zero, zero_div] at hx
    have hp : 0 < z.toComplex.im := by rw [hy]; exact div_pos (by exact_mod_cast b2) hd
    have e4 : ((2 : ℤ) : ℝ) * Real.pi / 4 = Real.pi / 2 := by push_cast; ring
    rw [e, e4]
    exact arg_of_polar hp (by constructor <;> linarith) (by rw [hx]; simp) (by simp)
  · simp only [a0, a1, b1, ↓reduceIte] at h
    split_ifs at h with hab
    obtain rfl := (Option.some.inj h).symm
    have hp : 0 < z.toComplex.re := by rw [hx]; exact div_pos (by exact_mod_cast a2) hd
    have hE : z.toComplex.im = z.toComplex.re := by rw [hx, hy, a3, b3, hab]
    have e4 : ((1 : ℤ) : ℝ) * Real.pi / 4 = Real.pi / 4 := by push_cast; ring
    rw [e, e4]
    exact arg_of_polar (r := z.toComplex.re * √2) (by positivity) (by constructor <;> linarith)
      (by rw [Real.cos_pi_div_four]; exact h22' _) (by rw [Real.sin_pi_div_four, hE]; exact h22' _)
  · simp only [a0, a1, b1, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hab
    obtain rfl := (Option.some.inj h).symm
    have hp : 0 < z.toComplex.im := by rw [hy]; exact div_pos (by exact_mod_cast b2) hd
    have hE : z.toComplex.re = -z.toComplex.im := by rw [hx, hy, a3, b3, hab]; push_cast; ring
    have e4 : ((3 : ℤ) : ℝ) * Real.pi / 4 = 3 * Real.pi / 4 := by push_cast; ring
    rw [e, e4]
    exact arg_of_polar (r := z.toComplex.im * √2) (by positivity) (by constructor <;> linarith)
      (by rw [h34c, hE, mul_neg, neg_inj]; exact h22' _) (by rw [h34s]; exact h22' _)
  · rw [ite_eq_left a0, ite_eq_right (by rw [b1]; simp)] at h
    obtain rfl := (Option.some.inj h).symm
    rw [a1, Int.cast_zero, zero_div] at hx
    have hp : 0 < -z.toComplex.im := by rw [hy, ← neg_div]; exact div_pos (by exact_mod_cast neg_pos.mpr b2) hd
    have e4 : ((-2 : ℤ) : ℝ) * Real.pi / 4 = -(Real.pi / 2) := by push_cast; ring
    rw [e, e4]
    exact arg_of_polar hp (by constructor <;> linarith) (by rw [hx]; simp) (by simp)
  · simp only [a0, a1, b1, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hab
    obtain rfl := (Option.some.inj h).symm
    have hp : 0 < z.toComplex.re := by rw [hx]; exact div_pos (by exact_mod_cast a2) hd
    have hE : z.toComplex.im = -z.toComplex.re := by rw [hx, hy, a3, b3, hab]; push_cast; ring
    have e4 : ((-1 : ℤ) : ℝ) * Real.pi / 4 = -(Real.pi / 4) := by push_cast; ring
    rw [e, e4]
    exact arg_of_polar (r := z.toComplex.re * √2) (by positivity) (by constructor <;> linarith)
      (by rw [Real.cos_neg, Real.cos_pi_div_four]; exact h22' _)
      (by rw [Real.sin_neg, Real.sin_pi_div_four, hE, mul_neg, neg_inj]; exact h22' _)
  · simp only [a0, a1, b1, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hab
    obtain rfl := (Option.some.inj h).symm
    have hp : 0 < -z.toComplex.re := by rw [hx, ← neg_div]; exact div_pos (by exact_mod_cast neg_pos.mpr a2) hd
    have hE : z.toComplex.im = z.toComplex.re := by rw [hx, hy, a3, b3, hab]
    have e4 : ((-3 : ℤ) : ℝ) * Real.pi / 4 = -(3 * Real.pi / 4) := by push_cast; ring
    rw [e, e4]
    have := h22' z.toComplex.re
    exact arg_of_polar (r := -z.toComplex.re * √2) (by positivity) (by constructor <;> linarith)
      (by rw [Real.cos_neg, h34c]; linarith) (by rw [Real.sin_neg, h34s, hE]; linarith)

theorem octant?_none {z : AzGaussianRat} (h : octant? z = none) : OffAxes z.toComplex := by
  have hd := (AzComplexBigExpFloat.den_pos z).ne'
  have hx := AzComplexBigExpFloat.toComplex_re_eq z
  have hy := AzComplexBigExpFloat.toComplex_im_eq z
  unfold octant? at h
  dsimp only at h
  by_cases hb : z.num.im.abs = 0
  · rw [ite_eq_left hb] at h; split_ifs at h
  rw [ite_eq_right hb] at h
  by_cases ha : z.num.re.abs = 0
  · rw [ite_eq_left ha] at h; split_ifs at h
  rw [ite_eq_right ha] at h
  by_cases hab : z.num.re.abs = z.num.im.abs
  · rw [ite_eq_left hab] at h; split_ifs at h
  have hsq : ∀ a : AzInt, a.toInt ^ 2 = (a.abs.toNat : ℤ) ^ 2 := fun a => by
    rcases AzInt.sign_cases a with ⟨h1, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩ <;> rw [h2]
    · rw [h1, AzNat.toNat_zero]; rfl
    · ring
  have hne : ∀ a : AzInt, a.abs ≠ 0 → (a.toInt : ℝ) ≠ 0 := fun a ha => by
    rcases AzInt.sign_cases a with ⟨h1, -⟩ | ⟨-, -, h2, -⟩ | ⟨-, -, h2, -⟩
    · exact absurd h1 ha
    · exact_mod_cast h2.ne'
    · exact_mod_cast h2.ne
  refine ⟨by rw [hx]; exact div_ne_zero (hne _ ha) hd, by rw [hy]; exact div_ne_zero (hne _ hb) hd, fun h => ?_⟩
  rw [hx, hy, div_pow, div_pow, div_left_inj₀ (pow_ne_zero 2 hd)] at h
  have h1 : z.num.re.toInt ^ 2 = z.num.im.toInt ^ 2 := by exact_mod_cast h
  rw [hsq, hsq] at h1
  have h2 : z.num.re.abs.toNat ^ 2 = z.num.im.abs.toNat ^ 2 := by exact_mod_cast h1
  exact hab (AzNat.toNat_injective (Nat.pow_left_injective two_ne_zero h2))

/-! ### The cosines with a rational square -/

/-- `(σ, 4c²)` for `c = cos (j π / 12)`, with the sign `σ` of `c`, if `4c²` is an integer. -/
def cosClass (j : ℤ) : Option (Bool × ℕ) :=
  match (j % 24).toNat with
  | 0 => some (true, 4)
  | 2 | 22 => some (true, 3)
  | 3 | 21 => some (true, 2)
  | 4 | 20 => some (true, 1)
  | 6 | 18 => some (true, 0)
  | 8 | 16 => some (false, 1)
  | 9 | 15 => some (false, 2)
  | 10 | 14 => some (false, 3)
  | 12 => some (false, 4)
  | _ => none

theorem cos_mod_24 (j : ℤ) : Real.cos (j * Real.pi / 12) = Real.cos (((j % 24).toNat : ℝ) * Real.pi / 12) := by
  have h : j = ((j % 24).toNat : ℤ) + 24 * (j / 24) := by omega
  have h' : (j : ℝ) = ((j % 24).toNat : ℝ) + 24 * ((j / 24 : ℤ) : ℝ) := by exact_mod_cast h
  conv_lhs => rw [h']
  rw [show (((j % 24).toNat : ℝ) + 24 * ((j / 24 : ℤ) : ℝ)) * Real.pi / 12
    = ((j % 24).toNat : ℝ) * Real.pi / 12 + ((j / 24 : ℤ) : ℝ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]

theorem cosClass_some {j : ℤ} {σ : Bool} {c : ℕ} (h : cosClass j = some (σ, c)) :
    Real.cos (j * Real.pi / 12) = (if σ then 1 else -1) * √((c : ℝ) / 4) := by
  rw [cos_mod_24]
  have hr : (j % 24).toNat < 24 := by omega
  have s4 : ∀ x : ℝ, √(x / 4) = √x / 2 := fun x => by
    rw [Real.sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have base : ∀ r c : ℕ, cosClass (r : ℤ) = some (true, c) → r ≤ 6 →
      Real.cos ((r : ℝ) * Real.pi / 12) = √((c : ℝ) / 4) := fun r c hc hr => by
    rw [s4]
    interval_cases r <;> simp [cosClass] at hc <;> subst hc <;> push_cast
    · rw [zero_mul, zero_div, Real.cos_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    · rw [show 2 * Real.pi / 12 = Real.pi / 6 by ring, Real.cos_pi_div_six]
    · rw [show 3 * Real.pi / 12 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    · rw [show 4 * Real.pi / 12 = Real.pi / 3 by ring, Real.cos_pi_div_three, Real.sqrt_one]
    · rw [show 6 * Real.pi / 12 = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sqrt_zero, zero_div]
  have r1 : ∀ r s : ℕ, r + s = 12 → Real.cos ((r : ℝ) * Real.pi / 12) = -Real.cos ((s : ℝ) * Real.pi / 12) :=
    fun r s h => by
      have : (r : ℝ) = 12 - s := by rw [eq_sub_iff_add_eq]; exact_mod_cast h
      rw [this, show (12 - (s : ℝ)) * Real.pi / 12 = Real.pi - s * Real.pi / 12 by ring, Real.cos_pi_sub]
  have r2 : ∀ r s : ℕ, r + s = 24 → Real.cos ((r : ℝ) * Real.pi / 12) = Real.cos ((s : ℝ) * Real.pi / 12) :=
    fun r s h => by
      have : (r : ℝ) = 24 - s := by rw [eq_sub_iff_add_eq]; exact_mod_cast h
      rw [this, show (24 - (s : ℝ)) * Real.pi / 12 = 2 * Real.pi - s * Real.pi / 12 by ring, Real.cos_two_pi_sub]
  unfold cosClass at h
  generalize (j % 24).toNat = r at h hr ⊢
  interval_cases r <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
  · exact base 0 4 rfl (by norm_num)
  · exact base 2 3 rfl (by norm_num)
  · exact base 3 2 rfl (by norm_num)
  · exact base 4 1 rfl (by norm_num)
  · exact base 6 0 rfl (by norm_num)
  · rw [r1 8 4 rfl, base 4 1 rfl (by norm_num)]
  · rw [r1 9 3 rfl, base 3 2 rfl (by norm_num)]
  · rw [r1 10 2 rfl, base 2 3 rfl (by norm_num)]
  · rw [r1 12 0 rfl, base 0 4 rfl (by norm_num)]
  · rw [r2 14 10 rfl, r1 10 2 rfl, base 2 3 rfl (by norm_num)]
  · rw [r2 15 9 rfl, r1 9 3 rfl, base 3 2 rfl (by norm_num)]
  · rw [r2 16 8 rfl, r1 8 4 rfl, base 4 1 rfl (by norm_num)]
  · rw [r2 18 6 rfl, base 6 0 rfl (by norm_num)]
  · rw [r2 20 4 rfl, base 4 1 rfl (by norm_num)]
  · rw [r2 21 3 rfl, base 3 2 rfl (by norm_num)]
  · rw [r2 22 2 rfl, base 2 3 rfl (by norm_num)]

/-- An angle whose cosine has one of the squares `0`, `1/4`, `1/2`, `3/4`, `1`. -/
theorem exists_cosClass {ψ : ℝ} (h : Real.cos ψ ^ 2 = 0 ∨ Real.cos ψ ^ 2 = 1 / 4 ∨ Real.cos ψ ^ 2 = 1 / 2 ∨
    Real.cos ψ ^ 2 = 3 / 4 ∨ Real.cos ψ ^ 2 = 1) : ∃ j : ℤ, ψ = j * Real.pi / 12 ∧ cosClass j ≠ none := by
  -- `2ψ` is a multiple of `2π` plus or minus `e π / 6`
  have key : ∀ e : ℕ, (e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 6) →
      2 * Real.cos ψ ^ 2 - 1 = Real.cos (e * Real.pi / 6) → ∃ j : ℤ, ψ = j * Real.pi / 12 ∧ cosClass j ≠ none := by
    intro e he hc
    rw [← Real.cos_two_mul] at hc
    obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp hc
    have cl : ∀ j : ℤ, (∃ k : ℤ, j = 12 * k + e ∨ j = 12 * k - e) → cosClass j ≠ none := by
      rintro j ⟨k, hj⟩
      have : (j % 24).toNat ∈ ({0, 2, 22, 3, 21, 4, 20, 6, 18, 8, 16, 9, 15, 10, 14, 12} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      unfold cosClass
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp
    rcases hk with hk | hk
    · refine ⟨-(12 * k) + e, by push_cast; linarith, cl _ ⟨-k, Or.inl (by ring)⟩⟩
    · refine ⟨12 * k - e, by push_cast; linarith, cl _ ⟨k, Or.inr rfl⟩⟩
  rcases h with h | h | h | h | h
  · exact key 6 (by simp) (by rw [h]; push_cast; rw [show 6 * Real.pi / 6 = Real.pi by ring, Real.cos_pi]; norm_num)
  · exact key 4 (by simp) (by
      rw [h]; push_cast
      rw [show 4 * Real.pi / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num)
  · exact key 3 (by simp) (by
      rw [h]; push_cast; rw [show 3 * Real.pi / 6 = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num)
  · exact key 2 (by simp) (by
      rw [h]; push_cast; rw [show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num)
  · exact key 0 (by simp) (by rw [h]; push_cast; rw [zero_mul, zero_div, Real.cos_zero]; norm_num)

/-- `(σ, 4c²)` for the cosine (the sine for `sn`) `c` of `m/n · kπ/4`. -/
def axisClass? (sn : Bool) (k m : ℤ) (n : ℕ) : Option (Bool × ℕ) :=
  if 3 * k * m % n = 0 then cosClass (3 * k * m / n - if sn then 6 else 0) else none

theorem axis_angle (sn : Bool) (x : ℝ) :
    (if sn then Real.sin x else Real.cos x) = Real.cos (x - if sn then Real.pi / 2 else 0) := by
  cases sn
  · simp
  · simp only [↓reduceIte]; rw [Real.cos_sub_pi_div_two]

theorem axisClass?_some {sn : Bool} {k m : ℤ} {n : ℕ} (hn : n ≠ 0) {σ : Bool} {c : ℕ}
    (h : axisClass? sn k m n = some (σ, c)) :
    (if sn then Real.sin (m / n * (k * Real.pi / 4)) else Real.cos (m / n * (k * Real.pi / 4)))
      = (if σ then 1 else -1) * √((c : ℝ) / 4) := by
  unfold axisClass? at h
  split_ifs at h with h1
  all_goals
    rw [axis_angle, ← cosClass_some h]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h2 : ((3 * k * m / n : ℤ) : ℝ) * n = 3 * k * m := by
      exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h1)
    have h3 : (m : ℝ) / n * (k * Real.pi / 4) = ((3 * k * m / n : ℤ) : ℝ) * Real.pi / 12 := by
      field_simp; linear_combination (-4) * h2
    rw [h3]
    congr 1
    push_cast
    simp only [*, ↓reduceIte, Bool.false_eq_true]
    ring

theorem axisClass?_none {sn : Bool} {k m : ℤ} {n : ℕ} (hn : n ≠ 0) (h : axisClass? sn k m n = none) {c : ℝ}
    (hc : c = if sn then Real.sin (m / n * (k * Real.pi / 4)) else Real.cos (m / n * (k * Real.pi / 4))) :
    ¬ (c ^ 2 = 0 ∨ c ^ 2 = 1 / 4 ∨ c ^ 2 = 1 / 2 ∨ c ^ 2 = 3 / 4 ∨ c ^ 2 = 1) := by
  intro h1
  rw [hc, axis_angle] at h1
  obtain ⟨j, hj, hj'⟩ := exists_cosClass h1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h2 : ((3 * k * m : ℤ) : ℝ) = ((n * (j + if sn then 6 else 0) : ℤ) : ℝ) := by
    push_cast
    have h3 : (m : ℝ) / n * (k * Real.pi / 4) = (j + if sn then 6 else 0) * Real.pi / 12 := by
      rw [sub_eq_iff_eq_add] at hj
      rw [hj]
      cases sn <;> simp; ring
    field_simp at h3
    linarith
  have h3 : 3 * k * m = n * (j + if sn then 6 else 0) := by exact_mod_cast h2
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  unfold axisClass? at h
  rw [h3, ite_eq_left (Int.mul_emod_right _ _), Int.mul_ediv_cancel_left _ hnz, add_sub_cancel_right] at h
  exact hj' h

/-! ### Rational roots -/

/-- The nonnegative `n`-th root of a rational `q ≥ 0`, if it is rational. -/
def ratRoot? (q : AzRat) (n : ℕ) : Option AzRat :=
  match AzNat.kthRoot? q.num n, AzNat.kthRoot? q.den n with
  | some a, some b => some (AzRat.ofAzInts a.toAzInt b.toAzInt)
  | _, _ => none

theorem toRat_eq_num_div {q : AzRat} (h : 0 ≤ q.toRat) : q.toRat = (q.num.toNat : ℚ) / q.den.toNat := by
  have h1 : q.toRat.num = (q.num.toNat : ℤ) := by
    have h2 : q.toRat.num = if q.sign then (q.num.toNat : ℤ) else -(q.num.toNat : ℤ) := rfl
    have h3 := Rat.num_nonneg.mpr h
    rw [h2] at h3 ⊢
    split_ifs at h3 ⊢ with hs
    · rfl
    · omega
  have h4 : q.toRat.den = q.den.toNat := rfl
  conv_lhs => rw [← Rat.num_div_den q.toRat, h1, h4]
  push_cast; rfl

theorem ratRoot?_some {q t : AzRat} (h0 : 0 ≤ q.toRat) {n : ℕ} (hn : n ≠ 0) (h : ratRoot? q n = some t) :
    0 ≤ t.toRat ∧ t.toRat ^ n = q.toRat := by
  unfold ratRoot? at h
  split at h
  · next a b ha hb =>
    obtain rfl := Option.some.inj h
    have h1 := (AzNat.kthRoot?_spec q.num (Nat.pos_of_ne_zero hn)).1 a ha
    have h2 := (AzNat.kthRoot?_spec q.den (Nat.pos_of_ne_zero hn)).1 b hb
    rw [AzRat.toRat_ofAzInts, AzGaussianRat.toInt_toAzInt, AzGaussianRat.toInt_toAzInt]
    push_cast
    refine ⟨by positivity, ?_⟩
    rw [div_pow, toRat_eq_num_div h0, ← h1, ← h2]
    push_cast; rfl
  · simp at h

theorem ratRoot?_none {q : AzRat} (h0 : 0 ≤ q.toRat) {n : ℕ} (hn : n ≠ 0) (h : ratRoot? q n = none) :
    ¬ ∃ t : ℚ, 0 ≤ t ∧ t ^ n = q.toRat := by
  rintro ⟨t, ht0, ht⟩
  have h1 : q.toRat.num = (q.num.toNat : ℤ) := by
    have h2 : q.toRat.num = if q.sign then (q.num.toNat : ℤ) else -(q.num.toNat : ℤ) := rfl
    have h3 := Rat.num_nonneg.mpr h0
    rw [h2] at h3 ⊢
    split_ifs at h3 ⊢ with hs
    · rfl
    · omega
  have e1 : t.num.toNat ^ n = q.num.toNat := by
    have h2 := Rat.num_pow t n
    rw [ht, h1] at h2
    have h3 : ((t.num.toNat : ℤ)) = t.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr ht0)
    rw [← h3] at h2
    exact_mod_cast h2.symm
  have e2 : t.den ^ n = q.den.toNat := by
    have h2 := Rat.den_pow t n
    rw [ht] at h2
    exact h2.symm
  have hn' := Nat.pos_of_ne_zero hn
  unfold ratRoot? at h
  split at h
  · simp at h
  · next h3 =>
    cases ha : AzNat.kthRoot? q.num n with
    | none => exact (AzNat.kthRoot?_spec q.num hn').2 ha ⟨_, e1⟩
    | some a =>
      cases hb : AzNat.kthRoot? q.den n with
      | none => exact (AzNat.kthRoot?_spec q.den hn').2 hb ⟨_, e2⟩
      | some b => exact h3 a b ha hb

end Azurite
