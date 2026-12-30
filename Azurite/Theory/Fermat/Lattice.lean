/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Characters
public import Azurite.Theory.Theta.Hermitian

@[expose] public section

/-!
# The period lattice of the Fermat curve and Riemann's relations

`docs/schneider_beta_plan.md`, F4.  Abstractly: for every index `k = (r, s)` let `B_k > 0`
(it will be `B(a, b)`, `a = r/N`, `b = s/N`) and `B'_k` (it will be `B(b, 1−a−b)`) be reals with
`B'_k·sin π(a+b) = B_k·sin πa` (`PeriodData`).  In `V = ℂ^{Idx N}`:

* `lam g = χ(g)·((1−ζ^r)(1−ζ^s)B)` — the periods; `Λ` — the subgroup they generate;
* `cj g = B(1−ζ^{−s})(χ(i,j) − χ(0,j))` — the jump of the integrals of the first kind across
  the right boundary line of the sheet `g`; `cj_mem`: it lies in `Λ`;
* `Dv g = −χ(g)e^{−iπb}B'` — the increment along that boundary line;
* `hw = sin π(a+b) / (N² sin πa sin πb B²)` — the weights of the polarization.

Riemann's relations for this curve are finite character sums:

* **`key`**: `Σ_g E(v, cj g)·Dv g = v` for all `v ∈ V`;
* **`integral`**: `E` is integer-valued on `Λ` (`E(lam g, lam g')` is a signed count of six
  neighbours: `−8i sin πa sin πb sin π(a+b)` is a sum of six characters);
* `total`: `E(v, Λ) = 0` implies `v = 0`.

Hence **`exists_theta`**: an entire function `θ` of order 2 on `V`, not identically zero,
quasi-periodic for `Λ` with exponents `ℓ_λ`, and `Σ_g ℓ_{cj g}(z)·Dv g = z`.
-/

namespace Azurite.Fermat

open Complex Azurite.Theta
open scoped ContDiff

variable {N : ℕ} [NeZero N]

/-- The exponent `a = r/N`. -/
noncomputable def ea (k : Idx N) : ℝ := (k.1.1.val : ℝ) / N

/-- The exponent `b = s/N`. -/
noncomputable def eb (k : Idx N) : ℝ := (k.1.2.val : ℝ) / N

theorem ea_pos (k : Idx N) : 0 < ea k :=
  div_pos (by exact_mod_cast k.2.1) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))

theorem eb_pos (k : Idx N) : 0 < eb k :=
  div_pos (by exact_mod_cast k.2.2.1) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))

theorem ea_add_eb_lt_one (k : Idx N) : ea k + eb k < 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [ea, eb, ← add_div, div_lt_one hN]
  exact_mod_cast k.2.2.2

theorem sin_ea_pos (k : Idx N) : 0 < Real.sin (Real.pi * ea k) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (ea_pos k))
    (by nlinarith [Real.pi_pos, ea_pos k, eb_pos k, ea_add_eb_lt_one k])

theorem sin_eb_pos (k : Idx N) : 0 < Real.sin (Real.pi * eb k) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (eb_pos k))
    (by nlinarith [Real.pi_pos, ea_pos k, eb_pos k, ea_add_eb_lt_one k])

theorem sin_ea_add_eb_pos (k : Idx N) : 0 < Real.sin (Real.pi * (ea k + eb k)) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (add_pos (ea_pos k) (eb_pos k)))
    (by nlinarith [Real.pi_pos, ea_pos k, eb_pos k, ea_add_eb_lt_one k])

/-- `sin πt = (q − q⁻¹)/(2i)` with `q = e^{iπt}`. -/
theorem sin_eq (t : ℝ) : ((Real.sin (Real.pi * t) : ℝ) : ℂ)
    = (cexp (Real.pi * I * t) - (cexp (Real.pi * I * t))⁻¹) / (2 * I) := by
  have e1 : cexp (-((Real.pi * t : ℝ) : ℂ) * I) = (cexp (Real.pi * I * t))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have e2 : cexp (((Real.pi * t : ℝ) : ℂ) * I) = cexp (Real.pi * I * t) := by
    congr 1
    push_cast
    ring
  have hI : (2 * I : ℂ) ≠ 0 := by simp
  rw [Complex.ofReal_sin, Complex.sin, e1, e2, eq_div_iff hI]
  linear_combination ((cexp (Real.pi * I * t))⁻¹ - cexp (Real.pi * I * t)) * I_sq

theorem psi_fst (k : Idx N) : psi k.1.1 = cexp (Real.pi * I * ea k) ^ 2 := by
  rw [psi_eq, ← Complex.exp_natCast_mul, ea]
  congr 1
  push_cast
  ring

theorem psi_snd (k : Idx N) : psi k.1.2 = cexp (Real.pi * I * eb k) ^ 2 := by
  rw [psi_eq, ← Complex.exp_natCast_mul, eb]
  congr 1
  push_cast
  ring

theorem psi_conj (t : ZMod N) : (starRingEnd ℂ) (psi t) = (psi t)⁻¹ := by
  rw [← psi_neg]
  exact eq_inv_of_mul_eq_one_left (psi_neg_mul t)

variable (N) in
/-- The Beta values attached to the differentials of the first kind. -/
structure PeriodData where
  /-- `B(a, b)`. -/
  B : Idx N → ℝ
  /-- `B(b, 1 − a − b)`. -/
  B' : Idx N → ℝ
  hB : ∀ k, 0 < B k
  hrel : ∀ k, B' k * Real.sin (Real.pi * (ea k + eb k)) = B k * Real.sin (Real.pi * ea k)

namespace PeriodData

variable (P : PeriodData N)

/-- The weights of the polarization. -/
noncomputable def hw (k : Idx N) : ℝ :=
  Real.sin (Real.pi * (ea k + eb k))
    / ((N : ℝ) ^ 2 * Real.sin (Real.pi * ea k) * Real.sin (Real.pi * eb k) * P.B k ^ 2)

theorem hw_pos (k : Idx N) : 0 < P.hw k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have := P.hB k
  have := sin_ea_pos k
  have := sin_eb_pos k
  have := sin_ea_add_eb_pos k
  unfold hw
  positivity

/-- The coefficient `(1 − ζ^r)(1 − ζ^s)B`. -/
noncomputable def beta (k : Idx N) : ℂ := (1 - psi k.1.1) * (1 - psi k.1.2) * P.B k

/-- The periods. -/
noncomputable def lam (g : Grp N) : Idx N → ℂ := fun k => chi k g * P.beta k

/-- The jumps across the right boundary lines. -/
noncomputable def cj (g : Grp N) : Idx N → ℂ :=
  fun k => P.B k * (1 - psi (-k.1.2)) * (chi k g - chi k (0, g.2))

/-- The increments along the right boundary lines. -/
noncomputable def Dv (g : Grp N) : Idx N → ℂ :=
  fun k => -(chi k g * cexp (-(Real.pi * I * eb k)) * P.B' k)

/-- The period lattice. -/
noncomputable def Λ : AddSubgroup (Idx N → ℂ) := AddSubgroup.closure (Set.range P.lam)

theorem lam_mem (g : Grp N) : P.lam g ∈ P.Λ := AddSubgroup.subset_closure ⟨g, rfl⟩

/-! ### The jumps are periods -/

theorem cj_eq_sum (g : Grp N) :
    P.cj g = ∑ t ∈ Finset.range g.1.val, P.lam ((t : ZMod N), g.2 - 1) := by
  funext k
  rw [Finset.sum_apply]
  have hgeom : ∀ n : ℕ, ∑ t ∈ Finset.range n, psi (k.1.1 * (t : ZMod N)) * (1 - psi k.1.1)
      = 1 - psi (k.1.1 * (n : ZMod N)) := by
    intro n
    induction n with
    | zero => simp [psi_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have : k.1.1 * ((n + 1 : ℕ) : ZMod N) = k.1.1 * (n : ZMod N) + k.1.1 := by
        push_cast
        ring
      rw [this, psi_add]
      ring
  have h1 : ∀ t : ℕ, P.lam ((t : ZMod N), g.2 - 1) k
      = psi (k.1.1 * (t : ZMod N)) * (1 - psi k.1.1)
        * (psi (k.1.2 * (g.2 - 1)) * (1 - psi k.1.2) * P.B k) := by
    intro t
    simp only [lam, beta, chi, psi_add]
    ring
  simp only [h1]
  rw [← Finset.sum_mul, hgeom, ZMod.natCast_zmod_val]
  have h2 : psi (k.1.2 * (g.2 - 1)) = psi (k.1.2 * g.2) * psi (-k.1.2) := by
    rw [← psi_add]
    congr 1
    ring
  have h3 := psi_neg_mul k.1.2
  simp only [cj, chi, psi_add, mul_zero, psi_zero, one_mul, h2]
  linear_combination (P.B k * psi (k.1.2 * g.2) * (1 - psi (k.1.1 * g.1))) * h3

theorem cj_mem (g : Grp N) : P.cj g ∈ P.Λ := by
  rw [cj_eq_sum]
  exact P.Λ.sum_mem fun t _ => P.lam_mem _

/-! ### The first relation -/

theorem sum_cj_mul_Dv (k l : Idx N) : ∑ g : Grp N, P.cj g k * P.Dv g l = 0 := by
  have h : ∀ g : Grp N, P.cj g k * P.Dv g l
      = -(P.B k * (1 - psi (-k.1.2)) * cexp (-(Real.pi * I * eb l)) * P.B' l)
        * (chi k g * chi l g - chi k (0, g.2) * chi l g) := fun g => by
    simp only [cj, Dv]
    ring
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_chi_mul_chi, sum_chi_snd_mul_chi]
  simp

theorem sum_conj_cj_mul_Dv [DecidableEq (Idx N)] (k l : Idx N) :
    ∑ g : Grp N, (starRingEnd ℂ) (P.cj g k) * P.Dv g l
      = if k = l then
          -((N : ℂ) ^ 2 * (P.B k * (1 - psi k.1.2) * cexp (-(Real.pi * I * eb k)) * P.B' k))
        else 0 := by
  have h : ∀ g : Grp N, (starRingEnd ℂ) (P.cj g k) * P.Dv g l
      = -(P.B k * (1 - psi k.1.2) * cexp (-(Real.pi * I * eb l)) * P.B' l)
        * ((starRingEnd ℂ) (chi k g) * chi l g
          - (starRingEnd ℂ) (chi k (0, g.2)) * chi l g) := fun g => by
    simp only [cj, Dv, map_mul, map_sub, map_one, Complex.conj_ofReal, ← psi_neg, neg_neg]
    ring
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_conj_chi_mul_chi,
    sum_conj_chi_snd_mul_chi, sub_zero]
  split_ifs with hkl
  · subst hkl
    ring
  · simp

theorem im_eq (z : ℂ) : ((z.im : ℝ) : ℂ) = (z - (starRingEnd ℂ) z) / (2 * I) := by
  have hI : (2 * I : ℂ) ≠ 0 := by simp
  rw [eq_div_iff hI, Complex.sub_conj]
  push_cast
  ring

/-- **Riemann's relations for the Fermat curve.** -/
theorem key (v : Idx N → ℂ) : ∑ g : Grp N, (altForm P.hw v (P.cj g) : ℝ) • P.Dv g = v := by
  classical
  funext l
  rw [Finset.sum_apply]
  have h1 : ∀ g : Grp N, ((altForm P.hw v (P.cj g) : ℝ) • P.Dv g) l
      = (∑ k, (P.hw k : ℂ) * (v k * ((starRingEnd ℂ) (P.cj g k) * P.Dv g l)
          - (starRingEnd ℂ) (v k) * (P.cj g k * P.Dv g l))) / (2 * I) := by
    intro g
    rw [Pi.smul_apply, Complex.real_smul, altForm_apply, im_eq, herm_conj, div_mul_eq_mul_div]
    congr 1
    simp only [herm, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h2 : ∀ k, ∑ g : Grp N, (P.hw k : ℂ) * (v k * ((starRingEnd ℂ) (P.cj g k) * P.Dv g l)
      - (starRingEnd ℂ) (v k) * (P.cj g k * P.Dv g l))
      = (P.hw k : ℂ) * (v k * ∑ g : Grp N, (starRingEnd ℂ) (P.cj g k) * P.Dv g l
        - (starRingEnd ℂ) (v k) * ∑ g : Grp N, P.cj g k * P.Dv g l) := by
    intro k
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [h2, sum_cj_mul_Dv, sum_conj_cj_mul_Dv, mul_zero, sub_zero, mul_ite,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- the scalar identity
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hreal : P.hw l * (N : ℝ) ^ 2 * P.B l * P.B' l * Real.sin (Real.pi * eb l) = 1 := by
    have hB := P.hB l
    have ha := sin_ea_pos l
    have hb := sin_eb_pos l
    have hrel := P.hrel l
    unfold hw
    field_simp
    linarith
  have hq : -(1 - psi l.1.2) * cexp (-(Real.pi * I * eb l)) / (2 * I)
      = ((Real.sin (Real.pi * eb l) : ℝ) : ℂ) := by
    have hq0 : cexp (Real.pi * I * eb l) ≠ 0 := Complex.exp_ne_zero _
    rw [sin_eq, psi_snd, Complex.exp_neg]
    field_simp
    ring
  calc (P.hw l : ℂ) * (v l * -((N : ℂ) ^ 2
        * (P.B l * (1 - psi l.1.2) * cexp (-(Real.pi * I * eb l)) * P.B' l))) / (2 * I)
      = v l * (((P.hw l * (N : ℝ) ^ 2 * P.B l * P.B' l : ℝ) : ℂ)
        * (-(1 - psi l.1.2) * cexp (-(Real.pi * I * eb l)) / (2 * I))) := by
        push_cast
        ring
    _ = v l := by
        rw [hq, ← Complex.ofReal_mul, hreal]
        simp

theorem total (v : Idx N → ℂ) (hv : ∀ x ∈ P.Λ, altForm P.hw v x = 0) : v = 0 := by
  rw [← P.key v]
  exact Finset.sum_eq_zero fun g _ => by rw [hv _ (P.cj_mem g), zero_smul]

end PeriodData

/-! ### Integrality of the polarization -/

/-- The sum of six characters `ζ^{r+s} − ζ^{−r−s} − ζ^r + ζ^{−r} − ζ^s + ζ^{−s}`. -/
noncomputable def Ffun (x : Grp N) : ℂ :=
  psi (x.1 + x.2) - psi (-(x.1 + x.2)) - psi x.1 + psi (-x.1) - psi x.2 + psi (-x.2)

theorem Ffun_neg (x : Grp N) : Ffun (-x) = -Ffun x := by
  simp only [Ffun, Prod.fst_neg, Prod.snd_neg, neg_neg, ← neg_add]
  ring

/-- The pairing of two general characters. -/
noncomputable def chiG (x d : Grp N) : ℂ := psi (x.1 * d.1 + x.2 * d.2)

theorem chiG_neg_neg (x d : Grp N) : chiG (-x) (-d) = chiG x d := by
  simp only [chiG, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]

/-- The index condition on a general pair. -/
def inT (x : Grp N) : Prop := 0 < x.1.val ∧ 0 < x.2.val ∧ x.1.val + x.2.val < N

instance : DecidablePred (inT (N := N)) := fun x => by
  unfold inT
  infer_instance

theorem sum_idx (f : Grp N → ℂ) :
    ∑ k : Idx N, f k.1 = ∑ x : Grp N, if inT x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter inT) (by simp [inT]) f).symm

theorem Ffun_eq_zero {x : Grp N} (h : x.1 = 0 ∨ x.2 = 0 ∨ x.1 + x.2 = 0) : Ffun x = 0 := by
  rcases h with h | h | h
  · simp only [Ffun, h, zero_add, neg_zero, psi_zero]
    ring
  · simp only [Ffun, h, add_zero, neg_zero, psi_zero]
    ring
  · have h2 : x.2 = -x.1 := (eq_neg_of_add_eq_zero_right h)
    rw [Ffun, h, neg_zero, h2, neg_neg]
    ring

theorem inT_or {x : Grp N} (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) (h3 : x.1 + x.2 ≠ 0) :
    (inT x ∧ ¬inT (-x)) ∨ (¬inT x ∧ inT (-x)) := by
  have r0 : 0 < x.1.val := (ZMod.val_pos).mpr h1
  have s0 : 0 < x.2.val := (ZMod.val_pos).mpr h2
  have rN : x.1.val < N := ZMod.val_lt _
  have sN : x.2.val < N := ZMod.val_lt _
  have hne : x.1.val + x.2.val ≠ N := by
    intro h
    apply h3
    rw [← ZMod.val_eq_zero, ZMod.val_add, h, Nat.mod_self]
  have e1 : (-x.1).val = N - x.1.val := by rw [ZMod.neg_val]; simp [h1]
  have e2 : (-x.2).val = N - x.2.val := by rw [ZMod.neg_val]; simp [h2]
  simp only [inT, Prod.fst_neg, Prod.snd_neg, e1, e2]
  omega

theorem sum_reflect (d : Grp N) :
    ∑ x : Grp N, (if inT x then Ffun x * (chiG x d - chiG x (-d)) else 0)
      = ∑ x : Grp N, Ffun x * chiG x d := by
  have h1 : ∑ x : Grp N, (if inT x then Ffun x * chiG x (-d) else 0)
      = ∑ x : Grp N, (if inT (-x) then -(Ffun x * chiG x d) else 0) := by
    refine (Fintype.sum_equiv (Equiv.neg (Grp N)) _ _ fun x => ?_).symm
    simp only [Equiv.neg_apply, Ffun_neg, chiG_neg_neg, neg_mul]
  have h2 : ∀ x : Grp N, (if inT x then Ffun x * (chiG x d - chiG x (-d)) else 0)
      = (if inT x then Ffun x * chiG x d else 0)
        - (if inT x then Ffun x * chiG x (-d) else 0) := by
    intro x
    split_ifs <;> ring
  simp only [h2, Finset.sum_sub_distrib, h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.1 = 0 ∨ x.2 = 0 ∨ x.1 + x.2 = 0
  · rw [Ffun_eq_zero h]
    simp
  · push Not at h
    rcases inT_or h.1 h.2.1 h.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha, hb]
    · simp [ha, hb]

/-- The signed count of neighbours. -/
def nbr (d : Grp N) : ℤ :=
  (if 1 + d.1 = 0 ∧ 1 + d.2 = 0 then 1 else 0) - (if d.1 - 1 = 0 ∧ d.2 - 1 = 0 then 1 else 0)
    - (if 1 + d.1 = 0 ∧ d.2 = 0 then 1 else 0) + (if d.1 - 1 = 0 ∧ d.2 = 0 then 1 else 0)
    - (if d.1 = 0 ∧ 1 + d.2 = 0 then 1 else 0) + (if d.1 = 0 ∧ d.2 - 1 = 0 then 1 else 0)

theorem sum_Ffun_mul_chiG (d : Grp N) :
    ∑ x : Grp N, Ffun x * chiG x d = (N : ℂ) ^ 2 * (nbr d : ℂ) := by
  have e1 : ∀ x : Grp N, psi (x.1 + x.2) * chiG x d
      = psi ((1 + d.1) * x.1 + (1 + d.2) * x.2) := fun x => by
    rw [chiG, ← psi_add]; congr 1; ring
  have e2 : ∀ x : Grp N, psi (-(x.1 + x.2)) * chiG x d
      = psi ((d.1 - 1) * x.1 + (d.2 - 1) * x.2) := fun x => by
    rw [chiG, ← psi_add]; congr 1; ring
  have e3 : ∀ x : Grp N, psi x.1 * chiG x d = psi ((1 + d.1) * x.1 + d.2 * x.2) := fun x => by
    rw [chiG, ← psi_add]; congr 1; ring
  have e4 : ∀ x : Grp N, psi (-x.1) * chiG x d = psi ((d.1 - 1) * x.1 + d.2 * x.2) := fun x => by
    rw [chiG, ← psi_add]; congr 1; ring
  have e5 : ∀ x : Grp N, psi x.2 * chiG x d = psi (d.1 * x.1 + (1 + d.2) * x.2) := fun x => by
    rw [chiG, ← psi_add]; congr 1; ring
  have e6 : ∀ x : Grp N, psi (-x.2) * chiG x d = psi (d.1 * x.1 + (d.2 - 1) * x.2) := fun x => by
    rw [chiG, ← psi_add]; congr 1; ring
  have hite : ∀ (c : Prop) [Decidable c], (if c then (N : ℂ) ^ 2 else 0)
      = (N : ℂ) ^ 2 * (if c then 1 else 0) := by
    intro c _
    split_ifs <;> simp
  simp only [Ffun, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [e1, e2, e3, e4, e5, e6, sum_psi]
  simp only [hite, nbr]
  push_cast
  ring

namespace PeriodData

variable (P : PeriodData N)

theorem hw_beta (k : Idx N) :
    (P.hw k : ℂ) * (P.beta k * (starRingEnd ℂ) (P.beta k)) = 2 * I * Ffun k.1 / (N : ℂ) ^ 2 := by
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = cexp (Real.pi * I * ea k) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = cexp (Real.pi * I * eb k) := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ Complex.exp_ne_zero _
  have hq0 : q ≠ 0 := hq ▸ Complex.exp_ne_zero _
  have hpq : cexp (Real.pi * I * ((ea k + eb k : ℝ) : ℂ)) = p * q := by
    rw [hp, hq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨da, hda⟩ : ∃ da : ℂ, da = p - p⁻¹ := ⟨_, rfl⟩
  obtain ⟨db, hdb⟩ : ∃ db : ℂ, db = q - q⁻¹ := ⟨_, rfl⟩
  obtain ⟨dab, hdab⟩ : ∃ dab : ℂ, dab = p * q - (p * q)⁻¹ := ⟨_, rfl⟩
  have hsa : ((Real.sin (Real.pi * ea k) : ℝ) : ℂ) = da / (2 * I) := by rw [sin_eq, ← hp, hda]
  have hsb : ((Real.sin (Real.pi * eb k) : ℝ) : ℂ) = db / (2 * I) := by rw [sin_eq, ← hq, hdb]
  have hsab : ((Real.sin (Real.pi * (ea k + eb k)) : ℝ) : ℂ) = dab / (2 * I) := by
    rw [sin_eq, hpq, hdab]
  have hI : (2 * I : ℂ) ≠ 0 := by simp
  have hda0 : da ≠ 0 := by
    intro h
    rw [h, zero_div] at hsa
    exact (sin_ea_pos k).ne' (by exact_mod_cast hsa)
  have hdb0 : db ≠ 0 := by
    intro h
    rw [h, zero_div] at hsb
    exact (sin_eb_pos k).ne' (by exact_mod_cast hsb)
  have hB0 : (P.B k : ℂ) ≠ 0 := by exact_mod_cast (P.hB k).ne'
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hA : (1 - p ^ 2) * (1 - (p ^ 2)⁻¹) = -da ^ 2 := by
    rw [hda]
    field_simp
    ring
  have hBq : (1 - q ^ 2) * (1 - (q ^ 2)⁻¹) = -db ^ 2 := by
    rw [hdb]
    field_simp
    ring
  have hF : Ffun k.1 = da * db * dab := by
    have e1 : psi (k.1.1 + k.1.2) = p ^ 2 * q ^ 2 := by rw [psi_add, psi_fst, psi_snd, hp, hq]
    have e2 : psi (-(k.1.1 + k.1.2)) = (p ^ 2 * q ^ 2)⁻¹ := by rw [psi_neg, psi_conj, e1]
    have e3 : psi (-k.1.1) = (p ^ 2)⁻¹ := by rw [psi_neg, psi_conj, psi_fst, hp]
    have e4 : psi (-k.1.2) = (q ^ 2)⁻¹ := by rw [psi_neg, psi_conj, psi_snd, hq]
    rw [Ffun, e1, e2, e3, e4, psi_fst, psi_snd, ← hp, ← hq, hda, hdb, hdab]
    field_simp
    ring
  have hbb : P.beta k * (starRingEnd ℂ) (P.beta k) = da ^ 2 * db ^ 2 * (P.B k : ℂ) ^ 2 := by
    have : (starRingEnd ℂ) (P.beta k)
        = (1 - (p ^ 2)⁻¹) * (1 - (q ^ 2)⁻¹) * P.B k := by
      rw [beta, map_mul, map_mul, map_sub, map_sub, map_one, Complex.conj_ofReal, psi_conj,
        psi_conj, psi_fst, psi_snd, ← hp, ← hq]
    rw [this, beta, psi_fst, psi_snd, ← hp, ← hq]
    linear_combination ((1 - q ^ 2) * (1 - (q ^ 2)⁻¹) * (P.B k : ℂ) ^ 2) * hA
      - da ^ 2 * (P.B k : ℂ) ^ 2 * hBq
  rw [hbb, hF, hw]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    hsa, hsb, hsab]
  field_simp

theorem herm_lam (g g' : Grp N) : herm P.hw (P.lam g) (P.lam g')
    = ∑ k, (P.hw k : ℂ) * (P.beta k * (starRingEnd ℂ) (P.beta k)) * chi k (g - g') := by
  simp only [herm, lam, map_mul, chi_sub]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `E(lam g, lam g')` is the signed count of neighbours of `g − g'`. -/
theorem altForm_lam (g g' : Grp N) : altForm P.hw (P.lam g) (P.lam g') = nbr (g - g') := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hI : (2 * I : ℂ) ≠ 0 := by simp
  have h1 : ((altForm P.hw (P.lam g) (P.lam g') : ℝ) : ℂ)
      = (∑ k : Idx N, Ffun k.1 * (chiG k.1 (g - g') - chiG k.1 (-(g - g')))) / (N : ℂ) ^ 2 := by
    rw [altForm_apply, im_eq, herm_conj, herm_lam, herm_lam, ← Finset.sum_sub_distrib,
      Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : chiG k.1 (-(g - g')) = chi k (g' - g) := by rw [neg_sub]; rfl
    have e' : chiG k.1 (g - g') = chi k (g - g') := rfl
    rw [P.hw_beta, e, e']
    field_simp
  have h2 : ((altForm P.hw (P.lam g) (P.lam g') : ℝ) : ℂ) = ((nbr (g - g') : ℤ) : ℂ) := by
    rw [h1, sum_idx (fun x => Ffun x * (chiG x (g - g') - chiG x (-(g - g')))), sum_reflect,
      sum_Ffun_mul_chiG]
    field_simp
  exact_mod_cast h2

/-- **The polarization is integral on the period lattice.** -/
theorem integral : ∀ x ∈ P.Λ, ∀ y ∈ P.Λ, ∃ m : ℤ, altForm P.hw x y = m := by
  have hgen : ∀ g : Grp N, ∀ y ∈ P.Λ, ∃ m : ℤ, altForm P.hw (P.lam g) y = m := by
    intro g y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨g', rfl⟩ := hy
      exact ⟨_, P.altForm_lam g g'⟩
    | zero => exact ⟨0, by simp⟩
    | add y y' _ _ ihy ihy' =>
      obtain ⟨m, hm⟩ := ihy
      obtain ⟨m', hm'⟩ := ihy'
      exact ⟨m + m', by rw [map_add, hm, hm']; push_cast; rfl⟩
    | neg y _ ihy =>
      obtain ⟨m, hm⟩ := ihy
      exact ⟨-m, by rw [map_neg, hm]; push_cast; rfl⟩
  intro x hx y hy
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact hgen g y hy
  | zero => exact ⟨0, by simp⟩
  | add x x' _ _ ihx ihx' =>
    obtain ⟨m, hm⟩ := ihx
    obtain ⟨m', hm'⟩ := ihx'
    exact ⟨m + m', by rw [map_add, LinearMap.add_apply, hm, hm']; push_cast; rfl⟩
  | neg x _ ihx =>
    obtain ⟨m, hm⟩ := ihx
    exact ⟨-m, by rw [map_neg, LinearMap.neg_apply, hm]; push_cast; rfl⟩

/-- **The theta function of the Fermat curve**, in the Hermitian normalization. -/
theorem exists_theta :
    ∃ (θ : (Idx N → ℂ) → ℂ) (ell : (Idx N → ℂ) → (Idx N → ℂ) →L[ℂ] ℂ),
      (∀ z, ContDiffAt ℂ ω θ z) ∧
      (∃ C : ℝ, ∀ z, ‖θ z‖ ≤ C * Real.exp (C * ‖z‖ ^ 2)) ∧
      (∃ z, θ z ≠ 0) ∧
      (∀ x ∈ P.Λ, ∃ q : ℂ, ∀ z,
        θ (z + x) = cexp (2 * Real.pi * I * (ell x z + q)) * θ z) ∧
      (∀ z, ∑ g : Grp N, ell (P.cj g) z • P.Dv g = z) ∧
      ∀ x z, ell x z = herm P.hw z x / (2 * I) := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_thetaFn_herm P.hw P.hw_pos P.Λ P.integral P.total
  refine ⟨θ, hermL P.hw, h1, h2, h3, fun x hx => ?_, fun z => ?_, hermL_apply P.hw⟩
  · obtain ⟨q, hq⟩ := h4 x hx
    exact ⟨q, fun z => by rw [hermL_apply]; exact hq z⟩
  · simp_rw [hermL_apply]
    exact sum_herm_smul P.hw P.cj P.Dv P.key z

end PeriodData

end Azurite.Fermat
