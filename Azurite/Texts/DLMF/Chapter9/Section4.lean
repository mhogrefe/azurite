/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section2

@[expose] public section

/-!
# DLMF §9.4: Maclaurin series

`Ai`, `Bi` are defined in `Section2.lean` from the two entire solutions `f`, `g` of `w″ = zw`
(`airyF`, `airyG`), as `w(0) f + w′(0) g`. This file states the series in DLMF's form, with the
coefficients `1·4⋯(3k − 2)/(3k)!`, `2·5⋯(3k − 1)/(3k + 1)!`, … (`airyProd a k = ∏_{j<k} (3j + a)`),
for all `z ∈ ℂ`:

* **9.4.1**, **9.4.3** (`dlmf_9_4_1`, `dlmf_9_4_3`): `w(z) = w(0) f(z) + w′(0) g(z)` for
  `w = Ai, Bi`, with `f(z) = ∑ 1·4⋯(3k − 2) z^{3k}/(3k)!`, `g(z) = ∑ 2·5⋯(3k − 1) z^{3k+1}/(3k + 1)!`.
* **9.4.2**, **9.4.4** (`dlmf_9_4_2`, `dlmf_9_4_4`): `w′(z) = w′(0) g′(z) + w(0) f′(z)`, with
  `g′(z) = ∑ 2·5⋯(3k − 1) z^{3k}/(3k)!`, `f′(z) = ∑ 1·4⋯(3k + 1) z^{3k+2}/(3k + 2)!`.
-/

open Complex Finset
open scoped Nat

namespace Azurite.DLMF

/-- `airyProd a k = ∏_{j<k} (3j + a)`: `1·4⋯(3k − 2)` for `a = 1`, `2·5⋯(3k − 1)` for `a = 2`. -/
def airyProd (a k : ℕ) : ℕ := ∏ j ∈ range k, (3 * j + a)

theorem airyProd_pos {a : ℕ} (ha : 0 < a) (k : ℕ) : 0 < airyProd a k :=
  prod_pos fun j _ => by omega

theorem fDen_mul_airyProd (k : ℕ) : Airy.fDen k * airyProd 1 k = (3 * k)! := by
  induction k with
  | zero => simp [Airy.fDen, airyProd]
  | succ k ih =>
    rw [Airy.fDen_succ, airyProd, prod_range_succ, ← airyProd,
      show 3 * (k + 1) = 3 * k + 2 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, ← ih]
    ring

theorem gDen_mul_airyProd (k : ℕ) : Airy.gDen k * airyProd 2 k = (3 * k + 1)! := by
  induction k with
  | zero => simp [Airy.gDen, airyProd]
  | succ k ih =>
    rw [Airy.gDen_succ, airyProd, prod_range_succ, ← airyProd,
      show 3 * (k + 1) + 1 = 3 * k + 1 + 2 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, ← ih]
    ring

theorem airyFTerm_eq (z : ℂ) (k : ℕ) :
    airyFTerm z k = (airyProd 1 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k) := by
  have h := fDen_mul_airyProd k
  have hd : (Airy.fDen k : ℂ) ≠ 0 := by exact_mod_cast (Airy.fDen_pos k).ne'
  have hp : (airyProd 1 k : ℂ) ≠ 0 := by exact_mod_cast (airyProd_pos (by norm_num) k).ne'
  rw [airyFTerm, ← h]
  push_cast
  field_simp

theorem airyGTerm_eq (z : ℂ) (k : ℕ) :
    airyGTerm z k = (airyProd 2 k : ℂ) / ((3 * k + 1)! : ℂ) * z ^ (3 * k + 1) := by
  have h := gDen_mul_airyProd k
  have hd : (Airy.gDen k : ℂ) ≠ 0 := by exact_mod_cast (Airy.gDen_pos k).ne'
  have hp : (airyProd 2 k : ℂ) ≠ 0 := by exact_mod_cast (airyProd_pos (by norm_num) k).ne'
  rw [airyGTerm, ← h]
  push_cast
  field_simp

theorem airyFDTerm_succ_eq (z : ℂ) (k : ℕ) :
    airyFDTerm z (k + 1) = (airyProd 1 (k + 1) : ℂ) / ((3 * k + 2)! : ℂ) * z ^ (3 * k + 2) := by
  have h := fDen_mul_airyProd k
  have hd : (Airy.fDen k : ℂ) ≠ 0 := by exact_mod_cast (Airy.fDen_pos k).ne'
  have hp : (airyProd 1 k : ℂ) ≠ 0 := by exact_mod_cast (airyProd_pos (by norm_num) k).ne'
  have hf : ((3 * k + 2)! : ℂ) = (Airy.fDen k : ℂ) * (airyProd 1 k : ℂ) * (3 * k + 1) * (3 * k + 2) := by
    rw [show 3 * k + 2 = 3 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, ← h]
    push_cast; ring
  have h1 : (3 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 1 ≠ 0)
  have h2 : (3 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 2 ≠ 0)
  have h3 : (3 * (k : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 3 ≠ 0)
  rw [airyFDTerm, airyProd, prod_range_succ, ← airyProd, hf, Airy.fDen_succ,
    show 3 * (k + 1) - 1 = 3 * k + 2 by omega, show 3 * (k + 1) = 3 * k + 3 by ring]
  push_cast
  field_simp

theorem airyGDTerm_eq (z : ℂ) (k : ℕ) :
    airyGDTerm z k = (airyProd 2 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k) := by
  have h := gDen_mul_airyProd k
  have hd : (Airy.gDen k : ℂ) ≠ 0 := by exact_mod_cast (Airy.gDen_pos k).ne'
  have hk : ((3 * k)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf : ((3 * k + 1)! : ℂ) = (3 * k + 1) * ((3 * k)! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h' : (Airy.gDen k : ℂ) * (airyProd 2 k : ℂ) = ((3 * k + 1)! : ℂ) := by exact_mod_cast h
  rw [hf] at h'
  rw [airyGDTerm, div_mul_eq_mul_div, div_eq_div_iff hd hk]
  push_cast
  linear_combination (-(z ^ (3 * k))) * h'

/-- `f(z) = ∑ 1·4⋯(3k − 2) z^{3k}/(3k)!`. -/
theorem hasSum_airyF (z : ℂ) :
    HasSum (fun k => (airyProd 1 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k)) (airyF z) := by
  have e : (fun k => (airyProd 1 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k)) = airyFTerm z :=
    funext fun k => (airyFTerm_eq z k).symm
  rw [e]
  exact (summable_airyFTerm z).hasSum

/-- `g(z) = ∑ 2·5⋯(3k − 1) z^{3k+1}/(3k + 1)!`. -/
theorem hasSum_airyG (z : ℂ) :
    HasSum (fun k => (airyProd 2 k : ℂ) / ((3 * k + 1)! : ℂ) * z ^ (3 * k + 1)) (airyG z) := by
  have e : (fun k => (airyProd 2 k : ℂ) / ((3 * k + 1)! : ℂ) * z ^ (3 * k + 1)) = airyGTerm z :=
    funext fun k => (airyGTerm_eq z k).symm
  rw [e]
  exact (summable_airyGTerm z).hasSum

/-- `g′(z) = ∑ 2·5⋯(3k − 1) z^{3k}/(3k)!`. -/
theorem hasSum_airyGD (z : ℂ) :
    HasSum (fun k => (airyProd 2 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k)) (airyGD z) := by
  have hs := (hasDerivAt_tsum_of_norm_le hasDerivAt_airyGTerm Airy.summable_gTerm
    (fun _ k _ hw => norm_airyGTerm_le hw k) z).1
  have e : (fun k => (airyProd 2 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k)) =
      fun k => airyGDTerm z k := funext fun k => (airyGDTerm_eq z k).symm
  rw [e]
  exact hs.hasSum

/-- `f′(z) = ∑ 1·4⋯(3k + 1) z^{3k+2}/(3k + 2)!`. -/
theorem hasSum_airyFD (z : ℂ) :
    HasSum (fun k => (airyProd 1 (k + 1) : ℂ) / ((3 * k + 2)! : ℂ) * z ^ (3 * k + 2))
      (airyFD z) := by
  have hs := (hasDerivAt_tsum_of_norm_le hasDerivAt_airyFTerm Airy.summable_fTerm
    (fun _ k _ hw => norm_airyFTerm_le hw k) z).1
  have h := (hasSum_nat_add_iff' 1).2 (hs.hasSum : HasSum (fun k => airyFDTerm z k) (airyFD z))
  have h0 : airyFDTerm z 0 = 0 := by simp [airyFDTerm]
  simp only [range_one, sum_singleton, h0, sub_zero] at h
  have e : (fun k => (airyProd 1 (k + 1) : ℂ) / ((3 * k + 2)! : ℂ) * z ^ (3 * k + 2)) =
      fun k => airyFDTerm z (k + 1) := funext fun k => (airyFDTerm_succ_eq z k).symm
  rw [e]
  exact h

/-- **DLMF 9.4.1**: `Ai(z) = Ai(0)(1 + z³/3! + 1·4z⁶/6! + ⋯) + Ai′(0)(z + 2z⁴/4! + 2·5z⁷/7! + ⋯)`. -/
theorem dlmf_9_4_1 (z : ℂ) :
    HasSum (fun k => airyAi 0 * ((airyProd 1 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k)) +
      airyAiD 0 * ((airyProd 2 k : ℂ) / ((3 * k + 1)! : ℂ) * z ^ (3 * k + 1))) (airyAi z) := by
  have h := ((hasSum_airyF z).mul_left (airyAi 0)).add ((hasSum_airyG z).mul_left (airyAiD 0))
  convert h using 1
  simp [airyAi, airyAiD]
  ring

/-- **DLMF 9.4.2**: `Ai′(z) = Ai′(0)(1 + 2z³/3! + 2·5z⁶/6! + ⋯) + Ai(0)(z²/2! + 1·4z⁵/5! + ⋯)`. -/
theorem dlmf_9_4_2 (z : ℂ) :
    HasSum (fun k => airyAiD 0 * ((airyProd 2 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k)) +
      airyAi 0 * ((airyProd 1 (k + 1) : ℂ) / ((3 * k + 2)! : ℂ) * z ^ (3 * k + 2)))
      (airyAiD z) := by
  have h := ((hasSum_airyGD z).mul_left (airyAiD 0)).add ((hasSum_airyFD z).mul_left (airyAi 0))
  convert h using 1
  simp [airyAi, airyAiD]
  ring

/-- **DLMF 9.4.3**: `Bi(z) = Bi(0)(1 + z³/3! + ⋯) + Bi′(0)(z + 2z⁴/4! + ⋯)`. -/
theorem dlmf_9_4_3 (z : ℂ) :
    HasSum (fun k => airyBi 0 * ((airyProd 1 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k)) +
      airyBiD 0 * ((airyProd 2 k : ℂ) / ((3 * k + 1)! : ℂ) * z ^ (3 * k + 1))) (airyBi z) := by
  have h := ((hasSum_airyF z).mul_left (airyBi 0)).add ((hasSum_airyG z).mul_left (airyBiD 0))
  convert h using 1
  simp [airyBi, airyBiD]
  ring

/-- **DLMF 9.4.4**: `Bi′(z) = Bi′(0)(1 + 2z³/3! + ⋯) + Bi(0)(z²/2! + 1·4z⁵/5! + ⋯)`. -/
theorem dlmf_9_4_4 (z : ℂ) :
    HasSum (fun k => airyBiD 0 * ((airyProd 2 k : ℂ) / ((3 * k)! : ℂ) * z ^ (3 * k)) +
      airyBi 0 * ((airyProd 1 (k + 1) : ℂ) / ((3 * k + 2)! : ℂ) * z ^ (3 * k + 2)))
      (airyBiD z) := by
  have h := ((hasSum_airyGD z).mul_left (airyBiD 0)).add ((hasSum_airyFD z).mul_left (airyBi 0))
  convert h using 1
  simp [airyBi, airyBiD]
  ring

end Azurite.DLMF
