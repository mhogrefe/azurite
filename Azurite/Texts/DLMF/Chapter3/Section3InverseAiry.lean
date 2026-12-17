/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter3.Section3Inverse
public import Azurite.Texts.DLMF.Chapter9.SeriesValues
public import Azurite.Texts.DLMF.Chapter9.Section9Real
public import Azurite.Texts.DLMF.Chapter9.Section8Mono

@[expose] public section

/-!
# DLMF §3.3(v), Example: the Airy-function data

The numbers of the worked example (inverse interpolation for the first negative zero `a₁` of `Ai`),
computed from certified enclosures of `Ai` (`aiQ`, exact Maclaurin partial sums with the tail
bound) and verified rational interval arithmetic (`QI`), each checked by `decide +kernel`:

* `f_k = Ai(x_k)` at `x_k = −2.2, −2.3, −2.4` to the printed ten decimals (`dlmf_3_3_v_data`);
* `a₁ = −2.33810 7410…` (`airyZeroA_one_bounds`: a sign change of `Ai`, and the phase
  `θ(−2.3381074110) < 2π` from `θ′ = −1/(πM²)` with `M` increasing, so the zero found is the
  first); hence the digit counts of `dlmf_3_3_v_correct_digits` hold unconditionally
  (`dlmf_3_3_v_correct_digits_a1`);
* the coefficients `[f₀, f₁] x = 1.44011 1973` and `[f₀, f₁, f₂] x = 0.08865 85832` of 3.3.40
  (`dlmf_3_3_40_coeffs`);
* the second inverse step `[f₀, …, f₃] x = 1.12388 6190`, `x = −2.33810 7409`
  (`dlmf_3_3_v_second_step`);
* the direct divided differences `[x₀, x₁] f = 0.69439 04495`, `[x₀, x₁, x₂] f = −0.03007 14274`
  (printed `…275`) and, with `x₃ = −2.33934 0514`, `[x₀, …, x₃] f = −0.26608 27969` (printed
  `−0.26608 28233`) (`dlmf_3_3_v_newton_dd`; see the errata).
-/

open Set

namespace Azurite.DLMF

theorem QI.of_eq {x : ℝ} {r : ℚ} (h : x = r) : QI.Mem (r, r) x := h ▸ QI.exact r

theorem mem_aiQ_of {x : ℝ} {m : ℤ} {q K : ℕ} (hx : x = (m : ℝ) / q) (hq : 0 < q)
    (h : tailOK m q K = true) (k : ℕ) : QI.Mem (qround (aiQ m q K) k) (Airy.Ai x) :=
  hx ▸ QI.round (mem_aiQ hq h) k

/-! ### The data -/

/-- `Ai(−2.2)`. -/
def aiQ0 : ℚ × ℚ := qround (aiQ (-22) 10 25) 128
/-- `Ai(−2.3)`. -/
def aiQ1 : ℚ × ℚ := qround (aiQ (-23) 10 25) 128
/-- `Ai(−2.4)`. -/
def aiQ2 : ℚ × ℚ := qround (aiQ (-24) 10 25) 128
/-- `Ai(−2.33823 2462)`. -/
def aiQ3 : ℚ × ℚ := qround (aiQ (-2338232462) (10 ^ 9) 25) 128
/-- `Ai(−2.33934 0514)`. -/
def aiQ3' : ℚ × ℚ := qround (aiQ (-2339340514) (10 ^ 9) 25) 128

theorem mem_aiQ0 : QI.Mem aiQ0 (Airy.Ai (-2.2)) := mem_aiQ_of (by norm_num) (by norm_num) (by decide) _
theorem mem_aiQ1 : QI.Mem aiQ1 (Airy.Ai (-2.3)) := mem_aiQ_of (by norm_num) (by norm_num) (by decide) _
theorem mem_aiQ2 : QI.Mem aiQ2 (Airy.Ai (-2.4)) := mem_aiQ_of (by norm_num) (by norm_num) (by decide) _
theorem mem_aiQ3 : QI.Mem aiQ3 (Airy.Ai (-2.338232462)) :=
  mem_aiQ_of (by norm_num) (by norm_num) (by decide) _
theorem mem_aiQ3' : QI.Mem aiQ3' (Airy.Ai (-2.339340514)) :=
  mem_aiQ_of (by norm_num) (by norm_num) (by decide) _

set_option maxRecDepth 100000 in
theorem aiQ_data_check :
    qin aiQ0 (0.0961453780 - 5e-11) (0.0961453780 + 5e-11) &&
      qin aiQ1 (0.0267063331 - 5e-11) (0.0267063331 + 5e-11) &&
      qin aiQ2 (-0.0433341404 - 5e-11) (-0.0433341404 + 5e-11) = true := by
  decide +kernel

/-- **DLMF §3.3(v), Example**: `f₀ = Ai(−2.2) = 0.09614 53780`, `f₁ = Ai(−2.3) = 0.02670 63331`,
`f₂ = Ai(−2.4) = −0.04333 41404` (to ten decimals). -/
theorem dlmf_3_3_v_data :
    |Airy.Ai (-2.2) - 0.0961453780| < 5e-11 ∧ |Airy.Ai (-2.3) - 0.0267063331| < 5e-11 ∧
      |Airy.Ai (-2.4) - (-0.0433341404)| < 5e-11 := by
  have aiQ_data_check := aiQ_data_check
  simp only [Bool.and_eq_true] at aiQ_data_check
  obtain ⟨⟨h0, h1⟩, h2⟩ := aiQ_data_check
  have a := QI.of_qin mem_aiQ0 h0
  have b := QI.of_qin mem_aiQ1 h1
  have c := QI.of_qin mem_aiQ2 h2
  push_cast at a b c
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-! ### The zero `a₁` -/

set_option maxRecDepth 100000 in
theorem airyZeroA_one_check :
    qin (aiQ (-23381074110) (10 ^ 10) 25) (-1) 0 &&
      qin (aiQ (-23381074100) (10 ^ 10) 25) 0 1 &&
      qin (biQ (-23381074110) (10 ^ 10) 25) (-1) (-0.44) = true := by
  decide +kernel

/-- `θ(l) < 2π` at `l = −2.3381074110`, from `θ′ = −1/(πM²)`, `M` increasing and
`M(l)² ≥ Bi(l)² > 0.19`. -/
theorem airyTheta_lt_two_pi {l : ℝ} (hl : -2.34 ≤ l) (hl0 : l < 0) (hB : Airy.Bi l < -0.44) :
    airyTheta l < 2 * Real.pi := by
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope airyTheta
    (fun x => -1 / (Real.pi * airyM x ^ 2)) hl0
    (fun t _ => (hasDerivAt_airyTheta t).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_airyTheta t)
  rw [airyTheta_zero] at he
  have hM : airyM l < airyM ξ := airyM_strictMono hξ.1
  have hMl := airyM_pos l
  have hA : 0.19 ≤ airyM ξ ^ 2 := by
    have : airyM l ^ 2 ≤ airyM ξ ^ 2 := pow_le_pow_left₀ hMl.le hM.le 2
    rw [airyM_sq] at this
    nlinarith [sq_nonneg (Airy.Ai l)]
  have hpi := Real.pi_gt_three
  have hP : 0 < Real.pi * airyM ξ ^ 2 := by positivity
  rw [eq_div_iff (by linarith : (0 : ℝ) - l ≠ 0)] at he
  have e : airyTheta l = Real.pi / 6 + (-l) / (Real.pi * airyM ξ ^ 2) := by
    have : -1 / (Real.pi * airyM ξ ^ 2) * (0 - l) = (-l) / (Real.pi * airyM ξ ^ 2) * (-1) := by
      ring
    linarith
  have hq : (-l) / (Real.pi * airyM ξ ^ 2) < 4.2 := by
    rw [div_lt_iff₀ hP]; nlinarith
  rw [e]; linarith

/-- **`a₁ = −2.33810 7410…`**: `−2.3381074110 < a₁ < −2.3381074100`. -/
theorem airyZeroA_one_bounds : -2.3381074110 < airyZeroA 1 ∧ airyZeroA 1 < -2.3381074100 := by
  have airyZeroA_one_check := airyZeroA_one_check
  simp only [Bool.and_eq_true] at airyZeroA_one_check
  obtain ⟨⟨h0, h1⟩, h2⟩ := airyZeroA_one_check
  have el : ((-23381074110 : ℤ) : ℝ) / ((10 ^ 10 : ℕ) : ℝ) = -2.3381074110 := by norm_num
  have er : ((-23381074100 : ℤ) : ℝ) / ((10 ^ 10 : ℕ) : ℝ) = -2.3381074100 := by norm_num
  have a := QI.of_qin (mem_aiQ (by norm_num) (by decide)) h0
  have b := QI.of_qin (mem_aiQ (by norm_num) (by decide)) h1
  have c := QI.of_qin (mem_biQ (by norm_num) (by decide)) h2
  rw [el] at a c
  rw [er] at b
  push_cast at a b c
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (by norm_num : (-2.3381074110 : ℝ) ≤ -2.3381074100)
    continuous_airyAi_real.continuousOn (show (0 : ℝ) ∈ Ioo _ _ from ⟨a.2, b.1⟩)
  obtain ⟨k, hk, rfl⟩ := (airyAi_eq_zero_iff z).1 hz0
  have hθ := airyTheta_lt_two_pi (l := -2.3381074110) (by norm_num) (by norm_num) (by linarith [c.2])
  have hlt : airyTheta (airyZeroA k) < airyTheta (-2.3381074110) := airyTheta_strictAnti hz.1
  rw [(airyZeroA_spec (k := k) hk).2] at hlt
  have hk2 : (k : ℝ) < 2 := by
    have := hlt.trans hθ
    nlinarith [Real.pi_pos]
  have : k = 1 := by
    have : k < 2 := by exact_mod_cast hk2
    omega
  subst this
  exact hz

/-- `dlmf_3_3_v_correct_digits` with the certified `a₁`: `−2.33823 2462`, `−2.33810 7409` and
`−2.33810 7373` have 4, 9 and 8 correct digits. -/
theorem dlmf_3_3_v_correct_digits_a1 :
    (5e-5 ≤ |(-2.338232462 : ℝ) - airyZeroA 1| ∧ |(-2.338232462 : ℝ) - airyZeroA 1| < 5e-4) ∧
      (5e-10 ≤ |(-2.338107409 : ℝ) - airyZeroA 1| ∧
        |(-2.338107409 : ℝ) - airyZeroA 1| < 5e-9) ∧
      (5e-9 ≤ |(-2.338107373 : ℝ) - airyZeroA 1| ∧
        |(-2.338107373 : ℝ) - airyZeroA 1| < 5e-8) :=
  dlmf_3_3_v_correct_digits airyZeroA_one_bounds.1 airyZeroA_one_bounds.2.le

/-! ### The divided differences -/

/-- `[f₀, f₁] x`. -/
def invD01Q : ℚ × ℚ := qdiv ((-1 / 10 : ℚ), (-1 / 10 : ℚ)) (qsub aiQ1 aiQ0)
/-- `[f₁, f₂] x`. -/
def invD12Q : ℚ × ℚ := qdiv ((-1 / 10 : ℚ), (-1 / 10 : ℚ)) (qsub aiQ2 aiQ1)
/-- `[f₂, f₃] x`. -/
def invD23Q : ℚ × ℚ := qdiv ((61767538 / 10 ^ 9 : ℚ), (61767538 / 10 ^ 9 : ℚ)) (qsub aiQ3 aiQ2)
/-- `[f₀, f₁, f₂] x`. -/
def invD012Q : ℚ × ℚ := qdiv (qsub invD12Q invD01Q) (qsub aiQ2 aiQ0)
/-- `[f₁, f₂, f₃] x`. -/
def invD123Q : ℚ × ℚ := qdiv (qsub invD23Q invD12Q) (qsub aiQ3 aiQ1)
/-- `[f₀, …, f₃] x`. -/
def invD0123Q : ℚ × ℚ := qdiv (qsub invD123Q invD012Q) (qsub aiQ3 aiQ0)
/-- The second inverse-interpolation value `x(0)`. -/
def invXQ : ℚ × ℚ :=
  qadd (qadd (qadd ((-11 / 5 : ℚ), (-11 / 5 : ℚ)) (qmul invD01Q (qsub (0, 0) aiQ0)))
      (qmul invD012Q (qmul (qsub (0, 0) aiQ0) (qsub (0, 0) aiQ1))))
    (qmul invD0123Q (qmul (qmul (qsub (0, 0) aiQ0) (qsub (0, 0) aiQ1)) (qsub (0, 0) aiQ2)))

/-- `[x₀, x₁] f`. -/
def dirD01Q : ℚ × ℚ := qdiv (qsub aiQ1 aiQ0) ((-1 / 10 : ℚ), (-1 / 10 : ℚ))
/-- `[x₁, x₂] f`. -/
def dirD12Q : ℚ × ℚ := qdiv (qsub aiQ2 aiQ1) ((-1 / 10 : ℚ), (-1 / 10 : ℚ))
/-- `[x₂, x₃] f` with `x₃ = −2.33934 0514`. -/
def dirD23Q : ℚ × ℚ := qdiv (qsub aiQ3' aiQ2) ((60659486 / 10 ^ 9 : ℚ), (60659486 / 10 ^ 9 : ℚ))
/-- `[x₀, x₁, x₂] f`. -/
def dirD012Q : ℚ × ℚ := qdiv (qsub dirD12Q dirD01Q) ((-1 / 5 : ℚ), (-1 / 5 : ℚ))
/-- `[x₁, x₂, x₃] f`. -/
def dirD123Q : ℚ × ℚ := qdiv (qsub dirD23Q dirD12Q) ((-39340514 / 10 ^ 9 : ℚ), (-39340514 / 10 ^ 9 : ℚ))
/-- `[x₀, …, x₃] f`. -/
def dirD0123Q : ℚ × ℚ :=
  qdiv (qsub dirD123Q dirD012Q) ((-139340514 / 10 ^ 9 : ℚ), (-139340514 / 10 ^ 9 : ℚ))

set_option maxRecDepth 100000 in
theorem dd_ok_check :
    qok (qsub aiQ1 aiQ0) && qok (qsub aiQ2 aiQ1) && qok (qsub aiQ3 aiQ2) &&
      qok (qsub aiQ2 aiQ0) && qok (qsub aiQ3 aiQ1) && qok (qsub aiQ3 aiQ0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dd_inv_check :
    qin invD01Q (1.440111973 - 5e-10) (1.440111973 + 5e-10) &&
      qin invD012Q (0.0886585832 - 5e-11) (0.0886585832 + 5e-11) &&
      qin invD0123Q (1.123886190 - 5e-10) (1.123886190 + 5e-10) &&
      qin invXQ (-2.338107409 - 5e-10) (-2.338107409 + 5e-10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dd_dir_check :
    qin dirD01Q (0.6943904495 - 5e-11) (0.6943904495 + 5e-11) &&
      qin dirD012Q (-0.0300714274 - 5e-11) (-0.0300714274 + 5e-11) &&
      qin dirD0123Q (-0.2660827969 - 5e-11) (-0.2660827969 + 5e-11) = true := by
  decide +kernel

/-- **DLMF 3.3.40**: the coefficients of the inverse interpolation polynomial are the divided
differences `[f₀, f₁] x = 1.44011 1973` and `[f₀, f₁, f₂] x = 0.08865 85832` of the data
`(f_k, x_k)`, `f_k = Ai(x_k)` (to the printed digits). -/
theorem dlmf_3_3_40_coeffs :
    |(-2.3 - (-2.2)) / (Airy.Ai (-2.3) - Airy.Ai (-2.2)) - 1.440111973| < 5e-10 ∧
      |((-2.4 - (-2.3)) / (Airy.Ai (-2.4) - Airy.Ai (-2.3)) -
          (-2.3 - (-2.2)) / (Airy.Ai (-2.3) - Airy.Ai (-2.2))) /
        (Airy.Ai (-2.4) - Airy.Ai (-2.2)) - 0.0886585832| < 5e-11 := by
  have dd_ok_check := dd_ok_check
  have dd_inv_check := dd_inv_check
  simp only [Bool.and_eq_true] at dd_ok_check dd_inv_check
  obtain ⟨⟨⟨⟨⟨k10, k21⟩, k32⟩, k20⟩, k31⟩, k30⟩ := dd_ok_check
  obtain ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩ := dd_inv_check
  have c1 : QI.Mem ((-1 / 10 : ℚ), (-1 / 10 : ℚ)) ((-2.3 : ℝ) - (-2.2)) := QI.of_eq (by norm_num)
  have c2 : QI.Mem ((-1 / 10 : ℚ), (-1 / 10 : ℚ)) ((-2.4 : ℝ) - (-2.3)) := QI.of_eq (by norm_num)
  have m01 := QI.div c1 (QI.sub mem_aiQ1 mem_aiQ0) k10
  have m12 := QI.div c2 (QI.sub mem_aiQ2 mem_aiQ1) k21
  have m012 := QI.div (QI.sub m12 m01) (QI.sub mem_aiQ2 mem_aiQ0) k20
  have a := QI.of_qin m01 i1
  have b := QI.of_qin m012 i2
  push_cast at a b
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **DLMF §3.3(v), the second inverse step**: with `x₃ = −2.33823 2462` and `f₃ = Ai(x₃)`,
`[f₀, f₁, f₂, f₃] x = 1.12388 6190`, and the cubic inverse interpolant at `f = 0` gives
`x = −2.33810 7409` (to the printed digits). -/
theorem dlmf_3_3_v_second_step :
    let d01 := (-2.3 - (-2.2)) / (Airy.Ai (-2.3) - Airy.Ai (-2.2))
    let d12 := (-2.4 - (-2.3)) / (Airy.Ai (-2.4) - Airy.Ai (-2.3))
    let d23 := (-2.338232462 - (-2.4)) / (Airy.Ai (-2.338232462) - Airy.Ai (-2.4))
    let d012 := (d12 - d01) / (Airy.Ai (-2.4) - Airy.Ai (-2.2))
    let d123 := (d23 - d12) / (Airy.Ai (-2.338232462) - Airy.Ai (-2.3))
    let d0123 := (d123 - d012) / (Airy.Ai (-2.338232462) - Airy.Ai (-2.2))
    |d0123 - 1.123886190| < 5e-10 ∧
      |(-2.2 + d01 * (0 - Airy.Ai (-2.2)) + d012 * ((0 - Airy.Ai (-2.2)) * (0 - Airy.Ai (-2.3))) +
          d0123 * ((0 - Airy.Ai (-2.2)) * (0 - Airy.Ai (-2.3)) * (0 - Airy.Ai (-2.4)))) -
        (-2.338107409)| < 5e-10 := by
  intro d01 d12 d23 d012 d123 d0123
  have dd_ok_check := dd_ok_check
  have dd_inv_check := dd_inv_check
  simp only [Bool.and_eq_true] at dd_ok_check dd_inv_check
  obtain ⟨⟨⟨⟨⟨k10, k21⟩, k32⟩, k20⟩, k31⟩, k30⟩ := dd_ok_check
  obtain ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩ := dd_inv_check
  have c1 : QI.Mem ((-1 / 10 : ℚ), (-1 / 10 : ℚ)) ((-2.3 : ℝ) - (-2.2)) := QI.of_eq (by norm_num)
  have c2 : QI.Mem ((-1 / 10 : ℚ), (-1 / 10 : ℚ)) ((-2.4 : ℝ) - (-2.3)) := QI.of_eq (by norm_num)
  have c3 : QI.Mem ((61767538 / 10 ^ 9 : ℚ), (61767538 / 10 ^ 9 : ℚ))
      ((-2.338232462 : ℝ) - (-2.4)) := QI.of_eq (by norm_num)
  have z : QI.Mem ((0 : ℚ), (0 : ℚ)) (0 : ℝ) := QI.of_eq (by norm_num)
  have x0 : QI.Mem ((-11 / 5 : ℚ), (-11 / 5 : ℚ)) (-2.2 : ℝ) := QI.of_eq (by norm_num)
  have m01 : QI.Mem invD01Q d01 := QI.div c1 (QI.sub mem_aiQ1 mem_aiQ0) k10
  have m12 : QI.Mem invD12Q d12 := QI.div c2 (QI.sub mem_aiQ2 mem_aiQ1) k21
  have m23 : QI.Mem invD23Q d23 := QI.div c3 (QI.sub mem_aiQ3 mem_aiQ2) k32
  have m012 : QI.Mem invD012Q d012 := QI.div (QI.sub m12 m01) (QI.sub mem_aiQ2 mem_aiQ0) k20
  have m123 : QI.Mem invD123Q d123 := QI.div (QI.sub m23 m12) (QI.sub mem_aiQ3 mem_aiQ1) k31
  have m0123 : QI.Mem invD0123Q d0123 :=
    QI.div (QI.sub m123 m012) (QI.sub mem_aiQ3 mem_aiQ0) k30
  have mx : QI.Mem invXQ _ :=
    QI.add (QI.add (QI.add x0 (QI.mul m01 (QI.sub z mem_aiQ0)))
      (QI.mul m012 (QI.mul (QI.sub z mem_aiQ0) (QI.sub z mem_aiQ1))))
      (QI.mul m0123 (QI.mul (QI.mul (QI.sub z mem_aiQ0) (QI.sub z mem_aiQ1)) (QI.sub z mem_aiQ2)))
  have a := QI.of_qin m0123 i3
  have b := QI.of_qin mx i4
  push_cast at a b
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **DLMF §3.3(v), the direct divided differences** (Newton's formula 3.3.38 for `Ai`):
`[x₀, x₁] f = 0.69439 04495`, `[x₀, x₁, x₂] f = −0.03007 14274` (DLMF prints `−0.03007 14275` in
3.3.41) and, with `x₃ = −2.33934 0514`, `[x₀, x₁, x₂, x₃] f = −0.26608 27969` (DLMF prints
`−0.26608 28233`); see the errata. -/
theorem dlmf_3_3_v_newton_dd :
    let e01 := (Airy.Ai (-2.3) - Airy.Ai (-2.2)) / (-2.3 - (-2.2))
    let e12 := (Airy.Ai (-2.4) - Airy.Ai (-2.3)) / (-2.4 - (-2.3))
    let e23 := (Airy.Ai (-2.339340514) - Airy.Ai (-2.4)) / (-2.339340514 - (-2.4))
    let e012 := (e12 - e01) / (-2.4 - (-2.2))
    let e123 := (e23 - e12) / (-2.339340514 - (-2.3))
    let e0123 := (e123 - e012) / (-2.339340514 - (-2.2))
    |e01 - 0.6943904495| < 5e-11 ∧ |e012 - (-0.0300714274)| < 5e-11 ∧
      |e0123 - (-0.2660827969)| < 5e-11 := by
  intro e01 e12 e23 e012 e123 e0123
  have dd_dir_check := dd_dir_check
  simp only [Bool.and_eq_true] at dd_dir_check
  obtain ⟨⟨i1, i2⟩, i3⟩ := dd_dir_check
  have ok : ∀ r : ℚ, r ≠ 0 → qok (r, r) = true := by
    intro r hr
    unfold qok
    rcases lt_or_gt_of_ne hr with h | h <;> simp [h]
  have c1 : QI.Mem ((-1 / 10 : ℚ), (-1 / 10 : ℚ)) ((-2.3 : ℝ) - (-2.2)) := QI.of_eq (by norm_num)
  have c2 : QI.Mem ((-1 / 10 : ℚ), (-1 / 10 : ℚ)) ((-2.4 : ℝ) - (-2.3)) := QI.of_eq (by norm_num)
  have c3 : QI.Mem ((60659486 / 10 ^ 9 : ℚ), (60659486 / 10 ^ 9 : ℚ))
      ((-2.339340514 : ℝ) - (-2.4)) := QI.of_eq (by norm_num)
  have c02 : QI.Mem ((-1 / 5 : ℚ), (-1 / 5 : ℚ)) ((-2.4 : ℝ) - (-2.2)) := QI.of_eq (by norm_num)
  have c13 : QI.Mem ((-39340514 / 10 ^ 9 : ℚ), (-39340514 / 10 ^ 9 : ℚ))
      ((-2.339340514 : ℝ) - (-2.3)) := QI.of_eq (by norm_num)
  have c03 : QI.Mem ((-139340514 / 10 ^ 9 : ℚ), (-139340514 / 10 ^ 9 : ℚ))
      ((-2.339340514 : ℝ) - (-2.2)) := QI.of_eq (by norm_num)
  have m01 : QI.Mem dirD01Q e01 := QI.div (QI.sub mem_aiQ1 mem_aiQ0) c1 (ok _ (by norm_num))
  have m12 : QI.Mem dirD12Q e12 := QI.div (QI.sub mem_aiQ2 mem_aiQ1) c2 (ok _ (by norm_num))
  have m23 : QI.Mem dirD23Q e23 := QI.div (QI.sub mem_aiQ3' mem_aiQ2) c3 (ok _ (by norm_num))
  have m012 : QI.Mem dirD012Q e012 := QI.div (QI.sub m12 m01) c02 (ok _ (by norm_num))
  have m123 : QI.Mem dirD123Q e123 := QI.div (QI.sub m23 m12) c13 (ok _ (by norm_num))
  have m0123 : QI.Mem dirD0123Q e0123 := QI.div (QI.sub m123 m012) c03 (ok _ (by norm_num))
  have a := QI.of_qin m01 i1
  have b := QI.of_qin m012 i2
  have c := QI.of_qin m0123 i3
  push_cast at a b c
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end Azurite.DLMF
