/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section7NumSatPair
public import Azurite.Texts.DLMF.Chapter10.Section26
public import Azurite.Texts.DLMF.Chapter10.Section28
public import Azurite.Texts.DLMF.Chapter10.Section40

@[expose] public section

/-!
# DLMF Tables 10.2.1 and 10.25.1: numerically satisfactory pairs

The tables list, for `ℜν ≥ 0`, pairs of solutions of Bessel's equation (10.2.1) and of the modified equation (10.25.1) and the regions where
they are numerically satisfactory. A pair is tested at the two singularities `z = 0` and `z = ∞` within the closed sector `a ≤ ph z ≤ b`
of the table (`NumSat`, §2.7(iv)): `A(w₁, w₁′) + B(w₂, w₂′)` suffers no severe cancellation, for any `(A, B) ≠ (0, 0)`. Everything is on the
Riemann surface of the logarithm, `z = e^w`. The derivative is `z d/dz = d/dw` near `0` (`jetZ`) and `d/dz` near `∞` (`jetI`).

* `dlmf_table_10_25_1`: `I_ν(z), K_ν(z)` for `|ph z| ≤ ½π`; `I_ν(z), K_ν(ze^{∓πi})` for `½π ≤ ±ph z ≤ 3π/2`.
* `dlmf_table_10_2_1`: `J_ν(x), Y_ν(x)` for `0 < x < ∞`; `J_ν(z), Y_ν(z)` near `0` in `|ph z| ≤ π`; `J_ν(z), H⁽¹⁾_ν(z)` for `0 ≤ ph z ≤ π`;
  `J_ν(z), H⁽²⁾_ν(z)` for `−π ≤ ph z ≤ 0`; `H⁽¹⁾_ν(z), H⁽²⁾_ν(z)` near `∞` in `|ph z| ≤ π`.

At `0` the Wronskian is constant and `(I_ν, zI_ν′)` is bounded; at `∞`, `K_ν(z)` and `K_ν(ze^{∓πi})` have the limiting directions `(1, −1)`
and `(1, 1)` (`numSat_of_directions`), and all other solutions are combinations of these.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `(f, z df/dz)`, `z = e^w`. -/
noncomputable def jetZ (f : ℂ → ℂ) (w : ℂ) : ℂ × ℂ := (f w, deriv f w)

/-- `(f, df/dz)`, `z = e^w`. -/
noncomputable def jetI (f : ℂ → ℂ) (w : ℂ) : ℂ × ℂ := (f w, cexp (-w) * deriv f w)

/-- `z → 0` in `a ≤ ph z ≤ b`. -/
def sectorZero (a b : ℝ) : Filter ℂ := comap re atBot ⊓ 𝓟 {w | a ≤ w.im ∧ w.im ≤ b}

/-- `z → ∞` in `a ≤ ph z ≤ b`. -/
def sectorInf (a b : ℝ) : Filter ℂ := comap re atTop ⊓ 𝓟 {w | a ≤ w.im ∧ w.im ≤ b}

/-- `f`, `g` is numerically satisfactory near `z = 0` in the sector `a ≤ ph z ≤ b`. -/
def NumSatZero (a b : ℝ) (f g : ℂ → ℂ) : Prop := NumSat (sectorZero a b) (jetZ f) (jetZ g)

/-- `f`, `g` is numerically satisfactory near `z = ∞` in the sector `a ≤ ph z ≤ b`. -/
def NumSatInf (a b : ℝ) (f g : ℂ → ℂ) : Prop := NumSat (sectorInf a b) (jetI f) (jetI g)

theorem tendsto_shift_logSector (l : Filter ℝ) (a b s : ℝ) :
    Tendsto (fun w : ℂ => w + s * I) (comap re l ⊓ 𝓟 {w | a ≤ w.im ∧ w.im ≤ b}) (comap re l ⊓ 𝓟 {w | a + s ≤ w.im ∧ w.im ≤ b + s}) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · refine (tendsto_comap.mono_left inf_le_left).congr fun w => ?_
    simp
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    have e : (w + s * I).im = w.im + s := by simp
    exact ⟨by rw [e]; linarith [hw.1], by rw [e]; linarith [hw.2]⟩

theorem jetZ_shift (f : ℂ → ℂ) (s w : ℂ) : jetZ (fun w => f (w + s)) w = jetZ f (w + s) := by
  rw [jetZ, jetZ, deriv_comp_add_const]

theorem jetI_shift (f : ℂ → ℂ) (s w : ℂ) : (jetI (fun w => f (w + s)) w).1 = (jetI f (w + s)).1 ∧
    (jetI (fun w => f (w + s)) w).2 = cexp s * (jetI f (w + s)).2 := by
  refine ⟨rfl, ?_⟩
  simp only [jetI]
  rw [deriv_comp_add_const, neg_add, Complex.exp_add, ← mul_assoc, mul_left_comm (cexp s), ← Complex.exp_add s, add_neg_cancel, Complex.exp_zero,
    mul_one]

theorem jetZ_comb {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (α β : ℂ) (w : ℂ) :
    jetZ (fun w => α * f w + β * g w) w = α • jetZ f w + β • jetZ g w := by
  have : deriv (fun w => α * f w + β * g w) w = α * deriv f w + β * deriv g w :=
    (((hf w).hasDerivAt.const_mul α).add ((hg w).hasDerivAt.const_mul β)).deriv
  ext <;> simp [jetZ, this]

theorem jetI_comb {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (α β : ℂ) (w : ℂ) :
    jetI (fun w => α * f w + β * g w) w = α • jetI f w + β • jetI g w := by
  have : deriv (fun w => α * f w + β * g w) w = α * deriv f w + β * deriv g w :=
    (((hf w).hasDerivAt.const_mul α).add ((hg w).hasDerivAt.const_mul β)).deriv
  ext
  · simp [jetI]
  · simp only [jetI, this, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

/-- Rotation of the last component by a number of modulus `1`: the test does not change under `z → ze^{is}`. -/
theorem NumSat.twist {α : Type*} {l : Filter α} {u v u' v' : α → ℂ × ℂ} {ω : ℂ} (hω : ‖ω‖ = 1) (h : NumSat l u v)
    (hu : ∀ x, u' x = ((u x).1, ω * (u x).2)) (hv : ∀ x, v' x = ((v x).1, ω * (v x).2)) : NumSat l u' v' := fun A B hAB => by
  have hn (p : ℂ × ℂ) : ‖((p.1, ω * p.2) : ℂ × ℂ)‖ = ‖p‖ := by simp [Prod.norm_def, hω]
  obtain ⟨c, hc, he⟩ := h A B hAB
  refine ⟨c, hc, he.mono fun x hx => ?_⟩
  have e : A • u' x + B • v' x = ((A • u x + B • v x).1, ω * (A • u x + B • v x).2) := by
    rw [hu, hv]; ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  rw [e, hn, norm_smul, norm_smul, hu, hv, hn, hn, ← norm_smul, ← norm_smul]; exact hx

/-- Rotation of the sector. -/
theorem NumSatZero.shift {a b : ℝ} {f g : ℂ → ℂ} (h : NumSatZero a b f g) (s : ℝ) :
    NumSatZero (a - s) (b - s) (fun w => f (w + s * I)) (fun w => g (w + s * I)) := by
  have ht := tendsto_shift_logSector atBot (a - s) (b - s) s
  rw [sub_add_cancel, sub_add_cancel] at ht
  exact (h.comp ht).congr' (Eventually.of_forall fun w => (jetZ_shift f _ w).symm) (Eventually.of_forall fun w => (jetZ_shift g _ w).symm)

theorem NumSatInf.shift {a b : ℝ} {f g : ℂ → ℂ} (h : NumSatInf a b f g) (s : ℝ) :
    NumSatInf (a - s) (b - s) (fun w => f (w + s * I)) (fun w => g (w + s * I)) := by
  have ht := tendsto_shift_logSector atTop (a - s) (b - s) s
  rw [sub_add_cancel, sub_add_cancel] at ht
  refine (h.comp ht).twist (ω := cexp (s * I)) (norm_exp_ofReal_mul_I s) (fun w => ?_) fun w => ?_
  · obtain ⟨e1, e2⟩ := jetI_shift f (s * I) w; exact Prod.ext e1 e2
  · obtain ⟨e1, e2⟩ := jetI_shift g (s * I) w; exact Prod.ext e1 e2

/-- Nonzero constant factors. -/
theorem NumSat.const_smul {α : Type*} {l : Filter α} {u v : α → ℂ × ℂ} (h : NumSat l u v) {κ γ : ℂ} (hκ : κ ≠ 0) (hγ : γ ≠ 0) :
    NumSat l (fun x => κ • u x) (fun x => γ • v x) := fun A B hAB => by
  obtain ⟨c, hc, he⟩ := h (A * κ) (B * γ) (hAB.imp (mul_ne_zero · hκ) (mul_ne_zero · hγ))
  exact ⟨c, hc, he.mono fun x hx => by simpa only [smul_smul] using hx⟩

theorem jetZ_const_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (κ w : ℂ) : jetZ (fun w => κ * f w) w = κ • jetZ f w := by
  ext <;> simp [jetZ, deriv_const_mul _ (hf w)]

theorem jetI_const_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (κ w : ℂ) : jetI (fun w => κ * f w) w = κ • jetI f w := by
  ext
  · simp [jetI]
  · simp only [jetI, deriv_const_mul _ (hf w), Prod.smul_snd, smul_eq_mul]; ring

theorem NumSatZero.const_mul {a b : ℝ} {f g : ℂ → ℂ} (h : NumSatZero a b f g) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {κ γ : ℂ}
    (hκ : κ ≠ 0) (hγ : γ ≠ 0) : NumSatZero a b (fun w => κ * f w) (fun w => γ * g w) :=
  (NumSat.const_smul h hκ hγ).congr' (Eventually.of_forall fun w => (jetZ_const_mul hf κ w).symm)
    (Eventually.of_forall fun w => (jetZ_const_mul hg γ w).symm)

theorem NumSatInf.const_mul {a b : ℝ} {f g : ℂ → ℂ} (h : NumSatInf a b f g) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {κ γ : ℂ}
    (hκ : κ ≠ 0) (hγ : γ ≠ 0) : NumSatInf a b (fun w => κ * f w) (fun w => γ * g w) :=
  (NumSat.const_smul h hκ hγ).congr' (Eventually.of_forall fun w => (jetI_const_mul hf κ w).symm)
    (Eventually.of_forall fun w => (jetI_const_mul hg γ w).symm)

/-! ### `I_ν`, `K_ν` at `0` -/

/-- `I_ν z K_ν′ − z I_ν′ K_ν = −1` on the whole surface. -/
theorem besselIL_KL_wronskian (ν w : ℂ) : besselIL ν w * deriv (besselKL ν) w - deriv (besselIL ν) w * besselKL ν w = -1 := by
  have hI := differentiable_besselIL ν
  have hK := differentiable_besselKL ν
  have hW : Differentiable ℂ fun w => besselIL ν w * deriv (besselKL ν) w - deriv (besselIL ν) w * besselKL ν w :=
    (hI.mul hK.deriv).sub (hI.deriv.mul hK)
  have hloc : (fun w => besselIL ν w * deriv (besselKL ν) w - deriv (besselIL ν) w * besselKL ν w) =ᶠ[𝓝 0] fun _ => (-1 : ℂ) := by
    have ho : {w : ℂ | |w.im| < π} ∈ 𝓝 (0 : ℂ) := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using Real.pi_pos)
    filter_upwards [ho] with w hw
    obtain ⟨h1, h2⟩ := abs_lt.1 hw
    have hz : cexp w ∈ slitPlane := by
      rw [mem_slitPlane_iff_arg]; refine ⟨?_, Complex.exp_ne_zero w⟩
      rw [← log_im, log_exp h1 h2.le]; exact h2.ne
    have hlog : log (cexp w) = w := log_exp h1 h2.le
    have hd (F : ℂ → ℂ) (G : ℂ → ℂ) (hG : Differentiable ℂ G) (hFG : ∀ z : ℂ, z ≠ 0 → G (log z) = F z) :
        deriv F (cexp w) * cexp w = deriv G w := by
      have e : F =ᶠ[𝓝 (cexp w)] fun z => G (log z) := by
        filter_upwards [isOpen_ne.mem_nhds (Complex.exp_ne_zero w)] with z hz using (hFG z hz).symm
      have h := (hG (log (cexp w))).hasDerivAt.comp (cexp w) (hasDerivAt_log hz)
      rw [e.deriv_eq, show deriv (fun z => G (log z)) (cexp w) = _ from h.deriv, hlog, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero w), mul_one]
    have hw' := (dlmf_10_28_2 ν hz).2
    rw [wronskian] at hw'
    rw [← hd (besselK ν) (besselKL ν) hK fun z hz => besselKL_log ν hz, ← hd (besselI ν) (besselIL ν) hI fun z hz => besselIL_log ν hz]
    have kI : besselIL ν w = besselI ν (cexp w) := by rw [← besselIL_log ν (Complex.exp_ne_zero w), hlog]
    have kK : besselKL ν w = besselK ν (cexp w) := by rw [← besselKL_log ν (Complex.exp_ne_zero w), hlog]
    rw [kI, kK]
    have : (1 : ℂ) / cexp w * cexp w = 1 := div_mul_cancel₀ _ (Complex.exp_ne_zero w)
    linear_combination (-cexp w) * hw' - this
  have := AnalyticOnNhd.eq_of_eventuallyEq (f := fun w => besselIL ν w * deriv (besselKL ν) w - deriv (besselIL ν) w * besselKL ν w)
    (g := fun _ => (-1 : ℂ)) (fun z _ => hW.analyticAt z) (fun z _ => analyticAt_const) hloc
  exact congrFun this w

/-- `(I_ν, zI_ν′)` is bounded near `0` in every sector, `ℜν ≥ 0`. -/
theorem exists_jetZ_besselIL_le {ν : ℂ} (hν : 0 ≤ ν.re) (a b : ℝ) : ∃ C : ℝ, ∀ᶠ w in sectorZero a b, ‖jetZ (besselIL ν) w‖ ≤ C := by
  have hE := differentiable_besselE_z ν
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hE.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hE.deriv.continuous.continuousOn
  set P := Real.exp (|ν.im| * max |a| |b| + |ν.re * Real.log 2|)
  refine ⟨P * M₀ + (‖ν‖ * (P * M₀) + P * M₁), ?_⟩
  have h1 : ∀ᶠ w in sectorZero a b, a ≤ w.im ∧ w.im ≤ b := mem_inf_of_right (mem_principal_self _)
  have h2 : ∀ᶠ w in sectorZero a b, w.re ≤ 0 := (tendsto_comap.mono_left inf_le_left).eventually (eventually_le_atBot 0)
  filter_upwards [h1, h2] with w hw hre
  set c := cexp (ν * (w - Real.log 2))
  set z := I * cexp w
  have hzn : ‖z‖ ≤ 1 := by
    simp only [z]; rw [norm_mul, norm_I, one_mul, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := by rwa [Metric.mem_closedBall, dist_zero_right]
  have hc : ‖c‖ ≤ P := by
    simp only [c, P]; rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have him : |w.im| ≤ max |a| |b| := abs_le_max_abs_abs hw.1 hw.2
    have e : (ν * (w - Real.log 2)).re = ν.re * w.re - ν.re * Real.log 2 - ν.im * w.im := by
      rw [mul_re, sub_re, sub_im, ofReal_re, ofReal_im]; ring
    have i1 : ν.re * w.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν hre
    have i2 : -(ν.im * w.im) ≤ |ν.im| * max |a| |b| :=
      (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
    have i3 := neg_le_abs (ν.re * Real.log 2)
    rw [e]; linarith
  have hd : deriv (besselIL ν) w = ν * (c * besselE ν z) + c * (deriv (besselE ν) z * z) := by
    have k1 : HasDerivAt (fun w : ℂ => cexp (ν * (w - Real.log 2))) (c * ν) w := by
      exact (((hasDerivAt_id w).sub_const ((Real.log 2 : ℝ) : ℂ)).const_mul ν).cexp.congr_deriv (by simp only [id, mul_one]; rfl)
    have k2 : HasDerivAt (fun w : ℂ => I * cexp w) z w := (Complex.hasDerivAt_exp w).const_mul I
    have k3 := k1.mul ((hE z).hasDerivAt.comp w k2)
    exact (show deriv (besselIL ν) w = _ from k3.deriv).trans (by simp only [Function.comp_apply]; ring)
  have b0 := hM₀ z hzb
  have b1 := hM₁ z hzb
  have hP : 0 < P := Real.exp_pos _
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans b0
  have hM1 : 0 ≤ M₁ := (norm_nonneg _).trans b1
  have n1 : ‖c * besselE ν z‖ ≤ P * M₀ := by rw [norm_mul]; gcongr
  have n2 : ‖c * (deriv (besselE ν) z * z)‖ ≤ P * M₁ := by
    rw [norm_mul, norm_mul]
    calc _ ≤ P * (M₁ * 1) := by gcongr
      _ = _ := by ring
  have n3 : ‖ν * (c * besselE ν z)‖ ≤ ‖ν‖ * (P * M₀) := by rw [norm_mul]; gcongr
  rw [jetZ, Prod.norm_def]
  refine max_le ?_ ?_
  · refine (show ‖besselIL ν w‖ ≤ P * M₀ from n1).trans ?_
    have : 0 ≤ ‖ν‖ * (P * M₀) + P * M₁ := by positivity
    linarith
  · simp only; rw [hd]
    refine (norm_add_le _ _).trans ?_
    have : 0 ≤ P * M₀ := by positivity
    linarith

/-- `I_ν`, `K_ν` near `0`, in every sector, and `I_ν = O(K_ν)`. -/
theorem numSatZero_IK {ν : ℂ} (hν : 0 ≤ ν.re) (a b : ℝ) : NumSatZero a b (besselIL ν) (besselKL ν) ∧
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ w in sectorZero a b, ‖jetZ (besselIL ν) w‖ ≤ C' * ‖jetZ (besselKL ν) w‖ := by
  obtain ⟨C, hC⟩ := exists_jetZ_besselIL_le hν a b
  exact numSat_of_det (d := -1) (by simp) hC (Eventually.of_forall fun w => besselIL_KL_wronskian ν w)

/-! ### `K_ν(z)`, `K_ν(ze^{±πi})` at `∞` -/

theorem tendsto_besselKN_sectorInf (ν : ℂ) : Tendsto (besselKN ν) (sectorInf (-π) π) (𝓝 1) ∧
    Tendsto (fun w => hankDNorm1L ν (w + π / 2 * I)) (sectorInf (-π) π) (𝓝 1) := by
  have hπ := Real.pi_pos
  have hre : Tendsto re (sectorInf (-π) π) atTop := tendsto_comap.mono_left inf_le_left
  have him : ∀ᶠ w : ℂ in sectorInf (-π) π, -π ≤ w.im ∧ w.im ≤ π := mem_inf_of_right (mem_principal_self _)
  have hlim : ∀ C : ℝ, Tendsto (fun w : ℂ => C * Real.exp (-w.re)) (sectorInf (-π) π) (𝓝 0) := fun C => by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hre).const_mul C
  constructor
  · obtain ⟨C, R, hC⟩ := besselKN_expansion ν (show 0 < π / 2 by positivity) le_rfl 1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ (hlim C)
    filter_upwards [hre.eventually_ge_atTop R, him] with w hw hi
    simpa [hankelA_zero] using hC w (by linarith [abs_le.2 hi]) hw
  · obtain ⟨C, R, hC⟩ := hankelH1_deriv_expansion ν (show 0 < π / 2 by positivity) le_rfl 0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ (hlim C)
    filter_upwards [hre.eventually_ge_atTop R, him] with w hw hi
    obtain ⟨e1, e2⟩ := add_half_re_im w
    simpa [hankelB_zero, e1] using hC (w + π / 2 * I) (by rw [e2]; linarith [hi.1]) (by rw [e2]; linarith [hi.2]) (by rwa [e1])

theorem jetI_besselKL (ν w : ℂ) : jetI (besselKL ν) w = besselKPre w • ((besselKN ν w, -hankDNorm1L ν (w + π / 2 * I)) : ℂ × ℂ) := by
  ext
  · exact besselKL_eq_KN ν w
  · have := besselKDL_eq ν w
    rw [besselKDL] at this
    simp only [jetI, this, Prod.smul_snd, smul_eq_mul]; ring

theorem norm_besselKPre (w : ℂ) : ‖besselKPre w‖ = √(π / 2) * Real.exp (-(w.re / 2)) * Real.exp (-(cexp w).re) := by
  rw [besselKPre, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, Complex.norm_exp]
  have : (-(w / 2)).re = -(w.re / 2) := by simp
  rw [this, neg_re]

/-- `K_ν(z)`, `K_ν(ze^{σπi})`, `σ = ±1`, for `0 ≤ −σ ph z ≤ ½π`, with `K_ν(z) = O(K_ν(ze^{σπi}))`, and conversely for `ph z = ±½π`. -/
theorem numSatInf_KK_aux (ν : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {l : Filter ℂ} (hl : l ≤ comap re atTop)
    (hs : ∀ᶠ w in l, |w.im| ≤ π / 2 ∧ |w.im + σ * π| ≤ π) :
    NumSat l (jetI (besselKL ν)) (jetI fun w => besselKL ν (w + σ * π * I)) ∧
    (∀ᶠ w in l, ‖jetI (besselKL ν) w‖ ≤ 2 * ‖jetI (fun w => besselKL ν (w + σ * π * I)) w‖) ∧
    ((∀ᶠ w in l, |w.im| = π / 2) → ∀ᶠ w in l, ‖jetI (fun w => besselKL ν (w + σ * π * I)) w‖ ≤ 2 * ‖jetI (besselKL ν) w‖) := by
  have hπ := Real.pi_pos
  have hE : cexp (σ * π * I) = -1 := by
    rcases hσ with rfl | rfl
    · rw [ofReal_one, one_mul, Complex.exp_pi_mul_I]
    · rw [ofReal_neg, ofReal_one, neg_one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have him' (w : ℂ) : (w + σ * π * I).im = w.im + σ * π := by
    rw [show (σ : ℂ) * π * I = ((σ * π : ℝ) : ℂ) * I by push_cast; ring]; simp
  have hre' (w : ℂ) : (w + σ * π * I).re = w.re := by
    rw [show (σ : ℂ) * π * I = ((σ * π : ℝ) : ℂ) * I by push_cast; ring]; simp
  have ht1 : Tendsto (fun w : ℂ => w) l (sectorInf (-π) π) := tendsto_inf.2 ⟨hl, tendsto_principal.2 (hs.mono fun w hw => by
    have := abs_le.1 hw.1; exact ⟨by linarith, by linarith⟩)⟩
  have ht2 : Tendsto (fun w : ℂ => w + σ * π * I) l (sectorInf (-π) π) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (hs.mono fun w hw => ?_)⟩
    · exact (tendsto_comap.mono_left hl).congr fun w => (hre' w).symm
    · simp only [mem_ofPred_eq]; rw [him']; exact abs_le.1 hw.2
  obtain ⟨k1, k2⟩ := tendsto_besselKN_sectorInf ν
  set p : ℂ → ℂ × ℂ := fun w => (besselKN ν w, -hankDNorm1L ν (w + π / 2 * I)) with hp
  set q : ℂ → ℂ × ℂ := fun w => (besselKN ν (w + σ * π * I), hankDNorm1L ν (w + σ * π * I + π / 2 * I)) with hq
  have hpt : Tendsto p l (𝓝 (1, -1)) := (k1.comp ht1).prodMk_nhds (k2.comp ht1).neg
  have hqt : Tendsto q l (𝓝 (1, 1)) := (k1.comp ht2).prodMk_nhds (k2.comp ht2)
  have eu (w : ℂ) : jetI (besselKL ν) w = besselKPre w • p w := jetI_besselKL ν w
  have ev (w : ℂ) : jetI (fun w => besselKL ν (w + σ * π * I)) w = besselKPre (w + σ * π * I) • q w := by
    obtain ⟨e1, e2⟩ := jetI_shift (besselKL ν) (σ * π * I) w
    rw [jetI_besselKL] at e1 e2
    rw [hE] at e2
    refine Prod.ext e1 (e2.trans ?_)
    simp only [hq, Prod.smul_snd, smul_eq_mul]; ring
  have hpre (w : ℂ) : ‖besselKPre w‖ = √(π / 2) * Real.exp (-(w.re / 2)) * Real.exp (-(cexp w).re) ∧
      ‖besselKPre (w + σ * π * I)‖ = √(π / 2) * Real.exp (-(w.re / 2)) * Real.exp ((cexp w).re) := by
    refine ⟨norm_besselKPre w, ?_⟩
    rw [norm_besselKPre, hre', Complex.exp_add, hE, mul_neg_one, neg_re, neg_neg]
  have n1 : ‖((1, -1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((1, 1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have hpn := hpt.norm
  have hqn := hqt.norm
  rw [n1] at hpn
  rw [n2] at hqn
  have hcos {w : ℂ} (hw : |w.im| ≤ π / 2) : 0 ≤ (cexp w).re := by
    rw [Complex.exp_re]; exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.1 hw))
  refine ⟨(numSat_of_directions hpt hqt _ _).congr' (Eventually.of_forall fun w => (eu w).symm) (Eventually.of_forall fun w => (ev w).symm), ?_, ?_⟩
  · filter_upwards [hs, hpn.eventually_le_const (show (1 : ℝ) < 4 / 3 by norm_num), hqn.eventually_const_le (show (2 / 3 : ℝ) < 1 by norm_num)]
      with w hw h1 h2
    rw [eu, ev, norm_smul, norm_smul, (hpre w).1, (hpre w).2]
    have : Real.exp (-(cexp w).re) ≤ Real.exp ((cexp w).re) := Real.exp_le_exp.2 (by linarith [hcos hw.1])
    calc _ ≤ √(π / 2) * Real.exp (-(w.re / 2)) * Real.exp ((cexp w).re) * (4 / 3) := by gcongr
      _ = 2 * (√(π / 2) * Real.exp (-(w.re / 2)) * Real.exp ((cexp w).re) * (2 / 3)) := by ring
      _ ≤ _ := by gcongr
  · intro hedge
    filter_upwards [hedge, hqn.eventually_le_const (show (1 : ℝ) < 4 / 3 by norm_num), hpn.eventually_const_le (show (2 / 3 : ℝ) < 1 by norm_num)]
      with w hw h1 h2
    have h0 : (cexp w).re = 0 := by
      rw [Complex.exp_re, ← Real.cos_abs, hw, Real.cos_pi_div_two, mul_zero]
    rw [eu, ev, norm_smul, norm_smul, (hpre w).1, (hpre w).2, h0, neg_zero]
    calc _ ≤ √(π / 2) * Real.exp (-(w.re / 2)) * Real.exp 0 * (4 / 3) := by gcongr
      _ = 2 * (√(π / 2) * Real.exp (-(w.re / 2)) * Real.exp 0 * (2 / 3)) := by ring
      _ ≤ _ := by gcongr

theorem sectorInf_union (a b c : ℝ) : sectorInf a c ≤ sectorInf a b ⊔ sectorInf b c := by
  rw [sectorInf, sectorInf, sectorInf, ← inf_sup_left, sup_principal]
  refine inf_le_inf_left _ (principal_mono.2 fun w hw => ?_)
  rcases le_total w.im b with h | h
  · exact Or.inl ⟨hw.1, h⟩
  · exact Or.inr ⟨h, hw.2⟩

section

variable (ν : ℂ)

theorem differentiable_besselKL_shift (s : ℂ) : Differentiable ℂ fun w => besselKL ν (w + s) :=
  (differentiable_besselKL ν).comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + s)

/-- On the half sectors: `K_ν(z)`, `K_ν(ze^{σπi})`. -/
theorem numSatInf_KK_half {σ a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (h1 : -(π / 2) ≤ a) (h2 : b ≤ π / 2) (h3 : -π ≤ a + σ * π) (h4 : b + σ * π ≤ π) :
    NumSatInf a b (besselKL ν) (fun w => besselKL ν (w + σ * π * I)) ∧
    (∀ᶠ w in sectorInf a b, ‖jetI (besselKL ν) w‖ ≤ 2 * ‖jetI (fun w => besselKL ν (w + σ * π * I)) w‖) := by
  have h := numSatInf_KK_aux ν hσ (l := sectorInf a b) inf_le_left (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    exact ⟨abs_le.2 ⟨h1.trans hw.1, hw.2.trans h2⟩, abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩)
  exact ⟨h.1, h.2.1⟩

/-- `K_ν(ze^{σπi}) = −K_ν(ze^{−σπi}) + 2cos(νπ)K_ν(z)`. -/
theorem besselKL_two_sides (w : ℂ) : besselKL ν (w + π * I) = 2 * cos (ν * π) * besselKL ν w + -1 * besselKL ν (w - π * I) := by
  obtain ⟨h1, h2⟩ := pi_I_mul_besselIL ν w
  have hc : 2 * cos (ν * π) = cexp (ν * π * I) + cexp (-(ν * π * I)) := by
    rw [Complex.cos, show -((ν : ℂ) * π) * I = -(ν * π * I) by ring]; ring
  rw [hc]; linear_combination h1 - h2

/-- `K_ν(z)`, `K_ν(ze^{±πi})` near `∞` in `|ph z| ≤ ½π`. -/
theorem numSatInf_KK : NumSatInf (-(π / 2)) (π / 2) (besselKL ν) (fun w => besselKL ν (w + π * I)) ∧
    NumSatInf (-(π / 2)) (π / 2) (besselKL ν) (fun w => besselKL ν (w - π * I)) := by
  have hπ := Real.pi_pos
  have hK := differentiable_besselKL ν
  have hp := numSatInf_KK_half ν (σ := 1) (a := -(π / 2)) (b := 0) (Or.inl rfl) le_rfl (by linarith) (by linarith) (by linarith)
  have hm := numSatInf_KK_half ν (σ := -1) (a := 0) (b := π / 2) (Or.inr rfl) (by linarith) le_rfl (by linarith) (by linarith)
  have e1 : (fun w => besselKL ν (w + ((1 : ℝ) : ℂ) * π * I)) = fun w => besselKL ν (w + π * I) := by funext w; rw [ofReal_one, one_mul]
  have e2 : (fun w => besselKL ν (w + ((-1 : ℝ) : ℂ) * π * I)) = fun w => besselKL ν (w - π * I) := by
    funext w; congr 1; push_cast; ring
  rw [e1] at hp
  rw [e2] at hm
  have hKp : Differentiable ℂ fun w => besselKL ν (w + π * I) := differentiable_besselKL_shift ν _
  have hKm : Differentiable ℂ fun w => besselKL ν (w - π * I) := differentiable_besselKL_shift ν (-(π * I))
  have one_sm {f : ℂ → ℂ} (w : ℂ) : (1 : ℂ) • jetI f w = jetI f w := one_smul _ _
  constructor
  · refine (hp.1.sup ?_).mono (sectorInf_union _ 0 _)
    refine (hm.1.transform hm.2 (κ := 1) (γ := -1) one_ne_zero (by simp) (2 * cos (ν * π))).congr' (Eventually.of_forall fun w => one_sm w)
      (Eventually.of_forall fun w => ?_)
    rw [← jetI_comb hK hKm]; congr 1; funext w; exact (besselKL_two_sides ν w).symm
  · refine (NumSat.sup ?_ hm.1).mono (sectorInf_union _ 0 _)
    refine (hp.1.transform hp.2 (κ := 1) (γ := -1) one_ne_zero (by simp) (2 * cos (ν * π))).congr' (Eventually.of_forall fun w => one_sm w)
      (Eventually.of_forall fun w => ?_)
    rw [← jetI_comb hK hKp]; congr 1; funext w; linear_combination -(besselKL_two_sides ν w)

/-- `I_ν(z)`, `K_ν(z)` near `∞` in `|ph z| ≤ ½π`. -/
theorem numSatInf_IK : NumSatInf (-(π / 2)) (π / 2) (besselIL ν) (besselKL ν) := by
  have hπ := Real.pi_pos
  have hπ0 : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hπ.ne') I_ne_zero
  have hK := differentiable_besselKL ν
  have hp := numSatInf_KK_half ν (σ := 1) (a := -(π / 2)) (b := 0) (Or.inl rfl) le_rfl (by linarith) (by linarith) (by linarith)
  have hm := numSatInf_KK_half ν (σ := -1) (a := 0) (b := π / 2) (Or.inr rfl) (by linarith) le_rfl (by linarith) (by linarith)
  refine NumSat.symm ((NumSat.sup ?_ ?_).mono (sectorInf_union _ 0 _))
  · refine (hp.1.transform hp.2 (κ := 1) (γ := -(π * I)⁻¹) one_ne_zero (neg_ne_zero.2 (inv_ne_zero hπ0)) ((π * I)⁻¹ * cexp (-(ν * π * I)))).congr'
      (Eventually.of_forall fun w => one_smul _ _) (Eventually.of_forall fun w => ?_)
    rw [← jetI_comb hK (differentiable_besselKL_shift ν _)]; congr 1; funext w
    have := (pi_I_mul_besselIL ν w).1
    rw [ofReal_one, one_mul]
    refine mul_left_cancel₀ hπ0 ?_
    rw [this]; field_simp; ring
  · refine (hm.1.transform hm.2 (κ := 1) (γ := (π * I)⁻¹) one_ne_zero (inv_ne_zero hπ0) (-(π * I)⁻¹ * cexp (ν * π * I))).congr'
      (Eventually.of_forall fun w => one_smul _ _) (Eventually.of_forall fun w => ?_)
    rw [← jetI_comb hK (differentiable_besselKL_shift ν _)]; congr 1; funext w
    have := (pi_I_mul_besselIL ν w).2
    rw [show w + ((-1 : ℝ) : ℂ) * π * I = w - π * I by push_cast; ring]
    refine mul_left_cancel₀ hπ0 ?_
    rw [this]; field_simp; ring

/-- `I_ν`, `K_ν` on the ray `ph z = −½π`, and `I_ν = O(K_ν)` there. -/
theorem exists_IK_edge : ∃ C : ℝ, ∀ᶠ w in sectorInf (-(π / 2)) (-(π / 2)), ‖jetI (besselIL ν) w‖ ≤ C * ‖jetI (besselKL ν) w‖ := by
  have hπ := Real.pi_pos
  have hπ0 : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hπ.ne') I_ne_zero
  have hs : ∀ᶠ w : ℂ in sectorInf (-(π / 2)) (-(π / 2)), w.im = -(π / 2) := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw using le_antisymm hw.2 hw.1
  have h := (numSatInf_KK_aux ν (σ := 1) (Or.inl rfl) (l := sectorInf (-(π / 2)) (-(π / 2))) inf_le_left (hs.mono fun w hw => by
    rw [hw]; exact ⟨by rw [abs_neg, abs_of_pos (by positivity)], abs_le.2 ⟨by linarith, by linarith⟩⟩)).2.2 (hs.mono fun w hw => by
      rw [hw, abs_neg, abs_of_pos (by positivity)])
  refine ⟨‖(π * I : ℂ)⁻¹ * cexp (-(ν * π * I))‖ + ‖(-(π * I)⁻¹ : ℂ)‖ * 2, h.mono fun w hw => ?_⟩
  have e : jetI (besselIL ν) w = ((π * I)⁻¹ * cexp (-(ν * π * I))) • jetI (besselKL ν) w +
      (-(π * I)⁻¹ : ℂ) • jetI (fun w => besselKL ν (w + ((1 : ℝ) : ℂ) * π * I)) w := by
    rw [← jetI_comb (differentiable_besselKL ν) (differentiable_besselKL_shift ν _)]; congr 1; funext w
    have := (pi_I_mul_besselIL ν w).1
    rw [ofReal_one, one_mul]
    refine mul_left_cancel₀ hπ0 ?_
    rw [this]; field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_assoc _ (2 : ℝ)]; gcongr

/-! ### The tables -/

/-- **DLMF Table 10.25.1**, `ℜν ≥ 0`: `I_ν(z), K_ν(z)` for `|ph z| ≤ ½π`; `I_ν(z), K_ν(ze^{∓πi})` for `½π ≤ ±ph z ≤ 3π/2`. -/
theorem dlmf_table_10_25_1 {ν : ℂ} (hν : 0 ≤ ν.re) :
    (NumSatZero (-(π / 2)) (π / 2) (besselIL ν) (besselKL ν) ∧ NumSatInf (-(π / 2)) (π / 2) (besselIL ν) (besselKL ν)) ∧
    (NumSatZero (π / 2) (3 * π / 2) (besselIL ν) (fun w => besselKL ν (w - π * I)) ∧
      NumSatInf (π / 2) (3 * π / 2) (besselIL ν) (fun w => besselKL ν (w - π * I))) ∧
    (NumSatZero (-(3 * π / 2)) (-(π / 2)) (besselIL ν) (fun w => besselKL ν (w + π * I)) ∧
      NumSatInf (-(3 * π / 2)) (-(π / 2)) (besselIL ν) (fun w => besselKL ν (w + π * I))) := by
  have h0 := (numSatZero_IK hν (-(π / 2)) (π / 2)).1
  have h1 := numSatInf_IK ν
  have dI (s : ℂ) : Differentiable ℂ fun w => besselIL ν (w + s) :=
    (differentiable_besselIL ν).comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + s)
  have key (m : ℤ) : (fun w => cexp (-(m * ν * π * I)) * besselIL ν (w + ((m * π : ℝ) : ℂ) * I)) = besselIL ν := funext fun w => by
    rw [show w + ((m * π : ℝ) : ℂ) * I = w + m * π * I by push_cast; ring, dlmf_10_34_1, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  have kK (m : ℤ) : (fun w => (1 : ℂ) * besselKL ν (w + ((m * π : ℝ) : ℂ) * I)) = fun w => besselKL ν (w + m * π * I) := funext fun w => by
    rw [one_mul]; congr 1; push_cast; ring
  have z (m : ℤ) := ((h0.shift (m * π)).const_mul (dI _) (differentiable_besselKL_shift ν _) (Complex.exp_ne_zero (-(m * ν * π * I))) one_ne_zero)
  have i (m : ℤ) := ((h1.shift (m * π)).const_mul (dI _) (differentiable_besselKL_shift ν _) (Complex.exp_ne_zero (-(m * ν * π * I))) one_ne_zero)
  simp only [key, kK] at z i
  refine ⟨⟨h0, h1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := z (-1)
    push_cast at this
    rw [show -(π / 2) - -1 * π = π / 2 by ring, show π / 2 - -1 * π = 3 * π / 2 by ring] at this
    simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using this
  · have := i (-1)
    push_cast at this
    rw [show -(π / 2) - -1 * π = π / 2 by ring, show π / 2 - -1 * π = 3 * π / 2 by ring] at this
    simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using this
  · have := z 1
    push_cast at this
    rw [show -(π / 2) - 1 * π = -(3 * π / 2) by ring, show π / 2 - 1 * π = -(π / 2) by ring] at this
    simpa only [one_mul] using this
  · have := i 1
    push_cast at this
    rw [show -(π / 2) - 1 * π = -(3 * π / 2) by ring, show π / 2 - 1 * π = -(π / 2) by ring] at this
    simpa only [one_mul] using this

/-- `J_ν`, `H⁽¹⁾_ν`, `H⁽²⁾_ν` in terms of `I_ν`, `K_ν`. -/
theorem besselJL_hankelL_eq_IK (w : ℂ) :
    besselJL ν w = cexp (ν * π * I / 2) * besselIL ν (w + ((-(π / 2) : ℝ) : ℂ) * I) ∧
    besselJL ν w = cexp (-(ν * π * I / 2)) * besselIL ν (w + ((π / 2 : ℝ) : ℂ) * I) ∧
    hankelH1L ν w = (π * I / 2 * cexp (ν * π * I / 2))⁻¹ * besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I) ∧
    hankelH2L ν w = -(π * I / 2 * cexp (-(ν * π * I / 2)))⁻¹ * besselKL ν (w + ((π / 2 : ℝ) : ℂ) * I) := by
  have hc : (π * I / 2 : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) two_ne_zero
  have a1 : w + ((-(π / 2) : ℝ) : ℂ) * I = w - π / 2 * I := by push_cast; ring
  have a2 : w + ((π / 2 : ℝ) : ℂ) * I = w + π / 2 * I := by push_cast; ring
  have e1 := (dlmf_10_27_6_L ν (w - π / 2 * I)).1
  have e2 := (dlmf_10_27_6_L ν (w + π / 2 * I)).2
  have e3 := (dlmf_10_27_8_L ν (w - π / 2 * I)).1
  have e4 := (dlmf_10_27_8_L ν (w + π / 2 * I)).2
  rw [sub_add_cancel] at e1 e3
  rw [add_sub_cancel_right] at e2 e4
  rw [a1, a2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · rw [e2, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  · rw [e3, inv_mul_cancel_left₀ (mul_ne_zero hc (Complex.exp_ne_zero _))]
  · rw [e4, neg_mul_neg, inv_mul_cancel_left₀ (mul_ne_zero hc (Complex.exp_ne_zero _))]

/-- **DLMF Table 10.2.1**, `ℜν ≥ 0`: `J_ν(x), Y_ν(x)` for `0 < x < ∞`; `J_ν(z), Y_ν(z)` near `0` in `|ph z| ≤ π`; `J_ν(z), H⁽¹⁾_ν(z)` for
`0 ≤ ph z ≤ π`; `J_ν(z), H⁽²⁾_ν(z)` for `−π ≤ ph z ≤ 0`; `H⁽¹⁾_ν(z), H⁽²⁾_ν(z)` near `∞` in `|ph z| ≤ π`. -/
theorem dlmf_table_10_2_1 {ν : ℂ} (hν : 0 ≤ ν.re) :
    (NumSatZero 0 0 (besselJL ν) (besselYL ν) ∧ NumSatInf 0 0 (besselJL ν) (besselYL ν)) ∧
    NumSatZero (-π) π (besselJL ν) (besselYL ν) ∧
    (NumSatZero 0 π (besselJL ν) (hankelH1L ν) ∧ NumSatInf 0 π (besselJL ν) (hankelH1L ν)) ∧
    (NumSatZero (-π) 0 (besselJL ν) (hankelH2L ν) ∧ NumSatInf (-π) 0 (besselJL ν) (hankelH2L ν)) ∧
    NumSatInf (-π) π (hankelH1L ν) (hankelH2L ν) := by
  have hπ := Real.pi_pos
  have hc : (π * I / 2 : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) two_ne_zero
  have dI := differentiable_besselIL ν
  have dK := differentiable_besselKL ν
  have dI' (s : ℂ) : Differentiable ℂ fun w => besselIL ν (w + s) := dI.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + s)
  have dK' (s : ℂ) : Differentiable ℂ fun w => besselKL ν (w + s) := differentiable_besselKL_shift ν s
  have c1 : (π * I / 2 * cexp (ν * π * I / 2))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _))
  have c2 : -(π * I / 2 * cexp (-(ν * π * I / 2)))⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)))
  have fJ : (fun w => cexp (ν * π * I / 2) * besselIL ν (w + ((-(π / 2) : ℝ) : ℂ) * I)) = besselJL ν :=
    funext fun w => (besselJL_hankelL_eq_IK ν w).1.symm
  have fJ' : (fun w => cexp (-(ν * π * I / 2)) * besselIL ν (w + ((π / 2 : ℝ) : ℂ) * I)) = besselJL ν :=
    funext fun w => (besselJL_hankelL_eq_IK ν w).2.1.symm
  have fH1 : (fun w => (π * I / 2 * cexp (ν * π * I / 2))⁻¹ * besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I)) = hankelH1L ν :=
    funext fun w => (besselJL_hankelL_eq_IK ν w).2.2.1.symm
  have fH2 : (fun w => -(π * I / 2 * cexp (-(ν * π * I / 2)))⁻¹ * besselKL ν (w + ((π / 2 : ℝ) : ℂ) * I)) = hankelH2L ν :=
    funext fun w => (besselJL_hankelL_eq_IK ν w).2.2.2.symm
  -- `Y_ν` as a combination of `I_ν`, `K_ν` at `ze^{−πi/2}`
  set β : ℂ := I * cexp (ν * π * I / 2)
  set γ : ℂ := -I * (π * I / 2 * cexp (ν * π * I / 2))⁻¹
  have hγ : γ ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) c1
  have fY : (fun w => β * besselIL ν (w + ((-(π / 2) : ℝ) : ℂ) * I) + γ * besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I)) = besselYL ν :=
    funext fun w => by
      obtain ⟨j, -, h, -⟩ := besselJL_hankelL_eq_IK ν w
      have e : β * besselIL ν (w + ((-(π / 2) : ℝ) : ℂ) * I) + γ * besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I) =
          I * besselJL ν w - I * hankelH1L ν w := by rw [j, h]; simp only [β, γ]; ring
      rw [e, hankelH1L]
      linear_combination (-(besselYL ν w)) * I_sq
  have pYZ (a b : ℝ) : NumSatZero (a + π / 2) (b + π / 2) (besselJL ν) (besselYL ν) := by
    obtain ⟨h, C, -, hC⟩ := numSatZero_IK hν a b
    have h2 : NumSatZero a b (fun w => cexp (ν * π * I / 2) * besselIL ν w) (fun w => β * besselIL ν w + γ * besselKL ν w) :=
      (h.transform hC (Complex.exp_ne_zero (ν * π * I / 2)) hγ β).congr' (Eventually.of_forall fun w => (jetZ_const_mul dI _ w).symm)
        (Eventually.of_forall fun w => (jetZ_comb dI dK β γ w).symm)
    have h3 := h2.shift (-(π / 2))
    rw [sub_neg_eq_add, sub_neg_eq_add] at h3
    rwa [fJ, fY] at h3
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have := pYZ (-(π / 2)) (-(π / 2)); rwa [neg_add_cancel] at this
  · obtain ⟨C, hC⟩ := exists_IK_edge ν
    have h : NumSatInf (-(π / 2)) (-(π / 2)) (besselIL ν) (besselKL ν) :=
      (numSatInf_IK ν).mono (inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨hw.1, hw.2.trans (by linarith)⟩))
    have h2 : NumSatInf (-(π / 2)) (-(π / 2)) (fun w => cexp (ν * π * I / 2) * besselIL ν w) (fun w => β * besselIL ν w + γ * besselKL ν w) :=
      (h.transform hC (Complex.exp_ne_zero (ν * π * I / 2)) hγ β).congr' (Eventually.of_forall fun w => (jetI_const_mul dI _ w).symm)
        (Eventually.of_forall fun w => (jetI_comb dI dK β γ w).symm)
    have h3 := h2.shift (-(π / 2))
    rw [sub_neg_eq_add, neg_add_cancel] at h3
    rwa [fJ, fY] at h3
  · have := pYZ (-(3 * π / 2)) (π / 2)
    rwa [show -(3 * π / 2) + π / 2 = -π by ring, add_halves] at this
  · have := (((numSatZero_IK hν (-(π / 2)) (π / 2)).1).shift (-(π / 2))).const_mul (dI' _) (dK' _) (Complex.exp_ne_zero (ν * π * I / 2)) c1
    rwa [fJ, fH1, sub_neg_eq_add, sub_neg_eq_add, neg_add_cancel, add_halves] at this
  · have := ((numSatInf_IK ν).shift (-(π / 2))).const_mul (dI' _) (dK' _) (Complex.exp_ne_zero (ν * π * I / 2)) c1
    rwa [fJ, fH1, sub_neg_eq_add, sub_neg_eq_add, neg_add_cancel, add_halves] at this
  · have := (((numSatZero_IK hν (-(π / 2)) (π / 2)).1).shift (π / 2)).const_mul (dI' _) (dK' _) (Complex.exp_ne_zero (-(ν * π * I / 2))) c2
    rwa [fJ', fH2, sub_self, show -(π / 2) - π / 2 = -π by ring] at this
  · have := ((numSatInf_IK ν).shift (π / 2)).const_mul (dI' _) (dK' _) (Complex.exp_ne_zero (-(ν * π * I / 2))) c2
    rwa [fJ', fH2, sub_self, show -(π / 2) - π / 2 = -π by ring] at this
  · obtain ⟨k1, k2⟩ := numSatInf_KK ν
    refine (NumSat.sup ?_ ?_).mono (sectorInf_union (-π) 0 π)
    · have h := k2.shift (π / 2)
      have e : (fun w : ℂ => besselKL ν (w + ((π / 2 : ℝ) : ℂ) * I - π * I)) = fun w => besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I) := by
        funext w; congr 1; push_cast; ring
      rw [e, sub_self, show -(π / 2) - π / 2 = -π by ring] at h
      have := NumSatInf.const_mul (NumSat.symm h) (dK' _) (dK' _) c1 c2
      rwa [fH1, fH2] at this
    · have h := k1.shift (-(π / 2))
      have e : (fun w : ℂ => besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I + π * I)) = fun w => besselKL ν (w + ((π / 2 : ℝ) : ℂ) * I) := by
        funext w; congr 1; push_cast; ring
      rw [e, sub_neg_eq_add, sub_neg_eq_add, neg_add_cancel, add_halves] at h
      have := h.const_mul (dK' _) (dK' _) c1 c2
      rwa [fH1, fH2] at this

/-- Why the table restricts `J_ν, Y_ν` to the positive axis away from `0`: for real `ν` this pair is not numerically satisfactory near `∞` in
`0 ≤ ph z ≤ π` (`J_ν + iY_ν = H⁽¹⁾_ν` is exponentially small, `J_ν` and `Y_ν` exponentially large). -/
theorem not_numSatInf_JY (ν : ℝ) : ¬NumSatInf 0 π (besselJL ν) (besselYL ν) := fun h => by
  have hπ := Real.pi_pos
  obtain ⟨c, hc, he⟩ := h 1 I (Or.inl one_ne_zero)
  -- the ray `z = it`
  have hray : Tendsto (fun t : ℝ => ((Real.log t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I) atTop (sectorInf 0 π) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (Eventually.of_forall fun t => ?_)⟩
    · exact Real.tendsto_log_atTop.congr fun t => by simp
    · have : (((Real.log t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I).im = π / 2 := by simp
      exact ⟨by rw [this]; positivity, by rw [this]; linarith⟩
  have he' := hray.eventually he
  have dJ : Differentiable ℂ (besselJL ν) := differentiable_besselJL ν
  have dY : Differentiable ℂ (besselYL ν) := differentiable_besselYL ν
  set κ : ℂ := (π * I / 2 * cexp (ν * π * I / 2))⁻¹
  have hsum (w : ℂ) : (1 : ℂ) • jetI (besselJL ν) w + I • jetI (besselYL ν) w = κ • jetI (fun w => besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I)) w := by
    rw [← jetI_comb dJ dY, ← jetI_const_mul (differentiable_besselKL_shift ν _)]; congr 1; funext w
    rw [one_mul]; exact (besselJL_hankelL_eq_IK ν w).2.2.1
  have hreal (t : ℝ) : ((Real.log t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I + ((-(π / 2) : ℝ) : ℂ) * I = ((Real.log t : ℝ) : ℂ) := by
    push_cast; ring
  -- `H⁽¹⁾` is bounded on the ray
  have hbd : ∃ M : ℝ, ∀ᶠ t : ℝ in atTop, ‖jetI (fun w => besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I))
      (((Real.log t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I)‖ ≤ M := by
    have hr0 : Tendsto (fun t : ℝ => ((Real.log t : ℝ) : ℂ)) atTop (sectorInf (-π) π) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (Real.tendsto_log_atTop.congr fun t => by simp), tendsto_principal.2 (Eventually.of_forall fun t => ?_)⟩
      exact ⟨by simp only [ofReal_im]; linarith, by simp only [ofReal_im]; linarith⟩
    obtain ⟨k1, k2⟩ := tendsto_besselKN_sectorInf (ν : ℂ)
    have hp := ((k1.comp hr0).prodMk_nhds (k2.comp hr0).neg).norm
    refine ⟨√(π / 2) * 1 * 1 * (‖((1, -1) : ℂ × ℂ)‖ + 1), ?_⟩
    filter_upwards [hp.eventually_le_const (lt_add_one _), eventually_ge_atTop 1] with t ht h1
    obtain ⟨e1, e2⟩ := jetI_shift (besselKL ν) (((-(π / 2) : ℝ) : ℂ) * I) (((Real.log t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I)
    rw [hreal] at e1 e2
    have hn : ‖jetI (fun w => besselKL ν (w + ((-(π / 2) : ℝ) : ℂ) * I)) (((Real.log t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I)‖ =
        ‖jetI (besselKL ν) ((Real.log t : ℝ) : ℂ)‖ := by
      rw [Prod.norm_def, Prod.norm_def, e1, e2, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    rw [hn, jetI_besselKL, norm_smul, norm_besselKPre, ofReal_re, ← ofReal_exp, ofReal_re]
    have hl := Real.log_nonneg h1
    gcongr
    · exact Real.exp_le_one_iff.2 (by linarith)
    · exact Real.exp_le_one_iff.2 (by linarith [Real.exp_pos (Real.log t)])
    · exact ht
  obtain ⟨M, hM⟩ := hbd
  have hI := (tendsto_besselIr_besselKr_atTop ν).1
  obtain ⟨t, h1, h2, h3, h4⟩ := (he'.and (hM.and ((hI.eventually_gt_atTop (‖κ‖ * M / c)).and (eventually_gt_atTop 0)))).exists
  rw [hsum, norm_smul κ] at h1
  have hJ : besselIr ν t ≤ ‖jetI (besselJL ν) (((Real.log t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I)‖ := by
    refine le_trans (le_of_eq ?_ |>.trans (le_abs_self (besselIr ν t))) ((le_of_eq ?_).trans (norm_fst_le _))
    · rfl
    · simp only [jetI]
      rw [(besselJL_hankelL_eq_IK (ν : ℂ) _).1, hreal, norm_mul, ofReal_log h4.le, besselIL_log _ (ofReal_ne_zero.2 h4.ne'), ← besselIr_eq ν h4,
        norm_real, Real.norm_eq_abs, show (ν : ℂ) * π * I / 2 = ((ν * π / 2 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
  have h5 : c * besselIr ν t ≤ ‖κ‖ * M := by
    calc c * besselIr ν t ≤ c * (‖(1 : ℂ) • jetI (besselJL ν) _‖ + ‖I • jetI (besselYL ν) _‖) := by
          gcongr; rw [one_smul]; exact hJ.trans (le_add_of_nonneg_right (norm_nonneg _))
      _ ≤ _ := h1
      _ ≤ _ := by gcongr
  rw [div_lt_iff₀ hc] at h3
  linarith

end

end Azurite.DLMF
