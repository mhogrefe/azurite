/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

/-!
# Directional derivatives of analytic functions of several variables

The calculus behind the several-variable transcendence core (`docs/schneider_beta_plan.md`,
part T).  `E` is a complex normed space; analyticity at a point is `ContDiffAt ℂ ω`.

* `dd v F`: the derivative of `F` in the direction `v`; `ddw w F`: the iterated derivative
  along a list of directions (the head is applied first).
* Linearity at a point (`ddw_add`, `ddw_const_mul`, `ddw_sum`), commutation (`dd_comm`,
  `ddw_perm`).
* **`ddw_mul_of_vanish`**: if all derivatives of `L` of length `< s` vanish at `t`, then so do
  those of `L·P`, and the derivatives of length `s` are those of `L` times `P(t)`.
* `iteratedDeriv_line`: the derivatives of the restriction to a line.
* `norm_dd_le`, **`norm_ddw_le`**: Cauchy's estimates.
* **`norm_ddw_le_of_basis`**: a bound for all words in the vectors of a family gives a bound
  for words in their linear combinations.
-/

namespace Azurite.SchneiderBeta

open scoped ContDiff Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivative of `F` in the direction `v`. -/
noncomputable def dd (v : E) (F : E → ℂ) : E → ℂ := fun z => fderiv ℂ F z v

/-- The iterated directional derivative along a list of directions, head first. -/
noncomputable def ddw : List E → (E → ℂ) → E → ℂ
  | [], F => F
  | v :: w, F => ddw w (dd v F)

@[simp] theorem ddw_nil (F : E → ℂ) : ddw [] F = F := rfl

@[simp] theorem ddw_cons (v : E) (w : List E) (F : E → ℂ) : ddw (v :: w) F = ddw w (dd v F) :=
  rfl

theorem ddw_append (w w' : List E) (F : E → ℂ) : ddw (w ++ w') F = ddw w' (ddw w F) := by
  induction w generalizing F with
  | nil => rfl
  | cons v w ih => exact ih _

variable {F G : E → ℂ} {t : E}

theorem contDiffAt_dd (h : ContDiffAt ℂ ω F t) (v : E) : ContDiffAt ℂ ω (dd v F) t :=
  (h.fderiv_right (m := ω) le_rfl).clm_apply contDiffAt_const

theorem contDiffAt_ddw (w : List E) : ∀ {F : E → ℂ}, ContDiffAt ℂ ω F t →
    ContDiffAt ℂ ω (ddw w F) t := by
  induction w with
  | nil => exact fun h => h
  | cons v w ih => exact fun h => ih (contDiffAt_dd h v)

theorem eventually_contDiffAt (h : ContDiffAt ℂ ω F t) : ∀ᶠ z in 𝓝 t, ContDiffAt ℂ ω F z :=
  h.eventually (by simp)

theorem differentiableAt_of (h : ContDiffAt ℂ ω F t) : DifferentiableAt ℂ F t :=
  h.differentiableAt (by simp)

theorem dd_congr (h : F =ᶠ[𝓝 t] G) (v : E) : dd v F =ᶠ[𝓝 t] dd v G :=
  (h.fderiv (𝕜 := ℂ)).mono fun z hz => by simp only [dd, hz]

theorem ddw_congr (w : List E) : ∀ {F G : E → ℂ}, F =ᶠ[𝓝 t] G → ddw w F =ᶠ[𝓝 t] ddw w G := by
  induction w with
  | nil => exact fun h => h
  | cons v w ih => exact fun h => ih (dd_congr h v)

theorem ddw_congr_at (w : List E) (h : F =ᶠ[𝓝 t] G) : ddw w F t = ddw w G t :=
  (ddw_congr w h).eq_of_nhds

/-! ### Linearity -/

theorem dd_zero (v : E) : dd v (fun _ : E => (0 : ℂ)) = fun _ => 0 := by
  funext z
  simp [dd]

theorem ddw_zero (w : List E) : ddw w (fun _ : E => (0 : ℂ)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons v w ih => rw [ddw_cons, dd_zero, ih]

theorem ddw_add (w : List E) : ∀ {F G : E → ℂ}, ContDiffAt ℂ ω F t → ContDiffAt ℂ ω G t →
    ddw w (fun z => F z + G z) t = ddw w F t + ddw w G t := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons v w ih =>
    intro F G hF hG
    have h : dd v (fun z => F z + G z) =ᶠ[𝓝 t] fun z => dd v F z + dd v G z := by
      filter_upwards [eventually_contDiffAt hF, eventually_contDiffAt hG] with z h1 h2
      simp only [dd, fderiv_fun_add (differentiableAt_of h1) (differentiableAt_of h2),
        add_apply]
    rw [ddw_cons, ddw_congr_at w h, ih (contDiffAt_dd hF v) (contDiffAt_dd hG v)]
    rfl

theorem ddw_const_mul (c : ℂ) (w : List E) : ∀ {F : E → ℂ}, ContDiffAt ℂ ω F t →
    ddw w (fun z => c * F z) t = c * ddw w F t := by
  induction w with
  | nil => exact fun _ => rfl
  | cons v w ih =>
    intro F hF
    have h : dd v (fun z => c * F z) =ᶠ[𝓝 t] fun z => c * dd v F z := by
      filter_upwards [eventually_contDiffAt hF] with z h1
      simp only [dd, fderiv_const_mul (differentiableAt_of h1), smul_apply,
        smul_eq_mul]
    rw [ddw_cons, ddw_congr_at w h, ih (contDiffAt_dd hF v)]
    rfl

theorem ddw_sum {ι : Type*} (s : Finset ι) (w : List E) {G : ι → E → ℂ}
    (hG : ∀ i ∈ s, ContDiffAt ℂ ω (G i) t) :
    ddw w (fun z => ∑ i ∈ s, G i z) t = ∑ i ∈ s, ddw w (G i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ddw_zero]
  | insert a s ha ih =>
    have h1 : (fun z => ∑ i ∈ insert a s, G i z) = fun z => G a z + ∑ i ∈ s, G i z := by
      funext z
      rw [Finset.sum_insert ha]
    rw [h1, ddw_add w (hG a (Finset.mem_insert_self a s))
      (ContDiffAt.sum fun i hi => hG i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hG i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### The product rule with zeros -/

theorem dd_mul (hF : ContDiffAt ℂ ω F t) (hG : ContDiffAt ℂ ω G t) (v : E) :
    dd v (fun z => F z * G z) =ᶠ[𝓝 t] fun z => dd v F z * G z + F z * dd v G z := by
  filter_upwards [eventually_contDiffAt hF, eventually_contDiffAt hG] with z h1 h2
  simp only [dd, fderiv_fun_mul (differentiableAt_of h1) (differentiableAt_of h2),
    add_apply, smul_apply, smul_eq_mul]
  ring

/-- **The product rule with zeros.** -/
theorem ddw_mul_of_vanish (w : List E) : ∀ {L P : E → ℂ} {s : ℕ}, ContDiffAt ℂ ω L t →
    ContDiffAt ℂ ω P t → (∀ u : List E, u.length < s → ddw u L t = 0) →
    (w.length < s → ddw w (fun z => L z * P z) t = 0) ∧
      (w.length = s → ddw w (fun z => L z * P z) t = ddw w L t * P t) := by
  induction w with
  | nil =>
    intro L P s _ _ h0
    refine ⟨fun hs => ?_, fun _ => rfl⟩
    have := h0 [] hs
    simp only [ddw_nil] at this ⊢
    rw [this, zero_mul]
  | cons v w ih =>
    intro L P s hL hP h0
    have hsplit : ddw (v :: w) (fun z => L z * P z) t
        = ddw w (fun z => dd v L z * P z) t + ddw w (fun z => L z * dd v P z) t := by
      rw [ddw_cons, ddw_congr_at w (dd_mul hL hP v)]
      exact ddw_add w ((contDiffAt_dd hL v).mul hP) (hL.mul (contDiffAt_dd hP v))
    rcases s with _ | s
    · exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => by simp at h⟩
    · have h1 := ih (s := s) (contDiffAt_dd hL v) hP (fun u hu => h0 (v :: u) (by simpa using hu))
      have h2 := ih (s := s + 1) hL (contDiffAt_dd hP v) h0
      refine ⟨fun hlen => ?_, fun hlen => ?_⟩
      · have hl : w.length < s := by simpa using hlen
        rw [hsplit, h1.1 hl, h2.1 (by omega), add_zero]
      · have hl : w.length = s := by simpa using hlen
        rw [hsplit, h1.2 hl, h2.1 (by omega), add_zero]
        rfl

/-! ### Commutation -/

theorem dd_comm (hF : ContDiffAt ℂ ω F t) (u v : E) :
    dd u (dd v F) =ᶠ[𝓝 t] dd v (dd u F) := by
  filter_upwards [eventually_contDiffAt hF] with z hz
  have hd : DifferentiableAt ℂ (fderiv ℂ F) z :=
    (hz.fderiv_right (m := ω) le_rfl).differentiableAt (by simp)
  have key : ∀ a b : E, dd a (dd b F) z = fderiv ℂ (fderiv ℂ F) z a b := by
    intro a b
    show fderiv ℂ (fun y => fderiv ℂ F y b) z a = _
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [key, key]
  exact hz.isSymmSndFDerivAt_of_omega u v

theorem ddw_perm {w w' : List E} (h : w.Perm w') : ∀ {F : E → ℂ}, ContDiffAt ℂ ω F t →
    ddw w F t = ddw w' F t := by
  induction h with
  | nil => exact fun _ => rfl
  | cons x _ ih => exact fun hF => ih (contDiffAt_dd hF x)
  | swap x y l => exact fun hF => ddw_congr_at l (dd_comm hF x y)
  | trans _ _ ih1 ih2 => exact fun hF => (ih1 hF).trans (ih2 hF)

/-! ### Lines -/

theorem hasDerivAt_line {z v : E} {x : ℂ} (hF : ContDiffAt ℂ ω F (z + x • v)) :
    HasDerivAt (fun y : ℂ => F (z + y • v)) (dd v F (z + x • v)) x := by
  have h1 : HasDerivAt (fun y : ℂ => z + y • v) v x := by
    simpa using ((hasDerivAt_id x).smul_const v).const_add z
  have := (differentiableAt_of hF).hasFDerivAt.comp_hasDerivAt x h1
  exact this

theorem iteratedDeriv_line (i : ℕ) : ∀ {F : E → ℂ}, (∀ z, ContDiffAt ℂ ω F z) → ∀ (z v : E)
    (x : ℂ), iteratedDeriv i (fun y : ℂ => F (z + y • v)) x
      = ddw (List.replicate i v) F (z + x • v) := by
  induction i with
  | zero => exact fun _ _ _ _ => by simp
  | succ i ih =>
    intro F hF z v x
    have hd : deriv (fun y : ℂ => F (z + y • v)) = fun y => dd v F (z + y • v) :=
      funext fun y => (hasDerivAt_line (hF _)).deriv
    rw [iteratedDeriv_succ', hd, ih (fun z => contDiffAt_dd (hF z) v), List.replicate_succ,
      ddw_cons]

/-! ### Cauchy's estimates -/

theorem norm_dd_le (hF : ∀ z, ContDiffAt ℂ ω F z) {z v : E} {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ x : ℂ, ‖x‖ = ρ → ‖F (z + x • v)‖ ≤ M) : ‖dd v F z‖ ≤ M / ρ := by
  have hdiff : Differentiable ℂ (fun y : ℂ => F (z + y • v)) := fun y =>
    (hasDerivAt_line (hF _)).differentiableAt
  have h0 : deriv (fun y : ℂ => F (z + y • v)) 0 = dd v F z := by
    have := (hasDerivAt_line (z := z) (v := v) (x := 0) (hF _)).deriv
    simpa using this
  rw [← h0]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiff.diffContOnCl
    fun y hy => hM y (by simpa using hy)

/-- **Cauchy's estimate** for an iterated directional derivative. -/
theorem norm_ddw_le (w : List E) : ∀ {F : E → ℂ}, (∀ z, ContDiffAt ℂ ω F z) → ∀ {z : E}
    {ρ V M : ℝ}, 0 < ρ → (∀ v ∈ w, ‖v‖ ≤ V) →
    (∀ z', ‖z' - z‖ ≤ w.length * (ρ * V) → ‖F z'‖ ≤ M) → ‖ddw w F z‖ ≤ M / ρ ^ w.length := by
  induction w with
  | nil =>
    intro F _ z ρ V M _ _ hM
    simpa using hM z (by simp)
  | cons v w ih =>
    intro F hF z ρ V M hρ hV hM
    have hvV : ‖v‖ ≤ V := hV v (by simp)
    have hV0 : 0 ≤ V := (norm_nonneg v).trans hvV
    have := ih (F := dd v F) (fun z => contDiffAt_dd (hF z) v) (z := z) (ρ := ρ) (V := V)
      (M := M / ρ) hρ (fun u hu => hV u (by simp [hu])) (fun z' hz' =>
        norm_dd_le hF hρ fun x hx => hM _ (by
          have h1 : ‖z' + x • v - z‖ ≤ ‖z' - z‖ + ρ * V := by
            have : z' + x • v - z = (z' - z) + x • v := by abel
            rw [this]
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul, hx]
            exact mul_le_mul_of_nonneg_left hvV hρ.le
          have h2 : (((v :: w).length : ℕ) : ℝ) = w.length + 1 := by simp
          rw [h2]
          linarith))
    rw [ddw_cons, List.length_cons, pow_succ', ← div_div]
    exact this

/-! ### Change of directions -/

/-- **Words in linear combinations.** -/
theorem norm_ddw_le_of_basis {ι : Type*} [Fintype ι] (B : ι → E) {c ε : ℝ} (hc : 0 ≤ c)
    (n : ℕ) : ∀ {F : E → ℂ}, ContDiffAt ℂ ω F t →
    (∀ u : List ι, u.length = n → ‖ddw (u.map B) F t‖ ≤ ε) →
    ∀ vs : List E, vs.length = n →
      (∀ v ∈ vs, ∃ a : ι → ℂ, v = ∑ i, a i • B i ∧ ∀ i, ‖a i‖ ≤ c) →
      ‖ddw vs F t‖ ≤ (Fintype.card ι * c) ^ n * ε := by
  induction n with
  | zero =>
    intro F _ h vs hvs _
    obtain rfl := List.length_eq_zero_iff.mp hvs
    simpa using h [] rfl
  | succ n ih =>
    intro F hF h vs hvs hcomb
    rcases vs with _ | ⟨v, vs⟩
    · simp at hvs
    obtain ⟨a, rfl, ha⟩ := hcomb v (by simp)
    have hdd : dd (∑ i, a i • B i) F = fun z => ∑ i, a i * dd (B i) F z := by
      funext z
      simp [dd, map_sum]
    rw [ddw_cons, hdd]
    have hsum : ddw vs (fun z => ∑ i, a i * dd (B i) F z) t
        = ∑ i, a i * ddw vs (dd (B i) F) t := by
      rw [ddw_sum Finset.univ vs (G := fun i z => a i * dd (B i) F z)
        (fun i _ => contDiffAt_const.mul (contDiffAt_dd hF (B i)))]
      exact Finset.sum_congr rfl fun i _ => ddw_const_mul (a i) vs (contDiffAt_dd hF (B i))
    rw [hsum]
    have hterm : ∀ i, ‖a i * ddw vs (dd (B i) F) t‖ ≤ c * ((Fintype.card ι * c) ^ n * ε) := by
      intro i
      rw [norm_mul]
      refine mul_le_mul (ha i) ?_ (norm_nonneg _) hc
      exact ih (contDiffAt_dd hF (B i)) (fun u hu => h (i :: u) (by simp [hu])) vs
        (by simpa using hvs) fun v hv => hcomb v (by simp [hv])
    calc ‖∑ i, a i * ddw vs (dd (B i) F) t‖
        ≤ ∑ i, ‖a i * ddw vs (dd (B i) F) t‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, c * ((Fintype.card ι * c) ^ n * ε) := Finset.sum_le_sum fun i _ => hterm i
      _ = (Fintype.card ι * c) ^ (n + 1) * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Words in linear combinations vanish when the words in the vectors of the family do. -/
theorem ddw_eq_zero_of_basis {ι : Type*} [Fintype ι] (B : ι → E) (n : ℕ) : ∀ {F : E → ℂ},
    ContDiffAt ℂ ω F t → (∀ u : List ι, u.length = n → ddw (u.map B) F t = 0) →
    ∀ vs : List E, vs.length = n → (∀ v ∈ vs, ∃ a : ι → ℂ, v = ∑ i, a i • B i) →
      ddw vs F t = 0 := by
  induction n with
  | zero =>
    intro F _ h vs hvs _
    obtain rfl := List.length_eq_zero_iff.mp hvs
    simpa using h [] rfl
  | succ n ih =>
    intro F hF h vs hvs hcomb
    rcases vs with _ | ⟨v, vs⟩
    · simp at hvs
    obtain ⟨a, rfl⟩ := hcomb v (by simp)
    have hdd : dd (∑ i, a i • B i) F = fun z => ∑ i, a i * dd (B i) F z := by
      funext z
      simp [dd, map_sum]
    rw [ddw_cons, hdd, ddw_sum Finset.univ vs (G := fun i z => a i * dd (B i) F z)
      (fun i _ => contDiffAt_const.mul (contDiffAt_dd hF (B i)))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ddw_const_mul (a i) vs (contDiffAt_dd hF (B i)),
      ih (contDiffAt_dd hF (B i)) (fun u hu => h (i :: u) (by simp [hu])) vs
        (by simpa using hvs) fun v hv => hcomb v (by simp [hv]), mul_zero]

/-! ### Translations and lines, locally -/

theorem ddw_comp_add_right (u : List E) : ∀ (F : E → ℂ) (t : E),
    ddw u (fun z => F (z + t)) = fun z => ddw u F (z + t) := by
  induction u with
  | nil => exact fun _ _ => rfl
  | cons v u ih =>
    intro F t
    have h : dd v (fun z => F (z + t)) = fun z => dd v F (z + t) := by
      funext z
      simp only [dd, fderiv_comp_add_right]
    rw [ddw_cons, h, ih]
    rfl

theorem iteratedDeriv_line_at (i : ℕ) {z v : E} {x : ℂ} : ∀ {F : E → ℂ},
    ContDiffAt ℂ ω F (z + x • v) →
    iteratedDeriv i (fun y : ℂ => F (z + y • v)) x = ddw (List.replicate i v) F (z + x • v) := by
  induction i with
  | zero => exact fun _ => by simp
  | succ i ih =>
    intro F hF
    have hcont : ContinuousAt (fun y : ℂ => z + y • v) x := by fun_prop
    have hev : deriv (fun y : ℂ => F (z + y • v)) =ᶠ[𝓝 x] fun y => dd v F (z + y • v) := by
      filter_upwards [hcont.eventually (eventually_contDiffAt hF)] with y hy
      exact (hasDerivAt_line hy).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ih (contDiffAt_dd hF v), List.replicate_succ,
      ddw_cons]

/-- **The identity theorem**: an analytic function all of whose derivatives vanish at a point
vanishes near it. -/
theorem eventually_zero_of_ddw (hF : ContDiffAt ℂ ω F t) (h : ∀ vs : List E, ddw vs F t = 0) :
    F =ᶠ[𝓝 t] 0 := by
  obtain ⟨r, hr, han⟩ := hF.analyticAt.exists_ball_analyticOnNhd
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hr) fun z hz => ?_
  by_cases hw : z - t = 0
  · rw [sub_eq_zero.mp hw]
    exact h []
  set w := z - t with hwdef
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hwr : ‖w‖ < r := by simpa [hwdef, dist_eq_norm] using hz
  set g : ℂ → ℂ := fun x => F (t + x • w) with hg
  have hmem : ∀ x ∈ Metric.ball (0 : ℂ) (r / ‖w‖), t + x • w ∈ Metric.ball t r := by
    intro x hx
    rw [mem_ball_zero_iff, lt_div_iff₀ hwpos] at hx
    simpa [dist_eq_norm, norm_smul] using hx
  have hgan : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (r / ‖w‖)) := fun x hx =>
    (han _ (hmem x hx)).comp (f := fun x : ℂ => t + x • w)
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (r / ‖w‖) := Metric.mem_ball_self (by positivity)
  have hderiv : ∀ i, iteratedDeriv i g 0 = 0 := by
    intro i
    have hFt : ContDiffAt ℂ ω F (t + (0 : ℂ) • w) := by simpa using hF
    rw [hg, iteratedDeriv_line_at i hFt]
    simpa using h (List.replicate i w)
  have htop : analyticOrderAt g 0 = ⊤ := by
    by_contra hne
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hne
    have h1 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hgan _ h0)
      (n := N + 1)).mpr fun i _ => hderiv i
    rw [← hN] at h1
    exact absurd h1 (by exact_mod_cast Nat.not_succ_le_self N)
  have hev : g =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp htop
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (r / ‖w‖) := by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hwpos, one_mul]
    exact hwr
  have := hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) _).isPreconnected h0 hev h1
  simpa [hg, hwdef] using this

end Azurite.SchneiderBeta
