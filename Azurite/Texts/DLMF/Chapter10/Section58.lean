/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section57
public import Azurite.Texts.DLMF.Chapter10.Section53

@[expose] public section

/-!
# DLMF §10.58: Zeros of the spherical Bessel functions

* `nthPosZero f m`: the `m`-th positive zero of `f`, as the least zero after the `(m − 1)`-th (`nthPosZero f 0 = 0`). It is what it should be
  if the positive zeros of `f` are unbounded and finitely many in every `(0, R]` (`nthPosZero_spec`).
* `a_{n,m}`, `b_{n,m}`, `a′_{n,m}`, `b′_{n,m}` (`sphAZero`, `sphBZero`, `sphADZero`, `sphBDZero`) are defined with it, with DLMF's
  convention `a′_{0,1} = 0`. `dlmf_10_58_zeros`, `dlmf_10_58_zeros_deriv`: all four sequences exist, increase and contain every positive
  zero. The zeros of `𝗃_n′`, `𝗒_n′` are unbounded by Rolle's theorem, and do not accumulate because `𝗃_n′`, `𝗒_n′` are holomorphic in
  `ℂ ∖ {0}` and do not vanish near `0` (except at `0`).
* **10.58.1** (`dlmf_10_58_1`), **10.58.2** (`dlmf_10_58_2`).
* DLMF says that there are no simple relations for the zeros of the derivatives in general; for `n = 0` there are:
  `a′_{0,m+1} = a_{1,m}`, `b′_{0,m} = b_{1,m}` (`sphADZero_zero`), as `𝗃_0′ = −𝗃_1`, `𝗒_0′ = −𝗒_1`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### The `m`-th positive zero -/

/-- The `m`-th positive zero of `f`, `m ≥ 1`; `nthPosZero f 0 = 0`. -/
noncomputable def nthPosZero (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => sInf {x | nthPosZero f m < x ∧ f x = 0}

/-- `f` has positive zeros beyond every bound, but finitely many in every `(0, R]`. -/
structure HasZeroSeq (f : ℝ → ℝ) : Prop where
  finite : ∀ R : ℝ, {x | 0 < x ∧ x ≤ R ∧ f x = 0}.Finite
  unbounded : ∀ R : ℝ, ∃ x, 0 < x ∧ R < x ∧ f x = 0

theorem HasZeroSeq.isLeast {f : ℝ → ℝ} (hf : HasZeroSeq f) {a : ℝ} (ha : 0 ≤ a) :
    IsLeast {x | a < x ∧ f x = 0} (sInf {x | a < x ∧ f x = 0}) := by
  obtain ⟨y, hy0, hy, hfy⟩ := hf.unbounded a
  have hfin : ({x | a < x ∧ f x = 0} ∩ Iic y).Finite :=
    (hf.finite y).subset fun x ⟨⟨h1, h2⟩, h3⟩ => ⟨ha.trans_lt h1, h3, h2⟩
  obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := hfin.exists_minimal ⟨y, ⟨hy, hfy⟩, le_rfl⟩
  have hl : IsLeast {x | a < x ∧ f x = 0} p := by
    refine ⟨hp1, fun x hx => ?_⟩
    rcases le_total x y with h | h
    · by_contra hlt
      exact hlt (hp3 ⟨hx, h⟩ (not_le.1 hlt).le)
    · exact le_trans hp2 h
  rwa [hl.csInf_eq]

theorem nthPosZero_nonneg {f : ℝ → ℝ} (hf : HasZeroSeq f) (m : ℕ) : 0 ≤ nthPosZero f m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (hf.isLeast ih).1.1.le

/-- `nthPosZero f 1 < nthPosZero f 2 < ⋯` are exactly the positive zeros of `f`. -/
theorem nthPosZero_spec {f : ℝ → ℝ} (hf : HasZeroSeq f) :
    (∀ m, 1 ≤ m → 0 < nthPosZero f m ∧ f (nthPosZero f m) = 0) ∧ StrictMono (nthPosZero f) ∧
      ∀ x, 0 < x → f x = 0 → ∃ m, 1 ≤ m ∧ x = nthPosZero f m := by
  have hl : ∀ m, IsLeast {x | nthPosZero f m < x ∧ f x = 0} (nthPosZero f (m + 1)) := fun m => hf.isLeast (nthPosZero_nonneg hf m)
  have hmono : StrictMono (nthPosZero f) := strictMono_nat_of_lt_succ fun m => (hl m).1.1
  refine ⟨fun m hm => ?_, hmono, fun x hx h => ?_⟩
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨(nthPosZero_nonneg hf p).trans_lt (hl p).1.1, (hl p).1.2⟩
  · by_contra hne
    have hlt : ∀ m, nthPosZero f m < x := fun m => by
      induction m with
      | zero => exact hx
      | succ m ih => exact lt_of_le_of_ne ((hl m).2 ⟨ih, h⟩) fun he => hne ⟨m + 1, by omega, he.symm⟩
    refine Set.infinite_of_injective_forall_mem (f := fun m => nthPosZero f (m + 1)) (fun a b hab => ?_) (fun m => ?_) (hf.finite x)
    · simpa using hmono.injective hab
    · exact ⟨(nthPosZero_nonneg hf m).trans_lt (hl m).1.1, (hlt _).le, (hl m).1.2⟩

/-- Any increasing enumeration of the positive zeros is `nthPosZero`. -/
theorem nthPosZero_eq {f : ℝ → ℝ} {g : ℕ → ℝ} (h1 : ∀ m, 1 ≤ m → 0 < g m ∧ f (g m) = 0) (h2 : StrictMono fun m => g (m + 1))
    (h3 : ∀ x, 0 < x → f x = 0 → ∃ m, 1 ≤ m ∧ x = g m) {m : ℕ} (hm : 1 ≤ m) : nthPosZero f m = g m := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine IsLeast.csInf_eq ⟨h1 1 le_rfl, fun x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := h3 x hx.1 hx.2
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact h2.monotone (Nat.zero_le p)
  | succ m hm ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [nthPosZero, ih]
    refine IsLeast.csInf_eq ⟨⟨h2 (Nat.lt_succ_self p), (h1 _ (by omega)).2⟩, fun x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := h3 x ((h1 _ hm).1.trans hx.1) hx.2
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact h2.monotone (h2.lt_iff_lt.1 hx.1)

theorem nthPosZero_congr {f g : ℝ → ℝ} (h : ∀ x, 0 < x → (f x = 0 ↔ g x = 0)) (hf : HasZeroSeq f) : nthPosZero f = nthPosZero g := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [nthPosZero, nthPosZero, ← ih]
    congr 1
    ext x
    exact and_congr_right fun hx => h x ((nthPosZero_nonneg hf m).trans_lt hx)

/-! ### Finitely many zeros in `(0, R]` -/

/-- A function holomorphic in `ℂ ∖ {0}` without zeros near `0` has finitely many zeros in `(0, R]`. -/
theorem finite_pos_zeros {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {0}ᶜ) (h0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z ≠ 0) (R : ℝ) :
    {x : ℝ | 0 < x ∧ x ≤ R ∧ F x = 0}.Finite := by
  by_contra hinf
  have hinf' : ((fun x : ℝ => (x : ℂ)) '' {x : ℝ | 0 < x ∧ x ≤ R ∧ F x = 0}).Infinite :=
    Set.Infinite.image ofReal_injective.injOn hinf
  obtain ⟨p, -, hp⟩ := hinf'.exists_accPt_of_subset_isCompact (isCompact_closedBall (0 : ℂ) R) (by
    rintro _ ⟨x, ⟨h1, h2, -⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg h1.le]; exact h2)
  have hfr : ∃ᶠ z in 𝓝[≠] p, F z = 0 := (accPt_iff_frequently_nhdsNE.1 hp).mono fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hz; exact hx.2.2
  rcases eq_or_ne p 0 with rfl | hp0
  · exact hfr h0
  · have hc : IsPreconnected ({0}ᶜ : Set ℂ) := (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
    have hz := (hF.analyticOnNhd isOpen_compl_singleton).eqOn_zero_of_preconnected_of_frequently_eq_zero hc hp0 hfr
    obtain ⟨w, hw1, hw2⟩ := (h0.and (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
    exact hw1 (hz hw2)

theorem differentiableOn_sph (n : ℕ) : DifferentiableOn ℂ (sphJ n) {0}ᶜ ∧ DifferentiableOn ℂ (sphY n) {0}ᶜ :=
  ⟨fun _ hz => (hasDerivAt_sphJ_rayleigh n hz).differentiableAt.differentiableWithinAt,
    fun _ hz => (hasDerivAt_sphY_rayleigh n hz).differentiableAt.differentiableWithinAt⟩

theorem eventually_sphJ_ne_zero (n : ℕ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), sphJ n z ≠ 0 := by
  have h := (sphJ_sphI1_at_zero n).1.eventually_ne (b₂ := 0) ?_
  · exact h.mono fun z hz h0 => hz (by rw [h0, zero_div])
  · have hs := sqrt_pi_ne_zero_complex
    have hG : Gamma ((n : ℂ) + 3 / 2) ≠ 0 := by
      have := Gamma_nat_half_ne (n + 1)
      rwa [show (((n + 1 : ℕ) : ℂ) + 1 / 2) = n + 3 / 2 by push_cast; ring] at this
    exact mul_ne_zero (mul_ne_zero (div_ne_zero hs two_ne_zero) (pow_ne_zero _ (by norm_num))) (inv_ne_zero hG)

/-- `z^{n+1}𝗒_n(z) → −(2n − 1)!!`. -/
theorem tendsto_sphY_at_zero (n : ℕ) :
    Tendsto (fun z : ℂ => z ^ (n + 1) * sphY n z) (𝓝[≠] 0) (𝓝 (-((2 * n - 1).doubleFactorial : ℂ))) := by
  have h := (sphY_sphK_at_zero n).1
  have hs := sqrt_pi_ne_zero_complex
  rw [cGamma_nat_add_half, show (2 : ℂ) ^ n * (((2 * n - 1).doubleFactorial : ℂ) * ((√π : ℝ) : ℂ) / 2 ^ n) / ((√π : ℝ) : ℂ) =
    ((2 * n - 1).doubleFactorial : ℂ) by field_simp] at h
  exact h

theorem eventually_sphY_ne_zero (n : ℕ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), sphY n z ≠ 0 :=
  ((tendsto_sphY_at_zero n).eventually_ne (neg_ne_zero.2 (doubleFactorial_cast_ne_zero _))).mono fun z hz h0 =>
    hz (by rw [h0, mul_zero])

/-- `z^{n+2}𝗒_n′(z) → (n + 1)(2n − 1)!!`. -/
theorem eventually_deriv_sphY_ne_zero (n : ℕ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (sphY n) z ≠ 0 := by
  have h := ((tendsto_sphY_at_zero n).const_mul (n : ℂ)).sub (tendsto_sphY_at_zero (n + 1))
  have e : (n : ℂ) * -((2 * n - 1).doubleFactorial : ℂ) - -((2 * (n + 1) - 1).doubleFactorial : ℂ) =
      (n + 1) * ((2 * n - 1).doubleFactorial : ℂ) := by
    rcases n with _ | n
    · norm_num [Nat.doubleFactorial]
    · rw [show 2 * (n + 1 + 1) - 1 = 2 * (n + 1) - 1 + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * (n + 1) - 1 + 2 = 2 * n + 3 by omega]
      push_cast; ring
  rw [e] at h
  have hne := h.eventually_ne (mul_ne_zero (Nat.cast_add_one_ne_zero n) (doubleFactorial_cast_ne_zero _))
  filter_upwards [hne, eventually_mem_nhdsWithin] with z hz hz0 h0
  refine hz ?_
  have hz0' : z ≠ 0 := hz0
  rw [(hasDerivAt_sphY_rayleigh n hz0').deriv] at h0
  have h1 := congrArg (fun w => z ^ (n + 2) * w) h0
  simp only [mul_zero] at h1
  rw [← h1, show n + 1 + 1 = n + 1 + 1 from rfl, pow_succ z (n + 1)]
  field_simp
  ring

theorem eventually_deriv_sphJ_ne_zero (n : ℕ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (sphJ n) z ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (deriv (sphJ n)) univ := ((sphJ_entire n).differentiableOn.analyticOnNhd isOpen_univ).deriv
  rcases (ha 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h
    have hc := is_const_of_deriv_eq_zero (sphJ_entire n) fun z => hz (mem_univ z)
    obtain ⟨hj, hj0⟩ := (dlmf_10_21_i_J (half_nonneg n)).1 1 le_rfl
    have hp := sphJr_pos_of_lt n (half_pos hj) (half_lt_self hj)
    have h1 := ((sphJr_sphYr_zeros n hj).1.2 ⟨1, le_rfl, rfl⟩)
    rw [sphJr, hc _ ((besselJZero (n + 1 / 2) 1 : ℝ) : ℂ)] at hp
    exact hp.ne' h1
  · exact h

/-! ### The real derivatives -/

/-- On `(0, ∞)` the derivatives of `𝗃_n`, `𝗒_n` are real. -/
theorem deriv_sph_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (sphJ n) x = ((deriv (sphJr n) x : ℝ) : ℂ) ∧ deriv (sphY n) x = ((deriv (sphYr n) x : ℝ) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have key : ∀ {F : ℂ → ℂ} {f : ℝ → ℝ}, DifferentiableAt ℂ F x → DifferentiableAt ℝ f x → (∀ y : ℝ, 0 < y → F y = f y) →
      deriv F x = ((deriv f x : ℝ) : ℂ) := fun {F f} hF hf h => by
    have h1 := hF.hasDerivAt.comp_ofReal
    have h2 := hf.hasDerivAt.ofReal_comp
    exact h1.unique (h2.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) h))
  exact ⟨key (hasDerivAt_sphJ_rayleigh n hx0).differentiableAt (hasDerivAt_sphJr n hx).differentiableAt
      fun y hy => sphJ_eq_sphJr n hy,
    key (hasDerivAt_sphY_rayleigh n hx0).differentiableAt (hasDerivAt_sphYr n hx).differentiableAt fun y hy => sphY_eq_sphYr n hy⟩

/-! ### The zero sequences exist -/

theorem hasZeroSeq_of_enum {f : ℝ → ℝ} {g : ℕ → ℝ} (hfin : ∀ R : ℝ, {x | 0 < x ∧ x ≤ R ∧ f x = 0}.Finite)
    (h1 : ∀ m, 1 ≤ m → 0 < g m ∧ f (g m) = 0) (h2 : StrictMono fun m => g (m + 1)) : HasZeroSeq f := by
  refine ⟨hfin, fun R => ?_⟩
  by_contra hb
  push Not at hb
  refine Set.infinite_of_injective_forall_mem (f := fun m => g (m + 1)) h2.injective (fun m => ?_) (hfin R)
  obtain ⟨a, b⟩ := h1 (m + 1) (by omega)
  exact ⟨a, not_lt.1 fun h => hb _ a h b, b⟩

theorem hasZeroSeq_sph (n : ℕ) : HasZeroSeq (sphJr n) ∧ HasZeroSeq (sphYr n) := by
  have hJ := dlmf_10_21_i_J (half_nonneg n)
  have hY := dlmf_10_21_i_Y (half_nonneg n)
  constructor
  · refine hasZeroSeq_of_enum (g := besselJZero (n + 1 / 2)) (fun R => ?_) (fun m hm =>
      ⟨(hJ.1 m hm).1, (sphJr_sphYr_zeros n (hJ.1 m hm).1).1.2 ⟨m, hm, rfl⟩⟩) hJ.2.1
    refine (finite_pos_zeros (differentiableOn_sph n).1 (eventually_sphJ_ne_zero n) R).subset fun x hx => ⟨hx.1, hx.2.1, ?_⟩
    rw [sphJ_eq_sphJr n hx.1, hx.2.2, ofReal_zero]
  · refine hasZeroSeq_of_enum (g := besselYZero (n + 1 / 2)) (fun R => ?_) (fun m hm =>
      ⟨(hY.1 m hm).1, (sphJr_sphYr_zeros n (hY.1 m hm).1).2.2 ⟨m, hm, rfl⟩⟩) hY.2.1
    refine (finite_pos_zeros (differentiableOn_sph n).2 (eventually_sphY_ne_zero n) R).subset fun x hx => ⟨hx.1, hx.2.1, ?_⟩
    rw [sphY_eq_sphYr n hx.1, hx.2.2, ofReal_zero]

/-- Rolle: the zeros of `f′` are unbounded if those of `f` are. -/
theorem HasZeroSeq.deriv {f : ℝ → ℝ} (hf : HasZeroSeq f) (hd : ∀ x, 0 < x → DifferentiableAt ℝ f x)
    (hfin : ∀ R : ℝ, {x | 0 < x ∧ x ≤ R ∧ deriv f x = 0}.Finite) : HasZeroSeq (deriv f) := by
  refine ⟨hfin, fun R => ?_⟩
  obtain ⟨a, ha0, ha, hfa⟩ := hf.unbounded R
  obtain ⟨b, -, hb, hfb⟩ := hf.unbounded a
  obtain ⟨c, hc, h⟩ := exists_deriv_eq_zero hb
    (fun x hx => (hd x (ha0.trans_le hx.1)).continuousAt.continuousWithinAt) (hfa.trans hfb.symm)
  exact ⟨c, ha0.trans hc.1, ha.trans hc.1, h⟩

theorem hasZeroSeq_deriv_sph (n : ℕ) : HasZeroSeq (deriv (sphJr n)) ∧ HasZeroSeq (deriv (sphYr n)) := by
  obtain ⟨hJ, hY⟩ := hasZeroSeq_sph n
  constructor
  · refine hJ.deriv (fun x hx => (hasDerivAt_sphJr n hx).differentiableAt) fun R => ?_
    refine (finite_pos_zeros ((differentiableOn_sph n).1.deriv isOpen_compl_singleton) (eventually_deriv_sphJ_ne_zero n)
      R).subset fun x hx => ⟨hx.1, hx.2.1, ?_⟩
    rw [(deriv_sph_ofReal n hx.1).1, hx.2.2, ofReal_zero]
  · refine hY.deriv (fun x hx => (hasDerivAt_sphYr n hx).differentiableAt) fun R => ?_
    refine (finite_pos_zeros ((differentiableOn_sph n).2.deriv isOpen_compl_singleton) (eventually_deriv_sphY_ne_zero n)
      R).subset fun x hx => ⟨hx.1, hx.2.1, ?_⟩
    rw [(deriv_sph_ofReal n hx.1).2, hx.2.2, ofReal_zero]

/-! ### The notation of §10.58 -/

/-- `a_{n,m}`, the `m`-th positive zero of `𝗃_n`. -/
noncomputable def sphAZero (n m : ℕ) : ℝ := nthPosZero (sphJr n) m

/-- `b_{n,m}`, the `m`-th positive zero of `𝗒_n`. -/
noncomputable def sphBZero (n m : ℕ) : ℝ := nthPosZero (sphYr n) m

/-- `a′_{n,m}`, the `m`-th positive zero of `𝗃_n′`, "except that for `n = 0` we count `x = 0` as the first zero of `𝗃_0′(x)`". -/
noncomputable def sphADZero (n m : ℕ) : ℝ := nthPosZero (deriv (sphJr n)) (if n = 0 then m - 1 else m)

/-- `b′_{n,m}`, the `m`-th positive zero of `𝗒_n′`. -/
noncomputable def sphBDZero (n m : ℕ) : ℝ := nthPosZero (deriv (sphYr n)) m

/-- `a_{n,1} < a_{n,2} < ⋯` are exactly the positive zeros of `𝗃_n`, and `b_{n,1} < b_{n,2} < ⋯` those of `𝗒_n`. -/
theorem dlmf_10_58_zeros (n : ℕ) :
    ((∀ m, 1 ≤ m → 0 < sphAZero n m ∧ sphJr n (sphAZero n m) = 0) ∧ StrictMono (sphAZero n) ∧
      ∀ x, 0 < x → sphJr n x = 0 → ∃ m, 1 ≤ m ∧ x = sphAZero n m) ∧
    ((∀ m, 1 ≤ m → 0 < sphBZero n m ∧ sphYr n (sphBZero n m) = 0) ∧ StrictMono (sphBZero n) ∧
      ∀ x, 0 < x → sphYr n x = 0 → ∃ m, 1 ≤ m ∧ x = sphBZero n m) :=
  ⟨nthPosZero_spec (hasZeroSeq_sph n).1, nthPosZero_spec (hasZeroSeq_sph n).2⟩

theorem deriv_sphJr_zero_zero : deriv (sphJr 0) 0 = 0 := by
  have h : HasDerivAt (sphJr 0) (-sphJ 1 ((0 : ℝ) : ℂ)).re 0 := hasDerivAt_re_comp (hasDerivAt_sphJ_zero ((0 : ℝ) : ℂ))
  rw [h.deriv]; simp [sphJ]

/-- `a′_{n,1} < a′_{n,2} < ⋯` are exactly the positive zeros of `𝗃_n′`, `n ≥ 1`; for `n = 0` they are `0` and the positive zeros of
`𝗃_0′`; `b′_{n,1} < b′_{n,2} < ⋯` are exactly the positive zeros of `𝗒_n′`. -/
theorem dlmf_10_58_zeros_deriv (n : ℕ) :
    ((∀ m, 1 ≤ m → 0 < sphADZero (n + 1) m ∧ deriv (sphJr (n + 1)) (sphADZero (n + 1) m) = 0) ∧
      StrictMono (sphADZero (n + 1)) ∧
      ∀ x, 0 < x → deriv (sphJr (n + 1)) x = 0 → ∃ m, 1 ≤ m ∧ x = sphADZero (n + 1) m) ∧
    (sphADZero 0 1 = 0 ∧ (∀ m, 1 ≤ m → deriv (sphJr 0) (sphADZero 0 m) = 0) ∧ (StrictMono fun m => sphADZero 0 (m + 1)) ∧
      ∀ x, 0 ≤ x → deriv (sphJr 0) x = 0 → ∃ m, 1 ≤ m ∧ x = sphADZero 0 m) ∧
    ((∀ m, 1 ≤ m → 0 < sphBDZero n m ∧ deriv (sphYr n) (sphBDZero n m) = 0) ∧ StrictMono (sphBDZero n) ∧
      ∀ x, 0 < x → deriv (sphYr n) x = 0 → ∃ m, 1 ≤ m ∧ x = sphBDZero n m) := by
  refine ⟨nthPosZero_spec (hasZeroSeq_deriv_sph (n + 1)).1, ?_, nthPosZero_spec (hasZeroSeq_deriv_sph n).2⟩
  obtain ⟨h1, h2, h3⟩ := nthPosZero_spec (hasZeroSeq_deriv_sph 0).1
  refine ⟨rfl, fun m hm => ?_, h2, fun x hx h => ?_⟩
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
    change deriv (sphJr 0) (nthPosZero (deriv (sphJr 0)) p) = 0
    rcases p with _ | p
    · exact deriv_sphJr_zero_zero
    · exact (h1 _ (by omega)).2
  · rcases hx.eq_or_lt with rfl | hx
    · exact ⟨1, le_rfl, rfl⟩
    · obtain ⟨m, -, hm⟩ := h3 x hx h
      exact ⟨m + 1, by omega, hm⟩

/-! ### The formulas -/

/-- **DLMF 10.58.1**. -/
theorem dlmf_10_58_1 (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sphAZero n m = besselJZero (n + 1 / 2) m ∧ sphBZero n m = besselYZero (n + 1 / 2) m := by
  have hJ := dlmf_10_21_i_J (half_nonneg n)
  have hY := dlmf_10_21_i_Y (half_nonneg n)
  exact ⟨nthPosZero_eq (fun k hk => ⟨(hJ.1 k hk).1, (sphJr_sphYr_zeros n (hJ.1 k hk).1).1.2 ⟨k, hk, rfl⟩⟩) hJ.2.1
      (fun x hx h => (sphJr_sphYr_zeros n hx).1.1 h) hm,
    nthPosZero_eq (fun k hk => ⟨(hY.1 k hk).1, (sphJr_sphYr_zeros n (hY.1 k hk).1).2.2 ⟨k, hk, rfl⟩⟩) hY.2.1
      (fun x hx h => (sphJr_sphYr_zeros n hx).2.1 h) hm⟩

/-- At a zero `x > 0` of `G`: `(√(½π/·)·G)′(x) = √(π/(2x))·G′(x)`. -/
theorem deriv_sphPre_mul_of_zero {f G : ℂ → ℂ} (hf : ∀ w ≠ 0, f w = sphPre w * G w) {x : ℝ} (hx : 0 < x)
    (hG : DifferentiableAt ℂ G x) (h0 : G x = 0) : deriv f x = ((√(π / (2 * x)) : ℝ) : ℂ) * deriv G x := by
  have hs : (x : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  have he : f =ᶠ[𝓝 (x : ℂ)] fun w => sphPre w * G w := Filter.eventually_of_mem (isOpen_ne.mem_nhds (slitPlane_ne_zero hs)) hf
  rw [he.deriv_eq, ((hasDerivAt_sphPre hs).fun_mul hG.hasDerivAt).deriv, h0, mul_zero, zero_add, sphPre_ofReal hx, sphPreR,
    div_div]

/-- **DLMF 10.58.2**. -/
theorem dlmf_10_58_2 (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    deriv (sphJ n) (sphAZero n m) = ((√(π / (2 * besselJZero (n + 1 / 2) m)) : ℝ) : ℂ) *
      deriv (besselJ (n + 1 / 2)) (besselJZero (n + 1 / 2) m) ∧
    deriv (sphY n) (sphBZero n m) = ((√(π / (2 * besselYZero (n + 1 / 2) m)) : ℝ) : ℂ) *
      deriv (besselY (n + 1 / 2)) (besselYZero (n + 1 / 2) m) := by
  obtain ⟨hJ, hJ0⟩ := (dlmf_10_21_i_J (half_nonneg n)).1 m hm
  obtain ⟨hY, hY0⟩ := (dlmf_10_21_i_Y (half_nonneg n)).1 m hm
  rw [← cast_half] at hJ0 hY0
  rw [(dlmf_10_58_1 n hm).1, (dlmf_10_58_1 n hm).2]
  exact ⟨deriv_sphPre_mul_of_zero (fun _ hw => (dlmf_10_47_3 n hw).1) hJ
      (hasDerivAt_besselJ _ (Complex.ofReal_mem_slitPlane.2 hJ)).differentiableAt hJ0,
    deriv_sphPre_mul_of_zero (fun _ _ => rfl) hY
      (hasDerivAt_besselY_rec _ (Complex.ofReal_mem_slitPlane.2 hY)).differentiableAt hY0⟩

/-- `a_{n,m} < a_{n+1,m} < a_{n,m+1}`, `b_{n,m} < b_{n+1,m} < b_{n,m+1}` (from 10.21.2). -/
theorem sphAZero_interlace (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (sphAZero n m < sphAZero (n + 1) m ∧ sphAZero (n + 1) m < sphAZero n (m + 1)) ∧
    (sphBZero n m < sphBZero (n + 1) m ∧ sphBZero (n + 1) m < sphBZero n (m + 1)) := by
  have hm' : 1 ≤ m + 1 := by omega
  rw [(dlmf_10_58_1 n hm).1, (dlmf_10_58_1 n hm).2, (dlmf_10_58_1 (n + 1) hm).1, (dlmf_10_58_1 (n + 1) hm).2,
    (dlmf_10_58_1 n hm').1, (dlmf_10_58_1 n hm').2]
  exact sph_zeros_interlace n hm

/-- `a′_{0,m+1} = a_{1,m}`, `b′_{0,m} = b_{1,m}`. -/
theorem sphADZero_zero (m : ℕ) : sphADZero 0 (m + 1) = sphAZero 1 m ∧ sphBDZero 0 m = sphBZero 1 m := by
  have hJ : ∀ x : ℝ, 0 < x → (deriv (sphJr 0) x = 0 ↔ sphJr 1 x = 0) := fun x hx => by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have h := (deriv_sph_ofReal 0 hx).1
    rw [(hasDerivAt_sphJ_rayleigh 0 hx0).deriv, Nat.cast_zero, zero_div, zero_mul, zero_add, neg_one_mul,
      sphJ_eq_sphJr 1 hx] at h
    have h' : -sphJr 1 x = deriv (sphJr 0) x := by exact_mod_cast h
    rw [← h', neg_eq_zero]
  have hY : ∀ x : ℝ, 0 < x → (deriv (sphYr 0) x = 0 ↔ sphYr 1 x = 0) := fun x hx => by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have h := (deriv_sph_ofReal 0 hx).2
    rw [(hasDerivAt_sphY_rayleigh 0 hx0).deriv, Nat.cast_zero, zero_div, zero_mul, zero_add, neg_one_mul,
      sphY_eq_sphYr 1 hx] at h
    have h' : -sphYr 1 x = deriv (sphYr 0) x := by exact_mod_cast h
    rw [← h', neg_eq_zero]
  exact ⟨congrFun (nthPosZero_congr hJ (hasZeroSeq_deriv_sph 0).1) m, congrFun (nthPosZero_congr hY (hasZeroSeq_deriv_sph 0).2) m⟩

end Azurite.DLMF
