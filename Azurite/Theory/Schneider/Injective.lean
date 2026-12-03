/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Chudnovsky.Values

@[expose] public section

/-!
# `℘` determines the point up to sign and the lattice

From the differential equation `℘″ = 6℘² − g₂/2` alone (no zero counting):

* `eventually_eq_zero_of_second_order`: an analytic solution of `d″ = h·d` with
  `d(p) = d′(p) = 0` vanishes near `p` (compare the orders of the two sides);
* `sub_mem_lattice_of_eq`: `℘(p) = ℘(p′)` and `℘′(p) = ℘′(p′)` give `p − p′ ∈ Λ` — the
  functions `℘(z)` and `℘(z + p′ − p)` solve the same equation with the same data at `p`, so
  they agree, and a period of `℘` is a lattice point (the pole at `0`);
* `add_mem_lattice_of_eq`: `℘(p) = ℘(p′)` and `℘′(p) = −℘′(p′)` give `p + p′ ∈ Λ`;
* `two_mul_mem_lattice_of_deriv_eq_zero`: a zero of `℘′` is a half period.
-/

open Filter
open scoped Topology

namespace Azurite.Schneider

open PeriodPair Azurite.Chudnovsky

/-- An analytic solution of `d″ = h·d` with `d(p) = d′(p) = 0` vanishes near `p`. -/
theorem eventually_eq_zero_of_second_order {d h : ℂ → ℂ} {p : ℂ} (hd : AnalyticAt ℂ d p)
    (hh : AnalyticAt ℂ h p) (hode : ∀ᶠ z in 𝓝 p, deriv (deriv d) z = h z * d z)
    (h0 : d p = 0) (h1 : deriv d p = 0) : ∀ᶠ z in 𝓝 p, d z = 0 := by
  by_contra hcon
  have htop : meromorphicOrderAt d p ≠ ⊤ := by
    intro htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    apply hcon
    rw [eventually_nhdsWithin_iff] at htop
    filter_upwards [htop] with z hz
    by_cases hzp : z = p
    · rw [hzp, h0]
    · exact hz hzp
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
  have hpos : 0 < meromorphicOrderAt d p := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos hd.meromorphicAt]
    have := hd.continuousAt.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [← hn] at hpos
  have hn0 : 0 < n := by exact_mod_cast hpos
  have hd' : meromorphicOrderAt (deriv d) p = ((n - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hn0.ne') hn.symm
  have hpos' : 0 < meromorphicOrderAt (deriv d) p := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos hd.deriv.meromorphicAt]
    have := hd.deriv.continuousAt.tendsto
    rw [h1] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [hd'] at hpos'
  have hn1 : 0 < n - 1 := by exact_mod_cast hpos'
  have hd'' : meromorphicOrderAt (deriv (deriv d)) p = ((n - 1 - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hn1.ne') hd'
  have hmul : meromorphicOrderAt (deriv (deriv d)) p
      = meromorphicOrderAt h p + meromorphicOrderAt d p := by
    rw [← meromorphicOrderAt_mul hh.meromorphicAt hd.meromorphicAt]
    exact meromorphicOrderAt_congr (hode.filter_mono nhdsWithin_le_nhds)
  rw [hd'', ← hn] at hmul
  have hh0 := hh.meromorphicOrderAt_nonneg
  cases hm : meromorphicOrderAt h p with
  | top => rw [hm] at hmul; exact absurd hmul (by simp)
  | coe m =>
    rw [hm] at hmul hh0
    have hm0 : 0 ≤ m := by exact_mod_cast hh0
    have : n - 1 - 1 = m + n := by exact_mod_cast hmul
    omega

variable (L : PeriodPair)

/-- The lattice is countable. -/
theorem countable_lattice : ((L.lattice : Set ℂ)).Countable :=
  countable_of_Lindelof_of_discrete (X := L.lattice)

/-- **A period of `℘` near one point is a lattice point.** -/
theorem mem_lattice_of_eventually_eq {p c : ℂ} (hp : p ∉ L.lattice) (hpc : p + c ∉ L.lattice)
    (h : ∀ᶠ z in 𝓝 p, L.weierstrassP z = L.weierstrassP (z + c)) : c ∈ L.lattice := by
  by_contra hc
  -- the set where both functions are analytic
  set S : Set ℂ := (L.lattice : Set ℂ) ∪ (fun l => l - c) '' (L.lattice : Set ℂ) with hS
  have hScount : S.Countable := (countable_lattice L).union ((countable_lattice L).image _)
  have hpre : IsPreconnected Sᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hScount).2
  have hmem : ∀ z, z ∈ Sᶜ ↔ z ∉ L.lattice ∧ z + c ∉ L.lattice := by
    intro z
    simp only [hS, Set.mem_compl_iff, Set.mem_union, Set.mem_image, SetLike.mem_coe, not_or,
      not_exists, not_and]
    refine and_congr_right fun _ => ⟨fun h1 h2 => h1 _ h2 (by ring), fun h1 l hl hlz => ?_⟩
    rw [← hlz] at h1
    exact h1 (by simpa using hl)
  have han1 : AnalyticOnNhd ℂ L.weierstrassP Sᶜ := fun z hz =>
    L.analyticOnNhd_weierstrassP z ((hmem z).mp hz).1
  have han2 : AnalyticOnNhd ℂ (fun z => L.weierstrassP (z + c)) Sᶜ := fun z hz =>
    (L.analyticOnNhd_weierstrassP (z + c) ((hmem z).mp hz).2).comp
      (f := fun z : ℂ => z + c) (by fun_prop)
  have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 hpre ((hmem p).mpr ⟨hp, hpc⟩) h
  -- near `0`
  have hord := L.order_weierstrassP 0 (zero_mem _)
  have hanc : AnalyticAt ℂ (fun z => L.weierstrassP (z + c)) 0 := by
    have : AnalyticAt ℂ L.weierstrassP (0 + c) := by
      rw [zero_add]; exact L.analyticOnNhd_weierstrassP c hc
    exact this.comp (f := fun z : ℂ => z + c) (by fun_prop)
  have hev : L.weierstrassP =ᶠ[𝓝[≠] (0 : ℂ)] fun z => L.weierstrassP (z + c) := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z + c ∉ L.lattice := by
      have hcont : ContinuousAt (fun z : ℂ => z + c) 0 := by fun_prop
      have := hcont.eventually (by
        rw [zero_add]; exact (isOpen_compl_lattice L).mem_nhds hc : ∀ᶠ w in 𝓝 (0 + c),
          w ∈ (L.lattice : Set ℂ)ᶜ)
      exact this
    have h2 := L.compl_lattice_sdiff_singleton_mem_nhds 0
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [h1, h2] with z hz1 hz2 hz0
    refine heq ((hmem z).mpr ⟨fun hzl => hz2 ⟨hzl, hz0⟩, hz1⟩)
  have := meromorphicOrderAt_congr hev
  rw [hord] at this
  have hnn := hanc.meromorphicOrderAt_nonneg
  rw [← this] at hnn
  exact absurd hnn (by decide)

/-- **`℘(p) = ℘(p′)` and `℘′(p) = ℘′(p′)` give `p ≡ p′` modulo the lattice.** -/
theorem sub_mem_lattice_of_eq {p p' : ℂ} (hp : p ∉ L.lattice) (hp' : p' ∉ L.lattice)
    (h : L.weierstrassP p = L.weierstrassP p')
    (h' : L.derivWeierstrassP p = L.derivWeierstrassP p') : p - p' ∈ L.lattice := by
  set c := p' - p with hc
  have hpc : p + c = p' := by rw [hc]; ring
  suffices hcl : c ∈ L.lattice by
    have := neg_mem hcl
    rwa [hc, neg_sub] at this
  refine mem_lattice_of_eventually_eq L hp (by rw [hpc]; exact hp') ?_
  have hU := isOpen_compl_lattice L
  have hshift : ContinuousAt (fun z : ℂ => z + c) p := by fun_prop
  have hev2 : ∀ᶠ z in 𝓝 p, z + c ∉ L.lattice :=
    hshift.eventually (by rw [hpc]; exact hU.mem_nhds hp' : ∀ᶠ w in 𝓝 (p + c),
      w ∈ (L.lattice : Set ℂ)ᶜ)
  have hev1 : ∀ᶠ z in 𝓝 p, z ∉ L.lattice := hU.mem_nhds hp
  have hanP : AnalyticAt ℂ L.weierstrassP p := L.analyticOnNhd_weierstrassP p hp
  have hanPc : AnalyticAt ℂ (fun z => L.weierstrassP (z + c)) p := by
    have : AnalyticAt ℂ L.weierstrassP (p + c) := by
      rw [hpc]; exact L.analyticOnNhd_weierstrassP p' hp'
    exact this.comp (f := fun z : ℂ => z + c) (by fun_prop)
  set d : ℂ → ℂ := fun z => L.weierstrassP z - L.weierstrassP (z + c) with hd
  have hdan : AnalyticAt ℂ d p := hanP.sub hanPc
  -- the derivatives
  have hderiv : ∀ z, z ∉ L.lattice → z + c ∉ L.lattice →
      HasDerivAt d (L.derivWeierstrassP z - L.derivWeierstrassP (z + c)) z := by
    intro z hz hzc
    have h1 : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
      have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
      rwa [L.deriv_weierstrassP] at this
    have h2 : HasDerivAt L.weierstrassP (L.derivWeierstrassP (z + c)) (z + c) := by
      have := (L.analyticOnNhd_weierstrassP (z + c) hzc).differentiableAt.hasDerivAt
      rwa [L.deriv_weierstrassP] at this
    have h3 : HasDerivAt (fun z : ℂ => z + c) 1 z := (hasDerivAt_id z).add_const c
    have h4 := h2.comp z h3
    rw [mul_one] at h4
    exact h1.sub h4
  have hderiv2 : ∀ z, z ∉ L.lattice → z + c ∉ L.lattice →
      HasDerivAt (fun z => L.derivWeierstrassP z - L.derivWeierstrassP (z + c))
        (6 * L.weierstrassP z ^ 2 - L.g₂ / 2 - (6 * L.weierstrassP (z + c) ^ 2 - L.g₂ / 2)) z := by
    intro z hz hzc
    have h1 : HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z := by
      have := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
      rwa [deriv_derivWeierstrassP L hz] at this
    have h2 : HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP (z + c) ^ 2 - L.g₂ / 2)
        (z + c) := by
      have := (L.analyticOnNhd_derivWeierstrassP (z + c) hzc).differentiableAt.hasDerivAt
      rwa [deriv_derivWeierstrassP L hzc] at this
    have h3 : HasDerivAt (fun z : ℂ => z + c) 1 z := (hasDerivAt_id z).add_const c
    have h4 := h2.comp z h3
    rw [mul_one] at h4
    exact h1.sub h4
  have hdd : deriv d =ᶠ[𝓝 p] fun z => L.derivWeierstrassP z - L.derivWeierstrassP (z + c) := by
    filter_upwards [hev1, hev2] with z hz hzc
    exact (hderiv z hz hzc).deriv
  have hode : ∀ᶠ z in 𝓝 p, deriv (deriv d) z
      = (6 * (L.weierstrassP z + L.weierstrassP (z + c))) * d z := by
    filter_upwards [hdd.eventually_nhds, hev1, hev2] with z hz hz1 hz2
    have hz' : deriv d =ᶠ[𝓝 z] fun z => L.derivWeierstrassP z - L.derivWeierstrassP (z + c) := hz
    rw [hz'.deriv_eq, (hderiv2 z hz1 hz2).deriv]
    show _ = 6 * (L.weierstrassP z + L.weierstrassP (z + c))
      * (L.weierstrassP z - L.weierstrassP (z + c))
    ring
  have hzero := eventually_eq_zero_of_second_order hdan
    ((analyticAt_const (v := (6 : ℂ))).mul (hanP.add hanPc)) hode
    (by show L.weierstrassP p - L.weierstrassP (p + c) = 0; rw [hpc, h, sub_self])
    (by rw [hdd.eq_of_nhds, hpc, h', sub_self])
  filter_upwards [hzero] with z hz
  exact sub_eq_zero.mp hz

/-- **`℘(p) = ℘(p′)` and `℘′(p) = −℘′(p′)` give `p ≡ −p′` modulo the lattice.** -/
theorem add_mem_lattice_of_eq {p p' : ℂ} (hp : p ∉ L.lattice) (hp' : p' ∉ L.lattice)
    (h : L.weierstrassP p = L.weierstrassP p')
    (h' : L.derivWeierstrassP p = -L.derivWeierstrassP p') : p + p' ∈ L.lattice := by
  have := sub_mem_lattice_of_eq L hp (p' := -p') (fun hn => hp' (by simpa using neg_mem hn))
    (by rw [L.weierstrassP_neg, h]) (by rw [L.derivWeierstrassP_neg, h'])
  rwa [sub_neg_eq_add] at this

/-- **A zero of `℘′` is a half period.** -/
theorem two_mul_mem_lattice_of_deriv_eq_zero {p : ℂ} (hp : p ∉ L.lattice)
    (h : L.derivWeierstrassP p = 0) : 2 * p ∈ L.lattice := by
  have := add_mem_lattice_of_eq L hp hp rfl (by rw [h, neg_zero])
  rwa [← two_mul] at this

end Azurite.Schneider
