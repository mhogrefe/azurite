/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Asymp

@[expose] public section

/-!
# §7.13: enumerating a zero set by increasing modulus (generic form)

A set `P` of zeros comes with:
- a coordinate `r` with `r(v)² ≤ |v|²`;
- squares `{r < X_N}` containing exactly `N − 1` elements of `P` for all large `N`;
- for each element of large modulus, an index `k` with `|v|² ≈ p_k` and `r(v)² ≈ p_k`, and a
  property `Q v k` (the asymptotics).

Then `P` is enumerated by increasing modulus, with `Q (z n) (n + 1)` for all large `n`
(`enum_generic`). This is `enum_of_count` with the specific data of §7.13(i)–(ii) abstracted.
-/

open Complex Filter Topology Set

namespace Azurite.DLMF

/-- **Generic enumeration by modulus.** -/
theorem enum_generic {P : Set ℂ} {r : ℂ → ℝ} {X p : ℕ → ℝ} {Q : ℂ → ℕ → Prop}
    (hrn : ∀ v, r v ^ 2 ≤ ‖v‖ ^ 2) (hXm : Monotone X)
    (hX0 : ∀ N, 0 ≤ X N) (hXub : ∀ t : ℝ, ∃ N, t ≤ X N ^ 2)
    (hXp : ∀ N, 1 ≤ N → X N ^ 2 ≤ p N - 1 / 4) (hgap : ∀ k, p k + 1 / 4 < p (k + 1) - 1 / 4)
    (hidx : ∀ v ∈ P, ∀ k N, 1 ≤ N → |r v ^ 2 - p k| ≤ 1 / 4 → (r v < X N ↔ k + 1 ≤ N))
    (hcount : ∃ N₀ : ℕ, ∀ N ≥ N₀, {v | v ∈ P ∧ r v < X N}.Finite ∧
      ({v | v ∈ P ∧ r v < X N}.ncard : ℝ) = N - 1)
    (hdata : ∃ S₁ : ℝ, ∀ v ∈ P, S₁ ≤ ‖v‖ ^ 2 → ∃ k : ℕ, 1 ≤ k ∧ |‖v‖ ^ 2 - p k| ≤ 1 / 4 ∧
      |r v ^ 2 - p k| ≤ 1 / 4 ∧ Q v k) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ P) ∧ (∀ v ∈ P, ∃! n, z n = v) ∧
      Monotone (fun n => ‖z n‖) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, Q (z n) (n + 1) := by
  classical
  obtain ⟨N₀, hN₀⟩ := hcount
  obtain ⟨S₁, hdata⟩ := hdata
  set Fs : ℕ → Set ℂ := fun N => {v | v ∈ P ∧ r v < X N} with hFs
  have hpmono : StrictMono p := strictMono_nat_of_lt_succ fun k => by linarith [hgap k]
  obtain ⟨K₁, hK₁⟩ := hXub S₁
  set K₀ := max (max N₀ 1) K₁
  have hK₀N : N₀ ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hK₀1 : 1 ≤ K₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hK₀S : S₁ ≤ X K₀ ^ 2 :=
    hK₁.trans (pow_le_pow_left₀ (hX0 _) (hXm (le_max_right _ _)) 2)
  have hFsub : ∀ {a b : ℕ}, a ≤ b → Fs a ⊆ Fs b := fun h v hv =>
    ⟨hv.1, lt_of_lt_of_le hv.2 (hXm h)⟩
  have hfin : ∀ N ≥ K₀, (Fs N).Finite := fun N hN => (hN₀ N (hK₀N.trans hN)).1
  have hcardF : ∀ N ≥ K₀, ((Fs N).ncard : ℝ) = N - 1 := fun N hN => (hN₀ N (hK₀N.trans hN)).2
  have hlarge : ∀ v ∈ P, ∀ N ≥ K₀, X N ≤ r v → S₁ ≤ ‖v‖ ^ 2 := by
    intro v hv N hN h
    have h1 : X N ^ 2 ≤ r v ^ 2 := pow_le_pow_left₀ (hX0 _) h 2
    have h2 : X K₀ ^ 2 ≤ X N ^ 2 := pow_le_pow_left₀ (hX0 _) (hXm hN) 2
    linarith [hrn v]
  set band : ℕ → Set ℂ := fun k => Fs (k + 1) \ Fs k with hband
  have hband1 : ∀ k ≥ K₀, (band k).ncard = 1 := by
    intro k hk
    have h := Set.ncard_sdiff_add_ncard_of_subset (hFsub (Nat.le_succ k)) (hfin (k + 1) (by omega))
    have h1 := hcardF (k + 1) (by omega)
    have h2 := hcardF k hk
    have : ((band k).ncard : ℝ) + (k - 1) = (k + 1 : ℕ) - 1 := by
      rw [← h1, ← h2]; exact_mod_cast h
    push_cast at this
    exact_mod_cast (by linarith : ((band k).ncard : ℝ) = 1)
  have hbandex : ∀ k ≥ K₀, ∃ a, band k = {a} := fun k hk => Set.ncard_eq_one.1 (hband1 k hk)
  set b : ℕ → ℂ := fun k => if hk : K₀ ≤ k then Classical.choose (hbandex k hk) else 0 with hb
  have hbspec : ∀ k ≥ K₀, band k = {b k} := fun k hk => by
    simp only [hb, hk, ↓reduceDIte]; exact Classical.choose_spec (hbandex k hk)
  have hbmem : ∀ k ≥ K₀, b k ∈ band k := fun k hk => by rw [hbspec k hk]; exact rfl
  have hbidx : ∀ k ≥ K₀, |‖b k‖ ^ 2 - p k| ≤ 1 / 4 ∧ Q (b k) k := by
    intro k hk
    obtain ⟨⟨hv, hlt1⟩, hn⟩ := hbmem k hk
    have hge : X k ≤ r (b k) := by
      by_contra h; push Not at h; exact hn ⟨hv, h⟩
    obtain ⟨k', -, hn', hr', hQ⟩ := hdata (b k) hv (hlarge _ hv k hk hge)
    have i1 := (hidx _ hv k' (k + 1) (by omega) hr').1 hlt1
    have i2 : ¬ (k' + 1 ≤ k) := fun h => by
      have := (hidx _ hv k' k (by omega) hr').2 h; linarith
    have : k' = k := by omega
    subst this
    exact ⟨hn', hQ⟩
  set T : Finset ℂ := (hfin K₀ le_rfl).toFinset with hT
  have hTmem : ∀ v, v ∈ T ↔ v ∈ Fs K₀ := fun v => Set.Finite.mem_toFinset _
  set L : List ℂ := T.toList.mergeSort (fun a b => decide (‖a‖ ≤ ‖b‖)) with hL
  have hLperm : L.Perm T.toList := List.mergeSort_perm _ _
  have hLmem : ∀ v, v ∈ L ↔ v ∈ Fs K₀ := fun v => by
    rw [hLperm.mem_iff, Finset.mem_toList, hTmem]
  have hLnodup : L.Nodup := hLperm.nodup_iff.2 (Finset.nodup_toList T)
  have hLsorted : L.Pairwise (fun a b => decide (‖a‖ ≤ ‖b‖)) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; linarith)
      (fun a b => by simp; exact le_total _ _) _
  have hLlen : L.length + 1 = K₀ := by
    have h1 : L.length = T.card := by rw [hLperm.length_eq, Finset.length_toList]
    have h2 := hcardF K₀ le_rfl
    rw [Set.ncard_eq_toFinset_card _ (hfin K₀ le_rfl), ← hT] at h2
    have : (L.length : ℝ) = K₀ - 1 := by rw [h1]; exact h2
    have : ((L.length + 1 : ℕ) : ℝ) = K₀ := by push_cast; linarith
    exact_mod_cast this
  have hTnorm : ∀ v ∈ Fs K₀, ‖v‖ ^ 2 < p K₀ - 1 / 4 := by
    intro v ⟨hv, hlt⟩
    by_cases hS : S₁ ≤ ‖v‖ ^ 2
    · obtain ⟨k', -, hn', hr', -⟩ := hdata v hv hS
      have i1 := (hidx v hv k' K₀ hK₀1 hr').1 hlt
      have hk' : p k' ≤ p (K₀ - 1) := hpmono.monotone (by omega)
      have hg := hgap (K₀ - 1)
      rw [show K₀ - 1 + 1 = K₀ by omega] at hg
      rw [abs_le] at hn'
      linarith
    · push Not at hS; linarith [hXp K₀ hK₀1]
  set z : ℕ → ℂ := fun n => if h : n < L.length then L.get ⟨n, h⟩ else b (n + 1) with hz
  have hzL : ∀ n (h : n < L.length), z n = L.get ⟨n, h⟩ := fun n h => by simp [hz, h]
  have hzb : ∀ n, L.length ≤ n → z n = b (n + 1) := fun n h => by simp [hz, not_lt.2 h]
  refine ⟨z, ?_, ?_, ?_, L.length, fun n hn => ?_⟩
  · intro n
    by_cases h : n < L.length
    · rw [hzL n h]; exact ((hLmem _).1 (List.get_mem _ _)).1
    · rw [hzb n (not_lt.1 h)]; exact (hbmem (n + 1) (by omega)).1.1
  · intro v hv
    by_cases hT' : v ∈ Fs K₀
    · obtain ⟨n, hn, hvn⟩ := List.getElem_of_mem ((hLmem v).2 hT')
      refine ⟨n, by show z n = v; rw [hzL n hn]; exact hvn, fun m hm => ?_⟩
      have hm : z m = v := hm
      by_cases h : m < L.length
      · rw [hzL m h] at hm
        exact (hLnodup.getElem_inj_iff).1 (hm.trans hvn.symm)
      · rw [hzb m (not_lt.1 h)] at hm
        have := (hbmem (m + 1) (by omega)).2
        rw [hm] at this
        exact absurd (hFsub (by omega) hT') this
    · have hex : ∃ N, r v < X N := by
        obtain ⟨N, hN⟩ := hXub (r v ^ 2 + 1)
        refine ⟨N, ?_⟩
        by_contra h; push Not at h
        have := pow_le_pow_left₀ (hX0 N) h 2
        linarith
      set N := Nat.find hex
      have hN := Nat.find_spec hex
      have hNK : K₀ < N := by
        by_contra h; push Not at h
        exact hT' ⟨hv, lt_of_lt_of_le hN (hXm h)⟩
      have hNmin : ¬ r v < X (N - 1) := Nat.find_min hex (by omega)
      have hvb : v ∈ band (N - 1) := by
        refine ⟨⟨hv, by rw [show N - 1 + 1 = N by omega]; exact hN⟩, fun h => hNmin h.2⟩
      rw [hbspec (N - 1) (by omega)] at hvb
      have hvb' : v = b (N - 1) := hvb
      refine ⟨N - 2, ?_, fun m hm => ?_⟩
      · show z (N - 2) = v
        rw [hzb (N - 2) (by omega), show N - 2 + 1 = N - 1 by omega, hvb']
      · have hm : z m = v := hm
        by_cases h : m < L.length
        · rw [hzL m h] at hm
          have := (hLmem _).1 (List.get_mem L ⟨m, h⟩)
          rw [hm] at this; exact absurd this hT'
        · rw [hzb m (not_lt.1 h)] at hm
          have h1 := hbmem (m + 1) (by omega)
          rw [hm, hvb'] at h1
          have h2 := hbmem (N - 1) (by omega)
          by_contra hne
          rcases lt_or_gt_of_ne (show m + 1 ≠ N - 1 by omega) with hlt | hlt
          · exact h2.2 (hFsub (by omega) h1.1)
          · exact h1.2 (hFsub (by omega) h2.1)
  · refine monotone_nat_of_le_succ fun n => ?_
    by_cases h1 : n + 1 < L.length
    · rw [hzL n (by omega), hzL (n + 1) h1]
      have := List.pairwise_iff_getElem.1 hLsorted n (n + 1) (by omega) h1 (by omega)
      simpa using this
    by_cases h2 : n < L.length
    · rw [hzL n h2, hzb (n + 1) (by omega)]
      have hK : n + 1 + 1 = K₀ := by omega
      have hv := (hLmem _).1 (List.get_mem L ⟨n, h2⟩)
      have hb := (hbidx (n + 1 + 1) (by omega)).1
      have ht := hTnorm _ hv
      rw [hK] at hb
      rw [abs_le] at hb
      have : ‖L.get ⟨n, h2⟩‖ ^ 2 ≤ ‖b (n + 1 + 1)‖ ^ 2 := by rw [hK]; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    · rw [hzb n (by omega), hzb (n + 1) (by omega)]
      have ha := (hbidx (n + 1) (by omega)).1
      have hb := (hbidx (n + 1 + 1) (by omega)).1
      have hg := hgap (n + 1)
      rw [abs_le] at ha hb
      have : ‖b (n + 1)‖ ^ 2 ≤ ‖b (n + 1 + 1)‖ ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  · rw [hzb n hn]
    exact (hbidx (n + 1) (by omega)).2

end Azurite.DLMF
