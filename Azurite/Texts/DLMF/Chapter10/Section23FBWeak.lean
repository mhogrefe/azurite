/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Inversion

@[expose] public section

/-!
# A Riemann–Lebesgue lemma for uniformly bounded kernels

If `|K_n| ≤ C`, and `∫_{(−∞,b]} K_n dm → 0` for all `b`, and `∫ K_n dm → 0`, then `∫ fK_n dm → 0` for
all `f ∈ L¹(m)` (`tendsto_integral_mul_of_bounded`; `m` finite): Dynkin's `π`–`λ` theorem, then density
of simple functions.
-/

open Set Filter Topology MeasureTheory

namespace Azurite.DLMF

variable {m : Measure ℝ} [IsFiniteMeasure m] {K : ℕ → ℝ → ℂ} {C : ℝ}

theorem tendsto_setIntegral_of_Iic (hi : ∀ n, Integrable (K n) m) (hb : ∀ n, ∀ᵐ t ∂m, ‖K n t‖ ≤ C)
    (h : ∀ b : ℝ, Tendsto (fun n => ∫ t in Iic b, K n t ∂m) atTop (𝓝 0))
    (hu : Tendsto (fun n => ∫ t, K n t ∂m) atTop (𝓝 0)) {s : Set ℝ} (hs : MeasurableSet s) :
    Tendsto (fun n => ∫ t in s, K n t ∂m) atTop (𝓝 0) := by
  induction s, hs using MeasurableSpace.induction_on_inter
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic with
  | empty => simp
  | basic t ht => obtain ⟨b, rfl⟩ := ht; exact h b
  | compl t ht ih =>
    have h1 := hu.sub ih
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    rw [← integral_add_compl ht (hi n), add_sub_cancel_left]
  | iUnion f hd hf ih =>
    have e : ∀ n, ∫ t in ⋃ i, f i, K n t ∂m = ∑' i, ∫ t in f i, K n t ∂m := fun n =>
      integral_iUnion hf hd (hi n).integrableOn
    simp only [e]
    have hsum : Summable fun i => C * m.real (f i) := by
      refine Summable.mul_left _ ?_
      have := ENNReal.summable_toReal (f := fun i => m (f i)) (by
        rw [← measure_iUnion hd hf]; exact measure_ne_top _ _)
      exact this
    have h1 := tendsto_tsum_of_dominated_convergence (f := fun n i => ∫ t in f i, K n t ∂m)
      (g := fun _ => (0 : ℂ)) (𝓕 := atTop) hsum ih (Eventually.of_forall fun n i =>
        norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
          (ae_restrict_of_ae (hb n)))
    simpa using h1

theorem tendsto_integral_mul_of_bounded (hC : 0 ≤ C) (hm : ∀ n, AEStronglyMeasurable (K n) m)
    (hb : ∀ n, ∀ᵐ t ∂m, ‖K n t‖ ≤ C)
    (h : ∀ b : ℝ, Tendsto (fun n => ∫ t in Iic b, K n t ∂m) atTop (𝓝 0))
    (hu : Tendsto (fun n => ∫ t, K n t ∂m) atTop (𝓝 0)) {f : ℝ → ℂ} (hf : Integrable f m) :
    Tendsto (fun n => ∫ t, f t * K n t ∂m) atTop (𝓝 0) := by
  have hi : ∀ n, Integrable (K n) m := fun n =>
    (integrable_const C).mono' (hm n) (hb n)
  have hfi : ∀ g : ℝ → ℂ, Integrable g m → ∀ n, Integrable (fun t => g t * K n t) m := fun g hg n =>
    hg.mul_bdd (hm n) (hb n)
  refine Integrable.induction (fun f => Tendsto (fun n => ∫ t, f t * K n t ∂m) atTop (𝓝 0))
    ?_ ?_ ?_ ?_ hf
  · intro c s hs _
    have h1 := (tendsto_setIntegral_of_Iic hi hb h hu hs).const_mul c
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [← integral_const_mul, ← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    by_cases ht : t ∈ s
    · rw [indicator_of_mem ht, indicator_of_mem ht]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]
  · intro f g _ hf hg h1 h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    rw [← integral_add (hfi f hf n) (hfi g hg n)]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring)
  · refine isClosed_of_closure_subset fun f hf => ?_
    rw [mem_ofPred_eq, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / (2 * (C + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_zero_right] at h1 ⊢
    have h2 : ‖∫ t, (f t - g t) * K n t ∂m‖ ≤ C * dist f g := by
      rw [L1.dist_eq_integral_dist, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((((L1.integrable_coeFn f).sub
        (L1.integrable_coeFn g)).norm.const_mul C).congr
          (Eventually.of_forall fun t => by simp only [Pi.sub_apply, dist_eq_norm])) ?_
      filter_upwards [hb n] with t ht
      rw [norm_mul, dist_eq_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    have h3 : ∫ t, f t * K n t ∂m = (∫ t, (f t - g t) * K n t ∂m) + ∫ t, g t * K n t ∂m := by
      rw [← integral_add (hfi (fun t => f t - g t)
        ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)) n) (hfi g (L1.integrable_coeFn g) n)]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [h3]
    have h4 : C * dist f g < ε / 2 := by
      have h5 : dist f g * (2 * (C + 1)) < ε := (lt_div_iff₀ (by positivity)).1 hfg
      nlinarith [dist_nonneg (x := f) (y := g)]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · intro f g hfg _ h1
    refine h1.congr fun n => integral_congr_ae ?_
    filter_upwards [hfg] with t ht
    rw [ht]

end Azurite.DLMF
