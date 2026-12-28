/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.RelEncl
public import Azurite.AzComplexBigExpFloat.CompoundParts

@[expose] public section

/-!
# Enclosures that converge, and loops whose attempts may fail

`ECv A x` asks for enclosures of `x` at every working precision.  `Ev A x` asks for them from some working precision on, which is all
that a loop needs in order to end.  A loop may use an attempt that gives no bracket at all (`noBracket`): the result is correct as long
as every bracket that decides the rounding is valid (`zivLoopCertified_eq_of_isSome`).
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-! ### The loop -/

/-- **The certified loop is correct if every deciding bracket is valid.** -/
theorem zivLoopCertified_eq_of_isSome (p : ℕ) [NeZero p] (mode : RoundingMode) (approx : ℕ → Roundable × Roundable) {v : ℝ}
    (hv : Irrational v) (w₀ : ℕ)
    (happrox : ∀ w, w₀ ≤ w → (roundingPossible (approx w).1 (approx w).2 p mode).isSome = true → IsBracket (approx w) v)
    (h : ∃ f : ℕ, (roundingPossible (approx (w₀ * 2 ^ f)).1 (approx (w₀ * 2 ^ f)).2 p mode).isSome = true) :
    zivLoopCertified approx p mode w₀ h = roundVal p mode (some (v : EReal)) := by
  rw [zivLoopCertified_eq_wf]
  have go : ∀ (n f : ℕ) (hf : ∀ g < f,
      (roundingPossible (approx (w₀ * 2 ^ g)).1 (approx (w₀ * 2 ^ g)).2 p mode).isSome = false),
      Nat.find h - f = n → zivLoopWF.go approx p mode w₀ h f hf = roundVal p mode (some (v : EReal)) := by
    intro n
    induction n with
    | zero =>
      intro f hf hn
      rw [zivLoopWF.go.eq_def]
      split
      · next r hr =>
        obtain ⟨lv, hv', h1, h2, h3, h4⟩ := happrox (w₀ * 2 ^ f) (Nat.le_mul_of_pos_right _ (by positivity)) (by rw [hr]; rfl)
        exact roundingPossible_eq' p mode h1 h2 h3.le h4 (Or.inr (not_mem_floatSet_of_irrational p hv)) hr
      · next hr =>
        have hspec := Nat.find_spec h
        rcases Nat.lt_or_eq_of_le (show Nat.find h ≤ f by omega) with hlt' | heq
        · rw [hf _ hlt'] at hspec; exact absurd hspec Bool.false_ne_true
        · rw [heq, hr] at hspec; exact absurd hspec Bool.false_ne_true
    | succ m ih =>
      intro f hf hn
      rw [zivLoopWF.go.eq_def]
      split
      · next r hr =>
        obtain ⟨lv, hv', h1, h2, h3, h4⟩ := happrox (w₀ * 2 ^ f) (Nat.le_mul_of_pos_right _ (by positivity)) (by rw [hr]; rfl)
        exact roundingPossible_eq' p mode h1 h2 h3.le h4 (Or.inr (not_mem_floatSet_of_irrational p hv)) hr
      · exact ih (f + 1) _ (by omega)
  exact go _ 0 _ rfl

/-- The bracket of an attempt that failed: it never decides the rounding. -/
def noBracket : Roundable × Roundable := (fun _ _ => (zero, .eq), fun _ _ => (one, .eq))

theorem roundingPossible_noBracket (p : ℕ) (mode : RoundingMode) : roundingPossible noBracket.1 noBracket.2 p mode = none := by
  unfold roundingPossible noBracket
  have h : eqIEEE zero one = false := by decide
  dsimp only
  rw [h]
  rfl

/-- The first one of some optional brackets that decides the rounding. -/
def firstBracket (p : ℕ) (mode : RoundingMode) (l : List (Unit → Option (Roundable × Roundable))) : Roundable × Roundable :=
  decidingOr p mode (fun _ => noBracket) l

theorem firstBracket_spec {p : ℕ} {mode : RoundingMode} {x : ℝ} {l : List (Unit → Option (Roundable × Roundable))}
    (hl : ∀ f ∈ l, ∀ q, f () = some q → IsBracket q x)
    (h : (roundingPossible (firstBracket p mode l).1 (firstBracket p mode l).2 p mode).isSome = true) :
    IsBracket (firstBracket p mode l) x := by
  induction l with
  | nil =>
    have : firstBracket p mode [] = noBracket := rfl
    rw [this, roundingPossible_noBracket] at h
    exact absurd h (by simp)
  | cons f t ih =>
    have ih' := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
    unfold firstBracket decidingOr at h ⊢
    split at h
    · next q hq =>
      split_ifs at h with hc
      · simp only [hc, ↓reduceIte]; exact hl f List.mem_cons_self q hq
      · simp only [hc]; exact ih' h
    · exact ih' h

/-- If one of the brackets decides the rounding, so does the result. -/
theorem firstBracket_isSome {p : ℕ} {mode : RoundingMode} {l : List (Unit → Option (Roundable × Roundable))}
    {f : Unit → Option (Roundable × Roundable)} (hf : f ∈ l) {q : Roundable × Roundable} (hq : f () = some q)
    (h : (roundingPossible q.1 q.2 p mode).isSome = true) :
    (roundingPossible (firstBracket p mode l).1 (firstBracket p mode l).2 p mode).isSome = true := by
  induction l with
  | nil => simp at hf
  | cons g t ih =>
    unfold firstBracket decidingOr
    split
    · next r hr =>
      split_ifs with hc
      · exact hc
      · rcases List.mem_cons.mp hf with rfl | hf'
        · rw [hq] at hr; obtain rfl := Option.some.inj hr; exact absurd h hc
        · exact ih hf'
    · next hr =>
      rcases List.mem_cons.mp hf with rfl | hf'
      · rw [hq] at hr; simp at hr
      · exact ih hf'

/-! ### Eventual enclosures -/

/-- From some working precision on, `A` agrees with enclosures of `x` whose widths tend to `0`. -/
def Ev (A : ℕ → Encl) (x : ℝ) : Prop := ∃ A' : ℕ → Encl, ECv A' x ∧ ∀ᶠ w in atTop, A w = A' w

variable {A B : ℕ → Encl} {x y : ℝ}

theorem ECv.ev (h : ECv A x) : Ev A x := ⟨A, h, .of_forall fun _ => rfl⟩

theorem Ev.congr' (h : Ev A x) (hB : ∀ᶠ w in atTop, B w = A w) : Ev B x := by
  obtain ⟨A', h1, h2⟩ := h
  refine ⟨A', h1, ?_⟩
  filter_upwards [h2, hB] with w a b
  exact b.trans a

/-- The enclosures get arbitrarily narrow. -/
theorem Ev.eventually (h : Ev A x) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ w in atTop, IsEnclW (A w) x δ := by
  obtain ⟨A', ⟨ε, hε, h1⟩, h2⟩ := h
  filter_upwards [h2, eventually_ge_atTop 64, hε.eventually (gt_mem_nhds hδ)] with w a b c
  obtain ⟨lo, hi, k1, k2, k3, k4, k5⟩ := h1 w b
  rw [a]
  exact ⟨lo, hi, k1, k2, k3, k4, k5.trans c.le⟩

/-- The enclosure by the neighboring floats of precision `w + 1`. -/
noncomputable def canonEncl (x : ℝ) (w : ℕ) : Encl :=
  ((roundVal (w + 1) .Floor (some (x : EReal))).1, (roundVal (w + 1) .Ceiling (some (x : EReal))).1)

theorem canonEncl_eCv (x : ℝ) : ECv (canonEncl x) x := by
  refine ⟨fun w => 4 * |x| * (1 / 2 : ℝ) ^ w, by simpa using tendsto_half_pow.const_mul (4 * |x|), fun w hw => ?_⟩
  obtain ⟨lo, hlo, l1, l2⟩ := roundVal_floor_abs (w + 1) x
  obtain ⟨hi, hhi, h1, h2⟩ := roundVal_ceiling_abs (w + 1) x
  rw [pow_succ] at l2 h2
  have : 0 ≤ |x| * (1 / 2 : ℝ) ^ w := by positivity
  exact ⟨lo, hi, hlo, hhi, l1, h1, by linarith⟩

theorem Ev.of_eventually (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ w in atTop, IsEnclW (A w) x δ) : Ev A x := by
  classical
  have h1 := h 1 one_pos
  refine ⟨fun w => if IsEncl (A w) x then A w else canonEncl x w, ?_, ?_⟩
  · have sound : ∀ w, 64 ≤ w → ∃ δ, IsEnclW (if IsEncl (A w) x then A w else canonEncl x w) x δ := fun w hw => by
      split_ifs with hc
      · exact isEnclW_of_isEncl hc
      · obtain ⟨ε, -, h2⟩ := canonEncl_eCv x; exact ⟨_, h2 w hw⟩
    choose! δ hδ using sound
    -- the smallest width
    have hex : ∀ w, ∃ η : ℝ, 0 ≤ η ∧ (64 ≤ w → IsEnclW (if IsEncl (A w) x then A w else canonEncl x w) x η ∧
        ∀ ζ, IsEnclW (if IsEncl (A w) x then A w else canonEncl x w) x ζ → η ≤ ζ) := fun w => by
      by_cases hw : 64 ≤ w
      · obtain ⟨lo, hi, k1, k2, k3, k4, -⟩ := hδ w hw
        refine ⟨hi - lo, by linarith, fun _ => ⟨⟨lo, hi, k1, k2, k3, k4, le_rfl⟩, fun ζ hζ => ?_⟩⟩
        obtain ⟨lo', hi', m1, m2, -, -, m5⟩ := hζ
        rw [k1, Option.some.injEq, EReal.coe_eq_coe_iff] at m1
        rw [k2, Option.some.injEq, EReal.coe_eq_coe_iff] at m2
        rw [m1, m2]; exact m5
      · exact ⟨0, le_rfl, fun h' => absurd h' hw⟩
    choose η h0 hη using hex
    refine ⟨η, ?_, fun w hw => (hη w hw).1⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((h (ε / 2) (by linarith)).and (eventually_ge_atTop 64))
    refine ⟨N, fun w hw => ?_⟩
    obtain ⟨a, b⟩ := hN w hw
    have := (hη w b).2 (ε / 2) (by rw [ite_eq_left (isEncl_of_isEnclW a)]; exact a)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 w)]
    linarith
  · filter_upwards [h1] with w hw
    exact (ite_eq_left (isEncl_of_isEnclW hw)).symm

theorem Ev.lin {x' y' d : AzBigExpFloat} {xv yv dv a b : ℝ} (hx : x'.toVal = some (xv : EReal)) (hy : y'.toVal = some (yv : EReal))
    (hd : d.toVal = some (dv : EReal)) (hd0 : 0 < dv) (hA : Ev A a) (hB : Ev B b) :
    Ev (linEncl x' y' d A B) ((xv * a + yv * b) / dv) := by
  obtain ⟨A', a1, a2⟩ := hA
  obtain ⟨B', b1, b2⟩ := hB
  refine (ECv.lin hx hy hd hd0 a1 b1).ev.congr' ?_
  filter_upwards [a2, b2] with w h1 h2
  unfold linEncl
  rw [h1, h2]

theorem Ev.prod (hA : Ev A x) (hx : 0 ≤ x) (hB : Ev B y) : Ev (prodEncl A B) (x * y) := by
  obtain ⟨A', a1, a2⟩ := hA
  obtain ⟨B', b1, b2⟩ := hB
  refine (a1.prod hx b1).ev.congr' ?_
  filter_upwards [a2, b2] with w h1 h2
  unfold prodEncl
  rw [h1, h2]

/-- Enclosures of a positive number, with lower ends that stay away from `0`. -/
theorem Ev.exists_pos (hB : Ev B y) (hy : 0 < y) : ∃ B' : ℕ → Encl, ECv B' y ∧ (∀ᶠ w in atTop, B w = B' w) ∧
    ∀ w, 64 ≤ w → ∃ l : ℝ, (B' w).1.toVal = some (l : EReal) ∧ y / 2 ≤ l := by
  classical
  obtain ⟨B₀, ⟨ε, hε, h1⟩, h2⟩ := hB
  obtain ⟨η, hη, g1⟩ := canonEncl_eCv y
  have hcan : ∀ w, 64 ≤ w → ∃ l : ℝ, (canonEncl y w).1.toVal = some (l : EReal) ∧ y / 2 ≤ l := fun w hw => by
    obtain ⟨lo, hlo, l1, l2⟩ := roundVal_floor_abs (w + 1) y
    refine ⟨lo, hlo, ?_⟩
    have := half_pow_le hw
    rw [abs_of_pos hy, pow_succ] at l2
    nlinarith
  let P : ℕ → Prop := fun w => ∃ l : ℝ, (B₀ w).1.toVal = some (l : EReal) ∧ y / 2 ≤ l
  refine ⟨fun w => if P w then B₀ w else canonEncl y w, ?_, ?_, fun w hw => ?_⟩
  · refine ⟨fun w => max (ε w) (η w), by simpa using hε.max hη, fun w hw => ?_⟩
    beta_reduce
    split_ifs
    · obtain ⟨lo, hi, k1, k2, k3, k4, k5⟩ := h1 w hw
      exact ⟨lo, hi, k1, k2, k3, k4, k5.trans (le_max_left _ _)⟩
    · obtain ⟨lo, hi, k1, k2, k3, k4, k5⟩ := g1 w hw
      exact ⟨lo, hi, k1, k2, k3, k4, k5.trans (le_max_right _ _)⟩
  · filter_upwards [h2, eventually_ge_atTop 64, hε.eventually (gt_mem_nhds (half_pos hy))] with w a b c
    obtain ⟨lo, hi, k1, k2, k3, k4, k5⟩ := h1 w b
    rw [a]
    exact (ite_eq_left ⟨lo, k1, by linarith⟩).symm
  · dsimp only
    by_cases hc : P w
    · rw [ite_eq_left hc]; exact hc
    · rw [ite_eq_right hc]; exact hcan w hw

theorem Ev.div (hA : Ev A x) (hB : Ev B y) (hy : 0 < y) : Ev (divEncl A B) (x / y) := by
  obtain ⟨A', a1, a2⟩ := hA
  obtain ⟨B', b1, b2, b3⟩ := hB.exists_pos hy
  refine (a1.div b1 (half_pos hy) b3).ev.congr' ?_
  filter_upwards [a2, b2] with w h1 h2
  unfold divEncl
  rw [h1, h2]

theorem isEncl_eq_ev {q : Encl} (h : IsEncl q x) (W : ℕ) : ∃ A : ℕ → Encl, ECv A x ∧ A W = q := by
  classical
  obtain ⟨δ, hδ⟩ := isEnclW_of_isEncl h
  obtain ⟨η, hη, g1⟩ := canonEncl_eCv x
  refine ⟨fun w => if w = W then q else canonEncl x w, ⟨fun w => if w = W then δ else η w, ?_, fun w hw => ?_⟩, by simp⟩
  · refine hη.congr' ?_
    filter_upwards [eventually_gt_atTop W] with w hw
    rw [ite_eq_right (by omega)]
  · beta_reduce
    split_ifs
    · exact hδ
    · exact g1 w hw

/-- The quotient at one working precision. -/
theorem divEncl_isEncl {W : ℕ} (hW : 64 ≤ W) (hA : IsEncl (A W) x) (hB : IsEnclPos (B W) y) : IsEncl (divEncl A B W) (x / y) := by
  classical
  obtain ⟨l, h, hl, hh, l0, l1, l2⟩ := hB
  have hy : 0 < y := lt_of_lt_of_le l0 l1
  obtain ⟨A', a1, a2⟩ := isEncl_eq_ev hA W
  obtain ⟨B₀, b1, b2, b3⟩ := (canonEncl_eCv y).ev.exists_pos hy
  obtain ⟨ε, hε, g⟩ := b1
  have hB' : ECv (fun w => if w = W then B W else B₀ w) y := by
    refine ⟨fun w => if w = W then h - l else ε w, hε.congr' ?_, fun w hw => ?_⟩
    · filter_upwards [eventually_gt_atTop W] with w hw
      rw [ite_eq_right (by omega)]
    · beta_reduce
      split_ifs
      · exact ⟨l, h, hl, hh, l1, l2, le_rfl⟩
      · exact g w hw
  have := isEncl_of_eCv (a1.div (β := min l (y / 2)) hB' (lt_min l0 (half_pos hy)) (fun w hw => by
    split_ifs
    · exact ⟨l, hl, min_le_left _ _⟩
    · obtain ⟨t, ht, ht2⟩ := b3 w hw
      exact ⟨t, ht, (min_le_right _ _).trans ht2⟩)) hW
  unfold divEncl at this ⊢
  simpa only [a2, ↓reduceIte] using this

/-- The linear combination at one working precision. -/
theorem linEncl_isEncl {x' y' d : AzBigExpFloat} {xv yv dv a b : ℝ} (hx : x'.toVal = some (xv : EReal))
    (hy : y'.toVal = some (yv : EReal)) (hd : d.toVal = some (dv : EReal)) (hd0 : 0 < dv) {W : ℕ} (hW : 64 ≤ W)
    (hA : IsEncl (A W) a) (hB : IsEncl (B W) b) : IsEncl (linEncl x' y' d A B W) ((xv * a + yv * b) / dv) := by
  obtain ⟨A', a1, a2⟩ := isEncl_eq_ev hA W
  obtain ⟨B', b1, b2⟩ := isEncl_eq_ev hB W
  have := isEncl_of_eCv (ECv.lin hx hy hd hd0 a1 b1) hW
  unfold linEncl at this ⊢
  rwa [a2, b2] at this

/-- The product at one working precision. -/
theorem prodEncl_isEncl {W : ℕ} (hW : 64 ≤ W) (hA : IsEncl (A W) x) (hx : 0 ≤ x) (hB : IsEncl (B W) y) :
    IsEncl (prodEncl A B W) (x * y) := by
  obtain ⟨A', a1, a2⟩ := isEncl_eq_ev hA W
  obtain ⟨B', b1, b2⟩ := isEncl_eq_ev hB W
  have := isEncl_of_eCv (a1.prod hx b1) hW
  unfold prodEncl at this ⊢
  rwa [a2, b2] at this

/-- **The logarithm.** -/
theorem Ev.ln (hA : Ev A x) (hx : 0 < x) : Ev (fun w => lnOfEncl (A w) w) (Real.log x) := by
  obtain ⟨A', ⟨ε, hε, h1⟩, a2, a3⟩ := hA.exists_pos hx
  refine Ev.of_eventually fun δ hδ => ?_
  have t1 := tendsto_lnW_add (abs_nonneg (Real.log x)) 0
  have t2 := t1.add ((hε.div_const (x / 2)).const_mul 5)
  simp only [zero_div, mul_zero, add_zero] at t2
  have t3 := hε.div_const (x / 2)
  rw [zero_div] at t3
  filter_upwards [a2, eventually_ge_atTop 64, t2.eventually (gt_mem_nhds hδ), t3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with w e hw d1 d2
  obtain ⟨lo, hi, k1, k2, k3, k4, k5⟩ := h1 w hw
  obtain ⟨l, hl, hl2⟩ := a3 w hw
  rw [k1, Option.some.injEq, EReal.coe_eq_coe_iff] at hl
  subst hl
  have h0 : 0 ≤ ε w := by linarith
  have hlo : 0 < lo := by linarith
  have hL : LEncl (A' w) x (ε w / (x / 2)) := by
    refine ⟨lo, hi, k1, k2, hlo, k3, k4, ?_⟩
    have := Real.add_one_le_exp (ε w / (x / 2))
    have h2 : ε w / (x / 2) * lo ≥ ε w := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hl2 h0
    nlinarith
  obtain ⟨lo', hi', m1, m2, m3, m4, m5⟩ := hL.lnOfEncl (by positivity) d2.le le_rfl hw
  rw [e]
  exact ⟨lo', hi', m1, m2, m3, m4, by simpa using m5.trans d1.le⟩

/-- Convergent enclosures of an irrational number decide the rounding at some step of a loop, and at a precision that is as large as
desired. -/
theorem Ev.isSome_exists (h : Ev A x) (hirr : Irrational x) (p : ℕ) [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) (N : ℕ) :
    ∃ f : ℕ, N ≤ w₀ * 2 ^ f ∧ (roundingPossible (listApprox [] A (w₀ * 2 ^ f)).1 (listApprox [] A (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  obtain ⟨A', h1, h2⟩ := h
  obtain ⟨M, hM⟩ := eventually_atTop.mp h2
  have hpow : ∀ n, n ≤ w₀ * 2 ^ n := fun n => (Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_left _ hw₀)
  obtain ⟨f, hf⟩ := altApprox_isSome_exists h1 (fun _ => none) p mode hirr (w₀ * 2 ^ (max M N)) (by positivity)
  have hle : max M N ≤ w₀ * 2 ^ (max M N + f) := (hpow _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega)))
  refine ⟨max M N + f, (le_max_right _ _).trans hle, ?_⟩
  rw [pow_add, ← mul_assoc]
  have e : listApprox [] A (w₀ * 2 ^ (max M N) * 2 ^ f) = listApprox [] A' (w₀ * 2 ^ (max M N) * 2 ^ f) := by
    unfold listApprox
    rw [hM _ (by rw [mul_assoc, ← pow_add]; exact (le_max_left _ _).trans hle)]
  rw [e]
  unfold altApprox firstDeciding at hf
  simpa [firstDeciding] using hf

/-- The bracket given by an enclosure. -/
theorem isBracket_listApprox_nil {W : ℕ} (hW : 64 ≤ W) (h : IsEncl (A W) x) : IsBracket (listApprox [] A W) x := by
  obtain ⟨δ, h'⟩ := isEnclW_of_isEncl h
  obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx) h' hW
  rw [realSum_nil, zero_add] at h3 h4
  exact ⟨lv, hv, h1, h2, h3, h4⟩

end Azurite.AzBigExpFloat
