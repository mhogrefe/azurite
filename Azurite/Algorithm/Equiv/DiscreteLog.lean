/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.DiscreteLog
public import Azurite.AzNat.Equiv.Factor
public import Azurite.AzNat.Equiv.Garner
public import Azurite.AzNat.Equiv.Pow
public import Azurite.AzNat.Equiv.SqrtRem
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Correctness of the generic discrete logarithm

* `bsgs_sound`, `bsgs_complete`: baby-step giant-step in a subgroup of order `q`;
* `digits_complete`: Pohlig–Hellman digits for a base of order `q^e`;
* `order_spec`: `order` returns the order of `a` and a factorization of it;
* `invLog_sound`, `invLog_complete`, `invLog_least`: `invLog` returns the least `x` with
  `a^x = b` exactly when there is one.
-/

namespace Azurite.DiscreteLog

variable {M : Type*} [CommMonoid M] [DecidableEq M] [Hashable M]

/-! ### Baby-step giant-step -/

theorem tableAux_spec (γ : M) : ∀ (k : ℕ) (p : M) (j : ℕ) (t : Std.HashMap M ℕ), p = γ ^ j →
    (∀ key v, t[key]? = some v → γ ^ v = key) → (∀ j' < j, (t[γ ^ j']?).isSome) →
    (∀ key v, (tableAux γ k p j t)[key]? = some v → γ ^ v = key) ∧
      ∀ j' < j + k, ((tableAux γ k p j t)[γ ^ j']?).isSome
  | 0, p, j, t, _, h1, h2 => ⟨h1, fun j' hj' => h2 j' (by omega)⟩
  | k + 1, p, j, t, hp, h1, h2 => by
    have h := tableAux_spec γ k (p * γ) (j + 1) (t.insert p j) (by rw [hp, pow_succ]) ?_ ?_
    · exact ⟨h.1, fun j' hj' => h.2 j' (by omega)⟩
    · intro key v hv
      rw [Std.HashMap.getElem?_insert] at hv
      split_ifs at hv with hk
      · cases hv; rw [← hp]; exact beq_iff_eq.mp hk
      · exact h1 key v hv
    · intro j' hj'
      rw [Std.HashMap.getElem?_insert]
      split_ifs with hk
      · rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
        · exact h2 j' h
        · subst h; exact absurd (beq_iff_eq.mpr hp) hk

/-- **The table** maps keys to logarithms, and holds every `γ^j`, `j < s`. -/
theorem table_spec (γ : M) (s : ℕ) :
    (∀ key v, (table γ s)[key]? = some v → γ ^ v = key) ∧
      ∀ j < s, ((table γ s)[γ ^ j]?).isSome := by
  have h := tableAux_spec γ s 1 0 ∅ (pow_zero γ).symm
    (fun key v hv => by simp at hv) (fun j hj => by omega)
  exact ⟨h.1, fun j hj => h.2 j (by omega)⟩

theorem searchAux_sound (t : Std.HashMap M ℕ) (giant : M) (s : ℕ) (h : M) {r : ℕ} :
    ∀ (k i : ℕ) (c : M), c = h * giant ^ i → searchAux t giant s k i c = some r →
      ∃ i' j, t[h * giant ^ i']? = some j ∧ r = i' * s + j
  | 0, _, _, _, hr => by simp [searchAux] at hr
  | k + 1, i, c, hc, hr => by
    unfold searchAux at hr
    split at hr
    · rename_i j hj
      cases hr
      exact ⟨i, j, hc ▸ hj, rfl⟩
    · exact searchAux_sound t giant s h k (i + 1) (c * giant) (by rw [hc, pow_succ, mul_assoc]) hr

theorem searchAux_complete (t : Std.HashMap M ℕ) (giant : M) (s : ℕ) (h : M) :
    ∀ (k i : ℕ) (c : M), c = h * giant ^ i →
      (∃ i₀, i ≤ i₀ ∧ i₀ < i + k ∧ (t[h * giant ^ i₀]?).isSome) →
      (searchAux t giant s k i c).isSome
  | 0, _, _, _, ⟨i₀, h1, h2, _⟩ => by omega
  | k + 1, i, c, hc, ⟨i₀, h1, h2, h3⟩ => by
    unfold searchAux
    split
    · rfl
    · rename_i hnone
      refine searchAux_complete t giant s h k (i + 1) (c * giant)
        (by rw [hc, pow_succ, mul_assoc]) ⟨i₀, ?_, by omega, h3⟩
      rcases Nat.lt_or_ge i i₀ with hlt | hge
      · omega
      · have : i = i₀ := le_antisymm (by omega) hge
        subst this
        rw [← hc, hnone] at h3
        cases h3

omit [DecidableEq M] [Hashable M] in
/-- `γ^(x) = γ^(x mod q)` when `γ^q = 1`. -/
theorem pow_mod_of_pow_eq_one {γ : M} {q : ℕ} (hγ : γ ^ q = 1) (x : ℕ) : γ ^ x = γ ^ (x % q) := by
  conv_lhs => rw [← Nat.mod_add_div x q, pow_add, pow_mul, hγ, one_pow, mul_one]

/-- **BSGS is sound**: a result `r` has `γ^r = h`. -/
theorem bsgs_sound {γ : M} {q s : ℕ} (hγ : γ ^ q = 1) (hq : 0 < q)
    {t : Std.HashMap M ℕ} (ht : ∀ key v, t[key]? = some v → γ ^ v = key)
    {giant : M} (hg : giant = γ ^ (s * (q - 1))) {h : M} {r : ℕ} (hr : bsgs t giant s h = some r) :
    γ ^ r = h := by
  obtain ⟨i, j, hj, rfl⟩ := searchAux_sound t giant s h s 0 h (by simp) hr
  have h1 := ht _ _ hj
  rw [hg, ← pow_mul] at h1
  calc γ ^ (i * s + j) = γ ^ (i * s) * γ ^ j := pow_add _ _ _
    _ = γ ^ (i * s) * (h * γ ^ (s * (q - 1) * i)) := by rw [h1]
    _ = h * γ ^ (q * (i * s)) := by
        rw [mul_left_comm, ← pow_add]
        congr 2
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
    _ = h := by rw [pow_mul, hγ, one_pow, mul_one]

/-- **BSGS is complete**: if `h` is a power of `γ` (with `γ^q = 1`, `q < s²`), it is found. -/
theorem bsgs_complete {γ : M} {q s : ℕ} (hγ : γ ^ q = 1) (hq : 0 < q) (hs : q ≤ s * s)
    {t : Std.HashMap M ℕ} (ht : ∀ j < s, (t[γ ^ j]?).isSome)
    {giant : M} (hg : giant = γ ^ (s * (q - 1))) {h : M} (hh : ∃ d, γ ^ d = h) :
    (bsgs t giant s h).isSome := by
  obtain ⟨d, rfl⟩ := hh
  set d' := d % q with hd'
  have hd'lt : d' < q := Nat.mod_lt _ hq
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0] at hs; omega
    · exact h0
  have hi : d' / s < s := by
    rw [Nat.div_lt_iff_lt_mul hspos]; omega
  apply searchAux_complete t giant s (γ ^ d) s 0 _ (by simp)
  refine ⟨d' / s, Nat.zero_le _, by omega, ?_⟩
  have key : γ ^ d * giant ^ (d' / s) = γ ^ (d' % s) := by
    rw [pow_mod_of_pow_eq_one hγ d, hg, ← pow_mul, ← pow_add, ← hd']
    have e : d' + s * (q - 1) * (d' / s) = d' % s + q * (s * (d' / s)) := by
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have := Nat.mod_add_div d' s
      nlinarith
    rw [e, pow_add, pow_mul, hγ, one_pow, mul_one]
  rw [key]
  exact ht _ (Nat.mod_lt _ hspos)

theorem lt_steps_sq (q : AzNat) : q.toNat < steps q * steps q := by
  rw [steps, AzNat.toNat_sqrt]
  exact Nat.lt_succ_sqrt q.toNat

/-! ### Pohlig–Hellman digits -/

omit [DecidableEq M] [Hashable M] in
/-- `orderOf (x^(N/d)) = d` when `orderOf x = N` and `d ∣ N`. -/
theorem orderOf_pow_div {x : M} {N d : ℕ} (hN : orderOf x = N) (hN0 : 0 < N) (hd : d ∣ N) :
    orderOf (x ^ (N / d)) = d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hN0
  have hk : N / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hN0 hd) hd0).ne'
  rw [orderOf_pow' x hk, hN, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd hN0.ne']

omit [DecidableEq M] [Hashable M] in
theorem isOfFinOrder_of_pow_eq_one {x : M} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) :
    IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h⟩

omit [DecidableEq M] [Hashable M] in
/-- With `orderOf x = N > 0`: `x^a = x^b ↔ a ≡ b (mod N)`. -/
theorem pow_eq_pow_iff_of_orderOf {x : M} {N : ℕ} (hN : orderOf x = N) (hN0 : 0 < N) (a b : ℕ) :
    x ^ a = x ^ b ↔ a ≡ b [MOD N] := by
  rw [← hN]
  exact (isOfFinOrder_of_pow_eq_one (n := orderOf x) (by rwa [hN])
    (pow_orderOf_eq_one x)).pow_eq_pow_iff_modEq

variable (pw : M → AzNat → M)

/-- The digit step: `x + (d mod q) q^i ≡ y (mod q^(i+1))` when `q^i t = y + (q^e − x)` and
`d ≡ t (mod q)`. -/
theorem digit_step {Q e i x y t d : ℕ} (hi : i + 1 ≤ e) (hx : x ≤ Q ^ e)
    (ht : Q ^ i * t = y + (Q ^ e - x)) (hd : d % Q ≡ t [MOD Q]) :
    x + d % Q * Q ^ i ≡ y [MOD Q ^ (i + 1)] := by
  have h1 : Q ^ i * (d % Q) ≡ Q ^ i * t [MOD Q ^ i * Q] := Nat.ModEq.mul_left' _ hd
  rw [← pow_succ] at h1
  have h2 : x + Q ^ i * t = y + Q ^ e := by rw [ht]; omega
  have h3 : y + Q ^ e ≡ y [MOD Q ^ (i + 1)] := by
    have : Q ^ (i + 1) ∣ Q ^ e := pow_dvd_pow Q hi
    exact (Nat.ModEq.add_left y (Nat.modEq_zero_iff_dvd.mpr this))
  calc x + d % Q * Q ^ i = x + Q ^ i * (d % Q) := by ring
    _ ≡ x + Q ^ i * t [MOD Q ^ (i + 1)] := Nat.ModEq.add_left x h1
    _ = y + Q ^ e := h2
    _ ≡ y [MOD Q ^ (i + 1)] := h3

theorem digitsAux_complete (hpw : ∀ x n, pw x n = x ^ n.toNat) {α β : M} {q : AzNat} {e : ℕ}
    (hq : q.toNat.Prime) (he : 1 ≤ e) (hα : orderOf α = q.toNat ^ e) {y : ℕ} (hβ : β = α ^ y) :
    ∀ k i (x : AzNat), i + k = e → x.toNat < q.toNat ^ i → x.toNat ≡ y [MOD q.toNat ^ i] →
      ∃ x', digitsAux pw α β q (q.pow e) e (table (pw α (q.pow (e - 1))) (steps q))
        (pw (pw α (q.pow (e - 1))) (AzNat.ofNat (steps q) * (q - 1))) (steps q) k i x = some x' ∧
        x'.toNat ≡ y [MOD q.toNat ^ e]
  | 0, i, x, hik, _, hx => ⟨x, rfl, by rw [← hik, add_zero]; exact hx⟩
  | k + 1, i, x, hik, hxlt, hx => by
    set Q := q.toNat with hQ
    have hQ0 : 0 < Q := hq.pos
    set γ := pw α (q.pow (e - 1)) with hγdef
    have hγ : γ = α ^ (Q ^ (e - 1)) := by rw [hγdef, hpw, AzNat.toNat_pow]
    have hγord : orderOf γ = Q := by
      rw [hγ]
      have h := orderOf_pow_div (x := α) hα (by positivity) (dvd_pow_self Q (by omega : e ≠ 0))
      have he' : Q ^ e / Q = Q ^ (e - 1) := by
        have := Nat.pow_div he hQ0
        rwa [pow_one] at this
      rwa [he'] at h
    have hγq : γ ^ Q = 1 := by rw [← hγord]; exact pow_orderOf_eq_one γ
    set s := steps q with hs
    have hgiant : pw γ (AzNat.ofNat s * (q - 1)) = γ ^ (s * (Q - 1)) := by
      rw [hpw, AzNat.toNat_mul, AzNat.toNat_ofNat, AzNat.toNat_sub, AzNat.toNat_one]
    obtain ⟨tsound, tcomp⟩ := table_spec γ s
    -- `h = γ^t'`
    have hxle : x.toNat ≤ Q ^ e :=
      le_trans hxlt.le (Nat.pow_le_pow_right hQ0 (by omega))
    obtain ⟨t', ht'⟩ : Q ^ i ∣ y + (Q ^ e - x.toNat) := by
      have h1 : y + (Q ^ e - x.toNat) ≡ x.toNat + (Q ^ e - x.toNat) [MOD Q ^ i] :=
        Nat.ModEq.add_right _ hx.symm
      rw [Nat.add_sub_cancel' hxle] at h1
      exact (Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr
        (pow_dvd_pow Q (by omega)))))
    have hh : pw (β * pw α (q.pow e - x)) (q.pow (e - 1 - i)) = γ ^ t' := by
      rw [hpw, hpw, AzNat.toNat_sub, AzNat.toNat_pow, AzNat.toNat_pow, ← hQ, hβ, ← pow_add,
        ← pow_mul, ht', hγ, ← pow_mul]
      congr 1
      rw [mul_comm (Q ^ i), mul_assoc, ← pow_add, mul_comm]
      congr 2; omega
    -- the BSGS step
    have hsome := bsgs_complete hγq hQ0 (lt_steps_sq q).le tcomp hgiant ⟨t', hh.symm⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
    have hγd : γ ^ d = γ ^ t' := (bsgs_sound hγq hQ0 tsound hgiant hd).trans hh
    have hdt : d % Q ≡ t' [MOD Q] :=
      (Nat.mod_modEq d Q).trans ((pow_eq_pow_iff_of_orderOf hγord hQ0 d t').mp hγd)
    -- recurse
    have hnew : (x + AzNat.ofNat d % q * q.pow i).toNat = x.toNat + d % Q * Q ^ i := by
      rw [AzNat.toNat_add, AzNat.toNat_mul, AzNat.toNat_mod, AzNat.toNat_ofNat, AzNat.toNat_pow]
    obtain ⟨x', hx', hx'y⟩ := digitsAux_complete hpw hq he hα hβ k (i + 1)
      (x + AzNat.ofNat d % q * q.pow i) (by omega)
      (by
        simp only [← hQ]
        rw [hnew, pow_succ]
        have : d % Q ≤ Q - 1 := by have := Nat.mod_lt d hQ0; omega
        have : d % Q * Q ^ i ≤ (Q - 1) * Q ^ i := Nat.mul_le_mul_right _ this
        have : (Q - 1) * Q ^ i + Q ^ i = Q ^ i * Q := by
          obtain ⟨Q', hQ'⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
          rw [hQ']; simp only [Nat.add_sub_cancel]; ring
        omega)
      (by rw [hnew]; exact digit_step (by omega) hxle ht'.symm hdt)
    refine ⟨x', ?_, hx'y⟩
    simp only [digitsAux]
    rw [hd]
    exact hx'

/-- **Pohlig–Hellman digits are complete**: for a base `α` of order `q^e` (`q` prime, `e ≥ 1`) and
`β = α^y`, `digits` returns some `x ≡ y (mod q^e)`. -/
theorem digits_complete (hpw : ∀ x n, pw x n = x ^ n.toNat) {α β : M} {q : AzNat} {e : ℕ}
    (hq : q.toNat.Prime) (he : 1 ≤ e) (hα : orderOf α = q.toNat ^ e) {y : ℕ} (hβ : β = α ^ y) :
    ∃ x, digits pw α β q e = some x ∧ x.toNat ≡ y [MOD q.toNat ^ e] :=
  digitsAux_complete pw hpw hq he hα hβ e 0 0 (by omega) (by simp)
    (by rw [pow_zero]; exact Nat.modEq_one)

/-! ### Factorizations -/

/-- `L` lists distinct primes with positive exponents whose prime powers multiply to `n`. -/
def IsFact (L : List (AzNat × ℕ)) (n : ℕ) : Prop :=
  (∀ pe ∈ L, pe.1.toNat.Prime ∧ 0 < pe.2) ∧ (L.map (·.1.toNat)).Nodup ∧
    (L.map fun pe => pe.1.toNat ^ pe.2).prod = n

theorem isFact_factor (n : AzNat) (hn : n.toNat ≠ 0) : IsFact (AzNat.factor n) n.toNat :=
  ⟨fun _ h => ⟨AzNat.factor_prime h, AzNat.factor_pos h⟩, AzNat.factor_nodup n,
    AzNat.factor_prod hn⟩

theorem toNat_primePowProd (L : List (AzNat × ℕ)) :
    (primePowProd L).toNat = (L.map fun pe => pe.1.toNat ^ pe.2).prod := by
  induction L with
  | nil => simp [primePowProd, AzNat.toNat_one]
  | cons pe L ih =>
    rw [primePowProd, List.foldr_cons, AzNat.toNat_mul, AzNat.toNat_pow, ← primePowProd, ih,
      List.map_cons, List.prod_cons]

/-- The prime powers of a factorization are pairwise coprime. -/
theorem IsFact.pairwise_coprime {L : List (AzNat × ℕ)} {n : ℕ} (h : IsFact L n) :
    (L.map fun pe => pe.1.toNat ^ pe.2).Pairwise Nat.Coprime := by
  obtain ⟨hp, hnd, -⟩ := h
  rw [List.Nodup, List.pairwise_map] at hnd
  rw [List.pairwise_map]
  refine hnd.imp_of_mem fun {a b} ha hb hab => ?_
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp a ha).1 (hp b hb).1).mpr hab)

/-- A prime dividing the product of a factorization is one of its primes. -/
theorem IsFact.mem_of_prime_dvd {L : List (AzNat × ℕ)} {n : ℕ} (h : IsFact L n) {p : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) : ∃ pe ∈ L, pe.1.toNat = p := by
  obtain ⟨hpr, -, hprod⟩ := h
  rw [← hprod, Prime.dvd_prod_iff hp.prime] at hpn
  obtain ⟨_, hm, hd⟩ := hpn
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hm
  exact ⟨pe, hpe, ((Nat.prime_dvd_prime_iff_eq hp (hpr pe hpe).1).mp
    (hp.dvd_of_dvd_pow hd)).symm⟩

/-- Each prime power of a factorization of `n` divides `n`. -/
theorem IsFact.pow_dvd {L : List (AzNat × ℕ)} {n : ℕ} (h : IsFact L n) {pe : AzNat × ℕ}
    (hpe : pe ∈ L) : pe.1.toNat ^ pe.2 ∣ n := by
  rw [← h.2.2]
  exact List.dvd_prod (List.mem_map.mpr ⟨pe, hpe, rfl⟩)

/-! ### The order -/

omit [Hashable M] in
/-- **The order certificate**: `a^n = 1` and `a^(n/q) ≠ 1` for the primes `q` of a factorization
of `n` give `orderOf a = n`. -/
theorem orderCheck_spec (hpw : ∀ x n, pw x n = x ^ n.toNat) {a : M} {n : AzNat}
    {L : List (AzNat × ℕ)} (hL : IsFact L n.toNat) (h : orderCheck pw a n L = true) :
    orderOf a = n.toNat := by
  rw [orderCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [hpw] at h1
  refine orderOf_eq_of_pow_and_pow_div_prime h1 fun p hp hpn => ?_
  obtain ⟨pe, hpe, rfl⟩ := hL.mem_of_prime_dvd hp hpn
  have := h2 pe hpe
  rw [decide_eq_true_eq, hpw, AzNat.toNat_div] at this
  exact this

omit [Hashable M] in
theorem bruteOrderAux_spec {a : M} (hO : 0 < orderOf a) :
    ∀ k d (p : M), p = a ^ d → 1 ≤ d → d ≤ orderOf a → orderOf a < d + k →
      bruteOrderAux a k d p = orderOf a
  | 0, d, p, _, _, h1, h2 => by omega
  | k + 1, d, p, hp, hd, h1, h2 => by
    unfold bruteOrderAux
    by_cases hp1 : p = 1
    · rw [ite_eq_left hp1]
      exact le_antisymm h1 (orderOf_le_of_pow_eq_one (by omega) (hp ▸ hp1))
    · rw [ite_eq_right hp1]
      have hlt : d < orderOf a := by
        rcases Nat.lt_or_ge d (orderOf a) with h | h
        · exact h
        · exact absurd (by rw [hp, show d = orderOf a by omega]; exact pow_orderOf_eq_one a) hp1
      exact bruteOrderAux_spec hO k (d + 1) (p * a) (by rw [hp, pow_succ]) (by omega) hlt
        (by omega)

omit [Hashable M] in
theorem mem_orderFactors {a : M} {N : AzNat} {fN : List (AzNat × ℕ)} {pe : AzNat × ℕ}
    (h : pe ∈ orderFactors pw a N fN) : (∃ pe' ∈ fN, pe'.1 = pe.1) ∧ 0 < pe.2 := by
  obtain ⟨pe', hpe', hf⟩ := List.mem_filterMap.mp h
  simp only at hf
  split_ifs at hf with h0
  cases hf
  exact ⟨⟨pe', hpe', rfl⟩, Nat.pos_of_ne_zero h0⟩

omit [Hashable M] in
theorem orderFactors_keys_sublist (a : M) (N : AzNat) :
    ∀ fN : List (AzNat × ℕ), ((orderFactors pw a N fN).map (·.1)).Sublist (fN.map (·.1))
  | [] => by simp [orderFactors]
  | pe :: fN => by
    have ih := orderFactors_keys_sublist a N fN
    unfold orderFactors at ih ⊢
    rw [List.filterMap_cons]
    simp only
    split_ifs
    · exact ih.cons _
    · rw [List.map_cons, List.map_cons]; exact ih.cons_cons _

omit [Hashable M] in
theorem isFact_orderFactors {a : M} {N : AzNat} {fN : List (AzNat × ℕ)} (hfN : IsFact fN N.toNat) :
    IsFact (orderFactors pw a N fN) (primePowProd (orderFactors pw a N fN)).toNat := by
  refine ⟨fun pe hpe => ?_, ?_, (toNat_primePowProd _).symm⟩
  · obtain ⟨⟨pe', hpe', hk⟩, hpos⟩ := mem_orderFactors pw hpe
    exact ⟨hk ▸ (hfN.1 pe' hpe').1, hpos⟩
  · have h := (orderFactors_keys_sublist pw a N fN).map AzNat.toNat
    rw [List.map_map, List.map_map] at h
    exact h.nodup hfN.2.1

omit [Hashable M] in
/-- **`order` is correct**: with `a^N = 1` (`N > 0`) and `fN` a factorization of `N`, it returns the
order of `a` and a factorization of it. -/
theorem order_spec (hpw : ∀ x n, pw x n = x ^ n.toNat) {a : M} {N : AzNat}
    {fN : List (AzNat × ℕ)} (hN : a ^ N.toNat = 1) (hN0 : 0 < N.toNat) (hfN : IsFact fN N.toNat) :
    (order pw a N fN).1.toNat = orderOf a ∧
      IsFact (order pw a N fN).2 (order pw a N fN).1.toNat := by
  have hO : 0 < orderOf a := (isOfFinOrder_of_pow_eq_one hN0 hN).orderOf_pos
  unfold order
  simp only
  split_ifs with hc
  · exact ⟨(orderCheck_spec pw hpw (isFact_orderFactors pw hfN) hc).symm,
      isFact_orderFactors pw hfN⟩
  · have hb := bruteOrderAux_spec hO N.toNat 1 a (pow_one a).symm le_rfl (by omega)
      (by have := orderOf_le_of_pow_eq_one hN0 hN; omega)
    rw [AzNat.toNat_ofNat, hb]
    refine ⟨rfl, ?_⟩
    have := isFact_factor (AzNat.ofNat (bruteOrderAux a N.toNat 1 a))
      (by rw [AzNat.toNat_ofNat, hb]; omega)
    rwa [AzNat.toNat_ofNat, hb] at this

/-! ### The logarithm -/

theorem digitsAll_complete (hpw : ∀ x n, pw x n = x ^ n.toNat) {a b : M} {n : AzNat}
    (hord : orderOf a = n.toNat) (hn : 0 < n.toNat) {y : ℕ} (hy : b = a ^ y) :
    ∀ L : List (AzNat × ℕ), (∀ pe ∈ L, pe.1.toNat.Prime ∧ 0 < pe.2 ∧
      pe.1.toNat ^ pe.2 ∣ n.toNat) →
      ∃ xs, digitsAll pw b a n L = some xs ∧
        xs.map (·.1.toNat) = L.map (fun pe => pe.1.toNat ^ pe.2) ∧
        ∀ p ∈ xs, p.2.toNat ≡ y [MOD p.1.toNat]
  | [], _ => ⟨[], rfl, rfl, by simp⟩
  | (q, e) :: L, hL => by
    obtain ⟨hq, he, hdvd⟩ := hL (q, e) (List.mem_cons_self ..)
    simp only at hq he hdvd
    have hα : pw a (n / q.pow e) = a ^ (n.toNat / q.toNat ^ e) := by
      rw [hpw, AzNat.toNat_div, AzNat.toNat_pow]
    have hβ : pw b (n / q.pow e) = (a ^ (n.toNat / q.toNat ^ e)) ^ y := by
      rw [hpw, AzNat.toNat_div, AzNat.toNat_pow, hy, ← pow_mul, ← pow_mul, mul_comm]
    have hordα : orderOf (a ^ (n.toNat / q.toNat ^ e)) = q.toNat ^ e :=
      orderOf_pow_div hord hn hdvd
    obtain ⟨x, hx, hxy⟩ := digits_complete pw hpw hq he (hα ▸ hordα) (hα ▸ hβ)
    obtain ⟨xs, hxs, hkeys, hmod⟩ := digitsAll_complete hpw hord hn hy L
      (fun pe hpe => hL pe (List.mem_cons_of_mem _ hpe))
    refine ⟨(q.pow e, x) :: xs, ?_, ?_, ?_⟩
    · simp only [digitsAll]
      rw [hx, hxs]
    · rw [List.map_cons, List.map_cons, hkeys, AzNat.toNat_pow]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [AzNat.toNat_pow]; exact hxy
      · exact hmod p hp

/-- **`invLog` is sound**: a result `x` has `a^x = b` and `x < n`. -/
theorem invLog_sound (hpw : ∀ x n, pw x n = x ^ n.toNat) {a b : M} {n : AzNat}
    (hn : 0 < n.toNat) {L : List (AzNat × ℕ)} {x : AzNat} (h : invLog pw b a n L = some x) :
    a ^ x.toNat = b ∧ x.toNat < n.toNat := by
  unfold invLog at h
  split at h
  · cases h
  · simp only at h
    split_ifs at h with hc
    cases h
    refine ⟨by rw [← hpw]; exact hc, ?_⟩
    rw [AzNat.toNat_mod]; exact Nat.mod_lt _ hn

/-- **`invLog` is complete**: with `n` the order of `a` and `L` a factorization of `n`, it returns
a result whenever `b` is a power of `a`. -/
theorem invLog_complete (hpw : ∀ x n, pw x n = x ^ n.toNat) {a b : M} {n : AzNat}
    (hord : orderOf a = n.toNat) (hn : 0 < n.toNat) {L : List (AzNat × ℕ)} (hL : IsFact L n.toNat)
    (hb : ∃ y, a ^ y = b) : (invLog pw b a n L).isSome := by
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨xs, hxs, hkeys, hmod⟩ := digitsAll_complete pw hpw hord hn rfl L
    (fun pe hpe => ⟨(hL.1 pe hpe).1, (hL.1 pe hpe).2, hL.pow_dvd hpe⟩)
  set ms := xs.map (·.1) with hms
  set ns := xs.map (·.2) with hns
  have hmsN : ms.map AzNat.toNat = L.map fun pe => pe.1.toNat ^ pe.2 := by
    rw [hms, List.map_map]; exact hkeys
  have hco : (ms.map AzNat.toNat).Pairwise Nat.Coprime := by
    rw [hmsN]; exact hL.pairwise_coprime
  have hpos : ∀ m ∈ ms, 0 < m.toNat := by
    intro m hm
    have : m.toNat ∈ L.map fun pe => pe.1.toNat ^ pe.2 := by
      rw [← hmsN]; exact List.mem_map_of_mem hm
    obtain ⟨pe, hpe, he⟩ := List.mem_map.mp this
    rw [← he]; exact pow_pos (hL.1 pe hpe).1.pos _
  have hg := AzNat.garner_modEq ms ns hpos hco
  rw [hms, hns, ← List.zip_of_prod rfl rfl] at hg
  -- `garner ≡ y` modulo `n`
  have hgy : (AzNat.garner ms ns).toNat ≡ y [MOD n.toNat] := by
    rw [← hL.2.2, ← hmsN]
    rw [Nat.modEq_list_prod_iff hco]
    intro i
    have hi : (ms.map AzNat.toNat).get i = (xs.get ⟨i, by simpa [hms] using i.2⟩).1.toNat := by
      simp [hms]
    rw [hi]
    have hmem := List.get_mem xs ⟨i, by simpa [hms] using i.2⟩
    exact (hg _ hmem).trans (hmod _ hmem)
  have hxy : ((AzNat.garner ms ns) % n).toNat ≡ y [MOD n.toNat] := by
    rw [AzNat.toNat_mod]; exact (Nat.mod_modEq _ _).trans hgy
  have hpow : pw a (AzNat.garner ms ns % n) = a ^ y := by
    rw [hpw]; exact (pow_eq_pow_iff_of_orderOf hord hn _ _).mpr hxy
  unfold invLog
  rw [hxs]
  simp only
  rw [ite_eq_left hpow]
  rfl

/-- **`invLog` gives the least logarithm**: with `n` the order of `a` and `L` a factorization of
`n`, a result `x` satisfies `a^x = b`, and every `y` with `a^y = b` is `≡ x (mod n)` and `≥ x`. -/
theorem invLog_least (hpw : ∀ x n, pw x n = x ^ n.toNat) {a b : M} {n : AzNat}
    (hord : orderOf a = n.toNat) (hn : 0 < n.toNat) {L : List (AzNat × ℕ)} {x : AzNat}
    (h : invLog pw b a n L = some x) :
    a ^ x.toNat = b ∧ x.toNat < n.toNat ∧ ∀ y, a ^ y = b ↔ y ≡ x.toNat [MOD n.toNat] := by
  obtain ⟨hx, hxn⟩ := invLog_sound pw hpw hn h
  refine ⟨hx, hxn, fun y => ?_⟩
  rw [← hx]
  exact pow_eq_pow_iff_of_orderOf hord hn y x.toNat

end Azurite.DiscreteLog
