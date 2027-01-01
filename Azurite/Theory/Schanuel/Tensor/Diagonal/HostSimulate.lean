/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostSimulate.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Tensor.Diagonal.HostPacket
import Azurite.Theory.Schanuel.Tensor.Diagonal.Bound
public import Azurite.Theory.Schanuel.Tensor.Diagonal.Jobs
public import Azurite.Theory.Schanuel.Tensor.Diagonal.PhaseABus

set_option linter.all false -- as in the upstream build

section

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

abbrev queueNet := sorter (s.L + qh s) (Packet s)

abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

/-- Site compatibility. -/
def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

open Classical in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0

theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide

abbrev States (s : Scale) := s.pid → State s

section
variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)

def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)

def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)

theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩

theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm

theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => ite_eq_left (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩

end

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..

theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      diag_bound s [queue_depth s])

theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    diag_bound s)

theorem length_ok : 2 * (stateCodec s).len < s.n := by
  diag_bound s [(fast_state s 0).len_le]

theorem test_pass :
    Test w (siteCodec s).src (s.B (10^1030)) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  exact (hs.and hc).mono (by
    unfold Net.testCost
    rw [pow_qh]
    diag_bound s [sorter_depth (s.L + qh s) (Packet s), (fast_packet s w).len_le])

theorem digits_sign :
    Digits w (siteCodec s).src (s.B (10^1100)) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by diag_bound s)

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩

theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]

theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]

def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩

theorem pair_middle (a b : State s) : pair a b (middle s) = false := by
  rw [pair, dite_eq_right, dite_eq_right]
  · have := length_ok s
    change ¬ s.n - ((stateCodec s).len + 1) < _
    omega
  · exact lt_irrefl _

def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)

theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _

theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..

def hot (s : Scale) : s.Cables := fun _ _ => true

theorem pack_ne_hot (z : Star s) : pack z ≠ hot s := by
  intro e
  have h := congrFun (congrFun e ⟨0, s.L_pos⟩) (middle s)
  rw [pack, pair_middle] at h
  exact Bool.false_ne_true h

open Classical in
def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u

def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)

theorem table_pack (h : s.Header) (z : Star s) :
    table (h, pack z) = sign (h, z) := by
  rw [table, ite_eq_right (pack_ne_hot z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h, z)

theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  ite_eq_left rfl

theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, ite_eq_right e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩

theorem table_abs (h : s.Header) (c : s.Cables) : |table (h, c)| ≤ 1 := by
  by_cases hn : table (h, c) = 0
  · simp [hn]
  rcases in_support _ _ hn with rfl|⟨z, rfl⟩
  · rw [table_hot]; split <;> decide
  · rw [table_pack]; exact sign_abs _

theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _ _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (h.snd.eq_const (hot s))
    (Digits.ite hp (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      diag_bound s [s.pin_len, s.cables_len.le, (s.fast_invocCodec (w := 0)).len_le])

/-! ## Global cable compatibility -/

def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

theorem wire_ne (z : States s) : wire z ≠ hotWire s :=
  fun e => pack_ne_hot _ (congrFun (congrArg Subtype.val e) (fun _ => false))

theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h

/-- Any locally supported wiring is hot or consistently encodes states. -/
theorem wire_cases (c : s.Wiring)
    (hc : ∀ p, c.val p = hot s ∨ ∃ z, pack z = c.val p) :
    c = hotWire s ∨ ∃ z, wire z = c := by
  by_cases hex : ∃ p, c.val p = hot s
  · left
    obtain ⟨p, hp⟩ := hex
    apply Subtype.ext
    refine funext (s.neighbor_induct (P := fun q => c.val q = hot s) p hp ?_)
    intro q d hq
    refine (hc _).resolve_right ?_
    rintro ⟨z, ez⟩
    have h := c.property q d (middle s).rev
    rw [hq, ← ez, Fin.rev_rev, pack, pair_middle] at h
    exact Bool.false_ne_true h.symm
  · right
    choose y ey using fun p => (hc p).resolve_left (not_exists.mp hex p)
    let z : States s := fun p => y p none
    refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
    change pack (star z p) = _
    rw [← ey]
    apply congrArg pack
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm

private def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z

private theorem wireCases_injective : Function.Injective (wireCases (s := s)) := by
  rintro (_|z) (_|z') e
  · rfl
  · exact (wire_ne _ e.symm).elim
  · exact (wire_ne _ e).elim
  · exact congrArg some (wire_injective e)

theorem verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) := ∏ p, table (header x i p, c.val p)
  change (∑ᶠ c, g c) = _
  have he z : g (wireCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have hh : g (wireCases none) = (if i.val = 0 then 1 else 0) := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_hot (header x i p)
    · split <;> simp
  trans ∑ᶠ o, g (wireCases o)
  · refine transport wireCases wireCases_injective (fun _ => rfl) (fun c hc => ?_)
    rcases wire_cases c (fun p => in_support _ _
      (Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _))) with rfl|⟨z, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some z, rfl⟩
  · rw [finsum_option (Set.toFinite _), hh]
    simp only [he, state_count]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end

end

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable {s : Scale}

/-- The soup satisfies the simulation budgets. -/
structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by diag_bound s))) c)

theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by diag_bound s))⟩)

theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl

theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hb ⟨_, h.symm⟩)

theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (10^610)) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        diag_bound s [S.data.coord_fast.len_le])
    · exact ((r.dst_easy j).patch _).mono (by diag_bound s)
  · exact (r.amount_easy j).mono (by diag_bound s)

end

def rowEm := Classical.choice S.data.charge_emits.pad
def extEm := Classical.choice S.data.ext_emits.pad

/-! ## Legal payloads -/

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)

theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]

def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩

def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v

def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by diag_bound s))⟩

def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by diag_bound s))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e

theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)

def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by diag_bound s)⟩

def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by diag_bound s)⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = Scale.origin s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity -/

private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (10^620)) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (by diag_bound s))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by diag_bound s))

theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (10^620)) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (by diag_bound s)),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (by diag_bound s)⟩

theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (10^630)) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (Scale.origin s)) hv (.const (k := 0) zeroAmt)).mono (by
      diag_bound s [s.pid_len.le])
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by rw [Nat.mul_zero]; diag_bound s)

theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) :
      (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    constructor
    · rintro (rfl|⟨r, rfl⟩|⟨h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some r, rfl⟩
      · rfl
    · rcases a with ⟨_|h, b⟩
      · rintro ⟨_|r, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · intro e
        exact Or.inr (Or.inr ⟨h, Prod.ext rfl e⟩)
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) f).snd).1
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, S.easy_row⟩) hf
  have hv := s.fast_headerCodec.test_image (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, S.easy_exterior⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    diag_bound s [(fast_data s 0).len_le])

/-! ## Input and packet correspondence -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s := by diag_bound s
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩

theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩

theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j

open Recut

theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl

theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)

/-! ## Checking the count -/

variable (a : Tape A)

theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl

theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h

theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he

theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c

theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (Scale.origin s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]

theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    simp
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _

/-! ## Matching counts -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩

theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact ite_eq_left a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (ite_eq_right h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩

theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]

end Session
end Sim

theorem assemblyStep : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
