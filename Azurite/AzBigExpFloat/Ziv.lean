/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Add
public import Azurite.AzBigExpFloat.Precision
public import Azurite.AzBigExpFloat.Compare
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String

@[expose] public section

/-!
# Ziv's strategy

Correct rounding of a value that is not computed exactly, after Brent and Zimmermann, *Modern
Computer Arithmetic*, §3.1.10 (Ziv's strategy) and Algorithm 3.1 (`RoundingPossible`).  An
operation whose exact result `v` is expensive or impossible to materialize is replaced by a
sequence of cheap approximations: at a working precision `w` it brackets `v` between two exact
values `l ≤ v ≤ h`, with `h = l` whenever the approximation happens to be exact.  The ends are
not materialized either (for `x + q` they are `x + l'` and `x + h'` with `l'`, `h'` the `w`-bit
truncation of `q` and its successor, dyadic numbers as long as the exponent gap); they are given
by their *rounding procedures*, `Roundable`: a function returning the correct rounding of the
end at any precision and in any mode, which the exact operations of the library provide
cheaply in every regime.

Rounding to `p` bits is possible when the half-open interval `(l, h]` contains no *boundary* of
the rounding — no float of precision `p` and no midpoint between two of them, i.e. no float of
precision `p + 1` — because `roundVal` is constant between consecutive boundaries (the cell
lemma `roundVal_congr_cell`).  `roundingPossible` tests this by comparing the `(p + 1)`-bit
truncations of the two ends; the result is then the rounding of `h`.  Otherwise the working
precision is doubled (`zivLoop`).

The loop carries fuel, and `Equiv/Ziv.lean` shows that with the fuel each operation computes
from its inputs the loop never runs out: a sufficient working precision exists because the
exact value, when it is not a boundary itself, is at a positive computable distance from every
boundary, while the bracket shrinks geometrically.  No exact fallback is needed.

* `Roundable`: an exact real given by its rounding procedure.
* `truncError r`: the error of a truncation `r` (result and comparison tag), one ulp of the
  result, `0` for an exact truncation; the successor of the truncation is its sum with this.
* `roundingPossible l h p mode`: `some` of the rounding when it is determined, `none` otherwise.
* `zivLoop approx p mode fuel w`: Ziv's loop, doubling `w`, `fuel + 1` attempts.
* `zivGuardBits`, `zivFuel`: the starting guard bits and the fuel reaching a given precision.
-/

namespace Azurite.AzBigExpFloat

/-- An exact real number given by its rounding procedure: the correct rounding at any precision
in any mode, with the comparison tag. -/
abbrev Roundable := Nat → RoundingMode → AzBigExpFloat × Ordering

/-- The error of a truncation (a rounding toward `−∞`) with result `r.1` and comparison tag
`r.2`: one ulp of the result, `0` when the truncation was exact or the result is `0`.  The
truncation plus its error is the next float up, so the two bracket the truncated value. -/
def truncError (r : AzBigExpFloat × Ordering) : AzBigExpFloat :=
  if r.2 = .eq then zero else (ulp? r.1).getD zero

/-- MCA Algorithm 3.1: when the exact value lies in `(l, h]` (or is `l = h`), its rounding to
precision `p` is determined as soon as no boundary — no float of precision `p + 1` — lies in
that interval, which holds exactly when the two ends have the same `(p + 1)`-bit truncation
(compared by value with the Boolean `eqIEEE`: a structural `DecidableEq` test between two
expensive computations makes kernel evaluation unify them symbolically instead of evaluating
them); the rounding is then that of `h`. -/
def roundingPossible (l h : Roundable) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  if eqIEEE (l (p + 1) .Floor).1 (h (p + 1) .Floor).1 then some (h p mode) else none

/-- Ziv's loop: `approx w` brackets the exact value at working precision `w`; the working
precision doubles until rounding is possible, for `fuel + 1` attempts.  The `NaN` after the
last attempt is never reached with the fuel the operations compute (`zivLoop_eq`). -/
def zivLoop (approx : Nat → Roundable × Roundable) (p : Nat) (mode : RoundingMode)
    (fuel w : Nat) : AzBigExpFloat × Ordering :=
  match roundingPossible (approx w).1 (approx w).2 p mode with
  | some r => r
  | none =>
    match fuel with
    | 0 => (nan, .eq)
    | fuel + 1 => zivLoop approx p mode fuel (2 * w)

/-- The guard bits of the first working precision, `p + zivGuardBits`: a word, so that the
first attempt fails with probability about `2^-64` on generic inputs. -/
def zivGuardBits : Nat := 64

/-- The fuel with which `zivLoop`, started at any positive working precision, reaches a
working precision of at least `W` bits: the bit length of `W` doublings. -/
def zivFuel (W : Nat) : Nat := (AzNat.ofNat W).size

/-- **The fuel of the fuel-bound Ziv loops** at precision `p`: enough doublings for a working
precision of `16 (p + zivGuardBits)` bits from any start (`zivFuel`).  One convention for every
function whose value is not known to be irrational (so that no termination certificate is
available): the loop gives up (`NaN`) only far beyond any precision that is computed in
practice. -/
def zivDefaultFuel (p : Nat) : Nat := zivFuel (16 * (p + zivGuardBits))

end Azurite.AzBigExpFloat

namespace Azurite.AzBigExpFloat

/-- `zivLoop` with an optional result: `none` when the fuel runs out.  Structurally recursive,
so the kernel can evaluate it. -/
def zivLoopOpt (approx : Nat → Roundable × Roundable) (p : Nat) (mode : RoundingMode)
    (fuel w : Nat) : Option (AzBigExpFloat × Ordering) :=
  match roundingPossible (approx w).1 (approx w).2 p mode with
  | some r => some r
  | none =>
    match fuel with
    | 0 => none
    | fuel + 1 => zivLoopOpt approx p mode fuel (2 * w)

/-- Ziv's loop with a termination certificate, by well-founded recursion on the distance to the
first success: the part of `zivLoopCertified` that needs no fuel.  The kernel cannot evaluate
it. -/
def zivLoopWF (approx : Nat → Roundable × Roundable) (p : Nat) (mode : RoundingMode)
    (w₀ : Nat)
    (h : ∃ f : Nat,
      (roundingPossible (approx (w₀ * 2 ^ f)).1 (approx (w₀ * 2 ^ f)).2 p mode).isSome = true) :
    AzBigExpFloat × Ordering :=
  go h 0 (fun _ hg => absurd hg (Nat.not_lt_zero _))
where
  go (h : ∃ f : Nat,
      (roundingPossible (approx (w₀ * 2 ^ f)).1 (approx (w₀ * 2 ^ f)).2 p mode).isSome = true)
      (f : Nat) (hf : ∀ g < f,
      (roundingPossible (approx (w₀ * 2 ^ g)).1 (approx (w₀ * 2 ^ g)).2 p mode).isSome = false) :
      AzBigExpFloat × Ordering :=
    match hr : roundingPossible (approx (w₀ * 2 ^ f)).1 (approx (w₀ * 2 ^ f)).2 p mode with
    | some r => r
    | none => go h (f + 1) (fun g hg => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg' | rfl
        · exact hf g hg'
        · rw [hr]; rfl)
  termination_by Nat.find h - f
  decreasing_by
    have hlt : f < Nat.find h := by
      by_contra hcon
      push Not at hcon
      have hspec := Nat.find_spec h
      rcases Nat.lt_or_eq_of_le hcon with hlt' | heq
      · rw [hf _ hlt'] at hspec; exact Bool.false_ne_true hspec
      · rw [heq, hr] at hspec; exact Bool.false_ne_true hspec
    omega

/-- Ziv's loop with a **termination certificate**: `h` says that some attempt succeeds
(`roundingPossible` answers at the working precision `w₀ · 2^f` for some `f`); the loop then
doubles the working precision until the first success, which the certificate guarantees it
reaches, so no `NaN` fallback is needed.  The certificate is a proposition (erased at run time);
it is typically derived from the irrationality of the value and the shrinking of the brackets.
Each level evaluates `approx` once.

The first `zivDefaultFuel p` doublings are made by the structurally recursive `zivLoopOpt`, so
that the kernel can evaluate the functions built on this loop (`decide +kernel` on a result);
only beyond them — never in practice — does the well-founded `zivLoopWF` take over, from the
same start.  The two return the same first success (`zivLoopCertified_eq_wf`,
`Equiv/Ziv.lean`). -/
def zivLoopCertified (approx : Nat → Roundable × Roundable) (p : Nat) (mode : RoundingMode)
    (w₀ : Nat)
    (h : ∃ f : Nat,
      (roundingPossible (approx (w₀ * 2 ^ f)).1 (approx (w₀ * 2 ^ f)).2 p mode).isSome = true) :
    AzBigExpFloat × Ordering :=
  match zivLoopOpt approx p mode (zivDefaultFuel p) w₀ with
  | some r => r
  | none => zivLoopWF approx p mode w₀ h

/-- `r`, or `f ()` when `r` is `NaN`: a fuel-bound loop that ran out hands over to a certified
one. -/
def nanOrElse (r : AzBigExpFloat × Ordering) (f : Unit → AzBigExpFloat × Ordering) : AzBigExpFloat × Ordering :=
  match r with
  | (nan, _) => f ()
  | r => r

/-- **Ziv's loop with fuel, backed by the certified loop.**  The fuel loop is structurally
recursive, so the kernel can evaluate it (`decide +kernel` on a result, as in
`Theory/Transcendental/Ramanujan.lean`); should the fuel run out, the certified loop takes
over from the same start.  (Since `zivLoopCertified` itself starts with a structural loop, this
differs from it only in the explicit fuel.)  With a certificate the result is always the
correctly rounded value (`zivLoopBacked_eq`, `Equiv/ZivSpec.lean`). -/
def zivLoopBacked (approx : Nat → Roundable × Roundable) (p : Nat) (mode : RoundingMode)
    (fuel w₀ : Nat)
    (h : ∃ f : Nat,
      (roundingPossible (approx (w₀ * 2 ^ f)).1 (approx (w₀ * 2 ^ f)).2 p mode).isSome = true) :
    AzBigExpFloat × Ordering :=
  nanOrElse (zivLoop approx p mode fuel w₀) fun _ => zivLoopCertified approx p mode w₀ h

/-- An optional answer computed only when the cheap condition `c` holds.  Lean evaluates
arguments eagerly: a fast path of the shape `f (expensive) cond`, with `f` testing `cond` before
it looks at its first argument, still computes `expensive` on every call.  The fast paths whose
arguments cost something (a bracket of `π` or of a logarithm, the conversion of a rational) are
wrapped as `guardedBy cond fun _ => f (expensive) cond`. -/
def guardedBy {α : Type} (c : Bool) (f : Unit → Option α) : Option α :=
  if c then f () else none

/-- A guarded optional answer is an answer of the guarded computation. -/
theorem eq_some_of_guardedBy {α : Type} {c : Bool} {f : Unit → Option α} {r : α}
    (h : guardedBy c f = some r) : f () = some r := by
  unfold guardedBy at h
  cases c with
  | true => simpa using h
  | false => simp at h

end Azurite.AzBigExpFloat
