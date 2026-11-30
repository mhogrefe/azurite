/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.ECM

/-! Tests of `Azurite.AzNat.Factor.ECM`. -/

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

-- the search in tasks gives what the sequential search gives
#guard (List.range 40).all fun c => [1, 3, 12].all fun b =>
  let f (i : Nat) : Option Nat := if i % 7 = 5 ∨ i = 30 then some (i * i) else none
  ECM.findSomePar b c f == (List.range c).findSome? f &&
    ECM.findSomePar b c (fun _ => none (α := Nat)) == none

/-- The arithmetic on Suyama's curve for `σ` modulo `n`: `(a b) P` by one ladder and by two,
`2P` by doubling and by the ladder, and `3P = 2P + P`, all as equalities of `X/Z`. -/
private def arithOk (n σ a b : Nat) : Bool :=
  let m := N n
  let ctx := MontCtx.make m
  match ECM.suyama ctx m σ with
  | some (.inr (a24, P)) =>
    let same (S T : ECM.Pt) : Bool := ctx.mul S.x T.z == ctx.mul T.x S.z
    let ab := (ECM.ladder ctx m a24 P (a * b)).1
    let a_b := (ECM.ladder ctx m a24 (ECM.ladder ctx m a24 P a).1 b).1
    let two := ECM.ladder ctx m a24 P 2
    let d := ECM.dbl ctx m a24 P
    same ab a_b && same two.1 d && same two.2 (ECM.add ctx m d P P)
      && same (ECM.ladder ctx m a24 P 1).2 d
  | _ => false

#guard arithOk (10 ^ 30 + 57) 6 5 7 && arithOk (10 ^ 30 + 57) 11 97 101
#guard arithOk (2 ^ 127 - 1) 7 1000 3 && arithOk 1000003 9 12 35

/-- Does `ecm` split `n` with these parameters? -/
private def splits (n curves B₁ B₂ : Nat) : Bool :=
  match ECM.ecm (N n) curves B₁ B₂ with
  | some d => 1 < d.toNat && d.toNat < n && n % d.toNat == 0
  | none => false

#guard splits (1000003 * (10 ^ 30 + 57)) 20 500 20000
#guard splits (10000000019 * (10 ^ 50 + 151)) 30 500 30000
#guard splits (1000000007 * 1000000009 * (2 ^ 89 - 1)) 30 500 30000
-- the second stage finds what the first alone does not
#guard [7, 8, 10].any fun σ =>
  let n := N (10000000019 * (10 ^ 50 + 151))
  (ECM.curve n σ 500 30000).isSome && (ECM.curve n σ 500 500).isNone
#guard (ECM.ecmLevels (N (10000000019 * (10 ^ 30 + 57))) 0 1).map toNat == some 10000000019
-- nothing to find in a prime; even and tiny numbers are refused
#guard ECM.ecm (N (10 ^ 30 + 57)) 3 500 20000 == none
#guard ECM.ecm (N (2 * 1000003)) 3 500 20000 == none && ECM.ecm (N 3) 3 500 20000 == none

end Tests
