/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.LexDepPairs

namespace Azurite

/-! ### Guards

Two dependent enumerations. Case (a) has RAGGED blocks over a finite first
coordinate: `A = Bool`, `B false = Fin 1`, `B true = Fin 3`, so the block sizes
are `1` then `3` and the enumeration is `⟨false,0⟩, ⟨true,0⟩, ⟨true,1⟩,
⟨true,2⟩` — confirming the ragged prefix-sum order (last coordinate fastest).
Case (b) is infinite-first with CONSTANT blocks (`A = AzNat`, `B _ = Bool`),
which must agree with a plain lexicographic pair. -/

namespace ExhaustiveGenerator

-- `boolsGen`/`naturalsGen` are contiguous, giving the `contig`-step hypothesis.
private theorem boolsGen_contigStep : ∀ n, boolsGen.gen n = none → boolsGen.gen (n + 1) = none :=
  fun n => Contiguous.contig n
private theorem naturalsGen_contigStep :
    ∀ n, naturalsGen.gen n = none → naturalsGen.gen (n + 1) = none :=
  fun n => Contiguous.contig n

/-- (a) RAGGED finite-first: `B false = Fin 1`, `B true = Fin 3`. -/
private def raggedB : Bool → Type := fun b => if b then Fin 3 else Fin 1

/-- Per-block data for `raggedB`: block `false` has size `1`, block `true` size `3`. -/
private def raggedDB : (b : Bool) → DepFinGen raggedB b
  | false => { card := 1, pos := Nat.one_pos, enum := id, bij := Function.bijective_id }
  | true  => { card := 3, pos := by norm_num, enum := id, bij := Function.bijective_id }

/-- The ragged dependent-pair generator over `Bool`. -/
@[reducible] def raggedGen : ExhaustiveGenerator (LexDepPair Bool raggedB) :=
  lexDepPairGen boolsGen raggedDB boolsGen_contigStep

/-- Render a `raggedB` pair as `(Bool, ℕ)` for the guard. -/
private def raggedRender : LexDepPair Bool raggedB → Bool × ℕ
  | ⟨false, c⟩ => (false, (c : Fin 1).val)
  | ⟨true, c⟩  => (true, (c : Fin 3).val)

/-- (b) CONSTANT infinite-first: `A = AzNat`, `B _ = Bool` (card `2` each). -/
@[reducible] private def constB : AzNat → Type := fun _ => Bool

/-- Per-block data for `constB`: every block is `[false, true]` (`Bool`, size `2`). -/
private def constDB : (a : AzNat) → DepFinGen constB a := fun _ =>
  { card := 2, pos := by norm_num, enum := ![false, true],
    bij := (by decide : Function.Bijective (![false, true] : Fin 2 → Bool)) }

/-- The constant-block dependent-pair generator over `AzNat` (agrees with a
plain lex pair `AzNat × Bool`). -/
@[reducible] def natConstGen : ExhaustiveGenerator (LexDepPair AzNat constB) :=
  lexDepPairGen naturalsGen constDB naturalsGen_contigStep

-- (a) ragged blocks: `⟨false,0⟩, ⟨true,0⟩, ⟨true,1⟩, ⟨true,2⟩`; caps at 4.
#guard (@firstN _ raggedGen 10).map raggedRender
  = [(false, 0), (true, 0), (true, 1), (true, 2)]
#guard (@firstN _ raggedGen 10).length == 4

-- (b) constant blocks over infinite `AzNat`: same order as a lex pair.
#guard (@firstN _ natConstGen 6).map (fun p => (p.fst.toNat, (p.snd : Bool)))
  = [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]

end ExhaustiveGenerator

end Azurite
