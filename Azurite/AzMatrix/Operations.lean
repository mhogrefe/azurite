/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Operations for AzMatrix: Zero, Add, Sub, Neg, SMul, identity, single-entry, transpose.
  Computable predicates for symmetric / skew-symmetric.
-/
module

public import Azurite.AzMatrix.Basic
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

namespace Azurite
variable {R : Type _} {m n : Nat}

/-! ### Zero -/

instance instAzMatrixZero [Zero R] : Zero (AzMatrix R m n) :=
  ⟨⟨Vector.ofFn (fun _ => Vector.ofFn (fun _ => 0))⟩⟩

/-! ### Addition -/

instance instAzMatrixAdd [Add R] : Add (AzMatrix R m n) :=
  ⟨fun M N => M.zip (· + ·) N⟩

/-! ### Subtraction -/

instance instAzMatrixSub [Sub R] : Sub (AzMatrix R m n) :=
  ⟨fun M N => M.zip (· - ·) N⟩

/-! ### Negation -/

instance instAzMatrixNeg [Neg R] : Neg (AzMatrix R m n) :=
  ⟨fun M => M.map (- ·)⟩

/-! ### Scalar multiplication -/

instance instAzMatrixSMul [SMul α R] : SMul α (AzMatrix R m n) :=
  ⟨fun c M => M.map (c • ·)⟩

/-! ### Identity -/

/-- The identity matrix. Requires square dimensions. -/
def AzMatrix.identity [Zero R] [One R] : AzMatrix R n n :=
  AzMatrix.ofFn (fun i j => if i = j then 1 else 0)

/-! ### Single-entry matrix -/

/-- A matrix with a 1 at position `(i₀, j₀)` and 0 elsewhere. -/
def AzMatrix.single [Zero R] [One R] (i₀ : Fin m) (j₀ : Fin n) : AzMatrix R m n :=
  AzMatrix.ofFn (fun i j => if i = i₀ ∧ j = j₀ then 1 else 0)

/-! ### Transpose -/

/-- Matrix transpose: `(Mᵀ)ᵢⱼ = Mⱼᵢ`. -/
def AzMatrix.transpose (M : AzMatrix R m n) : AzMatrix R n m :=
  AzMatrix.ofFn (fun j i => M.get i j)

/-! ### Symmetric predicates -/

/-- Computable check whether a square matrix is symmetric: `Mᵢⱼ = Mⱼᵢ` for all `i, j`. -/
def AzMatrix.isSymmetricB [DecidableEq R] (M : AzMatrix R n n) : Bool :=
  decide (∀ (i j : Fin n), M.get i j = M.get j i)

/-- Computable check whether a square matrix is skew-symmetric: `Mᵢⱼ = -Mⱼᵢ` for all `i, j`. -/
def AzMatrix.isSkewSymmetricB [DecidableEq R] [Neg R] (M : AzMatrix R n n) : Bool :=
  decide (∀ (i j : Fin n), M.get i j = -(M.get j i))

end Azurite
