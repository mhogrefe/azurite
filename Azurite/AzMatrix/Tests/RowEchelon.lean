/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.RowEchelon

/-! Tests of `Azurite.AzMatrix.RowEchelon`. -/

namespace Azurite

section Tests

/-! #### `gauss` (early-abort, BPR Alg. 8.15) -/

-- No swap needed: pivots are already nonzero on the diagonal.
#guard
  match (AzMatrix.parseStr "[2, 1, 1; 4, 3, 3; 8, 7, 9]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => let (U, s) := M.gauss
              toString U = "[2, 1, 1; 0, 1, 1; 0, 0, 2]" ∧ s = 0
  | none => False

-- Column swap forced at step 0 (zero in the (0, 0) entry); s = 1.
#guard
  match (AzMatrix.parseStr "[0, 1, 2; 1, 2, 3; 2, 3, 5]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => let (U, s) := M.gauss
              toString U = "[1, 0, 2; 0, 1, -1; 0, 0, 1]" ∧ s = 1
  | none => False

-- Singular: row 1 zeros out at step 0; algorithm aborts at step 1, leaving
-- the matrix as-is (with the all-zero row visible on the diagonal at (1, 1)).
-- Note that the output here is NOT upper-triangular (row 2 has `-1` at col 1).
#guard
  match (AzMatrix.parseStr "[1, 2, 3; 2, 4, 6; 1, 1, 1]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => let (U, s) := M.gauss
              toString U = "[1, 2, 3; 0, 0, 0; 0, -1, -2]" ∧ s = 0
  | none => False

/-! #### `rowEchelon` (always upper-triangular) -/

-- Nonsingular, no row swap needed: same shape as `gauss`.
#guard
  match (AzMatrix.parseStr "[2, 1, 1; 4, 3, 3; 8, 7, 9]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => let (U, s) := M.rowEchelon
              toString U = "[2, 1, 1; 0, 1, 1; 0, 0, 2]" ∧ s = 0
  | none => False

-- Zero in (0, 0): a row swap (not a column swap) brings the pivot up.
#guard
  match (AzMatrix.parseStr "[0, 1, 2; 1, 2, 3; 2, 3, 5]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => let (U, s) := M.rowEchelon
              toString U = "[1, 2, 3; 0, 1, 2; 0, 0, 1]" ∧ s = 1
  | none => False

-- Singular: same input as the third `gauss` test. Here the algorithm swaps
-- the all-zero row to the bottom and finishes — output IS triangular.
#guard
  match (AzMatrix.parseStr "[1, 2, 3; 2, 4, 6; 1, 1, 1]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => let (U, s) := M.rowEchelon
              toString U = "[1, 2, 3; 0, -1, -2; 0, 0, 0]" ∧ s = 1
  | none => False

-- Column 1 has no pivot at or below the diagonal at step 1; the algorithm
-- skips that column. Since `rowEchelon` only zeros the current pivot column
-- (not the next row's leading column), the result remains upper triangular
-- but is *not* in strict echelon form: the diagonal `[1, 0, 1]` exposes the
-- singular column, and row 2 keeps its leading `1` at col 2.
#guard
  match (AzMatrix.parseStr "[1, 0, 1; 0, 0, 1; 0, 0, 1]" :
      Option (AzMatrix AzRat 3 3)) with
  | some M => let (U, s) := M.rowEchelon
              toString U = "[1, 0, 1; 0, 0, 1; 0, 0, 1]" ∧ s = 0
  | none => False

end Tests

end Azurite
