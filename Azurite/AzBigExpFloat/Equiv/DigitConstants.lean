/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.DigitConstants

@[expose] public section

/-!
# The constants of Liouville, Champernowne, and Copeland and Erdős: correctness

For a base `b ≥ 2` the results are the correct roundings of `liouvilleReal b`, `champernowneReal b` and `copelandErdosReal b` of
`Theory/DigitConstants.lean`, and `NaN` for `b < 2`.
-/

namespace Azurite.AzBigExpFloat

variable (p : ℕ) [NeZero p] (mode : RoundingMode)

/-- **Liouville's constant is correctly rounded** in every base `b ≥ 2`. -/
theorem liouvilleConstantBasePrecRound_eq {b : UInt64} (hb : 2 ≤ b.toNat) :
    liouvilleConstantBasePrecRound b p mode = roundVal p mode (some ((liouvilleReal b.toNat : ℝ) : EReal)) := by
  unfold liouvilleConstantBasePrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne p, not_lt.mpr hb⟩)]
  exact fracLoop_eq (liouvilleFrac_data hb) p mode

omit [NeZero p] in
theorem liouvilleConstantBasePrecRound_of_lt {b : UInt64} (hb : b.toNat < 2) : liouvilleConstantBasePrecRound b p mode = (nan, .eq) := by
  unfold liouvilleConstantBasePrecRound
  rw [dite_eq_left (Or.inr hb)]

/-- **Liouville's constant is correctly rounded.** -/
theorem liouvilleConstantPrecRound_eq : liouvilleConstantPrecRound p mode = roundVal p mode (some ((liouvilleReal 10 : ℝ) : EReal)) :=
  liouvilleConstantBasePrecRound_eq p mode (b := 10) (by decide)

/-- **Champernowne's constant is correctly rounded** in every base `b ≥ 2`. -/
theorem champernowneConstantBasePrecRound_eq {b : UInt64} (hb : 2 ≤ b.toNat) :
    champernowneConstantBasePrecRound b p mode = roundVal p mode (some ((champernowneReal b.toNat : ℝ) : EReal)) := by
  unfold champernowneConstantBasePrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne p, not_lt.mpr hb⟩)]
  exact fracLoop_eq (champernowneFrac_data hb) p mode

omit [NeZero p] in
theorem champernowneConstantBasePrecRound_of_lt {b : UInt64} (hb : b.toNat < 2) : champernowneConstantBasePrecRound b p mode = (nan, .eq) := by
  unfold champernowneConstantBasePrecRound
  rw [dite_eq_left (Or.inr hb)]

/-- **Champernowne's constant is correctly rounded.** -/
theorem champernowneConstantPrecRound_eq : champernowneConstantPrecRound p mode = roundVal p mode (some ((champernowneReal 10 : ℝ) : EReal)) :=
  champernowneConstantBasePrecRound_eq p mode (b := 10) (by decide)

/-- **The Copeland–Erdős constant is correctly rounded** in every base `b ≥ 2`. -/
theorem copelandErdosConstantBasePrecRound_eq {b : UInt64} (hb : 2 ≤ b.toNat) :
    copelandErdosConstantBasePrecRound b p mode = roundVal p mode (some ((copelandErdosReal b.toNat : ℝ) : EReal)) := by
  unfold copelandErdosConstantBasePrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne p, not_lt.mpr hb⟩)]
  exact fracLoop_eq (copelandErdosFrac_data hb) p mode

omit [NeZero p] in
theorem copelandErdosConstantBasePrecRound_of_lt {b : UInt64} (hb : b.toNat < 2) : copelandErdosConstantBasePrecRound b p mode = (nan, .eq) := by
  unfold copelandErdosConstantBasePrecRound
  rw [dite_eq_left (Or.inr hb)]

/-- **The Copeland–Erdős constant is correctly rounded.** -/
theorem copelandErdosConstantPrecRound_eq : copelandErdosConstantPrecRound p mode = roundVal p mode (some ((copelandErdosReal 10 : ℝ) : EReal)) :=
  copelandErdosConstantBasePrecRound_eq p mode (b := 10) (by decide)

end Azurite.AzBigExpFloat
