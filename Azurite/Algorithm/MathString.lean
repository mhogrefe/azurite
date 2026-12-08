/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

@[expose] public section

/-!
# LaTeX and Typst strings

`ToLatexString α` and `ToTypstString α` render a value as math-mode source for LaTeX and for
Typst (Malachite's `ToLatexString` and `ToTypstString` traits).  The output is the body of a
math formula, without the surrounding `$ … $`.  For a natural number both are the decimal
digits; types such as fractions or polynomials need the two markups' own notation.
-/

namespace Azurite

/-- Math-mode LaTeX source for a value (Malachite's `ToLatexString`). -/
class ToLatexString (α : Type u) where
  /-- The LaTeX math-mode source of `a`, without delimiters. -/
  toLatexString : α → String

/-- Math-mode Typst source for a value (Malachite's `ToTypstString`). -/
class ToTypstString (α : Type u) where
  /-- The Typst math-mode source of `a`, without delimiters. -/
  toTypstString : α → String

export ToLatexString (toLatexString)
export ToTypstString (toTypstString)

end Azurite
