/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvRationalFunction.Instances

namespace Azurite.AzMvRationalFunction

open Azurite.AzRat (toRat)

variable {n : ℕ} {ord : MonomialOrder}

end Azurite.AzMvRationalFunction

namespace Azurite

private def rr (s : String) : AzMvRationalFunction 2 .Degrevlex :=
  (AzMvRationalFunction.parseStrWith (XyzVar 2) s).getD 0

private def render (r : AzMvRationalFunction 2 .Degrevlex) : String :=
  AzMvRationalFunction.toStrWith (XyzVar 2) r

#guard render ((rr "1/x" + rr "1/(x+1)") * (rr "x^2+x")) == "2*x+1"
#guard (rr "x*y/2") ^ (3 : ℕ) == rr "x^3*y^3/8"
#guard render ((2 : ℕ) • rr "x*y/2") == "x*y"
#guard render (((-1 : ℤ) : AzMvRationalFunction 2 .Degrevlex) * rr "x*y") == "-x*y"
#guard render (((3 / 4 : ℚ) : AzMvRationalFunction 2 .Degrevlex)) == "3/4"
#guard render (rr "x*y/2" / rr "x*y/2") == "1"
-- the field `^` now runs the fast componentwise `pow`/`zpow`
#guard (rr "x*y/2") ^ (3 : ℕ) == rr "x^3*y^3/8"
#guard (rr "x*y/2") ^ (-2 : ℤ) == rr "4/(x^2*y^2)"

end Azurite
