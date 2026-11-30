/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.TRems

/-! Tests of `Azurite.AzPolynomial.TRems`. -/

namespace Azurite.AzPolynomial

open AzMvPolynomial

section Tests

private abbrev MvInt3 := AzMvPolynomial 3 AzInt .Degrevlex
private instance : Fact (3 ≤ 26) := ⟨by omega⟩
private def p (s : String) : AzPolynomial MvInt3 :=
  (AzPolynomial.parseStrMvCoeffWith (AbcVar 3) (n := 3) (R := AzInt)
    (ord := .Degrevlex) s).getD 0
private def s (q : AzPolynomial MvInt3) : String :=
  q.toStrMvCoeffWith (AbcVar 3)

-- Q = 0: tru(0) = [], so tremsLeafParents = [P] (root 0-sentinel only)
#guard (tremsLeafParents (p "x+(a)") (p "0")).map s == ["x+(a)"]

-- Q = 0: tree root is P with one child (the 0-sentinel)
#guard s ((tremsTree (p "x+(a)") (p "0")).root) == "x+(a)"
#guard (tremsTree (p "x+(a)") (p "0")).children.length == 1

-- Q is a nonzero constant: tru(Q) = [Q], pRem(P, Q) = 0,
-- so the Q-node has one child (0-sentinel) ⇒ leaf parents are [P, Q].
#guard (tremsLeafParents (p "x+(a)") (p "(1)")).map s == ["x+(a)", "(1)"]

-- P = x^2+(b), Q = x+(a): leading coeff of Q is constant (1),
-- so tru(Q) = [Q]. pRem = (a^2+b), tru(-(a^2+b)) = [-(a^2+b)].
-- Leaf parents: P, Q, -(a^2+b).
#guard (tremsLeafParents (p "x^2+(b)") (p "x+(a)")).length == 3

-- Non-constant leading coefficient: tru branches.
-- tru((a)*x+(b)) = [(a)*x+(b), (b)]  →  two branches
#guard (tru (p "(a)*x+(b)")).map s == ["(a)*x+(b)", "(b)"]

-- Full tree structure: root label
#guard s ((tremsTree (p "(a)*x^2+(b)*x+(1)") (p "(a)*x+(b)")).root)
  == "(a)*x^2+(b)*x+(1)"

-- Number of children of root = length of tru(Q) + 1 (0-sentinel)
#guard (tremsTree (p "(a)*x^2+(b)*x+(1)") (p "(a)*x+(b)")).children.length == 3

/-! #### BPR Example 1.17

`P = X⁴ + aX² + bX + c`, `Q = 4X³ + 2aX + b` (the derivative of `P`).

The tree `TRems(P, Q)` has the structure (0 = leaf sentinel):
```
P ─┬─ Q ─┬─ (−8a)X² + (−12b)X + (−16c)
   │      │   ├─ (−128a³ − 576b² + 512ac)X + (−64a²b − 768bc)
   │      │   │   ├─ −65536a⁵b² + 262144a⁶c − … ─── 0
   │      │   │   └─ 0
   │      │   ├─ (−64a²b − 768bc) ─── 0
   │      │   └─ 0
   │      ├─ (−12b)X + (−16c)
   │      │   ├─ −20736b⁵ + 55296ab³c + 196608bc³ ─── 0
   │      │   └─ 0
   │      ├─ (−16c) ─── 0
   │      └─ 0
   └─ 0
```
Nine leaf sentinels correspond to nine possible signed pseudo-remainder
sequences, branching at each level where the leading coefficient of a
truncation is non-constant.
-/

-- Helper: follow a path through the tree
private def nodeAt (t : RoseTree (AzPolynomial MvInt3)) : List Nat → AzPolynomial MvInt3
  | [] => t.root
  | i :: rest => nodeAt (t.children.getD i (.node 0 [])) rest

private def childCount (t : RoseTree (AzPolynomial MvInt3)) : List Nat → Nat
  | [] => t.children.length
  | i :: rest => childCount (t.children.getD i (.node 0 [])) rest

private def ex117tree :=
  tremsTree (p "x^4+(a)*x^2+(b)*x+(c)") (p "(4)*x^3+(2*a)*x+(b)")

-- Root: P (2 children: mkTRemsNode P Q + 0-sentinel)
#guard s (nodeAt ex117tree []) == "x^4+(a)*x^2+(b)*x+(c)"
#guard childCount ex117tree [] == 2

-- Level 1: Q (leading coeff 4 is constant, so tru(Q) = [Q])
-- 4 children: 3 tru truncations + 0-sentinel
#guard s (nodeAt ex117tree [0]) == "(4)*x^3+(2*a)*x+(b)"
#guard childCount ex117tree [0] == 4

-- Level 2: tru(−pRem(P, Q)) — leading coeff (−8a) is non-constant,
-- so tru produces three truncations (degree 2, 1, 0).
#guard s (nodeAt ex117tree [0, 0]) ==
  "(-8*a)*x^2+(-12*b)*x+(-16*c)"
#guard s (nodeAt ex117tree [0, 1]) ==
  "(-12*b)*x+(-16*c)"
#guard s (nodeAt ex117tree [0, 2]) ==
  "(-16*c)"
#guard childCount ex117tree [0, 0] == 3   -- 2 tru + 0-sentinel
#guard childCount ex117tree [0, 1] == 2   -- 1 tru + 0-sentinel
#guard childCount ex117tree [0, 2] == 1   -- 0-sentinel only

-- Level 3 from [0,0]: tru(−pRem(Q, (−8a)X²+…)) —
-- leading coeff (−128a³ − 576b² + 512ac) is non-constant, two truncations.
#guard s (nodeAt ex117tree [0, 0, 0]) ==
  "(-128*a^3-576*b^2+512*a*c)*x+(-64*a^2*b-768*b*c)"
#guard s (nodeAt ex117tree [0, 0, 1]) ==
  "(-64*a^2*b-768*b*c)"
#guard childCount ex117tree [0, 0, 0] == 2   -- 1 tru + 0-sentinel
#guard childCount ex117tree [0, 0, 1] == 1   -- 0-sentinel only

-- Level 3 from [0,1]: −pRem(Q, (−12b)X+(−16c)) is degree 0 → one truncation.
#guard s (nodeAt ex117tree [0, 1, 0]) ==
  "(-20736*b^5+55296*a*b^3*c+196608*b*c^3)"
#guard childCount ex117tree [0, 1, 0] == 1   -- 0-sentinel only

-- Level 4: the deepest non-leaf node.
#guard s (nodeAt ex117tree [0, 0, 0, 0]) ==
  "(-65536*a^5*b^2+262144*a^6*c-442368*a^2*b^4+2359296*a^3*b^2*c-2097152*a^4*c^2+4194304*a^2*c^3)"
#guard childCount ex117tree [0, 0, 0, 0] == 1   -- 0-sentinel only

-- All nine leaf parents, collected by tremsLeafParents
#guard (tremsLeafParents (p "x^4+(a)*x^2+(b)*x+(c)")
    (p "(4)*x^3+(2*a)*x+(b)")).map s ==
  [ "x^4+(a)*x^2+(b)*x+(c)",
    "(4)*x^3+(2*a)*x+(b)",
    "(-8*a)*x^2+(-12*b)*x+(-16*c)",
    "(-128*a^3-576*b^2+512*a*c)*x+(-64*a^2*b-768*b*c)",
    "(-65536*a^5*b^2+262144*a^6*c-442368*a^2*b^4+2359296*a^3*b^2*c-2097152*a^4*c^2+4194304*a^2*c^3)",
    "(-64*a^2*b-768*b*c)",
    "(-12*b)*x+(-16*c)",
    "(-20736*b^5+55296*a*b^3*c+196608*b*c^3)",
    "(-16*c)" ]

end Tests

end Azurite.AzPolynomial
