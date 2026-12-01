/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Tru
public import Azurite.AzPolynomial.PRem
public import Azurite.AzPolynomial.Equiv.PRem
public import Azurite.AzPolynomial.Equiv.Algebra

@[expose] public section

/-!
# Tree of possible signed pseudo-remainder sequences `TRems(P, Q)`

Computable version of BPR's `TRems(P, Q)` for
`P, Q ∈ D[Y₁, …, Y_k][X]`, represented as
`AzPolynomial (AzMvPolynomial k D ord)`.

Two functions are provided:

* `tremsTree P Q` — builds the full `RoseTree`, useful for debugging.
* `tremsLeafParents P Q` — returns only the leaf-parent polynomials, which is the
  information needed by later algorithms.
-/

namespace Azurite.AzPolynomial

open AzMvPolynomial

variable {k : ℕ} {D : Type _} [CommRing D] [IsDomain D] [DecidableEq D]
         {ord : MonomialOrder}

/-! ### Rose tree -/

/-- Rose tree: a node labelled by `α` with a list of subtrees. -/
inductive RoseTree (α : Type*) where
  | node : α → List (RoseTree α) → RoseTree α

/-- The label at the root of a `RoseTree`. -/
def RoseTree.root : RoseTree α → α
  | .node a _ => a

/-- The children of a `RoseTree` node. -/
def RoseTree.children : RoseTree α → List (RoseTree α)
  | .node _ cs => cs

/-- Collect all leaf labels (nodes with no children). -/
def RoseTree.leaves : RoseTree α → List α
  | .node a [] => [a]
  | .node _ cs => cs.flatMap RoseTree.leaves

/-- All root-to-leaf paths, represented as lists of node labels from
the root's immediate child down to the leaf.
A leaf (no children) produces the single empty path `[]`.
A branching node distributes paths through each child subtree. -/
def RoseTree.leafPaths : RoseTree α → List (List α)
  | .node _ [] => [[]]
  | .node _ cs => cs.flatMap fun c =>
      c.leafPaths.map (c.root :: ·)

/-! ### Supporting lemmas for termination -/

private theorem natDegree_neg (p : AzPolynomial (AzMvPolynomial k D ord)) :
    (-p).natDegree = p.natDegree := by
  simp only [natDegree]
  congr 1
  show (-p).coeffs.size = p.coeffs.size
  change (mapZeroInjective _ _ p).coeffs.size = p.coeffs.size
  simp [mapZeroInjective]

private theorem natDegree_pRem_lt
    (P Q : AzPolynomial (AzMvPolynomial k D ord))
    (hQ : Q ≠ 0) (hR : pRem P Q ≠ 0) :
    (pRem P Q).natDegree < Q.natDegree := by
  have hQP : AzPolynomial.toPoly Q ≠ 0 := by
    intro h; exact hQ (toPoly_inj.mp (by rw [h, toPoly_zero]))
  have hRP : AzPolynomial.toPoly (pRem P Q) ≠ 0 := by
    intro h; exact hR (toPoly_inj.mp (by rw [h, toPoly_zero]))
  have hdeg := degree_toPoly_pRem_lt P Q hQP
  have := Polynomial.natDegree_lt_natDegree hRP hdeg
  rwa [AzPolynomial.natDegree_toPoly, AzPolynomial.natDegree_toPoly] at this

private theorem natDegree_mem_tru_le
    (p : AzPolynomial (AzMvPolynomial k D ord))
    (child : AzPolynomial (AzMvPolynomial k D ord))
    (hmem : child ∈ tru p) : child.natDegree ≤ p.natDegree := by
  unfold tru at hmem
  split_ifs at hmem with h0 hbase
  · simp at hmem
  · rw [List.mem_singleton.mp hmem]
  · rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact le_refl _
    · have ih := natDegree_mem_tru_le _ child hmem
      have := natDegree_truncate_le (p.natDegree - 1) p
      omega
termination_by p.natDegree
decreasing_by
  have hQpos : 0 < p.natDegree := by
    simp only [Bool.or_eq_true, beq_iff_eq] at *
    omega
  have h := natDegree_truncate_le (p.natDegree - 1) p
  omega

/-- Shared termination argument for `mkTRemsNode` and `mkTRemsLeafParentsAux`. -/
theorem natDegree_child_lt_of_mem_tru_neg_pRem
    {parentPol curPol child : AzPolynomial (AzMvPolynomial k D ord)}
    (h_ne : curPol ≠ 0)
    (hmem : child ∈ tru (-(pRem parentPol curPol))) :
    child.natDegree < curPol.natDegree := by
  by_cases h4 : pRem parentPol curPol = 0
  · -- pRem = 0 ⇒ tru(-0) = tru 0 = [], contradicting hmem
    rw [h4, neg_zero] at hmem; unfold tru at hmem; simp at hmem
  · have h1 := natDegree_mem_tru_le _ child hmem
    have h5 := natDegree_pRem_lt parentPol curPol h_ne h4
    have h6 : (-(pRem parentPol curPol)).natDegree =
        (pRem parentPol curPol).natDegree := natDegree_neg _
    omega

/-! ### Building the tree -/

/-- Build the subtree of `TRems` rooted at `curPol`, whose parent
holds `parentPol`. Terminates because `natDegree` strictly decreases
through `pRem` and `tru`. -/
def mkTRemsNode
    (parentPol curPol : AzPolynomial (AzMvPolynomial k D ord)) :
    RoseTree (AzPolynomial (AzMvPolynomial k D ord)) :=
  if _h : curPol == 0 then .node curPol []
  else
    let next := -(pRem parentPol curPol)
    let children := tru next
    .node curPol ((children.attach.map fun ⟨child, _hmem⟩ =>
      mkTRemsNode curPol child) ++ [.node 0 []])
termination_by curPol.natDegree
decreasing_by
  simp only [beq_iff_eq] at _h
  exact natDegree_child_lt_of_mem_tru_neg_pRem _h _hmem

/-- BPR's **tree of possible signed pseudo-remainder sequences**
`TRems(P, Q)` — full tree, useful for debugging.

The root contains `P`; its children are the elements of `tru(Q)`;
each deeper level unfolds via `tru(−pRem(…))`. A node whose
polynomial is `0` is a leaf. -/
def tremsTree
    (P Q : AzPolynomial (AzMvPolynomial k D ord)) :
    RoseTree (AzPolynomial (AzMvPolynomial k D ord)) :=
  .node P ((tru Q).map (mkTRemsNode P) ++ [.node 0 []])

/-- Collect the **leaf-parent polynomials** of `TRems(P, Q)`:
the last nonzero polynomial in each branch. In BPR's terminology
a leaf has `Pol(N) = 0`; this function returns `Pol(p(L))`, the
parent of each such leaf. More efficient than building the full
tree when only the leaf parents are needed. -/
def mkTRemsLeafParentsAux
    (parentPol curPol : AzPolynomial (AzMvPolynomial k D ord)) :
    List (AzPolynomial (AzMvPolynomial k D ord)) :=
  if _h : curPol == 0 then []
  else
    curPol :: (tru (-(pRem parentPol curPol))).attach.flatMap fun ⟨child, _hmem⟩ =>
        mkTRemsLeafParentsAux curPol child
termination_by curPol.natDegree
decreasing_by
  simp only [beq_iff_eq] at _h
  exact natDegree_child_lt_of_mem_tru_neg_pRem _h _hmem

/-- The **leaf-parent polynomials** of `TRems(P, Q)`: the last nonzero
polynomial in each branch. In BPR a leaf has `Pol(N) = 0`; this
returns `Pol(p(L))` for each leaf `L`. -/
def tremsLeafParents
    (P Q : AzPolynomial (AzMvPolynomial k D ord)) :
    List (AzPolynomial (AzMvPolynomial k D ord)) :=
  P :: (tru Q).flatMap (mkTRemsLeafParentsAux P)

/-! ### Tests -/

end Azurite.AzPolynomial
