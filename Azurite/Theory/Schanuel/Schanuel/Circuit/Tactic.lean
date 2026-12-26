/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Circuit/Tactic.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Circuit.Basic
public meta import Lean.Elab.Tactic.Basic
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Syntax

set_option linter.all false -- as in the upstream build

section

/-!
Circuit tactic implementation: comparing paths of gates.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

public meta section
namespace Script
open Checks Lean Meta

/-- A certified change from `start` to `stop`. -/
structure Edit where
  start : G
  stop : G
  diff? : Option Expr
  deriving Inhabited

namespace Edit
def same (g : G) : Edit := ⟨g,g,none⟩
def diff (e : Edit) : Expr := e.diff?.getD (refl .zero e.start.ty e.start)

def ofThm (start stop : G) (regs : Array Expr) (nm : Name)
    (args : Array Expr) : Edit :=
  let c := start.cx
  match c.co? with
  | some co => ⟨start,stop,some (mkAppN (mkApp (c.f nm regs) co) args)⟩
  | none => -- These algorithms are called in a context with coherence.
    -- (Fallback unused, would not establish the requested transition.)
    same start

def rev (e : Edit) : Edit :=
  ⟨e.stop,e.start,e.diff?.map (sym .zero e.start.ty e.start e.stop)⟩

def thenE (e d : Edit) : Edit :=
  ⟨e.start,d.stop, match e.diff?, d.diff? with
    | none, o | o, none => o
    | some p, some q => some (tr .zero e.start.ty e.start e.stop d.stop p q)⟩

def seq (e d : Edit) : Edit :=
  let x := e.start
  let y := d.start
  ⟨x.seq y,e.stop.seq d.stop, if e.diff?.isSome || d.diff?.isSome then
    some (x.cx.f ``seqcongr #[x.a,x.b,y.b,x,e.stop,y,d.stop,e.diff,d.diff]) else none⟩

def par (e d : Edit) : Edit :=
  let x := e.start
  let y := d.start
  ⟨x.par y,e.stop.par d.stop, if e.diff?.isSome || d.diff?.isSome then
    some (x.cx.f ``parcongr #[x.a,x.b,y.a,y.b,x,e.stop,y,d.stop,e.diff,d.diff]) else none⟩

end Edit

/-- Push inverses to atoms (not needed in structural expressions). -/
def GTree.pushInv (rev : Bool) (t : GTree) : GTree × Edit :=
  if t.allPerm then
    let x := if rev then t.i else t
    (x, .same x.g)
  else match t with
  | inv g x =>
    let (p,e) := x.pushInv (!rev)
    let d := Edit.ofThm g.inv.inv g #[g.a,g.b] ``invG_invG #[g]
    (p, if rev then d.thenE e else e)
  | seq g h x y =>
    let (p,e) := x.pushInv rev
    let (q,d) := y.pushInv rev
    if rev then
      let r := Edit.ofThm (g.seq h).inv (h.inv.seq g.inv)
        #[g.a,g.b,h.b] ``invG_seq #[g,h]
      (q.s p,r.thenE (d.seq e))
    else (p.s q,e.seq d)
  | par g h x y =>
    let (p,e) := x.pushInv rev
    let (q,d) := y.pushInv rev
    let r := Edit.ofThm (g.par h).inv (g.inv.par h.inv)
      #[g.a,g.b,h.a,h.b] ``invG_par #[g,h]
    (p.p q, if rev then r.thenE (e.par d) else e.par d)
  | _ => let x := if rev then t.i else t; (x,.same x.g)

structure Step where
  atom : G
  inverse : Bool
  tailR : R
  deriving Inhabited

def Step.g (s : Step) : G := if s.inverse then s.atom.inv else s.atom
def Step.lift (s : Step) : G := s.g.par (.idG s.tailR)

/-- Normal form: alternate structural gates with atoms on the first register. -/
inductive Line where
  | pure (p : GTree)
  | snoc (prev : G) (l : Line) (s : Step) (p : GTree)
  deriving Inhabited

namespace Line

def g : Line → G
  | .pure t => t.g
  | .snoc a _ s p => (a.seq s.lift).seq p.g

def endStep (l : Line) (s : Step) (p : GTree) : Line := .snoc l.g l s p

/-- path ; t -/
def post (l : Line) (t : GTree) : Line × Edit :=
  match l with
  | .pure p => (.pure (p.s t), .same (p.g.seq t.g))
  | .snoc a k s p =>
    let z := k.endStep s (p.s t)
    let b := a.seq s.lift
    (z, Edit.ofThm (l.g.seq t.g) z.g #[b.a,b.b,p.g.b,t.g.b] ``seq_assoc #[b,p.g,t.g])

end Line

/-- Sew gate g (under spectator) onto path. -/
def GTree.sew (l : Line) (t : R) (gt : GTree) : Line × Edit :=
  let whole := l.g.seq (gt.g.par (.idG t))
  if gt.allPerm then l.post (gt.p (.idG t)) else
  match gt with
  | seq g h x y =>
    let (k,e) := x.sew l t
    let (z,d) := y.sew k t
    (z, .ofThm whole z.g #[g.a,g.b,h.b,l.g.a,t] ``sewseq
      #[l.g,g,h,k.g,z.g,e.diff,d.diff])
  | par g h x y =>
    let (l0,e0) := l.post (.assoc g.a h.a t)
    let (l1,e1) := x.sew l0 (h.a.p t)
    let (l2,e2) := l1.post (.hop g.b h.a t)
    let (l3,e3) := y.sew l2 (g.b.p t)
    let (z,e4) := l3.post (.s (.i (.assoc h.b g.b t)) (.p (.swap h.b g.b) (.idG t)))
    (z, .ofThm whole z.g #[g.a,g.b,h.a,h.b,l.g.a,t] ``sewpar
      #[l.g,g,h,l0.g,l1.g,l2.g,l3.g,z.g,e0.diff,e1.diff,e2.diff,e3.diff,e4.diff])
  | _ =>
    -- atom or inverse thereof
    let s : Step := match gt with
      | inv a _ => ⟨a,true,t⟩
      | _ => ⟨gt.g,false,t⟩
    let z := l.endStep s (.idG whole.b)
    (z, (Edit.ofThm z.g whole #[whole.a,whole.b] ``seq_id #[whole]).rev)

def pathOf (t : GTree) : Line × Edit :=
  if t.allPerm then (.pure t, .same t.g)
  else
    let (g,e) := t.pushInv false
    let (k,d) := g.sew (.pure (.i (.right g.g.a))) g.g.cx.o
    let (z,b) := k.post (.right g.g.b)
    (z, e.thenE (.ofThm g.g z.g #[g.g.a,g.g.b] ``sewn
      #[g.g,k.g,z.g,d.diff,b.diff]))

abbrev Pin := R × Nat
abbrev Bundle := Tree Pin

def marks (a : R) (k : Nat := 0) : Bundle := a.tree.stamp k
def ids (s : Bundle) := (s.map Prod.snd).flat

def GTree.move (t : GTree) (x : Bundle) (rev := false) : MetaM Bundle :=
  if let some y := t.tour rev x then pure y
  else throwError "circuit encountered a shape mismatch in gate {t.g.e} : {t.g.ty}"

def bothParts (p : Bundle) : MetaM (Bundle × Bundle) :=
  if let .p a b := p then pure (a,b)
  else throwError "circuit expected a register pair"

def weave (c : Cx) (x y : Bundle) : MetaM GTree :=
  if let some z := x.route? c Prod.fst Prod.snd y then pure z
  else throwError "circuit can't route the wires"

def gateEq (a b : G) : MetaM Bool := do
  if a.e == b.e then return true
  withReducible <| isDefEq a.e b.e

/-- Check whether consecutive steps on the same wires cancel. -/
def Step.cancel? (s t : Step) : MetaM (Option Expr) := do
  if s.inverse == t.inverse then return none
  let g := s.atom
  if !(← gateEq g t.atom) then return none
  if s.inverse then
    return some (Edit.ofThm g.inv.inv g #[g.a,g.b] ``invG_invG #[g]).rev.diff
  return some (refl .zero t.g.ty t.g)

def Edit.snoc (e : Edit) (s : Step) (p : GTree) :=
  (e.seq (.same s.lift)).seq (.same p.g)

/-- Interchange disjoint steps on the end of a path. -/
def swapEnd (k : Line) (s : Step) (mid : GTree) (t : Step) (out : GTree) :
    MetaM (Line × Edit) := do
  let g := s.g
  let h := t.g
  let b := marks g.b
  let x := marks s.tailR b.size
  -- mid : (b,x) ↦ (c,u), c coming entirely from x
  let (hc,u) ← bothParts (← mid.move (.p b x))
  let some cut := x.split g.cx Prod.fst (fun a => (ids hc).contains a.2)
    | throwError "circuit can't split wires"
  let z := cut.r
  let G := Tree.reg g.cx Prod.fst z
  let f ← weave g.cx x (.p hc z)
  let j ← weave g.cx (.p b z) u
  let hop := GTree.hop
  let lead (r : R) := GTree.p (.idG r) f
  let trail (r : R) := GTree.p (.idG r) j
  let im ← structural mid (.s (lead g.b) (.s (hop g.b h.a G) (trail h.a)))
  let (q,e) := k.post (.s (lead g.a) (hop g.a h.a G))
  let fin := GTree.s (hop g.b h.b G) ((trail h.b).s out)
  let t' := { t with tailR := g.a.p G }
  let s' := { s with tailR := h.b.p G }
  let path := (q.endStep t' (hop h.b g.a G)).endStep s' fin
  let start := ((k.endStep s mid).endStep t out).g
  return (path, .ofThm start path.g #[g.a,g.b,h.a,h.b,s.tailR,t.tailR]
    ``swapStep #[G,k.g.a,out.g.b,k.g,g,mid.g,h,out.g,f.g,j.g,q.g,im,e.diff])

/-- Locate a causally last atom on the specified wires; if successful bring it
to the end. `pins` is the annotation of the output wires by IDs, `want` the
desired IDs in order. As we track back through a disjoint step we allocate
fresh IDs for its inputs. -/
def surface (test : Step → MetaM Bool) (want : List Nat) (pins : Bundle) :
    Line → MetaM (Option (Line × Edit))
  | .pure _ => pure none
  | .snoc _ k s p => do
    let (b,r) ← bothParts (← p.move pins true)
    if ids b == want && (← test s) then
      let l := k.endStep s p
      return some (l,.same l.g)
    if (ids b).any want.contains then return none
    let fresh := (ids pins).foldl max 0 + 1
    let result ← surface test want (.p (marks s.g.a fresh) r) k
    let some (l,e) := result | return none
    let .snoc _ j t mid := l | throwError "expected surfaced atom"
    let (k',d) ← swapEnd j t mid s p
    return some (k',(e.snoc s p).thenE d)

/-- Cancel adjacent inverse steps (adjacency modulo disjoint interchanges). -/
def reducePath : Line → MetaM (Line × Edit)
  | .pure p => pure (.pure p,.same p.g)
  | .snoc _ k t p => do
    let (k₁,e) ← reducePath k
    let b := marks t.g.a
    let y := marks t.tailR b.size
    let some (k₂,d) ← surface (fun s => do return (← s.cancel? t).isSome)
          (ids b) (.p b y) k₁
      | return (k₁.endStep t p, e.snoc t p)
    let .snoc _ k' s mid := k₂ | throwError "expected cancelland"
    let some ih ← s.cancel? t | throwError "expected inverse step"
    let g := s.g
    let (_,x) ← bothParts (← mid.move (.p b y) true)
    let f ← weave g.cx x y
    let im ← structural mid (.p (.idG g.b) f)
    let (q,r) := k'.post (.s (.p (.idG g.a) f) p)
    let z := Edit.ofThm (k₂.endStep t p).g q.g
      #[g.a,g.b,s.tailR,t.tailR,k'.g.a,p.g.b] ``cancelStep
      #[k'.g,g,mid.g,t.g,p.g,f.g,q.g,ih,im,r.diff]
    return (q, ((e.thenE d).snoc t p).thenE z)

/-- If two paths represent the same gate up to permutations on input and output,
find a certifying input permutation given the output one by successively matching
the last atom. Does not attempt completeness (e.g. nullary gates). -/
def align (r : Line) (d : GTree) : Line → MetaM (GTree × Edit)
  | .pure p => do
    let .pure q := r | throwError "unmatched gate on RHS"
    let u := (p.s d).s q.i
    let d1 := Edit.ofThm (q.g.inv.seq q.g) (.idG q.g.b)
      #[q.g.a,q.g.b] ``inv_seq_self #[q.g]
    let pd := p.g.seq d.g
    let e := Edit.ofThm (u.g.seq q.g) (pd.seq d1.start)
      #[pd.a,pd.b,q.g.a,q.g.b] ``seq_assoc #[pd,q.g.inv,q.g]
    let e := e.thenE (.seq (.same pd) d1)
    let e := e.thenE (.ofThm e.stop pd #[pd.a,pd.b] ``seq_id #[pd])
    return (u,e.rev)
  | .snoc _ p s a => do
    let g := s.g
    let pinsG := marks g.b
    let x := marks s.tailR pinsG.size
    let pins ← (a.s d).move (.p pinsG x)
    let some (r',e) ← surface (fun t => gateEq t.g g) (ids pinsG) pins r
      | throwError "no match for LHS gate {g.e} in right path"
    let .snoc _ q t b := r' | throwError "expected surfaced atom"
    let (_,y) ← bothParts (← b.move pins true)
    let v ← weave g.cx x y
    let c ← structural (a.s d) (.s (.p (.idG g.b) v) b)
    let (u,z) ← align q (.p (.idG g.a) v) p
    let l := p.endStep s a
    let ed := Edit.ofThm (l.g.seq d.g) (u.g.seq r'.g)
      #[g.a,g.b,s.tailR,t.tailR,p.g.a,q.g.a] ``Checks.compare
      #[a.g.b,b.g.b,p.g,q.g,g,a.g,b.g,u.g,v.g,d.g,c,z.diff]
    return (u, ed.thenE (.seq (.same u.g) e.rev))

/-- Normalize a gate to a reduced path. -/
def lay (g : GTree) : MetaM (Line × Edit) := do
  let (l,p) := pathOf g
  let (r,q) ← reducePath l
  return (r,p.thenE q)

/-- Solve two circuits up to permutation on input. -/
def matchInput (g h : GTree) : MetaM (GTree × Edit) := do
  let (l,p) ← lay g
  let (r,q) ← lay h
  let (u,i) ← align r (.idG g.g.b) l
  let e := Edit.ofThm l.g (u.g.seq r.g)
    #[l.g.a,r.g.a,l.g.b] ``abraid #[l.g,r.g,u.g,i.diff]
  return (u,(p.thenE e).thenE (.seq (.same u.g) q.rev))

/-- Solve a gate identity. -/
def solveGate (g h : GTree) : MetaM Expr := do
  if g.allPerm && h.allPerm then return ← structural g h
  let (u,e) ← matchInput g h
  let j ← structural u (.idG g.g.a)
  return (Edit.ofThm g.g h.g #[g.g.a,g.g.b] ``finished_gate #[g.g,h.g,u.g,e.diff,j]).diff

end Script
end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
end

end

/-!
# Circuit tactics

See `circuit`, `state_circuit`. Syntax of gates as in `Circuit.Basic`.

Implementation: the terms built by these tactics use the circuit semantics
and laws, ending in particular in the specified `Coherent` instance where we
need coherence. (The tactic builds a proof; it doesn't extend any trusted base.)

Architecture:

* `Script`: meta code with proof-producing interpreter showing coherence
  of structural gates; also synthesizes rewiring permutations.
* `Path`: normalizes gates to alternating path of permutations and atom uses,
  does swaps/disjoint cancellations, and solves gate equations up to
  input permutation by matching the diagrams from the output side.
* `Checks`: corresponding lemmas.
* This file: state-expression solving by compiling the expressions to circuits
  at particular inputs, plus user interface.

-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

public meta section
namespace Script
open Checks Lean Meta Elab Tactic

/-- Parse a gate. Explicit arguments. -/
partial def readGate (gate : G) : GTree := go gate
where
  go (g : G) : GTree :=
    let c := g.cx
    let r (e : Expr) : R := ⟨c,e⟩
    let e := g.e.headBeta.cleanupAnnotations
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``GateSystem.idG, #[_,_,a] => .idG (r a)
    | some ``GateSystem.invG, #[_,_,a,b,f] =>
      (go ⟨r a,r b,f⟩).i
    | some ``GateSystem.seq, #[_,_,a,b,d,f,h] =>
      (go ⟨r a,r b,f⟩).s (go ⟨r b,r d,h⟩)
    | some ``GateSystem.par, #[_,_,a,b,d,u,f,h] =>
      (go ⟨r a,r d,f⟩).p (go ⟨r b,r u,h⟩)
    | some ``GateSystem.assocG, #[_,_,a,b,d] => .assoc (r a) (r b) (r d)
    | some ``GateSystem.swapG, #[_,_,a,b] => .swap (r a) (r b)
    | some ``GateSystem.leftG, #[_,_,a] => .left (r a)
    | some ``GateSystem.rightG, #[_,_,a] => .right (r a)
    | _, _ => .atom g

/-- Compile a state into the action of a gate on a pure input. -/
structure Compiled where
  input : WS
  gate : GTree
  output : Expr
  cert : Expr
  deriving Inhabited

partial def compileState (v : V) (a : R) (state : Expr) : Compiled :=
  let e := state.headBeta.cleanupAnnotations
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Wiring.run, #[_,_,_,_,A,B,g,x] =>
    let src : R := ⟨a.cx,A⟩
    let t := compileState v src x
    -- For a leaf input, no need to compose with id.
    if t.input.e == x then
      { input := t.input
        gate := readGate ⟨src,⟨a.cx,B⟩,g⟩
        output := state
        cert := refl v.v (mkApp v.x B) state }
    else
      { input := t.input
        gate := t.gate.s (readGate ⟨src,⟨a.cx,B⟩,g⟩)
        output := state
        cert := v.lemmaApp ``ev_compile #[t.input.a,A,B]
          #[t.gate.g,t.input,x,g,t.cert] }
  | some ``Wiring.pack, #[_,_,_,_,A,B,x,y] =>
    let t := compileState v ⟨a.cx,A⟩ x
    let u := compileState v ⟨a.cx,B⟩ y
    { input := t.input.p u.input
      gate := t.gate.p u.gate
      output := state
      cert := v.lemmaApp ``ev_par #[t.input.a,u.input.a,A,B]
        #[t.gate.g,u.gate.g,t.input,u.input,x,y,t.cert,u.cert] }
  | _, _ =>
    { input := if e.isAppOfArity ``Wiring.vac 4 then .o v else .l v a state
      gate := .idG a, output := state
      cert := v.lemmaApp ``run_id #[] #[a,state] }

/-- Reassemble matching inputs by permuting their (state-level) components. -/
structure Port where
  key : Nat
  reg : R
  val : Expr
  pins : List Nat
  deriving Inhabited

abbrev Layout := Tree Port

/-- Annotate input components with wire IDs, including the case when a
component's register is itself a pair. -/
def annotate (start : Nat) (pins : Bundle) : WS → Layout
  | .o _ => .o
  | .l _ r e => .l ⟨start,r,e,ids pins⟩
  | .pair _ _ _ x y =>
    let (a,b) := match pins with | .p a b => (a,b) | _ => (.o,.o)
    .p (annotate start a x) (annotate (start+x.tree.size) b y)

def alignLayout (src : List Port) (requirePins : Bool) :
    Layout → StateT (List Nat) MetaM Layout
  | .o => pure .o
  | .p x y => Tree.p <$> alignLayout src requirePins x <*> alignLayout src requirePins y
  | .l t => do
    let used ← get
    let cand := src.filter fun s => !(used.contains s.key) &&
      (!requirePins || t.pins == s.pins)
    let found ←
      if let some s := cand.find? fun s => s.val == t.val then pure (some s)
      else liftM (m:=MetaM) (cand.findM? (fun s => withReducible <|
        isDefEq s.reg.e t.reg.e <&&> isDefEq s.val t.val))
    let some s := found | throwError "circuit couldn't match state {t.val}"
    set (s.key :: used)
    return .l s

def routeState (v : V) (x y : WS) (desired : Option GTree) :
    MetaM (GTree × Expr) := do
  -- Quick path when desired directly moves x to y.
  if let some d := desired then
    if let .ok (z,p) := d.trace v false x then
      if z.e == y.e then return (d,p)
  if desired.isNone && x.e == y.e then
    return (.idG x.a,v.lemmaApp ``run_id #[] #[x.a,x])
  let pins := marks x.a
  let moved ← match desired with
    | none => pure (marks y.a)
    | some d => d.move pins
  let src := annotate 0 pins x
  let dst ← (alignLayout src.flat desired.isSome (annotate 0 moved y)).run' []
  let some w := Tree.route? v.cx Port.reg Port.key src dst
    | throwError "circuit couldn't match packed states"
  let (z,p) ← ofExcept (w.trace v false x)
  unless z.e == y.e || (← isDefEq z y) do throwError "circuit couldn't match packed states"
  if let some d := desired then
    let r ← structural d w
    return (d,v.lemmaApp ``ev_via #[x.a,y.a] #[d.g,w.g,x,y,r,p])
  return (w,p)

def fast? (v : V) (t u : Compiled) : Option Expr := do
  let .ok (x,p) := t.gate.trace v false t.input | none
  let .ok (y,q) := u.gate.trace v false u.input | none
  guard (x.e == y.e)
  let T := mkApp v.x x.a
  let z := v.runE t.gate.g t.input
  let w := v.runE u.gate.g u.input
  let p := tr v.v T t.output z x (sym v.v T z t.output t.cert) p
  let q := tr v.v T y w u.output (sym v.v T w y q) u.cert
  return tr v.v T t.output x u.output p q

def solveState (cohere : Bool) (v : V) (t u : Compiled) :
    MetaM (Expr × List MVarId) := do
  if cohere then
    if let some p := fast? v t u then return (p,[])
  let closeWith (i : GTree) (stateProof gateProof : Expr) :=
    v.lemmaApp ``finished_state #[t.input.a,u.input.a,t.gate.g.b]
      #[t.gate.g,u.gate.g,i.g,t.input,u.input,t.output,u.output,
        t.cert,u.cert,gateProof,stateProof]
  if cohere then
    let (i,e) ← matchInput t.gate u.gate
    let (_,p) ← routeState v t.input u.input (some i)
    return (closeWith i p e.diff,[])
  else
    let (i,p) ← routeState v t.input u.input none
    let q ← mkFreshExprSyntheticOpaqueMVar (← mkEq t.gate.g (i.s u.gate).g)
    return (closeWith i p q, [q.mvarId!])

def getCx (r : Expr) (cohere : Bool) (explicit? : Option Expr := none) : MetaM Cx := do
  let u ← getDecLevel r
  let w ← match explicit? with
    | some e => pure e
    | none => synthInstance (mkApp (mkConst ``GateSystem [u]) r)
  let co? ← if cohere then
    some <$> synthInstance (mkApp2 (mkConst ``Coherent [u]) r w)
  else pure none
  return ⟨u,r,w,co?⟩

def discharge (cohere : Bool) (goal : MVarId) : MetaM (List MVarId) :=
  goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let some (ty,l,r) := type.eq?
      | throwError "circuit expected an equality goal"
    let (p,gs) ← do
      if ty.isAppOfArity ``Gate 4 then
        unless cohere do throwError "expected a state equality, not a gate equality"
        let #[R',w,a,b] := ty.getAppArgs | throwError "expected gate"
        let c ← getCx R' true w
        let a := (⟨c,a⟩ : R)
        let b := (⟨c,b⟩ : R)
        let p ← solveGate (readGate ⟨a,b,l⟩) (readGate ⟨a,b,r⟩)
        pure (p,[])
      else
        let .app x ae := ty | throwError "expected state type X A"
        let c ← getCx (← inferType ae) cohere
        let a : R := ⟨c,ae⟩
        let v ← getDecLevel ty
        let w ← synthInstance (mkApp3 (mkConst ``Wires [c.u,v]) c.r c.w x)
        let v : V := ⟨c,v,x,w⟩
        solveState cohere v (compileState v a l) (compileState v a r)
    -- sanity-check applications (also kernel-checked as part of final theorem)
    check p
    unless ← isDefEq type (← inferType p) do throwError "circuit type mismatch"
    unless ← goal.checkedAssign p do throwError "circuit failed assignment"
    return gs

end Script

open Script Lean Elab Tactic

/-- Prove a gate or state equality by circuit coherence. Expects
goal type `Eq` with type argument syntactically `A ⇝ B` (i.e. `Gate A B`)
or `X A` (`X` inferred as all-but-last app spine). Expects matching
`GateSystem`, `Coherent`, `Wires` instances. Use syntax of `Circuit.Basic` for
states and gates (anything else treated as an atom; unfold your defs
first). For register shapes, use syntax `A ◇ B` and `unitR`; also
`Prod`, `Unit` in the standard `Type` world. Like the states and
gates, these recognized constructors across the circuits are expected
to refer to one and the same `GateSystem`/`Wiring` instance.

Uses essentially symmetric monoidal coherence (plus handles some
inverse cancellations). Avoid relying on nontrivial defeq; avoid for
very large circuits; does not guarantee completeness (e.g. circuits
involving the unit object).
-/
scoped elab &"circuit" : tactic => liftMetaTactic (discharge true)

/-- For a state expression goal, reduce to a gate identity goal.
Inputs greedily matched (by occurrence order in case of ties).
Doesn't require `Coherent`. -/
scoped elab &"state_circuit" : tactic => liftMetaTactic (discharge false)

end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
