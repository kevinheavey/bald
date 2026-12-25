import LinkReferenceEquivalence
import Lean

/-! Tools for proofs that run the reference on real files. `cbv` and the kernel evaluate it, without compiled code.
Reading a file as an array costs gigabytes, so a file is one number here, and proofs about it use an `opaque` copy
whose bytes `cbv` takes from the number. -/
open Lean Elab Command Term Meta

/-- `evaluated x : T := t` defines `x` as the value of `t`, and `x_is : t = x` says so. The kernel checks the proof. -/
syntax "evaluated " ident " : " term " := " term : command
elab_rules : command
  | `(evaluated $x : $type := $t) => liftTermElabM do
    let name := (← getCurrNamespace) ++ x.getId
    let settle (e : Expr) : Expr := e.replaceLevel fun | .mvar _ => some Level.zero | _ => none
    let ty ← elabType type
    let e ← instantiateMVars (← elabTermEnsuringType t ty)
    synthesizeSyntheticMVarsNoPostponing
    let e := settle (← instantiateMVars e)
    let ty := settle (← instantiateMVars ty)
    let (v,p) ← match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
      | .rfl .. => pure (e,← mkEqRefl e)
      | .step v p .. => pure (← instantiateMVars v,← instantiateMVars p)
    addDecl (.defnDecl {name,levelParams := [],type := ty,value := v,hints := .abbrev,safety := .safe})
    let c := Lean.mkConst name
    addDecl (.thmDecl {name := name.appendAfter "_is",levelParams := [],type := ← mkEq e c,value := p})

/-- The value of a term, by the kernel's evaluation. Strings become literals, and functions and proofs stay. -/
private partial def deep (e : Expr) : MetaM Expr := do
  let t ← inferType e
  if ← isProp t then return e
  let env ← getEnv
  let ty ← whnf t
  if ty.isForall || ty.isSort then return e
  if ty.isConstOf ``String then
    let lctx ← getLCtx
    let value (e : Expr) : MetaM Expr := match Kernel.whnf env lctx e with
      | .ok v => pure v
      | .error _ => throwError "no value"
    if let .lit (.strVal _) := ← value e then return ← value e
    let mut rest ← value (← mkAppM ``List.map #[mkConst ``Char.toNat,← mkAppM ``String.toList #[e]])
    let mut s := ""
    while rest.isAppOfArity ``List.cons 3 do
      let .lit (.natVal n) ← value (rest.getArg! 1) | throwError "a character without a value"
      s := s.push (Char.ofNat n)
      rest ← value (rest.getArg! 2)
    return mkStrLit s
  let v ← match Kernel.whnf env (← getLCtx) e with
    | .ok v => pure v
    | .error _ => throwError "no value"
  if v.isLit then return v
  let f := v.getAppFn
  unless f.isConst do return v
  let some (.ctorInfo c) := env.find? f.constName! | return v
  let args := v.getAppArgs
  let mut out := #[]
  for i in [0:args.size] do
    out := out.push (← if i < c.numParams then pure args[i]! else deep args[i]!)
  return mkAppN f out
/-- `computed x : T := t` defines `x` as the value of `t`, and `x_is : t = x` says so, which the kernel checks by evaluation. -/
syntax "computed " ident " : " term " := " term : command
elab_rules : command
  | `(computed $x : $type := $t) => liftTermElabM do
    let name := (← getCurrNamespace) ++ x.getId
    let settle (e : Expr) : Expr := e.replaceLevel fun | .mvar _ => some Level.zero | _ => none
    let ty ← elabType type
    let e ← elabTermEnsuringType t ty
    synthesizeSyntheticMVarsNoPostponing
    let e := settle (← instantiateMVars e)
    let ty := settle (← instantiateMVars ty)
    let v ← deep e
    addDecl (.defnDecl {name,levelParams := [],type := ty,value := v,hints := .abbrev,safety := .safe})
    let c := Lean.mkConst name
    let p ← mkEqRefl e
    addDecl (.thmDecl {name := name.appendAfter "_is",levelParams := [],type := ← mkEq e c,value := p})
/-- Closes an equation by the kernel's evaluation alone. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_,a,_) := t.eq? | throwError "not an equation"
  let n ← Lean.mkAuxDeclName `evaluated
  addDecl (.thmDecl {name := n,levelParams := [],type := t,value := ← mkEqRefl a})
  g.assign (Lean.mkConst n)

/-- `reach a b from M in N` lets the rest of the section name the private definitions `N.a` and `N.b` of the module `M`. -/
elab "reach " ids:ident+ " from " m:ident " in " n:ident : command => do
  for id in ids do
    let full := mkPrivateNameCore m.getId (n.getId ++ id.getId)
    unless (← getEnv).contains full do throwErrorAt id "no such private definition"
    modifyScope fun s => {s with openDecls := .explicit id.getId full :: s.openDecls}

namespace Literal
open Relr.Elf
/-- Byte `p` of a file whose bytes are the digits of `whole`, the first one lowest. -/
def digit (whole p : Nat) : UInt8 := UInt8.ofNat (whole >>> (8*p) % 256)
def file (n whole : Nat) : ByteArray := ⟨((List.range n).map (digit whole)).toArray⟩
theorem file_size (n whole : Nat) : (file n whole).size = n := by simp [file,ByteArray.size]
theorem file_bytes {n whole : Nat} (small : whole < 2^(8*n)) (p : Nat) : bytes (file n whole) p = whole >>> (8*p) % 256 := by
  unfold bytes
  split
  · rename_i h
    simp only [file,ByteArray.get,List.getElem_toArray,List.getElem_map,List.getElem_range,digit]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  · rename_i h
    rw [file_size] at h
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))]
/-- Files with the same list of bytes are the same. -/
theorem file_extract {n whole a b : Nat} {xs : List UInt8} (same : (((List.range n).map (digit whole)).drop a).take (b-a) = xs) : (file n whole).extract a b = ⟨xs.toArray⟩ := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  apply Array.ext'
  rw [Array.toList_extract]
  subst same
  simp [file,List.extract_eq_take_drop]
theorem file_same {b : ByteArray} {n whole : Nat} (same : b.data.toList = (List.range n).map (digit whole)) : b = file n whole := by
  apply ByteArray.ext; apply Array.ext'; exact same
end Literal

namespace LinkEvaluate
open LinkReference LinkObjects CoreLink
/-- The answer of a step, hidden from the unifier. -/
@[irreducible] def go {α : Type} (x : Snapshot α) (s : Files) : ResultOf α := x.run s
theorem go_is {α : Type} (x : Snapshot α) (s : Files) : go x s = x.run s := by unfold go; rfl
theorem go_bind {α β : Type} (x : Snapshot α) (f : α → Snapshot β) (s : Files) : go (x >>= f) s = (go x s).bind fun v => go (f v) s := by simp only [go_is]; rfl
theorem go_pure {α : Type} (x : α) (s : Files) : go (pure x) s = .ok x := by rw [go_is]; rfl
theorem go_lift {α : Type} (x : ResultOf α) (s : Files) : go (Disk.lift x) s = x := by rw [go_is]; cases x <;> rfl
theorem ok_bind {α β : Type} (x : α) (f : α → ResultOf β) : (Except.ok x : ResultOf α).bind f = f x := (rfl)
/-- The relocation tables of a section without a hash map, whose places the kernel can't compute since they depend on the size of a word. -/
theorem tables_plain (f : Relr.Elf.Objects.FileInfo) (i : Nat) :
    (SystemLink.relocTables f).getD i #[] = (f.sections.toList.filter fun t => t.relocations && t.info == i).toArray := by
  have go : ∀ (l : List Relr.Elf.Objects.Section) (m : Std.HashMap Nat (Array Relr.Elf.Objects.Section)),
      (l.foldl (fun m t => if t.relocations then m.alter t.info fun ts => some ((ts.getD #[]).push t) else m) m).getD i #[] =
        m.getD i #[] ++ (l.filter fun t => t.relocations && t.info == i).toArray := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      intro m
      rw [List.foldl_cons,ih]
      by_cases r : t.relocations <;> by_cases e : t.info = i <;>
        simp [r,e,Std.HashMap.getElem?_alter,Std.HashMap.getD_eq_getD_getElem?]
  unfold SystemLink.relocTables
  rw [← Array.foldl_toList,go]; simp
/-- Evaluate a goal in which the detailed linker reads an object. -/
macro "reads_object" : tactic => `(tactic| (
  delta SystemLink.ObjectFile.read SystemLink.ObjectFile.decode SystemLink.readSection
  simp only [tables_plain]
  decide +kernel))
end LinkEvaluate
