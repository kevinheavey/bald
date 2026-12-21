import DynScriptPlan
import LinkReferencePacking

/-! Interpret the placement subset of SECTIONS on live contributions.
A selector operates on the parts themselves. Section names and even
contents can be identical without losing an occurrence or its fixups. -/
namespace LinkReference.Packing
open LinkObjects Relr.Dynamic

structure Plan (ps : List Part) where
  groups : List Group
  perm : (groups.flatMap Group.parts).Perm ps

namespace ScriptLayout

def input (p : Part) : Merge.Input :=
  {file := p.block.id / 65536, index := p.block.id % 65536, name := p.name,
   flags := p.flags, kind := if p.zeroFill then 8 else 1, align := max 1 p.alignment, size := p.size}

structure Selection (ps : List Part) where
  picked : List Part
  left : List Part
  perm : (picked ++ left).Perm ps

def select (gc : Bool) (ps : List Part) : List Script.Action → Option (Selection ps)
  | [] => some ⟨[],ps,.refl _⟩
  | .select sel :: acts => do
    guard (!gc || !sel.keep)
    let matchesPart := fun p => Script.accepts (input p) (.select sel)
    let keep := ps.filter matchesPart
    let skip := ps.filter fun p => !matchesPart p
    let rest ← select gc skip acts
    let sorted := if sel.keys.isEmpty then keep else
      keep.mergeSort (fun a b => Script.earlier (input a) (input b) sel.keys)
    have sort : sorted.Perm keep := by
      unfold sorted
      split
      · exact .refl _
      exact List.mergeSort_perm _ _
    return ⟨sorted ++ rest.picked,rest.left,by
      rw [List.append_assoc]
      exact (sort.append rest.perm).trans (List.filter_append_perm ..)⟩
  | _ => none

def walk (gc : Bool) (e : Script.Env) (ps : List Part) :
    List Script.Command → Option (Plan ps)
  | [] => if h : ps = [] then some ⟨[],by rw [h]; exact .refl _⟩ else none
  | c::cs => do
    if let some t := c.assignment then
      guard (c.name == ".")
      return ← walk gc (← Script.assign e c.name t) ps cs
    let selected ← select gc ps c.body
    match selected with
    | ⟨[],left,consumed⟩ =>
      let rest ← walk gc e left cs
      return ⟨rest.groups,rest.perm.trans consumed⟩
    | ⟨p::tail,left,consumed⟩ =>
      if compatible : ∀ q ∈ tail, alike p q then
        let name := c.name.toList.map Char.toNat
        guard (!name.isEmpty && c.name.toList.all Script.ident && name.all (· < 256))
        if clean : 0 ∉ name then
          let g : Group := ⟨p,tail,compatible,some name,by simpa using clean,none⟩
          let addr ← Script.position e c g.align
          let stop := finish addr g.parts
          guard (e.dot ≤ addr && addr % g.align == 0 && stop < 2^47)
          let sec : Script.Section := ⟨addr,addr,stop-addr,g.align⟩
          let next := {e with dot := stop, sections := (c.name,sec)::e.sections}
          let rest ← walk gc next left cs
          return ⟨{g with requested := some addr} :: rest.groups,by
            exact (rest.perm.append_left (p::tail)).trans consumed⟩
        else none
      else none

/-- The static front end has no script symbol table and does not yet
solve the dependence of SIZEOF_HEADERS on the resulting load count. -/
def supportedExpr (t : Script.Tree) :=
  !t.render.any (fun x => x == "SIZEOF_HEADERS" || x == "DEFINED")

def plan (gc : Bool) (src : String) (ps : List Part) : Option (Plan ps) := do
  -- The frame audit needs individual .eh_frame headers in input order.
  guard (!ps.any (·.block.unwind))
  let cs ← Script.script src
  guard (cs.all fun c => c.assignment.all supportedExpr && c.address.all supportedExpr)
  let cmds := Script.expand false cs (ps.map input)
  walk gc {lld := false} ps cmds

end ScriptLayout

def proposed (j : Job) : Option (Plan j.parts) :=
  match j.options.script with
  | none => some ⟨ordinary j.parts,ordinary_perm _⟩
  | some src => ScriptLayout.plan j.source.gc src j.parts

/-- Total for the layout API. An invalid script fails input preparation. -/
def design (j : Job) : Plan j.parts :=
  match proposed j with
  | some p => p
  | none => ⟨ordinary j.parts,ordinary_perm _⟩

end LinkReference.Packing
