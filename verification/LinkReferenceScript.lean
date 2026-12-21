import DynScriptPlan
import LinkReferenceSpacing

/-! Interpret the placement subset of SECTIONS on live contributions.
A selector operates on the parts themselves. Section names and even
contents can be identical without losing an occurrence or its fixups. -/
namespace LinkReference.Packing
open LinkObjects Relr.Dynamic

structure Plan (ps : List Part) where
  groups : List Group
  perm : (groups.flatMap Group.parts).Perm ps

namespace ScriptLayout

abbrev input := Part.scriptInput

structure Selection (ps : List Part) where
  events : List Event
  left : List Part
  perm : (inputs events ++ left).Perm ps

def select (ps : List Part) : List Script.Action → Option (Selection ps)
  | [] => some ⟨[],ps,.refl _⟩
  | .select sel :: acts => do
    let matchesPart := fun p => Script.accepts (input p) (.select sel)
    let keep := ps.filter matchesPart
    let skip := ps.filter fun p => !matchesPart p
    let rest ← select skip acts
    let sorted := if sel.keys.isEmpty then keep else
      keep.mergeSort (fun a b => Script.earlier (input a) (input b) sel.keys)
    have sort : sorted.Perm keep := by
      unfold sorted
      split
      · exact .refl _
      exact List.mergeSort_perm _ _
    return ⟨sorted.map Event.emit ++ rest.events,rest.left,by
      simp only [inputs,List.filterMap_append,List.filterMap_map,Function.comp_def,Event.part,
        List.filterMap_some,List.append_assoc]
      exact (sort.append rest.perm).trans (List.filter_append_perm ..)⟩
  | .assign n t :: acts => do
    guard (n == ".")
    let rest ← select ps acts
    return ⟨.move t :: rest.events,rest.left,rest.perm⟩
  | .check t :: acts => do
    let rest ← select ps acts
    return ⟨.check t :: rest.events,rest.left,rest.perm⟩
  | .bytes .. :: _ => none

def walk (e : Script.Env) (ps : List Part) :
    List Script.Command → Option (Plan ps)
  | [] => if h : ps = [] then some ⟨[],by rw [h]; exact .refl _⟩ else none
  | c::cs => do
    if let some t := c.assignment then
      guard (c.name == ".")
      return ← walk (← Script.assign e c.name t) ps cs
    let selected ← select ps c.body
    match h : inputs selected.events with
    | [] =>
      guard selected.events.isEmpty
      let rest ← walk e selected.left cs
      return ⟨rest.groups,rest.perm.trans (by simpa [h] using selected.perm)⟩
    | p::tail =>
      if compatible : ∀ q ∈ tail, alike p q then
        let name := c.name.toList.map Char.toNat
        guard (!name.isEmpty && c.name.toList.all Script.ident && name.all (· < 256))
        if clean : 0 ∉ name then
          let g : Group := ⟨p,tail,compatible,some name,by simpa using clean,none,[]⟩
          let addr ← Script.position e c g.align
          guard (e.dot ≤ addr && addr % g.align == 0 && addr < 2^47)
          let sec : Script.Section := ⟨addr,addr,0,g.align⟩
          let body := {e with dot := addr, body := some c.name, sections := (c.name,sec)::e.sections}
          let ds ← schedule g.zero body addr selected.events
          let stop := finish addr g.parts ds
          guard (stop < 2^47)
          let next := {e with dot := stop, sections := (c.name,{sec with size := stop-addr})::e.sections}
          let rest ← walk next selected.left cs
          return ⟨{g with requested := some addr,padding := ds} :: rest.groups,by
            exact (rest.perm.append_left (p::tail)).trans (by rw [← h]; exact selected.perm)⟩
        else none
      else none

/-- The static front end has no script symbol table and does not yet
solve the dependence of SIZEOF_HEADERS on the resulting load count. -/
def supportedExpr (t : Script.Tree) :=
  !t.render.any (fun x => x == "SIZEOF_HEADERS" || x == "DEFINED")

def supportedAction : Script.Action → Bool
  | .assign _ t | .check t => supportedExpr t
  | .bytes .. => false
  | .select .. => true

def plan (src : String) (ps : List Part) : Option (Plan ps) := do
  -- The frame audit needs individual .eh_frame headers in input order.
  guard (!ps.any (·.block.unwind))
  let cs ← Script.script src
  guard (cs.all fun c => c.assignment.all supportedExpr && c.address.all supportedExpr &&
    c.body.all supportedAction)
  let cmds := Script.expand false cs (ps.map input)
  walk {lld := false} ps cmds

end ScriptLayout

def proposed (j : Job) : Option (Plan j.parts) :=
  match j.options.script with
  | none => some ⟨ordinary j.parts,ordinary_perm _⟩
  | some src => ScriptLayout.plan src j.parts

/-- Total for the layout API. An invalid script fails input preparation. -/
def design (j : Job) : Plan j.parts :=
  match proposed j with
  | some p => p
  | none => ⟨ordinary j.parts,ordinary_perm _⟩

end LinkReference.Packing
