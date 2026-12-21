import DynScriptPlan
import LinkReferenceRegions
import LinkReferenceBuckets
import LinkReferenceSpacing

/-! Interpret the placement subset of SECTIONS on live contributions.
A selector operates on the parts themselves. Section names and even
contents can be identical without losing an occurrence or its fixups. -/
namespace LinkReference.Packing
open LinkObjects Relr.Dynamic

structure Plan (ps : List Part) where
  groups : List Group
  perm : (groups.flatMap Group.parts).Perm ps
  symbols : ScriptLayout.Bindings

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
    let rest ← select ps acts
    return ⟨.assign n t :: rest.events,rest.left,rest.perm⟩
  | .check t :: acts => do
    let rest ← select ps acts
    return ⟨.check t :: rest.events,rest.left,rest.perm⟩
  | .bytes .. :: _ => none

def walk (e : Script.Env) (ps : List Part) :
    List Script.Command → Option (Plan ps)
  | [] => if h : ps = [] then some ⟨[],by rw [h]; exact .refl _,e.symbols⟩ else none
  | c::cs => do
    if let some t := c.assignment then
      return ← walk (← Script.assign e c.name t) ps cs
    let selected ← select ps c.body
    match h : inputs selected.events with
    | [] =>
      guard selected.events.isEmpty
      let rest ← walk e selected.left cs
      return ⟨rest.groups,rest.perm.trans (by simpa [h] using selected.perm),rest.symbols⟩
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
          let stop := finish addr g.parts ds.padding
          guard (stop < 2^47)
          let next := {e with dot := stop, symbols := ds.symbols, sections := (c.name,{sec with size := stop-addr})::e.sections}
          let rest ← walk next selected.left cs
          return ⟨{g with requested := some addr,padding := ds.padding} :: rest.groups,by
            exact (rest.perm.append_left (p::tail)).trans (by rw [← h]; exact selected.perm),rest.symbols⟩
        else none
      else none

/-- The ELF header, one program header per packed run, the read-only
header mapping and the non-executable stack record. -/
def headerSize (n : Nat) := 64 + 56 * (n + 2)

def trial (ps : List Part) (cmds : List Script.Command) (n : Nat) : Option (Plan ps) := do
  let p ← walk {lld := false, headers := headerSize n} ps cmds
  let rs := runs p.groups
  guard (rs.length == n)
  let base := up (headerSize n)
  guard ((allocate (origin+base) base rs).all fun r =>
    r.sections.all fun s => s.group.requested.all (· == s.addr))
  return p

/-- SIZEOF_HEADERS can affect which neighboring outputs share a load.
Try counts in order. A run needs at least one input and one output
command. Linux also bounds the program table at 64 KiB. -/
def solve (src : String) (ps : List Part) (cmds : List Script.Command) : Option (Plan ps) :=
  if src.contains "SIZEOF_HEADERS" then
    let maxRuns := min (65536/56-2) (min ps.length cmds.length)
    (List.range' 1 maxRuns).findSome? (trial ps cmds)
  else walk {lld := false} ps cmds

/-- Object definitions are not yet available to DEFINED. -/
def supportedExpr (t : Script.Tree) := !(t.render.contains "DEFINED")

def supportedAction : Script.Action → Bool
  | .assign _ t | .check t | .bytes _ t => supportedExpr t
  | .select .. => true

def plan (src : String) (ps : List Part) : Option (Plan ps) := do
  -- The frame audit needs individual .eh_frame headers in input order.
  guard (!ps.any fun p => p.block.unwind || (LinkArrays.family p.name).isSome)
  let cs ← Script.script src
  guard (ScriptWords.valid cs (ps.map input) && cs.all fun c =>
    c.assignment.all supportedExpr && c.address.all supportedExpr &&
    c.body.all supportedAction)
  let cmds := Script.expand false (ScriptWords.commands cs) (ps.map input)
  solve src ps cmds

def initial (src : String) (size : Nat) : Script.Env :=
  {lld := false, headers := if src.contains "SIZEOF_HEADERS" then size else 0}

/-- An external producer can have a different program header count. -/
def replay (src : String) (ps : List Part) (size : Nat) : Option (Plan ps) := do
  let cs ← Script.script src
  walk (initial src size) ps (Script.expand false (ScriptWords.commands cs) (ps.map input))

end ScriptLayout

def proposed (j : Job) : Option (Plan j.parts) :=
  match j.options.script with
  | none => some ⟨ordinary j.parts,ordinary_perm _,[]⟩
  | some src => ScriptLayout.plan src j.parts

/-- Total for the layout API. An invalid script fails input preparation. -/
def design (j : Job) : Plan j.parts :=
  match proposed j with
  | some p => p
  | none => ⟨ordinary j.parts,ordinary_perm _,[]⟩

end LinkReference.Packing
