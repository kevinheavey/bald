import DynScriptPlan
import DynScriptClaims
import LinkReferenceRegions
import LinkReferenceBuckets
import LinkReferenceScriptForward
import LinkReferenceScriptArrays
import LinkReferenceScriptPool
import LinkReferenceScriptOrphans

/-! Interpret the placement subset of SECTIONS on live contributions.
A selector operates on the parts themselves. Section names and even
contents can be identical without losing an occurrence or its fixups. -/
namespace LinkReference.Packing
open LinkObjects Relr.Dynamic

namespace ScriptLayout

abbrev input := Part.scriptInput

structure Selection (ps : List Part) where
  events : List Event
  left : Pool
  perm : (inputs events ++ left.parts).Perm ps

def select (ps : Pool) : List Script.Action → Option (Selection ps.parts)
  | [] => some ⟨[],ps,.refl _⟩
  | .select sel :: acts => do
    let chosen := ps.take sel
    let keep := chosen.1
    let skip := chosen.2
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
      apply (sort.append rest.perm).trans
      unfold keep skip chosen
      rw [(ps.take_eq sel).1,(ps.take_eq sel).2]
      exact List.filter_append_perm ..⟩
  | .assign n t :: acts => do
    let rest ← select ps acts
    return ⟨.assign n t :: rest.events,rest.left,rest.perm⟩
  | .check t :: acts => do
    let rest ← select ps acts
    return ⟨.check t :: rest.events,rest.left,rest.perm⟩
  | .fill t :: acts => do
    let rest ← select ps acts
    return ⟨.fill t :: rest.events,rest.left,rest.perm⟩
  | .bytes .. :: _ => none

/-- A section with no storage may still bind symbols and check
assertions. Keep its base for ADDR and for ELF section association,
without adding a phantom output or a LOAD. -/
def emptyName (name : String) := "\x01empty." ++ name

def empty (ctx : Globals) (e : Script.Env) (c : Script.Command) (es : List Event) :
    Option Script.Env := do
  -- The first selector for an orphan name claims all its occurrences.
  -- Later orphan commands cannot replace the size of that output.
  if c.orphan && es.isEmpty then return e
  let k ← Script.exponent e c
  let a ← Script.position e c (2^k) k
  let target ← Script.Load.start e c a (2^k) ctx.surveying
  let sections := (c.name,Script.Section.mk a target.lma 0 (2^k))::e.sections
  let symbols := (emptyName c.name,a,none)::e.symbols
  if es.isEmpty then return {e with sections,symbols}
  guard (e.dot ≤ a && a < 2^47)
  let body := {e with dot := a,body := some c.name,sections,symbols}
  let ds ← schedule ctx true body a es
  guard (ds.padding == [0])
  return {e with dot := a,sections,symbols := ds.symbols}

/-- Match a MEMORY attribute against the actual first claim. An earlier
selector may have consumed other inputs matching the same pattern. -/
def attributes (c : Script.Command) (g : Group) : Script.Command :=
  {c with flags := g.first.flags, nobits := g.zero}

/-- All actual input sections use the requested subsection alignment.
A lowered BYTE, SHORT or other data command stays at the current dot. -/
def Subaligned (c : Script.Command) (ps : List Part) : Prop :=
  ∀ a ∈ c.override, ∀ p ∈ ps, (Script.spelling p.scriptInput).startsWith ScriptWords.tag = false →
    p.alignment = a

instance (c ps) : Decidable (Subaligned c ps) := by unfold Subaligned; infer_instance

def walkFrom (ctx : Globals) (e : Script.Env) (ps : Pool) :
    List Script.Command → Option (Plan ps.parts)
  | [] => if h : ps.parts = [] then some ⟨[],by rw [h]; exact .refl _,e.symbols,e.sections⟩ else none
  | c::cs => do
    if let some t := c.assignment then
      return ← walkFrom ctx (← ctx.top e c.name t) ps cs
    let selected ← select ps c.body
    match h : inputs selected.events with
    | [] =>
      let env ← empty ctx e c selected.events
      let rest ← walkFrom ctx env selected.left cs
      return ⟨rest.groups,rest.perm.trans (by simpa [h] using selected.perm),rest.symbols,rest.sections⟩
    | p::tail =>
      if compatible : ∀ q ∈ tail, alike p q then
        let name := c.name.toList.map Char.toNat
        guard (!name.isEmpty && name.all (fun n => 32 ≤ n && n < 256))
        if clean : 0 ∉ name then
          let exponent ← Script.exponent e c
          let g : Group := {
            first := p, rest := tail, compatible, rename := some name
            clean := by simpa using clean
            exponent }
          guard (!c.nobits || g.zero)
          guard (decide (Subaligned c g.parts))
          let addr ← Script.position e (attributes c g) g.align g.exponent
          guard ((e.dot ≤ addr || ctx.overlayMembers.contains c.name) && addr % g.align == 0 && addr < 2^47)
          let target ← Script.Load.start e (attributes c g) addr g.align ctx.surveying
          let sec : Script.Section := ⟨addr,target.lma,0,g.align⟩
          let body := {e with dot := addr, body := some c.name, sections := (c.name,sec)::e.sections}
          let ds ← schedule ctx g.zero body addr selected.events
          let stop := finish addr g.parts ds.padding
          guard (stop < 2^47)
          let mem ← ctx.spend e (attributes c g) addr stop
          let banks ← Script.Load.charge target (stop-addr) (g.zero && !e.lld) mem
          let loads ← Script.Load.store e.loads target (stop-addr) g.zero ctx.surveying
          let next := {e with dot := stop, banks, loads, symbols := ds.symbols, sections := (c.name,{sec with size := stop-addr})::e.sections}
          let rest ← walkFrom ctx next selected.left cs
          return ⟨{g with requested := some addr,padding := ds.padding,fills := ds.fills,load := target.request} :: rest.groups,by
            exact (rest.perm.append_left (p::tail)).trans (by rw [← h]; exact selected.perm),rest.symbols,rest.sections⟩
        else none
      else none

/-- Compute the order of the associated sections from the actual script
selectors before placing any records. Sorting changes neither the order
of ordinary contributions nor the first selector matching an input. -/
def orderedInputs (ps : List Part) (cs : List Script.Command) :=
  if ps.any isOrderedPart then
    let ids := (Script.distribution (Script.selectors cs) (ps.map input)).map fun x =>
      x.index + LinkIndex.stride * x.file
    let records := (ps.filter isOrderedPart).mergeSort fun a b => ownerKey ids a ≤ ownerKey ids b
    (ps.filter fun p => !isOrderedPart p) ++ records
  else ps

theorem ordered_perm (ps : List Part) (cs : List Script.Command) : (orderedInputs ps cs).Perm ps := by
  unfold orderedInputs
  split
  · exact (List.Perm.append_left _ (List.mergeSort_perm _ _)).trans
      (List.perm_append_comm.trans (List.filter_append_perm isOrderedPart ps))
  exact .refl _

def walk (ctx : Globals) (e : Script.Env) (ps : List Part) (cs : List Script.Command) : Option (Plan ps) := do
  let p ← walkFrom ctx e (.fresh (orderedInputs ps cs)) cs
  return ⟨p.groups,p.perm.trans (ordered_perm ps cs),p.symbols,p.sections⟩

def execute (ctx : Globals) (e : Script.Env) (ps : List Part) (cs : List Script.Command) :=
  Forward.resolve (fun f => walk ctx f ps cs) (fun f => walk {ctx with surveying := true} f ps cs) e cs

/-- The ELF header, one program header per packed run, the read-only
header mapping and the non-executable stack record. -/
def headerSize (n : Nat) := 64 + 56 * (n + 2)

def trial (ctx : Globals) (ps : List Part) (cmds : List Script.Command) (extra n : Nat) : Option (Plan ps) := do
  let p ← execute ctx (ctx.start (headerSize (n+extra))) ps cmds
  let rs := runs p.groups
  guard (rs.length == n)
  let base := up (headerSize (n+extra))
  guard ((allocate (origin+base) base rs).all fun r =>
    r.sections.all fun s => s.group.requested.all (· == s.addr))
  return p

/-- SIZEOF_HEADERS can affect which neighboring outputs share a load.
Try counts in order. A run needs at least one input and one output
command. Linux also bounds the program table at 64 KiB. -/
def solve (ctx : Globals) (src : String) (ps : List Part) (cmds : List Script.Command)
    (extra : Nat := 0) : Option (Plan ps) :=
  if src.contains "SIZEOF_HEADERS" then
    let maxRuns := min (65536/56-2-extra) (min ps.length cmds.length)
    (List.range' 1 maxRuns).findSome? (trial ctx ps cmds extra)
  else execute ctx (ctx.start 0) ps cmds

/-- A qualified selector cannot be replayed from anonymous object
bytes. Generated data has no source path and matches only its directive. -/
def validInputs (j : Job) (cs : List Script.Command) :=
  ScriptWords.valid cs (j.parts.map input) &&
    (!Script.qualified cs || j.parts.all fun p =>
      (Script.spelling (input p)).startsWith ScriptWords.tag ||
      p.block.object.fileSlot.all fun i => j.options.origins[i]?.join.isSome)

/-- Match before INSERT, then compute orphan anchors and address
expressions in placement order. A missing anchor leaves no commands,
so a live job cannot pass the final empty-pool check. -/
def placedCommands (j : Job) (cs : List Script.Command) : List Script.Command := Id.run do
  let xs := j.parts.map input
  let active := ScriptOrphans.extend (j.options.fileRules j.source.input cs) xs
  let original := (ScriptWords.commands active).filter (fun c => !Script.dropping c)
  let some moved := Script.Insert.order xs original j.options.inserts | return []
  return Script.expand false moved xs

/-- Script actions determine the final contribution order. Require
every ordered table to follow its owners in that order. -/
def validOrder (gs : List Group) : Bool :=
  if !gs.any (fun g => isOrderedPart g.first) then true else
    let ids := (gs.flatMap Group.parts).map (·.block.id)
    gs.all fun g =>
      let keys := g.parts.map (ownerKey ids)
      !isOrderedPart g.first || (keys.zip keys.tail).all (fun pair => pair.1 ≤ pair.2)

def validMetadata (gs : List Group) := ScriptArrays.valid gs && validOrder gs

def plan (src : String) (j : Job) (extra : Nat := 0) (headers : Nat := j.propertyCount) :
    Option (Plan j.parts) := do
  let ps := j.parts
  -- Only runtime reservations can replace the original frame inputs.
  guard (!ps.any fun p => p.block.unwind && (extra == 0 || !p.block.sites.isEmpty))
  let cs ← Script.script src
  guard (validInputs j cs)
  let cmds := placedCommands j cs
  let p ← solve (globals j cs) src ps cmds (extra + headers)
  guard (validMetadata p.groups)
  return p

def frameIndex (p : Part) := p.block.unwind && p.name == LinkReserved.ascii ".eh_frame_hdr"

/-- When placing a runtime image, count its metadata headers as well as
the packed LOADs. The number is known after input selection and GC. -/
def auxiliary (ps : List Part) : Nat :=
  (ps.any fun p => isTls p.flags).toNat + (ps.any frameIndex).toNat

def initial (ctx : Globals) (src : String) (size : Nat) : Script.Env :=
  ctx.start (if src.contains "SIZEOF_HEADERS" then size else 0)

def tableSize (b : ByteArray) :=
  Relr.Elf.number b 52 2 + Relr.Elf.number b 54 2 * Relr.Elf.number b 56 2

/-- An external producer can have a different program header count. -/
def replay (src : String) (j : Job) (size : Nat) : Option (Plan j.parts) := do
  let cs ← Script.script src
  guard (validInputs j cs)
  let ctx := globals j cs
  let p ← execute ctx (initial ctx src size) j.parts (placedCommands j cs)
  guard (validMetadata p.groups)
  return p

end ScriptLayout

def proposed (j : Job) : Option (Plan j.parts) :=
  match j.options.script with
  | none => some ⟨ordinary j.parts,ordinary_perm _,[],[]⟩
  | some src => ScriptLayout.plan src j 0 j.extraHeaders

/-- Total for the layout API. An invalid script fails input preparation. -/
def design (j : Job) : Plan j.parts :=
  match proposed j with
  | some p => p
  | none => ⟨ordinary j.parts,ordinary_perm _,[],[]⟩

end LinkReference.Packing
