import TablesStage
import SystemLinkMeaning

/-! The dynamic tables that a whole link needs. `wanted` reads them off a file at its places, so that the statement of the stage can be
tested on finished files, and its theorem used for `Meaning.Means`. -/
namespace SystemLink.Meaning.Case
open Std SystemLink.Stages
variable (c : Case)

/-- The address of a symbol of this file, seen by other files. An indirect function has that of its PLT entry, if there is one for it. -/
def home? (k : Key) : Option Nat := match c.place k with
  | .inside g n off =>
    let d := c.link.source.files[g]!.sections[n]!
    if mergeable d then
      let first := entryStart d off
      ((c.places.spot[((g,n),first)]?).or (c.home (g,n) first)).map (·+(off-first))
    else c.home (g,n) off
  | .absolute n => some n
  | .layout _ => c.places.edge[c.label k]?
  | _ => none

/-- The name, binding, kind and size of the chosen definition. The linker's own names have only a name. -/
def shown (k : Key) : String × Nat × Nat × Nat := match c.link.definition k with
  | some (_,y) => ((splitVersion y.name).1,y.binding,y.kind,y.size)
  | none => (c.label k,1,0,0)

/-- The place of a thread-local variable counts from the start of its block. -/
def threadLocal (k : Key) : Bool := match c.place k with
  | .inside g n _ => c.link.source.files[g]!.sections[n]!.tls
  | _ => false

/-- The value of an exported symbol. `entered` is for an indirect function whose PLT entry stands for it. -/
def worth (k : Key) (entered : Bool) : Option Nat :=
  if entered then match c.place k with
    | .inside g n off => c.places.spot[((g,n),off)]?
    | _ => none
  else if c.threadLocal k then (c.home? k).bind fun a => c.view.template.bind fun t => if t.1 ≤ a then some (a-t.1) else none
  else c.home? k

/-- What the file has to say about a name that it exports. -/
def offer (k : Key) (entered : Bool) : Option Offer := (c.worth k entered).map fun value =>
  let (name,binding,kind,size) := c.shown k
  { name := letters name, tag := (ownVersion c.plan k).map fun t => (letters t.1,t.2), binding, visibility := c.plan.visibility k % 4
    kind := if entered then 2 else kind, size, loose := c.indirect k, value
    moves := c.view.kind != 2 && !(c.place k matches .absolute _), fixed := c.view.kind != 2 && (c.place k matches .absolute _) }

/-- The exported names with their symbols. -/
def offered : List (Offer × Nat) := (exportable c.options c.link).filterMap fun k => do
  let row ← c.places.row[k]?
  let (info,_,_) ← c.view.attributes c.bytes row
  return (← c.offer k (c.indirect k && info%16 == 2),row)

/-- A library gives this name only to those that ask for the version. -/
def reserved (s : View.Symbol) : Bool := c.link.source.libraries.any fun l => l.symbols.any fun y =>
  y.hidden && y.defined && letters y.name == s.name && s.version == y.version.map fun v => (letters l.soname,letters v)

/-- The symbols of the variables that the loader copies, and the other names of these. -/
def moved : List (Copied × Nat) :=
  let sites := (c.view.entries.filter fun e => c.view.machine.request e.code == some .copy).map (·.site)
  let mine := HashSet.ofList (c.offered.map (·.2))
  (List.range c.places.count).filterMap fun row => do
    let s ← c.view.symbol c.bytes row
    guard (s.defined && !mine.contains row && sites.contains s.value && c.alias row s)
    let (info,_,size) ← c.view.attributes c.bytes row
    return ({name := s.name, version := s.version, hidden := c.reserved s, kind := info%16, size, value := s.value},row)

/-- The names that the relocations of the file ask for. -/
def requested : List (Asked × Nat) :=
  let defined := HashSet.ofList (c.offered.map (·.2) ++ c.moved.map (·.2))
  let rows := (c.view.entries.map (·.row)).eraseDups.filter fun i => i != 0 && !defined.contains i
  let index := c.link.source.index
  rows.filterMap fun row => do
    let s ← c.view.symbol c.bytes row
    let name := ofLetters s.name
    -- An object can ask with the version or without.
    let keys := (name :: s.version.toList.map fun (_,v) => name ++ "@" ++ ofLetters v).filterMap (index[·]?)
    let firm := keys.any fun k => c.link.source.globals[k]!.firm
    let value ← if s.value == 0 then some 0 else if keys.any fun k => c.calls s.value k true then some s.value else none
    return ({name := s.name, version := s.version, optional := !firm, value, hidden := c.reserved s},row)

/-- The names of global symbols in sections that no loader maps. -/
def unmapped : List (List Nat) := c.link.source.files.toList.flatMap fun f => f.symbols.toList.filterMap fun y =>
  if y.binding == 0 then none else match y.location with
    | .inside j => if f.sections[j]!.flags &&& 2 == 0 then some (letters y.name) else none
    | _ => none

/-- What the loader finds of the work of other stages. -/
def settings : List (Nat × Nat) := c.view.tags.filter fun t => SystemLink.Stages.foreign.contains t.1

/-- So many relocations at the start of the table only add the load address. -/
def leading : Nat := match c.view.tags.lookup 7, c.view.tags.lookup 8 with
  | some a, some size => ((List.range (size/24)).takeWhile fun i => c.number (a+24*i+8) 8 == some 8).length
  | _, _ => 0

/-- The versions that the file defines: those of the script and, in a program, those of its symbols. -/
def defines : List (List Nat) :=
  let used := ((exportable c.options c.link).filter fun k => (c.places.row[k]?).isSome).filterMap fun k => ((ownVersion c.plan k).map fun t => letters t.1).filter (· != [])
  (c.options.versions.nodes.map (·.name) ++ used).eraseDups.filter (· != [])

def wanted : Wanted × Rows :=
  let o := c.options
  let (offers,copies,requests) := (c.offered,c.moved,c.requested)
  let relr := letters "GLIBC_ABI_DT_RELR"
  ({ offers := offers.map (·.1), copies := copies.map (·.1), requests := requests.map (·.1), others := c.unmapped, versions := c.defines
     features := if (c.view.tags.lookup 36).isNone then [] else c.link.source.libraries.toList.filterMap fun l =>
       if l.versions.contains "GLIBC_ABI_DT_RELR" then some (letters l.soname,relr) else none
     needed := (c.strings 1).map (·.getD []), soname := o.soname.map letters
     paths := if o.runpaths.isEmpty then none else some (letters (":".intercalate o.runpaths),o.newTags)
     texts := o.tags.map fun (n,s) => (n,letters s)
     shared := c.shared, pie := o.kind == .pie, now := o.now, origin := o.origin
     symbolic := o.symbolic == .all && c.shared && !o.exportData && o.patterns.isEmpty
     flags1 := o.flags1, lone := o.lone, settings := c.settings, relative := c.leading },
   ⟨offers.map (·.2),copies.map (·.2),requests.map (·.2),c.places.count⟩)

end SystemLink.Meaning.Case
