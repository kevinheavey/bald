import SystemLinkMeaningLimits
import SystemLinkMeaningScriptFind
import SystemLink

/-! Our own link at its places. A link that has this check at its end can only make files that mean what the command
says. -/
namespace SystemLink.Meaning
open Std Relr.Elf
open CoreLink (bind_ok)

/-- The program behind a plan of our own link, without the layout. -/
def Selection.ofPlan (p : Plan) (named : List Nat) : Selection := ⟨p.options,p.link,p.atoms,.ofList named,[]⟩

/-- The dynamic symbol of each exported name, by its name and version. -/
def exportRows (p : Selection) (v : View) (b : ByteArray) (count : Nat) : HashMap Key Nat :=
  let rows : HashMap (List Nat) (List (Nat × View.Symbol)) := (List.range count).foldl (init := {}) fun m i =>
    match v.symbol b i with
    | some s => m.insert s.name ((i,s)::m.getD s.name [])
    | none => m
  let own := (exportable p.options p.link).foldl (init := ({} : HashMap Key Nat)) fun m k =>
    let name := match p.link.definition k with
      | some (_,y) => (splitVersion y.name).1
      | none => p.link.name k
    let tag := (ownVersion p.plan k).filter fun (t : String × Bool) => !(t.1.isEmpty && v.tags.lookup 0x6ffffff0 == none)
    match (rows.getD (letters name) []).find? fun (_,s) => s.defined && s.tag == tag.map fun (t : String × Bool) => (letters t.1,t.2) with
    | some (i,_) => m.insert k i
    | none => m
  -- The other names with an address are functions and variables of libraries.
  (List.range p.link.source.globals.size).foldl (init := own) fun m k =>
    match p.link.place k with
    | .shared l i =>
      let lib := p.link.source.libraries[l]!
      let version := lib.symbols[i]!.version.map fun w => (letters lib.soname,letters w)
      match (rows.getD (letters (splitVersion (p.link.name k)).1) []).find? fun (_,s) => s.version == version && s.value != 0 with
      | some (i,_) => m.insert k i
      | none => m
    | _ => m

/-- The places in our own link. -/
def ofLayout (x : Image) (p : Selection) (v : View) (b : ByteArray) : Places :=
  let count := x.tables.rows.size
  let names := x.plan.link.source.globals.toList.filterMap fun g => match g.owner with
    | .layout _ => some (g.name,x.boundary g.name)
    | _ => none
  { -- We merge nothing, so only indirect functions have another address.
    spot := (List.range x.plan.link.source.files.size).foldl (init := {}) fun m f =>
      (List.range x.plan.link.source.files[f]!.symbols.size).foldl (init := m) fun m j =>
        let k := x.plan.link.key f j
        match x.resolverAt[k]?, x.plan.place k with
        | some _, .inside g n off => m.insert ((g,n),off) (x.symbol k)
        | _, _ => m
    base := (List.range x.plan.atoms.size).foldl (init := {}) fun m i =>
      let a := x.plan.atoms[i]!
      -- Code only refers to an empty part of `.eh_frame`, to mark where the records start.
      if Frames.named a.data && a.data.size != 0 then m else m.insert (a.file,a.data.index) x.layout.atoms[i]!
    edge := .ofList names, row := if x.plan.options.static then {} else exportRows p v b count
    count := if x.plan.options.static then 0 else count, startup := x.startup }

/-- A file can use the start of the list of resolvers without its end, or the other way around. Without a list, or with an empty one, both are the same place. -/
def Places.paired (w : Places) : Places :=
  if !w.startup.all fun (a,b) => a == b then w else
    match w.edge["__rela_iplt_start"]?, w.edge["__rela_iplt_end"]? with
    | some a, none => {w with edge := w.edge.insert "__rela_iplt_end" a}
    | none, some a => {w with edge := w.edge.insert "__rela_iplt_start" a}
    | _, _ => w

/-- The commands that the statement is about. -/
def Covers (o : Options) : Bool := o.machine == .x86 && o.script.isNone

/-- Check the unfinished image from either writer at the places of this plan. -/
def checked (x : Image) (named : List Nat) (b : ByteArray) : Result ByteArray := do
  if Covers x.plan.options then
    let p := Selection.ofPlan x.plan named
    let bad ← faults p (ofLayout x p (← View.read b x.machine x.startup) b).paired b
    require bad.isEmpty s!"internal error: the output does not mean what the command says: {", ".intercalate bad}"
  return b

/-- Write our own link. If the statement is about it, the file has to meet it. -/
def emit (x : Image) (named : List Nat) : Result ByteArray := do
  checked x named (← x.emit)

theorem emit_means {x : Image} {named : List Nat} {b : ByteArray} (covered : Covers x.plan.options = true) (ok : emit x named = .ok b) :
    x.emit = .ok b ∧ Tells (Selection.ofPlan x.plan named) b := by
  unfold emit checked at ok
  simp only [covered,ite_true] at ok
  obtain ⟨c,made,ok⟩ := bind_ok.mp ok
  obtain ⟨v,_,ok⟩ := bind_ok.mp ok
  obtain ⟨bad,found,ok⟩ := bind_ok.mp ok
  obtain ⟨_,none_,ok⟩ := bind_ok.mp ok
  cases ok
  refine ⟨made,tells_of_faults (found.trans ?_)⟩
  unfold require at none_
  split at none_
  · rename_i empty; rw [List.isEmpty_iff.mp empty]
  · cases none_

/-- Whether our own file is a run of the script of the command. -/
def ran (x : Image) (named : List Nat) (b : ByteArray) : Result Bool := do
  let some src := x.plan.options.script | return false
  let p := Selection.ofPlan x.plan named
  let w := ofLayout x p (← View.read b x.machine x.startup) b
  let .ok run := Case.courseOf ⟨p,w,← File.open b w.startup⟩ src b | return false
  return x.machine == .x86 && Supported src && (← failuresOf p src w run b).isEmpty

theorem ran_follows {x : Image} {named : List Nat} {b : ByteArray} {src : Scripted.Source} (script : x.plan.options.script = some src) (ok : ran x named b = .ok true) :
    Follows (Selection.ofPlan x.plan named) src b := by
  unfold ran at ok
  rw [script] at ok
  dsimp only at ok
  obtain ⟨v,_,ok⟩ := bind_ok.mp ok
  obtain ⟨f,_,ok⟩ := bind_ok.mp ok
  split at ok
  · rename_i run _
    obtain ⟨bad,found,ok⟩ := bind_ok.mp ok
    simp only [pure,Except.pure,Except.ok.injEq,Bool.and_eq_true] at ok
    exact follows_of_failures (found.trans (by rw [List.isEmpty_iff.mp ok.2]))
  · cases ok

theorem emit_same {x : Image} {named : List Nat} {b : ByteArray} (ok : emit x named = .ok b) : x.emit = .ok b := by
  unfold emit checked at ok
  obtain ⟨c,made,ok⟩ := bind_ok.mp ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok; exact made
  · cases ok; exact made

end SystemLink.Meaning
