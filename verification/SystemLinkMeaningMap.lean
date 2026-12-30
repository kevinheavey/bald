import SystemLinkMeaningFind

/-! The places that the linker's own map gives, for a file that the search does not understand. A map lists every section, also those
that the program does not need. -/
namespace SystemLink.Meaning
open Std Relr.Elf

/-- The address and size of each input section of a map, by file and name, in the order of the map. -/
abbrev Parts := HashMap (String × String) (List (Nat × Nat))

/-- Read lines with a file, the name of a section, an address and a size. -/
def Parts.read (text : String) : Parts :=
  ((text.splitOn "\n").foldl (init := ({} : Parts)) fun m line => match line.splitOn "\t" with
    | [file,name,a,n] => m.insert (file,name) ((a.toNat!,n.toNat!) :: m.getD (file,name) [])
    | _ => m).map fun _ l => l.reverse

/-- Give each section of one name the next part of its size. The rest of the parts stays. -/
def matched : List (Section × Nat) → List (Nat × Nat) → List (Section × Nat) × List Section × List (Nat × Nat)
  | [], parts => ([],[],parts)
  | (s,n)::rest, parts => match parts.find? (·.2 == n) with
    | some x => let (a,b,c) := matched rest (parts.erase x); ((s,x.1)::a,b,c)
    | none => let (a,b,c) := matched rest parts; (a,s::b,c)

/-- The sections of the inputs that a map has and that the program does not need. -/
def Selection.more (p : Selection) (parts : Parts) : List Section :=
  let known := p.sections
  (List.range p.link.source.files.size).flatMap fun f =>
    let file := p.link.source.files[f]!
    file.sections.toList.filterMap fun d =>
      let there := match parts[(file.path,d.name)]? with
        | some l => l.any fun (x : Nat × Nat) => x.2 == d.size && x.1 != 0
        | none => false
      if there && Live.candidate p.link.source f d.index && !Frames.named d && !known.contains (f,d.index) then some (f,d.index) else none

/-- The places by a map. References show the rest: empty sections, which a map can leave out, and names of the linker that no symbol table has. -/
def ofMap (p : Selection) (b : ByteArray) (parts : Parts) : Result Places := do
  let startup ← Compare.startup b
  let f ← File.open b startup
  let less := fun (n : Int) => (n % 2^64).toNat
  let atoms : HashMap Section Contribution := p.atoms.foldl (init := {}) fun m a => m.insert (a.file,a.data.index) a.data
  let groups : HashMap (String × String) (List (Section × Nat)) := p.atoms.foldr (init := {}) fun a m =>
    let k := (p.link.source.files[a.file]!.path,a.data.name)
    m.insert k (((a.file,a.data.index),a.data.size) :: m.getD k [])
  let bare : Case := ⟨p,{startup},f⟩
  let mut base : HashMap Section Nat := {}
  let mut lost : List Section := []
  -- LLD can take the copy of a COMDAT group from another file, since it loads the members of archives in another order.
  let mut spare : HashMap (String × Nat) (List Nat) := {}
  let mut left := parts
  for (k,l) in groups do
    let (found,missing,rest) := matched l (parts.getD k [])
    left := left.insert k rest
    lost := missing ++ lost
    for (s,a) in found do
      let d := atoms[s]!
      -- The search table leads to unwind records. Of merged constants a map has only the first place.
      if Frames.named d || Case.mergeable d && !((bare.near a d.size).any fun q => (b.extract q (q+d.size)).data == d.data.data) then continue
      base := base.insert s a
  for (k,l) in left do for (a,n) in l do spare := spare.insert (k.2,n) (a :: spare.getD (k.2,n) [])
  for s in lost do
    let d := atoms[s]!
    if Frames.named d || Case.mergeable d || d.size == 0 then continue
    if let some [a] := spare[(d.name,d.size)]? then base := base.insert s a
  for (i,at_) in Case.present ⟨p,{base, startup},f⟩ do
    for r in p.atoms[i]!.data.relocs do
      let .inside g n off := bare.place (p.link.key p.atoms[i]!.file r.symbol) | continue
      if base.contains (g,n) || !((atoms[(g,n)]?).any (·.size == 0)) then continue
      let some rule := X86.rule r.code | continue
      let some raw := bare.number (at_+r.offset) rule.width | continue
      let target : Int := match rule.value, bare.view.word b (at_+r.offset) with
        | .address, some (.moved v) => v
        | .address, _ => raw
        | .relative, _ => (at_+r.offset : Int)+Case.signed rule.width raw
        | _, _ => -1
      let a := target-r.addend-off
      -- The empty part of `.eh_frame` that marks the start of the records lies right behind the last ones before it.
      if 0 < a && (Frames.named atoms[(g,n)]! || a.toNat % atoms[(g,n)]!.align == 0) then base := base.insert (g,n) a.toNat
  -- A map has tentative definitions under the names of the files that ask for them. The symbol table tells where each of them is.
  let symbols := match Relr.Elf.Objects.readInfoAs 8 (number b 16 2) b with | .ok i => i.symbols | .error _ => #[]
  let known : HashMap (List Nat) Nat := symbols.foldl (init := {}) fun m s => if s.sect != 0 then m.insertIfNew s.name s.value else m
  if let some g := p.link.source.files.findIdx? (·.path == "<common>") then
    for y in p.link.source.files[g]!.symbols do
      if let .inside n := y.location then
        if let some a := known[letters y.name]? then if atoms.contains (g,n) then base := base.insert (g,n) a
  let count := symbolCount f.view b
  let w : Places := {base, count, startup, row := if p.options.static then {} else exportRows p f.view b count}
  let present := Case.present ⟨p,w,f⟩
  let mut used : HashSet String := .ofList (Case.arrays.flatMap fun (n,_,_) => [s!"__{n}_start",s!"__{n}_end"])
  for (i,_) in present do
    for r in p.atoms[i]!.data.relocs do
      let k := p.link.key p.atoms[i]!.file r.symbol
      if p.link.place k matches .layout _ then used := used.insert (p.link.name k)
  for k in exportable p.options p.link do
    if p.link.place k matches .layout _ then used := used.insert (p.link.name k)
  let edges := p.link.source.globals.toList.filterMap fun g => match g.owner with
    | .layout _ => if used.contains g.name then (known[letters g.name]?).map (g.name,·) else none
    | _ => none
  let mut w := {w with edge := .ofList edges}
  for (i,at_) in present do
    let file := p.atoms[i]!.file
    let d := bare.data i
    for r in d.relocs do
      let k := p.link.key file r.symbol
      if !(p.link.place k matches .layout _) || w.edge.contains (p.link.name k) || Case.threadCode r.code then continue
      let some rule := X86.rule r.code | continue
      let some raw := bare.number (at_+r.offset) rule.width | continue
      let target := less ((at_+r.offset : Nat)+Case.signed rule.width raw-r.addend)
      let words := fun (a : Nat) => match bare.view.word b a with | some (.moved n) | some (.fixed n) => [n] | _ => []
      let trials := [target] ++ words target ++ (words (at_+r.offset)).map (fun (n : Nat) => less ((n : Int)-r.addend)) ++ [less (raw-r.addend),0]
      if let some a := trials.find? fun a => (Case.field ⟨p,{w with edge := w.edge.insert (p.link.name k) a},f⟩ at_ file d r rule).isSome then
        w := {w with edge := w.edge.insert (p.link.name k) a}
  w := w.paired
  return {w with spot := spots ⟨p,w,f⟩}

end SystemLink.Meaning
