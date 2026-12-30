import SystemLinkCompareScript

/-! What an old link can leave in a file besides references: names for other modules,
requests to the loader, and symbols for the start and end of a section. Nothing in
the inputs leads to a name or request that is no longer there, but programs and the loader still see them. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf

/-- A library of the command provides this name and version. -/
private def provided (x : Image) (name : List Nat) (version : Option (List Nat × List Nat)) : Bool :=
  x.plan.link.source.libraries.any fun l => l.symbols.any fun s => s.defined && letters s.name == name &&
    version.all fun (library,v) => letters l.soname == library && s.version.any (letters · == v)

/-- The same without a list of characters for each name of each library. -/
private def spelled (s text : String) (exact : Bool) : Bool := exact && s == text
private theorem spelled_eq (s : String) (name : List Nat) :
    spelled s (ofLetters name) (letters (ofLetters name) == name) = (letters s == name) := by
  rw [Bool.eq_iff_iff]
  simp only [spelled,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨h,rfl⟩; exact h
  · intro h
    have back : ofLetters name = s := by
      apply String.toList_injective
      rw [← h]
      simp only [ofLetters,letters,String.toList_ofList,List.map_map]
      exact (List.map_congr_left fun c _ => Char.ofNat_toNat c).trans (List.map_id _)
    exact ⟨by rw [back,h],back.symm⟩
private def providedDirect (x : Image) (name : List Nat) (version : Option (List Nat × List Nat)) : Bool :=
  let text := ofLetters name
  let exact := letters text == name
  x.plan.link.source.libraries.any fun l => l.symbols.any fun s => s.defined && spelled s.name text exact &&
    version.all fun (library,v) => letters l.soname == library && s.version.any (letters · == v)
@[csimp] private theorem provided_direct : @provided = @providedDirect := by
  funext x name version
  simp only [provided,providedDirect,spelled_eq]

/-- The names and versions under which a file can export the definitions. -/
def spareExport (p : Plan) (k : Key) : List Nat × Option (List Nat × Bool) :=
  let name := match p.link.definition k with
    | some (_,y) => (splitVersion y.name).1
    | none => p.link.name k
  (letters name,(ownVersion p k).map fun t => (letters t.1,t.2))

/-- Those of all that it can export. -/
def spareExports (p : Plan) : List (List Nat × Option (List Nat × Bool)) := (exportable p.options p.link).map (spareExport p)

/-- Every name that the file defines is one that the link exports. Every
name that it asks for is one of ours, optional, or there. Without the last rule an old
request could stop the program. `n` counts the dynamic symbols. -/
def names (x : Image) (v : View) (b : ByteArray) (n : Nat) : Result Unit := do
  let exports : HashSet (List Nat) := x.tables.rows.foldl (fun m r => m.insert (letters r.name)) {}
  let mine : HashSet (List Nat × Option (List Nat × Bool)) := x.tables.rowOf.toList.foldl (init := {}) fun m (k,_) =>
    let s := x.wantedSymbol k
    if s.defined then m.insert (s.name,s.tag) else m
  -- Names that the file can export although we don't.
  let free := HashSet.ofList (spareExports x.plan)
  let show_ := fun (l : List Nat) => String.ofList (l.map Char.ofNat)
  let mut asked : HashSet Nat := {}
  let mut defined : HashMap (List Nat × Option (List Nat × List Nat)) Nat := {}
  for e in v.entries do if e.row != 0 then asked := asked.insert e.row
  for i in [1:n] do
    let some s := v.symbol b i | throw "invalid dynamic symbol"
    if s.defined then
      defined := defined.insert (s.name,s.version) s.value
      -- GNU ld also exports its own symbols, which have no type, and
      -- an absolute one for each version that the file defines.
      let name := show_ s.name
      let own := name.startsWith "__start_" || name.startsWith "__stop_"
      let made := ((v.tags.lookup 6).bind fun t => v.offset b (t+24*i) 24).any fun p =>
        limits.contains name || own && bytes b (p+4) % 16 == 0 || v.own.any (·.2 == s.name) && number b (p+6) 2 == 0xfff1
      -- It also exports symbols of sections that are not in memory, such as Rust's metadata.
      -- This looks through all inputs, so only do it for a name that nothing else explains.
      let unloaded := fun (_ : Unit) => x.plan.link.source.files.any fun f => f.symbols.any fun s =>
        s.name == name && s.binding != 0 && match s.location with
          | .inside j => f.sections[j]!.flags &&& 2 == 0
          | _ => false
      -- A copied variable can have more names in the library.
      let copy := !x.plan.copies.isEmpty && exports.contains s.name && s.tag.isNone
      -- LLD can also copy a variable although our link needs only its size.
      let copied := s.tag.isNone && (v.sites[s.value]?).any fun e => e.row == i && v.machine.request e.code == some .copy &&
        x.plan.link.source.libraries.any fun l => l.symbols.any fun t => t.defined && t.kind == 1 && letters t.name == s.name && t.size == v.written b e
      require (mine.contains (s.name,s.tag) || free.contains (s.name,s.tag) || made || copied || copy || unloaded ()) s!"unexpected export `{show_ s.name}'"
      continue
    -- Without a loader, nobody looks for it.
    if x.plan.options.alone || !asked.contains i || provided x s.name s.version || exports.contains s.name && s.version.isNone then continue
    -- GNU ld can keep a request for `__tls_get_addr` that a library makes as well.
    if s.version.isNone && (x.plan.link.source.index[show_ s.name]?).any fun k => x.plan.link.source.globals[k]!.wanted then continue
    let some p := (v.tags.lookup 6).bind fun t => v.offset b (t+24*i) 24 | throw "missing symbol table"
    require (bytes b (p+4) / 16 == 2) s!"nothing provides `{show_ s.name}'"
  -- An input can also give a version to a symbol.
  let tagged : HashSet (List Nat) := x.tables.rows.foldl (fun m r => r.tag.elim m fun (t,_) => m.insert (letters t)) {}
  for (_,name) in v.own do
    require (tagged.contains name || x.plan.options.versions.nodes.any (·.name == name)) s!"unexpected version {show_ name}"
  -- The library reaches a copied variable by any of its names. GNU ld leaves out
  -- weak ones that the program does not use, such as `_environ` next to `__environ`.
  let mut storage : HashMap Nat (Option Nat) := {}
  for r in x.tables.rows do
    let .copy i := r.source | continue
    let version := r.version.map fun (l,name) => (letters x.plan.link.source.libraries[l]!.soname,letters name)
    -- LLD leaves out the versions of the other names.
    let place := (defined.get? (letters r.name,version)).or (defined.get? (letters r.name,none))
    if place.isNone && r.binding == 2 then continue
    storage := storage.insertIfNew i place
    require (place.isSome && storage[i]? == some place) s!"missing copy of `{r.name}'"
  for (_,library,version) in v.versions do
    let known := x.tables.rows.any (fun r => r.version.any fun (l,name) =>
        letters x.plan.link.source.libraries[l]!.soname == library && letters name == version) ||
      x.plan.link.source.libraries.any fun l => letters l.soname == library &&
        -- Versions such as GLIBC_ABI_DT_RELR have no symbols.
        ((show_ version).startsWith "GLIBC_ABI_" || l.symbols.any fun s => s.defined && s.version.any (letters · == version))
    require known s!"no library has version {show_ version}"

/-- Sections of these names are arrays, which the loader finds by two tags. -/
private def arrays := [("preinit",32,33),("init",25,27),("fini",26,28)]

/-- The section whose place this name says, and whether it is the start. -/
def tableStart (name : String) : Option (String × Bool) :=
  match name.dropPrefix? "__start_" with
  | some s => some (s.toString,true)
  | none => (name.dropPrefix? "__stop_").map fun s => (s.toString,false)

/-- The output section of this name. LLD joins sections by name alone, also those that our own plan keeps apart
because only some of them are writable. -/
def gathered (x : Image) (name : String) : Option OutputSection := do
  let first ← x.layout.sections[← x.layout.at_[name]?]?
  let all := x.layout.sections.toList.filter (·.name == name)
  if !x.plan.options.lazy || all.length == 1 then return first
  guard (all.all fun s => s.made.isEmpty && s.data.isEmpty)
  let order := (all.flatMap fun s => s.pieces.toList.map (·.1)).mergeSort
  let spans := CoreLink.Layout.place 0 (order.map fun i => (x.plan.atoms[i]!.data.size,x.plan.atoms[i]!.data.align))
  return {first with pieces := (order.zipWith (fun i span => (i,span.1)) spans).toArray, size := CoreLink.Layout.stop 0 spans}

/-- Compare the address of a name that the linker defines. The names around a
section also say where its input sections are. A program can walk such a
section, so all of it has to be there. In a static program that includes the arrays,
which have no tags. -/
def edge (x : Image) (v : View) (name : String) (a : Nat) (alone : Bool := false) : Result (List (Nat × Nat)) := do
  let l := x.layout
  let expect := fun ok => require ok s!"reference to `{name}' differs"
  if (scripted x name).isSome then return landmark x name a
  let within := fun (name : String) (start : Nat) => ((do
    let s ← gathered x name
    guard (s.made.isEmpty && s.data.isEmpty)
    -- Linkers join the entries of merged sections, and TLS has other addresses.
    return (s.pieces.toList.filter fun (i,_) =>
      let d := x.plan.atoms[i]!.data
      d.flags &&& 0x10 == 0 && !d.tls).map fun (i,off) => (i,start+off)) : Option (List (Nat × Nat))).getD []
  let table := fun (part : String) (start : Bool) => do
    if start then return within part a
    let size := ((gathered x part).map (·.size)).getD 0
    expect (size ≤ a)
    return within part (a-size)
  if let some (part,start) := tableStart name then return ← table part start
  for (array,start,size) in arrays do
    -- Without the array, any two equal places will do.
    if !l.has s!".{array}_array" then continue
    if alone then
      if name == s!"__{array}_array_start" then return ← table s!".{array}_array" true
      if name == s!"__{array}_array_end" then return ← table s!".{array}_array" false
      continue
    if name == s!"__{array}_array_start" then expect (v.tags.lookup start == some a)
    if name == s!"__{array}_array_end" then expect ((do return (← v.tags.lookup start)+(← v.tags.lookup size)) == some a)
  match name with
  | "_GLOBAL_OFFSET_TABLE_" => expect ((v.tags.lookup 3).all (· == a))
  | "_DYNAMIC" => expect (if alone then a == 0 else v.segments.any fun s => s.kind == 2 && s.vaddr == a)
  | "__ehdr_start" | "__executable_start" => expect (v.segments.any fun s => s.kind == 1 && s.offset == 0 && s.vaddr == a)
  | "__GNU_EH_FRAME_HDR" => expect (v.segments.any fun s => s.kind == 0x6474e550 && s.vaddr == a)
  | _ => pure ()
  return []

/-- The startup files of GCC walk these tables between symbols of their own, even if they are
empty. So if one piece is there, all are, with the distances that they have in our link. -/
def walked (x : Image) (sections : HashMap Nat Nat) : List (Nat × Nat) :=
  [".tm_clone_table",".ctors",".dtors",".jcr"].flatMap fun name =>
    let pieces := (piecesOf x name).1
    match pieces.findSome? fun (i,off) => (sections[i]?).map (·,off) with
    | some (base,off) => if off ≤ base then pieces.map fun (i,o) => (i,base-off+o) else []
    | none => []

/-- Names that only say what lies before or after them, once all sections and their addresses are known. `startup` are the bounds of the relocations that a static program applies itself. -/
def edges (x : Image) (known : HashMap String Nat) (startup : Nat × Nat) (sections : Array (Nat × Contribution)) : Result Unit := do
  let empty := (arrays.filter fun a => !x.layout.has s!".{a.1}_array").map fun a => s!"__{a.1}_array"
  let ends := (known["__rela_iplt_start"]?,known["__rela_iplt_end"]?)
  require (startup.1 == startup.2 || ends == (some startup.1,some startup.2)) "the program does not apply its relocations"
  for name in if startup.1 == startup.2 then "__rela_iplt"::empty else empty do
    if (scripted x (name++"_start")).isSome then continue
    if let (some start,some stop) := (known[name++"_start"]?,known[name++"_end"]?) then
      require (start == stop) s!"reference to `{name}_end' differs"
  let bss := fun (d : Contribution) => d.writes && d.zero && !d.tls && outputName d.name == ".bss"
  let none_ := fun (_ : Contribution) => false
  -- Linkers put large data (SHF_X86_64_LARGE) behind `.bss`.
  let data := fun (d : Contribution) => d.writes && !d.zero && !d.tls && (x.machine != .x86 || d.flags &&& 0x10000000 == 0)
  for (names,before,after) in ([
      (["_etext","etext","__etext"],Contribution.code,none_),
      (["_edata","edata"],data,bss),(["__bss_start"],data,bss),
      (["_end","end"],fun d => !(d.zero && d.tls),none_)] :
      List (List String × (Contribution → Bool) × (Contribution → Bool))) do
    for name in names do
      let some a := known[name]? | continue
      if x.layout.defined.contains name then continue
      for (base,d) in sections do
        if d.size == 0 then continue
        require ((!before d || base+d.size ≤ a) && (!after d || a ≤ base)) s!"`{name}' leaves out a section"

/-- A program can export the names of its own limits, which a library can use. They must not cut
through a variable. An incremental link can have added some behind the end. -/
def exported (v : View) (b : ByteArray) (n : Nat) (sections : Array (Nat × Contribution)) : Result Unit := do
  for s in (List.range n).filterMap (v.symbol b) do
    let some name := ["_edata","__bss_start","_end"].find? (letters · == s.name) | continue
    require (!s.defined || sections.all fun (base,d) => !d.writes || d.tls || s.value ≤ base || base+d.size ≤ s.value)
      s!"exported `{name}' cuts through a section"

end SystemLink.Compare
