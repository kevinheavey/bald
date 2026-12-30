import LinkDefinitionIndex
import LinkStaticLabels
import LinkLocalAudit
import LinkEmptyLocal
import LinkStartupAudit
import LinkArrayAudit
import LinkOrderAudit

namespace LinkObjects
open LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects Relr.Mapping

/-- For label lookup, the order of selected objects determines both
the winning definitions and their visibility. Close the search once
before walking the symbol rows. Physical file slots are unchanged. -/
def Job.forLabels (j : Job) : Job :=
  let input := { j.source.input with regular := select j.source.input, archive := [] }
  { j with source := { j.source with input } }

theorem Job.forLabels_exact (j : Job) :
    select j.forLabels.source.input = select j.source.input ∧
    lookup j.forLabels.source.input = lookup j.source.input ∧
    j.forLabels.other = j.other := ⟨rfl,rfl,rfl⟩

def labelMatchesBy (find : Resolve) (p : Part) (sym : Symbol) : Bool :=
  if sym.binding == 0 then true else
  -- Two weak definitions can share a spelling and an input section.
  -- Only publish a row describing the value selected for relocations.
  (find (key sym.name)).any fun d =>
    d.sectionId == p.block.id && d.value == sym.value && d.size == sym.size &&
    d.binding == sym.binding && d.kind == sym.kind

def labelMatches (j : Job) := labelMatchesBy (lookup j.source.input)

/-- GNU ld can retain internal and hidden globals. LLD can
localize them. The GNU script can also localize names through PROVIDE_HIDDEN. -/
private def localized (other : Nat) (s : Symbol) :=
  (other%4 == 1 || other%4 == 2) && s.binding == 0 && s.other == other

private def scriptLocal (j : Job) (other : Nat) (s : Symbol) :=
  s.binding == 0 && s.other == 0 && ((other == 2 && j.options.hidden.contains s.name) ||
    -- The default GNU script also applies PROVIDE_HIDDEN to an
    -- existing definition of either IPLT boundary.
    (j.options.script.isNone && LinkReserved.iplt s.name))

/-- A linker may clear a local input's visibility. Preserve the upper
bits, including the ELFv2 local-entry offset, in either case. -/
private def localTag (sym found : Symbol) :=
  sym.binding == 0 && found.binding == 0 &&
    (found.other == sym.other / 4 * 4 || found.other == sym.other)

private def temporary (p : Part) (s : Symbol) :=
  -- GCC uses untyped labels. Clang can describe the same string
  -- with a sized local STT_OBJECT when compiling RIP-relative uses.
  let label := s.info == 0 && s.size == 0
  let string := p.flags &&& 32 != 0 && s.info == 1 && s.size > 0 && s.value+s.size ≤ p.size
  p.flags &&& 16 != 0 && s.other == 0 && (label || string) &&
    (LinkReserved.ascii ".L").isPrefixOf s.name

private def localRow (address : Nat) (s : Symbol) :=
  ((address,s.info,s.size,s.other/4),s.other%4)

/-- Check the full multiset even if some tags were cleared. Every retained
tag needs a matching input at that address, with the same type and size. -/
private def localRows (expected actual : List ((Nat × Nat × Nat × Nat) × Nat)) :=
  (expected.map Prod.fst).isPerm (actual.map Prod.fst) && actual.all fun row =>
    row.2 == 0 || actual.count row ≤ expected.count row

/-- Local constant labels may coincide after merging. Check all their
rows at once so that one surviving row cannot stand in for two.
GNU ld and Bald can discard a temporary name altogether. Its address
must still be recovered from other labels or incoming references. -/
private def mergeLabels (j : Job) (out : FileInfo) (l : Layout) : ResultOf Unit := do
  let names := (j.parts.flatMap fun p =>
    if p.flags &&& 16 == 0 then []
    else p.labels.filterMap fun s => if s.binding == 0 then some s.name else none).eraseDups
  for name in names do
    let rows := out.symbols.toList.filter fun s => s.name == name
    let expected := j.parts.flatMap fun p => p.labels.filterMap fun s =>
      if s.binding != 0 || s.name != name || (rows.isEmpty && temporary p s) then none
      else some (localRow ((atId l p.block.id).address+s.value) s)
    let actual := rows.filterMap fun s =>
      if s.binding == 0 && s.sect > 0 && s.sect < out.sections.size then
        some (localRow s.value s)
      else none
    need (localRows expected actual) "missing or misplaced mergeable local symbol"

private structure NamedRows where
  find : List Nat → List Symbol

private def byName (out : FileInfo) : NamedRows :=
  ⟨fun name => out.symbols.toList.filter (fun s => s.name == name)⟩

private def indexedRows (out : FileInfo) : NamedRows :=
  let rows := LinkBuckets.build (fun s => key s.name) out.symbols.toList
  ⟨fun name => (LinkBuckets.get rows (key name)).filter (fun s => s.name == name)⟩

/-- Keep every occurrence in file order. A bucket hit alone never matches a symbol. -/
@[csimp] theorem byName_exact : byName = indexedRows := by
  funext out
  unfold byName indexedRows
  congr 1
  funext name
  rw [LinkBuckets.exact_rows,List.filter_filter]
  apply List.filter_congr
  intro s _
  by_cases same : s.name = name <;> simp [same]

private def labelBaseWith (j : Job) (find : Resolve) (rows : NamedRows)
    (p : Part) (out : FileInfo) (hint : Option Nat) :
    ResultOf (Option Nat) := do
  let mut addr := hint
  -- Local names may repeat in other files. Recover the base from
  -- unambiguous labels first, then check the remaining rows.
  let mut deferred : List (Symbol × List Symbol) := []
  for sym in p.labels do
    if !labelMatchesBy find p sym then continue
    -- Only ELFv2 permits nonzero local-entry bits on these labels.
    let other := j.other sym.name sym.info + sym.other/32*32
    let matchesName := (rows.find sym.name).filter (fun s =>
      ((s.binding == 0) == (sym.binding == 0) || localized other s ||
        scriptLocal j other s) && s.sect > 0 && s.sect < out.sections.size)
    if matchesName.isEmpty && temporary p sym then continue
    -- An output may have two versions with the same bare spelling.
    -- The collective check below accounts for every such output row.
    if sym.binding != 0 && matchesName.length > 1 && matchesName.all (·.name != sym.name) then
      continue
    if sym.binding == 0 && matchesName.length > 1 then
      if p.flags &&& 16 != 0 then continue  -- checked together by mergeLabels
      deferred := (sym,matchesName) :: deferred
      continue
    let [found] := matchesName
      | throw s!"ambiguous or missing {String.ofList (sym.name.map Char.ofNat)}"
    if sym.sect == inputCommon then
      need (found.kind == 1 || found.kind == 5) "COMMON symbol type mismatch"
    need (sym.binding != 10 || found.kind == 1) "GNU unique symbol type mismatch"
    need (found.other == other || localTag sym found || scriptLocal j other found)
      "symbol visibility mismatch"
    need ((found.binding == sym.binding || localized other found || scriptLocal j other found) && found.value ≥ sym.value &&
      found.size == sym.size) "binding, size or address mismatch"
    let a := found.value - sym.value
    need (addr.isNone || addr == some a) "inconsistent input placement"
    addr := some a
  let some a := addr | return none
  for (sym,choices) in deferred do
    need ((choices.filter fun s =>
      localTag sym s && s.value == a + sym.value && s.size == sym.size).length == 1)
      "ambiguous or misplaced local symbol"
  return some a

def labelBase (j : Job) (p : Part) (out : FileInfo) (hint : Option Nat) :=
  labelBaseWith j (lookup j.source.input) ⟨fun n =>
    out.symbols.toList.filter (fun s => s.name == n)⟩ p out hint

def baseOf (j : Job) (p : Part) (out : FileInfo) : ResultOf Nat := do
  let some a ← labelBase j p out none | throw "no unambiguous section label"
  return a

/-- The reference preserves separate frame contributions. Use the
corresponding output header as a hint for this usually anonymous section.
The subsequent load and byte checks still have to validate the address. -/
private def frameBase (b : ByteArray) (out : FileInfo) (index : Nat) : ResultOf Nat := do
  let some names := out.sections[sectionNames b]? | throw "missing section names"
  need (names.kind == 3 && names.start + names.size ≤ b.size) "invalid section names"
  let mut i := 0
  for sec in out.sections do
    if sec.kind != 1 || sec.flags != 2 || sec.size == 0 then continue
    let atHeader := number b 40 8 + sec.index*64
    if isUnwind (← nameAt b names (number b atHeader 4)) then
      if i == index then return number b (atHeader+16) 8
      i := i+1
  throw "missing unwind contribution"

/-- An incoming relocation can locate a section without a named label,
or disambiguate repeated locals. Check every deferred label at the
recovered address. -/
private def locateParts (j sections : Job) (b : ByteArray) (hints : Hints.Addresses)
    (follow : List Segment → Nat → Hints.Addresses → Hints.Addresses)
    (out : FileInfo) (ps : List Segment) : ResultOf (Part → ResultOf Nat) := do
  let labels := j.forLabels
  let find := winners labels.source.input
  let names := byName out
  let rows := if number b 18 2 == 62 then
      NamedRows.mk (LinkReference.StaticVersion.candidates find.find names.find)
    else names
  let locate := fun (p : Part) (hint : Option Nat) => do
    match EmptyLocal.base b out ps j.parts rows.find (labelMatchesBy find.find) p with
    | none => labelBaseWith labels find.find rows p out hint
    | some a =>
      need (hint.isNone || hint == some a) "inconsistent empty input placement"
      return some a
  let mut seeds := []
  let mut complete := true
  let mut frame := 0
  let marked := (← StartupAudit.hints sections b out ps) ++ (← ArrayAudit.hints j b out ps hints)
  for p in j.parts do
    let hint ← if p.block.unwind then some <$> frameBase b out frame
      else pure (marked.lookup p.block.id)
    if p.block.unwind then frame := frame+1
    match ← locate p hint with
    | some addr => seeds := (p.block.id,addr) :: seeds
    | none => complete := false
  let ordered := j.parts.any LinkReference.Packing.isOrderedPart
  if complete && !ordered then return fun p => do
    let some addr := seeds.lookup p.block.id | throw "missing placement"
    return addr
  let known := follow ps j.parts.length seeds
  let marked ← OrderAudit.hints j b out ps (known ++ hints)
  let all := if ordered then follow ps j.parts.length marked else marked
  let headers := SectionAudit.index b out
  return fun p => do
    let hint := all.lookup p.block.id <|> SectionAudit.base b headers ps p <|>
      LocalAudit.base b out j.parts all p rows.find
    let some addr ← locate p hint | throw "no unambiguous section label"
    return addr

/-- Static executables and relocatables share logical section indices.
The ET_DYN reader returns the raw field. -/
def outputAbs (b : ByteArray) := if number b 16 2 == 2 then inputAbs else shnAbs

/-- Replay the association by output name and virtual address. The
candidate is free to insert unrelated section directory rows. -/
def assignmentSection (b : ByteArray) (f : FileInfo) (a : Symbol) (d : Assignment) :
    ResultOf Unit := do
  let some owner := d.owner | return ← need (a.sect == outputAbs b) "stale absolute assignment"
  if owner.region && a.sect == outputAbs b then return ()
  let some row := f.sections[a.sect]? | throw "missing script symbol section"
  let some names := f.sections[sectionNames b]? | throw "missing section names"
  need (names.kind == 3 && names.start + names.size ≤ b.size) "invalid section names"
  let pos := number b 40 8 + 64*a.sect
  let name ← nameAt b names (number b pos 4)
  let addr := number b (pos+16) 8
  -- GNU ld can retain a no-op dot assignment as an unallocated,
  -- zero-size PROGBITS row. Only that exact name and base qualify.
  let retained := row.size == 0 && (row.kind == 1 || row.kind == 8) &&
    owner.empty == some (name,addr)
  let allocated := row.flags &&& 2 != 0 && name == owner.name && addr == owner.addr
  need (a.sect != 0 && (allocated || retained)) "wrong script symbol section"

def placeParts (j : Job) (b : ByteArray)
    (resolve : FileInfo → List Segment → ResultOf (Part → ResultOf Nat))
    (provided : List (List Nat) := []) (machine : Nat := 62) (pie := false) : ResultOf Layout := do
  let f ← readInfoFor 8 (if pie then 3 else 2) machine b
  need (!f.symbols.any (fun s => s.binding == 10) || number b 7 1 == 3) "GNU unique symbol without GNU OS ABI"
  let start := number b 32 8
  let n := number b 56 2
  need (start ≥ 64 && number b 54 2 == 56 && n > 0 && start + n*56 ≤ b.size) "PHDR extent"
  let ps := (List.range n).map (fun i => header b 8 (start + i*56))
  need (layoutOk ps b.size && ps.all (fun seg => (pie || seg.kind != 2) && seg.kind != 3))
    "expected static PT_LOAD layout"
  let mut layout := j.absoluteBases
  for defn in j.options.definitions do
    let other := j.visibility defn.name.bytes
    -- External linkers can associate a load boundary with a section.
    -- Only synthesized names admit this alternative to SHN_ABS.
    if provided.contains defn.name.bytes then
      let header := defn.name.bytes == "__ehdr_start".toList.map Char.toNat
      let localizedHeader := header || defn.name.bytes == "__executable_start".toList.map Char.toNat
      let privateName := j.options.privateMarker defn.name.bytes
      let matchesBoundary := f.symbols.toList.filter fun s => s.name == defn.name.bytes &&
        (s.binding != 0 || localized other s || privateName || (localizedHeader && (header || s.other == 2)))
      let [a] := matchesBoundary | throw "missing or ambiguous linker-defined symbol"
      need (a.kind == 0 && a.binding ≤ 1 &&
        (a.other == other || (privateName && a.binding == 0 && a.other == 0) ||
          (localizedHeader && a.binding == 0 && a.other == 2 && other == 0)) &&
        (a.sect == outputAbs b || (a.sect > 0 && a.sect < f.sections.size)) &&
        a.value == defn.value && a.size == 0) "stale linker-defined symbol"
      continue
    -- GNU localizes HIDDEN script names and clears st_other.
    -- LLD keeps STV_HIDDEN. Never allow a default-visible global.
    let [a] := f.symbols.toList.filter (fun s =>
      s.name == defn.name.bytes && (s.binding != 0 || localized other s || scriptLocal j other s))
      | throw "missing absolute assignment"
    need (a.other == other || scriptLocal j other a) "assignment visibility mismatch"
    assignmentSection b f a defn
    need ((a.binding == 1 || localized other a || scriptLocal j other a) && a.kind == 0 &&
      a.value == defn.value && a.size == 0) "stale absolute assignment"
  for a in j.absolute do
    let sym := a.symbol
    if sym.name.isEmpty then continue
    let other := j.other sym.name sym.info
    let choices := f.symbols.toList.filter (fun s =>
      s.name == sym.name && s.sect == outputAbs b && (s.binding == sym.binding || localized other s ||
        scriptLocal j other s))
    if sym.binding == 0 then
      -- GNU ld may discard local absolute labels with a file's last section.
      if j.source.gc && choices.isEmpty then continue
      let expected := j.absolute.filterMap fun x =>
        let s := x.symbol
        if s.binding == 0 && s.name == sym.name then some (localRow s.value s) else none
      need (localRows expected (choices.map fun s => localRow s.value s))
        "stale local absolute definition or visibility mismatch"
    else
      need (choices.all fun s => s.other == other || scriptLocal j other s) "absolute visibility mismatch"
      need (choices.length == 1 && choices.any (fun s => s.value == sym.value && s.size == sym.size))
        "stale absolute definition"
  let locate ← resolve f ps
  for p in j.parts do
    let a ← locate p
    if p.size == 0 then
      need (a < 2^47 && a % max 1 p.alignment == 0) "invalid empty section address"
      layout := Base.mk p.block.id a 0 :: layout
      continue
    let some idx := ps.findIdx? (resident a) | throw "missing load segment"
    let some seg := ps[idx]? | throw "missing load segment"
    let off ← if p.zeroFill then do
        need (seg.vaddr + seg.filesz ≤ a && a + p.size ≤ seg.vaddr + seg.memsz)
          "unmapped zero-fill contribution"
        pure (seg.offset + seg.filesz)
      else do
        let some off := mapRange ps b.size a p.size | throw "unmapped contribution"
        pure off
    let flags := number b (start + idx*56 + 4) 4
    need (flags &&& 4 == 4 && ((flags &&& 1 == 1) == (p.flags &&& 4 == 4) || (j.options.sharedCode && p.flags &&& 5 == 0)) &&
      (flags &&& 2 == 2) == (p.flags &&& 1 == 1)) "load permissions"
    layout := Base.mk p.block.id a off :: layout
  mergeLabels j f layout
  if number b 18 2 == 62 && LinkReference.StaticVersion.present j then
    let find := (winners j.source.input).find
    LinkReference.StaticVersion.checkRows j layout f (byName f).find (labelMatchesBy find)
  need (number b 24 8 == target layout j.start) "wrong entry point"
  return layout

def placementsWith (locate : Job → Part → FileInfo → ResultOf Nat) (j : Job) (b : ByteArray) :=
  placeParts j b fun f _ => pure fun p => locate j p f

/-- Keep the same symbol, note, array and link-order checks when a backend
follows indirect edges. For a static PIE the caller must also check
the dynamic directory and relative actions. -/
def placementsFollowing (j : Job) (provided : List (List Nat)) (b : ByteArray) (pie : Bool)
    (follow : List Segment → Nat → Hints.Addresses → Hints.Addresses)
    (hints : Hints.Addresses := []) :=
  placeParts j b (locateParts j j b hints follow) provided 62 pie

/-- The script and startup layout use the complete section list.
The runtime can check TLS and frame contributions separately. -/
def placementsFor (j sections : Job) (b : ByteArray) (names : List (List Nat))
    (hints : Hints.Addresses) :=
  placeParts j b (locateParts j sections b hints (Hints.propagate j b)) names

def placementsProvided (j : Job) (b : ByteArray) (names : List (List Nat))
    (hints : Hints.Addresses := []) :=
  placementsFor j j b names hints

def placements (j : Job) (b : ByteArray) := placementsProvided j b []

/-- No expected addresses or fields are supplied by the test driver. -/
def audit (j : Job) (c : Cache) (b : ByteArray) : ResultOf Output := do
  let l ← placements j b
  let fs := plan j.source l (cached j.source.input c)
  let img : Image := ⟨b.size, fs, bytes b⟩
  if valid j.source.input && covered j.source l && decide (Valid img) then return ⟨l,img⟩
  else throw "observed bytes do not implement current source"

theorem audited {j : Job} {c : Cache} {b : ByteArray} {o : Output}
    (h : audit j c b = .ok o) :
    placements j b = .ok o.layout ∧ o.image.bytes = bytes b ∧
      o.image.size = b.size ∧ Correct j.source o := by
  unfold audit at h
  cases pl : placements j b with
  | error e => simp [pl, Except.bind, Bind.bind] at h
  | ok l =>
    simp only [pl, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i ok
      have a := (Bool.and_eq_true _ _).mp ok
      have pre := (Bool.and_eq_true _ _).mp a.1
      injection h with eq
      subst o
      exact ⟨rfl,rfl,rfl,(valid_exact _).mp pre.1,pre.2,of_decide_eq_true a.2,cache_independent _ _ _⟩
    · contradiction

/-- Derive an independently generated full image from the production
result's placement. No assumption about a separately audited reference. -/
theorem direct {j : Job} {c : Cache} {b : ByteArray} {o : Output}
    (h : audit j c b = .ok o) :
    ∃ ref, rebuild j.source o.layout b.size = some ref ∧
      observations o = observations ref ∧
      ∀ f ∈ o.image.fields, Relr.Store.read (bytes b) f.file f.width =
        Relr.Store.read ref.image.bytes f.file f.width := by
  obtain ⟨_,file,sz,cert⟩ := audited h
  have allowed := cert.valid.1
  rw [cert.fields,sz] at allowed
  have existsRef : (rebuild j.source o.layout b.size).isSome := by
    simp [rebuild, LinkLayout.fresh, publish, allowed, guard, cert.placed]
  obtain ⟨ref,ok⟩ := Option.isSome_iff_exists.mp existsRef
  have rc := rebuild_correct cert.resolved ok
  refine ⟨ref,ok,equivalent cert rc,?_⟩
  have same : ref.layout = o.layout := by
    simp [rebuild, LinkLayout.fresh, publish, allowed, guard, cert.placed] at ok
    rw [← ok]
  intro f mem
  have hm : f ∈ ref.image.fields := by rw [rc.fields,same,← cert.fields]; exact mem
  rw [← file,cert.valid.2 _ mem,rc.valid.2 _ hm]

end LinkObjects
