import MachoLinkImageBytes

/-! The Mach header and the load commands. -/
namespace MachoLink.Image
open CoreLink

structure Command where
  /-- LC_*. -/
  code : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The `count` commands from `p`, which must end at `stop`. -/
def commands (b : ByteArray) (stop : Nat) : Nat → Nat → Result (List Command)
  | 0, p => if p = stop then .ok [] else .error s!"the load commands end at {p} and not at {stop}"
  | n+1, p => do
    let code ← field b p 4
    let size ← field b (p+4) 4
    require (8 ≤ size ∧ size % 8 = 0 ∧ p+size ≤ stop) s!"load command at {p} has size {size}"
    return ⟨code,p,size⟩ :: (← commands b stop n (p+size))

/-- A name that a command holds, found by the offset stored at `at_`. -/
private def held (b : ByteArray) (c : Command) (at_ least : Nat) : Result String := do
  let offset ← field b (c.start+at_) 4
  require (least ≤ offset) s!"load command at {c.start} has its name at {offset}"
  name b (c.start+c.size) (c.start+offset)

private def readable (n : Nat) : Bool × Bool × Bool := (bit n 0,bit n 1,bit n 2)

private def segment (b : ByteArray) (c : Command) : Result (Segment × List OutputSection) := do
  let p := c.start
  let count ← field b (p+64) 4
  require (c.size = 72+80*count) s!"segment command at {p} has size {c.size} and {count} sections"
  let (read,write,execute) := readable (← field b (p+60) 4)
  let region : Region := ⟨text b (p+8) 16,← field b (p+24) 8,← field b (p+32) 8,← field b (p+40) 8,
    ← field b (p+48) 8,read,write,execute⟩
  let sections ← (List.range count).mapM fun i => do
    let q := p+72+80*i
    let relocations ← field b (q+60) 4
    require (relocations == 0) "a linked image has section relocations"
    let align ← field b (q+52) 4
    require (align < 64) s!"section alignment 2^{align}"
    return { segment := text b (q+16) 16, name := text b q 16, address := ← field b (q+32) 8,
             size := ← field b (q+40) 8, offset := ← field b (q+48) 4, align := 2^align,
             flags := ← field b (q+64) 4, reserved1 := ← field b (q+68) 4, reserved2 := ← field b (q+72) 4 }
  return ({ region, maximum := ← field b (p+56) 4, flags := ← field b (p+68) 4 },sections)

private def dependency (b : ByteArray) (c : Command) (loading : Loading) : Result Dependency := do
  -- `dylib_use_command` marks itself here and then has flags that dyld obeys.
  require ((← field b (c.start+12) 4) ≠ 0x1a741800) "unsupported dylib_use_command"
  return ⟨← held b c 8 24,loading,← field b (c.start+16) 4,← field b (c.start+20) 4⟩

/-- Where the tables are, by the command that says so. -/
structure Sources where
  symtab : Option (Nat × Nat × Nat × Nat) := none
  /-- The eighteen numbers of LC_DYSYMTAB. -/
  dysymtab : Option (Array Nat) := none
  chains : Option Table := none
  exports : Option Table := none
  rebase : Option Table := none
  bind : Option Table := none
  weak : Option Table := none
  lazy : Option Table := none
  deriving Inhabited

structure Draft where
  view : View
  sources : Sources
  deriving Inhabited

/-- Fail if a command that may only occur once has already occurred. -/
private def fresh (old : Option α) (what : String) : Result Unit := require old.isNone s!"repeated {what}"

/-- Record a table unless it is empty. -/
private def Draft.table (d : Draft) (t : Table) : Draft × Option Table :=
  if t.size == 0 then (d,none) else ({ d with view.tables := d.view.tables.push t },some t)

private def linkedit (b : ByteArray) (c : Command) (name : String) : Result Table := do
  require (c.size = 16) s!"{name} command has size {c.size}"
  return ⟨name,← field b (c.start+8) 4,← field b (c.start+12) 4⟩

/-- The start address in LC_UNIXTHREAD. -/
private def thread (b : ByteArray) (c : Command) (arch : Arch) : Result Nat := do
  let flavor ← field b (c.start+8) 4
  let count ← field b (c.start+12) 4
  require (c.size = 16+4*count) s!"thread command has size {c.size}"
  match arch, flavor, count with
  | .x64, 4, 42 => field b (c.start+16+16*8) 8
  | .arm64, 6, 68 | .arm64e, 6, 68 => field b (c.start+16+32*8) 8
  | _, _, _ => .error s!"unknown thread state {flavor}"

private def infoTables (b : ByteArray) (c : Command) (d : Draft) : Result Draft := do
  require (c.size = 48) s!"dyld info command has size {c.size}"
  let at_ := fun (i : Nat) (name : String) => do
    return (⟨name,← field b (c.start+8+8*i) 4,← field b (c.start+12+8*i) 4⟩ : Table)
  let (d,rebase) := d.table (← at_ 0 "rebase")
  let (d,bind) := d.table (← at_ 1 "bind")
  let (d,weak) := d.table (← at_ 2 "weak bind")
  let (d,lazy) := d.table (← at_ 3 "lazy bind")
  let (d,exports) := d.table (← at_ 4 "exports")
  return { d with sources := { d.sources with rebase, bind, weak, lazy, exports } }

/-- Commands that say nothing about how the image loads: LC_SOURCE_VERSION
and LC_NOTE. -/
private def silent : List Nat := [0x2a,0x31]

private def Draft.add (b : ByteArray) (d : Draft) (c : Command) : Result Draft := do
  let v := d.view
  let p := c.start
  let library := fun loading => do
    return { d with view.dependencies := v.dependencies.push (← dependency b c loading) }
  let platform := fun (platform : Platform) => do
    require (v.platforms.all (·.id != platform.id)) s!"repeated platform {platform.id}"
    return { d with view.platforms := v.platforms ++ [platform] }
  match c.code with
  | 0x19 =>
    let (s,rows) ← segment b c
    for r in rows do
      require (r.segment == s.region.name) s!"section {r.name} of {s.region.name} names segment {r.segment}"
    return { d with view.segments := v.segments.push s, view.sections := v.sections ++ rows.toArray }
  | 0x2 =>
    fresh d.sources.symtab "LC_SYMTAB"
    let rows ← field b (p+8) 4
    let count ← field b (p+12) 4
    let names ← field b (p+16) 4
    let size ← field b (p+20) 4
    let (d,_) := d.table ⟨"symbols",rows,16*count⟩
    let (d,_) := d.table ⟨"names",names,size⟩
    return { d with sources.symtab := some (rows,count,names,size) }
  | 0xb =>
    fresh d.sources.dysymtab "LC_DYSYMTAB"
    let ns := (← (List.range 18).mapM fun i => field b (p+8+4*i) 4).toArray
    for i in [7,9,11,15,17] do
      require (ns[i]! == 0) "LC_DYSYMTAB has a table that only old images use"
    let (d,_) := d.table ⟨"indirect symbols",ns[12]!,4*ns[13]!⟩
    return { d with sources.dysymtab := some ns }
  | 0xc => library .regular
  | 0x80000018 => library .weak
  | 0x8000001f => library .reexport
  | 0x20 => library .lazy
  | 0x80000023 => library .upward
  | 0xd =>
    fresh v.install "LC_ID_DYLIB"
    return { d with view.install := some (← dependency b c .regular) }
  | 0xe =>
    fresh v.loader "LC_LOAD_DYLINKER"
    return { d with view.loader := some (← held b c 8 12) }
  | 0x8000001c => return { d with view.runpaths := v.runpaths ++ [← held b c 8 12] }
  | 0x12 =>
    fresh v.umbrella "LC_SUB_FRAMEWORK"
    return { d with view.umbrella := some (← held b c 8 12) }
  | 0x14 => return { d with view.clients := v.clients ++ [← held b c 8 12] }
  | 0x27 => discard (held b c 8 12); return d
  | 0x1b =>
    fresh v.uuid "LC_UUID"
    require (c.size = 24) "LC_UUID size"
    return { d with view.uuid := some (← slice b (p+8) 16) }
  | 0x80000028 =>
    fresh v.entry "entry point"
    require (c.size = 24) "LC_MAIN size"
    -- An offset from the header here. `read` turns it into an address.
    return { d with view.entry := some (.main (← field b (p+8) 8) (← field b (p+16) 8)) }
  | 0x5 =>
    fresh v.entry "entry point"
    return { d with view.entry := some (.thread (← thread b c v.arch)) }
  | 0x1a =>
    require (c.size = 72 ∧ v.initializers.isEmpty) "LC_ROUTINES_64"
    return { d with view.initializers := #[← field b (p+8) 8] }
  | 0x32 =>
    let tools ← field b (p+20) 4
    require (c.size = 24+8*tools) "LC_BUILD_VERSION size"
    platform ⟨← field b (p+8) 4,← field b (p+12) 4,← field b (p+16) 4⟩
  | 0x24 => platform ⟨1,← field b (p+8) 4,← field b (p+12) 4⟩
  | 0x25 => platform ⟨2,← field b (p+8) 4,← field b (p+12) 4⟩
  | 0x2f => platform ⟨3,← field b (p+8) 4,← field b (p+12) 4⟩
  | 0x30 => platform ⟨4,← field b (p+8) 4,← field b (p+12) 4⟩
  | 0x2c =>
    -- The range that the App Store may encrypt. Nothing is encrypted yet.
    require ((← field b (p+16) 4) = 0) "an encrypted image"
    return d
  | 0x22 | 0x80000022 =>
    require (d.sources.chains.isNone && d.sources.exports.isNone && d.sources.rebase.isNone &&
      d.sources.bind.isNone && d.sources.weak.isNone && d.sources.lazy.isNone) "repeated fixups or exports"
    infoTables b c d
  | 0x80000034 =>
    require (d.sources.chains.isNone && d.sources.rebase.isNone && d.sources.bind.isNone &&
      d.sources.weak.isNone && d.sources.lazy.isNone) "repeated fixups"
    let (d,chains) := d.table (← linkedit b c "chained fixups")
    return { d with sources.chains := chains }
  | 0x80000033 =>
    fresh d.sources.exports "exports"
    let (d,exports) := d.table (← linkedit b c "exports")
    return { d with sources.exports := exports }
  | 0x26 => return (d.table (← linkedit b c "function starts")).1
  | 0x29 => return (d.table (← linkedit b c "data in code")).1
  | 0x1d => return (d.table (← linkedit b c "code signature")).1
  | 0x1e => return (d.table (← linkedit b c "segment split info")).1
  | 0x2b => return (d.table (← linkedit b c "code requirements")).1
  | 0x2e => return (d.table (← linkedit b c "optimization hints")).1
  | 0x36 => return (d.table (← linkedit b c "atom info")).1
  | code =>
    require (code ∈ silent) s!"unknown load command {code} at {p}"
    return d

/-- Processors supported by the image checker, including x86_64h. -/
def imageArch (cpu subtype : Nat) : Option Arch :=
  match cpu, subtype % 2^24 with
  | 0x01000007, 3 | 0x01000007, 8 => some .x64
  | 0x0100000c, 0 | 0x0100000c, 1 => some .arm64
  | 0x0100000c, 2 => some .arm64e
  | _, _ => none

def header (b : ByteArray) : Result Draft := do
  require ((← field b 0 4) = 0xfeedfacf) "not a 64-bit little-endian Mach-O file"
  let subtype ← field b 8 4
  let cpu ← field b 4 4
  let some arch := imageArch cpu subtype | throw s!"unknown processor {cpu} {subtype % 2^24}"
  require ((← field b 28 4) = 0) "a reserved field is not zero"
  let kind ← field b 12 4
  require (kind ∈ [2,6,8]) s!"file type {kind} is not an executable, dylib or bundle"
  let headers := 32+(← field b 20 4)
  let view : View := { (default : View) with arch, kind, flags := ← field b 24 4, headers }
  let d ← (← commands b headers (← field b 16 4) 32).foldlM (Draft.add b) ⟨view,{}⟩
  match d.view.entry with
  | some (.main offset stack) => return { d with view.entry := some (.main (d.view.base+offset) stack) }
  | _ => return d

end MachoLink.Image
