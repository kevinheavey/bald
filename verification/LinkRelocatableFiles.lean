import LinkRelocatable
import LinkFinishStage
import LinkReferenceDynamicVersionPattern

/-! The output of `-r`, with the metadata options applied. -/
namespace LinkRelocatable
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- Local symbols can go if nothing refers to them, and others only with --retain-symbols-file. -/
def trim (opt : Options) (o : Object) : Object := Id.run do
  let mut used := Array.replicate o.symbols.size false
  for s in o.sections do
    for r in s.relocs do used := used.set! r.sym true
    if let some (_,sig,_) := s.group then used := used.set! sig true
  let mut place := #[]
  let mut kept := #[]
  for h : i in [:o.symbols.size] do
    let s := o.symbols[i]
    let keep : Bool := i == 0 || used[i]! || (opt.keeps s && s.kind != 3 && !(s.isLocal && s.name.isEmpty))
    place := place.push (if keep then kept.size else 0)
    if keep then kept := kept.push s
  return {o with
    symbols := kept
    sections := o.sections.map fun s => {s with
      relocs := s.relocs.map fun r => {r with sym := place.getD r.sym 0}
      group := s.group.map fun (w,sig,ms) => (w,place.getD sig 0,ms)}}

/-- Where COMMON gets its storage, as a section name with flags. -/
def storage (s : Symbol) : Option (String × Nat) :=
  if s.sect == largeCommon then some ("LARGE_COMMON",0x10000003)
  else if s.sect != common then none
  else if s.kind == 6 then some (".tbss",0x403) else some (".bss",3)

/-- For `-d`: put a COMMON symbol at the end of the section for it. -/
def allocate (o : Object) (i : Nat) : Object :=
  let s := o.symbols.getD i default
  match storage s with
  | none => o
  | some (name,flags) =>
    let name := ascii name
    let k := (o.sections.findIdx? fun t =>
      t.name == name && t.kind == 8 && t.flags == flags && t.group.isNone && t.order.isNone).getD o.sections.size
    let t := o.sections.getD k {name, kind := 8, flags, align := 1, stride := 0, size := 0, data := .empty}
    let a := max 1 s.value
    let base := (t.size+a-1)/a*a
    let t := {t with size := base+s.size, align := max t.align a}
    {o with
      sections := if k < o.sections.size then o.sections.set! k t else o.sections.push t
      symbols := o.symbols.set! i {s with sect := k+1, value := base}}

/-- The first copy of each group, as ordinary sections. -/
def dissolve (os : Array Object) : ResultOf (Array Object) := do
  (← selectGroups os).mapM fun o => do
    let o ← o.drop fun i => (o.sections[i]?).any (·.group.isSome)
    return {o with sections := o.sections.map fun s => {s with flags := s.flags - (s.flags &&& 0x200)}}

/-- The sections that GNU ld's script for `-r` on x86-64 names. -/
def scripted : List Name := (".interp .hash .gnu.hash .gnu.version .gnu.version_d .gnu.version_r .relr.dyn .dynsym .dynstr .init .plt .plt.got .plt.sec .text .stub .fini .rodata .rodata1 \
  .eh_frame_hdr .eh_frame .sframe .gcc_except_table .exception_ranges \
  .gnu_extab .gnu.warning .gnu.build.attributes .gnu.attributes .tdata .tbss .jcr .dynamic .got .got.plt .data .data1 .bss .lbss \
  .lrodata .ldata .stab .stabstr .stab.excl .stab.exclstr .stab.index .stab.indexstr .comment .line .debug .debug_srcinfo \
  .debug_sfnames .debug_aranges .debug_pubnames .debug_info .debug_abbrev .debug_line .debug_frame .debug_str .debug_loc \
  .debug_macinfo .debug_weaknames .debug_funcnames .debug_typenames .debug_varnames .debug_pubtypes .debug_ranges .debug_addr \
  .debug_line_str .debug_loclists .debug_macro .debug_names .debug_rnglists .debug_str_offsets .debug_sup".splitOn " ").map ascii

/-- Whether `--unique` keeps the sections with this name apart. -/
def separate (o : Options) : ResultOf (Name → Bool) := do
  let patterns ← (o.apart.filter (!·.isEmpty)).mapM fun p =>
    LinkReference.Dynamic.VersionPattern.parse false false ((ascii p).toList.map UInt8.toNat)
  return fun n => patterns.any (·.test (n.toList.map UInt8.toNat)) ||
    o.orphans && !scripted.contains n

def pack (o : Object) : ResultOf Object := do
  return {o with sections := ← o.sections.mapM fun s => do
    if s.allocated then return s
    let e ← compressed ⟨s.name,s.kind,s.flags,s.align,s.stride,0,0,s.data⟩
    pure {s with flags := e.flags, align := e.align, data := e.data, size := e.data.size}}

/-- Expanded debug sections can share an output section. -/
def prepare (strip : Strip) (o : Object) : ResultOf Object := do
  let o := {o with sections := ← o.sections.mapM fun s => if s.allocated then pure s else expand s}
  if strip == .nothing then return o
  o.drop fun i => (o.sections[i]?).any fun s => !s.allocated && isDebug s.name

def finished (o : Options) (names : Array String) (os : Array Object) : ResultOf ByteArray := do
  let os ← os.mapM (prepare o.strip)
  let x ← link names (← if o.dissolve then dissolve os else pure os) (← separate o)
  let x := if o.commons then {x with object := (List.range x.object.symbols.size).foldl allocate x.object} else x
  let x := trim (if o.strip == .all then {o with discard := .all} else o) (← x.object.mergeFrames)
  let x ← if o.compress then pack x else pure x
  let x := {x with sections := x.sections ++ o.package.toArray.map fun text =>
    let data := packageNote x.format text
    {name := ascii ".note.package", kind := 7, flags := 2, align := 4, stride := 0, size := data.size, data}}
  LinkEdit.encode x

def run (o : Options) (known : ByteArray → String) (files : List ByteArray) : ResultOf ByteArray := do
  if o.map.isSome then throw "-Map is unsupported with -r"
  if o.buildId.isSome then throw "--build-id is unsupported with -r, name the final output instead"
  let names := files.map known
  let os ← (files.zip names).mapM fun (b,name) => (LinkEdit.decode b).mapError fun e => s!"{name}: {e}"
  finished o names.toArray os.toArray

end LinkRelocatable
