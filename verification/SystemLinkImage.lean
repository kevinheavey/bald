import SystemLinkTables
import SystemLinkSegments
import SystemLinkPlt
import RelrRefinement

/-! Join the plan to a layout. Every address in the output is a
function of these two, for the writer as well as the checker. -/
namespace SystemLink
open Std

structure Image where
  plan : Plan
  tables : Tables
  layout : Layout
  callAt : HashMap Key Nat
  resolverAt : HashMap Key Nat
  copyOffsets : Array (Bool × Nat)
  /-- The run of the placement script that this layout follows. -/
  script : Option Scripted.Final := none
  /-- One warning for each section that the script does not mention. -/
  orphans : List String := []
  deriving Inhabited

namespace Image
variable (x : Image)

def machine := x.plan.machine

/-- The address that pointers use for a PLT entry. -/
def stub (n : Nat) := x.layout.addr ".plt.sec" + x.machine.stubSize*n
def jumpSlot (n : Nat) := x.layout.addr ".got.plt" + x.machine.slot*(n+x.machine.slotHeader)
def word (n : Nat) := x.layout.addr ".got" + x.machine.slot*n

/-- The address that table offsets in code count from. The TOC pointer of
PowerPC lies inside its table, to reach more of it. -/
def table : Nat :=
  let got := x.layout.addr (([".got",".toc"].find? x.layout.has).getD ".got.plt")
  match x.machine with
  | .x86 | .x32 | .i386 | .arm | .s390 => x.layout.addr ".got.plt"
  | .power =>
    -- A script can put .toc in front of .got in one section.
    let first := ([".got",".toc",".got.plt"].findSome? (x.layout.at_[·]?)).map fun i => x.layout.sections[i]!.addr
    first.getD got + 0x8000
  | _ => got

def plt : Plt.Place where
  start := x.layout.addr ".plt"
  entries := x.layout.addr ".plt.sec"
  slots := x.layout.addr ".got.plt"
  toc := x.table
  moves := x.plan.options.kind.pic
  count := x.plan.calls.size

def copyAddr (n : Nat) : Nat :=
  let (readonly,off) := x.copyOffsets[n]!
  x.layout.addr (if readonly then ".dynrelro" else ".dynbss") + off

/-- Boundary names that the layout defines. -/
def boundary (name : String) : Nat :=
  let l := x.layout
  let last := fun (p : OutputSection → Bool) =>
    (l.sections.filter p).foldl (fun n s => max n (s.addr+s.size)) l.base
  if let some v := l.defined[name]? then v else
  match name with
  | "_GLOBAL_OFFSET_TABLE_" | ".TOC." => x.table
  -- Code uses gp only after a linker shortened it, so any address will do.
  | "__global_pointer$" => (if l.has ".sdata" then l.addr ".sdata" else l.addr ".got.plt")+0x800
  | "_DYNAMIC" => l.addr ".dynamic"
  | "__ehdr_start" | "__executable_start" | "__dso_handle" => l.base
  | "_etext" | "etext" | "__etext" => last (·.region == .code)
  | "_edata" | "edata" | "__bss_start" => last fun s => !s.zero
  | "_end" | "end" => last (·.solid)
  | "__preinit_array_start" => l.addr ".preinit_array"
  | "__preinit_array_end" => l.stop ".preinit_array"
  | "__init_array_start" => l.addr ".init_array"
  | "__init_array_end" => l.stop ".init_array"
  | "__fini_array_start" => l.addr ".fini_array"
  | "__fini_array_end" => l.stop ".fini_array"
  -- The startup code of a static PIE has already called the resolvers
  -- when libc.a looks here, so its range is empty.
  | "__rela_iplt_start" | "__rel_iplt_start" => if x.plan.options.static then l.addr ".rela.plt" else 0
  | "__rela_iplt_end" | "__rel_iplt_end" => if x.plan.options.static then l.stop ".rela.plt" else 0
  -- The middle of the data that code reaches from r13, by relocations that are
  -- not supported. Startup code only loads the register.
  | "_SDA_BASE_" => (if l.has ".sdata" then l.addr ".sdata" else l.addr ".got.plt")+0x8000
  | "__exidx_start" => l.addr ".ARM.exidx"
  | "__exidx_end" => l.stop ".ARM.exidx"
  | "__GNU_EH_FRAME_HDR" => l.addr ".eh_frame_hdr"
  | "_TLS_MODULE_BASE_" | "__tdata_start" => l.template
  | _ =>
    match name.dropPrefix? "__start_", name.dropPrefix? "__stop_" with
    | some s, _ => l.addr s.toString
    | _, some s => l.stop s.toString
    | _, _ => 0

/-- The address of the definition itself. -/
def defined (k : Key) : Nat :=
  match x.plan.place k with
  | .absolute v => v
  | .inside f n off => ((x.layout.located[(f,n)]?).getD 0 + off) % x.machine.space
  | .layout _ => x.boundary (x.plan.label k)
  | _ => 0

/-- Two names of one indirect function compare equal, so both have the address of the first one's stub. -/
def leader (k : Key) (n : Nat) : Nat := (x.plan.resolvers.findIdx? fun j => x.plan.place j == x.plan.place k).getD n

/-- S in the relocation formulas. A name bound by the loader has a
fixed address only through a PLT entry or a copy, and is zero otherwise. -/
def symbol (k : Key) : Nat :=
  match x.resolverAt[k]? with
  | some n => x.stub (x.plan.calls.size+x.leader k n)
  | none =>
    if !x.plan.dynamic k then x.defined k else
    if x.plan.canonical.contains k then ((x.callAt[k]?).map x.stub).getD 0 else
      match x.plan.place k with
      | .shared l i =>
        ((x.plan.copyAt[(l,x.plan.link.source.libraries[l]!.symbols[i]!.value)]?).map x.copyAddr).getD 0
      | _ => 0

/-- L in the relocation formulas. -/
def branch (k : Key) : Nat :=
  let call := fun n => x.stub n + x.machine.stubCall
  match x.callAt[k]?, x.resolverAt[k]? with
  | some n, _ => call n
  | none, some n => call (x.plan.calls.size+n)
  | none, none => x.machine.codeAddress (x.symbol k) + ((x.plan.link.definition k).map fun (_,s) => x.machine.entryOffset s.other).getD 0

def size (k : Key) : Nat :=
  match x.plan.libraryRow k, x.plan.link.definition k with
  | some s, _ => s.size
  | _, some (_,s) => s.size
  | _, _ => 0

def meaning (k : Key) : Meaning where
  symbol := x.symbol k
  branch := x.branch k
  size := x.size k
  slot s := x.word ((x.plan.slotAt[(s,if s == .module then 0 else k)]?).getD 0)
  table := x.table
  template := x.layout.block
  thread := x.layout.thread
  less := 0

def spot : Spot → Nat
  | .field a off => x.layout.atoms[a]!+off
  | .table n => x.word n
  | .jump n => x.jumpSlot n
  | .copy n => x.copyAddr n

def amount : Amount → Int
  | .zero => 0
  | .constant v => v
  | .address k a => x.symbol k + a
  | .resolver k => x.defined k
  | .template k => (x.symbol k : Int) - x.layout.template
  | .block k => (x.symbol k : Int) - x.layout.block
  | .thread k => (x.symbol k : Int) - x.layout.thread
  -- The PLT code counts from its second instruction.
  | .entry n => -((x.stub n : Int)+4)

/-- A dynamic relocation as the loader reads it. -/
structure Entry where
  site : Nat
  code : Nat
  row : Nat
  addend : Nat
  deriving DecidableEq, Repr, Inhabited

def entry (a : Action) : Entry :=
  ⟨x.spot a.spot,x.machine.number a.request,(a.symbol.bind (x.tables.rowOf[·]?)).getD 0,(x.amount a.addend % x.machine.space).toNat⟩

/-- Relative relocations of even addresses can use the packed table.
Their value is then only in the field. -/
def packed (e : Entry) : Bool := x.plan.options.relr && e.code == x.machine.number .relative && e.site % 2 == 0

def entries : Array Entry := x.plan.actions.map x.entry
def explicit : Array Entry := x.entries.filter fun e => !x.packed e
def compact : List Nat := Relr.Refinement.production x.machine.word ((x.entries.filter x.packed).map (·.site)).toList
def jumps : Array Entry := x.plan.jumps.map x.entry
/-- All of them by the place that they write. -/
def sites : HashMap Nat Entry := (x.entries++x.jumps).foldl (fun m e => m.insert e.site e) {}

/-- The value of a dynamic symbol. -/
def value (r : Row) : Nat :=
  match r.source with
  | .none | .version => 0
  | .key k =>
    if r.kind == 6 then x.defined k - x.layout.template
    else if r.defined && x.plan.dynamic k then x.defined k
    else x.symbol k
  | .copy n => x.copyAddr n

/-- The table that the startup code of a static executable reads, by its
two boundary symbols. -/
def startup : Option (Nat × Nat) :=
  if x.plan.options.static then some (x.boundary "__rela_iplt_start",x.boundary "__rela_iplt_end") else none

def entryPoint : Nat :=
  let o := x.plan.options
  let start := ((x.plan.link.source.index[o.entry.getD "_start"]?).map fun k =>
    -- Another module cannot replace the entry of this file.
    if x.symbol k == 0 then x.defined k else x.symbol k).getD 0
  -- As in GNU ld, a script whose program has no such symbol starts it at the first code.
  if start == 0 && o.script.isSome && !o.lazy && o.kind != .shared && x.layout.has ".text" then x.layout.addr ".text" else start

/-- The dynamic section. The choice of tags does not depend on addresses. -/
def dynamic : List (Nat × Nat) :=
  let o := x.plan.options
  if o.static then [] else
  let l := x.layout
  let r := x.plan.link.source
  let text := fun s => x.tables.stringAt.getD s 0
  let when := fun (b : Bool) (ts : List (Nat × Nat)) => if b then ts else []
  let has := l.has
  let hook := fun (tag : Nat) (name : String) =>
    -- The file's own function, even if another module can replace the name.
    (r.index[name]?).elim [] fun k => match x.plan.place k with
      | .missing | .shared .. => []
      | _ => [(tag,x.defined k)]
  let array := fun (tag sizeTag : Nat) (name : String) => when (has name) [(tag,l.addr name),(sizeTag,l.size name)]
  -- DF_SYMBOLIC would also bind the names that stay open to interposition.
  let listed := o.exportData || !o.patterns.isEmpty
  let flags := (if o.now then 8 else 0) + (if x.plan.shared && x.plan.staticThread then 16 else 0) +
    (if o.symbolic == .all && x.plan.shared && !listed then 2 else 0) + (if o.origin then 1 else 0)
  let variant := x.plan.calls.any fun k => x.plan.link.isGlobal k && r.globals[k]!.variant
  let flags1 := o.flags1 ||| (if o.now then 1 else 0) ||| (if o.kind == .pie then 0x08000000 else 0)
  let main := if x.machine.inPlace then 17 else 7
  let relative := (x.plan.actions.filter fun a => a.request == .relative).size
  r.libraries.toList.map (fun lib => (1,text lib.soname)) ++
    o.tags.map (fun (t,s) => (t,text s)) ++
    (match o.soname with | some s => [(14,text s)] | none => []) ++
    when (!o.runpaths.isEmpty) [(if o.newTags then 29 else 15,text (":".intercalate o.runpaths))] ++
    hook 12 o.init ++ hook 13 o.fini ++
    array 32 33 ".preinit_array" ++ array 25 27 ".init_array" ++ array 26 28 ".fini_array" ++
    when (has ".hash") [(4,l.addr ".hash")] ++ when (has ".gnu.hash") [(0x6ffffef5,l.addr ".gnu.hash")] ++
    [(5,l.addr ".dynstr"),(6,l.addr ".dynsym"),(10,l.size ".dynstr"),(11,x.machine.format.symbol)] ++
    when (!x.plan.shared) [(21,0)] ++
    -- The loader of 32-bit PowerPC finds the table by a tag of its own, and the first slot by this one.
    [(3,l.addr ".got.plt" + if x.machine == .ppc32 then 12 else 0)] ++ when (x.machine == .ppc32) [(0x70000000,l.addr ".got.plt")] ++
    when (has ".rela.plt") [(2,l.size ".rela.plt"),(20,if x.machine.inPlace then 17 else 7),(23,l.addr ".rela.plt")] ++
    when (has ".rela.dyn") ([(main,l.addr ".rela.dyn"),(main+1,l.size ".rela.dyn"),(main+2,x.machine.relocation)] ++
      -- The count covers only entries which stay in this table.
      when (!o.relr && relative != 0) [(if x.machine.inPlace then 0x6ffffffa else 0x6ffffff9,relative)]) ++
    when (has ".relr.dyn") [(36,l.addr ".relr.dyn"),(35,l.size ".relr.dyn"),(37,x.machine.word)] ++
    when (flags != 0) [(30,flags)] ++ when (flags1 != 0) [(0x6ffffffb,flags1)] ++ when o.lone [(0x6ffffdf4,1)] ++
    when (has ".gnu.version") [(0x6ffffff0,l.addr ".gnu.version")] ++
    when (has ".gnu.version_d") [(0x6ffffffc,l.addr ".gnu.version_d"),(0x6ffffffd,x.tables.defCount)] ++
    when (has ".gnu.version_r") [(0x6ffffffe,l.addr ".gnu.version_r"),
      (0x6fffffff,x.tables.needCount)] ++
    -- The loader of PowerPC finds the entries for lazy binding 32 bytes later.
    when (x.machine == .power && has ".plt") [(0x70000000,Plt.unbound x.plt .power 0-32)] ++
    when variant [(if x.machine == .riscv then 0x70000001 else 0x70000005,0)] ++ [(0,0)]

end Image

/-- Bits promised by every object. -/
def features (p : Plan) : Nat :=
  p.link.source.files.foldl (fun n f => n &&& f.features) 3 ||| p.options.forced

/-- The input files as the rules for merging properties see them, without those that the linker makes up. -/
def marked (p : Plan) : List LinkResolve.Object :=
  (p.link.source.files.toList.filter fun f => f.bytes.size != 0).map fun f => ⟨[],[],[],some 0,[],f.markers,[],[],{}⟩

/-- The GNU properties of the output, in the order of the ABI: the largest stack request, the instruction
sets that any file needs, those that all files name, and the processor features. -/
def properties (p : Plan) : LinkProperty.Rows :=
  let os := marked p
  LinkProperty.kinds.filterMap fun k =>
    if LinkProperty.featureKinds.contains k then
      if p.machine.property == some (k % 2^32) && features p != 0 then some (k,features p) else none
    else
      let v := LinkProperty.value k os
      if p.machine.word == 8 && LinkProperty.retain k os v then some (k,v) else none

/-- The size of a property with its padding. -/
def propertySize (m : Machine) (k : Nat) : Nat := 8 + if LinkProperty.width k == 0 then 0 else m.word

def packCopies (p : Plan) : Array (Bool × Nat) × Nat × Nat := Id.run do
  let mut out := #[]
  let mut rw := 0
  let mut ro := 0
  for c in p.copies do
    let fixed := c.readonly && p.options.relro
    let at_ := alignUp (if fixed then ro else rw) c.align
    out := out.push (fixed,at_)
    if fixed then ro := at_+c.size else rw := at_+c.size
  return (out,rw,ro)

/-- Whether anything uses the table of jump slots. Startup code finds
it by name, and code can take its address as a base. -/
private def tabled (p : Plan) : Bool :=
  !p.options.static || p.calls.size+p.resolvers.size != 0 || p.link.source.index.contains "_GLOBAL_OFFSET_TABLE_" ||
    p.atoms.any fun a => a.data.relocs.any fun r => match (p.machine.rule r.code).map Rule.value with
      | some .fromTable | some .branchFromTable | some .tableRelative | some (.slotOffset _) | some (.slotTable _) => true
      | _ => false

/-- The table for stack traces, with a row for each function that stays and has one. -/
def Plan.traces (p : Plan) : Result (Option Traces.Joined) :=
  let r := p.link.source
  let sections := (Live.places r).filter fun (f,n) => Traces.named r.files[f]!.sections[n]! && r.files[f]!.sections[n]!.data.size != 0 && !r.dropped[f]!.contains n
  if sections.isEmpty then .ok none else
    let kept := HashSet.ofList (p.atoms.toList.map fun a => (a.file,a.data.index))
    Traces.join p.machine r.files (fun f n => kept.contains (f,n)) sections

/-- The sections that the linker makes. Only the sizes of the relocation
tables can depend on placement, and only when relative ones are packed. -/
private def synthetic (p : Plan) (t : Tables) (frames relr explicit rw ro tags : Nat) : Array OutputSection :=
  let o := p.options
  let when := fun (b : Bool) (s : OutputSection) => if b then #[s] else #[]
  let jumps := p.calls.size+p.resolvers.size
  let m := p.machine
  let (w,row,slot) := (m.word,m.relocation,m.slot)
  let table := if m.inPlace then 9 else 4
  let lead := fun name kind stride size order => generated name kind 2 w size stride .headers order
  let guarded := if o.relro then Region.sealed else Region.data
  (o.interp.map fun s => #[generated ".interp" 1 2 1 (s.utf8ByteSize+1) 0 .headers 0]).getD #[] ++
  when (!(properties p).isEmpty) (lead propertyName 7 0 (16+((properties p).map fun r => propertySize m r.1).sum) 1) ++
  (o.buildId.map fun n => #[generated ".note.gnu.build-id" 7 2 4 (16+n) 0 .headers 1]).getD #[] ++
  when (o.gnuHash && !o.static) (lead ".gnu.hash" 0x6ffffff6 0 (t.gnu m).size 2) ++
  when (o.sysvHash && !o.static) (lead ".hash" 5 m.hashWord (t.sysv m).size 2) ++
  when (!o.static) (lead ".dynsym" 11 m.format.symbol (m.format.symbol*t.rows.size) 3) ++
  when (!o.static) (generated ".dynstr" 3 2 1 t.strings.size 0 .headers 4) ++
  when (t.needCount+t.defCount != 0) (lead ".gnu.version" 0x6fffffff 2 t.versions.size 5) ++
  when (t.defCount != 0) (lead ".gnu.version_d" 0x6ffffffd 0 t.defs.size 6) ++
  when (t.needCount != 0) (lead ".gnu.version_r" 0x6ffffffe 0 t.needs.size 6) ++
  when (explicit != 0) (lead ".rela.dyn" table row (row*explicit) 7) ++
  when (packs p) (lead ".relr.dyn" 19 w (w*relr) 8) ++
  when (!p.jumps.isEmpty) (lead ".rela.plt" table row (row*p.jumps.size) 9) ++
  when (p.calls.size != 0 && !m.eager) (generated ".plt" 1 6 16 (p.machine.lazySize p.calls.size) 16 .code 1) ++
  when (jumps != 0) (generated ".plt.sec" 1 6 16 (p.machine.stubSize*jumps) p.machine.stubSize .code 2) ++
  when (o.frameHeader && frames != 0) (generated ".eh_frame_hdr" 1 2 4 (12+8*frames) 0 .constant 7) ++
  ((p.traces.toOption.bind id).map fun t => #[generated ".sframe" 1 2 8 t.size 0 .constant 8]).getD #[] ++
  when (!o.static) (generated ".dynamic" 6 3 w (2*w*tags) (2*w) guarded 4) ++
  when (p.words != 0) (
    -- Displacements of s390x code from the first word have no sign, so .got comes after .got.plt.
    let (region,order) := if m == .s390 then (if o.now then guarded else .data,3) else (guarded,5)
    generated ".got" 1 3 slot (slot*p.words) slot region order) ++
  when (ro != 0) (generated ".dynrelro" 1 3 64 ro 0 .sealed 3) ++
  when (tabled p) (generated ".got.plt" 1 3 slot (slot*(m.slotHeader+jumps)) slot (if o.now then guarded else .data) 2) ++
  when (rw != 0) (generated ".dynbss" 8 3 64 rw 0 .data 8)

/-- The rows of the search table. Like GNU ld and Bald, it leaves out the records of empty functions, which have the address of the next function. A
relocation can give a size that the input doesn't show. -/
private def countFrames (p : Plan) : Nat :=
  p.atoms.foldl (init := 0) fun n a =>
    if Frames.named a.data then
      match Frames.records a.data p.machine with
      | .ok rs => n + (rs.filter fun r => r.cie.any fun cie =>
          match (do let enc ← Frames.encoding a.data.data cie p.machine; return ((Frames.pointerSize p.machine enc).getD 0,← Frames.extent a.data.data enc (r.start+8) p.machine) : Result (Nat × Nat)) with
          | .ok (n,size) => size != 0 || r.relocs.any (·.offset == r.start+8+n)
          | .error _ => true).size
      | .error _ => n
    else n

def assemble (p : Plan) (t : Tables) (l : Layout) (offsets : Array (Bool × Nat)) : Image :=
  let number := fun (ks : Array Key) => (ks.zipIdx.foldl (fun m (k,i) => m.insert k i) {} : HashMap Key Nat)
  {plan := p, tables := t, layout := l, callAt := number p.calls, resolverAt := number p.resolvers, copyOffsets := offsets}

/-- Moving the data can change the number of packed words, and whether an
address is odd and has to stay in the explicit table. Repeat until the
tables fit, padding the packed one with empty bitmaps. -/
def settle (p : Plan) (t : Tables) (inputs : Array OutputSection) : Nat → Nat → Nat → Nat → Result Image
  | 0, _, _, _ => .error "relocation tables did not settle"
  | fuel+1, relr, explicit, tags => do
    let (offsets,rw,ro) := packCopies p
    let made := synthetic p t (countFrames p) relr explicit rw ro tags
    let x ← match p.options.script with
      | none => pure (assemble p t (← arrange p.options p (inputs ++ made)) offsets)
      | some s =>
        let (l,final,orphans) ← Scripted.arrange p.options s p made
        pure {assemble p t l offsets with script := some final, orphans}
    let words := x.compact.length
    let need := x.dynamic.length
    let rest := x.explicit.size
    if words ≤ relr && rest == explicit && need == tags then return x
    settle p t inputs fuel (max words relr) rest need

def Image.build (p : Plan) : Result Image := do
  let t ← SystemLink.tables p
  settle p t (← if p.options.script.isSome then pure #[] else collect p) 32 0 p.actions.size 1

private theorem settle_plan {p : Plan} {t : Tables} {inputs : Array OutputSection} {fuel relr explicit tags : Nat} {x : Image}
    (ok : settle p t inputs fuel relr explicit tags = .ok x) : x.plan = p := by
  induction fuel generalizing relr explicit tags with
  | zero => cases ok
  | succ fuel ih =>
    unfold settle at ok
    simp only at ok
    split at ok <;> obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok <;> simp only [pure_bind] at ok <;> split at ok
    · cases ok; rfl
    · exact ih ok
    · cases ok; rfl
    · exact ih ok

/-- An image is about the plan that it was made for. -/
theorem Image.build_plan {p : Plan} {x : Image} (ok : Image.build p = .ok x) : x.plan = p := by
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  dsimp only at ok
  split at ok <;> obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok <;> exact settle_plan ok

end SystemLink
