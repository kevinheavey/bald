import LinkReferenceInput
import LinkReferenceTls

/-! Static runtime images use the ordinary archive, binding, GC and
field contracts, with a packed TLS template before the ordinary loads. -/
namespace LinkReference.Runtime
open LinkObjects LinkPlan LinkResolve Relr.Elf
open Relr.Dynamic.TlsLayout.Mir (Header threadPointer)

structure Image where
  source : Source
  placement : Layout
  dir : Directory

def Image.encode (x : Image) : Option ByteArray := do
  let d := x.dir
  guard (d.Protected (plan x.source x.placement (lookup x.source.input)))
  let base ← Cell.pack d.size d.cells
  emit x.source x.placement base

def Image.check (x : Image) (b : ByteArray) :=
  decide (x.dir.Present b) && validateAt x.source x.placement b

theorem Image.correct {x : Image} {b : ByteArray} (ok : x.encode = some b) :
    x.dir.Present b ∧ ValidAt x.source x.placement b := by
  by_cases safe : x.dir.Protected (plan x.source x.placement (oracle x.source.input)) <;>
    simp [encode,lookup_oracle,safe,guard,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨base,packed,wrote⟩ := ok
  exact pack_emit_correct safe packed wrote

theorem Image.roundTrip {x : Image} {b : ByteArray} (ok : x.encode = some b) :
    x.check b = true := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,validateAt_iff] using correct ok

/-- Check selected declarations, including undefined rows. Looking
only at the winner would incorrectly turn an ordinary absolute field
into a TP offset if the two input symbol types disagreed. -/
def checkTypes (files : List ByteArray) (i : Input) : ResultOf Unit := do
  for obj in select i do
    let some idx := obj.fileSlot | continue
    let some b := files[idx]? | throw "missing selected object"
    let f ← Objects.readInfoAs 8 1 b
    for s in f.symbols do
      if s.binding != 0 then
        let tls := (lookup i (key s.name)).any fun d => d.kind == 6
        need (tls == (s.kind == 6)) "unresolved or inconsistent TLS symbol"

def tables (j : Job) (ts : List Tls.Slot) (os : List Packing.OutputSection)
    (xs : List Slot) (base symoff : Nat) : OutputTables :=
  let tls := ts.indexed.flatMap fun (i,s) => partLabels j s.part i s.base.address
  let syms := tls.map (Tls.publish base) ++ sectionLabels j xs ++
    absolutes j ++ j.options.definitions.map (assignedLabel j)
  let locals := syms.filter fun s => s.info < 16
  let globals := (syms.filter fun s => s.info ≥ 16).eraseDups
  ⟨ts.map Tls.Slot.row ++ os.map Packing.OutputSection.row,
    ⟨[],0,0,0,0,0⟩ :: (locals ++ globals),locals.length+1,symoff⟩

def place (j : Job) : ResultOf Image := do
  let (tls,ordinary) := j.parts.partition (fun p => isTls p.flags)
  let groups := Packing.runs (Packing.ordinary ordinary)
  let body := up (64 + 56*(groups.length + if tls.isEmpty then 2 else 4))
  let ts := Tls.template body tls
  let h := Tls.header ts
  let pos := (h.map fun t => up (t.vaddr+t.memsz)).getD (origin+body)
  let file := (h.map fun t => up (t.offset+t.filesz)).getD body
  let normal := Packing.allocate pos file groups
  let os := normal.flatMap Packing.Region.outputs
  let xs := (os.indexedFrom ts.length).flatMap members
  let l := ts.map Tls.Slot.base ++ xs.map Slot.base ++ j.absoluteBases
  let tp := (h.map threadPointer).getD 0
  let src := { j.source with blocks := j.source.blocks.map (Tls.lowerBlock (lookup j.source.input) tp) }
  let t := tables j ts os xs ((h.map Header.vaddr).getD 0) (Packing.extent true pos file groups)
  let count := t.allocated.length+4
  let ph : List Program := [⟨⟨1,0,origin,body,body⟩,4,page⟩] ++
    h.toList.flatMap Tls.programs ++ normal.map (fun s => ⟨s.load,s.perm,page⟩) ++
    [⟨⟨0x6474e551,0,0,0,0⟩,6,16⟩]
  let hdr := elfHeader (target l j.start) ph.length t.shoff count
  let cells := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let dir : Directory := ⟨body,t.symoff,t.shoff,count,hdr ++ cells,t.cells⟩
  need (Packing.extent false pos file groups < 2^47 && 56*ph.length ≤ 65536 && count < 0xff00 &&
    dir.size ≤ Relr.Mapping.limit) "runtime image too large"
  return ⟨src,l,dir⟩

def prepare (r : Request) : ResultOf Image := do
  need r.options.script.isNone "scripts with runtime images are unsupported"
  need (r.options.definitions.all fun a => a.value < 2^64) "assignment outside ELF64"
  let ms ← archiveGroup r.regular.length r.archives .runtime
  let files := r.regular ++ ms
  for b in files do inspect b
  let j ← parseWith r.regular ms r.gc r.options .runtime
  checkTypes files j.source.input
  need (j.parts.any fun p => p.block.id == j.start.sectionId && partPermissions p == 5 &&
    j.start.value < p.size) "invalid executable entry"
  place j

def link (r : Request) : ResultOf ByteArray := do
  let x ← prepare r
  let some b := x.encode | throw "unrepresentable runtime layout or relocation"
  return b

def check (r : Request) (b : ByteArray) : Bool :=
  match prepare r with
  | .error _ => false
  | .ok x => x.check b

theorem link_correct {r : Request} {b : ByteArray} (ok : link r = .ok b) :
    check r b = true := by
  obtain ⟨x,ready,rest⟩ := bind_read ok
  split at rest
  · rename_i out encoded
    simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst out
    simpa only [check,ready] using Image.roundTrip encoded
  · contradiction

end LinkReference.Runtime
