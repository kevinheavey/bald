import LinkReferenceDynamicLibcDeps

/-! Connect the external runtime ABI to the ordinary dynamic writer and
reader. Check the executable and the supplied application DSOs. The
system loader supplies the actual language runtime definitions. -/
namespace LinkReference.Dynamic.Libc
open Relr.Elf
open Relr.Dynamic.PltX86 (disp fits)
open LinkLayout (Field)

structure Image where
  job : Job
  fields : List Field
  main : Nat
  exceptions : Option Exceptions.Expected
  fixups : Fixups
  rust : Option RustStd.Library
  tls : List ExecTls.Use
  classes : List Rtti.Entry
  handle : Option Nat

def Image.layout (x : Image) := x.fixups.layout x.job

def Image.Published (x : Image) (o : Relr.Dynamic.Dso) :=
  PublishesAt x.job o x.layout.spots (x.fixups.requests x.layout.spots o x.job.output.packRelative)

instance (x : Image) (o : Relr.Dynamic.Dso) : Decidable (x.Published o) := by
  unfold Image.Published
  infer_instance

def threadPointer (l : Layout) :=
  ((l.phdrs.find? (·.segment.kind == 7)).map fun h =>
    alignTo (h.segment.vaddr+h.segment.memsz) h.align).getD 0

def branches (j : Job) (base : Nat) : List Field :=
  j.calls.flatMap fun r =>
    [⟨.literal,base+r.offset-1,base+r.offset-1,0,0⟩,
     ⟨.plt32,base+r.offset,base+r.offset,0,0⟩]

def prepare (loader : Name) (b : ByteArray) (now : Bool := false)
    (rust : Option ByteArray := none) (runpath : Option Name := none)
    (libs runtime : List ByteArray := []) (output : OutputOptions := {}) : Except String Image := do
  let std ← rust.mapM RustStd.read
  let x ← read loader b now std runpath libs runtime output
  let l := x.fixups.layout x.initial
  let base := addr l.spots ".text"
  let locations := x.groups.flatMap (Group.bases l.spots)
  let direct := x.internal.map fun a =>
    LinkPlan.place locations x.resolve (LinkReference.Tls.lower x.resolve (threadPointer l) a)
  let fields := direct ++ x.fixups.fields l.spots
  need (decide (LinkLayout.Allowed l.size fields) &&
    decide ((fields ++ branches x.initial base ++ x.fixups.opcodes base).Pairwise Field.apart))
    "overlapping or out-of-range PIE fields"
  let pieces := x.initial.pieces.map fun p =>
    if p.label != ".text" && p.label != ".gcc_except_table" then p else
    let start := addr l.spots p.label
    let patches := fields.filterMap fun f =>
      if start ≤ f.file && f.file < start+p.content.length then
        some {f.write with offset := f.file-start} else none
    let ws := if p.label == ".text" then ⟨0,stub x.entry⟩ :: patches else patches
    let data := Relr.Store.queue (fun i => p.content.getD i 0) ws
    {p with content := Relr.Store.read data 0 p.content.length}
  let j := {x.initial with pieces := pieces}
  let final := x.fixups.layout j
  need (locations == x.groups.flatMap (Group.bases final.spots) &&
    x.fixups.fields l.spots == x.fixups.fields final.spots && threadPointer l == threadPointer final) "unstable PIE placement"
  let exceptions ← x.exceptions.mapM (Exceptions.place · (addr final.spots ".eh_frame") locations)
  return ⟨j,fields,base+x.entry,exceptions,x.fixups,std,[],[],none⟩

def Image.physical (x : Image) (b : ByteArray) : LinkLayout.Image :=
  ⟨b.size,x.fields,bytes b⟩

def EntryAt (j : Job) (m : Map) (main : Nat) (b : ByteArray) (needed : List Name)
    (raw : List Relr.Dynamic.DynSym) (versions : Relr.Dynamic.Versions) :=
  let base := addr m ".text"
  number b 24 8 = base ∧
  Relr.Store.read (bytes b) base prologue.length = prologue ∧
  fits main (base+mainPC) ∧
  number b (base+prologue.length) 4 = disp main (base+mainPC) ∧
  bytes b (base+mainPC) = 0xe8 ∧ bytes b (base+call.offset+4) = 0xf4 ∧
  call ∈ j.calls ∧ j.jumps[0]? = some 1 ∧
  needed.head? = some soname ∧
  raw[1]? = some ⟨start.name,0x12,0,0,0⟩ ∧
  versions.entries[1]? = some (some ⟨ascii "GLIBC_2.34",false,some soname⟩) ∧
  raw[j.imports.length+1]? =
    some ⟨ascii "main",0x12,0,index m ".text",main⟩

instance (j m main b deps raw v) : Decidable (EntryAt j m main b deps raw v) := by
  unfold EntryAt fits
  infer_instance

def Entry (x : Image) (b : ByteArray) (o : Relr.Dynamic.Dso) :=
  EntryAt x.job x.layout.spots x.main b o.dir.needed o.raw o.vers

instance (x : Image) (b : ByteArray) (o : Relr.Dynamic.Dso) : Decidable (Entry x b o) := by
  unfold Entry
  infer_instance

structure Certificate (x : Image) (b : ByteArray) where
  obj : Relr.Dynamic.Dso
  source : obj.src = x.job.root b
  application : Application x.rust x.job obj
  published : x.Published obj
  covered : CoveredAt x.job obj x.layout.spots
  present : x.layout.Present b
  protection : Protection.Matches x.job x.layout.spots b
  calls : Calls x.job x.layout.spots b
  entry : Entry x b obj
  tls : ExecTls.Installed x.tls x.layout.spots (threadPointer x.layout) x.fields obj b
  valid : LinkLayout.Valid (x.physical b)
  frames : Frames.check x.job.ranges b true
  installed : x.fixups.Installed x.layout.spots b obj
  exceptions : ∀ e ∈ x.exceptions.toList, x.job.ranges ≠ [] ∧ Exceptions.Installed e b obj x.classes
  classes : ∀ d ∈ x.classes, d.Installed x.classes x.layout.spots b obj
  handle : Batch.Handle.Installed x.handle x.job x.layout.spots b obj

def audit (x : Image) (b : ByteArray) : Except String (Certificate x b) := do
  let j := x.job
  let ⟨o,src⟩ ← Relr.Dynamic.readLazyObject (j.root b)
  let app ← checkApplication x.rust j o
  if pub : x.Published o then
    if ok : x.layout.Present b then
      let prot ← Protection.check x.job x.layout.spots b
      if spans : CoveredAt j o x.layout.spots then
        if calls : Calls j x.layout.spots b then
          if entry : Entry x b o then
            if valid : LinkLayout.Valid (x.physical b) then
              if frames : Frames.check x.job.ranges b true then
                if exc : ∀ e ∈ x.exceptions.toList, x.job.ranges ≠ [] ∧ Exceptions.Installed e b o x.classes then
                  if fix : x.fixups.Installed x.layout.spots b o then
                    if tls : ExecTls.Installed x.tls x.layout.spots (threadPointer x.layout) x.fields o b then
                      if classes : ∀ d ∈ x.classes, d.Installed x.classes x.layout.spots b o then
                        if h : Batch.Handle.Installed x.handle x.job x.layout.spots b o then
                          return ⟨o,src,app,pub,spans,ok,prot.down,calls,entry,tls,valid,frames,fix,exc,classes,h⟩
                        throw "invalid destructor registration handle"
                      throw "invalid C++ class descriptor"
                    throw "invalid executable TLS fields"
                  throw "invalid PIE pointer or indirect call"
                throw "invalid exception frame edges"
              throw "invalid PIE unwind index"
            throw "changed PIE field"
          throw "invalid libc startup"
        throw "invalid PLT or unreachable call"
      throw "unmapped contribution"
    throw "changed ELF field or payload"
  throw "dynamic publication differs"

def link (x : Image) : Except String ByteArray := do
  let some b := x.layout.build | throw "invalid startup layout"
  let _ ← audit x b
  return b

end LinkReference.Dynamic.Libc
