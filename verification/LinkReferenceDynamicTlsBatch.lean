import LinkReferenceDynamic
import DynTlsElf

/-! Allocate imported TLS slots after ordinary GOT pointers. Both use
one GOT, including under RELRO. The TLS relocations also participate
in the layout pass that assigns RELATIVE addends and frame addresses. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Elf
open Relr.Dynamic.Tls (Module provider)
open Relr.Dynamic.Runtime (Record)

def target (m : Map) (us : List Use) (s : Slot) (base : Nat) :=
  addr m ".got" + (base+offsetOf us s)

def field (m : Map) (u : Use) := addr m ".text"+u.field

/-- Supply a witness placement to the leaf reader. Actual runtime
module IDs and static TP offsets never appear in the file. -/
def providers (libs : List ByteArray) : Except String (List Module) := do
  let mut result := []
  let mut pos := 0
  for (i,b) in libs.indexed do
    let d ← Relr.Dynamic.readDir b
    need (!d.soname.isEmpty) "empty TLS dependency"
    let [(index,h)] := d.ss.indexed.filter fun x => x.2.kind == 7 | throw "expected one TLS template"
    let align := number b (number b 32 8+index*56+48) 8
    pos := alignTo (pos+h.memsz) align
    let mod ← provider b (i+1) pos
    need (mod.name != loader && !mod.name.contains 47) "invalid TLS dependency"
    result := mod :: result
  return result.reverse

def bindings (modules : List Module) : List Import :=
  service :: modules.flatMap fun m => m.defs.map fun d => ⟨d.name,6,m.name,none⟩

def extra (j : Job) (us : List Use) (m : Map) :=
  j.fixups.relas m j.output.packRelative ++ relocations j us

def layout (us : List Use) (j : Job) :=
  planBy (extra j us) j

def reserve (j : Job) (us : List Use) : Job :=
  let size := first j + bytesFor (slots us)
  let got : Piece := ⟨".got",⟨0,1,3,0,size,0,0,0⟩,8,List.replicate size 0⟩
  let direct := us.map fun u =>
    Direct.mk ".text" u.field ".got" (first j + offsetOf us u.slot) (-4) false
  {j with pieces := j.pieces.filter (·.label != ".got") ++ [got], direct := j.direct ++ direct}

def row (m : Map) (r : Rela) : Record := ⟨addr m r.label+r.offset,r.kind,r.sym,r.addend,false⟩

def ordinaryRows (j : Job) (m : Map) : List Record :=
  (j.packedPointers m).map (fun p => ⟨p.site m,8,0,p.value m,false⟩) ++
    j.pointers.map (fun r => ⟨addr m r.source+r.offset,1,r.sym,r.addend,false⟩) ++
    (j.fixups.relas m j.output.packRelative).map (row m)

def jumps (j : Job) (m : Map) := j.jumps.indexed.map fun (i,sym) =>
  Record.mk (Relr.Dynamic.PltX86.slot (bases m) i) 7 sym 0 true

def needed (ms : List Module) (j : Job) :=
  let external := (j.imports.filter (fun i => i.kind != 6 && i != service)).map Import.provider
  external.eraseDups ++ ms.map Module.name ++ if j.imports.contains service then [loader] else []

def checkNames (name : Name) (ms : List Module) :=
  need (!name.isEmpty && !name.contains 0 && !name.contains 47 && name != loader &&
    decide ((name::ms.map Module.name).Nodup)) "invalid or repeated TLS SONAME"

structure Image where
  job : Job
  sites : List Use
  modules : List Module

def Image.layout (x : Image) := TlsUse.layout x.sites x.job

def width (r : Record) := if r.kind == 36 then 16 else 8

def requests (x : Image) :=
  let m := x.layout.spots
  ordinaryRows x.job m ++ (relocations x.job x.sites).map (row m) ++ jumps x.job m

def prepare (soname : Name) (objects libs : List ByteArray)
    (now : Bool := false) (runpath : Option Name := none)
    (output : OutputOptions := {}) : Except String Image := do
  checkPath runpath
  let ms ← providers libs
  checkNames soname ms
  let files ← objects.indexed.mapM fun (i,b) => Batch.read objects i b true
  need (files.all fun f => f.parts.all fun p => !LinkObjects.isTls p.flags)
    "unexpected TLS definition in consumer"
  let offers := bindings ms
  need (files.all fun f => (Batch.globals f).all fun s =>
    s.kind != 6 || offers.any fun t => t.kind == 6 && t.name == s.name) "unresolved TLS import"
  let x ← Batch.assemble soname none none files [] [] {functions := offers}
  let us := x.imported
  need (!us.isEmpty && x.job.imports.all offers.contains) "expected only TLS imports"
  let j := reserve {x.job with now, runpath, output, needed := needed ms x.job} us
  let j ← FrameIndex.attach (layout us) j (files.flatMap Batch.ObjectFile.frames) x.bases
  return ⟨j,us,ms⟩

end LinkReference.Dynamic.TlsUse
