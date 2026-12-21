import LinkReferenceDynamicTlsUse
import LinkReferenceInput

/-! One x86-64 PIC consumer, with its direct TLS providers supplied in
lookup order. Keep the real symbol indices and use the ordinary PLT
writer for __tls_get_addr. The runtime reader independently checks all
GOT and PLT relocations, including the writable destination extents. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Tls (Module provider)
open Relr.Dynamic.Runtime (Record records)
open Relr.Dynamic.PltX86 (disp fits)

structure Image where
  job : Job
  sites : List Use
  modules : List Module

def Image.layout (x : Image) := planWith (relocations x.sites) x.job

def target (m : Map) (us : List Use) (s : Slot) := addr m ".got"+offsetOf us s
def field (m : Map) (u : Use) := addr m ".text"+u.field

/-- Supply a witness placement to the leaf reader. Runtime module IDs
and offsets are deliberately absent from the output instructions. -/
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

def prepare (soname : Name) (b : ByteArray) (f : FileInfo) (libs : List ByteArray)
    (now : Bool := false) (runpath : Option Name := none)
    (output : OutputOptions := {}) : Except String Image := do
  checkPath runpath
  inspectSections b f
  let md ← LinkObjects.metadata 0 b .runtime f
  let (parts,frames,tables) ← contributions b f md
  let [code] := parts | throw "expected one TLS consumer contribution"
  let [t] := tables | throw "expected one TLS access table"
  need (code.label == ".text") "expected TLS consumer code"
  let syms := f.symbols.toList
  let globals := syms.filter fun s => s.binding != 0
  need (globals.all (fun s => s.binding == 1 && s.other == 0 && !s.name.contains 64) &&
    decide (globals.map Objects.Symbol.name).Nodup) "expected distinct strong unversioned names"
  let (undefs,defs) := globals.partition (·.sect == 0)
  need (!defs.isEmpty && defs.all fun s => s.sect == code.sec.index && s.kind == 2 &&
    s.value < code.sec.size) "expected function exports"
  let helper := syms.findIdx fun s => s.name == resolverName && s.sect == 0 && s.binding == 1
  let us ← uses b f code.sec t (if helper < syms.length then helper else 0)
  let ns := names us
  for s in undefs do
    need ((s.kind == 6 && s.name != resolverName && ns.contains s.name) || (s.value == 0 && s.size == 0 &&
      ((s.name == resolverName && (s.kind == 2 || s.kind == 0)) ||
       (s.name == ascii "_GLOBAL_OFFSET_TABLE_" && s.kind == 0)))) "unexpected TLS import"
  let ms ← providers libs
  let needed := ms.map Module.name
  need (!soname.isEmpty && !soname.contains 0 && !soname.contains 47 && soname != loader &&
    decide ((soname::needed).Nodup)) "invalid or repeated TLS SONAME"
  let bindings ← ns.mapM fun n => do
    let some owner := ms.find? (fun m => m.defs.any (·.name == n)) | throw "unresolved TLS import"
    pure (Import.mk n 6 owner.name none)
  let gd := !(calls us).isEmpty
  let imports := bindings ++ if gd then [service] else []
  let deps := needed ++ if gd then [loader] else []
  let size := bytesFor (slots us)
  let got : Piece := ⟨".got",⟨0,1,3,0,size,0,0,0⟩,8,List.replicate size 0⟩
  let j : Job :=
    {soname, pieces := [code,got], exports := defs.map (⟨·,none,false⟩),
     imports, calls := calls us, needed := deps, now, runpath, output}
  let layout := planWith (relocations us)
  let j ← FrameIndex.attach layout j frames fun m => [⟨code.sec.index,addr m ".text",addr m ".text"⟩]
  let m := (layout j).spots
  let ws := us.map fun u =>
    Relr.FileHistory.word 4 false u.field (disp (target m us u.slot) (field m u+4))
  let content := Relr.Store.read (Relr.Store.queue (fun i => code.content.getD i 0) ws) 0 code.sec.size
  let pieces := j.pieces.map fun p => if p.label == ".text" then {p with content} else p
  return ⟨{j with pieces},us,ms⟩

def row (m : Map) (r : Rela) : Record := ⟨addr m r.label+r.offset,r.kind,r.sym,r.addend,false⟩

def requests (x : Image) :=
  let m := x.layout.spots
  (relocations x.sites).map (row m) ++ x.job.jumps.indexed.map fun (i,sym) =>
    Record.mk (Relr.Dynamic.PltX86.slot (bases m) i) 7 sym 0 true

def Publishes (x : Image) (o : Relr.Dynamic.Mixed.Image) :=
  let j := x.job
  let m := x.layout.spots
  o.dir.soname = j.soname ∧ o.dir.needed = j.needed ∧
  o.raw = ((symbols j m).map fun s => ⟨s.name,s.info,0,s.shndx,s.value⟩) ∧
  o.ver.entries = j.versions.entries ∧
  Relr.Dynamic.Lazy.eager policy o.dir.ts = j.now ∧
  j.calls = calls x.sites ∧
  j.needed = x.modules.map Module.name ++ (if j.calls.isEmpty then [] else [loader]) ∧
  (j.calls ≠ [] →
    o.raw[(names x.sites).length+1]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
    o.ver.entries[(names x.sites).length+1]? =
      some (some ⟨ascii "GLIBC_2.3",false,some loader⟩)) ∧
  SearchPath j o.src.bytes o.dir ∧
  (∀ p ∈ j.pieces, Relr.Mapping.mapRange o.dir.ss o.src.bytes.size
    (addr m p.label) p.content.length = some (addr m p.label)) ∧
  ∀ n ∈ names x.sites, (Relr.Dynamic.Tls.lookup x.modules n).isSome = true ∧
    o.raw[(names x.sites).idxOf n+1]? = some ⟨n,0x16,0,0,0⟩

instance (x : Image) (o : Relr.Dynamic.Mixed.Image) : Decidable (Publishes x o) := by
  unfold Publishes
  infer_instance

def Accesses (x : Image) (b : ByteArray) :=
  let m := x.layout.spots
  ∀ u ∈ x.sites, fits (target m x.sites u.slot) (field m u+4) ∧
    number b (field m u) 4 = disp (target m x.sites u.slot) (field m u+4)

instance (x : Image) (b : ByteArray) : Decidable (Accesses x b) := by
  unfold Accesses fits
  infer_instance

structure Certificate (x : Image) (b : ByteArray) where
  obj : Relr.Dynamic.Mixed.Image
  decoded : Relr.Dynamic.Mixed.image (x.job.root b) = .ok obj
  published : Publishes x obj
  present : x.layout.Present b
  protection : Protection.Matches x.job x.layout.spots b
  relocated : records obj = .ok (requests x)
  accesses : Accesses x b
  calls : Calls x.job x.layout.spots b
  frames : Frames.check x.job.ranges b true

def audit (x : Image) (b : ByteArray) : Except String (Certificate x b) := do
  match h : Relr.Dynamic.Mixed.image (x.job.root b) with
  | .error e => throw e
  | .ok o =>
    if pub : Publishes x o then
      if ok : x.layout.Present b then
        let prot ← Protection.check x.job x.layout.spots b
        match rs : records o with
        | .error e => throw e
        | .ok actual =>
          if same : actual = requests x then
            if sites : Accesses x b then
              if plt : Calls x.job x.layout.spots b then
                if frames : Frames.check x.job.ranges b true then
                  return ⟨o,h,pub,ok,prot.down,by rw [rs,same],sites,plt,frames⟩
                throw "invalid TLS consumer unwind table"
              throw "invalid TLS resolver PLT"
            throw "invalid TLS instruction field"
          throw "wrong dynamic TLS relocations"
      throw "changed TLS consumer fields"
    throw "wrong TLS consumer publication"

def link (x : Image) : Except String ByteArray := do
  let some b := x.layout.build | throw "invalid TLS consumer layout"
  let _ ← audit x b
  return b

end LinkReference.Dynamic.TlsUse
