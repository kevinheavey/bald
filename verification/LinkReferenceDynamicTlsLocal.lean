import LinkReferenceDynamicTlsLocalInput

/-! Reopen the local-dynamic library. Read the module index from
the load image, the helper from the version table, and each private
variable's initializer through PT_TLS. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Mapping
open Relr.Dynamic.PltX86 (disp fits slot)
open Relr.Dynamic.Runtime (Record records)
open TlsUse (loader resolverName)

def Image.placed (x : Image) := layout x.job

def requests (m : Map) : List Record :=
  [⟨addr m ".got",16,0,0,false⟩,⟨slot (bases m) 0,7,1,0,true⟩]

def Published (x : Image) (o : Relr.Dynamic.Mixed.Image) (h : Segment) :=
  let j := x.job
  let m := x.placed.spots
  o.dir.soname = j.soname ∧ o.dir.needed = [loader] ∧
  o.raw = expected j m ∧ o.ver.entries = j.versions.entries ∧
  o.raw[1]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
  o.ver.entries[1]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩) ∧
  j.jumps = [1] ∧ Relr.Dynamic.Lazy.eager policy o.dir.ts = j.now ∧
  SearchPath j o.src.bytes o.dir ∧
  (o.dir.ss.filter (·.kind == 7)) = [h] ∧ h.vaddr = tlsBase m ∧ h.filesz ≤ h.memsz ∧
  (h.filesz = 0 ∨ mapRange o.dir.ss o.src.bytes.size h.vaddr h.filesz = some h.offset) ∧
  ∀ p ∈ j.pieces, p.sec.kind ≠ 8 →
    mapRange o.dir.ss o.src.bytes.size (addr m p.label) p.content.length = some (addr m p.label)

instance (x : Image) (o : Relr.Dynamic.Mixed.Image) (h : Segment) : Decidable (Published x o h) := by
  unfold Published
  infer_instance

def Access.Installed (u : Access) (j : Job) (m : Map) (b : ByteArray) (h : Segment) :=
  let p := addr m ".text" + u.field
  if u.lookup then
    number b (p-3) 3 = 0x3d8d48 ∧ bytes b (p+4) = 0xe8 ∧
    fits (addr m ".got") (p+4) ∧ number b p 4 = disp (addr m ".got") (p+4) ∧ u.call ∈ j.calls
  else
    let v := u.offset m
    number b p 4 = v ∧ v < 2^31 ∧ v < h.memsz ∧
      (if v < h.filesz then bytes b (h.offset+v) else 0) = u.initial

def Installed (x : Image) (b : ByteArray) (h : Segment) :=
  let m := x.placed.spots
  number b (addr m ".got"+8) 8 = 0 ∧
  ∀ u ∈ x.accesses, u.Installed x.job m b h

instance (x : Image) (b : ByteArray) (h : Segment) : Decidable (Installed x b h) := by
  unfold Installed Access.Installed fits
  infer_instance

structure Certificate (x : Image) (b : ByteArray) where
  obj : Relr.Dynamic.Mixed.Image
  segment : Segment
  decoded : Relr.Dynamic.Mixed.image (x.job.root b) = .ok obj
  published : Published x obj segment
  present : x.placed.Present b
  protection : Protection.Matches x.job x.placed.spots b
  relocated : records obj = .ok (requests x.placed.spots)
  installed : Installed x b segment
  calls : Calls x.job x.placed.spots b
  frames : Frames.check x.job.ranges b true

def audit (x : Image) (b : ByteArray) : Except String (Certificate x b) := do
  match hd : Relr.Dynamic.Mixed.image (x.job.root b) with
  | .error e => throw e
  | .ok o =>
    let [h] := o.dir.ss.filter (·.kind == 7) | throw "expected one local PT_TLS"
    if pub : Published x o h then
      if ok : x.placed.Present b then
        let prot ← Protection.check x.job x.placed.spots b
        match rs : records o with
        | .error e => throw e
        | .ok actual =>
          if eq : actual = requests x.placed.spots then
            if valid : Installed x b h then
              if plt : Calls x.job x.placed.spots b then
                if frames : Frames.check x.job.ranges b true then
                  return ⟨o,h,hd,pub,ok,prot.down,by rw [rs,eq],valid,plt,frames⟩
                throw "invalid local TLS unwind index"
              throw "invalid local TLS PLT"
            throw "invalid local TLS instruction or initializer"
          throw "invalid local TLS relocation"
      throw "changed local TLS field"
    throw "invalid local TLS publication"

def link (x : Image) : Except String ByteArray := do
  let some b := x.placed.build | throw "invalid local TLS layout"
  let _ ← audit x b
  return b

end LinkReference.Dynamic.TlsLocal
