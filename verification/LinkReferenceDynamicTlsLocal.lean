import LinkReferenceDynamicTlsBatch

/-! Private, module-relative accesses in a shared TLS consumer. The
resolver is shared with imported GD calls. Only the private tuple's
first word has a loader relocation. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Mapping
open Relr.Dynamic.PltX86 (disp fits)
open TlsUse (Image loader resolverName indexOf viaGot Safe)

def segment (o : Relr.Dynamic.Mixed.Image) : Segment :=
  (o.dir.ss.find? (·.kind == 7)).getD ⟨0,0,0,0,0⟩

def tuple (x : Image) := addr x.layout.spots ".got" + TlsUse.moduleOffset x.job x.sites

def Access.Installed (u : Access) (x : Image) (o : Relr.Dynamic.Mixed.Image) (b : ByteArray) :=
  let m := x.layout.spots
  let p := addr m ".text" + u.field
  let i := indexOf x.job.imports resolverName
  let h := segment o
  Safe x o b.size p 4 ∧
  if u.lookup then
    number b (p-3) 3 = 0x3d8d48 ∧
    fits (tuple x) (p+4) ∧ number b p 4 = disp (tuple x) (p+4) ∧
    (if viaGot u.callKind then bytes b (p+4) = 0xff ∧ bytes b (p+5) = 0x15 ∧
        u.indirect i ∈ x.job.fixups.indirect
      else bytes b (p+4) = 0xe8 ∧ u.call i ∈ x.job.calls)
  else
    let v := u.offset m
    number b p 4 = v ∧ v < 2^31 ∧ v < h.memsz ∧
      (if v < h.filesz then bytes b (h.offset+v) else 0) = u.initial

def Installed (x : Image) (b : ByteArray) (o : Relr.Dynamic.Mixed.Image) :=
  x.localSites.isEmpty = false →
  let h := segment o
  let i := indexOf x.job.imports resolverName
  o.dir.ss.filter (·.kind == 7) = [h] ∧ h.vaddr = tlsBase x.layout.spots ∧ h.filesz ≤ h.memsz ∧
  (h.filesz = 0 ∨ mapRange o.dir.ss b.size h.vaddr h.filesz = some h.offset) ∧
  o.raw[i]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
  o.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩) ∧
  number b (tuple x+8) 8 = 0 ∧ Safe x o b.size (tuple x+8) 8 ∧
  ∀ u ∈ x.localSites, u.Installed x o b

instance (x b o) : Decidable (Installed x b o) := by
  unfold Installed Access.Installed fits
  infer_instance

end LinkReference.Dynamic.TlsLocal
