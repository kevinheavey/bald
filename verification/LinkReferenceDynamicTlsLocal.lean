import LinkReferenceDynamicTlsBatch

/-! Private, module-relative accesses in a shared TLS consumer. The
resolver is shared with imported GD calls. Only the first word of each
private tuple has a loader relocation. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Mapping
open Relr.Dynamic.PltX86 (disp fits)
open TlsUse (Image loader resolverName indexOf viaGot Safe privateSlot privateOffset)

def tuple (x : Image) (u : Access) :=
  addr x.layout.spots ".got" + privateOffset x.job x.sites x.localSites (privateSlot u)

def Access.value (u : Access) (m : Map) := TlsUse.privateValue m (privateSlot u)

def Access.Target (u : Access) (x : Image) (o : Relr.Dynamic.Mixed.Image) (b : ByteArray) :=
  let h := segment o
  let v := u.offset x.layout.spots
  v < h.memsz ∧ (if v < h.filesz then bytes b (h.offset+v) else 0) = u.initial

def Access.Installed (u : Access) (x : Image) (o : Relr.Dynamic.Mixed.Image) (b : ByteArray) :=
  let m := x.layout.spots
  let p := addr m ".text" + u.field
  let q := addr m ".text" + u.callField
  let i := indexOf x.job.imports resolverName
  Safe x o b.size p 4 ∧
  if u.lookup then
    (if u.gd then
      number b (p-4) 4 = 0x3d8d4866 ∧
      number b (p+4) 4 = (if viaGot u.callKind then 0x15ff4866 else 0xe8486666) ∧
      u.Target x o b
    else number b (p-3) 3 = 0x3d8d48) ∧
    fits (tuple x u) (p+4) ∧ number b p 4 = disp (tuple x u) (p+4) ∧
    number b (tuple x u+8) 8 = u.value m ∧ Safe x o b.size (tuple x u+8) 8 ∧
    (if viaGot u.callKind then bytes b (q-2) = 0xff ∧ bytes b (q-1) = 0x15 ∧
        u.indirect i ∈ x.job.fixups.indirect
      else bytes b (q-1) = 0xe8 ∧ u.call i ∈ x.job.calls)
  else
    let v := u.offset m
    number b p 4 = v ∧ v < 2^31 ∧ u.Target x o b

def Installed (x : Image) (b : ByteArray) (o : Relr.Dynamic.Mixed.Image) :=
  x.localSites.isEmpty = false →
  let h := segment o
  let i := indexOf x.job.imports resolverName
  o.dir.ss.filter (·.kind == 7) = [h] ∧ h.vaddr = tlsBase x.layout.spots ∧ h.filesz ≤ h.memsz ∧
  (h.filesz = 0 ∨ mapRange o.dir.ss b.size h.vaddr h.filesz = some h.offset) ∧
  o.raw[i]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
  o.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩) ∧
  ∀ u ∈ x.localSites, u.Installed x o b

instance (x b o) : Decidable (Installed x b o) := by
  unfold Installed Access.Installed Access.Target fits
  infer_instance

end LinkReference.Dynamic.TlsLocal
