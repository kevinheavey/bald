import LinkReferenceDynamicTlsLocal

/-! Verify each symbol-free TPOFF64 and TLSDESC request against the
code bytes, the assigned GOT cell and the physical PT_TLS. A GNU2
module-base access keeps its DTPOFF32 field separate. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf
open Relr.Dynamic.PltX86 (disp fits)
open Relr.Dynamic.Runtime (Record)
open TlsUse (Image Safe privateValue staticOffset)

def StaticAccess.offset (u : StaticAccess) (m : Map) := privateValue m u.key.target

def StaticAccess.cell (u : StaticAccess) (x : Image) :=
  addr x.layout.spots ".got" + staticOffset x.job x.sites x.localSites x.staticSites u.key

def StaticAccess.row (u : StaticAccess) (x : Image) : Record :=
  ⟨u.cell x,u.key.kind,0,u.offset x.layout.spots,false⟩

def StaticAccess.Installed (u : StaticAccess) (x : Image) (o : Relr.Dynamic.Mixed.Image) (b : ByteArray) :=
  let m := x.layout.spots
  let p := addr m ".text" + u.field
  let h := segment o
  let v := u.offset m
  v < h.memsz ∧
  (if u.key.target.isSome then (if v < h.filesz then bytes b (h.offset+v) else 0) = u.initial
   else u.key.form = .desc ∧ v = 0) ∧
  Safe x o b.size p 4 ∧
  if u.direct then
    number b p 4 = v ∧ v < 2^31
  else
    Safe x o b.size (p-3) (if u.key.form == .desc then 9 else 7) ∧
    Relr.Store.read (bytes b) (p-3) 3 = u.before ∧
    Relr.Store.read (bytes b) (p+4) u.after.length = u.after ∧
    fits (u.cell x) (p+4) ∧ number b p 4 = disp (u.cell x) (p+4) ∧
    (u.key.form = .ie → ((o.dir.ts.lookup 30).getD 0).testBit 4 = true)

def StaticInstalled (x : Image) (b : ByteArray) (o : Relr.Dynamic.Mixed.Image) :=
  x.staticSites.isEmpty = false →
    TlsUse.Public.Template b o ∧ (segment o).vaddr = tlsBase x.layout.spots ∧
    ∀ u ∈ x.staticSites, u.Installed x o b

instance (x b o) : Decidable (StaticInstalled x b o) := by
  unfold StaticInstalled StaticAccess.Installed fits
  infer_instance

end LinkReference.Dynamic.TlsLocal
