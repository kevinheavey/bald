import LinkReferenceDynamicTlsLocal

/-! A public TLS definition in a DSO can also be the target of a
named dynamic TLS relocation. Its symbol value is a module offset.
The loader still has to look it up in interposition order. -/
namespace LinkReference.Dynamic.TlsUse.Public
open Relr.Elf Relr.Mapping
open Relr.Dynamic (DynSym)

def Defined (x : Image) (b : ByteArray) (o : ObjectImage) (d : DynSym) :=
  let i := symbolIndex x.job d.name
  let s := TlsLocal.segment o
  d.info = 0x16 ∧ d.visibility = 0 ∧ 0 < d.shndx ∧ d.shndx < 0xff00 ∧
  o.raw[i]? = some d ∧ o.ver.entries[i]? = some none ∧
    ∃ e ∈ x.job.exports, e.name = d.name ∧ e.kind = 6 ∧ e.size > 0 ∧
      d.value+e.size ≤ s.memsz ∧
      ∃ a ∈ o.dir.ts.lookup 6, ∃ off ∈ mapRange o.dir.ss b.size (a+24*i) 24,
        number b (off+16) 8 = e.size

def Installed (x : Image) (b : ByteArray) (o : ObjectImage) :=
  (definitions o).map DynSym.name =
    (x.job.exports.filter (·.kind == 6)).map (·.name) ∧
  ((definitions o).isEmpty = false →
    Template b o ∧ (TlsLocal.segment o).vaddr = tlsBase x.layout.spots ∧
    ∀ d ∈ definitions o, Defined x b o d)

instance (x b o d) : Decidable (Defined x b o d) := by
  unfold Defined
  infer_instance

instance (x b o) : Decidable (Installed x b o) := by
  unfold Installed
  infer_instance

end LinkReference.Dynamic.TlsUse.Public
