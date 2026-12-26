import DriverSignedDisp
import DriverDataPagesBounds
import DriverDataPagesProtection

/-! Two live code fragments and two initialized data bytes. The field
can move within the caller, and either load can have unrelated contents. -/
namespace DriverDataPages
open Relr Relr.Dynamic.Place SystemLink SystemLink.Meaning DriverLoadPages
open LinkReference.Equivalence.DriverSignedDisp (pc checked)

/-- The reference image describes LOADs before any bytes are emitted.
Discard section rows, which are not program header fields. -/
def loadsOf (l : Layout) : List Load :=
  (l.segments.toList.filter (·.kind == 1)).map fun s =>
    ⟨s.addr,s.offset,s.load,s.flags,s.memsz,s.filesz,[]⟩

def Mapped (xs : List Load) (size : Nat) (l : Load) (a n off : Nat) : Prop :=
  Mapping.mapRange (xs.map segment) size a n = some off ∧
  ∀ p, a ≤ p → p < a+n → xs.filter (covers p) = [l]

/-- Both coordinates of both fragments are separated from data and
from one another. The RIP after the field uses a signed 32-bit delta. -/
structure Split (xs : List Load) (base size : Nat) (rx rw : Load)
    (caller len provider count field data : Nat) (delta : Int) : Prop where
  code : rx ∈ xs ∧ rx.flags = 5
  writable : rw ∈ xs ∧ rw.flags = 6
  rounded : high rx ≤ low rw
  callerMap : Mapped xs size rx caller len (caller-base)
  providerMap : Mapped xs size rx provider count (provider-base)
  fieldMap : Mapped xs size rx field 4 (field-base)
  first : Mapped xs size rw data 1 (data-base)
  second : Mapped xs size rw (data+1) 1 (data+1-base)
  addresses : caller+len ≤ provider ∧ provider+count ≤ data ∧ data < data+1
  offsets : caller-base+len ≤ provider-base ∧ provider-base+count ≤ data-base ∧
    data-base < data+1-base
  inCaller : caller ≤ field ∧ field+4 ≤ caller+len
  fitsPC32 : pc.holds delta = true
  target : signExtend 32 delta = delta ∧ (field : Int)+4+signExtend 32 delta = ↑(data+1)
  permissions : ∀ c : Case, Access c.view xs →
    c.view.allows 5 caller len = true ∧ c.view.allows 5 provider count = true ∧
    c.view.allows 6 data 2 = true ∧
    ∀ e, DriverStaticProtection.Writable c e → e.site+8 ≤ rx.v ∨ rx.v+rx.mem ≤ e.site

theorem Bounds.split {xs base size} (h : Bounds xs base size)
    {rx rw : Load} (rxm : rx ∈ xs) (rxf : rx.flags = 5)
    (rwm : rw ∈ xs) (rwf : rw.flags = 6) (asc : rx.v < rw.v)
    {caller len provider count field data : Nat}
    (start : rx.v ≤ caller) (atField : caller ≤ field) (fits : field+4 ≤ caller+len)
    (next : caller+len ≤ provider) (live : 0 < count) (stop : provider+count ≤ rx.v+rx.bytes)
    (first : rw.v ≤ data) (last : data+2 ≤ rw.v+rw.bytes)
    (reach : rw.v+rw.bytes ≤ rx.v+2^31) :
    Split xs base size rx rw caller len provider count field data
      ((data : Int)+1-(field+4)) := by
  have cr := h.rows rx rxm
  have dr := h.rows rw rwm
  have ce := extent rx
  have de := extent rw
  have order := apart h.ordered rxm rwm (by rintro rfl; omega)
  unfold before at order
  have gap : high rx ≤ low rw := by omega
  refine ⟨⟨rxm,rxf⟩,⟨rwm,rwf⟩,gap,h.span rxm (by omega) start (by omega),
    h.span rxm live (by omega) stop,h.span rxm (by decide) (by omega) (by omega),
    h.span rwm (by decide) first (by omega),h.span rwm (by decide) (by omega) (by omega),
    by omega,by omega,⟨atField,fits⟩,?_,?_,?_⟩
  · obtain ⟨same,ok⟩ := checked (x := (data : Int)+1-(field+4)) (by omega)
    rw [same] at ok
    exact ok.mpr (by omega)
  · simp only [signExtend,show (32 : Nat)-1 = 31 by decide,
      show (2 : Int)^31 = 2147483648 by decide,show (2 : Int)^32 = 4294967296 by decide]
    omega
  · intro c rows
    obtain ⟨exec,safe⟩ := rx_protected rows rxm rxf (by
      intro l m ne
      have sep := apart h.ordered m rxm ne
      have := extent l
      unfold before at sep
      omega)
    exact ⟨exec _ _ start (by omega),exec _ _ (by omega) (by omega),
      (allows_iff rows ..).mpr ⟨rw,rwm,by rw [rwf]; rfl,first,by omega⟩,safe⟩

#print axioms Bounds.split
end DriverDataPages
