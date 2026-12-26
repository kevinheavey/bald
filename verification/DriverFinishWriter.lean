import CoreLinkPatch
import LinkFinishRead

/-! The file effect of bald-output's BuildIdRequest and bald-output-build-id's
write_build_id. The cache and digest bookkeeping do not own mutable output.
For Hex and Uuid the payload is verbatim (even above BUILD_ID_LEN). For a
hash it is the selected digest slice. Its computation is outside this proof. -/
namespace DriverFinish
open LinkFinish Relr.Elf

/-- Section offset and own_start from bald-output-notes::note_offset,
and the bytes selected by the writer for this image. -/
structure Note where
  offset : Nat
  ownStart : Nat
  payload : ByteArray

def Note.descriptor (n : Note) := n.offset + n.ownStart + 16

/-- Missing metadata and SHT_NOBITS both give None after the driver's filter.
An out-of-bounds Rust slice cannot give a successful result. -/
def identify (request : Option Note) (b : ByteArray) : Option ByteArray :=
  match request with
  | none => some b
  | some n => (CoreLink.Patch.put b n.descriptor n.payload).toOption

/-- The ordinary dedicated note section. These are facts about the writer's
input only. The section directory, not the request, determines what the
equivalence permits changing. -/
structure Dedicated (b : ByteArray) (n : Note) (x : Image) (k : Nat) (r : Row) : Prop where
  read : Image.read b = .ok x
  file : x.file = b
  row : x.rows[k]? = some r
  allocated : r.allocated = true
  named : r.name = LinkEdit.ascii idName
  unique : ∀ i : Fin x.rows.size, x.rows[i.val].allocated = true →
    x.rows[i.val].name = LinkEdit.ascii idName → i.val = k
  kind : r.kind = 7
  start : r.start = n.offset
  first : n.ownStart = 0
  size : r.size = 16 + n.payload.size
  fits : r.start + r.size ≤ b.size
  owner : (Format.of b).number b r.start 4 = 4
  width : (Format.of b).number b (r.start+4) 4 = n.payload.size

variable {b : ByteArray} {n : Note} {x : Image} {k : Nat} {r : Row}

theorem Dedicated.located (h : Dedicated b n x k r) :
    x.identity = some (n.descriptor,n.payload.size) ∧ n.descriptor + n.payload.size ≤ b.size := by
  have pos : n.descriptor = r.start + 16 := by simp [Note.descriptor,h.first,h.start]
  rw [pos]
  have size := h.size
  have fits := h.fits
  refine ⟨identified h.file h.row h.allocated h.named ?_ h.kind (by omega) h.owner h.width ?_,by omega⟩
  · intro i s row alloc name
    obtain ⟨lt,row⟩ := Array.getElem?_eq_some_iff.mp row
    cases row
    exact h.unique ⟨i,lt⟩ alloc name
  · intro i lo hi
    omega

/-- The copy succeeds, writes the entire payload and preserves even bytes
after the cut and the ELF directory fields. -/
theorem copied (fits : n.descriptor + n.payload.size ≤ b.size) :
    ∃ out, identify (some n) b = some out ∧ out.size = b.size ∧
      out.extract n.descriptor (n.descriptor+n.payload.size) = n.payload ∧
      ∀ i, i < n.descriptor ∨ n.descriptor+n.payload.size ≤ i → out.data[i]? = b.data[i]? := by
  have put : CoreLink.Patch.put b n.descriptor n.payload =
      .ok (n.payload.copySlice 0 b n.descriptor n.payload.size) := ite_eq_left fits
  obtain ⟨size,_,inside,outside⟩ := CoreLink.Patch.put_exact put
  exact ⟨_,by rw [identify,put]; rfl,size,inside,outside⟩

theorem enabled (h : Dedicated b n x k r) :
    ∃ out, identify (some n) b = some out ∧ LinkFinish.Extends b out ∧
      out.extract n.descriptor (n.descriptor+n.payload.size) = n.payload := by
  obtain ⟨id,fits⟩ := h.located
  obtain ⟨out,run,_,inside,same⟩ := copied fits
  exact ⟨out,run,.stamped h.read id same,inside⟩

def Prepared (b : ByteArray) : Option Note → Prop
  | none => True
  | some n => ∃ x k r, Dedicated b n x k r

theorem success {request : Option Note} (h : Prepared b request) :
    ∃ out, identify request b = some out ∧ LinkFinish.Extends b out := by
  cases request with
  | none => exact ⟨b,rfl,.inl rfl⟩
  | some n =>
    obtain ⟨x,k,r,h⟩ := h
    obtain ⟨out,run,ext,_⟩ := enabled h
    exact ⟨out,run,ext⟩

#print axioms enabled
#print axioms success
end DriverFinish
