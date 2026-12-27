import HeaderClaims
import LayoutImages

/-! Stage 89 facts on the same output vector as the layout pass.
The no-note case here concerns program-header rows. The independent
note writer and section-header directory have their own inputs. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderRows
open HeaderStage HeaderImage
set_option maxHeartbeats 1200000

/-- No synthetic program header borrows an output section in this pass. -/
structure Plain (l : Layout) : Prop where
  property : l.gnu_property_sec = none
  frame : l.eh_hdr_sec = none
  sframe : l.sframe_sec = none
  unbound : HeaderRows.nodes l = 0
  notes : l.note_segments.val = []
  tls : l.tls = none
  relro : l.relro = none

variable {l : Layout} {a : BaldStage.Addresses} {n : Nat}

theorem Plain.noNode (h : Plain l) (x) (m : x ∈ l.outsecs.val) :
    ¬ HeaderRows.bound l.paged x := by
  intro bound
  have empty := List.length_eq_zero_iff.mp h.unbound
  have mem := List.mem_filter.mpr ⟨m,bound⟩
  rw [empty] at mem
  exact List.not_mem_nil mem

theorem Plain.rowed (h : Plain l) (outputs : a.outputs = l.outsecs.val.map LayoutRows.out) :
    Rowed l a n := by
  refine ⟨?_,?_,fun x m b => (h.noNode x m b).elim,?_,?_,?_⟩
  · intro k x e
    exact ⟨LayoutRows.out x,by rw [outputs,List.getElem?_map,e]; rfl,rfl,rfl,rfl,rfl⟩
  · simp [h.property,h.frame,h.sframe]
  · simp [h.notes]
  · simp [h.tls]
  · simp [h.relro]

theorem Plain.fits (h : Plain l) (room : 64 + 56 * l.phnum.val ≤ n) :
    HeaderRows.Fits l n := by
  refine ⟨room,?_,fun x m b => (h.noNode x m b).elim,?_,?_,?_⟩
  · simp [h.property,h.frame,h.sframe]
  · simp [h.notes]
  · simp [h.tls]
  · simp [h.relro]

/-- Order, including repeated permission classes, from the translated
writer's classification relation. Does not require a read of any file. -/
theorem ordered {rs : List HeaderRows.Phdr} (d : Described l a)
    (k : HeaderKinds.Kinds l rs) :
    (HeaderKinds.of 1 rs).map HeaderRead.program = a.loads := by
  have rel := k.loads
  unfold BaldStage.Addresses.loads
  rw [d.segments,List.map_map]
  generalize l.segments.val = ss at rel
  generalize HeaderKinds.of 1 rs = hs at rel
  induction rel with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons,List.map_cons,ih,HeaderStage.load_row d r]; rfl

/-- All facts refer to the one returned vector. -/
structure Emitted (l : Layout) (a : BaldStage.Addresses) (rs : alloc.vec.Vec HeaderRows.Phdr) : Prop where
  call : bald_output_program_headers.program_headers l = ok (.Ok rs)
  plain : Plain l
  outputs : a.outputs = l.outsecs.val.map LayoutRows.out
  described : Described l a
  table : HeaderRows.Table l rs.val
  length : rs.val.length = l.phnum.val
  loads : (HeaderKinds.of 1 rs.val).map HeaderRead.program = a.loads
  count : l.phnum.val = 4
  permissions : a.loads.map (·.flags) = [4,5,6]
  extent : ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ a.finish

variable {rs : alloc.vec.Vec HeaderRows.Phdr}

theorem Emitted.rowed (h : Emitted l a rs) : Rowed l a n :=
  h.plain.rowed h.outputs

theorem Emitted.bounds (h : Emitted l a rs) (heads : a.headers ≤ n) (end_ : a.finish ≤ n) :
    ∀ r ∈ rs.val, r.p_offset.val + r.p_filesz.val ≤ n :=
  HeaderStage.inside h.described h.table (h.plain.fits (h.described.headers.trans heads))
    (fun g m => (h.extent g m).trans end_)

theorem Emitted.within {w : Work} (h : Emitted w.layout a rs)
    (heads : a.headers ≤ n) (end_ : a.finish ≤ n) : Within w n := by
  intro v made
  obtain rfl : v = rs := by simpa using made.symm.trans h.call
  exact h.bounds heads end_

#print axioms Plain.noNode
#print axioms Plain.rowed
#print axioms Plain.fits
#print axioms ordered
#print axioms Emitted.rowed
#print axioms Emitted.bounds
#print axioms Emitted.within
end DriverHeaderRows
