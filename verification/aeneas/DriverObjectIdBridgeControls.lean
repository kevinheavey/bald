import ObjectWitness
import DriverObjectIdBridgeRows
import GroupErrors
import ReturnsGroups

/-! Boundary controls for the four-section object in
crates/bald-input-parse/tests/groups.rs. Section zero has a header but
cannot be a group member. The last member is 3, not the count 4. -/
open Aeneas Aeneas.Std Result
namespace bald_input_parse.DriverObjectIdBridge
open bald_input_parse_groups

/-- Characterize the actual wrapping subtraction test, including its
return, so invalid words cannot pass by divergence. -/
theorem member_test {l : Slice Std.U32} {n : Std.Usize} (pos : 1 ≤ n.val) (few : n.val < 2^32) :
    missing_member l n = ok false ↔ ∀ x ∈ l.val, 1 ≤ x.val ∧ x.val < n.val := by
  refine ⟨missing_ok pos few,fun valid => ?_⟩
  obtain ⟨b,run⟩ := missing_returns (l := l) pos
  cases b with
  | false => exact run
  | true =>
    obtain ⟨_,x,here,bad⟩ := missing_yes pos few run
    have := valid x (List.mem_of_getElem? here)
    omega

private def one (x : Std.U32) : Slice Std.U32 := Slice.from [x] (by simp; scalar_tac)

private theorem check_one (x : Std.U32) :
    missing_member (one x) 4#usize = ok (decide (x.val = 0 ∨ 4 ≤ x.val)) := by
  have pos : 1 ≤ (4#usize : Std.Usize).val := by simp
  have few : (4#usize : Std.Usize).val < 2^32 := by simp
  have iff_ := member_test (l := one x) pos few
  have val : (one x).val = [x] := Slice.from_val _ _
  rw [val,List.forall_mem_singleton] at iff_
  obtain ⟨b,run⟩ := missing_returns (l := one x) pos
  rw [run] at iff_ ⊢
  have four : (4#usize : Std.Usize).val = 4 := by simp
  rw [four] at iff_
  cases b <;> simp at iff_ ⊢ <;> omega

theorem member_controls :
    missing_member (one 1#u32) 4#usize = ok false ∧
    missing_member (one 3#u32) 4#usize = ok false ∧
    missing_member (one 0#u32) 4#usize = ok true ∧
    missing_member (one 4#u32) 4#usize = ok true ∧
    missing_member (one 4294967295#u32) 4#usize = ok true := by
  simp [check_one]

theorem index_controls :
    (∃ id, Converts 0 id) ∧ (∃ id, Converts 1 id) ∧ (∃ id, Converts 3 id) ∧
    (∃ id, Converts 4294967295 id) ∧ (¬ ∃ id, Converts (2^32) id) ∧
    ¬ ∃ id, Converts 1 id ∧ Converts 3 id := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa using convert (i := 0#usize) (by simp)
  · simpa using convert (i := 1#usize) (by simp)
  · simpa using convert (i := 3#usize) (by simp)
  · simpa using convert (i := 4294967295#usize) (by simp)
  · rintro ⟨id,h⟩
    have lt : id.val < 2^32 := id.hBounds
    rw [h.value] at lt
    exact Nat.lt_irrefl _ lt
  · rintro ⟨_,h,k⟩
    exact absurd (h.value.symm.trans k.value) (by decide)

open ParseRun LinkBytes Sample in
/-- Observe the real GNU assembler sample at the parse_headers call
inside object_file. This does not require the optional result to be some. -/
theorem sample_boundaries (wide : System.Platform.numBits = 64) (par : bald_par.Par) :
    ∃ (d : Slice Std.U8) (hs : bald_input_parse_tables.Headers), d.val = sample ∧
      bald_input_parse_tables.parse_headers (σ := World) par storage (toStr "t.o") d = ok (.Ok hs) ∧
      hs.sections.val.length = 8 ∧
      (∃ id, AtSection hs.sections sampleInfo 0 id) ∧
      (∃ id, AtSection hs.sections sampleInfo 1 id) ∧
      (∃ id, AtSection hs.sections sampleInfo 7 id) ∧
      (¬ ∃ id, AtSection hs.sections sampleInfo 8 id) := by
  obtain ⟨d,o,val,h⟩ := sample_accepted wide par
  unfold object_file at h
  peel h with b _b
  skip h with _b
  peel h with owner _owner
  peel h with hashing _hash
  peel h with keys _keys
  peel h with r parse
  pass h with hs e
  subst e
  have read : Relr.Elf.Objects.readInfoAs 8 1 (bytes d.val) = .ok sampleInfo := by rw [val]; exact sample_info
  have head := (header_of read).1
  have headers := headers_ok layouts
    ⟨head.elf64,head.little,head.machine,(by have := head.start; omega),head.count.ne'⟩ parse
  obtain ⟨count,rows⟩ := rows_agree headers (LinkObjects.tables read)
  have eight : hs.sections.val.length = 8 := count
  have good (k : Nat) (lt : k < 8) : ∃ id, AtSection hs.sections sampleInfo k id := by
    have here := List.getElem?_eq_getElem (show k < hs.sections.val.length by omega)
    obtain ⟨s,get,index,row⟩ := rows k _ here
    obtain ⟨i,v⟩ : ∃ i : Std.Usize, i.val = k :=
      ⟨Std.UScalar.ofNatCore k (by scalar_tac),Std.UScalar.ofNatCore_val_eq _⟩
    obtain ⟨id,conv⟩ := convert (i := i) (by omega)
    rw [v] at conv
    exact ⟨id,at_row conv here (.inl rfl) get index row⟩
  refine ⟨d,hs,val,parse,eight,good _ (by decide),good _ (by decide),good _ (by decide),?_⟩
  rintro ⟨_,_,_,_,_,_,_,get,_⟩
  rw [Array.getElem?_eq_none (by decide : sampleInfo.sections.size ≤ 8)] at get
  cases get

#print axioms sample_boundaries
#print axioms member_test
#print axioms member_controls
#print axioms index_controls
end bald_input_parse.DriverObjectIdBridge
