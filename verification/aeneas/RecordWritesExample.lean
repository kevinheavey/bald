import RecordWrites

/-! Two tables of one record each, which go to a section with room for them and eight bytes more. The section has the first one already, as after an earlier link. -/
open Aeneas Aeneas.Std Result bald_output_record_copy Relr.Dynamic.Extracted
namespace RecordWritesExample
open RecordWrites

/-- Records of 24 bytes. -/
def record (b : Std.U8) : Slice Std.U8 := .from (List.replicate 24 b) (by simp; scalar_tac)
def section_ : Slice Std.U8 := .from (List.replicate 24 1#u8++List.replicate 32 9#u8) (by simp; scalar_tac)

/-- **Both tables land one after the other**, and the bytes behind them stay. -/
theorem records_land : ∃ after, place write_pending [record 1#u8,record 2#u8] section_ = ok (some after) ∧
    after.val = List.replicate 24 1#u8++List.replicate 24 2#u8++List.replicate 8 9#u8 := by
  obtain ⟨r,run,is⟩ := runs_land write_pending write_pending_exact [record 1#u8,record 2#u8] section_
  have one : (record 1#u8).val = List.replicate 24 1#u8 := Slice.from_val _ _
  have two : (record 2#u8).val = List.replicate 24 2#u8 := Slice.from_val _ _
  have all : section_.val = List.replicate 24 1#u8++List.replicate 32 9#u8 := Slice.from_val _ _
  have runs : ([record 1#u8,record 2#u8] : List (Slice Std.U8)).flatMap Slice.val = List.replicate 24 1#u8++List.replicate 24 2#u8 := by
    simp only [List.flatMap_cons,List.flatMap_nil,one,two,List.append_nil]
  rw [runs,all,ite_eq_left (by decide)] at is
  obtain ⟨after,rfl,is⟩ := is
  exact ⟨after,run,is.trans (by decide)⟩

/-- The list of the two pieces, as an iterator. -/
def pieces : List (Option RecordCopy) := [some ⟨record 1#u8,record 1#u8⟩,some ⟨record 9#u8,record 2#u8⟩]
def next : List (Option RecordCopy) → Result (Option (Option RecordCopy) × List (Option RecordCopy))
  | [] => ok (none,[])
  | x :: xs => ok (some x,xs)
def walk : core.iter.traits.iterator.Iterator (List (Option RecordCopy)) (Option RecordCopy) := {next := next}
def asks : core.ops.function.Fn Unit RecordCopy Bool := ⟨⟨⟨fun _ p => p.is_pending⟩,fun f p => do let b ← p.is_pending; ok (b,f)⟩,fun _ p => p.is_pending⟩

/-- **Only the second table is still to be written.** -/
theorem second_waits : ∃ q, queue walk asks pieces 2#usize () = ok (some q) ∧ q.val = [⟨record 9#u8,record 2#u8⟩] := by
  have reads : IteratorStream.Reads walk.next pieces pieces := .cons rfl (.cons rfl (.nil rfl))
  obtain ⟨r,run,is⟩ := queue_exact walk asks () (fun p => decide (4096 < p.bytes.val.length ∨ p.bytes.val ≠ p.source.val)) pending_exact pieces pieces reads (by simp [pieces]; scalar_tac) 2#usize
  have size (b : Std.U8) : (record b).val = List.replicate 24 b := Slice.from_val _ _
  have some_ : kept (fun p : RecordCopy => decide (4096 < p.bytes.val.length ∨ p.bytes.val ≠ p.source.val)) pieces = some [⟨record 9#u8,record 2#u8⟩] := by
    simp [kept,pieces,size]
  rw [some_] at is
  obtain ⟨q,rfl,is⟩ := Option.map_eq_some_iff.mp is
  exact ⟨q,run,Option.some.inj is⟩

#print axioms records_land
#print axioms second_waits
end RecordWritesExample
