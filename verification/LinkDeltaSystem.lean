import LinkDeltaHistory
import SystemLink

/-! Update an earlier output of the system link stages. The new file is
planned from the current inputs alone. Only the fields that differ
from the old file are stored. -/
namespace LinkDelta
open Relr Relr.Elf Relr.Store LinkReference

private theorem pieces_from (stride o : Nat) (bs : List Nat) :
    ∀ w ∈ pieces stride o bs, o ≤ w.offset ∧ ∀ x ∈ w.bytes, x ∈ bs := by
  rw [pieces]
  split
  · simp
  split
  · simp
  · intro w m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨Nat.le_refl _,fun x h => List.mem_of_mem_take h⟩
    · obtain ⟨low,inside⟩ := pieces_from stride (o+stride) (bs.drop stride) w m
      exact ⟨by omega,fun x h => List.mem_of_mem_drop (inside x h)⟩
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

private theorem pieces_apart (stride o : Nat) (bs : List Nat) :
    (pieces stride o bs).Pairwise Apart := by
  rw [pieces]
  split
  · simp
  split
  · simp
  · refine List.pairwise_cons.mpr ⟨fun w m => .inl ?_,pieces_apart ..⟩
    have low := (pieces_from _ _ _ w m).1
    simp only [stop,List.length_take]
    omega
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

/-- Like pieces, but with a known count instead of a length to measure at each step. -/
private def chunks : Nat → Nat → List Nat → List Write
  | 0, o, bs => [⟨o,bs⟩]
  | n+1, o, bs => ⟨o,bs.take 64⟩ :: chunks n (o+64) (bs.drop 64)

private theorem chunks_pieces (n o : Nat) (bs : List Nat) (low : 64*n < bs.length)
    (high : bs.length ≤ 64*(n+1)) : chunks n o bs = pieces 64 o bs := by
  have some : bs.isEmpty = false := by cases bs <;> simp_all
  induction n generalizing o bs with
  | zero => rw [pieces,chunks,some,ite_eq_right (by decide),ite_eq_left (.inr (by omega))]
  | succ n ih =>
    have more : (bs.drop 64).length = bs.length-64 := List.length_drop
    rw [pieces,chunks,ih (o+64) (bs.drop 64) (by omega) (by omega)
      (by rw [← Bool.not_eq_true,List.isEmpty_iff_length_eq_zero]; omega)]
    rw [some,ite_eq_right (by decide),ite_eq_right (show ¬(64 = 0 ∨ bs.length ≤ 64) by omega)]

/-- A complete file as fields of up to 64 bytes. -/
def whole (b : ByteArray) : List Write :=
  if b.size = 0 then [] else chunks ((b.size-1)/64) 0 (b.data.toList.map (·.toNat))

private theorem whole_eq (b : ByteArray) : whole b = pieces 64 0 (b.data.toList.map (·.toNat)) := by
  have len : (b.data.toList.map (·.toNat)).length = b.size := by simp
  unfold whole
  split
  · rename_i none
    rw [List.length_eq_zero_iff.mp (len.trans none)]
    simp [pieces]
  · exact chunks_pieces _ _ _ (by omega) (by omega)

private theorem whole_apart (b : ByteArray) : (whole b).Pairwise Apart :=
  whole_eq b ▸ pieces_apart ..

private theorem whole_fits (b : ByteArray) : Fits b.size (whole b) := by
  intro w m
  rw [whole_eq] at m
  refine ⟨pieces_bound 64 0 b.size _ (by simp) w m,fun x h => ?_⟩
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ((pieces_from _ _ _ w m).2 x h)
  exact u.toNat_lt

/-- Whatever the old file holds, the update ends with the new one. -/
theorem patch_whole (old b : ByteArray) : (patch old b.size (whole b)).run old = some b := by
  rw [patch_exact old (whole_apart b) (whole_fits b)]
  obtain ⟨c,ok⟩ := ByteStore.batchTotal (Cell.zero b.size) (whole b) (by rw [Cell.size_zero]; exact whole_fits b)
  obtain ⟨size,eq⟩ := ByteStore.batchExact _ _ _ ok
  rw [Cell.size_zero] at size
  rw [ok]
  refine congrArg some (ByteArray.ext_getElem size fun i hi hi' => UInt8.toNat_inj.mp ?_)
  have same : bytes c i = bytes b i := by
    rw [eq,last_byte,whole_eq,pieces_events]
    simp [events,hit,bytes,hi',ByteArray.get]
  simpa only [bytes,dite_eq_left hi,dite_eq_left hi'] using! same

/-- No store is needed exactly when resizing alone gives the new file. -/
theorem patch_whole_null (old b : ByteArray) :
    (patch old b.size (whole b)).writes = [] ↔ resize old b.size = b := by
  rw [patch_null old (whole_apart b) (whole_fits b),
    ← patch_exact old (whole_apart b) (whole_fits b),patch_whole,Option.some.injEq]
  exact eq_comm

namespace System
open SystemLink

def repair : Repair Unit Image := fun s x => do
  let b ← x.write
  finish s (some (patch s.input b.size (whole b))) () "invalid update" fun b => (x.audit b).map fun _ => ()

/-- An update gives the same file or error as a link from nothing. The
file passes the same audit. -/
theorem exact_repair : Equivalent repair Image.emit := by
  intro s x
  unfold repair Image.emit
  cases x.write with
  | error => rfl
  | ok b =>
    refine (finish_exact s (some (patch s.input b.size (whole b))) _ _ _ (some b)
      (patch_whole s.input b)).trans ?_
    simp only [Bind.bind,Except.bind]
    cases x.audit b <;> rfl

/-- This holds after any sequence of edits. A failed one leaves the last
file in place. -/
theorem edits (s : State Unit) (xs : List Image) :
    (run repair s xs).1 = xs.map Image.emit ∧
    (run repair s xs).2.file = (xs.map Image.emit).foldl visible s.file :=
  history exact_repair s xs

end System
end LinkDelta
