import MachoOpcodeWrite
import MachoOctets

/-! The stream of opcodes that Bald writes for the pointers to slide. -/
open Aeneas Aeneas.Std Result bald_macho_dyld bald_macho_dyld.bald_macho_opcodes SharedTypes.bald_macho_opcodes LinkBytes MachoOpcodeWrite
open CoreLink (single putUnsigned putSigned)
open _root_.Aeneas.Std.core.result.Result (Ok Err)
namespace MachoOpcodeRebase
set_option linter.unusedSimpArgs false

def zeros (n : Nat) : ByteArray := bytes (List.replicate n 0#u8)

theorem zeros_size (n : Nat) : (zeros n).size = n := by simp [zeros]

/-- `s` and fewer than eight zeros are appended, up to a multiple of eight bytes. -/
def Ends (out : Buffer) (s : ByteArray) (action : Result (core.result.Result Unit Unencodable × Buffer)) : Prop :=
  out.val.length + s.size + 8 ≤ Std.Usize.max →
    ∃ w n, action = ok (Ok (),w) ∧ n < 8 ∧ w.val.length % 8 = 0 ∧ bytes w.val = bytes out.val ++ s ++ zeros n

theorem Ends.after {out w : Buffer} {s t : ByteArray} {r : Result (core.result.Result Unit Unencodable × Buffer)}
    (wrote : bytes w.val = bytes out.val ++ s) (h : Ends w t r) : Ends out (s ++ t) r := by
  intro room
  rw [ByteArray.size_append] at room
  obtain ⟨z,n,run,few,full,rest⟩ := h (by have := grown wrote; omega)
  exact ⟨z,n,run,few,full,by rw [rest,wrote]; simp [ByteArray.append_assoc]⟩

theorem pad (out : Buffer) (room : out.val.length + 7 ≤ Std.Usize.max) :
    ∃ w n, bald_macho_opcodes.pad out = ok w ∧ n < 8 ∧ w.val.length % 8 = 0 ∧ bytes w.val = bytes out.val ++ zeros n := by
  have up : UScalar.roundUp out.val.length 8 = 8 * ((out.val.length + 7) / 8) := by simp [UScalar.roundUp]
  unfold bald_macho_opcodes.pad core.num.Usize.next_multiple_of UScalar.next_multiple_of
  have spec := UScalar.checked_next_multiple_of_spec (alloc.vec.Vec.len out) 8#usize
  cases e : UScalar.checked_next_multiple_of (alloc.vec.Vec.len out) 8#usize with
  | none =>
    rw [e] at spec
    have : (alloc.vec.Vec.len out).val = out.val.length := by simp
    rcases spec with h | h
    · simp at h
    · rw [this] at h
      have : (8#usize).val = 8 := rfl
      rw [this,up] at h
      have : UScalar.max .Usize = Std.Usize.max := by simp [UScalar.max,Std.Usize.max,Std.Usize.numBits_def]
      omega
  | some n =>
    rw [e] at spec
    have n1 : n.val = 8 * ((out.val.length + 7) / 8) := by simpa [up] using spec.2
    obtain ⟨w,h1,h2⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 out n 0#u8 rfl)
    have h3 : w.val = out.val ++ List.replicate (n.val - out.val.length) 0#u8 := by
      rw [h2]; simp only [List.resize]; rw [ite_eq_left (Nat.zero_le _),List.take_of_length_le (by omega)]
    refine ⟨w,n.val-out.val.length,by simpa [e] using h1,by omega,?_,by rw [h3,bytes_append]; rfl⟩
    rw [h3,List.length_append,List.length_replicate]; omega

theorem plus {x y : Std.U64} (h : x.val + y.val ≤ Std.U64.max) :
    ∃ z : Std.U64, z.val = x.val + y.val ∧ x + y = ok z ∧ Std.U64.wrapping_add x y = z := by
  obtain ⟨z,run,e⟩ := Straight.result (Std.U64.add_spec (x := x) (y := y) h)
  refine ⟨z,e,run,?_⟩
  apply UScalar.eq_of_val_eq
  rw [Std.U64.wrapping_add_val_eq,e]
  apply Nat.mod_eq_of_lt
  have := z.hBounds
  rw [e] at this; rwa [UScalar.size_def]

/-- Slide `count` pointers one after another. -/
def run (count : Nat) : ByteArray := if count ≤ 15 then op 5 count else op 6 0 ++ putUnsigned count

/-- The opcodes for `l`, after `pending` pointers which end at `next` in `segment`. -/
def runs (stride : Nat) : List Rebase → Nat → Nat → Nat → ByteArray
  | [], _, _, pending => run pending
  | r :: l, segment, next, pending =>
    if r.seg.val = segment ∧ r.seg_off.val = next then runs stride l segment (next+stride) (pending+1)
    else run pending ++ (place 2 r.seg.val r.seg_off.val ++ runs stride l r.seg.val (r.seg_off.val+stride) 1)

/-- The whole stream, without the padding. -/
def stream (stride : Nat) (first : Rebase) (rest : List Rebase) : ByteArray :=
  op 1 1 ++ (place 2 first.seg.val first.seg_off.val ++
    (runs stride rest first.seg.val (first.seg_off.val+stride) 1 ++ op 0 0))

theorem put_run (out : Buffer) (count : Std.U64) : Puts out (run count.val) (bald_macho_opcodes.put_run out count) := by
  unfold bald_macho_opcodes.put_run run
  by_cases few : count.val ≤ 15
  · rw [ite_eq_left few,ite_eq_left (by scalar_tac)]
    simp only [lift,bind_ok]
    have low : (UScalar.cast .U8 count).val = count.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    exact put out 5 count.val (by rw [← low]; exact low_bits _ _ 5 (by simp [bald_macho_types.REBASE_OPCODE_DO_REBASE_IMM_TIMES]) (by omega))
  · rw [ite_eq_right few,ite_eq_right (by scalar_tac)]
    exact (put out 6 0 (by simp [bald_macho_types.REBASE_OPCODE_DO_REBASE_ULEB_TIMES])).bind fun w => number w count

theorem put_next_run (out : Buffer) (count : Std.U64) {r : Rebase} (few : r.seg.val ≤ 15) :
    Takes out (run count.val ++ place 2 r.seg.val r.seg_off.val) (bald_macho_opcodes.put_next_run out count r) := by
  have apart : Takes out (run count.val ++ place 2 r.seg.val r.seg_off.val) (do
      let w ← bald_macho_opcodes.put_run out count
      bald_macho_opcodes.put_place w bald_macho_types.REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB r.seg r.seg_off) :=
    Takes.after (put_run out count) fun w => put_place (by simp [bald_macho_types.REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB]) few
  unfold bald_macho_opcodes.put_next_run
  simp only [bald_macho_ids.OutputSegmentId.raw,bind_ok]
  by_cases short : count.val ≤ 15
  · rw [ite_eq_right (by scalar_tac),ite_eq_right (by scalar_tac)]
    have low : (UScalar.cast .U8 count).val = count.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have a := low_bits bald_macho_types.REBASE_OPCODE_DO_REBASE_IMM_TIMES (UScalar.cast .U8 count) 5 (by simp [bald_macho_types.REBASE_OPCODE_DO_REBASE_IMM_TIMES]) (by omega)
    have b := low_bits bald_macho_types.REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB r.seg 2 (by simp [bald_macho_types.REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB]) few
    rw [low] at a
    simp only [lift,bind_ok,place,run,ite_eq_left short]
    rw [← ByteArray.append_assoc]
    have two (x y : Std.U8) : bytes (Array.to_slice (Array.make 2#usize [x,y])).val = single (raw x) ++ single (raw y) := by
      simp only [Array.to_slice,Array.make,Slice.from_val]
      exact bytes_append [x] [y]
    have both := Puts.extend out (Array.to_slice (Array.make 2#usize [bald_macho_types.REBASE_OPCODE_DO_REBASE_IMM_TIMES ||| UScalar.cast .U8 count,
      bald_macho_types.REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB ||| r.seg]))
    rw [two,raw_ofNat _ _ a,raw_ofNat _ _ b] at both
    exact Takes.after both fun w => Takes.end (number w r.seg_off)
  · rw [ite_eq_left (by scalar_tac)]
    exact apart

/-- One turn of the loop when the pointer does not follow the one before it. -/
private theorem jump {out : Buffer} {r : Rebase} {stride pending : Std.U64} (few : r.seg.val ≤ 15)
    (fits : r.seg_off.val + stride.val ≤ Std.U64.max)
    (room : out.val.length + (run pending.val ++ place 2 r.seg.val r.seg_off.val).size ≤ Std.Usize.max) :
    ∃ z w' z', bald_macho_opcodes.put_next_run out pending r = ok (Ok (),w') ∧
      z.val = r.seg_off.val + stride.val ∧ r.seg_off + stride = ok z ∧ Std.U64.wrapping_add r.seg_off stride = z ∧
      z'.val = 1 ∧ 0#u64 + 1#u64 = ok z' ∧ Std.U64.wrapping_add 0#u64 1#u64 = z' ∧
      bytes w'.val = bytes out.val ++ (run pending.val ++ place 2 r.seg.val r.seg_off.val) := by
  obtain ⟨w',k1,k2⟩ := put_next_run out pending few room
  obtain ⟨z,a1,a2,a3⟩ := plus fits
  obtain ⟨z',b1,b2,b3⟩ := plus (x := 0#u64) (y := 1#u64) (by scalar_tac)
  exact ⟨z,w',z',k1,a1,a2,a3,by simpa using b1,b2,b3,k2⟩

private theorem turn (it : core.slice.iter.Iter Rebase) (out : Buffer) (stride : Std.U64) (segment : Std.U8)
    (next pending : Std.U64) : put_rebases_loop it out stride segment next pending = (do
      let turn ← put_rebases_loop.body stride it out segment next pending
      match turn with
      | ControlFlow.cont (a,b,c,d,e) => put_rebases_loop a b stride c d e
      | ControlFlow.done r => ok r) := by
  rw [put_rebases_loop,loop.eq_def]
  dsimp only
  congr 1; funext c
  rcases c with ⟨a,b,c,d,e⟩ | r <;> rfl

/-- What the writer does after the loop. -/
private def finish : Buffer × Std.U64 × Option (core.result.Result Unit Unencodable) → Result (core.result.Result Unit Unencodable × Buffer)
  | (out,pending,none) => do
    let out ← bald_macho_opcodes.put_run out pending
    let out ← alloc.vec.Vec.push out bald_macho_types.REBASE_OPCODE_DONE
    let out ← bald_macho_opcodes.pad out
    ok (Ok (),out)
  | (out,_,some r) => ok (r,out)

private theorem loop_ok (stride : Std.U64) (s : Slice Rebase) : ∀ (l : List Rebase) (i : Nat) (out : Buffer)
    (segment : Std.U8) (next pending : Std.U64), s.val.drop i = l → (∀ r ∈ l, r.seg.val ≤ 15) →
    (∀ r ∈ l, r.seg_off.val + stride.val ≤ Std.U64.max) →
    pending.val + l.length ≤ Std.U64.max →
    Ends out (runs stride.val l segment.val next.val pending.val ++ op 0 0)
      (put_rebases_loop ⟨s,i⟩ out stride segment next pending >>= finish)
  | [], i, out, segment, next, pending, left, _, _, _ => by
    intro room
    rw [ByteArray.size_append] at room
    obtain ⟨w,h1,h2⟩ := put_run out pending (by simp only [runs] at room; omega)
    obtain ⟨x,h3,h4⟩ := put w (b := 0#u8) 0 0 rfl (by have := grown h2; simp only [runs,op_size] at *; omega)
    obtain ⟨y,n,h5,h6,h7,h8⟩ := pad x (by have := grown h2; have := grown h4; simp only [runs,op_size] at *; omega)
    refine ⟨y,n,?_,h6,h7,?_⟩
    · rw [turn]
      simp only [put_rebases_loop.body,MachoOctets.next_none left,bind_ok,uncurry_apply_pair,bind_tc_ok,finish,h1,h3,h5,bald_macho_types.REBASE_OPCODE_DONE]
    · rw [h8,h4,h2]; simp [runs,ByteArray.append_assoc]
  | r :: l, i, out, segment, next, pending, left, few, fits, count => by
    have ⟨take,rest⟩ := MachoOctets.next_some left
    have low := few r (List.mem_cons_self ..)
    have fit := fits r (List.mem_cons_self ..)
    have more := loop_ok stride s l (i+1)
    simp only [List.length_cons] at count
    by_cases same : r.seg.val = segment.val ∧ r.seg_off.val = next.val
    · obtain ⟨n,a1,a2,a3⟩ := plus (x := next) (y := stride) (by omega)
      obtain ⟨p,b1,b2,b3⟩ := plus (x := pending) (y := 1#u64) (by simp; omega)
      have b1 : p.val = pending.val + 1 := by simpa using b1
      have go := more out segment n p rest (fun r m => few r (List.mem_cons_of_mem _ m))
        (fun r m => fits r (List.mem_cons_of_mem _ m)) (by omega)
      have e1 : r.seg = segment := UScalar.eq_of_val_eq same.1
      have e2 : r.seg_off = next := UScalar.eq_of_val_eq same.2
      rw [a1,b1] at go
      rw [runs,ite_eq_left same]
      rw [turn]
      simpa only [put_rebases_loop.body,take,bind_ok,uncurry_apply_pair,bald_macho_ids.OutputSegmentId.raw,e1,e2,bne_self_eq_false,
        Bool.false_eq_true,ite_false,a2,a3,b2,b3,lift] using go
    · rw [runs,ite_eq_right same,← ByteArray.append_assoc,ByteArray.append_assoc]
      intro room
      obtain ⟨z,w',z',h2,a1,a2,a3,b1,b2,b3,wrote⟩ := jump (out := out) (pending := pending) low fit
        (by simp only [ByteArray.size_append] at *; omega)
      have go := more w' r.seg z z' rest (fun r m => few r (List.mem_cons_of_mem _ m))
        (fun r m => fits r (List.mem_cons_of_mem _ m)) (by omega)
      rw [a1,b1] at go
      have go := Ends.after wrote go room
      rw [turn]
      by_cases e1 : r.seg = segment
      · have e2 : r.seg_off ≠ next := fun e => same ⟨congrArg UScalar.val e1,congrArg UScalar.val e⟩
        subst e1
        simpa only [put_rebases_loop.body,take,bind_ok,uncurry_apply_pair,bald_macho_ids.OutputSegmentId.raw,bne_self_eq_false,
          bne_iff_ne.mpr e2,Bool.false_eq_true,ite_false,ite_true,h2,core.result.Result.Insts.CoreOpsTry.branch,a2,a3,b2,b3,lift] using go
      · simpa only [put_rebases_loop.body,take,bind_ok,uncurry_apply_pair,bald_macho_ids.OutputSegmentId.raw,
          bne_iff_ne.mpr e1,ite_true,h2,core.result.Result.Insts.CoreOpsTry.branch,a2,a3,b2,b3,lift] using go

/-- For any pointers in the first 16 segments, the writer appends `stream`. -/
theorem put_rebases {out : Buffer} {first : Rebase} {rest : Slice Rebase} {stride : Std.U64}
    (few : ∀ r ∈ first :: rest.val, r.seg.val ≤ 15) (fits : ∀ r ∈ first :: rest.val, r.seg_off.val + stride.val ≤ Std.U64.max)
    (count : rest.val.length < Std.U64.max) :
    Ends out (stream stride.val first rest.val) (bald_macho_opcodes.put_rebases out first rest stride) := by
  intro room
  simp only [stream,ByteArray.size_append,op_size] at room
  have low := few first (List.mem_cons_self ..)
  obtain ⟨w,h1,h2⟩ := put out (b := 17#u8) 1 1 rfl (by simp only [op_size]; omega)
  have g1 := grown h2
  obtain ⟨x,h3,h4⟩ := put_place (out := w) (b := 32#u8) (code := 2) (offset := first.seg_off) rfl low
    (by simp only [op_size] at g1; omega)
  have g2 := grown h4
  obtain ⟨z,a1,a2,a3⟩ := plus (fits first (List.mem_cons_self ..))
  have go := loop_ok stride rest rest.val 0 x first.seg z 1#u64 rfl (fun r m => few r (List.mem_cons_of_mem _ m))
    (fun r m => fits r (List.mem_cons_of_mem _ m)) (by simp; omega)
  rw [a1,show (1#u64).val = 1 from rfl] at go
  have go := Ends.after (out := out) (s := op 1 1 ++ place 2 first.seg.val first.seg_off.val) (by rw [h4,h2,ByteArray.append_assoc]) go
  rw [ByteArray.append_assoc] at go
  have go := go (by simp only [ByteArray.size_append,op_size]; omega)
  have tag : bald_macho_types.REBASE_OPCODE_SET_TYPE_IMM ||| bald_macho_types.REBASE_TYPE_POINTER = 17#u8 := by
    simp only [bald_macho_types.REBASE_OPCODE_SET_TYPE_IMM,bald_macho_types.REBASE_TYPE_POINTER]; rfl
  have tail : bald_macho_opcodes.put_rebases out first rest stride = (put_rebases_loop ⟨rest,0⟩ x stride first.seg z 1#u64 >>= finish) := by
    unfold bald_macho_opcodes.put_rebases
    simp only [lift,bind_ok,uncurry_apply_pair,tag,h1,h3,bald_macho_types.REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB,
      core.result.Result.Insts.CoreOpsTry.branch,bald_macho_ids.OutputSegmentId.raw,a2,a3,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    congr 1; funext c
    obtain ⟨a,b,_ | c⟩ := c <;> rfl
  rw [tail]
  exact go

#print axioms put_run
#print axioms put_next_run
#print axioms put_rebases

end MachoOpcodeRebase
