import OutputRecordCopy
import IteratorIndex
import IteratorStream
import Straight

/-! Runs of records take consecutive parts of the output. Each write leaves exactly the source bytes, whether it
compares first or not, and nothing is written unless every run fits. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_output_record_copy Relr.Dynamic.Extracted
namespace RecordWrites
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem same_bytes {a b : List Std.U8} : a.map UScalar.val = b.map UScalar.val ↔ a = b :=
  (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

theorem differ (a b : Slice Std.U8) :
    Mut1A.Insts.CoreCmpPartialEqShared0B.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (decide (a.val ≠ b.val)) := by
  have eq : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
    rw [core.slice.cmp.PartialEqSlice.eq_u8,beq_eq_decide,decide_eq_decide.mpr same_bytes]
  simp only [Mut1A.Insts.CoreCmpPartialEqShared0B.ne,Slice.Insts.CoreCmpPartialEqSlice,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,eq,bind_ok,bind_tc_ok]
  by_cases h : a.val = b.val <;> simp [h]

private theorem all_equal : ∀ a b : List Std.U8, a.length = b.length →
    List.allM (fun (x,y) => do let b ← core.cmp.PartialEqU8.ne x y; ok (!b)) (List.zip a b) = ok (decide (a = b))
  | [],[],_ => rfl
  | x :: a,y :: b,h => by
    have rest := all_equal a b (by simpa using h)
    have head : (do let b ← core.cmp.PartialEqU8.ne x y; ok (!b) : Result Bool) = ok (decide (x = y)) := by
      by_cases e : x = y
      · subst e; simp [core.cmp.PartialEqU8]
      · have : ¬ x.val = y.val := fun k => e (UScalar.eq_of_val_eq k)
        simp [core.cmp.PartialEqU8,e,this]
    rw [List.zip_cons_cons,List.allM]
    refine (Straight.pass head _).trans ?_
    by_cases e : x = y
    · simp only [e,decide_true]; exact rest.trans (by simp)
    · simp [e]; rfl
  | [],_ :: _,h => by simp at h
  | _ :: _,[],h => by simp at h

theorem arrays_differ {n : Std.Usize} (a b : Array Std.U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (a ≠ b)) := by
  have len : a.val.length = b.val.length := by rw [a.property,b.property]
  have eq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left (show a.length = b.length from len)]
    simpa using all_equal a.val b.val len
  have ext : a.val = b.val ↔ a = b := ⟨fun h => (Array.eq_iff a b).mpr h,fun h => congrArg _ h⟩
  simp only [core.array.equality.PartialEqArray.ne,eq,bind_ok,bind_tc_ok]
  by_cases h : a = b <;> simp [h,ext]

private theorem unroll {n : Std.Usize} (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array Std.U8 n))) (whole : Slice (Array Std.U8 n)) :
    RecordCopy.copy_changed_loop it whole = (do
      let r ← RecordCopy.copy_changed_loop.body it whole
      match r with
      | cont x => RecordCopy.copy_changed_loop x.1 x.2
      | done r => ok r) := by
  unfold RecordCopy.copy_changed_loop
  rw [loop.eq_def]
  refine congrArg (RecordCopy.copy_changed_loop.body it whole >>= ·) (funext fun r => ?_)
  cases r <;> rfl

/-- After the loop every whole chunk is the source chunk. -/
theorem chunks_copied {n : Std.Usize} (source : Slice (Array Std.U8 n)) (i : Std.Usize) (whole : Slice (Array Std.U8 n))
    (len : whole.val.length = source.val.length) (done : whole.val.take i.val = source.val.take i.val) :
    RecordCopy.copy_changed_loop (enumerate source i) whole = ok source := by
  induction h : source.val.drop i.val generalizing i whole with
  | nil =>
    have e : whole = source := by
      have := List.drop_eq_nil_iff.mp h
      rw [List.take_of_length_le (by omega),List.take_of_length_le this] at done
      exact Slice.ext _ _ done
    unfold RecordCopy.copy_changed_loop
    rw [loop.eq_def]
    have s := stop source i h
    unfold advance at s
    simp only [RecordCopy.copy_changed_loop.body,s,uncurry,bind_ok,bind_tc_ok,e]
  | cons x xs ih =>
    obtain ⟨j,_,ej,step,rest,_⟩ := stepEnum source i x xs h
    unfold advance at step
    have lt : i.val < source.val.length := by
      by_contra k; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
    have at_ : source.val[i.val] = x := by rw [List.drop_eq_getElem_cons lt] at h; exact (List.cons.inj h).1
    have read : Slice.index_usize whole i = ok whole.val[i.val] := by
      obtain ⟨v,run,e⟩ := Straight.result (Slice.index_usize_spec whole i (by rw [Slice.length]; omega))
      rw [run,e]
    have go : ∀ whole' : Slice (Array Std.U8 n), whole'.val = whole.val.set i.val x →
        RecordCopy.copy_changed_loop (enumerate source j) whole' = ok source := by
      intro whole' e
      refine ih j whole' (by rw [e]; simpa using len) ?_ rest
      rw [ej,List.take_add_one,List.take_add_one,e,List.take_set_of_le (Nat.le_refl _),done]
      simp [lt,len,at_]
    rw [unroll]
    by_cases k : whole.val[i.val] = x
    · simp only [RecordCopy.copy_changed_loop.body,step,read,arrays_differ,k,uncurry,bind_ok,bind_tc_ok,ne_eq,not_true,decide_false,
        Bool.false_eq_true,ite_false]
      exact go whole (by rw [← k,List.set_getElem_self])
    · obtain ⟨w,run,e⟩ := Straight.result (Slice.update_spec whole i x (by rw [Slice.length]; omega))
      simp only [RecordCopy.copy_changed_loop.body,step,read,arrays_differ,k,uncurry,bind_ok,bind_tc_ok,ne_eq,not_false_eq_true,decide_true,
        ite_true,run]
      exact go w (by rw [e]; simp)

/-- A writer that turns the destination into the source. -/
def Writes (write : RecordCopy → Result RecordCopy) : Prop :=
  ∀ p, p.bytes.val.length = p.source.val.length → write p = ok { p with bytes := p.source }

theorem overwrite_exact : Writes RecordCopy.overwrite := by
  intro p h
  have : p.bytes.len = p.source.len := UScalar.eq_of_val_eq h
  simp only [RecordCopy.overwrite,core.slice.Slice.copy_from_slice,this,ite_true,bind_ok,bind_tc_ok]

theorem copy_changed_exact (chunk : Std.Usize) (positive : 0 < chunk.val) : Writes (RecordCopy.copy_changed chunk) := by
  intro p h
  have parts : ∀ s : Slice Std.U8, ∃ c, core.slice.Slice.as_chunks chunk s = ok c := by
    intro s
    unfold core.slice.Slice.as_chunks
    rw [ite_eq_right (by omega)]
    exact ⟨_,rfl⟩
  obtain ⟨⟨whole,tail⟩,cut⟩ := parts p.bytes
  obtain ⟨⟨source,sourceTail⟩,sourceCut⟩ := parts p.source
  obtain ⟨⟨a,back⟩,run,spec⟩ := Straight.result (core.slice.Slice.as_chunks_mut.spec chunk p.bytes positive)
  obtain ⟨⟨b,_⟩,run',spec'⟩ := Straight.result (core.slice.Slice.as_chunks_mut.spec chunk p.source positive)
  have ea : a = (whole,tail) := by
    have := run; unfold core.slice.Slice.as_chunks_mut at this
    simp only [cut,bind_ok,bind_tc_ok] at this
    simp at this; exact this.1.symm
  have eb : b = (source,sourceTail) := by
    have := run'; unfold core.slice.Slice.as_chunks_mut at this
    simp only [sourceCut,bind_ok,bind_tc_ok] at this
    simp at this; exact this.1.symm
  subst ea eb
  obtain ⟨l1,l2,_,_,_,put⟩ := spec
  obtain ⟨m1,m2,_,_,whole',_⟩ := spec'
  dsimp only at l1 l2 m1 m2 put whole'
  have lw : whole.val.length = source.val.length := by rw [l1,m1,h]
  have lt : tail.val.length = sourceTail.val.length := by rw [l2,m2,h]
  have copied := chunks_copied source 0#usize whole lw (by simp)
  have final : back (source,sourceTail) = p.source := Slice.ext _ _ ((put source sourceTail lw.symm lt.symm).trans whole')
  unfold RecordCopy.copy_changed
  have iter : core.slice.Slice.iter source = ok ⟨source,0⟩ := rfl
  have count : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter (Array Std.U8 chunk)) ⟨source,0⟩ =
    ok (enumerate source 0#usize) := rfl
  simp only [run,sourceCut,iter,count,copied,differ,uncurry,bind_ok,bind_tc_ok]
  by_cases k : tail.val = sourceTail.val
  · have : tail = sourceTail := Slice.ext _ _ k
    simp only [this,ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false,final]
  · have : tail.len = sourceTail.len := UScalar.eq_of_val_eq lt
    simp only [k,ne_eq,not_false_eq_true,decide_true,ite_true,core.slice.Slice.copy_from_slice,this,bind_ok,bind_tc_ok,final]

private theorem chunk_bytes : CHUNK_BYTES.val = 4096 := by unfold CHUNK_BYTES; rfl

/-- A short piece that needs no store already holds the source. -/
theorem pending_exact (p : RecordCopy) : p.is_pending = ok (decide (4096 < p.bytes.val.length ∨ p.bytes.val ≠ p.source.val)) := by
  have large : (p.bytes.len > CHUNK_BYTES) ↔ 4096 < p.bytes.val.length := by
    change CHUNK_BYTES.val < p.bytes.len.val ↔ _
    rw [chunk_bytes]; rfl
  unfold RecordCopy.is_pending RecordCopy.is_large
  by_cases h : 4096 < p.bytes.val.length
  · simp [large,h]
  · simp [large,h,differ]

theorem large_exact (p : RecordCopy) : p.is_large = ok (decide (4096 < p.bytes.val.length)) := by
  unfold RecordCopy.is_large
  refine congrArg ok (decide_eq_decide.mpr ?_)
  change CHUNK_BYTES.val < p.bytes.len.val ↔ _
  rw [chunk_bytes]; rfl

/-- One worker never shares a batch, and several workers never share one that fits in a chunk. -/
theorem serial_exact (one : Bool) (bytes : Std.Usize) : is_serial one bytes = ok (one || decide (bytes.val ≤ 4096)) := by
  have small : bytes ≤ CHUNK_BYTES ↔ bytes.val ≤ 4096 := by
    change bytes.val ≤ CHUNK_BYTES.val ↔ _
    rw [chunk_bytes]
  unfold is_serial
  cases one <;> simp [small]

/-- The writes that one worker makes: it leaves out the pieces that need none. -/
def write_pending (p : RecordCopy) : Result RecordCopy := do
  let b ← p.is_pending
  if b then p.copy_changed CHUNK_BYTES else ok p

theorem write_pending_exact : Writes write_pending := by
  intro p h
  unfold write_pending
  simp only [pending_exact,bind_ok,bind_tc_ok]
  by_cases k : 4096 < p.bytes.val.length ∨ p.bytes.val ≠ p.source.val
  · simp only [k,decide_true,ite_true]
    exact copy_changed_exact CHUNK_BYTES (by rw [chunk_bytes]; decide) p h
  · have : p.bytes = p.source := Slice.ext _ _ (not_not.mp fun e => k (.inr e))
    simp only [k,decide_false,Bool.false_eq_true,ite_false]
    exact congrArg (fun b => ok (RecordCopy.mk b p.source)) this

/-- One run takes the next bytes, or none if it does not fit. -/
theorem take_exact (remaining source : Slice Std.U8) :
    ∃ piece rest back, RecordCopy.take remaining source = ok (piece,rest,back) ∧
      if source.val.length ≤ remaining.val.length then
        ∃ front : Slice Std.U8, piece = some ⟨front,source⟩ ∧ front.val = remaining.val.take source.val.length ∧
          rest.val = remaining.val.drop source.val.length ∧
          ∀ (r f s : Slice Std.U8), f.val.length = source.val.length → r.val.length = rest.val.length →
            (back r (some ⟨f,s⟩)).val = f.val ++ r.val
      else piece = none ∧ rest = remaining ∧ back rest none = remaining := by
  have len : source.len.val = source.val.length := rfl
  have e : RecordCopy.take remaining source = RecordCopy.take remaining source := rfl
  conv_rhs at e => unfold RecordCopy.take
  by_cases h : source.val.length ≤ remaining.val.length
  · simp only [core.slice.Slice.split_off_mut,core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange,
      core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange.bound,core.option.Try.branch_mut,uncurry,bind_ok,bind_tc_ok,len,h,ite_true] at e
    refine ⟨_,_,_,e,?_⟩
    rw [ite_eq_left h]
    refine ⟨_,rfl,Slice.from_val _ _,Slice.from_val _ _,?_⟩
    intro r f s hf hr
    rw [Slice.from_val,List.length_drop] at hr
    have fits : (f.val ++ r.val).length ≤ Usize.max := by
      have := remaining.property
      rw [List.length_append,hf,hr]; omega
    simp only [Option.getD_some]
    rw [dite_eq_left fits]
    exact Slice.from_val _ _
  · simp only [core.slice.Slice.split_off_mut,core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange,
      core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange.bound,core.option.Try.branch_mut,core.option.FromResidual.from_residual_mut,
      uncurry,bind_ok,bind_tc_ok,len,h,ite_false] at e
    refine ⟨_,_,_,e,?_⟩
    rw [ite_eq_right h]
    exact ⟨rfl,rfl,rfl⟩

/-- Take every run in turn, then write each piece. The result is the whole region after the borrows end. -/
def place (write : RecordCopy → Result RecordCopy) : List (Slice Std.U8) → Slice Std.U8 → Result (Option (Slice Std.U8))
  | [],remaining => ok (some remaining)
  | run :: runs,remaining => do
    let (piece,rest,back) ← RecordCopy.take remaining run
    match piece with
    | none => ok none
    | some piece => do
      let rest ← place write runs rest
      match rest with
      | none => ok none
      | some rest => do
        let piece ← write piece
        ok (some (back rest (some piece)))

/-- The runs land one after another, and the bytes behind the last one stay as they were. -/
theorem runs_land (write : RecordCopy → Result RecordCopy) (writes : Writes write) (runs : List (Slice Std.U8)) (out : Slice Std.U8) :
    ∃ r, place write runs out = ok r ∧
      if (runs.flatMap Slice.val).length ≤ out.val.length
      then ∃ after, r = some after ∧ after.val = runs.flatMap Slice.val ++ out.val.drop (runs.flatMap Slice.val).length
      else r = none := by
  induction runs generalizing out with
  | nil => exact ⟨some out,rfl,by simp⟩
  | cons run runs ih =>
    obtain ⟨piece,rest,back,took,spec⟩ := take_exact out run
    unfold place
    simp only [took,uncurry,bind_ok,bind_tc_ok,List.flatMap_cons,List.length_append]
    by_cases h : run.val.length ≤ out.val.length
    · rw [ite_eq_left h] at spec
      obtain ⟨front,rfl,ef,er,put⟩ := spec
      obtain ⟨r,placed,spec⟩ := ih rest
      have lr : rest.val.length = out.val.length - run.val.length := by rw [er,List.length_drop]
      simp only [placed,bind_ok,bind_tc_ok]
      by_cases k : (runs.flatMap Slice.val).length ≤ rest.val.length
      · rw [ite_eq_left k] at spec
        obtain ⟨after,rfl,e⟩ := spec
        have done := writes ⟨front,run⟩ (by simp only [ef,List.length_take]; omega)
        simp only [done,bind_ok,bind_tc_ok]
        refine ⟨_,rfl,?_⟩
        rw [ite_eq_left (by omega)]
        refine ⟨_,rfl,?_⟩
        rw [put after run run rfl (by rw [e,List.length_append,List.length_drop]; omega),e,er,List.drop_drop,List.append_assoc]
      · rw [ite_eq_right k] at spec
        subst spec
        exact ⟨none,rfl,by rw [ite_eq_right (by omega)]⟩
    · rw [ite_eq_right h] at spec
      obtain ⟨rfl,_,_⟩ := spec
      exact ⟨none,rfl,by rw [ite_eq_right (by omega)]⟩

variable {P I F : Type}

/-- The pieces to write, unless one had no room. -/
def kept (keep : P → Bool) : List (Option P) → Option (List P)
  | [] => some []
  | none :: _ => none
  | some p :: ps => (kept keep ps).map fun rest => if keep p then p :: rest else rest

private theorem unroll_queue (it : core.iter.traits.iterator.Iterator I (Option P)) (f : core.ops.function.Fn F P Bool) (pending : F)
    (pieces : I) (v : alloc.vec.Vec P) :
    queue_loop it f pieces pending v = (do
      let r ← queue_loop.body it f pending pieces v
      match r with
      | cont x => queue_loop it f x.1 pending x.2
      | done r => ok r) := by
  unfold queue_loop
  rw [loop.eq_def]
  refine congrArg (queue_loop.body it f pending pieces v >>= ·) (funext fun r => ?_)
  cases r <;> rfl

/-- The queue holds the pieces that still need a store, in order. -/
theorem queue_exact (it : core.iter.traits.iterator.Iterator I (Option P)) (f : core.ops.function.Fn F P Bool) (pending : F) (keep : P → Bool)
    (total : ∀ p, f.call pending p = ok (keep p)) (pieces : I) (ps : List (Option P)) (reads : IteratorStream.Reads it.next pieces ps)
    (room : ps.length ≤ Usize.max) (capacity : Std.Usize) :
    ∃ r, queue it f pieces capacity pending = ok r ∧ r.map (·.val) = kept keep ps := by
  suffices run : ∀ (v : alloc.vec.Vec P), v.val.length + ps.length ≤ Usize.max →
      ∃ r, queue_loop it f pieces pending v = ok r ∧ r.map (·.val) = (kept keep ps).map (v.val ++ ·) by
    have empty : (alloc.vec.Vec.with_capacity P capacity).val = [] := rfl
    obtain ⟨r,e,h⟩ := run (alloc.vec.Vec.with_capacity P capacity) (by rw [empty]; simpa using room)
    exact ⟨r,e,by rw [h,empty]; simp⟩
  clear room
  induction reads with
  | @nil i j stop =>
    intro v _
    refine ⟨some v,?_,by simp [kept]⟩
    rw [unroll_queue]
    simp only [queue_loop.body,stop,uncurry,bind_ok,bind_tc_ok]
  | @cons i j p ps step rest ih =>
    intro v room
    simp only [List.length_cons] at room
    rw [unroll_queue]
    cases p with
    | none =>
      exact ⟨none,by simp only [queue_loop.body,step,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry,bind_ok,bind_tc_ok],by simp [kept]⟩
    | some p =>
      cases k : keep p with
      | false =>
        obtain ⟨r,e,h⟩ := ih v (by omega)
        refine ⟨r,?_,by rw [h]; cases hk : kept keep ps <;> simp [kept,k,hk]⟩
        simp only [queue_loop.body,step,core.option.Try.branch,total,k,Bool.false_eq_true,ite_false,uncurry,bind_ok,bind_tc_ok]
        exact e
      | true =>
        obtain ⟨w,push,ew⟩ := Straight.result (alloc.vec.Vec.push_spec v p (by omega))
        obtain ⟨r,e,h⟩ := ih w (by rw [ew]; simp; omega)
        refine ⟨r,?_,by rw [h,ew]; cases hk : kept keep ps <;> simp [kept,k,hk]⟩
        simp only [queue_loop.body,step,core.option.Try.branch,total,k,push,ite_true,uncurry,bind_ok,bind_tc_ok]
        exact e

#print axioms overwrite_exact
#print axioms copy_changed_exact
#print axioms pending_exact
#print axioms write_pending_exact
#print axioms take_exact
#print axioms runs_land
#print axioms queue_exact
#print axioms large_exact
#print axioms serial_exact
end RecordWrites
