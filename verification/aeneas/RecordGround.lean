import LeFields
import RecordTable

/-! The theorems about recorded chains are not empty. `words` and `answers` get what they assume about the Rust from the
bytes of any record, and `chain` applies them to a small one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_reach RecordedChain RecordTable
namespace RecordGround
set_option linter.unusedSimpArgs false

private theorem from_bytes (a : Std.Array Std.U8 4#usize) : (core.num.U32.from_le_bytes a).val = Stub.unsigned a.val := Stub.word32 a

/-- Word `i` behind the header of 32 bytes. -/
def word (map : List Std.U8) (i : Nat) : Option Std.U32 :=
  if h : 32 + 4 * i + 4 ≤ map.length then some (core.num.U32.from_le_bytes (.from ((map.drop (32 + 4 * i)).take 4) (by simp; omega))) else none

private theorem whole (s : Slice Std.U8) (h : s.val.length = 4) :
    core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s = ok (.Ok (.from s.val (by simp [h]))) := by
  unfold core.array.TryFromArrayCopySlice.try_from
  exact dite_eq_left (show s.length = 4#usize by simp [Slice.length,h])

theorem word_exact (reach : Reach) (i : Std.Usize) : reach.word i = ok (word reach.map.val i.val) := by
  have cap := reach.map.property
  have times := Std.Usize.checked_mul_bv_spec i 4#usize
  unfold Reach.word
  cases four : Std.Usize.checked_mul i 4#usize with
  | none =>
    rw [four] at times
    have : ¬32 + 4 * i.val + 4 ≤ reach.map.val.length := by simp at times; scalar_tac
    simp [lift,core.option.Try.branch,core.option.FromResidual.from_residual,word,this]
  | some j =>
    rw [four] at times
    have isj : j.val = i.val * 4 := by simpa using times.2.1
    have plus := Std.Usize.checked_add_bv_spec 32#usize j
    cases add : Std.Usize.checked_add 32#usize j with
    | none =>
      rw [add] at plus
      have : ¬32 + 4 * i.val + 4 ≤ reach.map.val.length := by simp at plus; scalar_tac
      simp [lift,core.option.Try.branch,core.option.FromResidual.from_residual,add,word,this]
    | some k =>
      rw [add] at plus
      have isk : k.val = 32 + 4 * i.val := by have : k.val = 32 + j.val := by simpa using plus.2.1
                                              omega
      have last := Std.Usize.checked_add_bv_spec k 4#usize
      simp only [lift,bind_ok,core.option.Try.branch,add,memmap2.Mmap.Insts.CoreOpsDerefDerefSliceU8.deref,
        bald_binary_read.endian.ByteOrder.read.default,bald_binary_read.endian.Endian.read,
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE]
      by_cases room : 32 + 4 * i.val + 4 ≤ reach.map.val.length
      · obtain ⟨e,sum,ise⟩ : ∃ e, Std.Usize.checked_add k 4#usize = some e ∧ e.val = k.val + 4 := by
          cases r : Std.Usize.checked_add k 4#usize with
          | none => rw [r] at last; simp at last; scalar_tac
          | some e => rw [r] at last; exact ⟨e,rfl,by simpa using last.2.1⟩
        have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reach.map {start := k, «end» := e} =
            ok (some (.from (reach.map.val.slice k.val e.val) (by scalar_tac))) := by
          have : k ≤ e ∧ e.val ≤ reach.map.length := ⟨by change k.val ≤ e.val; omega,by change e.val ≤ reach.map.val.length; omega⟩
          simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,this,and_self,ite_true]
        have cut : reach.map.val.slice k.val e.val = (reach.map.val.drop (32 + 4 * i.val)).take 4 := by
          simp only [List.slice,ise,isk]; congr 1; omega
        have four : (Slice.from (reach.map.val.slice k.val e.val) (by scalar_tac) : Slice Std.U8).val.length = 4 := by
          rw [Slice.from_val,cut]; simp; omega
        simp only [sum,get,bind_ok,core.option.Try.branch,core.convert.TryInto.Blanket.try_into,
          Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError,whole _ four,core.result.Result.ok,
          bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder,
          bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
          U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes,word,room,_root_.dite_true]
        simp only [Slice.from_val,cut]
      · have none_ : ∀ e : Std.Usize, e.val = k.val + 4 →
            core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reach.map {start := k, «end» := e} = ok none := by
          intro e ise
          have : ¬(k ≤ e ∧ e.val ≤ reach.map.length) := fun h => room (by have : e.val ≤ reach.map.val.length := h.2; omega)
          simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,this,ite_false]
        cases r : Std.Usize.checked_add k 4#usize with
        | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,word,room]
        | some e =>
          rw [r] at last
          simp [core.option.Try.branch,core.option.FromResidual.from_residual,word,room,none_ e (by simpa using last.2.1)]

/-- `Words` holds for every record that Bald reads. -/
theorem words (reach : Reach) (small : 2 * reach.files.val + 1 < Std.Usize.max) : Words reach (word reach.map.val) where
  read := word_exact reach
  small := small
  far i h := by
    have := reach.map.property
    simp only [word,show ¬32 + 4 * i + 4 ≤ reach.map.val.length by scalar_tac,_root_.dite_false]

/-- `Answers` holds if the starts of the files are in order, and if some order of the sections has each of them behind the
one that marked it. The link's order does: it marks a section only once, from one that it has marked. -/
theorem answers (reach : Reach) {changed : Changed} {change : Std.U32 → Bool}
    (tells : ∀ o, (core.ops.function.Fn.dyn Std.U32 Bool).call changed o = ok (change o)) (small : 2 * reach.files.val + 1 < Std.Usize.max)
    (sorted : Sorted reach.files.val (word reach.map.val)) (rank : FlatSection → Nat)
    (older : ∀ s p : FlatSection, marked reach.files.val (word reach.map.val) s = some (.section p.val) → rank p < rank s)
    (few : ∀ s, rank s ≤ reach.map.val.length / 4) :
    ∃ step, Answers reach changed step rank ∧ ∀ s, Means reach.files.val (word reach.map.val) change s (step s) := by
  obtain ⟨step,run,means⟩ := steps_exact tells (words reach small) sorted
  exact ⟨step,⟨run,fun s p goes => older s p (((means s).on p).mp goes).1,few⟩,means⟩

/-! One object, number 7, with two sections. The first is a root, and marked the second. -/

def bytes : List Std.U8 := [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,7#u8,0#u8,2#u8,1#u8,2#u8].flatMap fun b => [b,0#u8,0#u8,0#u8]
def record : Reach := ⟨.from bytes (by simp [bytes]; scalar_tac),1#usize,⟨[(7#u32,0#usize)]⟩⟩
def never : Changed := ⟨Unit,⟨⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩,()⟩

private theorem val (i : Nat) (v : Std.U32) (h : (word record.map.val i).map UScalar.val = some v.val) : word record.map.val i = some v := by
  obtain ⟨w,is,eq⟩ := Option.map_eq_some_iff.mp h
  exact is.trans (congrArg some (UScalar.eq_of_val_eq eq))

private theorem w0 : word record.map.val 0 = some 7#u32 := val _ _ (by decide +kernel)
private theorem w1 : word record.map.val 1 = some 0#u32 := val _ _ (by decide +kernel)
private theorem w2 : word record.map.val 2 = some 2#u32 := val _ _ (by decide +kernel)
private theorem w3 : word record.map.val 3 = some 1#u32 := val _ _ (by decide +kernel)
private theorem w4 : word record.map.val 4 = some 2#u32 := val _ _ (by decide +kernel)
private theorem end_ (i : Nat) (h : 5 ≤ i) : word record.map.val i = none := by
  have : record.map.val.length = 52 := by decide +kernel
  simp only [word,show ¬32 + 4 * i + 4 ≤ record.map.val.length by omega,_root_.dite_false]

private theorem small : 2 * record.files.val + 1 < Std.Usize.max := by simp [record]; scalar_tac

private theorem sorted : Sorted record.files.val (word record.map.val) where
  all f h := by
    have h : f ≤ 1 := h
    change ∃ v, word record.map.val (1 + f) = some v
    rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
    · exact ⟨_,w1⟩
    · exact ⟨_,w2⟩
  up f g v w low high a b := by
    have high : g ≤ 1 := high
    change word record.map.val (1 + f) = some v at a
    change word record.map.val (1 + g) = some w at b
    rcases (by omega : f = 0 ∧ g = 0 ∨ f = 0 ∧ g = 1 ∨ f = 1 ∧ g = 1) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases w1.symm.trans a; cases w1.symm.trans b; decide
    · cases w1.symm.trans a; cases w2.symm.trans b; decide
    · cases w2.symm.trans a; cases w2.symm.trans b; decide

private theorem b0 : record.base 0#usize = ok (some 0#u32) := by
  rw [base_exact (words record small) 0#usize (by simp)]; exact congrArg ok ((ite_eq_left (by simp)).trans w1)

private theorem found : record.start 7#u32 1#usize = ok (some 1#u32) := by
  have b1 : record.base 1#usize = ok (some 2#u32) := by
    rw [base_exact (words record small) 1#usize (by simp [record])]; exact congrArg ok ((ite_eq_left (by simp [record])).trans w2)
  have got : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket CacheOwner) CacheOwner.Insts.CoreCmpEq record.by_owner 7#u32 =
      ok (some 0#usize) := by
    simp [record,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,
      CacheOwner.Insts.CoreCmpPartialEqCacheOwner.eq]
  have one : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := by
    obtain ⟨z,run,is⟩ := Straight.result (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    rw [run,UScalar.eq_of_val_eq (is.trans (Nat.zero_add _))]
  have wraps : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Std.Usize.wrapping_add_val_eq,UScalar.size_def,show (0#usize : Std.Usize).val + (1#usize : Std.Usize).val = (1#usize : Std.Usize).val from Nat.zero_add _]
    exact Nat.mod_eq_of_lt (UScalar.hBounds 1#usize)
  have small : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from 1#usize = ok (.Ok 1#u32) := by
    obtain ⟨r,run,fits,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec 1#usize)
    obtain ⟨x,rfl,is⟩ := fits (by simp; scalar_tac)
    rw [run,UScalar.eq_of_val_eq (is.trans (by rfl : (1#usize : Std.Usize).val = (1#u32 : Std.U32).val))]
  have sum : U32.checked_add 0#u32 1#u32 = some 1#u32 := by decide +kernel
  have order : core.cmp.impls.OrdU32.cmp 1#u32 2#u32 = .lt := by decide +kernel
  simp [Reach.start,got,b0,b1,one,wraps,core.option.Try.branch,small,sum,lift,core.option.Option.map,core.option.Option.filter,
    P.Insts.CoreOpsFunctionFnOnceTupleU32FlatSection.call_once,FlatSection.constructor,core.result.Result.ok,
    Reach.start.closure.Insts.CoreOpsFunctionFnOnceTupleShared2FlatSectionBool.call_once,core.cmp.PartialOrd.lt.trait_default,
    core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body,FlatSection.Insts.CoreCmpPartialOrdFlatSection.partial_cmp,
    FlatSection.Insts.CoreCmpOrd.cmp,order]
  rfl

private theorem known : CacheOwner.recorded 7#u32 = ok (some 7#u32) := by simp [CacheOwner.recorded,core.bool.Bool.then_some]; decide

private theorem steps : ∃ step, Answers record never step (fun s => if s.val = 1 then 1 else 0) ∧
    step 1#u32 = .To 0#u32 ∧ step 0#u32 = .Ends true := by
  have first (s : FlatSection) : marked record.files.val (word record.map.val) s = (word record.map.val (3 + s.val)).map fun w => .of w.val := rfl
  obtain ⟨step,good,means⟩ := answers record (changed := never) (change := fun _ => false) (fun _ => rfl) small sorted
    (fun s => if s.val = 1 then 1 else 0) (fun s p is => by
      rw [first] at is
      by_cases one : s.val = 1
      · rw [one,w4] at is
        have : p.val = 0 := by simpa [Mark.of] using is.symm
        simp [one,this]
      · by_cases zero : s.val = 0
        · rw [zero,w3] at is; simp [Mark.of] at is
        · rw [end_ _ (by omega)] at is; cases is) (fun s => by
      have : record.map.val.length = 52 := by decide +kernel
      rw [this]; split <;> omega)
  have root : step 0#u32 = .Ends true := (means _).ends.mpr (.inl (by rw [first]; simp [w3,Mark.of]))
  have on : step 1#u32 = .To 0#u32 := ((means _).on _).mpr ⟨by rw [first]; simp [w4,Mark.of],0,
    ⟨by simp [record],⟨_,w2,by simp⟩,fun _ _ h => absurd h (Nat.not_lt_zero _)⟩,by simp [record],_,w0,by decide,rfl⟩
  exact ⟨step,good,on,root⟩

/-- **All assumptions hold together**: Bald answers that the second section is kept. -/
theorem chain : record.holds 7#u32 1#usize never = ok true := by
  obtain ⟨step,good,on,root⟩ := steps
  obtain ⟨held,run,exact_⟩ := holds_exact good 7#u32 1#usize (o := some 7#u32) (start := some 1#u32) known found
  rw [run,exact_.mpr ⟨_,rfl,.through on (.root root)⟩]

def alone : Rescued := ⟨Unit,⟨⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩,()⟩

private theorem placed (s : FlatSection) : ∃ o, record.place s = ok o := by
  obtain ⟨f,run,has⟩ := file_exact (words record small) sorted s
  cases f with
  | none => simp [Reach.place,run,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some f =>
    have zero : f = 0#usize := UScalar.eq_of_val_eq (Nat.lt_one_iff.mp ((has f).mp rfl).1)
    have number : record.word 0#usize = ok (some 7#u32) := (word_exact record 0#usize).trans (congrArg ok w0)
    have max : ¬7 = U32.rMax := by decide
    have some_ : 0 < record.files.val := by simp [record]
    have owner : record.owner 0#usize = ok (some 7#u32) := by
      simp [Reach.owner,core.bool.Bool.then,Reach.owner.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU32.call_once,number,
        core.option.Try.branch,core.option.Option.and_then,P.Insts.CoreOpsFunctionFnOnceTupleU32OptionCacheOwner.call_once,
        CacheOwner.recorded,core.bool.Bool.then_some,max,some_]
    simp only [Reach.place,run,zero,owner,b0,core.option.Try.branch,bind_ok,lift]
    cases U32.checked_sub s 0#u32 <;> simp [core.option.FromResidual.from_residual]

/-- The same for the search that also asks what else keeps a section, if the answer is always that nothing does. -/
theorem searched : ∃ notes, record.holds_rescued 7#u32 1#usize (never,alone) (alloc.vec.Vec.new Std.U8) = ok (true,notes) := by
  obtain ⟨step,good,on,root⟩ := steps
  obtain ⟨held,notes,run,_,_,exact_⟩ := rescued_exact (rescued := alone) (saved := fun _ => false) good
    (fun s => (placed s).imp fun o is => ⟨is,by cases o <;> rfl⟩) 7#u32 1#usize (o := 7#u32) (start := some 1#u32) known found
    (other := false) (by simp) (alloc.vec.Vec.new Std.U8) (by intro s v h; simp at h)
  rw [run,(exact_ _ rfl).mpr (.through on (.root root))]
  exact ⟨notes,rfl⟩

#print axioms word_exact
#print axioms answers
#print axioms chain
#print axioms searched
end RecordGround
