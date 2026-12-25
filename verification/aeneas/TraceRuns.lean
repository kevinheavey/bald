import TraceRun
import TraceWhole

/-! Bald's functions run on an object with one function and its table for stack traces, to which Bald adds a row for code of its own. The kernel checks each step.
The file has 288 bytes: the headers, the joined table at 0xb0, the function at 0x100 and Bald's code at 0x110, all in one segment. -/
open Aeneas Aeneas.Std Result bald_sframe
open TraceRead TraceTable TraceTableCases TraceRun
open TraceLoop (Starts)
namespace TraceRuns
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000

/-- The table of the object. Its only row has a relocation for the start of the function. -/
def input : Slice Std.U8 := bytes (small 3#u8)

/-- Bald finds this table wherever it looks. -/
instance (priority := high) : Calls Unit := by
  constructor
  case function12 => exact fun _ _ => ok (.Ok input)
  all_goals intros; exact fail .panic

def object_ : bald_input_types.ObjectFile := {object with symbols := .from [⟨0#u32,2#u8,0#u8,1#u16,0#u64,16#u64⟩] (by scalar_tac)}
def rela : bald_elf_abi.Rela := ⟨28#u64,2#u64,0#i64⟩
def relas : TraceKeep.Relas := .Full ⟨.from [rela] (by scalar_tac),0⟩
def placements : Slice bald_layout_placement.Placement := .from [⟨1#u32,0#u64⟩,⟨1#u32,0#u64⟩] (by scalar_tac)
def owner_ : bald_input_types.InputSectionId := ⟨0#u32,2#u32⟩

def files : Slice bald_input_types.ObjectFile := .from [object_] (by scalar_tac)
def fde : Fde := ⟨owner_,28#usize,48#usize,3#usize,1#u32,0#u32,0#i64⟩
def abi : Array Std.U8 3#usize := Array.make 3#usize [3#u8,0#u8,248#u8]
def read : Input := ⟨.V2,abi,false,false,.from [fde] (by scalar_tac)⟩
def inputs : Slice bald_input_types.InputSectionId := .from [owner_] (by scalar_tac)
def parsed : alloc.vec.Vec (core.result.Result Input String) := .from [.Ok read] (by scalar_tac)
def joined : Plan := ⟨.V2,.from [fde] (by scalar_tac),.new _,abi,false,3#u64,false⟩
def plan : Plan := {joined with synthetic := .from [own] (by scalar_tac), fre_bytes := 9#u64}

/-- Bald's section is at 0x1110. -/
def outsec : bald_layout_merge_types.OutputSection := by
  constructor
  case addr => exact 0x1110#u64
  all_goals nothing
def outsecs : Slice bald_layout_merge_types.OutputSection := .from [outsec] (by scalar_tac)
def values : Slice (Slice bald_input_types.SymbolValue) := .from [.from [(0x1100#u64 : bald_input_types.SymbolValue)] (by scalar_tac)] (by scalar_tac)
def flags : Slice (Slice Std.U8) := .from [bytes [0#u8]] (by scalar_tac)
def out : alloc.vec.Vec (Std.U64 × Std.Usize) := .from [(0x1100#u64,0#usize),(0x1110#u64,1#usize)] (by scalar_tac)
def order : Slice (Std.U64 × Std.Usize) := .from [(0x1100#u64,0#usize),(0x1110#u64,1#usize)] (by scalar_tac)
def empty : Slice Std.U8 := bytes (List.replicate 77 0#u8)

def file8 : List Std.U8 := [127#u8,69#u8,76#u8,70#u8,2#u8,1#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8,62#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,17#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,64#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,64#u8,0#u8,56#u8,0#u8,2#u8,0#u8,64#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,5#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,32#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,32#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,84#u8,229#u8,116#u8,100#u8,4#u8,0#u8,0#u8,0#u8,176#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,176#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,176#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,77#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,77#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,226#u8,222#u8,2#u8,1#u8,3#u8,0#u8,248#u8,0#u8,2#u8,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,40#u8,0#u8,0#u8,0#u8,80#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,96#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,3#u8,8#u8,0#u8,3#u8,16#u8,6#u8,3#u8,24#u8,0#u8,0#u8,0#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8]

/-- The whole file, and its table. -/
def reader_ : Reader := ⟨bytes file8,false⟩
def output_ : Slice Std.U8 := bytes ((file8.drop 176).take 77)

macro "run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| repeat (first | (simp only [uncurry,$ts,*]; try dsimp only) | (dsimp only)))
/-! ## The table of the object -/

theorem len_ : (⟨input,false⟩ : Reader).bytes.val.length = 51 := rfl
macro "run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| repeat (first | (simp only [uncurry,$ts,*]; try dsimp only) | (dsimp only)))
/-- What the example has at a place that Bald reads. -/
macro "byte" : tactic => `(tactic| exact u8_is rfl (by rw [len_]; simp) (by simp; decide +kernel))
macro "wide" : tactic => `(tactic| exact u32_is rfl (by rw [len_]; simp) (by simp; decide +kernel))
theorem h0 : Reader.u16 ⟨input,false⟩ 0#usize = ok (.Ok 57058#u16) := u16_is rfl (by rw [len_]; simp) (by simp; decide +kernel)
theorem b2 : Reader.u8 ⟨input,false⟩ 2#usize = ok (.Ok 2#u8) := by byte
theorem b3 : Reader.u8 ⟨input,false⟩ 3#usize = ok (.Ok 1#u8) := by byte
theorem b4 : Reader.u8 ⟨input,false⟩ 4#usize = ok (.Ok 3#u8) := by byte
theorem b5 : Reader.u8 ⟨input,false⟩ 5#usize = ok (.Ok 0#u8) := by byte
theorem b6 : Reader.u8 ⟨input,false⟩ 6#usize = ok (.Ok 248#u8) := by byte
theorem b7 : Reader.u8 ⟨input,false⟩ 7#usize = ok (.Ok 0#u8) := by byte
theorem b44 : Reader.u8 ⟨input,false⟩ 44#usize = ok (.Ok 0#u8) := by byte
theorem w8 : Reader.u32 ⟨input,false⟩ 8#usize = ok (.Ok 1#usize) := by wide
theorem w16 : Reader.u32 ⟨input,false⟩ 16#usize = ok (.Ok 3#usize) := by wide
theorem w20 : Reader.u32 ⟨input,false⟩ 20#usize = ok (.Ok 0#usize) := by wide
theorem w24 : Reader.u32 ⟨input,false⟩ 24#usize = ok (.Ok 20#usize) := by wide
theorem w36 : Reader.u32 ⟨input,false⟩ 36#usize = ok (.Ok 0#usize) := by wide
theorem w40 : Reader.u32 ⟨input,false⟩ 40#usize = ok (.Ok 1#usize) := by wide
macro "plus" a:term:max b:term:max c:term:max : term => `(sum_ (a := $a) (b := $b) (c := $c) (by simp))
theorem two : V3_INDEX = 16#usize ∧ HEADER = 28#usize ∧ MAGIC = 57058#u16 ∧ VERSION_2 = 2#u8 ∧ V3_ATTR = 5#usize := by unfold V3_INDEX HEADER MAGIC VERSION_2 V3_ATTR; simp
theorem next0 : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨0#usize,1#usize⟩ = ok (some 0#usize,⟨1#usize,1#usize⟩) := by
  obtain ⟨n,v,run⟩ := LoopRounds.number 0#usize 1#usize (by simp)
  rw [run,UScalar.eq_of_val_eq (v.trans (by simp : _ = (1#usize : Std.Usize).val))]
theorem next1 : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨1#usize,1#usize⟩ = ok (none,⟨1#usize,1#usize⟩) := LoopRounds.noNumber _ _ (by simp)
theorem step0 : core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨0#u32,1#u32⟩ = ok (some 0#u32,⟨1#u32,1#u32⟩) := by
  obtain ⟨n,v,run⟩ := TraceSteps.more32 0#u32 1#u32 (by simp)
  rw [run,UScalar.eq_of_val_eq (v.trans (by simp : _ = (1#u32 : Std.U32).val))]
theorem step1 : core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨1#u32,1#u32⟩ = ok (none,⟨1#u32,1#u32⟩) := TraceSteps.last32 _ _ (by simp)
theorem zero8 : core.convert.num.FromUsizeU8.from 0#u8 = 0#usize ∧ core.convert.num.FromUsizeU8.from 1#u8 = 1#usize := ⟨UScalar.eq_of_val_eq (by simp),UScalar.eq_of_val_eq (by simp)⟩
theorem size_ : ((51#usize : Std.Usize) > Slice.len input) = False := by
  have : (Slice.len input).val = 51 := by rw [Slice.len_val]; rfl
  simp [this]
theorem fits_ : Usize.checked_mul 1#usize 20#usize = some 20#usize ∧ Usize.checked_add 28#usize 20#usize = some 48#usize := by
  constructor
  · have h := Usize.checked_mul_bv_spec 1#usize 20#usize
    cases e : Usize.checked_mul 1#usize 20#usize with
    | none => rw [e] at h; simp at h; scalar_tac
    | some z => rw [e] at h; exact congrArg some (UScalar.eq_of_val_eq (h.2.1.trans (by simp)))
  · have h := Usize.checked_add_bv_spec 28#usize 20#usize
    cases e : Usize.checked_add 28#usize 20#usize with
    | none => rw [e] at h; simp at h; scalar_tac
    | some z => rw [e] at h; exact congrArg some (UScalar.eq_of_val_eq (h.2.1.trans (by simp)))
theorem whole_ : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) input { «end» := 51#usize } = ok input := by
  have len : (input : Slice Std.U8).length = 51 := rfl
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · exact congrArg ok (Slice.ext _ _ (by rw [Slice.from_val]; simp [List.slice]; rfl))
  · rename_i no; exact absurd (by rw [len]; simp) no
theorem w1 : Reader.u8 ⟨input,false⟩ 49#usize = ok (.Ok 3#u8) := by byte
theorem small_ : address_size 0#u8 = ok (some 1#usize) := by
  have : (0#u8 : Std.U8) &&& 15#u8 = 0#u8 := UScalar.eq_of_val_eq (by decide)
  unfold address_size; simp only [this,lift,bind_ok]; rfl
theorem shr_ {x y : Std.U8} {s : Std.I32} (h : 0 ≤ s.val ∧ s.toNat < 8) (is : (⟨x.bv >>> s.toNat⟩ : Std.U8) = y) : x >>> s = ok y ∧ Std.U8.wrapping_shr x (IScalar.hcast .U32 s) = y :=
  ⟨by rw [← is]; exact Straight.shr x s h,by rw [← is]; exact TraceSteps.shrU8 x s h⟩
theorem s5 : (3#u8 : Std.U8) >>> 5#i32 = ok 0#u8 ∧ Std.U8.wrapping_shr 3#u8 (IScalar.hcast .U32 5#i32) = 0#u8 := shr_ (by decide) (by decide)
theorem s1 : (3#u8 : Std.U8) >>> 1#i32 = ok 1#u8 ∧ Std.U8.wrapping_shr 3#u8 (IScalar.hcast .U32 1#i32) = 1#u8 := shr_ (by decide) (by decide)
theorem ands : (0#u8 : Std.U8) &&& 3#u8 = 0#u8 ∧ (1#u8 : Std.U8) &&& 15#u8 = 1#u8 := by decide
theorem one_ : (1#usize : Std.Usize) <<< (0#u8 : Std.U8) = ok 1#usize ∧ Std.Usize.wrapping_shl 1#usize (UScalar.cast .U32 (0#u8 : Std.U8)) = 1#usize := by
  obtain ⟨z,a,b,v⟩ := TraceSteps.sizeByte 0#u8 (by decide)
  have : z = 1#usize := UScalar.eq_of_val_eq (v.trans (by simp))
  subst this; exact ⟨a,b⟩
theorem rows_ : rows_end ⟨input,false⟩ 48#usize 1#u32 1#usize = ok (.Ok 51#usize) := by
  unfold rows_end rows_end_loop
  have one : rows_end_loop.body ⟨input,false⟩ false 1#usize ⟨0#u32,1#u32⟩ 48#usize = ok (.cont (⟨1#u32,1#u32⟩,51#usize)) := by
    unfold rows_end_loop.body
    run [step0,bind_ok,plus 48#usize 1#usize 49#usize,w1,branch_ok,lift,s5,s1,ands,one_,plus 1#usize 1#usize 2#usize,zero8,(product_ (a := 1#usize) (b := 1#usize) (c := 1#usize) (by simp)),
      plus 2#usize 1#usize 3#usize,plus 48#usize 3#usize 51#usize]
    rfl
  have two : rows_end_loop.body ⟨input,false⟩ false 1#usize ⟨1#u32,1#u32⟩ 51#usize = ok (.done (.Ok 51#usize)) := by
    unfold rows_end_loop.body
    run [step1,bind_ok]
  dsimp only
  exact (LoopRounds.more one).trans (LoopRounds.last two)
theorem not3 : ((20#usize : Std.Usize) = 16#usize) = False := by simp
/-- The row in the table, before Bald knows its section. -/
def raw : Fde := ⟨⟨0#u32,0#u32⟩,28#usize,48#usize,3#usize,1#u32,0#u32,0#i64⟩
def rows1 : alloc.vec.Vec Fde := .from [raw] (by scalar_tac)
def found : Table := ⟨Array.make 3#usize [3#u8,0#u8,248#u8],false,rows1⟩
theorem got28 : ∃ s, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) input { start := 28#usize, «end» := 48#usize } = ok (some s) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [ite_eq_left ⟨by simp,by show (48#usize : Std.Usize).val ≤ 51; simp⟩]; exact ⟨_,rfl⟩
theorem cast_ : UScalar.cast .U32 1#usize = 1#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
theorem more_ : ((51#usize : Std.Usize) > 51#usize) = False ∧ ((48#usize : Std.Usize) > 48#usize) = False := by simp
theorem less_ : (51#usize : Std.Usize)-48#usize = ok 3#usize ∧ Std.Usize.wrapping_sub 51#usize 48#usize = 3#usize := by
  obtain ⟨z,a,b,v⟩ := Straight.minusSize 51#usize 48#usize (by simp)
  have : z = 3#usize := UScalar.eq_of_val_eq (by rw [v]; simp)
  subst this; exact ⟨a,b⟩
theorem first_ : bald_input_types.InputSectionId.from_usize_unchecked 0#usize 0#usize = ok ⟨0#u32,0#u32⟩ := by
  have low : (0#usize : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX := by scalar_tac
  have cast : UScalar.cast .U32 0#usize = 0#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
  simp only [bald_input_types.InputSectionId.from_usize_unchecked,bald_input_types.FileId.from_usize_unchecked,bald_input_types.SectionId.from_usize_unchecked,bald_input_types.InputSectionId.new,lift,bind_ok,cast]
  all_goals simp [massert,low]
theorem pushed_ : (alloc.vec.Vec.new Fde).push ⟨⟨0#u32,0#u32⟩,28#usize,48#usize,3#usize,1#u32,0#u32,0#i64⟩ = ok rows1 := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · rfl
  · rename_i no; exact absurd (by simp; scalar_tac) no
theorem flag_ : (1#u8 &&& F_FRAME_POINTER != 0#u8) = false := by unfold F_FRAME_POINTER; decide
theorem loop_ : table_loop1 20#usize ⟨input,false⟩ ⟨0#usize,1#usize⟩ false 0#usize 28#usize 48#usize 51#usize input false (.new _) = ok (.Ok (found,51#usize)) := by
  unfold table_loop1
  have one : table_loop1.body 20#usize ⟨input,false⟩ false 0#usize 28#usize 48#usize 51#usize input false ⟨0#usize,1#usize⟩ (.new _) = ok (.cont (⟨1#usize,1#usize⟩,rows1)) := by
    unfold table_loop1.body
    obtain ⟨_,g⟩ := got28
    run [g,cast_,more_,less_,first_,pushed_,core.option.Option.ok_or,next0,bind_ok,(product_ (a := 0#usize) (b := 20#usize) (c := 0#usize) (by simp)),plus 28#usize 0#usize 28#usize,plus 28#usize 20#usize 48#usize,plus 28#usize 8#usize 36#usize,plus 28#usize 12#usize 40#usize,
      plus 28#usize 16#usize 44#usize,plus 48#usize 0#usize 48#usize,w36,w40,b44,small_,rows_,branch_ok,lift,two,not3,ite_false]
  have two : table_loop1.body 20#usize ⟨input,false⟩ false 0#usize 28#usize 48#usize 51#usize input false ⟨1#usize,1#usize⟩ rows1 = ok (.done (.Ok (found,51#usize))) := by
    unfold table_loop1.body
    run [next1,bind_ok,plus 0#usize 4#usize 4#usize,plus 0#usize 5#usize 5#usize,plus 0#usize 6#usize 6#usize,plus 0#usize 3#usize 3#usize,b3,b4,b5,b6,branch_ok,lift,flag_]
    rfl
  exact (LoopRounds.more one).trans (LoopRounds.last two)
theorem table_runs : table 20#usize ⟨input,false⟩ 0#usize = ok (.Ok (found,51#usize)) := by
  unfold table
  run [h0,bind_ok,branch_ok,plus 0#usize 2#usize 2#usize,plus 0#usize 7#usize 7#usize,plus 0#usize 28#usize 28#usize,plus 28#usize 0#usize 28#usize,plus 0#usize 20#usize 20#usize,
    plus 0#usize 24#usize 24#usize,plus 28#usize 20#usize 48#usize,plus 0#usize 16#usize 16#usize,plus 48#usize 3#usize 51#usize,plus 0#usize 8#usize 8#usize,b2,b7,w20,w24,w16,w8,lift,two,
    bne_self_eq_false,Bool.false_eq_true,ite_false,not3,zero8,size_,fits_,core.option.Option.and_then,table.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    core.option.Option.ok_or,whole_]
  rw [ite_eq_right (by simp)]
  exact loop_

theorem behind : next_table input 51#usize = ok (.Ok none) := by
  unfold next_table
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) input { start := 51#usize } = ok (.new _) := by
    have len : (input : Slice Std.U8).length = 51 := rfl
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    split
    · exact congrArg ok (Slice.ext _ _ (by rw [Slice.new_val]; simp; exact Nat.le_of_eq len))
    · rename_i no; exact absurd (by rw [len]; simp) no
  run [cut,bind_ok,core.slice.Slice.iter]
  rw [core.slice.iter.IteratorSliceIter.position_eq next_table.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () (fun b => b != 0#u8) (fun _ => rfl)]
  rw [dite_eq_right (by simp),bind_ok]; rfl

theorem type_ : rela.rtype = ok 2#u32 := by
  simp [bald_elf_abi.Rela.rtype,rela,core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar,lift,core.result.Result.expect]
  rw [ite_eq_left (Nat.le_trans Nat.and_le_left (by scalar_tac)),bind_ok]
  exact congrArg ok (by decide)

theorem sym_ : rela.sym = ok 0#u32 := by
  have shift : (2#u64 : Std.U64) >>> 32#i32 = ok ⟨(2#u64 : Std.U64).bv >>> 32⟩ := Straight.shr 2#u64 32#i32 (by decide)
  simp only [bald_elf_abi.Rela.sym,rela,shift,Straight.shrU64 _ 32#i32 (by decide),show (32#i32).toNat = 32 from rfl,core.convert.num.TryFromU32U64.try_from,
    core.num.tryFromUScalar,core.result.Result.expect,lift,bind_ok,bind_tc_ok]
  rw [ite_eq_left (by decide),bind_ok]
  exact congrArg ok (by decide)

theorem left_ : TraceKeep.Left relas [rela] := by
  have one : ∀ (k : Nat), bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next (.Full ⟨.from [rela] (by scalar_tac),k⟩) =
      ok ([rela][k]?,.Full (if k < 1 then ⟨.from [rela] (by scalar_tac),k+1⟩ else ⟨.from [rela] (by scalar_tac),k⟩)) := by
    intro k
    unfold bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
    dsimp only
    rw [TraceStarts.slice_step]
    rw [bind_ok]
    cases k with
    | zero => simp [core.option.Option.copied,Slice.from_val]
    | succ k => simp [core.option.Option.copied,Slice.from_val]
  exact .cons (one 0) (.nil (one 1))

theorem live_ : is_live object_ placements 0#u32 = ok true := by
  unfold is_live bald_input_types.SymbolId.from_u32 bald_input_types.SymbolId.index bald_input_types.ObjectFile.sym_real_section
  have zero : (UScalar.cast .Usize (0#u32 : Std.U32)).val = 0 := TraceStarts.size32 _
  have one : (UScalar.cast .Usize (1#u32 : Std.U32)).val = 1 := TraceStarts.size32 _
  have sym : Slice.index_usize object_.symbols (UScalar.cast .Usize (0#u32 : Std.U32)) = ok ⟨0#u32,2#u8,0#u8,1#u16,0#u64,16#u64⟩ := by
    obtain ⟨y,run,_⟩ := Straight.result (Slice.index_usize_spec object_.symbols (UScalar.cast .Usize (0#u32 : Std.U32)) (by rw [zero]; decide))
    have := TraceLoop.got run
    rw [zero] at this
    cases this; exact run
  have cast : UScalar.cast .U32 (1#u16 : Std.U16) = 1#u32 := UScalar.eq_of_val_eq (by decide)
  have place : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_layout_placement.Placement) placements (UScalar.cast .Usize (1#u32 : Std.U32)) = ok (some ⟨1#u32,0#u64⟩) := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get]
    simp [placements,one]
  have under : ((1#u16 : Std.U16) != bald_elf_types.SHN_UNDEF) = true ∧ ((1#u16 : Std.U16) < bald_elf_types.SHN_LORESERVE) = True := by
    unfold bald_elf_types.SHN_UNDEF bald_elf_types.SHN_LORESERVE; decide
  run [sym,bind_ok,under,cast,lift,bald_input_types.SectionId.from_u32,bald_input_types.SectionId.index,place,ite_true]
  simp [core.option.Option.is_some_and,is_live.closure.Insts.CoreOpsFunctionFnOnceTupleShared3PlacementBool.call_once,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,bald_layout_placement.DROPPED,bald_layout_placement.PlacementTarget.DROPPED]

def kept : alloc.vec.Vec Fde := .from [fde] (by scalar_tac)

theorem pushed {T : Type} (x : T) : (alloc.vec.Vec.new T).push x = ok (.from [x] (by scalar_tac)) := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · rfl
  · rename_i no; exact absurd (by simp; scalar_tac) no

theorem next_row {T : Type} {v w : alloc.vec.Vec T} {x : T} (h : v.val = x::w.val) : alloc.vec.into_iter.IteratorIntoIter.next v = ok (some x,w) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i none_; rw [h] at none_; cases none_
  · rename_i hd tl some_
    rw [h] at some_; cases some_
    exact congrArg (fun z => ok (some _,z)) (alloc.vec.Vec.ext _ _ (alloc.vec.Vec.from_val _ _))

theorem no_row (T : Type) : alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.new T) = ok (none,.new _) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i some_; cases some_

theorem keep_runs : ∃ relas1, keep object_ owner_ placements 2#u32 relas rows1 (.new _) = ok (.Ok (),relas1,kept) := by
  obtain ⟨j,found,_⟩ := TraceKeep.find_left left_ (UScalar.cast .U64 28#usize)
  have site : UScalar.cast .U64 (28#usize : Std.Usize) = 28#u64 := UScalar.eq_of_val_eq (by rw [TraceKeep.size64]; simp)
  rw [site] at found
  have hit : [rela].find? (fun q => decide ((28#u64 : Std.U64).val ≤ q.r_offset.val)) = some rela := by
    have : decide ((28#u64 : Std.U64).val ≤ rela.r_offset.val) = true := by decide
    rw [List.find?_cons,this]
  rw [hit] at found
  have one : keep_loop.body object_ owner_ placements 2#u32 rows1 relas (.new _) = ok (.cont (.new _,j,kept)) := by
    unfold keep_loop.body
    have step : alloc.vec.into_iter.IteratorIntoIter.next rows1 = ok (some raw,.new _) := next_row rfl
    have raws : raw.at = 28#usize := rfl
    have hits : core.option.Option.filter keep.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7RelaBool (some rela) 28#u64 = ok (some rela) := by
      simp [core.option.Option.filter,keep.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7RelaBool.call_once,rela]
    have kinds : ((2#u32 : Std.U32) = 0#u32) = False ∧ ((2#u32 : Std.U32) != 2#u32) = false := by decide
    have push : (alloc.vec.Vec.new Fde).push ⟨owner_,28#usize,raw.fres,raw.fre_len,raw.num_fres,0#u32,rela.r_addend⟩ = ok kept := pushed fde
    run [step,bind_ok,raws,site,found,lift,hits,type_,kinds,sym_,live_,ite_false,Bool.false_eq_true,ite_true,push]
  have two : keep_loop.body object_ owner_ placements 2#u32 (.new _) j kept = ok (.done (.Ok (),j,kept)) := by
    unfold keep_loop.body
    have step : alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.new Fde) = ok (none,.new _) := no_row _
    rw [step,bind_ok]; rfl
  refine ⟨j,?_⟩
  unfold keep keep_loop
  refine (Straight.pass (r := alloc.vec.IntoIteratorVec.into_iter rows1) rfl _).trans ?_
  exact (LoopRounds.more one).trans (LoopRounds.last two)

theorem wide_ : ((20#usize : Std.Usize) = V3_INDEX) = False := by unfold V3_INDEX; simp

theorem tables_runs : bald_sframe.tables 20#usize object_ owner_ placements ⟨input,false⟩ 2#u32 relas = ok (.Ok read) := by
  obtain ⟨j,kept_⟩ := keep_runs
  have last : tables_loop.body 20#usize object_ ⟨input,false⟩ owner_ placements false 2#u32 found.abi j 51#usize kept false = ok (.done (.Ok read)) := by
    unfold tables_loop.body
    run [behind,bind_ok,branch_ok,wide_,ite_false]
    rfl
  unfold tables
  run [table_runs,bind_ok,branch_ok]
  have rows : found.fdes = rows1 := rfl
  run [rows,kept_,bind_ok,branch_ok]
  unfold tables_loop
  exact LoopRounds.last last

/-! ## The plan, and where its functions start -/

theorem sum64 {a b c : Std.U64} (h : a.val+b.val = c.val) : a+b = ok c ∧ Std.U64.wrapping_add a b = c := by
  obtain ⟨z,s,w,v⟩ := Straight.plus64 a b (by rw [h]; scalar_tac)
  cases UScalar.eq_of_val_eq (v.trans h)
  exact ⟨s,w⟩

theorem three : fre_bytes kept.deref = ok 3#u64 := by
  have one : fre_bytes_loop.body ⟨kept.deref,0⟩ 0#u64 = ok (.cont (⟨kept.deref,1⟩,3#u64)) := by
    unfold fre_bytes_loop.body
    have step : core.slice.iter.IteratorSliceIter.next ⟨kept.deref,0⟩ = ok (some fde,⟨kept.deref,1⟩) := TraceStarts.slice_step _ _
    have cast : UScalar.cast .U64 fde.fre_len = 3#u64 := UScalar.eq_of_val_eq (by rw [TraceKeep.size64]; simp [fde])
    run [step,bind_ok,lift,cast,sum64 (a := 0#u64) (b := 3#u64) (c := 3#u64) (by simp)]
  have two : fre_bytes_loop.body ⟨kept.deref,1⟩ 3#u64 = ok (.done 3#u64) := by
    unfold fre_bytes_loop.body
    have step : core.slice.iter.IteratorSliceIter.next ⟨kept.deref,1⟩ = ok (none,⟨kept.deref,1⟩) := TraceStarts.slice_step _ _
    run [step,bind_ok]
  unfold fre_bytes
  refine (Straight.pass (x := (⟨kept.deref,0⟩ : core.slice.iter.Iter Fde)) rfl _).trans ?_
  exact (LoopRounds.more one).trans (LoopRounds.last two)

theorem join_runs : bald_sframe.join files inputs parsed = ok (.Ok joined) := by
  unfold join
  have step : alloc.vec.into_iter.IteratorIntoIter.next parsed = ok (some (.Ok read),.new _) := next_row rfl
  refine (Straight.pass (x := parsed) rfl _).trans ?_
  have bytes_ : fre_bytes (alloc.vec.Vec.deref read.fdes) = ok 3#u64 := three
  run [step,bind_ok,branch_ok,bytes_]
  refine (Straight.pass (x := (⟨.new _,0#usize⟩ : TraceJoin.Rest)) rfl _).trans ?_
  unfold join_loop
  refine LoopRounds.last ?_
  dsimp only
  unfold join_loop.body
  have step : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorVecIntoIter (core.result.Result Input String))
      ⟨.new _,0#usize⟩ = ok (none,⟨.new _,0#usize⟩) := by
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    exact (Straight.pass (r := alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.new (core.result.Result Input String))) (no_row _) _).trans rfl
  run [step,bind_ok]
  rfl

theorem starts_runs : bald_sframe.starts plan outsecs values flags = ok (.Ok out) := by
  unfold starts
  have lens : alloc.vec.Vec.len plan.fdes = 1#usize ∧ alloc.vec.Vec.len plan.synthetic = 1#usize := by
    constructor <;> exact UScalar.eq_of_val_eq (by rw [alloc.vec.Vec.len_val]; simp; rfl)
  run [lens,plus 1#usize 1#usize 2#usize,lift,bind_ok]
  refine (Straight.pass (x := (⟨plan.fdes.deref,0⟩ : core.slice.iter.Iter Fde)) rfl _).trans ?_
  have own_ : plan.synthetic.val = [own] := rfl
  have index (n : Std.U32) (k : Nat) (h : n.val = k) : (UScalar.cast .Usize n).val = k := (TraceStarts.size32 n).trans h
  have at_ {T : Type} (s : Slice T) (i : Std.Usize) (k : Nat) (x : T) (h : i.val = k) (is : s.val[k]? = some x) : Slice.index_usize s i = ok x := by
    subst h
    obtain ⟨y,run,_⟩ := Straight.result (Slice.index_usize_spec s i (List.getElem?_eq_some_iff.mp is).1)
    have := TraceLoop.got run
    rw [is] at this; cases this; exact run
  have value : core.option.Option.and_then starts.closure.Insts.CoreOpsFunctionFnOnceTupleShared6SymbolValueOptionU64 (some (0x1100#u64 : bald_input_types.SymbolValue))
      (flags,UScalar.cast .Usize (0#u32 : Std.U32),UScalar.cast .Usize (0#u32 : Std.U32)) = ok (some 0x1100#u64) := by
    unfold core.option.Option.and_then
    dsimp only [starts.closure.Insts.CoreOpsFunctionFnOnceTupleShared6SymbolValueOptionU64]
    unfold starts.closure.Insts.CoreOpsFunctionFnOnceTupleShared6SymbolValueOptionU64.call_once
    run [at_ flags _ 0 (bytes [0#u8]) (index 0#u32 0 rfl) rfl,at_ (bytes [0#u8]) _ 0 0#u8 (index 0#u32 0 rfl) rfl,bind_ok]
    unfold bald_input_types.SymbolValue.get
    have none_ : (0#u8 &&& bald_input_types.symbol_flags.DEFERRED != 0#u8) = false := by unfold bald_input_types.symbol_flags.DEFERRED; decide
    run [lift,bind_ok,none_,Bool.false_eq_true,ite_false]
  have one : starts_loop0.body plan.synthetic outsecs values flags ⟨plan.fdes.deref,0⟩ (.new _) = ok (.cont (⟨plan.fdes.deref,1⟩,.from [(0x1100#u64,0#usize)] (by scalar_tac))) := by
    unfold starts_loop0.body
    have step : core.slice.iter.IteratorSliceIter.next ⟨plan.fdes.deref,0⟩ = ok (some fde,⟨plan.fdes.deref,1⟩) := TraceStarts.slice_step _ _
    have facts : bald_input_types.InputSectionId.impl.file fde.section = ok 0#u32 ∧ bald_input_types.FileId.index 0#u32 = ok (UScalar.cast .Usize (0#u32 : Std.U32)) ∧ fde.sym = 0#u32 ∧ fde.addend = 0#i64 := ⟨rfl,rfl,rfl,rfl⟩
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.SymbolValue) (.from [(0x1100#u64 : bald_input_types.SymbolValue)] (by scalar_tac)) (UScalar.cast .Usize (0#u32 : Std.U32)) =
        ok (some 0x1100#u64) := by
      simp only [core.slice.Slice.get,core.slice.index.Usize.get]
      simp [index 0#u32 0 rfl]
    have here : Std.U64.wrapping_add_signed 0x1100#u64 0#i64 = 0x1100#u64 := by decide
    have len : alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U64 × Std.Usize)) = 0#usize := UScalar.eq_of_val_eq (by rw [alloc.vec.Vec.len_val]; simp)
    run [step,bind_ok,facts,lift,at_ values _ 0 _ (index 0#u32 0 rfl) rfl,got,value,core.option.Option.Insts.AnyhowContextTNever.context,branch_ok,here,len,pushed]
  have two : starts_loop0.body plan.synthetic outsecs values flags ⟨plan.fdes.deref,1⟩ (.from [(0x1100#u64,0#usize)] (by scalar_tac)) = ok (.done (.Ok out)) := by
    unfold starts_loop0.body
    have step : core.slice.iter.IteratorSliceIter.next ⟨plan.fdes.deref,1⟩ = ok (none,⟨plan.fdes.deref,1⟩) := TraceStarts.slice_step _ _
    have first : starts_loop0_loop0.body outsecs ⟨plan.synthetic.deref,0⟩ (.from [(0x1100#u64,0#usize)] (by scalar_tac)) = ok (.cont (⟨plan.synthetic.deref,1⟩,out)) := by
      unfold starts_loop0_loop0.body
      have step : core.slice.iter.IteratorSliceIter.next ⟨plan.synthetic.deref,0⟩ = ok (some own,⟨plan.synthetic.deref,1⟩) := TraceStarts.slice_step _ _
      have facts : bald_layout_merge_types.OutputSectionId.index own.section = ok (UScalar.cast .Usize (0#u32 : Std.U32)) ∧ outsec.addr = 0x1110#u64 ∧ own.offset = 0#u64 := ⟨rfl,rfl,rfl⟩
      have len : alloc.vec.Vec.len (.from [((0x1100#u64 : Std.U64),(0#usize : Std.Usize))] (by scalar_tac)) = 1#usize := UScalar.eq_of_val_eq (by rw [alloc.vec.Vec.len_val]; simp)
      have push : (alloc.vec.Vec.from [((0x1100#u64 : Std.U64),(0#usize : Std.Usize))] (by scalar_tac)).push (0x1110#u64,1#usize) = ok out := by
        unfold alloc.vec.Vec.push
        dsimp only
        split
        · rfl
        · rename_i no; exact absurd (by simp; scalar_tac) no
      run [step,bind_ok,facts,at_ outsecs _ 0 outsec (index 0#u32 0 rfl) rfl,sum64 (a := 0x1110#u64) (b := 0#u64) (c := 0x1110#u64) (by simp),len,push,lift]
    have second : starts_loop0_loop0.body outsecs ⟨plan.synthetic.deref,1⟩ out = ok (.done out) := by
      unfold starts_loop0_loop0.body
      have step : core.slice.iter.IteratorSliceIter.next ⟨plan.synthetic.deref,1⟩ = ok (none,⟨plan.synthetic.deref,1⟩) := TraceStarts.slice_step _ _
      run [step,bind_ok]
    have both : starts_loop0_loop0 ⟨plan.synthetic.deref,0⟩ outsecs (.from [(0x1100#u64,0#usize)] (by scalar_tac)) = ok out := by
      unfold starts_loop0_loop0
      exact (LoopRounds.more first).trans (LoopRounds.last second)
    run [step,bind_ok]
    refine (Straight.pass (x := (⟨plan.synthetic.deref,0⟩ : core.slice.iter.Iter Synthetic)) rfl _).trans ?_
    run [both,bind_ok]
  unfold starts_loop0
  exact (LoopRounds.more one).trans (LoopRounds.last two)

/-! ## The joined table -/

theorem fde_ : FDE = 20#usize := by unfold FDE; rfl

/-- The bytes of a number, as the writer puts them. -/
def four (n : Std.U32) : Slice Std.U8 := Array.to_slice (core.num.U32.to_le_bytes n)
theorem four_len (n : Std.U32) : (four n).val.length = 4 := by simp [four]
theorem bytes4_ (n : Std.U32) : bytes4 n false = ok (core.num.U32.to_le_bytes n) := rfl

theorem sized_ (p q : Std.Usize) (h : p.val+4 = q.val) : size_field 20#usize p = ok q := by
  unfold size_field
  have := sum_ (a := p) (b := 4#usize) (c := q) (by simpa using h)
  run [wide_,ite_false,this,lift]

/-- A start that is `n` bytes behind the table. -/
theorem start_runs {t : Slice Std.U8} {p q : Std.Usize} {start base d : Std.U64} {i : Std.I64} {r : Std.I32} {n : Std.U32} (room : q.val ≤ t.val.length) (next : p.val+4 = q.val)
    (h1 : core.num.U64.wrapping_sub start base = d) (h2 : UScalar.hcast .I64 d = i) (h3 : core.convert.num.TryFromI32I64.try_from i = ok (.Ok r)) (h4 : IScalar.hcast .U32 r = n) :
    ∃ t', write_start 20#usize t p start base false = ok (.Ok (),t') ∧ t'.val = TraceStore.put t.val p.val (four n).val := by
  obtain ⟨s,back,t',m,c,b,v⟩ := store_ (l := t) (a := p) (b := q) (x := four n) (by omega) room (by rw [four_len]; omega)
  refine ⟨t',?_,v⟩
  have := sum_ (a := p) (b := 4#usize) (c := q) (by simpa using next)
  unfold write_start
  unfold four at c b
  run [h1,lift,bind_ok,wide_,ite_false,h2,h3,this,m,h4,bytes4_,c,b]

theorem small_num (x : Std.Usize) (y : Std.U32) (h : x.val = y.val) : UScalar.cast .U32 x = y :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,h]; exact Nat.mod_eq_of_lt y.bv.isLt)

/-- The row of the object. -/
theorem input_runs {t : Slice Std.U8} (long : t.val.length = 77) :
    ∃ t', write_input 20#usize t 28#usize (68#usize,0#u32) fde input false = ok (3#usize,t') ∧
      t'.val = TraceStore.put (TraceStore.put (TraceStore.put (TraceStore.put t.val 32 (Stub.field input.val 32 4)) 36 (four 0#u32).val) 40 (Stub.field input.val 40 8)) 68 (Stub.field input.val 48 3) := by
  have len : input.val.length = 51 := rfl
  have fieldLen (p n : Nat) (h : p+n ≤ 51) : (Stub.field input.val p n).length = n := by simp [Stub.field,len]; omega
  obtain ⟨p1,i1,j1⟩ := part_ (l := input) (a := 32#usize) (b := 36#usize) (by simp) (by rw [len]; simp)
  obtain ⟨p2,i2,j2⟩ := part_ (l := input) (a := 40#usize) (b := 48#usize) (by simp) (by rw [len]; simp)
  obtain ⟨p3,i3,j3⟩ := part_ (l := input) (a := 48#usize) (b := 51#usize) (by simp) (by rw [len]; simp)
  simp only [show (36#usize : Std.Usize).val-(32#usize : Std.Usize).val = 4 by simp,show (48#usize : Std.Usize).val-(40#usize : Std.Usize).val = 8 by simp,
    show (51#usize : Std.Usize).val-(48#usize : Std.Usize).val = 3 by simp,show (32#usize : Std.Usize).val = 32 by simp,show (40#usize : Std.Usize).val = 40 by simp,show (48#usize : Std.Usize).val = 48 by simp] at j1 j2 j3
  obtain ⟨s1,b1,t1,m1,c1,r1,v1⟩ := store_ (l := t) (a := 32#usize) (b := 36#usize) (x := p1) (by simp) (by rw [long]; simp) (by rw [j1,fieldLen _ _ (by decide)]; simp)
  have l1 : t1.val.length = 77 := by rw [v1,TraceStore.put_length (by rw [j1,fieldLen _ _ (by decide),long]; simp)]; exact long
  obtain ⟨s2,b2,t2,m2,c2,r2,v2⟩ := store_ (l := t1) (a := 36#usize) (b := 40#usize) (x := four 0#u32) (by simp) (by rw [l1]; simp) (by rw [four_len]; simp)
  have l2 : t2.val.length = 77 := by rw [v2,TraceStore.put_length (by rw [four_len,l1]; simp)]; exact l1
  obtain ⟨s3,b3,t3,m3,c3,r3,v3⟩ := store_ (l := t2) (a := 40#usize) (b := 48#usize) (x := p2) (by simp) (by rw [l2]; simp) (by rw [j2,fieldLen _ _ (by decide)]; simp)
  have l3 : t3.val.length = 77 := by rw [v3,TraceStore.put_length (by rw [j2,fieldLen _ _ (by decide),l2]; simp)]; exact l2
  obtain ⟨s4,b4,t4,m4,c4,r4,v4⟩ := store_ (l := t3) (a := 68#usize) (b := 71#usize) (x := p3) (by simp) (by rw [l3]; simp) (by rw [j3,fieldLen _ _ (by decide)]; simp)
  refine ⟨t4,?_,by rw [v4,v3,v2,v1,j1,j2,j3]; simp⟩
  have facts : fde.at = 28#usize ∧ fde.fres = 48#usize ∧ fde.fre_len = 3#usize := ⟨rfl,rfl,rfl⟩
  unfold four at c2 r2
  unfold write_input
  run [facts,sized_ 28#usize 32#usize (by simp),bind_ok,lift,plus 32#usize 4#usize 36#usize,m1,i1,c1,r1,plus 32#usize 8#usize 40#usize,m2,bytes4_,c2,r2,fde_,ite_true,plus 28#usize 12#usize 40#usize,
    plus 28#usize 20#usize 48#usize,m3,i2,c3,r3,plus 68#usize 3#usize 71#usize,m4,plus 48#usize 3#usize 51#usize,i3,c4,r4]

/-- The row of Bald's own code. -/
theorem own_runs {t : Slice Std.U8} (long : t.val.length = 77) :
    ∃ t', write_synthetic 20#usize t 48#usize (71#usize,3#u32) own false = ok (6#usize,t') ∧
      t'.val = TraceStore.put (TraceStore.put (TraceStore.put (TraceStore.put (TraceStore.put t.val 52 (four 16#u32).val) 56 (four 3#u32).val) 60 (four 2#u32).val) 64 [0#u8,0#u8,0#u8,0#u8]) 71 own.fres.val := by
  let info : Slice Std.U8 := Array.to_slice (Array.make 4#usize [0#u8,0#u8,0#u8,0#u8])
  have infoIs : info.val = [0#u8,0#u8,0#u8,0#u8] := rfl
  have infoLen : info.val.length = 4 := rfl
  have fresLen : own.fres.val.length = 6 := rfl
  obtain ⟨s1,b1,t1,m1,c1,r1,v1⟩ := store_ (l := t) (a := 52#usize) (b := 56#usize) (x := four 16#u32) (by simp) (by rw [long]; simp) (by rw [four_len]; simp)
  have l1 : t1.val.length = 77 := by rw [v1,TraceStore.put_length (by rw [four_len,long]; simp)]; exact long
  obtain ⟨s2,b2,t2,m2,c2,r2,v2⟩ := store_ (l := t1) (a := 56#usize) (b := 60#usize) (x := four 3#u32) (by simp) (by rw [l1]; simp) (by rw [four_len]; simp)
  have l2 : t2.val.length = 77 := by rw [v2,TraceStore.put_length (by rw [four_len,l1]; simp)]; exact l1
  obtain ⟨s3,b3,t3,m3,c3,r3,v3⟩ := store_ (l := t2) (a := 60#usize) (b := 64#usize) (x := four 2#u32) (by simp) (by rw [l2]; simp) (by rw [four_len]; simp)
  have l3 : t3.val.length = 77 := by rw [v3,TraceStore.put_length (by rw [four_len,l2]; simp)]; exact l2
  obtain ⟨s4,b4,t4,m4,c4,r4,v4⟩ := store_ (l := t3) (a := 64#usize) (b := 68#usize) (x := info) (by simp) (by rw [l3]; simp) (by rw [infoLen]; simp)
  have l4 : t4.val.length = 77 := by rw [v4,TraceStore.put_length (by rw [infoLen,l3]; simp)]; exact l3
  obtain ⟨s5,b5,t5,m5,c5,r5,v5⟩ := store_ (l := t4) (a := 71#usize) (b := 77#usize) (x := own.fres) (by simp) (by rw [l4]; simp) (by rw [fresLen]; simp)
  refine ⟨t5,?_,by rw [v5,v4,v3,v2,v1,infoIs]; simp⟩
  have facts : own.size = 16#u32 ∧ Slice.len own.fres = 6#usize ∧ own.info = 0#u8 ∧ own.rep = 0#u8 := ⟨rfl,UScalar.eq_of_val_eq (by rw [Slice.len_val]; simp; rfl),rfl,rfl⟩
  have cast : UScalar.cast .U32 (6#usize : Std.Usize) = 6#u32 := small_num _ _ (by simp)
  have third : (6#u32 : Std.U32)/3#u32 = ok 2#u32 := by
    obtain ⟨z,run,v⟩ := TraceOwn.third_ok 6#u32
    rw [run,UScalar.eq_of_val_eq (v.trans (by simp) : z.val = (2#u32 : Std.U32).val)]
  unfold four at c1 r1 c2 r2 c3 r3
  unfold write_synthetic
  run [facts,cast,third,sized_ 48#usize 52#usize (by simp),bind_ok,lift,plus 52#usize 4#usize 56#usize,m1,bytes4_,c1,r1,plus 52#usize 8#usize 60#usize,m2,c2,r2,wide_,ite_false,fde_,plus 48#usize 12#usize 60#usize,
    plus 48#usize 16#usize 64#usize,m3,c3,r3,plus 48#usize 20#usize 68#usize,m4]
  rw [c4]
  run [bind_ok,r4,plus 71#usize 6#usize 77#usize,m5,c5,r5]

theorem number_runs {t : Slice Std.U8} {p q : Std.Usize} {n : Std.U32} {rest : List (Std.Usize × Std.U32)} (long : t.val.length = 77) (next : p.val+4 = q.val) (low : q.val ≤ 77) :
    ∃ t', header_loop.body 20#usize false ⟨(p,n)::rest⟩ t = ok (.cont (⟨rest⟩,t')) ∧ t'.val = TraceStore.put t.val p.val (four n).val ∧ t'.val.length = 77 := by
  obtain ⟨s,back,t',m,c,b,v⟩ := store_ (l := t) (a := p) (b := q) (x := four n) (by omega) (by omega) (by rw [four_len]; omega)
  refine ⟨t',?_,v,by rw [v,TraceStore.put_length (by rw [four_len]; omega)]; exact long⟩
  have := sum_ (a := p) (b := 4#usize) (c := q) (by simpa using next)
  have step : core.array.iter.IntoIter.next (N := 5#usize) ⟨(p,n)::rest⟩ = ok (some (p,n),⟨rest⟩) := rfl
  have call : header.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU84.call 20#usize false n = ok (core.num.U32.to_le_bytes n) := rfl
  unfold four at c b
  unfold header_loop.body
  run [step,bind_ok,this,lift,m,call,c,b]

theorem header_runs : ∃ t, header 20#usize empty false abi false (2#u32,3#u32,9#u32) = ok t ∧
    t.val = TraceStore.put (TraceStore.put (TraceStore.put (TraceStore.put (TraceStore.put ((TraceStore.put (((TraceStore.put empty.val 0 (core.num.U16.to_le_bytes 57058#u16).val).set 2 2#u8).set 3 1#u8) 4 abi.val).set 7 0#u8)
      8 (four 2#u32).val) 12 (four 3#u32).val) 16 (four 9#u32).val) 20 (four 0#u32).val) 24 (four 40#u32).val := by
  let magic : Slice Std.U8 := Array.to_slice (core.num.U16.to_le_bytes 57058#u16)
  have magicLen : magic.val.length = 2 := by simp [magic]
  have abiLen : (Array.to_slice abi).val.length = 3 := rfl
  have long : empty.val.length = 77 := rfl
  obtain ⟨s1,b1,t1,m1,c1,r1,v1⟩ := store_to (l := empty) (b := 2#usize) (x := magic) (by rw [long]; simp) (by rw [magicLen]; simp)
  have l1 : t1.val.length = 77 := by rw [v1,TraceStore.put_length (by rw [magicLen,long]; simp)]; exact long
  obtain ⟨t2,u2,v2⟩ := update_ (l := t1) (i := 2#usize) 2#u8 (by rw [l1]; simp)
  have l2 : t2.val.length = 77 := by rw [v2,List.length_set]; exact l1
  obtain ⟨t3,u3,v3⟩ := update_ (l := t2) (i := 3#usize) 1#u8 (by rw [l2]; simp)
  have l3 : t3.val.length = 77 := by rw [v3,List.length_set]; exact l2
  obtain ⟨s4,b4,t4,m4,c4,r4,v4⟩ := store_ (l := t3) (a := 4#usize) (b := 7#usize) (x := Array.to_slice abi) (by simp) (by rw [l3]; simp) (by rw [abiLen]; simp)
  have l4 : t4.val.length = 77 := by rw [v4,TraceStore.put_length (by rw [abiLen,l3]; simp)]; exact l3
  obtain ⟨t5,u5,v5⟩ := update_ (l := t4) (i := 7#usize) 0#u8 (by rw [l4]; simp)
  have l5 : t5.val.length = 77 := by rw [v5,List.length_set]; exact l4
  obtain ⟨t6,n6,v6,l6⟩ := number_runs (t := t5) (p := 8#usize) (q := 12#usize) (n := 2#u32) (rest := [(12#usize,3#u32),(16#usize,9#u32),(20#usize,0#u32),(24#usize,40#u32)]) l5 (by simp) (by simp)
  obtain ⟨t7,n7,v7,l7⟩ := number_runs (t := t6) (p := 12#usize) (q := 16#usize) (n := 3#u32) (rest := [(16#usize,9#u32),(20#usize,0#u32),(24#usize,40#u32)]) l6 (by simp) (by simp)
  obtain ⟨t8,n8,v8,l8⟩ := number_runs (t := t7) (p := 16#usize) (q := 20#usize) (n := 9#u32) (rest := [(20#usize,0#u32),(24#usize,40#u32)]) l7 (by simp) (by simp)
  obtain ⟨t9,n9,v9,l9⟩ := number_runs (t := t8) (p := 20#usize) (q := 24#usize) (n := 0#u32) (rest := [(24#usize,40#u32)]) l8 (by simp) (by simp)
  obtain ⟨t10,n10,v10,l10⟩ := number_runs (t := t9) (p := 24#usize) (q := 28#usize) (n := 40#u32) (rest := []) l9 (by simp) (by simp)
  refine ⟨t10,?_,by rw [v10,v9,v8,v7,v6,v5,v4,v3,v2,v1]; simp [magic]⟩
  have last : header_loop.body 20#usize false ⟨[]⟩ t10 = ok (.done t10) := by
    unfold header_loop.body
    have step : core.array.iter.IntoIter.next (N := 5#usize) (⟨[]⟩ : core.array.iter.IntoIter (Std.Usize × Std.U32) 5#usize) = ok (none,⟨[]⟩) := rfl
    run [step,bind_ok]
  have flags_ : F_FDE_SORTED ||| 0#u8 = 1#u8 := by unfold F_FDE_SORTED; decide
  have cast : UScalar.cast .U32 (20#usize : Std.Usize) = 20#u32 := small_num _ _ (by simp)
  have forty : (2#u32 : Std.U32)*20#u32 = ok 40#u32 ∧ Std.U32.wrapping_mul 2#u32 20#u32 = 40#u32 := by
    obtain ⟨z,a,b,v⟩ := Straight.times32 2#u32 20#u32 (by scalar_tac)
    have : z = 40#u32 := UScalar.eq_of_val_eq (by rw [v]; simp)
    subst this; exact ⟨a,b⟩
  unfold header
  run [two,Bool.false_eq_true,ite_false,bind_ok,lift]
  run [m1,bind_ok]
  rw [c1]
  run [bind_ok,not3,ite_false,Bool.false_eq_true,r1,flags_,u2,u3,m4,lift]
  rw [c4]
  run [bind_ok,r4,u5,cast,forty,lift]
  refine (Straight.pass (x := (⟨[(8#usize,2#u32),(12#usize,3#u32),(16#usize,9#u32),(20#usize,0#u32),(24#usize,40#u32)]⟩ : core.array.iter.IntoIter (Std.Usize × Std.U32) 5#usize)) rfl _).trans ?_
  unfold header_loop
  exact (LoopRounds.more n6).trans ((LoopRounds.more n7).trans ((LoopRounds.more n8).trans ((LoopRounds.more n9).trans ((LoopRounds.more n10).trans (LoopRounds.last last)))))

/-- The sum of one number. -/
theorem lone {I : Type} {it : core.iter.traits.iterator.Iterator I Std.U32} {i j k : I} {x : Std.U32} (one : it.next i = ok (some x,j)) (two : it.next j = ok (none,k))
    {add : Std.U32 → Std.U32 → Result Std.U32} (sum : add 0#u32 x = ok x) : core.iter.traits.accum.integerSum 0#u32 add it i = ok x := by
  have a : core.iter.traits.accum.sumStep it add (i,0#u32) = ok (.cont (j,x)) := by
    unfold core.iter.traits.accum.sumStep; run [one,bind_ok,sum]
  have b : core.iter.traits.accum.sumStep it add (j,x) = ok (.done x) := by
    unfold core.iter.traits.accum.sumStep; run [two,bind_ok]
  unfold core.iter.traits.accum.integerSum
  exact (LoopRounds.more a).trans (LoopRounds.last b)

theorem sum32 {a b c : Std.U32} (h : a.val+b.val = c.val) : a+b = ok c ∧ Std.U32.wrapping_add a b = c := by
  obtain ⟨z,s,w,v⟩ := Straight.plus32 a b (by rw [h]; scalar_tac)
  cases UScalar.eq_of_val_eq (v.trans h)
  exact ⟨s,w⟩

theorem row_bytes_ : Plan.row_bytes plan = ok 9#u64 := by
  unfold Plan.row_bytes
  have old : Version.Insts.CoreCmpPartialEqVersion.eq plan.version Version.V3 = ok false := rfl
  have bytes_ : plan.fre_bytes = 9#u64 := rfl
  have cast : UScalar.cast .U64 (0#usize : Std.Usize) = 0#u64 := UScalar.eq_of_val_eq (by rw [TraceKeep.size64]; simp)
  run [old,bind_ok,Bool.false_eq_true,ite_false,lift,cast,bytes_,sum64 (a := 9#u64) (b := 0#u64) (c := 9#u64) (by simp)]

/-- The table without rows: the header, and zeros. -/
def headed : List Std.U8 := TraceStore.put (TraceStore.put (TraceStore.put (TraceStore.put (TraceStore.put ((TraceStore.put (((TraceStore.put empty.val 0 (core.num.U16.to_le_bytes 57058#u16).val).set 2 2#u8).set 3 1#u8) 4 abi.val).set 7 0#u8)
      8 (four 2#u32).val) 12 (four 3#u32).val) 16 (four 9#u32).val) 20 (four 0#u32).val) 24 (four 40#u32).val

theorem write_runs : write_sorted 20#usize empty plan 0x10b0#u64 files order = ok (.Ok (),output_) := by
  obtain ⟨t0,h0,v0⟩ := header_runs
  have v0 : t0.val = headed := v0
  have l0 : t0.val.length = 77 := by rw [v0]; decide +kernel
  have third : t0.val[3]? = some 1#u8 := by rw [v0]; decide +kernel
  have at_ {T : Type} (s : Slice T) (i : Std.Usize) (k : Nat) (x : T) (h : i.val = k) (is : s.val[k]? = some x) : Slice.index_usize s i = ok x := by
    subst h
    obtain ⟨y,run,_⟩ := Straight.result (Slice.index_usize_spec s i (List.getElem?_eq_some_iff.mp is).1)
    have := TraceLoop.got run
    rw [is] at this; cases this; exact run
  obtain ⟨t1,u1,v1⟩ := update_ (l := t0) (i := 3#usize) 1#u8 (by rw [l0]; simp)
  have l1 : t1.val.length = 77 := by rw [v1,List.length_set]; exact l0
  -- The row of the object.
  obtain ⟨t2,w2,v2⟩ := start_runs (t := t1) (p := 28#usize) (q := 32#usize) (start := 0x1100#u64) (base := 0x10b0#u64) (d := 0x50#u64) (i := 0x50#i64) (r := 0x50#i32) (n := 0x50#u32)
    (by rw [l1]; simp) (by simp) (by decide) (by decide) (by rfl) (by decide)
  have l2 : t2.val.length = 77 := by rw [v2,TraceStore.put_length (by rw [four_len,l1]; simp)]; exact l1
  obtain ⟨t3,w3,v3⟩ := input_runs l2
  have l3 : t3.val.length = 77 := by rw [v3,v2,v1,v0]; decide +kernel
  -- The row of Bald's own code.
  obtain ⟨t4,w4,v4⟩ := start_runs (t := t3) (p := 48#usize) (q := 52#usize) (start := 0x1110#u64) (base := 0x10b0#u64) (d := 0x60#u64) (i := 0x60#i64) (r := 0x60#i32) (n := 0x60#u32)
    (by rw [l3]; simp) (by simp) (by decide) (by decide) (by rfl) (by decide)
  have l4 : t4.val.length = 77 := by rw [v4,TraceStore.put_length (by rw [four_len,l3]; simp)]; exact l3
  obtain ⟨t5,w5,v5⟩ := own_runs l4
  have same : t5 = output_ := Slice.ext _ _ (by
    rw [v5,v4,v3,v2,v1,v0]
    simp only [show (48#usize : Std.Usize).val = 48 by simp,show (28#usize : Std.Usize).val = 28 by simp,show (3#usize : Std.Usize).val = 3 by simp]
    decide +kernel)
  subst same
  have step (k : Nat) (c c' : Std.Usize) (x : Std.U64 × Std.Usize) (is : order.val[k]? = some x) (next : c.val+1 = c'.val) :
      core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.Usize)) ⟨⟨order,k⟩,c⟩ = ok (some (c,x),⟨⟨order,k+1⟩,c'⟩) := by
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    have inner : core.slice.iter.IteratorSliceIter.next ⟨order,k⟩ = ok (some x,⟨order,k+1⟩) := by
      rw [TraceStarts.slice_step,is,ite_eq_left (List.getElem?_eq_some_iff.mp is).1]
    have more := (sum_ (a := c) (b := 1#usize) (c := c') (by simpa using next)).1
    refine (Straight.pass (r := core.slice.iter.IteratorSliceIter.next ⟨order,k⟩) inner _).trans ?_
    run [more,bind_ok]
  have done_ (c : Std.Usize) : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.Usize)) ⟨⟨order,2⟩,c⟩ = ok (none,⟨⟨order,2⟩,c⟩) := by
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    exact (Straight.pass (r := core.slice.iter.IteratorSliceIter.next ⟨order,2⟩) (TraceStarts.slice_step _ _) _).trans rfl
  have index (n : Std.U32) (k : Nat) (h : n.val = k) : (UScalar.cast .Usize n).val = k := (TraceStarts.size32 n).trans h
  have get_ (s : Slice Fde) (i : Std.Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fde) s i = ok s.val[i.val]? := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get]
  have get0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fde) plan.fdes.deref 0#usize = ok (some fde) := by
    rw [get_,show (0#usize : Std.Usize).val = 0 by simp]; rfl
  have get1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fde) plan.fdes.deref 1#usize = ok none := by
    rw [get_,show (1#usize : Std.Usize).val = 1 by simp]; rfl
  have lens : alloc.vec.Vec.len plan.fdes = 1#usize ∧ alloc.vec.Vec.len plan.synthetic = 1#usize := by
    constructor <;> exact UScalar.eq_of_val_eq (by rw [alloc.vec.Vec.len_val]; simp; rfl)
  have object0 : Slice.index_usize files (UScalar.cast .Usize (0#u32 : Std.U32)) = ok object_ := at_ files _ 0 object_ (index 0#u32 0 rfl) rfl
  have facts : bald_input_types.InputSectionId.impl.file fde.section = ok 0#u32 ∧ bald_input_types.FileId.index 0#u32 = ok (UScalar.cast .Usize (0#u32 : Std.U32)) ∧
      bald_input_types.InputSectionId.impl.section fde.section = ok 2#u32 ∧ (∀ i, bald_input_types.ObjectFile.section_bytes object_ i = ok (.Ok input)) := ⟨rfl,rfl,rfl,fun _ => rfl⟩
  have index2 : bald_input_types.SectionId.index 2#u32 = ok (UScalar.cast .Usize (2#u32 : Std.U32)) := rfl
  have cast0 : UScalar.cast .U32 (0#usize : Std.Usize) = 0#u32 := small_num _ _ (by simp)
  have cast2 : UScalar.cast .U32 (2#usize : Std.Usize) = 2#u32 := small_num _ _ (by simp)
  have cast3 : UScalar.cast .U32 (3#usize : Std.Usize) = 3#u32 := small_num _ _ (by simp)
  have cast9 : UScalar.cast .U32 (9#u64 : Std.U64) = 9#u32 := UScalar.eq_of_val_eq (by decide)
  have head_ : HEADER = 28#usize := two.2.1
  have none_left : (1#usize : Std.Usize)-1#usize = ok 0#usize ∧ Std.Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
    obtain ⟨z,a,b,v⟩ := Straight.minusSize 1#usize 1#usize (by simp)
    have : z = 0#usize := UScalar.eq_of_val_eq (by rw [v]; simp)
    subst this; exact ⟨a,b⟩
  have own0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Synthetic) plan.synthetic 0#usize = ok own := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    have here : plan.synthetic[(0#usize : Std.Usize)]? = some own := by
      show plan.synthetic.val[(0#usize : Std.Usize).val]? = some own
      rw [show (0#usize : Std.Usize).val = 0 by simp]; rfl
    split
    · rename_i none_; exact absurd (here.symm.trans none_) (by simp)
    · rename_i y some_; exact congrArg ok (Option.some.inj (some_.symm.trans here))
  have r1 : write_sorted_loop.body 20#usize plan.fdes plan.synthetic 0x10b0#u64 files false 68#usize ⟨⟨order,0⟩,0#usize⟩ t1 0#usize = ok (.cont (⟨⟨order,1⟩,1#usize⟩,t3,3#usize)) := by
    unfold write_sorted_loop.body
    run [step 0 0#usize 1#usize (0x1100#u64,0#usize) rfl (by simp),bind_ok,product_ (a := 0#usize) (b := 20#usize) (c := 0#usize) (by simp),head_,plus 28#usize 0#usize 28#usize,w2,branch_ok,
      plus 68#usize 0#usize 68#usize,lift,cast0,get0,facts,object0,index2,w3,plus 0#usize 3#usize 3#usize]
  have r2 : write_sorted_loop.body 20#usize plan.fdes plan.synthetic 0x10b0#u64 files false 68#usize ⟨⟨order,1⟩,1#usize⟩ t3 3#usize = ok (.cont (⟨⟨order,2⟩,2#usize⟩,output_,9#usize)) := by
    unfold write_sorted_loop.body
    run [step 1 1#usize 2#usize (0x1110#u64,1#usize) rfl (by simp),bind_ok,product_ (a := 1#usize) (b := 20#usize) (c := 20#usize) (by simp),head_,plus 28#usize 20#usize 48#usize,w4,branch_ok,
      plus 68#usize 3#usize 71#usize,lift,cast3,get1,lens,none_left,own0,w5,plus 3#usize 6#usize 9#usize]
  have r3 : write_sorted_loop.body 20#usize plan.fdes plan.synthetic 0x10b0#u64 files false 68#usize ⟨⟨order,2⟩,2#usize⟩ output_ 9#usize = ok (.done (.Ok (),output_)) := by
    unfold write_sorted_loop.body
    run [done_,bind_ok]
  have sums : ∀ {add : Std.U32 → Std.U32 → Result Std.U32}, (∀ x, add 0#u32 x = ok x) →
      core.iter.traits.accum.integerSum 0#u32 add (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Fde) (write_sorted.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5FdeU32 20#usize))
        ⟨⟨plan.fdes.deref,0⟩,()⟩ = ok 1#u32 ∧
      core.iter.traits.accum.integerSum 0#u32 add (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Synthetic) (write_sorted.closure.Insts.CoreOpsFunctionFnMutTupleShared5SyntheticU32 20#usize))
        ⟨⟨plan.synthetic.deref,0⟩,()⟩ = ok 2#u32 := by
    intro add zero
    have a0 : core.slice.iter.IteratorSliceIter.next ⟨plan.fdes.deref,0⟩ = ok (some fde,⟨plan.fdes.deref,1⟩) := TraceStarts.slice_step _ _
    have a1 : core.slice.iter.IteratorSliceIter.next ⟨plan.fdes.deref,1⟩ = ok (none,⟨plan.fdes.deref,1⟩) := TraceStarts.slice_step _ _
    have c0 : core.slice.iter.IteratorSliceIter.next ⟨plan.synthetic.deref,0⟩ = ok (some own,⟨plan.synthetic.deref,1⟩) := TraceStarts.slice_step _ _
    have c1 : core.slice.iter.IteratorSliceIter.next ⟨plan.synthetic.deref,1⟩ = ok (none,⟨plan.synthetic.deref,1⟩) := TraceStarts.slice_step _ _
    have call0 : write_sorted.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5FdeU32.call_mut 20#usize () fde = ok (1#u32,()) := rfl
    have call1 : write_sorted.closure.Insts.CoreOpsFunctionFnMutTupleShared5SyntheticU32.call_mut 20#usize () own = ok (2#u32,()) := by
      unfold write_sorted.closure.Insts.CoreOpsFunctionFnMutTupleShared5SyntheticU32.call_mut
      have len : Slice.len own.fres = 6#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val]; simp; rfl)
      have third : (6#u32 : Std.U32)/3#u32 = ok 2#u32 := by
        obtain ⟨z,run,v⟩ := TraceOwn.third_ok 6#u32
        rw [run,UScalar.eq_of_val_eq (v.trans (by simp) : z.val = (2#u32 : Std.U32).val)]
      run [len,small_num (6#usize : Std.Usize) 6#u32 (by simp),lift,bind_ok,third]
    refine ⟨lone (j := ⟨⟨plan.fdes.deref,1⟩,()⟩) (k := ⟨⟨plan.fdes.deref,1⟩,()⟩) ?_ ?_ (zero _),lone (j := ⟨⟨plan.synthetic.deref,1⟩,()⟩) (k := ⟨⟨plan.synthetic.deref,1⟩,()⟩) ?_ ?_ (zero _)⟩ <;>
      show core.iter.adapters.map.Map.next _ _ _ = _ <;> unfold core.iter.adapters.map.Map.next
    · exact (Straight.pass a0 _).trans ((Straight.pass call0 _).trans rfl)
    · exact (Straight.pass a1 _).trans rfl
    · exact (Straight.pass c0 _).trans ((Straight.pass call1 _).trans rfl)
    · exact (Straight.pass c1 _).trans rfl
  have zero (x : Std.U32) : (0#u32 : Std.U32)+x = ok x ∧ UScalar.wrapping_add 0#u32 x = x := sum32 (a := 0#u32) (b := x) (c := x) (by simp)
  have checked := sums (add := fun a b => a+b) fun x => (zero x).1
  have wrapping := sums (add := fun a b => ok (UScalar.wrapping_add a b)) fun x => congrArg ok (zero x).2
  have flag : 1#u8 ||| F_FDE_SORTED = 1#u8 := by unfold F_FDE_SORTED; decide
  have settings : plan.big_endian = false ∧ plan.abi = abi ∧ plan.frame_pointer = false := ⟨rfl,rfl,rfl⟩
  unfold write_sorted
  refine (Straight.pass (x := (⟨plan.synthetic.deref,0⟩ : core.slice.iter.Iter Synthetic)) rfl _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  refine (Straight.pass (x := (⟨plan.fdes.deref,0⟩ : core.slice.iter.Iter Fde)) rfl _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  first
    | refine (Straight.pass checked.1 _).trans ((Straight.pass checked.2 _).trans ?_)
    | refine (Straight.pass wrapping.1 _).trans ((Straight.pass wrapping.2 _).trans ?_)
  run [sum32 (a := 1#u32) (b := 2#u32) (c := 3#u32) (by simp),bind_ok,lens,plus 1#usize 1#usize 2#usize,product_ (a := 2#usize) (b := 20#usize) (c := 40#usize) (by simp),head_,
    plus 28#usize 40#usize 68#usize,lift,cast2,row_bytes_,cast9,settings,h0,at_ t0 3#usize 3 1#u8 (by simp) third,flag,u1]
  refine (Straight.pass (x := (⟨order,0⟩ : core.slice.iter.Iter (Std.U64 × Std.Usize))) rfl _).trans ?_
  refine (Straight.pass (x := (⟨⟨order,0⟩,0#usize⟩ : Starts)) rfl _).trans ?_
  unfold write_sorted_loop
  exact (LoopRounds.more r1).trans ((LoopRounds.more r2).trans (LoopRounds.last r3))

#print axioms tables_runs
#print axioms join_runs
#print axioms starts_runs
#print axioms write_runs
end TraceRuns
