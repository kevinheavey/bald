import MachoPointerFound
import ParPicks

/-! Where the pointers are that Bald tells dyld about. -/
open Aeneas Aeneas.Std Result bald_macho_link_util
open PartialLoop ParFold MachoPointerFound
namespace MachoPointerSpots
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Segment := bald_macho_core.SegOut

/-- The segments for data come after the one with the code. Bald numbers them in the order of the file, and dyld counts the same way. -/
def spot (segments : List Segment) (text : Nat) (seg off : Nat) : Option Nat :=
  if text < seg then (segments[seg-(text+1)]?).map fun s => s.vmaddr.val+off else none

/-- What layout says of the segments for data. -/
structure Laid (input : PointerInputs) : Prop where
  few : input.text_segment_index.val+1+input.data_segments.val.length < 256
  ends : ∀ s ∈ input.data_segments.val, s.vmaddr.val+s.vmsize.val < 2^64
  start : input.image_base.val+input.text_vmsize.val < 2^64

/-- An address is in a segment for data. -/
def Inside (segments : List Segment) (z : Nat) : Prop := ∃ s ∈ segments, s.vmaddr.val ≤ z ∧ z < s.vmaddr.val+s.vmsize.val

theorem segment_is {input : PointerInputs} (laid : Laid input) {z : Std.U64} {r}
    (run : data_segment input.data_segments input.text_segment_index z = ok r) :
    match r with
    | none => ¬ Inside input.data_segments.val z.val
    | some (seg,s) => s.vmaddr.val ≤ z.val ∧ s ∈ input.data_segments.val ∧
        spot input.data_segments.val input.text_segment_index.val seg.val (z.val-s.vmaddr.val) = some z.val := by
  unfold data_segment at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨⟨o,_⟩,h,run⟩ := bound run
  have found := ParPicks.first_place h (fun s => decide (s.vmaddr.val ≤ z.val ∧ z.val < s.vmaddr.val+s.vmsize.val)) (by
    intro k s mem
    have small := laid.ends s mem
    obtain ⟨e,sum,wraps,is⟩ := Straight.plus64 s.vmaddr s.vmsize (by scalar_tac)
    have lt : (z < e) = (z.val < s.vmaddr.val+s.vmsize.val) := by rw [← is]; rfl
    have done : (if z ≥ s.vmaddr then ok (decide (z < e),z) else ok (false,z)) =
        ok (decide (s.vmaddr.val ≤ z.val ∧ z.val < s.vmaddr.val+s.vmsize.val),z) := by
      have ge : (z ≥ s.vmaddr) = (s.vmaddr.val ≤ z.val) := rfl
      simp only [ge,lt]
      split <;> simp_all
    rw [← done]
    refine if lo : z ≥ s.vmaddr then ?_ else ?_
    · refine (ite_eq_left lo).trans (Eq.trans ?_ (ite_eq_left lo).symm)
      first
        | exact Straight.pass sum _
        | exact Straight.pass (r := lift (Std.U64.wrapping_add s.vmaddr s.vmsize)) (congrArg ok wraps) _
    · exact (ite_eq_right lo).trans (ite_eq_right lo).symm)
  cases o with
  | none =>
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    cases same run
    rintro ⟨s,mem,lo,hi⟩
    have := found.1 rfl s mem
    simp [lo,hi] at this
  | some p =>
    obtain ⟨k,s⟩ := p
    obtain ⟨at_,holds⟩ := found.2 k s rfl
    simp only [decide_eq_true_eq] at holds
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have few := laid.few
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨i1,h,run⟩ := bound run
    obtain rfl := same h
    have wide8 (x : Std.U8) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
      rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac
    have w := wide8 input.text_segment_index
    obtain ⟨a,s1,w1,v1⟩ := Straight.plusSize (UScalar.cast .Usize input.text_segment_index) 1#usize (by rw [w]; scalar_tac)
    obtain ⟨b,s2,w2,v2⟩ := Straight.plusSize a k (by rw [v1,w]; have : (1#usize : Std.Usize).val = 1 := rfl; scalar_tac)
    simp only [s1,w1,s2,w2,lift,bind_ok] at run
    obtain ⟨osi,h,run⟩ := bound run
    have num : osi.val = input.text_segment_index.val+1+k.val := by
      have one : (1#usize : Std.Usize).val = 1 := rfl
      have v : b.val = input.text_segment_index.val+1+k.val := by rw [v2,v1,w,one]
      unfold bald_macho_ids.OutputSegmentId.from_usize_unchecked at h
      simp only [lift,bind_ok] at h
      have done (h : (UScalar.cast .U8 b : Std.U8) = osi) : osi.val = input.text_segment_index.val+1+k.val := by
        rw [← h,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by rw [v]; exact Nat.lt_trans (Nat.add_lt_add_left lt _) few),v]
      -- Only a build with assertions compares the number.
      first
        | exact done (same h)
        | (obtain ⟨_,_,h⟩ := bound h; exact done (same h))
    cases same run
    refine ⟨holds.1,List.mem_of_getElem? at_,?_⟩
    unfold spot
    rw [num,ite_eq_left (by omega),show input.text_segment_index.val+1+k.val-(input.text_segment_index.val+1) = k.val by omega,at_]
    simp only [Option.map_some,Option.some.injEq]
    omega
#print axioms segment_is

theorem difference {x y z : Std.U64} (le : y.val ≤ x.val) (h : (x - y : Result Std.U64) = ok z ∨ (lift (Std.U64.wrapping_sub x y) : Result Std.U64) = ok z) :
    z.val = x.val-y.val := by
  obtain ⟨w,checked,wraps,is⟩ := Straight.minus64 x y le
  rcases h with h | h
  · rw [← is,same (h.symm.trans checked)]
  · rw [← is,← same h,wraps]

/-- What the place in a segment says of an address. -/
def Spotted (input : PointerInputs) (z : Nat) : Option (bald_macho_ids.OutputSegmentId × Std.U64) → Prop
  | none => ¬ Inside input.data_segments.val z
  | some s => spot input.data_segments.val input.text_segment_index.val s.1.val s.2.val = some z

/-- **Where the field of a pointer is.** Those of 4 bytes and those in the code are refused. -/
theorem spot_is {input : PointerInputs} (laid : Laid input) {obj sec} {z : Std.U64} {asks : Need} {narrow : Bool} {r}
    (run : field_spot input obj sec z asks narrow = ok (.Ok r)) : narrow = false ∧ input.image_base.val+input.text_vmsize.val ≤ z.val ∧ Spotted input z.val r := by
  unfold field_spot at run
  cases narrow with
  | true =>
    obtain ⟨_,_,run⟩ := bound (show (do let e ← unfixable obj sec z asks true; ok (core.result.Result.Err e)) = _ from run)
    cases same run
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨e,checked,wraps,is⟩ := Straight.plus64 input.image_base input.text_vmsize (by have := laid.start; scalar_tac)
    simp only [checked,wraps,lift,bind_ok] at run
    split at run
    · obtain ⟨_,_,run⟩ := bound run; cases same run
    rename_i lo
    have lo : e.val ≤ z.val := Nat.le_of_not_lt lo
    refine ⟨rfl,by omega,?_⟩
    obtain ⟨o,found,run⟩ := bound run
    have is := segment_is laid found
    cases o with
    | none => cases same run; exact is
    | some p =>
      obtain ⟨seg,s⟩ := p
      obtain ⟨le,_,at_⟩ := is
      have done {off : Std.U64} (h : (z - s.vmaddr : Result Std.U64) = ok off ∨ (lift (Std.U64.wrapping_sub z s.vmaddr) : Result Std.U64) = ok off)
          (e : (core.result.Result.Ok (some (seg,off)) : core.result.Result (Option (bald_macho_ids.OutputSegmentId × Std.U64)) anyhow.Error) = .Ok r) : Spotted input z.val r := by
        cases e
        show spot input.data_segments.val input.text_segment_index.val seg.val off.val = some z.val
        rw [difference le h]; exact at_
      change ite _ _ _ = _ at run
      split at run
      · split at run
        · obtain ⟨_,_,run⟩ := bound run; cases same run
        · first
          | exact done (.inr rfl) (same run)
          | (obtain ⟨off,sub,run⟩ := bound run; exact done (.inl sub) (same run))
      · first
        | exact done (.inr rfl) (same run)
        | (obtain ⟨off,sub,run⟩ := bound run; exact done (.inl sub) (same run))
#print axioms spot_is
end MachoPointerSpots
