import Straight
import LeFields
import MachoLoh

/-! Where `ObjectCode` of `bald_macho_loh` finds the section of an instruction, and that it may remember it. -/
open Aeneas Aeneas.Std Result bald_macho_loh
namespace MachoHintFind
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Row := Std.U64 × Std.U64 × Std.Usize

/-- Where the bytes of a section go: their place in the file, and their address. `places` is what the layout has for a section. -/
def goes (outs : List bald_macho_core.OutSec) (places : bald_macho_ids.InputSectionId → Option bald_macho_core.Placement)
    (k : bald_macho_ids.InputSectionId) : Option (Std.U64 × Std.U64) := do
  let p ← places k
  let s ← outs[p.out_sec.val]?
  if s.zerofill then none else do
    let f ← U64.checked_add (core.convert.num.FromU64U32.from s.offset) p.offset
    let a ← U64.checked_add s.addr p.offset
    return (f,a)

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac

theorem get_is {α : Type} (l : Slice α) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) l i = ok l.val[i.val]? := by
  simp [core.slice.Slice.get]

theorem less_one (n : Std.Usize) : match Usize.checked_sub n 1#usize with | some m => m.val+1 = n.val | none => n.val = 0 := by
  have sub := Usize.checked_sub_bv_spec n 1#usize
  have one : (1#usize : Std.Usize).val = 1 := rfl
  cases e : Usize.checked_sub n 1#usize <;> rw [e] at sub <;> simp only at sub ⊢ <;> scalar_tac

theorem output_is {outs : Slice bald_macho_core.OutSec} {table : bald_macho_core.MachoPlacements} {o : bald_macho_ids.ObjectId}
    {places : bald_macho_ids.InputSectionId → Option bald_macho_core.Placement}
    (known : ∀ k, bald_macho_core.MachoPlacements.get table ⟨o,k⟩ = ok (places k)) (k : bald_macho_ids.InputSectionId) :
    Placed.find.closure_1.Insts.CoreOpsFunctionFnTupleOptionPairU64U64.call (outs,table,o,k) () = ok (goes outs.val places k) := by
  unfold Placed.find.closure_1.Insts.CoreOpsFunctionFnTupleOptionPairU64U64.call goes
  change Std.bind (bald_macho_ids.AtomId.new o k) (fun ai => Std.bind (bald_macho_core.MachoPlacements.get table ai) _) = _
  rw [show bald_macho_ids.AtomId.new o k = ok ⟨o,k⟩ from rfl,bind_ok,known,bind_ok]
  cases places k with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  | some p =>
    simp only [core.option.Try.branch,bald_macho_ids.OutputSectionId.index,get_is,wide,bind_ok,lift]
    cases at_ : outs.val[p.out_sec.val]? with
    | none => simp [at_,core.option.Option.filter,core.option.FromResidual.from_residual]
    | some s =>
      simp only [core.option.Option.filter,Placed.find.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared8Shared7OutSecBool.call_once,
        bind_ok]
      cases z : s.zerofill with
      | true => simp [at_,z,core.option.FromResidual.from_residual]
      | false =>
        cases e : U64.checked_add (core.convert.num.FromU64U32.from s.offset) p.offset with
        | none => simp [at_,z,e,core.option.FromResidual.from_residual]
        | some f => cases e' : U64.checked_add s.addr p.offset <;> simp [at_,z,e,e',core.option.FromResidual.from_residual]

/-- `find` once it is known how many sections start at or before the address. -/
def after (outs : List bald_macho_core.OutSec) (places : bald_macho_ids.InputSectionId → Option bald_macho_core.Placement)
    (code : List Row) (c : Nat) : Option Placed :=
  if c = 0 then none else (code[c-1]?).map fun r =>
    let k : bald_macho_ids.InputSectionId := UScalar.cast .U32 r.2.2
    ⟨r.1,r.2.1,(code[c]?).elim core.num.U64.MAX (·.1),k,goes outs places k⟩

/-- How many sections start at or before an address. -/
def starts (code : List Row) (a : Nat) : Nat := (code.takeWhile fun r => decide (r.1.val ≤ a)).length

theorem starts_split {code : List Row} (sorted : code.Pairwise fun r s => r.1.val ≤ s.1.val) (a : Nat) (i : Nat) (h : i < code.length) :
    code[i].1.val ≤ a ↔ i < starts code a := by
  unfold starts
  induction code generalizing i with
  | nil => simp at h
  | cons r rest ih =>
    obtain ⟨first,more⟩ := List.pairwise_cons.mp sorted
    rw [List.takeWhile_cons]
    by_cases e : r.1.val ≤ a
    · simp only [e,decide_true,ite_true,List.length_cons]
      cases i with
      | zero => simp [e]
      | succ i => simpa using ih more i (by simpa using h)
    · simp only [e,decide_false,Bool.false_eq_true,ite_false,List.length_nil,Nat.not_lt_zero,iff_false]
      cases i with
      | zero => simpa using e
      | succ i =>
        have := first (rest[i]'(by simpa using h)) (List.getElem_mem _)
        simp only [List.getElem_cons_succ]; omega

theorem starts_le (code : List Row) (a : Nat) : starts code a ≤ code.length := (List.takeWhile_sublist _).length_le

variable {inputs : HintInputs} {o : bald_macho_ids.ObjectId} {places : bald_macho_ids.InputSectionId → Option bald_macho_core.Placement}

theorem find_is (known : ∀ k, bald_macho_core.MachoPlacements.get inputs.placements ⟨o,k⟩ = ok (places k)) (code : Slice Row)
    (sorted : code.val.Pairwise fun r s => r.1.val ≤ s.1.val) (few : ∀ r ∈ code.val, r.2.2.val ≤ Std.U32.max)
    (a : Std.U64) : Placed.find inputs code o a = ok (after inputs.out_secs.val places code.val (starts code.val a.val)) := by
  have le := starts_le code.val a.val
  have max : code.val.length ≤ Std.Usize.max := code.property
  obtain ⟨n,run,is⟩ := Straight.result (core.slice.Slice.partition_point.spec
    Placed.find.closure.Insts.CoreOpsFunctionFnMutTupleShared4TupleU64U64UsizeBool code a (starts code.val a.val) le fun i hi => by
      change ok (decide (code.val[i].1 ≤ a),a) = _
      congr 2
      exact decide_eq_decide.mpr (starts_split sorted a.val i hi))
  unfold Placed.find after
  rw [run]
  simp only [bind_ok,lift]
  have sub := less_one n
  cases e : Usize.checked_sub n 1#usize with
  | none =>
    rw [e] at sub
    have zero : starts code.val a.val = 0 := by rw [← is]; exact sub
    simp [zero,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some m =>
    rw [e] at sub
    have m_is : m.val = starts code.val a.val-1 := by simp only at sub; omega
    have inside : m.val < code.val.length := by simp only at sub; omega
    have some_ : starts code.val a.val ≠ 0 := by simp only at sub; omega
    have small := few code.val[m.val] (List.getElem_mem inside)
    simp only [core.option.Try.branch,get_is,bind_ok,some_,ite_false,← m_is,List.getElem?_eq_getElem inside,is]
    generalize code.val[m.val] = r at small
    obtain ⟨s,t,k⟩ := r
    have max32 : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = Std.U32.max := by rw [wide]; simp [core.num.U32.MAX,U32.max,U32.rMax,U32.numBits,UScalarTy.numBits]
    have made : bald_macho_ids.InputSectionId.from_usize_unchecked k = ok (UScalar.cast .U32 k) := by
      simp only [bald_macho_ids.InputSectionId.from_usize_unchecked,lift,bind_ok]
      try rw [Straight.holds _ (show k ≤ UScalar.cast .Usize core.num.U32.MAX by change k.val ≤ _; rw [max32]; exact small),bind_ok]
    change Std.bind (bald_macho_ids.InputSectionId.from_usize_unchecked k) _ = _
    rw [made,bind_ok]
    simp only [output_is known,bind_ok,Option.map_some]
    rcases code.val[starts code.val a.val]? with _ | ⟨_,_,_⟩ <;> simp [core.option.Option.map_or,
      Placed.find.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3TupleU64U64UsizeU64.call_once]

/-- An address from the start of the section that was found up to the next one leads to the same section. -/
theorem after_stays {outs : List bald_macho_core.OutSec} {code : List Row} (sorted : code.Pairwise fun r s => r.1.val ≤ s.1.val) {a : Nat}
    {p : Placed} (h : after outs places code (starts code a) = some p) {b : Nat} (low : p.start.val ≤ b) (high : b < p.next.val) :
    after outs places code (starts code b) = some p := by
  suffices e : starts code b = starts code a by rw [e]; exact h
  unfold after at h
  split_ifs at h with some_
  obtain ⟨r,at_,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have one := (starts_split sorted b _ inside).mp low
  have le := starts_le code b
  refine Nat.le_antisymm ?_ (by omega)
  by_contra more
  have inside' : starts code a < code.length := by omega
  have := (starts_split sorted b _ inside').mpr (by omega)
  simp only [List.getElem?_eq_getElem inside',Option.elim_some] at high
  omega

/-- What was found is a row of the table. -/
theorem after_row {outs : List bald_macho_core.OutSec} {code : List Row} {c : Nat} {p : Placed} (h : after outs places code c = some p) :
    ∃ k, (p.start,p.end,k) ∈ code ∧ p.section = UScalar.cast .U32 k ∧ p.output = goes outs places p.section := by
  unfold after at h
  split_ifs at h with some_
  obtain ⟨r,at_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨r.2.2,List.mem_of_getElem? at_,rfl,rfl⟩

theorem sum_is (x y : Std.U64) : match U64.checked_add x y with | some z => z.val = x.val+y.val | none => True := by
  have add := U64.checked_add_bv_spec x y
  cases e : U64.checked_add x y <;> rw [e] at add <;> simp only at add ⊢; exact add.2.1

theorem sum_size (x y : Std.Usize) : match Usize.checked_add x y with | some z => z.val = x.val+y.val | none => True := by
  have add := Usize.checked_add_bv_spec x y
  cases e : Usize.checked_add x y <;> rw [e] at add <;> simp only at add ⊢; exact add.2.1

/-- One instruction in a section whose bytes are at `f` in the file and at `pc` in memory. -/
theorem locate_is (p : Placed) (f pc : Std.U64) (len : Std.Usize) (a : Std.U64) : ∃ o, Placed.locate p (f,pc) len a = ok o ∧
    ∀ x, o = some x → a.val%4 = 0 ∧ p.start.val ≤ a.val ∧ a.val+4 ≤ p.end.val ∧ x.field.val = f.val+(a.val-p.start.val) ∧
      x.field.val+4 ≤ len.val ∧ x.pc.val = pc.val+(a.val-p.start.val) := by
  have four64 : (4#u64 : Std.U64).val = 4 := rfl
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have low : (a &&& 3#u64).val = a.val%4 := by
    change (a.bv &&& 3#64).toNat = a.bv.toNat%4
    rw [BitVec.toNat_and,show (3#64).toNat = 2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  have no : ∀ {r : Result (Option Place)}, r = ok none → ∃ o, r = ok o ∧
    ∀ x, o = some x → a.val%4 = 0 ∧ p.start.val ≤ a.val ∧ a.val+4 ≤ p.end.val ∧ x.field.val = f.val+(a.val-p.start.val) ∧
      x.field.val+4 ≤ len.val ∧ x.pc.val = pc.val+(a.val-p.start.val) := fun h => ⟨none,h,by simp⟩
  unfold Placed.locate
  simp only [lift,bind_ok]
  by_cases whole : a &&& 3#u64 = 0#u64
  swap
  · exact no (by simp [whole])
  have whole' : a.val%4 = 0 := by rw [← low,whole]; rfl
  simp only [whole,bne_self_eq_false,Bool.false_eq_true,ite_false]
  by_cases before : a < p.start
  · exact no (by simp [before])
  simp only [before,ite_false]
  have before : p.start.val ≤ a.val := Nat.le_of_not_lt before
  have s1 := sum_is a 4#u64
  cases e1 : U64.checked_add a 4#u64 with
  | none => exact no (by simp [core.option.Try.branch,core.option.FromResidual.from_residual])
  | some t =>
  rw [e1] at s1; simp only [four64] at s1
  simp only [core.option.Try.branch,bind_ok]
  by_cases past : t > p.end
  · exact no (by simp [past])
  simp only [past,ite_false]
  have past : t.val ≤ p.end.val := Nat.le_of_not_lt past
  obtain ⟨d,run,wrap,d_is⟩ := Straight.minus64 a p.start before
  simp only [run,wrap,bind_ok]
  have s2 := sum_is f d
  cases e2 : U64.checked_add f d with
  | none => exact no (by simp [e2])
  | some g =>
  rw [e2] at s2; simp only at s2
  simp [e2]
  obtain ⟨r,run,fits,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec g)
  simp only [run,bind_ok]
  by_cases wide_ : g.val ≤ Std.Usize.max
  swap
  · exact no (by simp [big (by omega)])
  obtain ⟨u,rfl,u_is⟩ := fits wide_
  simp only [core.result.Result.ok,bind_ok]
  have s3 := sum_size u 4#usize
  cases e3 : Usize.checked_add u 4#usize with
  | none => exact no (by simp [e3])
  | some v =>
  rw [e3] at s3; simp only [four] at s3
  simp only [e3,bind_ok]
  by_cases out : len.val < v.val
  · exact no (by simp [out])
  simp only [out,ite_false]
  have s4 := sum_is pc d
  cases e4 : U64.checked_add pc d with
  | none => exact no (by simp)
  | some w =>
  rw [e4] at s4; simp only at s4
  refine ⟨some ⟨u,w⟩,by simp,?_⟩
  rintro _ ⟨⟩
  exact ⟨whole',before,by omega,by change u.val = _; omega,by change u.val+4 ≤ _; omega,by change w.val = _; omega⟩

#print axioms find_is
#print axioms after_stays
#print axioms locate_is
end MachoHintFind
