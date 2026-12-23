import LayoutScriptInputOrder
import LoopRounds
import Straight
import LinkArrays

/-! The priority in the name of a constructor section. Bald reads the
number as the reference linker does. -/
open Aeneas Aeneas.Std Result
namespace InitPriorities
open bald_layout_script_input_order
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def digit (c : Std.U8) : Prop := 48 ≤ c.val ∧ c.val ≤ 57
instance (c) : Decidable (digit c) := by unfold digit; infer_instance

/-- The number that these digits spell, after `n`. -/
def spelt (n : Nat) (cs : List Std.U8) : Nat := cs.foldl (fun n c => n * 10 + (c.val - 48)) n

theorem spelt_le (n : Nat) (cs : List Std.U8) : n ≤ spelt n cs := by
  induction cs generalizing n with
  | nil => exact Nat.le_refl n
  | cons c cs ih => exact Nat.le_trans (by omega) (ih (n * 10 + (c.val - 48)))

private def top : Nat := 2^64 - 1

private theorem added (x y : Std.U64) : (UScalar.saturating_add x y).val = min top (x.val + y.val) := by
  have wide : UScalar.max .U64 = top := by rw [UScalar.max]; rfl
  change (BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + y.val))).toNat = _
  rw [wide,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by unfold top; omega))

private theorem step (value : Std.U64) (c : Std.U8) (d : digit c) :
    ∃ i, c - 48#u8 = ok i ∧ Std.U8.wrapping_sub c 48#u8 = i ∧
      (core.num.U64.saturating_add (U64.saturating_mul value 10#u64) (core.convert.num.FromU64U8.from i)).val =
        min top (value.val * 10 + (c.val - 48)) := by
  obtain ⟨run,val⟩ : ∃ i : Std.U8, c - 48#u8 = ok i ∧ i = Std.U8.wrapping_sub c 48#u8 ∧ i.val = c.val - 48 := by
    obtain ⟨i,run,v,b⟩ := Straight.result (UScalar.sub_spec (x := c) (y := 48#u8) d.1)
    refine ⟨i,run,?_,by simpa using v⟩
    have same := UScalar.sub_equiv c 48#u8
    rw [run] at same
    exact (UScalar.eq_equiv_bv_eq _ _).mpr same.2.2
  obtain ⟨run,wrap,v⟩ := val
  refine ⟨_,run,wrap.symm,?_⟩
  change (UScalar.saturating_add (UScalar.saturating_mul value 10#u64) _).val = _
  have wide : UScalar.max .U64 = top := by rw [UScalar.max]; rfl
  have small : (core.convert.num.FromU64U8.from _).val = c.val - 48 := (by simpa using v)
  rw [added,UScalar.saturating_mul_val_eq,small,wide]
  change min top (min top (value.val * 10) + _) = _
  omega

theorem loop_exact (s : Slice Std.U8) (cs : List Std.U8) (i : Nat) (value : Std.U64) (n : Nat)
    (rest : s.val.drop i = cs) (now : value.val = min top n) :
    ∃ r, decimal_loop ⟨s,i⟩ value = ok r ∧
      r.map UScalar.val = if ∀ c ∈ cs, digit c then some (min top (spelt n cs)) else none := by
  induction cs generalizing i value n with
  | nil =>
    refine ⟨some value,?_,by simp [spelt,now]⟩
    unfold decimal_loop
    apply LoopRounds.last
    simp only [decimal_loop.body,LoopRounds.noItem s i rest,bind_ok]
    rfl
  | cons c cs ih =>
    obtain ⟨next,rest',_⟩ := LoopRounds.item s i c cs rest
    by_cases d : digit c
    · obtain ⟨j,sub,sub',value'⟩ := step value c d
      obtain ⟨r,run,is⟩ := ih (i+1) _ (n * 10 + (c.val - 48)) rest' (by rw [value',now]; unfold top; omega)
      refine ⟨r,?_,?_⟩
      · unfold decimal_loop at run ⊢
        refine Eq.trans (LoopRounds.more ?_) run
        have yes : core.num.U8.is_ascii_digit c = ok true := congrArg ok (decide_eq_true d)
        simp only [decimal_loop.body,next,bind_ok]
        refine (Straight.pass yes _).trans ?_
        simp only [ite_true,lift,sub,sub',bind_ok]
      · rw [is]
        simp only [List.forall_mem_cons,d,true_and]
        rfl
    · refine ⟨none,?_,by simp [d]⟩
      unfold decimal_loop
      apply LoopRounds.last
      have no : core.num.U8.is_ascii_digit c = ok false := congrArg ok (decide_eq_false d)
      simp only [decimal_loop.body,next,bind_ok]
      exact Straight.pass no _

theorem decimal_exact (s : Slice Std.U8) : ∃ r, decimal s = ok r ∧
    r.map UScalar.val = if s.val ≠ [] ∧ ∀ c ∈ s.val, digit c then some (min top (spelt 0 s.val)) else none := by
  unfold decimal
  by_cases empty : s.val = []
  · refine ⟨none,?_,by simp [empty]⟩
    have : core.slice.Slice.is_empty s = ok true := by simp [core.slice.Slice.is_empty,empty]
    exact Straight.pass this _
  · obtain ⟨r,run,is⟩ := loop_exact s s.val 0 0#u64 0 rfl rfl
    refine ⟨r,?_,by rw [is]; simp [empty]⟩
    have : core.slice.Slice.is_empty s = ok false := by simp [core.slice.Slice.is_empty,empty]
    refine (Straight.pass this _).trans ?_
    simp only [Bool.false_eq_true,ite_false]
    exact (Straight.pass rfl _).trans run

/-- Numbers up to 65535 keep their value, and legacy ones count down. -/
theorem priority_exact (value : Std.U64) (legacy : Bool) (small : value.val ≤ 65535) :
    ∃ r, priority value legacy = ok (some r) ∧ r.val = if legacy then 65535 - value.val else value.val := by
  obtain ⟨down,_,wrap,dv⟩ := Straight.minus64 65535#u64 value small
  replace dv : down.val = 65535 - value.val := dv
  have limit : (IScalar.hcast .U64 core.num.I32.MAX : Std.U64).val = 2^31 - 1 := rfl
  have narrow (x : Std.U64) (h : x.val ≤ 65535) : (UScalar.cast .U32 x : Std.U32).val = x.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))
  have go (x : Std.U64) (h : x.val ≤ 65535) : (do
      let i ← lift (IScalar.hcast .U64 core.num.I32.MAX)
      if x ≤ i then do
        let i1 ← lift (UScalar.cast .U32 x)
        ok (some i1)
      else ok none) = ok (some (UScalar.cast .U32 x : Std.U32)) := by
    have : x ≤ (IScalar.hcast .U64 core.num.I32.MAX : Std.U64) := by
      rw [UScalar.le_equiv,limit]
      omega
    simp only [lift,bind_ok,this,ite_true]
  unfold priority
  cases legacy with
  | false => exact ⟨_,by simpa only [Bool.false_eq_true,ite_false,bind_ok] using go value small,narrow value small⟩
  | true =>
    have le : down.val ≤ 65535 := dv ▸ Nat.sub_le ..
    exact ⟨_,(Straight.pass ((ite_eq_left rfl).trans (congrArg ok wrap)) _).trans (go down le),(narrow down le).trans dv⟩

/-! ## Whole names -/

def codes (n : List Std.U8) : List Nat := n.map UScalar.val

theorem suffix_exact (cs : List Std.U8) (short : cs.length ≤ 5) (some_ : cs ≠ []) (ds : ∀ c ∈ cs, digit c)
    (small : spelt 0 cs ≤ 65535) : LinkArrays.suffix (codes cs) = some (spelt 0 cs) := by
  have value (n : Nat) : (codes cs).foldl (fun x c => x * 10 + (c-'0'.toNat)) n = spelt n cs := by
    unfold codes spelt
    rw [List.foldl_map]
    rfl
  have good : (!(codes cs).isEmpty && (codes cs).length ≤ 5 && (codes cs).all fun c => '0'.toNat ≤ c && c ≤ '9'.toNat) = true := by
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true,codes,List.length_map]
    refine ⟨⟨by simpa using some_,short⟩,?_⟩
    intro n m
    obtain ⟨c,there,rfl⟩ := List.mem_map.mp m
    exact ds c there
  unfold LinkArrays.suffix
  simp only [good,value,small,guard,ite_true,decide_true]
  rfl

/-- The parts of a constructor section's name. The base is `.init_array`,
`.fini_array`, `.ctors` or `.dtors`. -/
structure Numbered (full base cs : List Std.U8) : Prop where
  whole : full = base ++ 46#u8 :: cs
  digits : ∀ c ∈ cs, digit c
  some_ : cs ≠ []

/-- The name belongs to a list that counts down. -/
def countdown (base : List Std.U8) : Prop := base = [46#u8,99#u8,116#u8,111#u8,114#u8,115#u8] ∨ base = [46#u8,100#u8,116#u8,111#u8,114#u8,115#u8]
instance (base) : Decidable (countdown base) := by unfold countdown; infer_instance

private theorem begins (input key : Slice Std.U8) (base rest : List Std.U8) (whole : input.val = base ++ rest)
    (same : base.length = key.val.length) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 input key = ok (decide (base = key.val)) := by
  rw [core.slice.Slice.starts_with_u8]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.isPrefixOf_iff_prefix,decide_eq_true_eq,whole,List.map_append]
  constructor
  · rintro ⟨t,eq⟩
    have := (List.append_inj eq (by simp [same])).1
    exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) this).symm
  · rintro rfl
    exact List.prefix_append ..

/-- The last dot is the one in front of the digits. -/
private theorem dot_at {before after base cs : List Std.U8} {x : Std.U8} (whole : base ++ 46#u8 :: cs = before ++ x :: after)
    (hit : x = 46#u8) (none_ : ∀ y ∈ after, y ≠ 46#u8) (ds : ∀ c ∈ cs, digit c) : before.length = base.length := by
  subst hit
  have plain : ∀ y ∈ cs, y ≠ 46#u8 := by
    rintro y m rfl
    exact absurd (ds _ m) (by decide)
  have run (xs ys : List Std.U8) (h : ∀ y ∈ ys, y ≠ 46#u8) :
      ((xs ++ 46#u8 :: ys).reverse.takeWhile (· ≠ 46#u8)).length = ys.length := by
    rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.takeWhile_append_of_pos (by simpa using h)]
    simp
  have a := run base cs plain
  have b := run before after none_
  rw [whole,b] at a
  have := congrArg List.length whole
  simp only [List.length_append,List.length_cons] at this
  omega

/-- Bald reads the number after the last dot, and counts down for `.ctors` and `.dtors`. -/
theorem number_read (input : Slice Std.U8) (base cs : List Std.U8) (h : Numbered input.val base cs)
    (small : spelt 0 cs ≤ 65535) :
    ∃ r, init_priority_of input = ok (some r) ∧
      r.val = if countdown base then 65535 - spelt 0 cs else spelt 0 cs := by
  obtain ⟨whole,ds,some_⟩ := h
  obtain ⟨n,next,run,last,_,_⟩ := core.slice.iter.IteratorSliceIter.rposition.spec
    init_priority_of.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ()
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Std.U8)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U8)
    (fun x => decide (x = 46#u8)) ⟨input,0⟩ (fun x _ => rfl)
  simp only [List.drop_zero] at last
  cases n with
  | none =>
    have := last 46#u8 (by rw [whole]; simp)
    simp at this
  | some n =>
    obtain ⟨before,x,after,split,at_,hit,rest⟩ := last
    have pos : n.val = base.length := by
      rw [at_]
      exact dot_at (whole ▸ split) (of_decide_eq_true hit) (fun y m => of_decide_eq_false (rest y m)) ds
    have length : input.val.length = base.length + 1 + cs.length := by
      rw [whole]
      simp
      omega
    have bound := input.property
    obtain ⟨m,add,add',mv⟩ := Straight.plusSize n 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
    replace mv : m.val = base.length + 1 := by rw [mv,pos]; rfl
    obtain ⟨tail,cut,tv⟩ : ∃ t, core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) input ⟨m⟩ = ok t ∧ t.val = cs := by
      refine ⟨input.drop m,?_,?_⟩
      · change core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨m⟩ input = _
        unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
        rw [ite_eq_left (by change m.val ≤ input.val.length; omega)]
      · have same : (input.drop m).val = input.val.drop m.val := by simp [Slice.drop]
        rw [same,whole,mv,List.append_cons,show base.length + 1 = (base ++ [46#u8]).length by simp,List.drop_left]
    obtain ⟨d,read,dv⟩ := decimal_exact tail
    rw [tv,ite_eq_left ⟨some_,ds⟩] at dv
    cases d with
    | none => cases dv
    | some d =>
      replace dv : d.val = spelt 0 cs := by
        have := Option.some.inj dv
        rw [this]
        unfold top
        omega
      obtain ⟨r,result,rv⟩ := priority_exact d (decide (countdown base)) (by omega)
      refine ⟨r,?_,by rw [rv,dv]; simp⟩
      have start : core.slice.Slice.iter input = ok ⟨input,0⟩ := rfl
      unfold init_priority_of
      refine (Straight.pass start _).trans ((Straight.pass run _).trans ?_)
      refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue n) rfl _).trans ?_
      first
        | refine (Straight.pass add _).trans ?_
        | refine (Straight.pass (congrArg ok add') _).trans ?_
      refine (Straight.pass cut _).trans ((Straight.pass read _).trans ?_)
      refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue d) rfl _).trans ?_
      simp only [lift,bind_ok]
      by_cases six : base.length = 6
      · have at6 : decide (n = 6#usize) = true := decide_eq_true (UScalar.eq_of_val_eq (by rw [pos,six]; rfl))
        rw [begins input _ base _ whole (by rw [six]; rfl)]
        simp only [bind_ok]
        rw [begins input _ base _ whole (by rw [six]; rfl)]
        simp only [bind_ok,at6,Bool.true_and]
        rw [← Bool.decide_or]
        exact result
      · have at6 : decide (n = 6#usize) = false := decide_eq_false fun e => six (by rw [← pos,e]; rfl)
        have no : decide (countdown base) = false := decide_eq_false fun c => six (by rcases c with rfl | rfl <;> rfl)
        rw [no] at result
        simp only [core.slice.Slice.starts_with_u8,bind_ok,at6,Bool.false_and]
        exact result

#print axioms decimal_exact
#print axioms priority_exact
#print axioms number_read
#print axioms suffix_exact
end InitPriorities
