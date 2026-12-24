import RecordedChain
import Straight

/-! How the record of a full link is read.

It is a list of words: an owner for each file, then where the sections of each file start among all sections, with
their number at the end, and then what marked each section. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_reach RecordedChain
namespace RecordTable
set_option linter.unusedSimpArgs false

/-- The words of a record, by their place. -/
structure Words (reach : Reach) (word : Nat → Option Std.U32) : Prop where
  read : ∀ i, reach.word i = ok (word i.val)
  /-- Bald reads a record only if it is at least as long as its first two lists. -/
  small : 2 * reach.files.val + 1 < Std.Usize.max
  far : ∀ i, Std.Usize.max < i → word i = none

/-- The first section of file `f`, and for the last `f` the number of sections. -/
def first (files : Nat) (word : Nat → Option Std.U32) (f : Nat) : Option Std.U32 := if f ≤ files then word (files + f) else none

/-- The starts are all there and in order, as `write` gets them. -/
structure Sorted (files : Nat) (word : Nat → Option Std.U32) : Prop where
  all : ∀ f, f ≤ files → ∃ v, word (files + f) = some v
  up : ∀ f g v w, f ≤ g → g ≤ files → word (files + f) = some v → word (files + g) = some w → v.val ≤ w.val

/-- `f` is the first file whose sections end behind section `s`. -/
def Has (files : Nat) (word : Nat → Option Std.U32) (s : FlatSection) (f : Nat) : Prop :=
  f < files ∧ (∃ v, word (files + (f + 1)) = some v ∧ s.val < v.val) ∧ ∀ g v, g < f → word (files + (g + 1)) = some v → v.val ≤ s.val

variable {reach : Reach} {word : Nat → Option Std.U32}

/-- A sum that fits, with and without the check for overflow. -/
private theorem sum (a b : Std.Usize) (h : a.val + b.val ≤ Std.Usize.max) :
    ∃ c : Std.Usize, c.val = a.val + b.val ∧ (a + b : Result Std.Usize) = ok c ∧ Std.Usize.wrapping_add a b = c := by
  refine ⟨⟨a.bv + b.bv⟩,?_,Straight.add a b (by scalar_tac),rfl⟩
  have := a.bv.isLt
  change (a.bv + b.bv).toNat = _
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
  · rfl
  · change a.val + b.val < _; scalar_tac

theorem base_exact (words : Words reach word) (f : FileSlot) (h : f.val ≤ reach.files.val + 1) :
    reach.base f = ok (first reach.files.val word f.val) := by
  have := words.small
  obtain ⟨i,val,add,wraps⟩ := sum reach.files f (by omega)
  simp only [Reach.base,add,wraps,lift,bind_ok,words.read,val,first]
  by_cases h : f.val ≤ reach.files.val <;> cases word (reach.files.val + f.val) <;>
    simp [core.option.Option.filter,core.option.Option.map,Reach.base.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U32Bool.call_once,
      P.Insts.CoreOpsFunctionFnOnceTupleU32FlatSection.call_once,FlatSection.constructor,h]

private theorem half (d : Std.Usize) : ∃ e, d / 2#usize = ok e ∧ e.val = d.val / 2 := by
  obtain ⟨e,run,is⟩ := UScalar.div_spec d (y := 2#usize) (by simp)
  exact ⟨e,run,by simpa using is⟩

private theorem at_most (v s : FlatSection) :
    core.cmp.PartialOrd.le.default FlatSection.Insts.CoreCmpPartialOrdFlatSection.partial_cmp v s = ok (decide (v.val ≤ s.val)) := by
  have order : core.cmp.impls.OrdU32.cmp v s = compare v.val s.val := rfl
  rcases Nat.lt_trichotomy v.val s.val with h | h | h
  · have c : compare v.val s.val = .lt := Nat.compare_eq_lt.mpr h
    simp [core.cmp.PartialOrd.le.default,core.cmp.PartialOrd.le_body,FlatSection.Insts.CoreCmpPartialOrdFlatSection.partial_cmp,
      FlatSection.Insts.CoreCmpOrd.cmp,order,c]; omega
  · have c : compare v.val s.val = .eq := Nat.compare_eq_eq.mpr h
    simp [core.cmp.PartialOrd.le.default,core.cmp.PartialOrd.le_body,FlatSection.Insts.CoreCmpPartialOrdFlatSection.partial_cmp,
      FlatSection.Insts.CoreCmpOrd.cmp,order,c]; omega
  · have c : compare v.val s.val = .gt := Nat.compare_eq_gt.mpr h
    simp [core.cmp.PartialOrd.le.default,core.cmp.PartialOrd.le_body,FlatSection.Insts.CoreCmpPartialOrdFlatSection.partial_cmp,
      FlatSection.Insts.CoreCmpOrd.cmp,order,c]; omega

/-- The search keeps the answer between `low` and `high`. -/
private theorem searched (words : Words reach word) (sorted : Sorted reach.files.val word) (s : FlatSection) :
    ∀ (n : Nat) (low high : Std.Usize), high.val - low.val ≤ n → low.val ≤ high.val → high.val ≤ reach.files.val →
      (∀ g v, g < low.val → word (reach.files.val + (g + 1)) = some v → v.val ≤ s.val) →
      (∀ g v, high.val ≤ g → g < reach.files.val → word (reach.files.val + (g + 1)) = some v → s.val < v.val) →
      ∃ o : Option FileSlot, Reach.file_of_loop reach.map reach.files reach.by_owner s low high = ok o ∧
        ∀ f : FileSlot, o = some f ↔ Has reach.files.val word s f.val := by
  have small := words.small
  intro n
  induction n with
  | zero | succ n ih =>
    intro low high size order inside below above
    by_cases more : low.val < high.val
    · first
      | omega
      | obtain ⟨t,tval,tadd,twrap⟩ := sum low high (by omega)
        obtain ⟨m,mrun,mval⟩ := half t
        obtain ⟨j,jval,jadd,jwrap⟩ := sum m 1#usize (by simp; omega)
        have one : (1#usize : Std.Usize).val = 1 := rfl
        obtain ⟨v,at_⟩ := sorted.all j.val (by omega)
        have base := base_exact words j (by omega)
        rw [first,ite_eq_left (by omega),at_] at base
        by_cases le : v.val ≤ s.val
        · have body : Reach.file_of_loop.body reach.map reach.files reach.by_owner s low high = ok (cont (j,high)) := by
            simp [Reach.file_of_loop.body,more,tadd,twrap,mrun,jadd,jwrap,lift,base,core.option.Try.branch,
              core.cmp.PartialOrd.le.trait_default,FlatSection.Insts.CoreCmpPartialOrdFlatSection,at_most,le]
          obtain ⟨o,run,rest⟩ := ih j high (by omega) (by omega) inside (fun g w lt word_ => by
            have := sorted.up (g+1) j.val w v (by omega) (by omega) word_ at_; omega) above
          exact ⟨o,(LoopRounds.more body).trans run,rest⟩
        · have body : Reach.file_of_loop.body reach.map reach.files reach.by_owner s low high = ok (cont (low,m)) := by
            simp [Reach.file_of_loop.body,more,tadd,twrap,mrun,jadd,jwrap,lift,base,core.option.Try.branch,
              core.cmp.PartialOrd.le.trait_default,FlatSection.Insts.CoreCmpPartialOrdFlatSection,at_most,le]
          obtain ⟨o,run,rest⟩ := ih low m (by omega) (by omega) (by omega) below (fun g w ge lt word_ => by
            have := sorted.up j.val (g+1) v w (by omega) (by omega) at_ word_; omega)
          exact ⟨o,(LoopRounds.more body).trans run,rest⟩
    · have same : low.val = high.val := by omega
      refine ⟨if low.val < reach.files.val then some low else none,LoopRounds.last ?_,fun f => ?_⟩
      · simp [Reach.file_of_loop.body,more,core.bool.Bool.then_some]
      · by_cases lt : low.val < reach.files.val
        · obtain ⟨v,at_⟩ := sorted.all (low.val + 1) (by omega)
          have big := above low.val v (by omega) lt at_
          rw [ite_eq_left lt]
          refine ⟨fun h => by cases h; exact ⟨lt,⟨v,at_,big⟩,below⟩,fun ⟨h,⟨w,atw,lew⟩,least⟩ => ?_⟩
          have : ¬ f.val < low.val := fun l => by have := below f.val w l atw; omega
          have : ¬ low.val < f.val := fun l => by have := least low.val v l at_; omega
          exact congrArg some (UScalar.eq_of_val_eq (by omega))
        · rw [ite_eq_right lt]
          refine ⟨fun h => (by cases h),fun ⟨h,⟨w,atw,lew⟩,_⟩ => ?_⟩
          have := below f.val w (by omega) atw; omega

/-- **The search finds the file of a section**, if there is one. -/
theorem file_exact (words : Words reach word) (sorted : Sorted reach.files.val word) (s : FlatSection) :
    ∃ o : Option FileSlot, reach.file_of s = ok o ∧ ∀ f : FileSlot, o = some f ↔ Has reach.files.val word s f.val :=
  searched words sorted s reach.files.val 0#usize reach.files (by simp) (by simp) (by simp) (by simp) (by omega)

/-- What marked a section, as its word tells. -/
inductive Mark where
  | unknown
  | root
  | file (file : Nat)
  | «section» (at_ : Nat)
  deriving DecidableEq

def Mark.of (word : Nat) : Mark :=
  if word = 0 then .unknown else if word = 1 then .root else if 2^31 ≤ word then .file (word - 2^31) else .section (word - 2)

/-- What marked section `s`. -/
def marked (files : Nat) (word : Nat → Option Std.U32) (s : FlatSection) : Option Mark :=
  (word (2 * files + 1 + s.val)).map fun w => .of w.val

/-- The object of file `f` is in the record and does not change. -/
def Same (files : Nat) (word : Nat → Option Std.U32) (change : Std.U32 → Bool) (f : Nat) : Prop :=
  f < files ∧ ∃ owner, word f = some owner ∧ owner ≠ core.num.U32.MAX ∧ change owner = false

/-- One step of a chain, in the words of the record. -/
structure Means (files : Nat) (word : Nat → Option Std.U32) (change : Std.U32 → Bool) (s : FlatSection) (step : Step) : Prop where
  ends : step = .Ends true ↔ marked files word s = some .root ∨ ∃ f, marked files word s = some (.file f) ∧ Same files word change f
  on : ∀ p : FlatSection, step = .To p ↔ marked files word s = some (.section p.val) ∧ ∃ f, Has files word p f ∧ Same files word change f

private theorem high (b : BitVec 32) : (b &&& 0x80000000#32 = 0#32) = decide (b < 0x80000000#32) := by
  have lt := b.isLt
  rw [← BitVec.toNat_inj,BitVec.toNat_and]
  change (b.toNat &&& 2^31 = 0) = decide (b.toNat < 2^31)
  rw [Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : b.toNat < 2^31
  · have : b.toNat / 2147483648 = 0 := by omega
    simp [this]; omega
  · have : b.toNat / 2147483648 = 1 := by omega
    simp [this]; omega
private theorem low (b : BitVec 32) (h : ¬ b < 0x80000000#32) : b &&& ~~~0x80000000#32 = b - 0x80000000#32 := by
  have lt := b.isLt
  have ge : 2^31 ≤ b.toNat := by rw [BitVec.lt_def] at h; exact Nat.le_of_not_lt h
  rw [← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact ge)]
  change b.toNat &&& (2^31 - 1) = b.toNat - 2^31
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem file_bit : bald_gc_edges.parent.ParentWord.FILE = ok 0x80000000#u32 := by
  unfold bald_gc_edges.parent.ParentWord.FILE
  rw [Straight.shl 1#u32 31#i32 (by decide)]
  congr 1

private theorem decoded (w : Std.U32) : ∃ p, bald_gc_edges.parent.ParentWord.decode w = ok p ∧ match Mark.of w.val with
    | .unknown => p = .Unknown
    | .root => p = .Root
    | .file f => ∃ g : FileSlot, p = .File g ∧ g.val = f
    | .section at_ => ∃ q : FlatSection, p = .Section q ∧ q.val = at_ := by
  have big := w.hBounds
  simp only [Mark.of,bald_gc_edges.parent.ParentWord.decode]
  by_cases zero : w = 0#u32
  · subst zero; exact ⟨_,rfl,rfl⟩
  by_cases one : w = 1#u32
  · subst one; exact ⟨_,rfl,rfl⟩
  have z : w.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
  have o : w.val ≠ 1 := fun h => one (UScalar.eq_of_val_eq h)
  rw [ite_eq_right z,ite_eq_right o]
  have two : bald_gc_edges.parent.ParentWord.SECTION = 2#u32 := by simp [global_simps]
  split
  · exact absurd rfl zero
  · exact absurd rfl one
  · simp only [file_bit,bind_ok,lift]
    have order : w.bv < 0x80000000#32 ↔ w.val < 2^31 := Iff.rfl
    have test : (w &&& 0x80000000#u32 != 0#u32) = decide (2^31 ≤ w.val) := by
      have := high w.bv
      by_cases h : w.val < 2^31
      · have zero : w &&& 0x80000000#u32 = 0#u32 := by
          apply UScalar.eq_of_val_eq
          have : w.bv &&& 0x80000000#32 = 0#32 := by rw [this]; simpa using order.mpr h
          exact congrArg BitVec.toNat this
        simp [zero]; omega
      · have ne : w &&& 0x80000000#u32 ≠ 0#u32 := fun e => by
          have e : w.bv &&& 0x80000000#32 = 0#32 := congrArg UScalar.bv e
          rw [this] at e; exact h (order.mp (by simpa using e))
        rw [decide_eq_true (by omega : 2^31 ≤ w.val)]
        exact bne_iff_ne.mpr ne
    by_cases h : w.val < 2^31
    · rw [ite_eq_right (by omega : ¬ 2^31 ≤ w.val)]
      have fits : w - 2#u32 = ok ⟨w.bv - 2#32⟩ := Straight.sub w 2#u32 (by change 2 ≤ w.val; omega)
      have wraps : Std.U32.wrapping_sub w 2#u32 = ⟨w.bv - 2#32⟩ := rfl
      refine ⟨.Section ⟨w.bv - 2#32⟩,?_,_,rfl,?_⟩
      · rw [test,decide_eq_false (by omega)]
        simp [two,fits,wraps]
      change (w.bv - 2#32).toNat = _
      have : 2 ≤ w.bv.toNat := by change 2 ≤ w.val; omega
      rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using this)]; rfl
    · rw [ite_eq_left (by omega : 2^31 ≤ w.val)]
      refine ⟨.File (UScalar.cast .Usize (w &&& ~~~0x80000000#u32)),by rw [test,decide_eq_true (by omega)]; rfl,_,rfl,?_⟩
      have bits := low w.bv (fun l => h (order.mp l))
      have cut : (w &&& ~~~0x80000000#u32).val = w.val - 2^31 := by
        change (w.bv &&& ~~~0x80000000#32).toNat = _
        rw [bits,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 2^31 ≤ w.val; omega)]; rfl
      rw [← cut]
      simp

private theorem owned (words : Words reach word) (f : FileSlot) :
    ∃ o : Option CacheOwner, reach.owner f = ok o ∧ ∀ owner, o = some owner ↔ f.val < reach.files.val ∧ word f.val = some owner ∧ owner ≠ core.num.U32.MAX := by
  by_cases h : f.val < reach.files.val <;> rcases at_ : word f.val with _ | v
  all_goals simp [Reach.owner,core.bool.Bool.then,Reach.owner.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU32.call_once,words.read,h,at_,
    core.option.Try.branch,core.option.FromResidual.from_residual,core.option.Option.and_then,
    P.Insts.CoreOpsFunctionFnOnceTupleU32OptionCacheOwner.call_once,CacheOwner.recorded,core.bool.Bool.then_some]
  exact fun owner => ⟨fun ⟨a,b⟩ => ⟨b,b ▸ a⟩,fun ⟨a,b⟩ => ⟨a ▸ b,a⟩⟩

private theorem asked {changed : Changed} {change : Std.U32 → Bool}
    (answers : ∀ o, (core.ops.function.Fn.dyn Std.U32 Bool).call changed o = ok (change o)) (words : Words reach word) (f : FileSlot) :
    ∃ b, Reach.step.closure.Insts.CoreOpsFunctionFnTupleFileSlotBool.call (reach,changed) f = ok b ∧
      (b = true ↔ Same reach.files.val word change f.val) := by
  obtain ⟨o,run,is⟩ := owned words f
  simp at answers
  cases o with
  | none =>
    refine ⟨false,by simp [Reach.step.closure.Insts.CoreOpsFunctionFnTupleFileSlotBool.call,run,core.option.Option.is_some_and],?_⟩
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨h,owner,at_,ne,_⟩
    cases (is owner).mpr ⟨h,at_,ne⟩
  | some owner =>
    have ⟨h,at_,ne⟩ := (is owner).mp rfl
    refine ⟨!change owner,by simp [Reach.step.closure.Insts.CoreOpsFunctionFnTupleFileSlotBool.call,run,core.option.Option.is_some_and,
      Reach.step.closure.closure.Insts.CoreOpsFunctionFnOnceTupleCacheOwnerBool.call_once,answers],?_⟩
    refine ⟨fun e => ⟨h,owner,at_,ne,by simpa using e⟩,fun ⟨_,other,also,_,no⟩ => ?_⟩
    rw [at_] at also; cases also; simp [no]

private theorem slot (f : Nat) (h : f ≤ Std.Usize.max) : ∃ u : FileSlot, u.val = f :=
  ⟨Std.UScalar.ofNatCore f (by scalar_tac),by simp⟩

/-- **A step reads the record right**: the chain ends at a root, or at an object that does not change, or it goes on to the
section that marked this one, if the object of that does not change. -/
theorem step_exact {changed : Changed} {change : Std.U32 → Bool}
    (answers : ∀ o, (core.ops.function.Fn.dyn Std.U32 Bool).call changed o = ok (change o)) (words : Words reach word)
    (sorted : Sorted reach.files.val word) (s : FlatSection) :
    ∃ step, reach.step s changed = ok step ∧ Means reach.files.val word change s step := by
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have small := words.small
  obtain ⟨d,dval,drun,dwrap⟩ : ∃ d : Std.Usize, d.val = 2 * reach.files.val ∧ (reach.files * 2#usize : Result Std.Usize) = ok d ∧
      Std.Usize.wrapping_mul reach.files 2#usize = d := by
    have twice : (2#usize : Std.Usize).val = 2 := rfl
    refine ⟨Std.Usize.wrapping_mul reach.files 2#usize,?_,Straight.mul reach.files 2#usize (by scalar_tac),rfl⟩
    change (@HMul.hMul (BitVec UScalarTy.Usize.numBits) (BitVec UScalarTy.Usize.numBits) _ _ reach.files.bv (2#usize : Std.Usize).bv).toNat = _
    rw [BitVec.toNat_mul,Nat.mod_eq_of_lt]
    · change reach.files.val * 2 = _; omega
    · change reach.files.val * 2 < _; scalar_tac
  obtain ⟨e,eval_,erun,ewrap⟩ := sum d 1#usize (by omega)
  have add := Std.Usize.checked_add_bv_spec e (UScalar.cast .Usize s)
  have cast : (UScalar.cast .Usize s : Std.Usize).val = s.val := by simp
  have parent : ∃ o, reach.parent s = ok o ∧ match o, marked reach.files.val word s with
      | none, m => m = none
      | some p, m => ∃ k, m = some k ∧ match k with
        | .unknown => p = .Unknown
        | .root => p = .Root
        | .file f => ∃ g : FileSlot, p = .File g ∧ g.val = f
        | .section at_ => ∃ q : FlatSection, p = .Section q ∧ q.val = at_ := by
    rcases irun : e.checked_add (UScalar.cast .Usize s) with _ | i <;> rw [irun] at add <;> simp only at add
    · refine ⟨none,?_,by simp [marked,words.far (2 * reach.files.val + 1 + s.val) (by omega)]⟩
      simp [Reach.parent,drun,dwrap,erun,ewrap,lift,irun,core.option.Try.branch,core.option.FromResidual.from_residual]
    have ival : i.val = 2 * reach.files.val + 1 + s.val := by omega
    rcases at_ : word (2 * reach.files.val + 1 + s.val) with _ | w
    · refine ⟨none,?_,by simp [marked,at_]⟩
      simp [Reach.parent,drun,dwrap,erun,ewrap,lift,irun,words.read,ival,at_,core.option.Try.branch,core.option.FromResidual.from_residual]
    · obtain ⟨p,run,is⟩ := decoded w
      refine ⟨some p,?_,.of w.val,by simp [marked,at_],is⟩
      simp [Reach.parent,drun,dwrap,erun,ewrap,lift,irun,words.read,ival,at_,core.option.Try.branch,bald_gc_edges.parent.ParentWord.from_raw,run]
  obtain ⟨o,run,is⟩ := parent
  rcases marks : marked reach.files.val word s with _ | k <;> rw [marks] at is <;> rcases o with _ | p
  · refine ⟨.Ends false,by simp [Reach.step,run],?_⟩
    exact ⟨by simp [marks],by simp [marks]⟩
  · obtain ⟨_,no,_⟩ := is; cases no
  · cases is
  obtain ⟨_,same,is⟩ := is
  cases same
  cases k with
  | unknown =>
    subst is
    refine ⟨.Ends false,by simp [Reach.step,run],?_⟩
    exact ⟨by simp [marks],by simp [marks]⟩
  | root =>
    subst is
    refine ⟨.Ends true,by simp [Reach.step,run],?_⟩
    exact ⟨by simp [marks],by simp [marks]⟩
  | file f =>
    obtain ⟨g,rfl,val⟩ := is
    obtain ⟨b,asks,tells⟩ := asked answers words g
    refine ⟨.Ends b,by simp only [Reach.step,run,bind_ok]; simp [asks],?_⟩
    refine ⟨?_,by simp [marks]⟩
    simp only [Step.Ends.injEq,marks,tells,val]
    exact ⟨fun h => .inr ⟨f,rfl,h⟩,fun h => by rcases h with h | ⟨_,h,same⟩ <;> cases h; exact same⟩
  | «section» at_ =>
    obtain ⟨q,rfl,val⟩ := is
    obtain ⟨file,finds,found⟩ := file_exact words sorted q
    have single : ∀ p : FlatSection, some (Mark.section at_) = some (Mark.section p.val) → p = q := fun p h => by
      cases h; exact UScalar.eq_of_val_eq val.symm
    cases file with
    | none =>
      refine ⟨.Ends false,by simp [Reach.step,run,finds,core.option.Option.is_some_and],by simp [marks],fun p => ?_⟩
      rw [marks]
      refine ⟨fun h => (by cases h),fun ⟨h,f,has,same⟩ => ?_⟩
      cases single p h
      obtain ⟨u,rfl⟩ := slot f (by have := words.small; have := has.1; omega)
      cases (found u).mpr has
    | some g =>
      have has := (found g).mp rfl
      obtain ⟨b,asks,tells⟩ := asked answers words g
      refine ⟨if b then .To q else .Ends false,?_,?_,fun p => ?_⟩
      · have once : Reach.step.closure.Insts.CoreOpsFunctionFnOnceTupleFileSlotBool.call_once (reach,changed) g = ok b := by
          simp only [Reach.step.closure.Insts.CoreOpsFunctionFnOnceTupleFileSlotBool.call_once,
            Reach.step.closure.Insts.CoreOpsFunctionFnMutTupleFileSlotBool.call_mut,asks,bind_ok]
          rfl
        cases b <;> simp [Reach.step,run,finds,core.option.Option.is_some_and,once]
      · cases b <;> simp [marks]
      · rw [marks]
        refine ⟨fun h => ?_,fun ⟨h,f,also,same⟩ => ?_⟩
        · cases b with
          | false => cases h
          | true => cases h; exact ⟨by rw [val],g.val,has,tells.mp rfl⟩
        · cases single p h
          obtain ⟨u,rfl⟩ := slot f (by have := words.small; have := also.1; omega)
          cases (found u).mpr also
          rw [tells.mpr same]; rfl

/-- So the steps that `RecordedChain` takes for granted are the ones that the record tells. -/
theorem steps_exact {changed : Changed} {change : Std.U32 → Bool}
    (answers : ∀ o, (core.ops.function.Fn.dyn Std.U32 Bool).call changed o = ok (change o)) (words : Words reach word)
    (sorted : Sorted reach.files.val word) :
    ∃ step : Steps, (∀ s, reach.step s changed = ok (step s)) ∧ ∀ s, Means reach.files.val word change s (step s) :=
  ⟨_,fun s => (step_exact answers words sorted s).choose_spec.1,fun s => (step_exact answers words sorted s).choose_spec.2⟩

#print axioms file_exact
#print axioms step_exact
#print axioms steps_exact
end RecordTable
