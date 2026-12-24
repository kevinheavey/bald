import ElfReplaceReach
import LoopRounds

/-! Whether the chain that a full link recorded for a section still keeps it.

A link that collects unused sections records what first marked each section. A patch follows this chain while no object
on it changes. Where it breaks, `rescued` tells whether something else keeps a section of the chain. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_reach
namespace RecordedChain
set_option linter.unusedSimpArgs false

abbrev Changed := Dyn (fun _dyn => core.ops.function.Fn _dyn Std.U32 Bool)
abbrev Rescued := Dyn (fun _dyn => core.ops.function.Fn _dyn (Std.U32 × Std.Usize) Bool)

/-- What the record says of each section: what marked it, or that its chain ends there. -/
abbrev Steps := FlatSection → Step

/-- A section is kept if its chain ends at a root, or if something keeps it or a section before it on the chain. -/
inductive Kept (step : Steps) (saved : FlatSection → Bool) : FlatSection → Prop where
  | root {s} : step s = .Ends true → Kept step saved s
  | saved {s} : saved s = true → Kept step saved s
  | through {s p} : step s = .To p → Kept step saved p → Kept step saved s

/-- What is noted of sections that were asked about: 0 for nothing, 1 for a kept one. -/
def Noted (step : Steps) (saved : FlatSection → Bool) (noted : List Std.U8) : Prop :=
  ∀ (s : FlatSection) (v : Std.U8), noted[s.val]? = some v → v ≠ 0#u8 → (v = 1#u8 ↔ Kept step saved s)

/-- `chain` goes from `s` to where the walk ended with the answer `held`: at the end of the recorded chain, or before a
section that was noted. -/
inductive Walked (step : Steps) (kept : FlatSection → Prop) : FlatSection → List FlatSection → Bool → Prop where
  | ends {s held} : step s = .Ends held → Walked step kept s [s] held
  | noted {s held} : (held = true ↔ kept s) → Walked step kept s [] held
  | on {s p chain held} : step s = .To p → Walked step kept p chain held → Walked step kept s (s :: chain) held

section Follow
variable {m : memmap2.Mmap} {files : Std.Usize} {owners : std.collections.hash.map.HashMap CacheOwner FileSlot}
  {changed : Changed} {step : Steps} {saved : FlatSection → Bool} {marked : FlatSection → Nat} {noted : Slice Std.U8}

private theorem next_number (a b : Std.Usize) (h : a.val ≤ b.val) :
    ∃ r, core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize ⟨a,b,false⟩ = ok (some a,r) ∧
      (a.val < b.val → ∃ n : Std.Usize, n.val = a.val + 1 ∧ r = ⟨n,b,false⟩) := by
  have more : ¬ b.val < a.val := by omega
  by_cases lt : a.val < b.val
  · have small : a.val < UScalar.max .Usize := by have := UScalar.hmax b; rw [UScalar.max]; omega
    let n := UScalar.ofNatCore (ty := .Usize) (a.val + 1) (Nat.lt_of_le_of_lt lt b.bv.isLt)
    refine ⟨⟨n,b,false⟩,?_,fun _ => ⟨n,rfl,rfl⟩⟩
    simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,core.ops.range.RangeInclusive.is_empty,
      core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,core.cmp.impls.PartialOrdUsize.le,core.iter.range.UScalarStep.forward_checked,lt,small,h]
    simp only [show (pure false : Result Bool) = ok false from rfl,bind_ok,Bool.false_eq_true,ite_false]
    rfl
  · refine ⟨⟨a,b,true⟩,?_,fun h => absurd h lt⟩
    simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,core.ops.range.RangeInclusive.is_empty,
      core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,core.cmp.impls.PartialOrdUsize.le,lt,h]
    simp only [show (pure false : Result Bool) = ok false from rfl,bind_ok,Bool.false_eq_true,ite_false]

private theorem pushed (v : alloc.vec.Vec FlatSection) (x : FlatSection) (h : v.val.length < Std.Usize.max) :
    ∃ w, v.push x = ok w ∧ w.val = v.val ++ [x] := by simp [alloc.vec.Vec.push,h]

/-- The walk along the chain, for a section that was marked at most `n`-th. -/
private theorem followed (steps : ∀ s, Reach.step ⟨m,files,owners⟩ s changed = ok (step s))
    (older : ∀ s p, step s = .To p → marked p < marked s) (good : Noted step saved noted.val) :
    ∀ (n : Nat) (a b : Std.Usize) (s : FlatSection) (chain : alloc.vec.Vec FlatSection), marked s ≤ n → a.val + n ≤ b.val →
      chain.val.length + n < Std.Usize.max → ∃ held path chain', Reach.follow_loop ⟨a,b,false⟩ m files owners s changed noted chain = ok (held,chain') ∧
        chain'.val = chain.val ++ path ∧ Walked step (Kept step saved) s path held := by
  intro n
  induction n with
  | zero | succ n ih =>
    intro a b s chain low room fits
    obtain ⟨r,next,more⟩ := next_number a b (by omega)
    obtain ⟨chain',pushed,val⟩ := pushed chain s (by omega)
    have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) noted (UScalar.cast .Usize s) = ok noted.val[s.val]? := by
      simp [core.slice.Slice.get]
    by_cases zero : noted.val[s.val]?.getD 0#u8 = 0#u8
    · have body : Reach.follow_loop.body m files owners changed noted ⟨a,b,false⟩ s chain =
          ok (match step s with | .To p => cont (r,p,chain') | .Ends held => done (held,chain')) := by
        simp only [Reach.follow_loop.body,next,bind_ok,lift,look,core.option.Option.copied,steps,pushed]
        rcases known : noted.val[s.val]? with _ | v
        · simp; cases step s <;> rfl
        · rw [known] at zero; simp only [Option.getD_some] at zero; subst zero
          simp; cases step s <;> rfl
      cases at_ : step s with
      | Ends held =>
        rw [at_] at body
        exact ⟨held,[s],chain',LoopRounds.last body,val,.ends at_⟩
      | To p =>
        rw [at_] at body
        have := older s p at_
        first
        | omega
        | obtain ⟨c,plus,rfl⟩ := more (by omega)
          obtain ⟨held,path,chain'',run,all,walked⟩ := ih c b p chain' (by omega) (by omega) (by rw [val]; simp; omega)
          exact ⟨held,s :: path,chain'',(LoopRounds.more body).trans run,by rw [all,val]; simp,.on at_ walked⟩
    · rcases known : noted.val[s.val]? with _ | v
      · simp [known] at zero
      · have zero : v ≠ 0#u8 := by simpa [known] using zero
        have body : Reach.follow_loop.body m files owners changed noted ⟨a,b,false⟩ s chain = ok (done (decide (v = HELD),chain)) := by
          simp only [Reach.follow_loop.body,next,bind_ok,lift,look,core.option.Option.copied,known]
          simp [zero]
        exact ⟨_,[],chain,LoopRounds.last body,by simp,.noted (by simpa [HELD] using good s v known zero)⟩
end Follow

private theorem set_some {α : Type} (l : List α) : ∀ (i : Nat) (x : α), l.set_opt i (some x) = l.set i x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    intro i x
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt,ih]

private theorem set_none {α : Type} (l : List α) : ∀ i : Nat, l.set_opt i none = l := by
  induction l with
  | nil => simp
  | cons y l ih =>
    intro i
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt,ih]

section Settle
variable {reach : Reach} {rescued : Rescued} {step : Steps} {saved : FlatSection → Bool}

/-- Asking about a section whose chain ended. One without a place in the record is not saved. -/
def Saves (reach : Reach) (rescued : Rescued) (saved : FlatSection → Bool) : Prop :=
  ∀ s, ∃ o, reach.place s = ok o ∧ match o with
    | none => saved s = false
    | some p => (core.ops.function.Fn.dyn (Std.U32 × Std.Usize) Bool).call rescued p = ok (saved s)

/-- One section of the chain, from its end. -/
private theorem popped (saves : Saves reach rescued saved) (s : FlatSection) (chain : alloc.vec.Vec FlatSection) (before : List FlatSection)
    (split : chain.val = before ++ [s]) (held : Bool) (noted : Slice Std.U8) (good : Noted step saved noted.val)
    (sure : Kept step saved s ↔ held = true ∨ saved s = true) :
    ∃ (chain' : alloc.vec.Vec FlatSection) (held' : Bool) (noted' : Slice Std.U8),
      Reach.settle_loop.body reach rescued chain held noted = ok (cont (chain',held',noted')) ∧ chain'.val = before ∧
      (held' = true ↔ Kept step saved s) ∧ Noted step saved noted'.val ∧ noted'.val.length = noted.val.length := by
  obtain ⟨chain',pop,rest⟩ : ∃ v : alloc.vec.Vec FlatSection, chain.pop = ok (some s,v) ∧ v.val = before := by
    obtain ⟨⟨o,v⟩,run⟩ : ∃ x, chain.pop = ok x := ⟨_,rfl⟩
    have parts := run
    simp only [alloc.vec.Vec.pop,ok.injEq,Prod.mk.injEq] at parts
    obtain ⟨rfl,rfl⟩ := parts
    exact ⟨_,run.trans (by rw [show chain.val.getLast? = some s by simp [split]]),by simp [split]⟩
  obtain ⟨o,place,answer⟩ := saves s
  have shown : (held || saved s) = true ↔ Kept step saved s := by rw [sure]; simp
  have two : (1#u8 + 1#u8 : Result Std.U8) = ok 2#u8 := rfl
  have wraps : Std.U8.wrapping_add 1#u8 1#u8 = 2#u8 := rfl
  have body : Reach.settle_loop.body reach rescued chain held noted = ok (cont (chain',held || saved s,
      noted.set_opt (UScalar.cast .Usize s) (noted.val[s.val]?.map fun _ => if held || saved s then 1#u8 else 2#u8))) := by
    simp only [Reach.settle_loop.body,pop,bind_ok,lift]
    cases held <;> rcases o with _ | ⟨owner,at_⟩ <;> cases answer' : saved s <;> simp [answer'] at answer <;> by_cases h : s.val < noted.val.length <;>
      simp [place,answer,core.slice.Slice.get_mut,h,HELD,two,wraps]
  refine ⟨_,_,_,body,rest,shown,?_,?_⟩
  · intro t v at_ zero
    by_cases h : s.val < noted.val.length
    · by_cases same : t.val = s.val
      · obtain rfl : t = s := UScalar.eq_of_val_eq same
        simp [h,set_some] at at_
        subst at_
        rw [← shown]
        cases held <;> cases saved t <;> simp
      · simp [h,set_some,List.getElem?_set_ne (Ne.symm same)] at at_
        exact good t v at_ zero
    · simp [h,set_none] at at_
      exact good t v at_ zero
  · simp [List.length_set_opt]

/-- The pass back along a chain. -/
private theorem settled (saves : Saves reach rescued saved) {s : FlatSection} {path : List FlatSection} {held : Bool}
    (walked : Walked step (Kept step saved) s path held) :
    ∀ (chain : alloc.vec.Vec FlatSection) (before : List FlatSection) (noted : Slice Std.U8), chain.val = before ++ path →
      Noted step saved noted.val → ∃ (chain' : alloc.vec.Vec FlatSection) (held' : Bool) (noted' : Slice Std.U8),
        Reach.settle_loop chain reach held rescued noted = Reach.settle_loop chain' reach held' rescued noted' ∧ chain'.val = before ∧
          (held' = true ↔ Kept step saved s) ∧ Noted step saved noted'.val ∧ noted'.val.length = noted.val.length := by
  induction walked with
  | noted known => exact fun chain before noted split good => ⟨chain,_,noted,rfl,by simpa using split,known,good,rfl⟩
  | @ends s held at_ =>
    intro chain before noted split good
    have sure : Kept step saved s ↔ held = true ∨ saved s = true := by
      refine ⟨fun k => ?_,fun h => h.elim (fun h => .root (h ▸ at_)) .saved⟩
      cases k with
      | root h => rw [at_] at h; cases h; exact .inl rfl
      | saved h => exact .inr h
      | through h => rw [at_] at h; cases h
    obtain ⟨chain',held',noted',body,rest⟩ := popped saves s chain before split held noted good sure
    exact ⟨chain',held',noted',LoopRounds.more body,rest⟩
  | @on s p path held at_ _ ih =>
    intro chain before noted split good
    obtain ⟨one,held₁,noted₁,run,split₁,known,good₁,size⟩ := ih chain (before ++ [s]) noted (by simpa using split) good
    have sure : Kept step saved s ↔ held₁ = true ∨ saved s = true := by
      refine ⟨fun k => ?_,fun h => h.elim (fun h => .through at_ (known.mp h)) .saved⟩
      cases k with
      | root h => rw [at_] at h; cases h
      | saved h => exact .inr h
      | through h k => rw [at_] at h; cases h; exact .inl (known.mpr k)
    obtain ⟨chain',held',noted',body,rest,k,g,l⟩ := popped saves s one before split₁ held₁ noted₁ good₁ sure
    exact ⟨chain',held',noted',run.trans (LoopRounds.more body),rest,k,g,l.trans size⟩
end Settle


/-- Without a rescue, the end of the walk decides. -/
private theorem walked_kept {step : Steps} {s : FlatSection} {path : List FlatSection} {held : Bool}
    (walked : Walked step (Kept step fun _ => false) s path held) : held = true ↔ Kept step (fun _ => false) s := by
  induction walked with
  | noted known => exact known
  | ends at_ =>
    refine ⟨fun h => .root (h ▸ at_),fun k => ?_⟩
    cases k with
    | root h => rw [at_] at h; cases h; rfl
    | saved h => cases h
    | through h => rw [at_] at h; cases h
  | on at_ _ ih =>
    refine ⟨fun h => .through at_ (ih.mp h),fun k => ?_⟩
    cases k with
    | root h => rw [at_] at h; cases h
    | saved h => cases h
    | through h k => rw [at_] at h; cases h; exact ih.mpr k

/-- What a record says, and what the callbacks answer. -/
structure Answers (reach : Reach) (changed : Changed) (step : Steps) (marked : FlatSection → Nat) : Prop where
  steps : ∀ s, reach.step s changed = ok (step s)
  /-- The link marked a section after the one that refers to it, and the record has a word for each section. -/
  older : ∀ s p, step s = .To p → marked p < marked s
  few : ∀ s, marked s ≤ reach.map.val.length / 4

variable {reach : Reach} {changed : Changed} {rescued : Rescued} {step : Steps} {saved : FlatSection → Bool} {marked : FlatSection → Nat}

private theorem quarter (reach : Reach) :
    ∃ n : Std.Usize, (Slice.len reach.map / 4#usize : Result Std.Usize) = ok n ∧ n.val = reach.map.val.length / 4 := by
  obtain ⟨n,run,val⟩ := UScalar.div_spec (Slice.len reach.map) (y := 4#usize) (by simp)
  exact ⟨n,run,by simpa using val⟩

private theorem follow_exact (answers : Answers reach changed step marked) (s : FlatSection) {noted : Slice Std.U8}
    (good : Noted step saved noted.val) : ∃ held path chain, reach.follow s changed noted (alloc.vec.Vec.new FlatSection) = ok (held,chain) ∧
      chain.val = path ∧ Walked step (Kept step saved) s path held := by
  have size := reach.map.property
  obtain ⟨n,div,val⟩ := quarter reach
  obtain ⟨held,path,chain,run,all,walked⟩ := followed (saved := saved) answers.steps answers.older good n.val 0#usize n s
    (alloc.vec.Vec.new FlatSection) (by rw [val]; exact answers.few s) (by simp) (by simp; scalar_tac)
  exact ⟨held,path,chain,by simpa [Reach.follow,memmap2.Mmap.Insts.CoreOpsDerefDerefSliceU8.deref,div,core.ops.range.RangeInclusive.new] using run,
    by simpa using all,walked⟩

/-- **`holds` is exact**: it answers yes if the record has the section and its chain goes to a root through objects that do
not change. -/
theorem holds_exact (answers : Answers reach changed step marked) (owner : Std.U32) (index : Std.Usize) {o : Option CacheOwner}
    {start : Option FlatSection} (known : CacheOwner.recorded owner = ok o)
    (found : match o with | none => start = none | some o => reach.start o index = ok start) :
    ∃ held, reach.holds owner index changed = ok held ∧ (held = true ↔ ∃ s, start = some s ∧ Kept step (fun _ => false) s) := by
  have none_ : Noted step (fun _ => false) (Array.to_slice (Std.Array.empty Std.U8)).val := by
    intro s v at_; simp [Std.Array.empty] at at_
  cases o with
  | none =>
    subst found
    exact ⟨false,by simp [Reach.holds,known,core.option.Option.and_then,core.option.Option.is_some_and],by simp⟩
  | some o =>
    cases start with
    | none => exact ⟨false,by simp [Reach.holds,known,core.option.Option.and_then,core.option.Option.is_some_and,
        Reach.holds.closure.Insts.CoreOpsFunctionFnOnceTupleCacheOwnerOptionFlatSection.call_once,found],by simp⟩
    | some s =>
      obtain ⟨held,path,chain,run,rfl,walked⟩ := follow_exact (saved := fun _ => false) answers s none_
      refine ⟨held,?_,?_⟩
      · simp [Reach.holds,known,core.option.Option.and_then,core.option.Option.is_some_and,Reach.holds.closure.Insts.CoreOpsFunctionFnOnceTupleCacheOwnerOptionFlatSection.call_once,found,
          Reach.holds.closure_1.Insts.CoreOpsFunctionFnOnceTupleFlatSectionBool.call_once,lift,run]
      · simpa using walked_kept walked

/-- **`holds_rescued` is exact**, and what it notes for later questions is true. A section that the record does not have is
kept if something else keeps it. -/
theorem rescued_exact (answers : Answers reach changed step marked) (saves : Saves reach rescued saved) (owner : Std.U32) (index : Std.Usize)
    {o : CacheOwner} (known : CacheOwner.recorded owner = ok (some o)) {start : Option FlatSection} (found : reach.start o index = ok start)
    {other : Bool} (asked : start = none → (core.ops.function.Fn.dyn (Std.U32 × Std.Usize) Bool).call rescued (o,index) = ok other)
    (noted : alloc.vec.Vec Std.U8) (good : Noted step saved noted.val) :
    ∃ held noted', reach.holds_rescued owner index (changed,rescued) noted = ok (held,noted') ∧ Noted step saved noted'.val ∧
      (start = none → (held = true ↔ other = true)) ∧ ∀ s, start = some s → (held = true ↔ Kept step saved s) := by
  obtain ⟨n,div,_⟩ := quarter reach
  obtain ⟨ready,made,good⟩ : ∃ ready : alloc.vec.Vec Std.U8, (noted.val.length = 0 ∧ alloc.vec.Vec.resize core.clone.CloneU8 noted n 0#u8 = ok ready ∨
      noted.val.length ≠ 0 ∧ ready = noted) ∧ Noted step saved ready.val := by
    by_cases empty : noted.val.length = 0
    · obtain ⟨ready,run⟩ : ∃ ready, alloc.vec.Vec.resize core.clone.CloneU8 noted n 0#u8 = ok ready := by
        simp [alloc.vec.Vec.resize,alloc.vec.Vec.length,empty]
      have val : ready.val = noted.val.resize n 0#u8 := by
        simp [alloc.vec.Vec.resize,alloc.vec.Vec.length,empty] at run
        rw [← run]; simp
      refine ⟨ready,.inl ⟨empty,run⟩,?_⟩
      intro s v at_ zero
      rw [val,List.length_eq_zero_iff.mp empty] at at_
      simp [List.resize,List.getElem?_replicate] at at_
      exact absurd at_.2.symm zero
    · exact ⟨noted,.inr ⟨empty,rfl⟩,good⟩
  cases start with
  | none =>
    have asked := asked rfl
    simp at asked
    refine ⟨other,ready,?_,good,fun _ => Iff.rfl,by simp⟩
    rcases made with ⟨empty,run⟩ | ⟨empty,rfl⟩
    · simp [Reach.holds_rescued,known,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty,memmap2.Mmap.Insts.CoreOpsDerefDerefSliceU8.deref,div,run,
        found,asked]
    · simp [Reach.holds_rescued,known,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty,found,asked]
  | some s =>
    obtain ⟨held,path,chain,walk,all,walked⟩ := follow_exact (saved := saved) answers s (noted := ready.deref) (by simpa [alloc.vec.Vec.deref] using good)
    obtain ⟨last,held',noted',back,rest,sure,good',_⟩ := settled saves walked chain [] ready.slice (by simpa using all) good
    have over : Reach.settle_loop last reach held' rescued noted' = ok (held',noted') := by
      refine LoopRounds.last ?_
      simp [Reach.settle_loop.body,alloc.vec.Vec.pop,rest]
    refine ⟨held',⟨noted'⟩,?_,good',by simp,fun t same => by cases same; exact sure⟩
    rcases made with ⟨empty,run⟩ | ⟨empty,rfl⟩
    · simp [Reach.holds_rescued,known,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty,memmap2.Mmap.Insts.CoreOpsDerefDerefSliceU8.deref,div,run,
        found,walk,alloc.vec.Vec.deref_mut,lift,Reach.settle,back,over]
    · simp [Reach.holds_rescued,known,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty,found,walk,alloc.vec.Vec.deref_mut,lift,Reach.settle,back,over]

#print axioms holds_exact
#print axioms rescued_exact
end RecordedChain
