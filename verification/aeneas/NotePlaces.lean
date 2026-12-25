import LayoutGnuNotes
import LoopRounds
import Straight

/-! GNU mode moves the allocated notes to where GNU ld has them. No output section gets lost or stays behind a section that must
come after it: the sections without memory still come last, and `.tbss` still comes before other zero-filled data. -/
open Aeneas Aeneas.Std Result
open bald_layout_gnu_notes
open bald_layout_merge_types (OutputSection OutputSectionId)
open LoopRounds
namespace NotePlaces
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Loops -/

variable {α β S T : Type}

/-- A loop over a slice. -/
theorem walk {body : core.slice.iter.Iter α × S → Result (ControlFlow (core.slice.iter.Iter α × S) T)} (s : Slice α) (I : List α → S → Prop)
    (Q : T → Prop) (round : ∀ i x xs st, s.val.drop i = x :: xs → I (s.val.take i) st →
      ∃ st', body (⟨s,i⟩,st) = ok (.cont (⟨s,i+1⟩,st')) ∧ I (s.val.take i ++ [x]) st')
    (stop : ∀ i st, s.val.drop i = [] → I s.val st → ∃ t, body (⟨s,i⟩,st) = ok (.done t) ∧ Q t) (st : S) (start : I [] st) :
    ∃ t, loop body (⟨s,0⟩,st) = ok t ∧ Q t := by
  have go : ∀ (xs : List α) (i : Nat) (st : S), s.val.drop i = xs → I (s.val.take i) st → ∃ t, loop body (⟨s,i⟩,st) = ok t ∧ Q t := by
    intro xs
    induction xs with
    | nil =>
      intro i st e inv
      rw [List.take_of_length_le (List.drop_eq_nil_iff.mp e)] at inv
      obtain ⟨t,run,q⟩ := stop i st e inv
      exact ⟨t,last run,q⟩
    | cons x xs ih =>
      intro i st e inv
      obtain ⟨st',run,inv'⟩ := round i x xs st e inv
      have inside : i < s.val.length := by
        by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at e; cases e
      rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at e
      rw [more run]
      refine ih (i+1) st' e.2 ?_
      rw [List.take_add_one,List.getElem?_eq_getElem inside,e.1]; exact inv'
  exact go _ 0 st rfl (by simpa using start)

/-- A loop over the numbers below `b`. -/
theorem count {body : core.ops.range.Range Std.Usize × S → Result (ControlFlow (core.ops.range.Range Std.Usize × S) T)} (b : Std.Usize)
    (I : Nat → S → Prop) (Q : T → Prop) (round : ∀ (a n : Std.Usize) st, a.val < b.val → n.val = a.val + 1 →
        core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a,b⟩ = ok (some a,⟨n,b⟩) → I a.val st →
      ∃ st', body (⟨a,b⟩,st) = ok (.cont (⟨n,b⟩,st')) ∧ I (a.val+1) st')
    (stop : ∀ (a : Std.Usize) st, core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a,b⟩ = ok (none,⟨a,b⟩) → b.val ≤ a.val →
      I a.val st → ∃ t, body (⟨a,b⟩,st) = ok (.done t) ∧ Q t) (a : Std.Usize) (st : S) (start : I a.val st) :
    ∃ t, loop body (⟨a,b⟩,st) = ok t ∧ Q t := by
  induction k : b.val - a.val generalizing a st with
  | zero =>
    obtain ⟨t,run,q⟩ := stop a st (noNumber a b (by omega)) (by omega) start
    exact ⟨t,last run,q⟩
  | succ k ih =>
    have lt : a.val < b.val := by omega
    obtain ⟨n,nv,next⟩ := number a b lt
    obtain ⟨st',run,inv⟩ := round a n st lt nv next start
    rw [more run]
    exact ih n st' (by rw [nv]; exact inv) (by omega)

private theorem push (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := Straight.result (alloc.vec.Vec.push_spec v x h)

private theorem fetch (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨x,run,is⟩ := Straight.result (Slice.index_usize_spec s i h)
  rw [run,is]

/-! # Sections -/

/-- What decides the order. -/
def memory (s : OutputSection) : Prop := s.flags &&& 2#u64 ≠ 0#u64
def zeros (s : OutputSection) : Prop := memory s ∧ s.sh_type = 8#u32 ∧ s.flags &&& 1024#u64 = 0#u64
def threads (s : OutputSection) : Prop := memory s ∧ s.sh_type = 8#u32 ∧ s.flags &&& 1024#u64 ≠ 0#u64

/-- `SectionOrder.Final` for this crate: what the layout of addresses needs from the order. -/
structure Final (secs : Slice OutputSection) (order : List OutputSectionId) : Prop where
  front : order.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → memory t → memory s
  threads : order.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → zeros s → ¬ threads t

/-- Loaded sections after a writable one are writable. -/
def Behind (secs : Slice OutputSection) (order : List OutputSectionId) : Prop :=
  order.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → memory s → memory t →
    s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64

/-- What notes follow is read-only, has the rank of `.interp`, or is `.rodata`. -/
def Settled (s : OutputSection) : Prop := s.flags &&& 1#u64 = 0#u64 ∨ s.rank.val ≤ 3 ∨ is_rodata s = ok true

/-- The numbers stand for output sections. -/
def Known (secs : Slice OutputSection) (order : List OutputSectionId) : Prop := ∀ i ∈ order, i.val < secs.val.length

/-- An allocated note. -/
def Noted (secs : Slice OutputSection) (i : OutputSectionId) : Prop := ∃ s, secs.val[i.val]? = some s ∧ memory s ∧ s.sh_type = 7#u32

/-- Notes can go to any place that only sections with memory precede. -/
theorem final_insert {secs : Slice OutputSection} {a n b : List OutputSectionId} (f : Final secs (a ++ b)) (notes : ∀ i ∈ n, Noted secs i)
    (before : ∀ i ∈ a, ∀ s, secs.val[i.val]? = some s → memory s) : Final secs (a ++ n ++ b) := by
  have kind : ∀ i ∈ n, ∀ s, secs.val[i.val]? = some s → memory s ∧ ¬ zeros s ∧ ¬ threads s := by
    intro i mi s hs
    obtain ⟨s',hs',m,k⟩ := notes i mi
    rw [hs] at hs'; cases hs'
    exact ⟨m,fun z => absurd (k.symm.trans z.2.1) (by decide),fun z => absurd (k.symm.trans z.2.1) (by decide)⟩
  obtain ⟨⟨fa,fb,fab⟩,⟨ta,tb,tab⟩⟩ := And.intro (List.pairwise_append.mp f.front) (List.pairwise_append.mp f.threads)
  constructor <;> rw [List.append_assoc]
  · refine List.pairwise_append.mpr ⟨fa,List.pairwise_append.mpr ⟨?_,fb,?_⟩,?_⟩
    · exact List.pairwise_of_forall_mem_list fun i mi j _ s t hs _ _ => (kind i mi s hs).1
    · exact fun i mi j _ s t hs _ _ => (kind i mi s hs).1
    · exact fun i mi j _ s t hs _ _ => before i mi s hs
  · refine List.pairwise_append.mpr ⟨ta,List.pairwise_append.mpr ⟨?_,tb,?_⟩,?_⟩
    · exact List.pairwise_of_forall_mem_list fun i mi j _ s t hs _ z => absurd z (kind i mi s hs).2.1
    · exact fun i mi j _ s t hs _ z => absurd z (kind i mi s hs).2.1
    · intro i mi j mj s t hs ht z
      rcases List.mem_append.mp mj with mj | mj
      · exact (kind j mj t ht).2.2
      · exact tab i mi j mj s t hs ht z

/-- Read-only notes can go where only read-only sections precede. -/
theorem behind_insert {secs : Slice OutputSection} {a n b : List OutputSectionId} (f : Behind secs (a ++ b))
    (notes : ∀ i ∈ n, ∀ s, secs.val[i.val]? = some s → memory s → s.flags &&& 1#u64 = 0#u64)
    (before : ∀ i ∈ a, ∀ s, secs.val[i.val]? = some s → memory s → s.flags &&& 1#u64 = 0#u64) : Behind secs (a ++ n ++ b) := by
  obtain ⟨fa,fb,fab⟩ := List.pairwise_append.mp f
  unfold Behind
  rw [List.append_assoc]
  refine List.pairwise_append.mpr ⟨fa,List.pairwise_append.mpr ⟨?_,fb,?_⟩,?_⟩
  · exact List.pairwise_of_forall_mem_list fun i mi _ _ s _ hs _ m _ w => absurd (notes i mi s hs m) w
  · exact fun i mi _ _ s _ hs _ m _ w => absurd (notes i mi s hs m) w
  · exact fun i mi _ _ s _ hs _ m _ w => absurd (before i mi s hs m) w

private theorem alloc_flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC; rw [Straight.shl _ _ (by decide)]; rfl
private theorem write_flag : bald_elf_types.SHF_WRITE = ok 1#u64 := by
  unfold bald_elf_types.SHF_WRITE; first | rfl | (rw [Straight.shl _ _ (by decide)]; rfl)

private theorem has_memory (s : OutputSection) : (s.flags &&& 2#u64 != 0#u64) = true ↔ memory s := by simp [memory]

/-! # Names -/

private theorem compared (a b : Slice Std.U8) (k : Std.Usize) (x : a.val.length = k.val) (y : b.val.length = k.val) :
    ∃ i, core.intrinsics.slice_prefix_mismatch a b k = ok i := by
  obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec a b k (by simp [Slice.length,x]) (by simp [Slice.length,y]))
  exact ⟨i,run⟩

/-- The call returns. -/
def Total (m : Result α) : Prop := ∃ x, m = ok x

private theorem bind_total {m : Result α} {f : α → Result β} (h : Total m) (g : ∀ x, Total (f x)) : Total (m >>= f) := by
  obtain ⟨x,run⟩ := h
  obtain ⟨y,go⟩ := g x
  exact ⟨y,(Straight.pass run _).trans go⟩

theorem statement_total (n : Slice Std.U8) : Total (bald_layout_section_init.default_statement n) := by
  unfold bald_layout_section_init.default_statement
  simp only [lift,bind_ok]
  repeat' first
    | exact ⟨_,rfl⟩
    | (refine bind_total (compared _ _ _ ?_ ?_) fun _ => ?_
       · rw [← show (Slice.len n).val = n.val.length by simp,‹Slice.len n = _›]
       · simp)
    | split

private theorem equal_total {n : Std.Usize} (a : Slice Std.U8) (b : Array Std.U8 n) : Total (core.array.equality.SliceArray.eq core.cmp.PartialEqU8 a b) := by
  unfold core.array.equality.SliceArray.eq
  split
  · generalize a.val.zip b.val = l
    induction l with
    | nil => exact ⟨_,rfl⟩
    | cons x l ih =>
      rw [List.allM]
      refine bind_total ⟨_,rfl⟩ fun b => ?_
      cases b with
      | true => exact ih
      | false => exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem kind_total (n : Slice Std.U8) : Total (kind n) := by
  have pure : ∀ x, kind.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2SliceU8Bool.call_mut n x = ok (x.val.map (·.val) == n.val.map (·.val),n) := by
    intro x
    unfold kind.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2SliceU8Bool.call_mut
    simp only [core.slice.cmp.PartialEqSlice.eq_u8,bind_ok]
  have place : ∃ r, core.slice.iter.IteratorSliceIter.position kind.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2SliceU8Bool
      ⟨Array.to_slice SCRIPT_NOTES,0⟩ n = ok r := by
    rw [core.slice.iter.IteratorSliceIter.position_eq kind.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2SliceU8Bool n _ pure]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨⟨o,rest⟩,run⟩ := place
  unfold kind
  refine bind_total (equal_total _ _) fun b => ?_
  split
  · exact ⟨_,rfl⟩
  · refine bind_total (equal_total _ _) fun b => ?_
    split
    · exact ⟨_,rfl⟩
    · simp only [lift,bind_ok,core.slice.Slice.iter,run]
      cases o <;> exact ⟨_,rfl⟩

private theorem script_total (s : OutputSection) : ∃ o, s.script_index = ok o := by
  have host : ∃ v, bald_layout_merge_types.SectionOrigin.HOST = ok v := by
    unfold bald_layout_merge_types.SectionOrigin.HOST; exact ⟨_,Straight.shl _ _ (by decide)⟩
  obtain ⟨v,isV⟩ := host
  unfold OutputSection.script_index OutputSection.script_id
  cases h : s.script_command with
  | none => simp [core.option.Option.filter,core.option.Option.map]
  | some x =>
    have pos : 1 ≤ (core.num.nonzero.ZeroablePrimitiveU32.fromInner x.inner).val := by
      obtain ⟨⟨x,hx⟩⟩ := x
      have : x.val ≠ 0 := by simpa using hx
      show 1 ≤ x.val
      omega
    obtain ⟨z,run,wrap,_⟩ := Straight.minus32 _ 1#u32 pos
    have one : Total (OutputSection.script_id.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SectionOriginBool.call_once () x) := by
      unfold OutputSection.script_id.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SectionOriginBool.call_once
      simp only [core.num.nonzero.NonZero.get,isV,lift,bind_ok]
      exact ⟨_,rfl⟩
    have two : Total (OutputSection.script_id.closure_1.Insts.CoreOpsFunctionFnOnceTupleSectionOriginScriptCommandId.call_once () x) := by
      unfold OutputSection.script_id.closure_1.Insts.CoreOpsFunctionFnOnceTupleSectionOriginScriptCommandId.call_once
      simp only [core.num.nonzero.NonZero.get,lift,bind_ok,run,wrap]
      exact ⟨_,rfl⟩
    obtain ⟨a,isA⟩ := one
    obtain ⟨b,isB⟩ := two
    cases a <;> simp [core.option.Option.filter,core.option.Option.map,isA,isB,
      OutputSection.script_index.closure.Insts.CoreOpsFunctionFnOnceTupleScriptCommandIdUsize.call_once]

theorem note_run (s : OutputSection) : ∃ b, is_note s = ok b ∧ (b = true → memory s ∧ s.sh_type = 7#u32) := by
  obtain ⟨d,run⟩ := statement_total s.name
  obtain ⟨o,isO⟩ := script_total s
  unfold is_note
  simp only [run,isO,alloc_flag,lift,bind_ok]
  split
  · rename_i k
    split
    · exact ⟨_,rfl,by simp⟩
    · split
      · rename_i m
        have := (has_memory s).mp m
        split
        · exact ⟨_,rfl,fun _ => ⟨this,by simpa [bald_elf_types.SHT_NOTE] using k⟩⟩
        · exact ⟨_,rfl,by simp⟩
      · exact ⟨_,rfl,by simp⟩
  · exact ⟨_,rfl,by simp⟩

/-! # The notes and the rest -/

open Classical in
/-- The section with this number moves. -/
noncomputable def moves (secs : Slice OutputSection) (i : OutputSectionId) : Bool := decide (∃ s, secs.val[i.val]? = some s ∧ is_note s = ok true)

private theorem at_index (secs : Slice OutputSection) (i : OutputSectionId) (h : i.val < secs.val.length) :
    ∃ (j : Std.Usize) (s : OutputSection), OutputSectionId.index i = ok j ∧ Slice.index_usize secs j = ok s ∧ secs.val[i.val]? = some s := by
  have val : (UScalar.cast .Usize i : Std.Usize).val = i.val := by simp
  refine ⟨UScalar.cast .Usize i,secs.val[i.val],rfl,?_,List.getElem?_eq_getElem h⟩
  rw [fetch secs _ (by rw [val]; exact h)]
  simp only [val]

theorem moves_noted {secs : Slice OutputSection} {i : OutputSectionId} (h : moves secs i = true) : Noted secs i := by
  obtain ⟨s,at_,yes⟩ := by classical exact of_decide_eq_true h
  obtain ⟨b,run,is⟩ := note_run s
  rw [yes] at run
  exact ⟨s,at_,is (by simpa using run.symm)⟩

theorem split_exact (secs : Slice OutputSection) (order : Slice OutputSectionId) (known : Known secs order.val) :
    ∃ rest notes, split secs order = ok (rest,notes) ∧ rest.val = order.val.filter (fun i => !moves secs i) ∧
      notes.val.map (·.id) = order.val.filter (moves secs) := by
  have go := walk (body := fun p => split_loop.body secs p.1 p.2.1 p.2.2) order
    (I := fun seen p => seen <+: order.val ∧ p.1.val = seen.filter (fun i => !moves secs i) ∧ p.2.val.map Note.id = seen.filter (moves secs))
    (Q := fun p => p.1.val = order.val.filter (fun i => !moves secs i) ∧ p.2.val.map Note.id = order.val.filter (moves secs))
    (fun i x xs st e inv => by
      obtain ⟨_,left,right⟩ := inv
      obtain ⟨next,_,mem⟩ := item order i x xs e
      have inside : i < order.val.length := by
        by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at e; cases e
      have more_ : order.val.take i ++ [x] = order.val.take (i+1) := by
        rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at e
        rw [List.take_add_one,List.getElem?_eq_getElem inside,e.1]; rfl
      have short : (order.val.take i).length < Std.Usize.max := by
        have := order.property
        rw [List.length_take]; scalar_tac
      obtain ⟨j,s,isJ,seek,at_⟩ := at_index secs x (known x mem)
      obtain ⟨b,note,_⟩ := note_run s
      have is : moves secs x = b := by unfold moves; cases b <;> simp [at_,note]
      have pre : order.val.take i ++ [x] <+: order.val := by rw [more_]; exact List.take_prefix _ _
      unfold split_loop.body
      simp only [next,bind_ok,uncurry]
      simp only [isJ,seek,note,bind_ok,uncurry]
      cases b with
      | true =>
        obtain ⟨k,kinds⟩ := kind_total s.name
        obtain ⟨w,run,wv⟩ := push st.2 ⟨x,s.align,k⟩ (by
          have := congrArg List.length right; rw [List.length_map] at this
          rw [this]; exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) short)
        refine ⟨(st.1,w),by simp only [↓reduceIte,kinds,run,bind_ok,uncurry],pre,?_,?_⟩
        · rw [List.filter_append]; simp [is,left]
        · rw [List.filter_append,wv,List.map_append,right]; simp [is]
      | false =>
        obtain ⟨w,run,wv⟩ := push st.1 x (by rw [left]; exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) short)
        refine ⟨(w,st.2),by simp only [Bool.false_eq_true,↓reduceIte,run,bind_ok,uncurry],pre,?_,?_⟩
        · rw [List.filter_append,wv,left]; simp [is]
        · rw [List.filter_append,right]; simp [is])
    (fun i st e inv => ⟨st,by
      unfold split_loop.body
      simp only [noItem order i e,bind_ok,uncurry],inv.2⟩)
    (alloc.vec.Vec.with_capacity _ (Slice.len order),alloc.vec.Vec.new _) ⟨List.nil_prefix,rfl,rfl⟩
  obtain ⟨⟨rest,notes⟩,run,is⟩ := go
  refine ⟨rest,notes,?_,is⟩
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter order = ok ⟨order,0⟩ := rfl
  unfold split split_loop
  simp only [iter,bind_ok,uncurry]
  exact run

/-! # The order of the notes -/

private theorem set_perm {l : List α} {i j : Nat} (hi : i < l.length) (hj : j < l.length) : ((l.set i l[j]).set j l[i]).Perm l := by
  exact List.set_set_perm hi hj

private theorem swap_exact (s : Slice α) (a b : Std.Usize) (ha : a.val < s.val.length) (hb : b.val < s.val.length) :
    ∃ t, core.slice.Slice.swap s a b = ok t ∧ t.val = (s.val.set a.val s.val[b.val]).set b.val s.val[a.val] := by
  obtain ⟨t,one,tv⟩ := Straight.result (Slice.update_spec s a s.val[b.val] ha)
  have tv : t.val = s.val.set a.val s.val[b.val] := by rw [tv]; simp
  obtain ⟨u,two,uv⟩ := Straight.result (Slice.update_spec t b s.val[a.val] (by simpa [Slice.length,tv] using hb))
  refine ⟨u,?_,by rw [uv]; simp [tv]⟩
  unfold core.slice.Slice.swap
  simp only [fetch s a ha,fetch s b hb,bind_ok,bind_tc_ok,one,two]

private theorem passes_total (a b : Note) : Total (passes a b) := by
  unfold passes
  cases a.kind <;> cases b.kind <;> exact ⟨_,rfl⟩

private theorem insert_walk (note : Note) : ∀ (k : Nat) (run : alloc.vec.Vec Note) (at_ : Std.Usize), at_.val = k → at_.val < run.val.length →
    ∃ out, insert_loop run note at_ = ok out ∧ out.val.Perm run.val := by
  intro k
  induction k with
  | zero =>
    intro run at_ e lt
    refine ⟨run,last ?_,List.Perm.refl _⟩
    have no : ¬ at_ > 0#usize := by scalar_tac
    dsimp only
    unfold insert_loop.body
    simp only [no,↓reduceIte,bind_ok]
  | succ k ih =>
    intro run at_ e lt
    have yes : at_ > 0#usize := by scalar_tac
    obtain ⟨i,less,wrap,iv⟩ := Straight.minusSize at_ 1#usize (by scalar_tac)
    have iv : i.val = k := by rw [iv,e]; simp
    have low : i.val < run.val.length := by omega
    have seek : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Note) run i = ok run.val[i.val] := by
      obtain ⟨x,go,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec run i low)
      rw [show alloc.vec.Vec.index _ run i = alloc.vec.Vec.index_usize run i by simp,go,is]
    obtain ⟨b,test⟩ := passes_total note run.val[i.val]
    cases b with
    | false =>
      refine ⟨run,last ?_,List.Perm.refl _⟩
      dsimp only
      unfold insert_loop.body
      simp only [yes,↓reduceIte,less,wrap,seek,test,lift,bind_ok,Bool.false_eq_true]
    | true =>
      obtain ⟨t,swapped,tv⟩ := swap_exact run.slice i at_ low lt
      obtain ⟨out,go,perm⟩ := ih ⟨t⟩ i iv (by
        show i.val < t.val.length
        rw [tv,List.length_set,List.length_set]; exact low)
      refine ⟨out,(more ?_).trans go,perm.trans ?_⟩
      · dsimp only
        unfold insert_loop.body
        simp only [yes,↓reduceIte,less,wrap,seek,test,lift,bind_ok]
        exact (Straight.pass swapped fun s => ok (ControlFlow.cont ((⟨s⟩ : alloc.vec.Vec Note),i))).trans rfl
      · show t.val.Perm run.val
        rw [tv]; exact set_perm low lt

theorem insert_perm (run : alloc.vec.Vec Note) (note : Note) (room : run.val.length < Std.Usize.max) :
    ∃ out, bald_layout_gnu_notes.insert run note = ok out ∧ out.val.Perm (run.val ++ [note]) := by
  obtain ⟨w,pushed,wv⟩ := push run note room
  have len : (alloc.vec.Vec.len w).val = run.val.length + 1 := by simp [wv]
  obtain ⟨i,less,wrap,iv⟩ := Straight.minusSize (alloc.vec.Vec.len w) 1#usize (by rw [len]; simp)
  obtain ⟨out,go,perm⟩ := insert_walk note _ w i rfl (by rw [iv,len,wv]; simp)
  refine ⟨out,?_,wv ▸ perm⟩
  unfold bald_layout_gnu_notes.insert
  simp only [pushed,less,wrap,lift,bind_ok,uncurry]
  exact go

/-- One kind of note. -/
def property : Kind → Bool | .Property => true | _ => false
def orphan : Kind → Bool | .Orphan => true | _ => false
def build : Kind → Bool | .BuildId => true | _ => false
def scripted : Kind → Bool | .Script _ => true | _ => false

private theorem is_property (k : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq k .Property = ok (property k) := by
  cases k <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq,property,Discriminant.read_discriminant,Kind.read_discriminant]
private theorem is_orphan (k : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq k .Orphan = ok (orphan k) := by
  cases k <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq,orphan,Discriminant.read_discriminant,Kind.read_discriminant]

private theorem before {s : Slice α} {i : Nat} {x : α} {xs : List α} (e : s.val.drop i = x :: xs) :
    s.val.take i ++ [x] <+: s.val := by
  refine ⟨xs,?_⟩
  rw [List.append_assoc]
  show s.val.take i ++ (x :: xs) = _
  rw [← e,List.take_append_drop]

theorem join_exact (run : alloc.vec.Vec Note) (notes : Slice Note) (k : Kind) (t : Kind → Bool)
    (is : ∀ x, Kind.Insts.CoreCmpPartialEqKind.eq x k = ok (t x)) (room : run.val.length + (notes.val.filter (t ·.kind)).length ≤ Std.Usize.max) :
    ∃ out, join run notes k = ok out ∧ out.val.Perm (run.val ++ notes.val.filter (t ·.kind)) := by
  have go := walk (body := fun p => join_loop.body k p.1 p.2) notes
    (I := fun seen out => out.val.Perm (run.val ++ seen.filter (t ·.kind))) (Q := fun out => out.val.Perm (run.val ++ notes.val.filter (t ·.kind)))
    (fun i x xs st e inv => by
      obtain ⟨next,_,_⟩ := item notes i x xs e
      unfold join_loop.body
      simp only [next,is,bind_ok,uncurry]
      cases h : t x.kind with
      | false => exact ⟨st,by simp only [Bool.false_eq_true,↓reduceIte],by simpa [List.filter_append,h] using inv⟩
      | true =>
        have more_ := ((before e).filter (t ·.kind)).length_le
        rw [List.filter_append,List.length_append,show ([x].filter (t ·.kind)) = [x] by simp [h],List.length_singleton] at more_
        obtain ⟨out,go,perm⟩ := insert_perm st x (by rw [inv.length_eq,List.length_append]; omega)
        refine ⟨out,by simp only [↓reduceIte,go,bind_ok,uncurry],perm.trans ?_⟩
        rw [List.filter_append,← List.append_assoc]
        simpa [h] using inv.append_right [x])
    (fun i st e inv => ⟨st,by unfold join_loop.body; simp only [noItem notes i e,bind_ok,uncurry],inv⟩) run (by simp)
  obtain ⟨out,run_,is_⟩ := go
  refine ⟨out,?_,is_⟩
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter notes = ok ⟨notes,0⟩ := rfl
  unfold join join_loop
  simp only [iter,bind_ok,uncurry]
  exact run_

private theorem gathered (notes : Slice Note) : ∃ run script, plan_loop ⟨notes,0⟩ (alloc.vec.Vec.new Note) (alloc.vec.Vec.new Note) =
    ok (run,script) ∧ run.val = notes.val.filter (build ·.kind) ∧ script.val.Perm (notes.val.filter (scripted ·.kind)) := by
  have go := walk (body := fun p => plan_loop.body p.1 p.2.1 p.2.2) notes
    (I := fun seen p => p.1.val = seen.filter (build ·.kind) ∧ p.2.val.Perm (seen.filter (scripted ·.kind)))
    (Q := fun p => p.1.val = notes.val.filter (build ·.kind) ∧ p.2.val.Perm (notes.val.filter (scripted ·.kind)))
    (fun i x xs st e inv => by
      obtain ⟨next,_,_⟩ := item notes i x xs e
      have short : (notes.val.take i).length < Std.Usize.max := by
        have := (before e).length_le
        rw [List.length_append,List.length_singleton] at this
        have := notes.property
        scalar_tac
      unfold plan_loop.body
      simp only [next,bind_ok,uncurry]
      cases h : x.kind with
      | BuildId =>
        obtain ⟨w,run,wv⟩ := push st.1 x (by rw [inv.1]; exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) short)
        exact ⟨(w,st.2),by simp only [run,bind_ok],by simp [wv,inv.1,List.filter_append,build,h],by simpa [List.filter_append,scripted,h] using inv.2⟩
      | Script a =>
        obtain ⟨w,run,perm⟩ := insert_perm st.2 x (by rw [inv.2.length_eq]; exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) short)
        refine ⟨(st.1,w),by simp only [run,bind_ok],by simp [inv.1,List.filter_append,build,h],perm.trans ?_⟩
        simpa [List.filter_append,scripted,h] using inv.2.append_right [x]
      | Property => exact ⟨st,rfl,by simp [inv.1,List.filter_append,build,h],by simpa [List.filter_append,scripted,h] using inv.2⟩
      | Orphan => exact ⟨st,rfl,by simp [inv.1,List.filter_append,build,h],by simpa [List.filter_append,scripted,h] using inv.2⟩)
    (fun i st e inv => ⟨st,by unfold plan_loop.body; simp only [noItem notes i e,bind_ok,uncurry],inv⟩)
    (alloc.vec.Vec.new Note,alloc.vec.Vec.new Note) ⟨rfl,List.Perm.refl _⟩
  obtain ⟨⟨run,script⟩,go,is⟩ := go
  exact ⟨run,script,go,is⟩

private theorem kinds_perm (l : List Note) :
    (l.filter (build ·.kind) ++ l.filter (scripted ·.kind) ++ l.filter (property ·.kind) ++ l.filter (orphan ·.kind)).Perm l := by
  classical
  refine List.perm_iff_count.mpr fun a => ?_
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.count_append] at ih ⊢
    have one : (build x.kind = true ∧ scripted x.kind = false ∧ property x.kind = false ∧ orphan x.kind = false) ∨
        (build x.kind = false ∧ scripted x.kind = true ∧ property x.kind = false ∧ orphan x.kind = false) ∨
        (build x.kind = false ∧ scripted x.kind = false ∧ property x.kind = true ∧ orphan x.kind = false) ∨
        (build x.kind = false ∧ scripted x.kind = false ∧ property x.kind = false ∧ orphan x.kind = true) := by
      cases x.kind <;> simp [build,scripted,property,orphan]
    rcases one with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ <;>
      simp only [List.filter_cons,a1,a2,a3,a4,↓reduceIte,Bool.false_eq_true,List.count_cons] <;> omega

/-- Each note is in one of the two runs. The second one is empty unless the build ID leads the first. -/
theorem plan_exact (notes : Slice Note) (shared : Bool) : ∃ run at_ script, plan notes shared = ok (run,at_,script) ∧
    (run.val ++ script.val).Perm notes.val ∧ (script.val ≠ [] → at_ = .Front) := by
  obtain ⟨run,script,first,isRun,isScript⟩ := gathered notes
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter notes = ok ⟨notes,0⟩ := rfl
  have empty : ∀ v : alloc.vec.Vec Note, alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := fun v => by
    simp [alloc.vec.Vec.is_empty]
  -- The run that the orphans join, and the rest.
  have finish : ∀ (v w : alloc.vec.Vec Note), (v.val ++ w.val).Perm (run.val ++ script.val) → ∃ x out, join v notes .Property = ok x ∧
      join x notes .Orphan = ok out ∧ (out.val ++ w.val).Perm notes.val := by
    intro v w perm
    have all := kinds_perm notes.val
    have size : v.val.length + (notes.val.filter (property ·.kind)).length + (notes.val.filter (orphan ·.kind)).length ≤ Std.Usize.max := by
      have a := all.length_eq
      have b := perm.length_eq
      have c := isScript.length_eq
      have := notes.property
      rw [isRun] at b
      simp only [List.length_append] at a b
      scalar_tac
    obtain ⟨x,one,px⟩ := join_exact v notes .Property property is_property (by omega)
    obtain ⟨y,two,py⟩ := join_exact x notes .Orphan orphan is_orphan (by rw [px.length_eq,List.length_append]; omega)
    refine ⟨x,y,one,two,?_⟩
    classical
    refine List.Perm.trans ?_ all
    refine List.perm_iff_count.mpr fun a => ?_
    have a1 := py.count_eq a
    have a2 := px.count_eq a
    have a3 := perm.count_eq a
    have a4 := isScript.count_eq a
    rw [isRun] at a3
    simp only [List.count_append] at *
    omega
  have done_ : ∀ (v w : alloc.vec.Vec Note) (at_ : Place), (v.val ++ w.val).Perm (run.val ++ script.val) → (w.val ≠ [] → at_ = .Front) →
      ∃ a b c, (do
        let x ← join v notes .Property
        let y ← join x notes .Orphan
        ok (y,at_,w)) = ok (a,b,c) ∧ (a.val ++ c.val).Perm notes.val ∧ (c.val ≠ [] → b = .Front) := by
    intro v w at_ perm front
    obtain ⟨x,out,one,two,all⟩ := finish v w perm
    exact ⟨out,at_,w,by simp only [one,two,bind_ok],all,front⟩
  unfold plan
  simp only [iter,first,empty,bind_ok,uncurry]
  by_cases none_ : run.val = []
  · by_cases none' : script.val = []
    · cases shared <;> simp only [none_,none',decide_true,↓reduceIte,Bool.false_eq_true,bind_ok,uncurry] <;>
        exact done_ run script _ (List.Perm.refl _) fun h => absurd none' h
    · simp only [none_,none',decide_true,decide_false,↓reduceIte,Bool.false_eq_true,bind_ok,uncurry]
      exact done_ script run _ List.perm_append_comm fun h => absurd none_ h
  · simp only [none_,decide_false,↓reduceIte,Bool.false_eq_true,bind_ok,uncurry]
    exact done_ run script _ (List.Perm.refl _) fun _ => rfl

/-! # Where the notes go -/

private theorem rank_total (i : OutputSectionId) (ranks : Slice Std.Usize) : Total (rank i ranks) := by
  unfold rank
  refine bind_total ⟨_,rfl⟩ fun j => bind_total ?_ fun o => by cases o <;> exact ⟨_,rfl⟩
  unfold core.slice.Slice.get
  exact ⟨_,by simp [core.slice.index.SliceIndexUsizeSlice]; rfl⟩

private theorem rodata_run (s : OutputSection) : ∃ b, is_rodata s = ok b ∧ (b = true → memory s) := by
  unfold is_rodata
  simp only [alloc_flag,lift,bind_ok]
  split
  · rename_i m
    obtain ⟨b,run⟩ : Total (do
        let s1 ← alloc.boxed.AsRefBox.as_ref s.name
        core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s1 (Array.make 7#usize [46#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8])) :=
      bind_total ⟨_,rfl⟩ fun _ => equal_total _ _
    exact ⟨b,run,fun _ => (has_memory s).mp m⟩
  · exact ⟨_,rfl,by simp⟩

private theorem all_equal : ∀ a b : List Std.U8, a.length = b.length →
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (a.zip b) = (ok (decide (a = b)) : Result Bool)
  | [],[],_ => rfl
  | x :: a,y :: b,h => by
    simp only [List.length_cons,Nat.succ.injEq] at h
    simp [all_equal a b h]
    split <;> simp_all; rfl

/-- That section is called `.rodata`. -/
theorem rodata_named {s : OutputSection} (h : is_rodata s = ok true) : s.name.val.map UScalar.val = [46,114,111,100,97,116,97] := by
  have same : ∀ (a : Slice Std.U8) (b : Array Std.U8 7#usize), core.array.equality.SliceArray.eq core.cmp.PartialEqU8 a b = ok true → a.val = b.val := by
    intro a b run
    unfold core.array.equality.SliceArray.eq at run
    split at run
    · rename_i len
      rw [all_equal _ _ len] at run; simpa using run
    · simp at run
  unfold is_rodata at h
  simp only [alloc_flag,lift,bind_ok] at h
  split at h
  · simp only [alloc.boxed.AsRefBox.as_ref,bind_ok] at h
    rw [same _ _ h]; rfl
  · simp at h

/-- Notes only follow sections with memory. -/
theorem follows_run (s : OutputSection) (at_ : Place) (rodata earlier : Bool) :
    ∃ b, follows s at_ rodata earlier = ok b ∧
    (b = true → memory s ∧ at_ ≠ .Front ∧ Settled s) := by
  obtain ⟨d,named⟩ := statement_total s.name
  obtain ⟨r,run,is⟩ := rodata_run s
  unfold follows
  simp only [alloc_flag,write_flag,lift,bind_ok,named,run]
  by_cases m : memory s
  · have yes := (has_memory s).mpr m
    refine Exists.imp (fun b h => ⟨h.1,fun e => ⟨m,h.2 e⟩⟩) (?_ : ∃ b, _ ∧ (b = true → at_ ≠ .Front ∧ Settled s))
    simp only [yes,↓reduceIte,bind_ok]
    by_cases w : s.flags &&& 1#u64 = 0#u64
    · have calm : Settled s := .inl w
      simp only [w,↓reduceIte,bind_ok]
      cases at_ with
      | Front => exact ⟨false,rfl,by simp⟩
      | _ =>
        dsimp only
        repeat' first
          | exact ⟨_,rfl,fun _ => ⟨by simp,calm⟩⟩
          | (simp only [bind_ok]; done)
          | simp only [bind_ok]
          | split
    · simp only [w,↓reduceIte,bind_ok]
      cases at_ with
      | Front => exact ⟨false,rfl,by simp⟩
      | AfterInterp => exact ⟨_,rfl,fun e => ⟨by simp,.inr (.inl (by simpa using e))⟩⟩
      | AfterRodata =>
        have calm : r = true → Settled s := fun e => .inr (.inr (by rw [run,e]))
        cases rodata <;> cases earlier <;> cases r <;> simp [w] <;> exact calm rfl
      | ReadOnlyEnd =>
        simp [w]
  · have no : (s.flags &&& 2#u64 != 0#u64) = false := by
      cases h : (s.flags &&& 2#u64 != 0#u64) with
      | true => exact absurd ((has_memory s).mp h) m
      | false => rfl
    have r_ : r = false := by cases r with | true => exact absurd (is rfl) m | false => rfl
    simp only [no,r_,Bool.false_eq_true,↓reduceIte,bind_ok,ite_self]
    cases at_ <;> exact ⟨false,rfl,by simp⟩

/-- Read-only code of GNU ld's order. -/
def Coded (s : OutputSection) : Prop :=
  memory s ∧ s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 ≠ 0#u64 ∧ s.sh_type ≠ 8#u32 ∧ 20 ≤ s.rank.val ∧ s.rank.val ≤ 26

/-- It lies before all code or behind it. -/
def Sided (s : OutputSection) : Prop := s.rank.val ≤ 3 ∨ s.rank.val = 27 ∨ is_rodata s = ok true

/-- Such notes follow all code. -/
def Wide (at_ : Place) (rodata : Bool) : Prop := at_ = .ReadOnlyEnd ∨ at_ = .AfterRodata ∧ rodata = false

theorem follows_sides (s : OutputSection) (at_ : Place) (rodata earlier : Bool) {b : Bool} (run : follows s at_ rodata earlier = ok b) :
    (b = true → Sided s ∨ Wide at_ rodata) ∧ (Wide at_ rodata → Coded s → b = true) := by
  obtain ⟨d,named⟩ := statement_total s.name
  obtain ⟨r,isR,-⟩ := rodata_run s
  have sided : r = true → Sided s := fun e => .inr (.inr (by rw [isR,e]))
  have nobits : bald_elf_types.SHT_NOBITS = 8#u32 := by simp only [global_simps]
  unfold follows at run
  simp only [alloc_flag,write_flag,lift,bind_ok,named,isR,nobits] at run
  have three : s.rank ≤ 3#u16 ↔ s.rank.val ≤ 3 := Iff.rfl
  have border : s.rank < 27#u16 ↔ s.rank.val < 27 := Iff.rfl
  have last_ : s.rank ≤ 29#u16 ↔ s.rank.val ≤ 29 := Iff.rfl
  have own : s.rank = 27#u16 ↔ s.rank.val = 27 := ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  simp only [three,border,last_,own] at run
  by_cases m : s.flags &&& 2#u64 = 0#u64
  · -- Without memory only a `.rodata` could be followed, and that has some.
    have no : ¬Coded s := fun c => c.1 m
    refine ⟨fun e => ?_,fun _ c => absurd c no⟩
    subst e
    cases at_ <;> cases rodata <;> cases r <;> simp [m,Wide] at run ⊢
    exact sided rfl
  by_cases w : s.flags &&& 1#u64 = 0#u64
  swap
  · have no : ¬Coded s := fun c => w c.2.1
    refine ⟨fun e => ?_,fun _ c => absurd c no⟩
    subst e
    cases at_ <;> cases rodata <;> cases r <;> simp [m,w,Wide] at run ⊢ <;> first | exact sided rfl | exact .inl run
  by_cases z : s.sh_type = 8#u32
  · have no : ¬Coded s := fun c => c.2.2.2.1 z
    refine ⟨fun e => ?_,fun _ c => absurd c no⟩
    subst e
    cases at_ <;> cases rodata <;> cases r <;> simp [m,w,z,Wide] at run ⊢ <;> first | exact sided rfl | exact .inl run
  constructor
  · intro e
    subst e
    cases at_ <;> cases rodata <;> cases r <;> simp [m,w,z,Wide] at run ⊢ <;>
      first
      | exact sided rfl
      | exact .inl run
      | (split at run
         · split at run
           · rename_i h; exact .inr (.inl h)
           · simp at run
         · simp at run)
  · intro wide code
    obtain ⟨-,-,-,-,low,high⟩ := code
    rcases wide with rfl|⟨rfl,rfl⟩
    · have : s.rank.val ≤ 29 := by omega
      simpa [m,w,z,this] using run.symm
    · have : s.rank.val < 27 := by omega
      simpa [m,w,z,this] using run.symm

/-- Notes at `n` don't split the code: all of it lies on one side. -/
def Clear (secs : Slice OutputSection) (rest : List OutputSectionId) (n : Nat) : Prop :=
  (∀ (k : Nat), n = k + 1 → ∃ i s, rest[k]? = some i ∧ secs.val[i.val]? = some s ∧ memory s ∧ Sided s) ∨
    ∀ (j : Nat) i s, n ≤ j → rest[j]? = some i → secs.val[i.val]? = some s → ¬Coded s

/-- The notes go before everything, or directly after a section with memory. -/
theorem position_exact (secs : Slice OutputSection) (rest : Slice OutputSectionId) (known : Known secs rest.val) (at_ : Place)
    (first : Std.Usize) (ranks : Slice Std.Usize) : ∃ n, position secs rest at_ first ranks = ok n ∧ n.val ≤ rest.val.length ∧
      (at_ = .Front → n.val = 0) ∧ (∀ (k : Nat), n.val = k + 1 → ∃ i s, rest.val[k]? = some i ∧ secs.val[i.val]? = some s ∧ memory s ∧ Settled s) ∧
      Clear secs rest.val n.val := by
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter rest = ok ⟨rest,0⟩ := rfl
  obtain ⟨rodata,one,_⟩ := walk (body := fun p => position_loop0.body secs p.1 p.2) rest (I := fun _ _ => True) (Q := fun _ => True)
    (fun i x xs st e _ => by
      obtain ⟨next,_,mem⟩ := item rest i x xs e
      obtain ⟨j,s,isJ,seek,_⟩ := at_index secs x (known x mem)
      obtain ⟨b,run,_⟩ := rodata_run s
      unfold position_loop0.body
      simp only [next,isJ,seek,run,bind_ok,uncurry]
      cases st <;> exact ⟨_,rfl,trivial⟩)
    (fun i st e _ => ⟨st,by unfold position_loop0.body; simp only [noItem rest i e,bind_ok,uncurry],trivial⟩) false trivial
  have len : (Slice.len rest).val = rest.val.length := by simp
  obtain ⟨n,two,is⟩ := count (body := fun p => position_loop1.body secs rest at_ first ranks rodata p.1 p.2) (Slice.len rest)
    (I := fun k n => n.val ≤ k ∧ k ≤ rest.val.length ∧
      (at_ = .Front → n.val = 0) ∧ (∀ (k : Nat), n.val = k + 1 → ∃ i s, rest.val[k]? = some i ∧ secs.val[i.val]? = some s ∧ memory s ∧ Settled s) ∧
      (¬Wide at_ rodata → ∀ (k : Nat), n.val = k + 1 → ∃ i s, rest.val[k]? = some i ∧ secs.val[i.val]? = some s ∧ memory s ∧ Sided s) ∧
      (Wide at_ rodata → ∀ (j : Nat) i s, n.val ≤ j → j < k → rest.val[j]? = some i → secs.val[i.val]? = some s → ¬Coded s))
    (Q := fun n => n.val ≤ rest.val.length ∧
      (at_ = .Front → n.val = 0) ∧ (∀ (k : Nat), n.val = k + 1 → ∃ i s, rest.val[k]? = some i ∧ secs.val[i.val]? = some s ∧ memory s ∧ Settled s) ∧
      Clear secs rest.val n.val)
    (fun a n st lt nv next inv => by
      rw [len] at lt
      have mem : rest.val[a.val] ∈ rest.val := List.getElem_mem _
      obtain ⟨j,s,isJ,seek,here⟩ := at_index secs rest.val[a.val] (known _ mem)
      obtain ⟨m,ranked⟩ := rank_total rest.val[a.val] ranks
      obtain ⟨b,test,yes⟩ := follows_run s at_ rodata (decide (m < first))
      obtain ⟨sided,wide⟩ := follows_sides s at_ rodata (decide (m < first)) test
      unfold position_loop1.body
      simp only [next,fetch rest a lt,isJ,seek,ranked,test,bind_ok,uncurry]
      cases b with
      | false =>
        refine ⟨st,by simp only [Bool.false_eq_true,↓reduceIte],by omega,by omega,inv.2.2.1,inv.2.2.2.1,inv.2.2.2.2.1,fun h j i t lo hi f g code => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with o|rfl
        · exact inv.2.2.2.2.2 h j i t lo o f g code
        · rw [List.getElem?_eq_getElem lt] at f
          obtain rfl := Option.some.inj f
          rw [here] at g
          obtain rfl := Option.some.inj g
          exact absurd (wide h code) (by simp)
      | true =>
        obtain ⟨z,plus,wrap,zv⟩ := Straight.plusSize a 1#usize (by have := rest.property; scalar_tac)
        have zv : z.val = a.val + 1 := by rw [zv]; simp
        refine ⟨z,by simp only [↓reduceIte,plus,wrap,lift,bind_ok],by omega,by omega,fun f => absurd f (yes rfl).2.1,fun k e => ?_,fun h k e => ?_,fun h j i t lo hi => by omega⟩
        · obtain rfl : k = a.val := by omega
          exact ⟨_,s,List.getElem?_eq_getElem lt,here,(yes rfl).1,(yes rfl).2.2⟩
        · obtain rfl : k = a.val := by omega
          exact ⟨_,s,List.getElem?_eq_getElem lt,here,(yes rfl).1,(sided rfl).resolve_right h⟩)
    (fun a st next far inv => ⟨st,by unfold position_loop1.body; simp only [next,bind_ok,uncurry],by omega,inv.2.2.1,inv.2.2.2.1,by
      by_cases h : Wide at_ rodata
      · exact .inr fun j i s lo f g => inv.2.2.2.2.2 h j i s lo (by have := (List.getElem?_eq_some_iff.mp f).1; rw [len] at far; omega) f g
      · exact .inl (inv.2.2.2.2.1 h)⟩)
    0#usize 0#usize ⟨by simp,by simp,by simp,by simp,fun _ => by simp,fun _ j i s _ h => absurd h (Nat.not_lt_zero _)⟩
  refine ⟨n,?_,is⟩
  unfold position
  simp only [iter,bind_ok]
  exact (Straight.pass one _).trans two

private theorem first_total (run : Slice Note) (ranks : Slice Std.Usize) : Total (first_rank run ranks) := by
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter run = ok ⟨run,0⟩ := rfl
  obtain ⟨n,go,_⟩ := walk (body := fun p => first_rank_loop.body ranks p.1 p.2) run (I := fun _ _ => True) (Q := fun _ => True)
    (fun i x xs st e _ => by
      obtain ⟨next,_,_⟩ := item run i x xs e
      obtain ⟨m,ranked⟩ := rank_total x.id ranks
      unfold first_rank_loop.body
      simp only [next,ranked,lift,bind_ok,uncurry]
      exact ⟨_,rfl,trivial⟩)
    (fun i st e _ => ⟨st,by unfold first_rank_loop.body; simp only [noItem run i e,bind_ok,uncurry],trivial⟩) core.num.Usize.MAX trivial
  refine ⟨n,?_⟩
  unfold first_rank
  simp only [iter,bind_ok]
  exact go

/-! # The new order -/

theorem add_exact (out : alloc.vec.Vec OutputSectionId) (notes : Slice Note) (room : out.val.length + notes.val.length ≤ Std.Usize.max) :
    ∃ w, add out notes = ok w ∧ w.val = out.val ++ notes.val.map (·.id) := by
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter notes = ok ⟨notes,0⟩ := rfl
  obtain ⟨w,go,is⟩ := walk (body := fun p => add_loop.body p.1 p.2) notes (I := fun seen w => w.val = out.val ++ seen.map (·.id))
    (Q := fun w => w.val = out.val ++ notes.val.map (·.id))
    (fun i x xs st e inv => by
      obtain ⟨next,_,_⟩ := item notes i x xs e
      have := (before e).length_le
      rw [List.length_append,List.length_singleton] at this
      obtain ⟨w,run,wv⟩ := push st x.id (by rw [inv,List.length_append,List.length_map]; omega)
      unfold add_loop.body
      simp only [next,run,bind_ok,uncurry]
      exact ⟨w,rfl,by rw [wv,inv]; simp⟩)
    (fun i st e inv => ⟨st,by unfold add_loop.body; simp only [noItem notes i e,bind_ok,uncurry],inv⟩) out (by simp)
  refine ⟨w,?_,is⟩
  unfold add
  simp only [iter,bind_ok]
  exact go

theorem copy_exact (out : alloc.vec.Vec OutputSectionId) (rest : Slice OutputSectionId) (a b : Std.Usize) (le : a.val ≤ b.val)
    (inside : b.val ≤ rest.val.length) (room : out.val.length + (b.val - a.val) ≤ Std.Usize.max) :
    ∃ w, bald_layout_gnu_notes.copy out rest a b = ok w ∧ w.val = out.val ++ (rest.val.take b.val).drop a.val := by
  obtain ⟨w,go,is⟩ := count (body := fun p => copy_loop.body rest p.1 p.2) b
    (I := fun k w => a.val ≤ k ∧ k ≤ b.val ∧ w.val = out.val ++ (rest.val.take k).drop a.val) (Q := fun w => w.val = out.val ++ (rest.val.take b.val).drop a.val)
    (fun i n st lt nv next inv => by
      obtain ⟨low,_,is⟩ := inv
      obtain ⟨w,run,wv⟩ := push st rest.val[i.val] (by
        rw [is,List.length_append,List.length_drop,List.length_take]; omega)
      unfold copy_loop.body
      simp only [next,fetch rest i (by omega),run,bind_ok,uncurry]
      refine ⟨w,rfl,by omega,by omega,?_⟩
      rw [wv,is,List.append_assoc,List.take_add_one,List.getElem?_eq_getElem (by omega : i.val < rest.val.length),
        List.drop_append_of_le_length (by rw [List.length_take]; omega)]
      rfl)
    (fun i st next ge inv => ⟨st,by unfold copy_loop.body; simp only [next,bind_ok,uncurry],by
      rw [inv.2.2,show i.val = b.val by omega]⟩) a out ⟨Nat.le_refl _,le,by simp⟩
  exact ⟨w,go,is⟩

theorem splice_exact (rest : Slice OutputSectionId) (at_ end_ : Std.Usize) (run script : Slice Note) (le : at_.val ≤ end_.val)
    (inside : end_.val ≤ rest.val.length) (room : rest.val.length + run.val.length + script.val.length ≤ Std.Usize.max) :
    ∃ out, splice rest (at_,run) (end_,script) = ok out ∧ out.val = rest.val.take at_.val ++ run.val.map (·.id) ++
      (rest.val.take end_.val).drop at_.val ++ script.val.map (·.id) ++ rest.val.drop end_.val := by
  have lr : (Slice.len rest).val = rest.val.length := by simp
  have lu : (Slice.len run).val = run.val.length := by simp
  have ls : (Slice.len script).val = script.val.length := by simp
  obtain ⟨a,one,wone,av⟩ := Straight.plusSize (Slice.len rest) (Slice.len run) (by omega)
  obtain ⟨b,two,wtwo,_⟩ := Straight.plusSize a (Slice.len script) (by omega)
  obtain ⟨u,r1,uv⟩ := copy_exact (alloc.vec.Vec.with_capacity _ b) rest 0#usize at_ (by simp) (by omega) (by
    simp [alloc.vec.Vec.with_capacity]; omega)
  have uv : u.val = rest.val.take at_.val := by rw [uv]; simp [alloc.vec.Vec.with_capacity]
  have ul := congrArg List.length uv
  rw [List.length_take] at ul
  obtain ⟨v,r2,vv⟩ := add_exact u run (by omega)
  have vl := congrArg List.length vv
  rw [List.length_append,List.length_map] at vl
  obtain ⟨w,r3,wv⟩ := copy_exact v rest at_ end_ le inside (by omega)
  have wl := congrArg List.length wv
  rw [List.length_append,List.length_drop,List.length_take] at wl
  obtain ⟨x,r4,xv⟩ := add_exact w script (by omega)
  have xl := congrArg List.length xv
  rw [List.length_append,List.length_map] at xl
  obtain ⟨y,r5,yv⟩ := copy_exact x rest end_ (Slice.len rest) (by omega) (by omega) (by omega)
  refine ⟨y,?_,?_⟩
  · unfold splice
    -- The capacity is a checked or a wrapping sum, depending on the build.
    first
      | refine Eq.trans (show _ = (do
          let i ← Slice.len rest + Slice.len run
          let j ← i + Slice.len script
          let u ← bald_layout_gnu_notes.copy (alloc.vec.Vec.with_capacity _ j) rest 0#usize at_
          let v ← add u run
          let w ← bald_layout_gnu_notes.copy v rest at_ end_
          let x ← add w script
          bald_layout_gnu_notes.copy x rest end_ (Slice.len rest)) from rfl) ?_
        simp only [one,wone,two,wtwo,r1,r2,r3,r4,r5,lift,bind_ok]
      | refine Eq.trans (show _ = (do
          let i ← lift (Std.Usize.wrapping_add (Slice.len rest) (Slice.len run))
          let j ← lift (Std.Usize.wrapping_add i (Slice.len script))
          let u ← bald_layout_gnu_notes.copy (alloc.vec.Vec.with_capacity _ j) rest 0#usize at_
          let v ← add u run
          let w ← bald_layout_gnu_notes.copy v rest at_ end_
          let x ← add w script
          bald_layout_gnu_notes.copy x rest end_ (Slice.len rest)) from rfl) ?_
        simp only [one,wone,two,wtwo,r1,r2,r3,r4,r5,lift,bind_ok]
  · rw [yv,xv,wv,vv,uv,lr,List.take_length]

private theorem cut (l : List α) {a b : Nat} (le : a ≤ b) : l.take a ++ (l.take b).drop a ++ l.drop b = l := by
  have : l.take a = (l.take b).take a := by rw [List.take_take,Nat.min_eq_left le]
  rw [this,List.take_append_drop,List.take_append_drop]

private theorem final_filter {secs : Slice OutputSection} {l : List OutputSectionId} (f : Final secs l) (p : OutputSectionId → Bool) :
    Final secs (l.filter p) := ⟨f.front.sublist List.filter_sublist,f.threads.sublist List.filter_sublist⟩

private theorem before_memory {secs : Slice OutputSection} {l : List OutputSectionId} (f : Final secs l) {k : Nat} {i : OutputSectionId}
    {s : OutputSection} (here : l[k]? = some i) (at_ : secs.val[i.val]? = some s) (m : memory s) :
    ∀ j ∈ l.take (k+1), ∀ t, secs.val[j.val]? = some t → memory t := by
  intro j mj t ht
  obtain ⟨n,lt,rfl⟩ := List.getElem_of_mem mj
  rw [List.length_take] at lt
  rw [List.getElem_take] at ht
  obtain ⟨lk,rfl⟩ := List.getElem?_eq_some_iff.mp here
  rcases Nat.lt_or_ge n k with less | ge
  · exact List.pairwise_iff_getElem.mp f.front n k (by omega) lk less t s ht at_ m
  · obtain rfl : n = k := by omega
    rw [at_] at ht; cases ht; exact m

/-- The notes that move are read-only, and so are `.rodata` and what has the rank of `.interp`. Bald puts the notes of a shared library
after `.rodata` also if that is writable. -/
def Calm (secs : Slice OutputSection) (order : List OutputSectionId) : Prop := ∀ i ∈ order, ∀ s, secs.val[i.val]? = some s →
  moves secs i = true ∨ s.rank.val ≤ 3 ∨ is_rodata s = ok true → memory s → s.flags &&& 1#u64 = 0#u64

/-- The new order has the same sections, and those that are no notes stay in order. It keeps what the layout of addresses needs. -/
theorem place_exact {F : Type} (inst : core.ops.function.FnOnce F Unit (alloc.vec.Vec Std.Usize)) (inputs : F)
    (ranks : Total (inst.call_once inputs ())) (secs : Slice OutputSection) (order : Slice OutputSectionId) (shared : Bool)
    (known : Known secs order.val) (final : Final secs order.val) :
    ∃ out, place inst secs order shared inputs = ok out ∧ out.val.Perm order.val ∧
      out.val.filter (fun i => !moves secs i) = order.val.filter (fun i => !moves secs i) ∧ Final secs out.val ∧
      (Behind secs order.val → Calm secs order.val → Behind secs out.val) ∧
      -- The notes go to two places.
      ∃ a b c n m : List OutputSectionId, out.val = a ++ n ++ b ++ m ++ c ∧ a ++ b ++ c = order.val.filter (fun i => !moves secs i) ∧
        (∀ i ∈ n ++ m, moves secs i = true ∧ i ∈ order.val) ∧ Clear secs (a ++ b ++ c) a.length ∧ Clear secs (a ++ b ++ c) (a ++ b).length := by
  have dv : ∀ {α : Type} (v : alloc.vec.Vec α), (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  obtain ⟨rest,notes,one,isRest,isNotes⟩ := split_exact secs order known
  obtain ⟨run,at_,script,two,perm,lead⟩ := plan_exact (alloc.vec.Vec.deref notes) shared
  rw [dv] at perm
  have restFinal : Final secs rest.val := isRest ▸ final_filter final _
  have restKnown : Known secs rest.val := fun i m => known i (by rw [isRest] at m; exact (List.mem_filter.mp m).1)
  have noted : ∀ n ∈ run.val ++ script.val, moves secs n.id = true := fun n m => by
    have : n.id ∈ notes.val.map (·.id) := List.mem_map_of_mem (perm.subset m)
    rw [isNotes] at this; exact (List.mem_filter.mp this).2
  have same : (rest.val ++ (run.val ++ script.val).map (·.id)).Perm order.val := by
    refine ((perm.map (·.id)).append_left rest.val).trans ?_
    rw [isNotes,isRest]
    exact List.perm_append_comm.trans (List.filter_append_perm (moves secs) order.val)
  have size := same.length_eq
  simp only [List.length_append,List.length_map] at size
  have most := order.property
  obtain ⟨b,isPlace⟩ : Total (Place.Insts.CoreCmpPartialEqPlace.eq at_ .AfterRodata) := ⟨_,rfl⟩
  obtain ⟨numbers,isNumbers⟩ : Total (if b then inst.call_once inputs () else ok (alloc.vec.Vec.new Std.Usize)) := by
    cases b
    · exact ⟨_,rfl⟩
    · exact ranks
  obtain ⟨first,three⟩ := first_total (alloc.vec.Vec.deref run) (alloc.vec.Vec.deref numbers)
  obtain ⟨n,four,ln,front,after,clear⟩ := position_exact secs (alloc.vec.Vec.deref rest) (by rw [dv]; exact restKnown) at_ first
    (alloc.vec.Vec.deref numbers)
  rw [dv] at ln after clear
  obtain ⟨e,five,le_,after'⟩ : ∃ e : Std.Usize, (if script.val = [] then ok n else
      position secs (alloc.vec.Vec.deref rest) .ReadOnlyEnd 0#usize (alloc.vec.Vec.deref numbers)) = ok e ∧ n.val ≤ e.val ∧ e.val ≤ rest.val.length ∧
      (∀ (k : Nat), e.val = k + 1 → ∃ i s, rest.val[k]? = some i ∧ secs.val[i.val]? = some s ∧ memory s ∧ Settled s) ∧ Clear secs rest.val e.val := by
    by_cases none_ : script.val = []
    · exact ⟨n,by rw [ite_eq_left none_],Nat.le_refl _,ln,after,clear⟩
    · obtain ⟨e,go,l,_,a,c⟩ := position_exact secs (alloc.vec.Vec.deref rest) (by rw [dv]; exact restKnown) .ReadOnlyEnd 0#usize
        (alloc.vec.Vec.deref numbers)
      rw [dv] at l a c
      exact ⟨e,by rw [ite_eq_right none_,go],by rw [front (lead none_)]; exact Nat.zero_le _,l,a,c⟩
  obtain ⟨inside,after',clear'⟩ := after'
  obtain ⟨out,six,is⟩ := splice_exact (alloc.vec.Vec.deref rest) n e (alloc.vec.Vec.deref run) (alloc.vec.Vec.deref script) le_
    (by rw [dv]; exact inside) (by rw [dv,dv,dv]; scalar_tac)
  rw [dv,dv,dv] at is
  have whole := cut rest.val le_
  refine ⟨out,?_,?_,?_,?_,fun behind calm => ?_,_,_,_,_,_,is,by rw [← isRest]; exact whole,fun i m => ?_,
    by rw [whole,show (rest.val.take n.val).length = n.val by rw [List.length_take]; omega]; exact clear,
    by rw [whole,show (rest.val.take n.val ++ (rest.val.take e.val).drop n.val).length = e.val by simp only [List.length_append,List.length_take,List.length_drop]; omega]; exact clear'⟩
  rotate_right
  · rw [← List.map_append] at m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact ⟨noted x mx,same.subset (List.mem_append_right _ (List.mem_map_of_mem mx))⟩
  · have empty : alloc.vec.Vec.is_empty script = ok (decide (script.val = [])) := by simp [alloc.vec.Vec.is_empty]
    unfold place
    simp only [one,two,isPlace,bind_ok,uncurry]
    refine (Straight.pass isNumbers _).trans ?_
    simp only [three,four,empty,bind_ok,decide_eq_true_eq]
    exact (Straight.pass five _).trans six
  · refine List.Perm.trans ?_ same
    rw [is]
    conv => rhs; rw [← whole]
    classical
    refine List.perm_iff_count.mpr fun a => ?_
    simp only [List.count_append,List.map_append]; omega
  · have gone : ∀ l : List Note, (∀ n ∈ l, moves secs n.id = true) → (l.map (·.id)).filter (fun i => !moves secs i) = [] := fun l h => by
      refine List.filter_eq_nil_iff.mpr fun i m => ?_
      obtain ⟨n,mn,rfl⟩ := List.mem_map.mp m
      simp [h n mn]
    have stay : rest.val.filter (fun i => !moves secs i) = order.val.filter (fun i => !moves secs i) := by rw [isRest,List.filter_filter]; simp
    rw [is]
    simp only [List.filter_append,gone run.val fun n m => noted n (by simp [m]),gone script.val fun n m => noted n (by simp [m]),List.append_nil]
    rw [← stay]
    conv => rhs; rw [← whole]
    simp only [List.filter_append]
  · have marked : ∀ l : List Note, (∀ n ∈ l, moves secs n.id = true) → ∀ i ∈ l.map (·.id), Noted secs i := fun l h i m => by
      obtain ⟨n,mn,rfl⟩ := List.mem_map.mp m; exact moves_noted (h n mn)
    have earlier : ∀ (m : Nat), (∀ (k : Nat), m = k + 1 → ∃ i s, rest.val[k]? = some i ∧ secs.val[i.val]? = some s ∧ memory s ∧ Settled s) →
        ∀ j ∈ rest.val.take m, ∀ t, secs.val[j.val]? = some t → memory t := fun m h => by
      cases m with
      | zero => simp
      | succ k => obtain ⟨i,s,here,at_,mem,-⟩ := h k rfl; exact before_memory restFinal here at_ mem
    -- First the notes of the script, then the run before them.
    have one_ : Final secs (rest.val.take e.val ++ script.val.map (·.id) ++ rest.val.drop e.val) :=
      final_insert (by rw [List.take_append_drop]; exact restFinal) (marked _ fun n m => noted n (by simp [m])) (earlier _ after')
    have parts : rest.val.take e.val = rest.val.take n.val ++ (rest.val.take e.val).drop n.val := by
      conv => lhs; rw [← List.take_append_drop n.val (rest.val.take e.val),List.take_take,Nat.min_eq_left le_]
    rw [is]
    simp only [List.append_assoc]
    rw [← List.append_assoc]
    refine final_insert ?_ (marked _ fun n m => noted n (by simp [m])) (earlier _ after)
    rw [parts] at one_
    simpa only [List.append_assoc] using one_
  · have restCalm : ∀ i ∈ rest.val, i ∈ order.val := fun i m => by rw [isRest] at m; exact (List.mem_filter.mp m).1
    have restBehind : Behind secs rest.val := by rw [isRest]; exact behind.sublist List.filter_sublist
    have quiet : ∀ l : List Note, (∀ n ∈ l, moves secs n.id = true ∧ n.id ∈ order.val) → ∀ i ∈ l.map (·.id), ∀ s, secs.val[i.val]? = some s →
        memory s → s.flags &&& 1#u64 = 0#u64 := fun l h i m s hs mem => by
      obtain ⟨n,mn,rfl⟩ := List.mem_map.mp m
      exact calm _ (h n mn).2 s hs (.inl (h n mn).1) mem
    have own : ∀ n ∈ run.val ++ script.val, moves secs n.id = true ∧ n.id ∈ order.val := fun n m =>
      ⟨noted n m,same.subset (List.mem_append_right _ (List.mem_map_of_mem m))⟩
    have earlier : ∀ (m : Nat), (∀ (k : Nat), m = k + 1 → ∃ i s, rest.val[k]? = some i ∧ secs.val[i.val]? = some s ∧ memory s ∧
        Settled s) →
        ∀ j ∈ rest.val.take m, ∀ t, secs.val[j.val]? = some t → memory t → t.flags &&& 1#u64 = 0#u64 := fun m h => by
      cases m with
      | zero => simp
      | succ k =>
        obtain ⟨i,s,here,at_,mem,ro⟩ := h k rfl
        have ro : s.flags &&& 1#u64 = 0#u64 := ro.elim id fun low => calm i (restCalm i (List.mem_of_getElem? here)) s at_ (.inr low) mem
        intro j mj t ht mt
        obtain ⟨n,lt,rfl⟩ := List.mem_iff_getElem.mp mj
        rw [List.length_take] at lt
        rw [List.getElem_take] at ht
        obtain ⟨lk,rfl⟩ := List.getElem?_eq_some_iff.mp here
        rcases Nat.lt_or_ge n k with less | ge
        · by_contra w
          exact List.pairwise_iff_getElem.mp restBehind n k (by omega) lk less t s ht at_ mt mem w ro
        · obtain rfl : n = k := by omega
          rw [at_] at ht; cases ht; exact ro
    have one_ : Behind secs (rest.val.take e.val ++ script.val.map (·.id) ++ rest.val.drop e.val) :=
      behind_insert (by rw [List.take_append_drop]; exact restBehind) (quiet _ fun n m => own n (by simp [m])) (earlier _ after')
    have parts : rest.val.take e.val = rest.val.take n.val ++ (rest.val.take e.val).drop n.val := by
      conv => lhs; rw [← List.take_append_drop n.val (rest.val.take e.val),List.take_take,Nat.min_eq_left le_]
    rw [is]
    simp only [List.append_assoc]
    rw [← List.append_assoc]
    refine behind_insert ?_ (quiet _ fun n m => own n (by simp [m])) (earlier _ after)
    rw [parts] at one_
    simpa only [List.append_assoc] using one_

private theorem rotate (order : Slice OutputSectionId) (h : OutputSectionId) (t : List OutputSectionId) (is : order.val = h :: t) (e : Std.Usize)
    (inside : e.val ≤ order.val.length) (more_ : 1 ≤ e.val) :
    ∃ out, move_property_after_text_loop ⟨1#usize,e⟩ order = ok out ∧ out.val = t.take (e.val-1) ++ h :: t.drop (e.val-1) := by
  have size : order.val.length = t.length + 1 := by rw [is]; rfl
  exact count (body := fun p => move_property_after_text_loop.body p.1 p.2) e
    (I := fun k o => 1 ≤ k ∧ k ≤ e.val ∧ o.val = t.take (k-1) ++ h :: t.drop (k-1)) (Q := fun o => o.val = t.take (e.val-1) ++ h :: t.drop (e.val-1))
    (fun i n st lt nv next inv => by
      obtain ⟨low,_,now⟩ := inv
      obtain ⟨j,less,wrap,jv⟩ := Straight.minusSize i 1#usize (by simpa using low)
      have jv : j.val = i.val - 1 := by rw [jv]; simp
      obtain ⟨k,ik⟩ : ∃ k, i.val = k + 1 := ⟨i.val-1,by omega⟩
      have kt : k < t.length := by omega
      have jk : j.val = k := by omega
      rw [ik,Nat.add_sub_cancel,List.drop_eq_getElem_cons kt] at now
      have len : (t.take k).length = k := by rw [List.length_take]; omega
      have whole : st.val.length = t.length + 1 := by rw [now]; simp; omega
      obtain ⟨o,go,ov⟩ := swap_exact st j i (by omega) (by omega)
      have a : st.val[j.val]'(by omega) = h := by
        have : st.val[j.val]? = some h := by rw [now,jk,List.getElem?_append_right (by omega),len]; simp
        exact (List.getElem?_eq_some_iff.mp this).2
      have b : st.val[i.val]'(by omega) = t[k] := by
        have : st.val[i.val]? = some t[k] := by rw [now,ik,List.getElem?_append_right (by omega),len]; simp
        exact (List.getElem?_eq_some_iff.mp this).2
      unfold move_property_after_text_loop.body
      simp only [next,less,wrap,go,lift,bind_ok,uncurry]
      refine ⟨o,rfl,by omega,by omega,?_⟩
      rw [ov,a,b,now,jk,ik,Nat.add_sub_cancel,List.set_append_right _ _ (by omega),len,Nat.sub_self,List.set_cons_zero,
        List.set_append_right _ _ (by omega),len,Nat.add_sub_cancel_left,List.set_cons_succ,List.set_cons_zero,
        show t.take (k+1) = t.take k ++ [t[k]] by rw [List.take_add_one,List.getElem?_eq_getElem kt]; rfl,List.append_assoc]
      rfl)
    (fun i st next ge inv => ⟨st,by unfold move_property_after_text_loop.body; simp only [next,bind_ok,uncurry],by
      rw [inv.2.2,show i.val = e.val by omega]⟩) 1#usize order ⟨by simp,by simpa using more_,by simp [is]⟩

/-- With an explicit text address, the property note at the front goes to the end of the read-only data. -/
theorem property_exact (secs : Slice OutputSection) (order : Slice OutputSectionId) (known : Known secs order.val) (final : Final secs order.val) :
    ∃ out, move_property_after_text secs order = ok out ∧ out.val.Perm order.val ∧ Final secs out.val := by
  have same : ∃ out, (ok order : Result (Slice OutputSectionId)) = ok out ∧ out.val.Perm order.val ∧ Final secs out.val := ⟨_,rfl,.refl _,final⟩
  have len : (Slice.len order).val = order.val.length := by simp
  unfold move_property_after_text
  dsimp only
  split
  · exact same
  rename_i long
  have long : 2 ≤ order.val.length := by scalar_tac
  obtain ⟨h,x,t,is⟩ : ∃ h x t, order.val = h :: x :: t := by
    match e : order.val with
    | [] => rw [e] at long; simp at long
    | [_] => rw [e] at long; simp at long
    | h :: x :: t => exact ⟨h,x,t,rfl⟩
  have f0 : Slice.index_usize order 0#usize = ok h := by rw [fetch order 0#usize (by simp; omega)]; simp [is]
  have f1 : Slice.index_usize order 1#usize = ok x := by rw [fetch order 1#usize (by simp; omega)]; simp [is]
  obtain ⟨i,s,isI,seek,here⟩ := at_index secs h (known h (by simp [is]))
  obtain ⟨j,u,isJ,seek',_⟩ := at_index secs x (known x (by simp [is]))
  simp only [f0,f1,isI,isJ,seek,bind_ok]
  simp only [seek',alloc_flag,write_flag,lift,bind_ok]
  split
  swap
  · exact same
  rename_i note
  split
  swap
  · exact same
  split
  swap
  · exact same
  rename_i flags
  have mem : memory s := by
    intro none_
    have a := congrArg (· &&& (2#u64).bv) ((UScalar.eq_equiv_bv_eq _ _).mp flags)
    have b := (UScalar.eq_equiv_bv_eq _ _).mp none_
    change (s.flags.bv &&& (2#64 ||| 1#64)) &&& 2#64 = 2#64 &&& 2#64 at a
    change s.flags.bv &&& 2#64 = 0#64 at b
    rw [BitVec.and_assoc,show (2#64 ||| 1#64) &&& 2#64 = 2#64 by decide,b] at a
    exact absurd a (by decide)
  obtain ⟨b1,e1⟩ : Total (core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s.name _) := equal_total s.name (Array.make 18#usize [46#u8,110#u8,111#u8,116#u8,101#u8,46#u8,103#u8,110#u8,117#u8,46#u8,112#u8,114#u8,111#u8,112#u8,101#u8,114#u8,116#u8,121#u8])
  obtain ⟨b2,e2⟩ : Total (core.array.equality.SliceArray.eq core.cmp.PartialEqU8 u.name _) := equal_total u.name (Array.make 5#usize [46#u8,116#u8,101#u8,120#u8,116#u8])
  simp only [alloc.boxed.AsRefBox.as_ref,e1,e2,bind_ok]
  cases b1 <;> cases b2 <;> simp only [↓reduceIte,Bool.false_eq_true] <;> try exact same
  obtain ⟨e,go,le,_,after,-⟩ := position_exact secs order known .ReadOnlyEnd 0#usize (Array.to_slice (Std.Array.empty Std.Usize))
  refine Exists.imp (fun out h => ⟨(Straight.pass go _).trans h.1,h.2⟩) (?_ : ∃ out, move_property_after_text_loop ⟨1#usize,e⟩ order = ok out ∧ _)
  by_cases some_ : 1 ≤ e.val
  · obtain ⟨out,run,ov⟩ := rotate order h (x :: t) is e le some_
    refine ⟨out,run,by rw [ov,is]; exact List.perm_middle.trans (by rw [List.take_append_drop]),?_⟩
    have rest : Final secs (x :: t) := by
      have sub : (x :: t).Sublist order.val := by rw [is]; exact List.sublist_cons_self _ _
      exact ⟨final.front.sublist sub,final.threads.sublist sub⟩
    rw [ov,show h :: (x :: t).drop (e.val-1) = [h] ++ (x :: t).drop (e.val-1) from rfl,← List.append_assoc]
    refine final_insert (by rw [List.take_append_drop]; exact rest) (fun i m => ?_) fun i m => ?_
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨s,here,mem,by simpa [bald_elf_types.SHT_NOTE] using note⟩
    · obtain ⟨k,s',at_,is',mem'⟩ := after (e.val-1) (by omega)
      refine before_memory final at_ is' mem'.1 i ?_
      rw [is,List.take_succ_cons]
      exact List.mem_cons_of_mem _ m
  · refine ⟨order,last ?_,.refl _,final⟩
    show move_property_after_text_loop.body ⟨1#usize,e⟩ order = _
    unfold move_property_after_text_loop.body
    simp only [noNumber 1#usize e (by have : e.val = 0 := by omega
                                      simp [this]),bind_ok,uncurry]

#print axioms position_exact
#print axioms place_exact
#print axioms property_exact
end NotePlaces
