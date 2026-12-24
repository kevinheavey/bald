import LayoutNoteGroups
import LoopRun

/-! Which sections share a PT_NOTE segment when no script and no `--section-start` places them: a run of notes that follow each
other, with the same alignment and permissions. So the segment holds nothing but notes and their padding. -/
open Aeneas Aeneas.Std Result
namespace NoteGroups
open bald_layout_note_groups LoopRun
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open bald_layout_merge_types (OutputSection OutputSectionId)
abbrev Group := Std.Usize × Std.Usize × Std.U64

def number (id : OutputSectionId) : Nat := UScalar.val (ty := .U32) id

/-- The section at a place of the order. -/
def At (outsecs : Slice OutputSection) (order : Slice OutputSectionId) (k : Nat) (x : OutputSection) : Prop :=
  ∃ id, order.val[k]? = some id ∧ outsecs.val[number id]? = some x

/-- A loaded note section with contents. -/
def Note (x : OutputSection) : Prop := x.sh_type = 7#u32 ∧ x.flags &&& 2#u64 ≠ 0#u64 ∧ x.size ≠ 0#u64

/-- The sections from the first to the last place of a group. -/
structure Run (outsecs : Slice OutputSection) (order : Slice OutputSectionId) (g : Group) : Prop where
  range : g.1.val ≤ g.2.1.val
  each : ∀ j, g.1.val ≤ j → j ≤ g.2.1.val → ∃ x, At outsecs order j x ∧ Note x ∧ x.align = g.2.2
  /-- The sections need the same permissions. -/
  same : ∀ i j x y, g.1.val ≤ i → i ≤ g.2.1.val → g.1.val ≤ j → j ≤ g.2.1.val → At outsecs order i x → At outsecs order j y →
    x.flags &&& 5#u64 = y.flags &&& 5#u64

/-- The groups of the first `n` places. -/
structure Groups (outsecs : Slice OutputSection) (order : Slice OutputSectionId) (n : Nat) (v : List Group) : Prop where
  runs : ∀ g ∈ v, Run outsecs order g ∧ g.2.1.val < n
  sorted : v.Pairwise fun a b => a.2.1.val < b.1.val
  /-- Every note is in one. -/
  every : ∀ j x, j < n → At outsecs order j x → Note x → ∃ g ∈ v, g.1.val ≤ j ∧ j ≤ g.2.1.val

variable {outsecs : Slice OutputSection} {order : Slice OutputSectionId}

theorem At.unique {k x y} (a : At outsecs order k x) (b : At outsecs order k y) : x = y := by
  obtain ⟨i,ha,hx⟩ := a
  obtain ⟨j,hb,hy⟩ := b
  rw [ha] at hb; cases hb
  rw [hx] at hy; exact Option.some.inj hy

theorem masked (a b : Std.U64) (h : (a ^^^ b) &&& 5#u64 = 0#u64) : b &&& 5#u64 = a &&& 5#u64 := by
  apply UScalar.eq_of_val_eq
  have h := congrArg UScalar.val h
  simp only [UScalar.val_and,UScalar.val_xor] at h ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (Nat.testBit · i) h
  simp only [Nat.testBit_and,Nat.testBit_xor] at this ⊢
  revert this
  cases a.val.testBit i <;> cases b.val.testBit i <;> cases Nat.testBit (5#u64 : Std.U64).val i <;> simp

theorem flags : bald_elf_types.SHT_NOTE = 7#u32 ∧ bald_elf_types.SHF_ALLOC = ok 2#u64 ∧ bald_elf_types.SHF_WRITE = ok 1#u64 ∧
    bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
  unfold bald_elf_types.SHT_NOTE bald_elf_types.SHF_ALLOC bald_elf_types.SHF_WRITE bald_elf_types.SHF_EXECINSTR
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem fetch {id : OutputSectionId} {x : OutputSection} (h : outsecs.val[number id]? = some x) :
    Slice.index_usize outsecs (UScalar.cast .Usize (id : Std.U32)) = ok x :=
  peek (by simpa [number] using h)

/-- Two notes adjoin if they are equally aligned and need the same permissions. -/
theorem adjoin {a b : OutputSectionId} {x y : OutputSection} (hx : outsecs.val[number a]? = some x) (hy : outsecs.val[number b]? = some y)
    (anchors : Slice Std.I64) (starts : Slice (String × Std.U64)) (none_ : starts.val = []) :
    notes_adjoin outsecs (a,b) (none,anchors) starts =
      ok (decide (x.align = y.align ∧ (x.flags ^^^ y.flags) &&& 5#u64 = 0#u64)) := by
  obtain ⟨_,_,w,e⟩ := flags
  have empty : core.slice.Slice.is_empty starts = ok true := by simp [core.slice.Slice.is_empty,none_]
  have five : (1#u64 ||| 4#u64 : Std.U64) = 5#u64 := by decide
  unfold notes_adjoin
  simp only [bald_layout_merge_types.OutputSectionId.index,bind_ok]
  refine (Straight.pass (fetch hx) _).trans ((Straight.pass (fetch hy) _).trans ?_)
  simp only [bind_ok,empty,ite_true,w,e,lift,five]
  by_cases al : x.align = y.align <;> simp [al]

/-! ## The loop -/

/-- The first step of an iteration that goes on. -/
theorem pull {α β γ : Type} {r : Result α} {x : α} (run : r = ok x) {f : α → Result (ControlFlow β γ)} {P : β → Prop}
    (h : ∃ b, f x = ok (.cont b) ∧ P b) : ∃ b, Std.bind r f = ok (.cont b) ∧ P b := by
  rw [run,bind_ok]; exact h

theorem alone {k : Std.Usize} {x : OutputSection} (here : At outsecs order k.val x) (note : Note x) : Run outsecs order (k,k,x.align) := by
  refine ⟨Nat.le_refl _,fun j lo hi => ?_,fun i j y z a b c d hy hz => ?_⟩
  · obtain rfl : j = k.val := by simp only at lo hi; omega
    exact ⟨x,here,note,rfl⟩
  · obtain rfl : i = k.val := by simp only at a b; omega
    obtain rfl : j = k.val := by simp only at c d; omega
    rw [hy.unique hz]

theorem Groups.skip {n v x} (h : Groups outsecs order n v) (here : At outsecs order n x) (no : ¬Note x) : Groups outsecs order (n+1) v :=
  ⟨fun g m => ⟨(h.runs g m).1,Nat.lt_succ_of_lt (h.runs g m).2⟩,h.sorted,fun j y lt at_ note => by
    by_cases e : j = n
    · subst e; exact absurd (at_.unique here ▸ note) no
    · exact h.every j y (by omega) at_ note⟩

theorem Groups.push {k : Std.Usize} {v x} (h : Groups outsecs order k.val v) (here : At outsecs order k.val x) (note : Note x) :
    Groups outsecs order (k.val+1) (v ++ [(k,k,x.align)]) := by
  refine ⟨fun g m => ?_,?_,fun j y lt at_ yes => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact ⟨(h.runs g m).1,Nat.lt_succ_of_lt (h.runs g m).2⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨alone here note,Nat.lt_succ_self _⟩
  · refine List.pairwise_append.mpr ⟨h.sorted,List.pairwise_singleton _ _,fun a m b n => ?_⟩
    obtain rfl := List.mem_singleton.mp n
    exact (h.runs a m).2
  · by_cases e : j = k.val
    · exact ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),by simp only; omega,by simp only; omega⟩
    · obtain ⟨g,m,r⟩ := h.every j y (by omega) at_ yes
      exact ⟨g,List.mem_append_left _ m,r⟩

theorem Groups.join {k first last : Std.Usize} {align : Std.U64} {init x z} (h : Groups outsecs order k.val (init ++ [(first,last,align)]))
    (next : last.val + 1 = k.val) (before : At outsecs order last.val z) (here : At outsecs order k.val x) (note : Note x)
    (al : z.align = x.align) (perm : (z.flags ^^^ x.flags) &&& 5#u64 = 0#u64) :
    Groups outsecs order (k.val+1) (init ++ [(first,k,align)]) := by
  obtain ⟨sorted,_,apart⟩ := List.pairwise_append.mp h.sorted
  obtain ⟨run,_⟩ := h.runs (first,last,align) (by simp)
  have le : first.val ≤ last.val := run.range
  have same := masked _ _ perm
  have back {j y} (lo : first.val ≤ j) (hi : j ≤ k.val) (at_ : At outsecs order j y) : y.flags &&& 5#u64 = z.flags &&& 5#u64 := by
    by_cases e : j = k.val
    · subst e; rw [at_.unique here]; exact same
    · exact run.same j last.val y z lo (by simp only; omega) le (Nat.le_refl _) at_ before
  refine ⟨fun g m => ?_,?_,fun j y lt at_ yes => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨r,lt⟩ := h.runs g (List.mem_append_left _ m); exact ⟨r,by omega⟩
    · obtain rfl := List.mem_singleton.mp m
      refine ⟨⟨by simp only; omega,fun j lo hi => ?_,fun i j y w a b c d hy hw => (back a b hy).trans (back c d hw).symm⟩,Nat.lt_succ_self _⟩
      by_cases e : j = k.val
      · subst e
        obtain ⟨z',hz,_,is⟩ := run.each last.val le (Nat.le_refl _)
        exact ⟨x,here,note,by rw [← al,before.unique hz]; exact is⟩
      · exact run.each j lo (by simp only at hi ⊢; omega)
  · refine List.pairwise_append.mpr ⟨sorted,List.pairwise_singleton _ _,fun a m b n => ?_⟩
    obtain rfl := List.mem_singleton.mp n
    exact apart a m (first,last,align) (by simp)
  · by_cases e : j = k.val
    · exact ⟨(first,k,align),by simp,by simp only; omega,by simp only; omega⟩
    · obtain ⟨g,m,lo,hi⟩ := h.every j y (by omega) at_ yes
      rcases List.mem_append.mp m with m | m
      · exact ⟨g,List.mem_append_left _ m,lo,hi⟩
      · obtain rfl := List.mem_singleton.mp m
        exact ⟨(first,k,align),by simp,lo,by simp only at hi ⊢; omega⟩

theorem deref {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem get {T : Type} (s : Slice T) (i : Std.Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := by
  rfl

/-- `note_groups` succeeds, and its groups are as `Groups` says. -/
theorem grouped (outsecs : Slice OutputSection) (order : Slice OutputSectionId) (valid : ∀ id ∈ order.val, number id < outsecs.val.length)
    (anchors : Slice Std.I64) (starts : Slice (String × Std.U64)) (none_ : starts.val = []) :
    ∃ v, note_groups outsecs order (none,anchors) starts = ok v ∧ Groups outsecs order order.val.length v.val := by
  obtain ⟨nt,al,_,_⟩ := flags
  have cap : order.val.length ≤ Std.Usize.max := order.property
  unfold note_groups note_groups_loop
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine LoopRun.run _ order.val.length (fun n a => a.1.iter.slice = order ∧ a.1.iter.i = n ∧ a.1.count.val = n ∧ n ≤ order.val.length ∧
    a.2.val.length ≤ n ∧ Groups outsecs order n a.2.val) _ ?_ 0 _
    ⟨rfl,rfl,rfl,Nat.zero_le _,by simp,⟨by simp,by simp,fun j _ lt => absurd lt (by omega)⟩⟩
  rintro n ⟨⟨⟨s,i⟩,k⟩,v⟩ ⟨rfl,rfl,ck,le,few,known⟩
  simp only at ck le few known valid cap ⊢
  subst ck
  unfold note_groups_loop.body
  by_cases lt : k.val < s.val.length
  swap
  · refine .inr ⟨v,?_,?_⟩
    · simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,
        core.slice.iter.IteratorSliceIter.next,lt]
    · obtain e : k.val = s.val.length := by omega
      rw [← e]; exact known
  left
  obtain ⟨k',u1,_,u3⟩ := up k (by omega)
  have at_ : s.val[k.val]? = some s.val[k.val] := List.getElem?_eq_getElem lt
  generalize s.val[k.val] = id at at_
  have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter OutputSectionId) ⟨⟨s,k.val⟩,k⟩ =
      ok (some (k,id),⟨⟨s,k.val+1⟩,k'⟩) := by
    obtain ⟨_,is⟩ := List.getElem?_eq_some_iff.mp at_
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,
      core.slice.iter.IteratorSliceIter.next,lt,u1]
    exact is
  have there := List.getElem?_eq_getElem (valid id (List.mem_of_getElem? at_))
  generalize outsecs.val[number id]'(valid id (List.mem_of_getElem? at_)) = x at there
  have here : At outsecs s k.val x := ⟨id,at_,there⟩
  have keep (w : alloc.vec.Vec Group) (small : w.val.length ≤ k.val + 1) (g : Groups outsecs s (k.val+1) w.val) :
      s = s ∧ k.val + 1 = k.val + 1 ∧ k'.val = k.val + 1 ∧ k.val + 1 ≤ s.val.length ∧ w.val.length ≤ k.val + 1 ∧
        Groups outsecs s (k.val+1) w.val := ⟨rfl,rfl,u3,lt,small,g⟩
  refine pull next (pull (r := bald_layout_merge_types.OutputSectionId.index id) rfl (pull (fetch there) ?_))
  simp only [bind_ok,nt,al,lift]
  by_cases a : x.sh_type = 7#u32
  swap
  · exact ⟨(⟨⟨s,k.val+1⟩,k'⟩,v),by simp [a],lt,keep v (by omega) (known.skip here fun n => a n.1)⟩
  by_cases b : x.flags &&& 2#u64 = 0#u64
  · exact ⟨(⟨⟨s,k.val+1⟩,k'⟩,v),by simp [a,b],lt,keep v (by omega) (known.skip here fun n => n.2.1 b)⟩
  by_cases c : x.size = 0#u64
  · exact ⟨(⟨⟨s,k.val+1⟩,k'⟩,v),by simp [a,b,c],lt,keep v (by omega) (known.skip here fun n => n.2.2 c)⟩
  have note : Note x := ⟨a,b,c⟩
  obtain ⟨w,pushed,wv⟩ := Straight.result (alloc.vec.Vec.push_spec v (k,k,x.align) (by omega))
  have new := known.push here note
  rw [← wv] at new
  have more := keep w (by rw [wv,List.length_append]; simp; omega) new
  simp only [a,b,c,bne_self_eq_false,Bool.false_eq_true,ite_false,get]
  rcases List.eq_nil_or_concat v.val with nil | ⟨init,⟨first,last,align⟩,v'⟩
  · refine ⟨(⟨⟨s,k.val+1⟩,k'⟩,w),?_,lt,more⟩
    have at' (i : Nat) : (alloc.vec.Vec.deref v).val[i]? = none := by rw [deref,nil]; rfl
    simp only [at',pushed,bind_ok]
  · have v' : v.val = init ++ [(first,last,align)] := by simpa using v'
    have vl : (alloc.vec.Vec.len v).val = init.length + 1 := by simp [v']
    obtain ⟨m,m1,m2,m3⟩ := Straight.minusSize (alloc.vec.Vec.len v) 1#usize (by rw [vl]; simp)
    have m2 : core.num.Usize.wrapping_sub (alloc.vec.Vec.len v) 1#usize = m := m2
    have at' : (alloc.vec.Vec.deref v).val[m.val]? = some (first,last,align) := by
      rw [deref,m3,vl,v']; simp
    obtain ⟨run,below⟩ := known.runs (first,last,align) (by rw [v']; simp)
    have below : last.val < k.val := below
    obtain ⟨l',l1,l2,l3⟩ := up last (by omega)
    simp only [m2,at']
    -- With and without overflow checks.
    first
    | refine pull rfl (pull l1 ?_)
    | refine pull rfl ?_
      show ∃ b, ite (Std.Usize.wrapping_add last 1#usize = k) _ _ = _ ∧ _
      rw [l2]
    by_cases e : l' = k
    swap
    · exact ⟨(⟨⟨s,k.val+1⟩,k'⟩,w),by simp only [e,ite_false,pushed,bind_ok],lt,more⟩
    obtain ⟨z,before,_,_⟩ := run.each last.val run.range (Nat.le_refl _)
    obtain ⟨id',o1,o2⟩ := before
    simp only [e,ite_true]
    refine pull (peek o1) (pull (adjoin o2 there anchors starts none_) ?_)
    by_cases ok_ : z.align = x.align ∧ (z.flags ^^^ x.flags) &&& 5#u64 = 0#u64
    swap
    · exact ⟨(⟨⟨s,k.val+1⟩,k'⟩,w),by simp only [ok_,decide_false,Bool.false_eq_true,ite_false,pushed,bind_ok],lt,more⟩
    have edit : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Group) v m = ok ((first,last,align),v.set m) := by
      obtain ⟨lt',is⟩ := List.getElem?_eq_some_iff.mp (deref v ▸ at')
      obtain ⟨⟨_,_⟩,run',rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v m lt')
      rw [alloc.vec.Vec.index_mut_slice_index]
      refine run'.trans ?_
      rw [is]
    have set_ : (v.set m (first,k,align)).val = init ++ [(first,k,align)] := by
      have : m.val = init.length := by rw [m3,vl]; simp
      simp [v',this]
    simp only [ok_,and_self,decide_true,ite_true]
    refine pull edit ⟨(⟨⟨s,k.val+1⟩,k'⟩,v.set m (first,k,align)),rfl,lt,keep _ (by simp; omega) ?_⟩
    rw [set_]
    rw [v'] at known
    exact known.join (by rw [← e,l3]) ⟨id',o1,o2⟩ here note ok_.1 ok_.2

#print axioms grouped
end NoteGroups
