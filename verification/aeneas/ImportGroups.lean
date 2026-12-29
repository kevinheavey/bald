import ImportSizes
import MutWalk
import PeBytes
import Comparisons

/-! How Bald sorts imports into libraries. Each import goes to one library, whose name is that of the import in some spelling. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_import
open std.collections.hash.map (HashMap Entry)
open PartialLoop (bound returns next_element pushed got_mut)
open ParseRun (same)
open ImportSizes
namespace ImportGroups
set_option linter.unusedSimpArgs false

/-- A letter in lower case. Other bytes stay. -/
def lower (l : List Std.U8) : List Nat := l.map fun c => if 65 ≤ c.val ∧ c.val ≤ 90 then c.val+32 else c.val

/-- The imports of each library have its name. -/
def Named (gs : List Library) : Prop := ∀ g ∈ gs, ∀ n ∈ g.2.val, lower n.dll.bytes.val = lower g.1.val

/-- No library comes without imports, as the loader would need it for nothing. -/
def Full (gs : List Library) : Prop := ∀ g ∈ gs, g.2.val ≠ []

private theorem key_eq (a b : DllKey) : DllKey.Insts.CoreCmpEq.partialEqInst.eq a b =
    ok (decide (lower (Slice.val (α := Std.U8) a) = lower (Slice.val (α := Std.U8) b))) := by
  change DllKey.Insts.CoreCmpPartialEqDllKey.eq a b = _
  unfold DllKey.Insts.CoreCmpPartialEqDllKey.eq
  simp only [bstr.bstr.BStr.Insts.CoreOpsDerefDerefSliceU8.deref,bind_ok]
  rfl

private theorem place_ok (q : DllKey) : ∀ (l : List (DllKey × Std.Usize)) {o}, std.collections.hash.map.place DllKey.Insts.CoreCmpEq q l = ok o →
    ∀ n, o = some n → ∃ e, l[n]? = some e ∧ lower (Slice.val (α := Std.U8) q) = lower (Slice.val (α := Std.U8) e.1) := by
  intro l
  induction l with
  | nil => intro o ran n is; cases same ran; cases is
  | cons e l ih =>
    intro o ran n is
    obtain ⟨k,v⟩ := e
    unfold std.collections.hash.map.place at ran
    obtain ⟨b,eq,ran⟩ := bound ran
    cases same ((key_eq q k).symm.trans eq)
    by_cases h : lower (Slice.val (α := Std.U8) q) = lower (Slice.val (α := Std.U8) k)
    · simp only [h,decide_true,ite_true] at ran
      cases same ran
      cases is
      exact ⟨(k,v),rfl,h⟩
    · simp only [h,decide_false,Bool.false_eq_true,ite_false] at ran
      obtain ⟨m,found,ran⟩ := bound ran
      cases same ran
      cases m with
      | none => cases is
      | some m =>
        cases is
        obtain ⟨e,at_,eq⟩ := ih found m rfl
        exact ⟨e,by simpa using at_,eq⟩

/-- The numbers that the index has are those of libraries with the name. -/
def Points (m : HashMap DllKey Std.Usize) (gs : List Library) : Prop :=
  ∀ e ∈ m.entries, ∃ g, gs[e.2.val]? = some g ∧ lower g.1.val = lower (Slice.val (α := Std.U8) e.1)

private theorem flat_set {gs : List Library} {i : Nat} {g : Library} {v : alloc.vec.Vec Needed} {n : Needed} (at_ : gs[i]? = some g)
    (put : v.val = g.2.val ++ [n]) : ((gs.set i (g.1,v)).flatMap fun g => g.2.val).Perm ((gs.flatMap fun g => g.2.val) ++ [n]) := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  have one : gs = gs.take i ++ g :: gs.drop (i+1) := by rw [← is,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  rw [List.set_eq_take_append_cons_drop,ite_eq_left lt]
  conv => rhs; rw [one]
  simp only [List.flatMap_append,List.flatMap_cons,put,List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
  exact List.perm_append_comm

theorem join_ok {gs gs' : alloc.vec.Vec Library} {i : Std.Usize} {n : Needed} (ran : join gs i n = ok gs') (named : Named gs.val)
    (belongs : i = gs.len ∨ ∃ g : Library, gs.val[i.val]? = some g ∧ lower n.dll.bytes.val = lower g.1.val) :
    Named gs'.val ∧ (gs'.val.flatMap fun g => g.2.val).Perm ((gs.val.flatMap fun g => g.2.val) ++ [n]) ∧
      (∀ (j : Nat) (g : Library), gs.val[j]? = some g → ∃ g' : Library, gs'.val[j]? = some g' ∧ g'.1 = g.1) ∧
      (∃ g' : Library, gs'.val[i.val]? = some g' ∧ lower g'.1.val = lower n.dll.bytes.val) ∧ (Full gs.val → Full gs'.val) := by
  unfold join at ran
  obtain ⟨⟨gs1,n1⟩,made,ran⟩ := bound ran
  -- The library is there, perhaps without imports.
  have there : n1 = n ∧ Named gs1.val ∧ (gs1.val.flatMap fun g => g.2.val) = (gs.val.flatMap fun g => g.2.val) ∧
      (∀ (j : Nat) (g : Library), gs.val[j]? = some g → gs1.val[j]? = some g) ∧ (∀ j, i.val ≠ j → gs1.val[j]? = gs.val[j]?) ∧
      ∃ g : Library, gs1.val[i.val]? = some g ∧ lower n.dll.bytes.val = lower g.1.val := by
    split at made
    · rename_i last
      obtain ⟨_,e,made⟩ := bound made
      cases same e
      obtain ⟨_,e,made⟩ := bound made
      cases same e
      obtain ⟨gs2,push,made⟩ := bound made
      cases same made
      have push := pushed _ push
      have at_ : i.val = gs.val.length := by rw [last]; simp
      refine ⟨rfl,fun g mem => ?_,by rw [push]; simp [alloc.vec.Vec.new],fun j g h => ?_,fun j ne => ?_,?_⟩
      · rw [push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact named g mem
        · rw [List.mem_singleton.mp mem]
          intro m mm
          simp [alloc.vec.Vec.new] at mm
      · rw [push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
        exact h
      · rw [push,List.getElem?_append]
        split
        · rfl
        · rw [List.getElem?_eq_none (l := gs.val) (by omega),List.getElem?_eq_none (by simp; omega)]
      · refine ⟨_,by rw [push,at_]; simp; rfl,?_⟩
        simp only [PeBytes.viewed]
    · rename_i no
      cases same made
      exact ⟨rfl,named,rfl,fun _ _ h => h,fun _ _ => rfl,belongs.resolve_left no⟩
  obtain ⟨sn,named1,flat,keep,others,g,at_,called⟩ := there
  rw [sn] at ran
  obtain ⟨⟨⟨b,v⟩,put⟩,took,ran⟩ := bound ran
  obtain ⟨is,puts⟩ := got_mut _ took
  have eq := Option.some.inj (at_.symm.trans is)
  rw [eq] at at_ called
  obtain ⟨v',push,ran⟩ := bound ran
  have push := pushed _ push
  have made : gs'.val = gs1.val.set i.val (b,v') := by rw [← same ran]; exact puts _
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨fun h mem => ?_,?_,fun j h at' => ?_,?_,fun full h mem => ?_⟩
  · rw [made] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · exact named1 h mem
    · intro m mm
      dsimp only at mm ⊢
      rw [push] at mm
      rcases List.mem_append.mp mm with mm | mm
      · exact named1 _ (List.mem_of_getElem? at_) m mm
      · rw [List.mem_singleton.mp mm]; exact called
  · rw [made,← flat]
    exact flat_set at_ push
  · have at' := keep j h at'
    rw [made,List.getElem?_set]
    by_cases eq : i.val = j
    · subst eq
      exact ⟨(b,v'),by simp [lt],by rw [← Option.some.inj (at_.symm.trans at')]⟩
    · exact ⟨h,by simp [eq,at'],rfl⟩
  · exact ⟨(b,v'),by rw [made]; simp [lt],called.symm⟩
  · obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp mem
    rw [made,List.getElem?_set] at here
    split at here
    · simp only [lt,ite_true,Option.some.injEq] at here
      rw [← here]
      dsimp only
      rw [push]
      simp
    · rename_i ne
      rw [others j ne] at here
      exact full h (List.mem_of_getElem? here)

private theorem viewed {s : Slice Std.U8} {b} (ran : bstr.ext_slice.ByteSlice.as_bstr.default SliceU8.Insts.BstrExt_sliceByteSlice s = ok b) : b = s := (same ran).symm

/-- The number that the index gives, and the index with it. -/
private theorem entry_ok {m : HashMap DllKey Std.Usize} {gs : List Library} {q : DllKey} {next : Std.Usize} {e back i put}
    (found : HashMap.entry DllKey.Insts.CoreCmpEq m q = ok (e,back)) (took : Entry.or_insert e next = ok (i,put)) (points : Points m gs) :
    (i = next ∧ (back (put i)).entries = (q,next) :: m.entries) ∨
      (∃ g : Library, gs[i.val]? = some g ∧ lower (Slice.val (α := Std.U8) q) = lower g.1.val) ∧ (back (put i)).entries = m.entries := by
  unfold HashMap.entry at found
  obtain ⟨n,at_,found⟩ := bound found
  cases same found
  cases n with
  | none =>
    cases same took
    exact .inl ⟨rfl,rfl⟩
  | some n =>
    obtain ⟨e,there,eq⟩ := place_ok q _ at_ n rfl
    unfold Entry.or_insert at took
    simp only [there] at took
    cases same took
    obtain ⟨g,here,called⟩ := points e (List.mem_of_getElem? there)
    refine .inr ⟨⟨g,here,eq.trans called.symm⟩,?_⟩
    simp only [Entry.entries]
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp there
    rw [← is]
    exact List.set_getElem_self lt

theorem joined_ok {needed : Slice Needed} {gs} (ran : group_loop0 ⟨needed,0⟩ ⟨[]⟩ (alloc.vec.Vec.new Library) = ok gs) :
    Named gs.val ∧ Full gs.val ∧ (gs.val.flatMap fun g => g.2.val).Perm needed.val := by
  unfold group_loop0 at ran
  refine returns (fun s => s.1.slice = needed ∧ s.1.i ≤ needed.val.length ∧ Points s.2.1 s.2.2.val ∧ Named s.2.2.val ∧ Full s.2.2.val ∧
      (s.2.2.val.flatMap fun g => g.2.val).Perm (needed.val.take s.1.i))
    (fun gs => Named gs.val ∧ Full gs.val ∧ (gs.val.flatMap fun g => g.2.val).Perm needed.val) ?_ ?_ ran
  case refine_2 => exact ⟨rfl,by simp,by simp [Points],by simp [Named,alloc.vec.Vec.new],by simp [Full,alloc.vec.Vec.new],by simp [alloc.vec.Vec.new]⟩
  rintro ⟨it,m,gs⟩ r ⟨whole,within,points,named,full,flat⟩ ran
  dsimp only at whole within points named full flat
  unfold group_loop0.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  obtain ⟨same_,stop,go⟩ := next_element _ took
  cases o with
  | none =>
    cases same ran
    have := (stop rfl).1
    rw [whole] at this
    rw [List.take_of_length_le this] at flat
    exact ⟨named,full,flat⟩
  | some n =>
    obtain ⟨here,more⟩ := go n rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    obtain ⟨b,e,ran⟩ := bound ran
    have b_ := viewed e
    obtain ⟨⟨e,back⟩,found,ran⟩ := bound ran
    obtain ⟨⟨i,put⟩,placed,ran⟩ := bound ran
    obtain ⟨gs',joined,ran⟩ := bound ran
    cases same ran
    have text : Slice.val (α := Std.U8) b = n.dll.bytes.val := by rw [b_]; exact PeBytes.viewed _
    have which := entry_ok found placed points
    obtain ⟨named',flat',keep,⟨g',at_,called⟩,full'⟩ := join_ok joined named (which.imp (fun h => h.1) fun ⟨⟨g,here,eq⟩,_⟩ => ⟨g,here,by rw [← text]; exact eq⟩)
    refine ⟨same_.trans whole,by dsimp only; rw [more]; exact lt,?_,named',full' full,?_⟩
    · intro e' mem
      have old : ∀ e' ∈ m.entries, ∃ g : Library, gs'.val[e'.2.val]? = some g ∧ lower g.1.val = lower (Slice.val (α := Std.U8) e'.1) := by
        intro e' mem
        obtain ⟨g,here,eq⟩ := points e' mem
        obtain ⟨h,here',eq'⟩ := keep _ g here
        exact ⟨h,here',by rw [eq',eq]⟩
      dsimp only at mem
      rcases which with ⟨new,entries⟩ | ⟨_,entries⟩
      · rw [entries] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨g',by rw [← new]; exact at_,by rw [called,← text]⟩
        · exact old e' mem
      · rw [entries] at mem
        exact old e' mem
    · dsimp only
      rw [more,List.take_succ_eq_append_getElem lt,is]
      exact flat'.trans (flat.append_right _)

private theorem texts : ∀ x y : List Std.U8, Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp.go core.cmp.PartialOrdU8 x y =
    ok (some (SpelledOrder.order x y))
  | [],[] => rfl
  | [],_ :: _ => rfl
  | _ :: _,[] => rfl
  | a :: x,b :: y => by
    have one : core.cmp.impls.PartialOrdU8.partial_cmp a b = some (compare a.val b.val) := rfl
    simp only [Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp.go,one,bind_ok,SpelledOrder.order]
    by_cases eq : a = b
    · subst eq
      simp only [Nat.compare_eq_eq.mpr rfl,ite_true]
      exact texts x y
    · have ne : a.val ≠ b.val := fun h => eq (by scalar_tac)
      simp [Nat.compare_eq_eq,ne,eq]

private theorem symbols : Comparisons.Follows (fun a b : Needed => do
    let (o,_) ← group.closure.Insts.CoreOpsFunctionFnMutPairShared3Shared1NeededShared4Shared2NeededOrdering.call_mut () (a,b)
    ok o) fun n => PeParts.spelled n.symbol.bytes.val := by
  intro a b
  refine ⟨SpelledOrder.order a.symbol.bytes.val b.symbol.bytes.val,?_,Comparisons.spelled_follows _ _⟩
  unfold group.closure.Insts.CoreOpsFunctionFnMutPairShared3Shared1NeededShared4Shared2NeededOrdering.call_mut
    bstr.bstring.BString.Insts.CoreCmpOrd.cmp bstr.bstring.BString.Insts.CoreCmpPartialOrdBString.partial_cmp
    Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp
  simp only [bstr.bstring.BString.as_bytes,bind_ok,bind_tc_ok,PeBytes.viewed,texts,core.option.Option.unwrap]
  simp [ofOption]

/-- A library with its imports in another order. -/
def Turned (g h : Library) : Prop := h.1 = g.1 ∧ h.2.val.Perm g.2.val

private theorem turned_ok {l l' : List Library} (h : List.Forall₂ Turned l l') : Named l →
    Named l' ∧ (l'.flatMap fun g => g.2.val).Perm (l.flatMap fun g => g.2.val) ∧ (Full l → Full l') := by
  induction h with
  | nil => exact fun h => ⟨h,.nil,id⟩
  | cons one _ ih =>
    intro named
    obtain ⟨rest,flat,filled⟩ := ih fun g mem => named g (List.mem_cons_of_mem _ mem)
    refine ⟨fun g mem n mn => ?_,?_,fun full g mem => ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · rw [one.1]; exact named _ (by simp) n (one.2.mem_iff.mp mn)
      · exact rest g mem n mn
    · simp only [List.flatMap_cons]
      exact one.2.append flat
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact fun none_ => full _ (by simp) (List.nil_perm.mp (none_ ▸ one.2))
      · exact filled (fun g mem => full g (List.mem_cons_of_mem _ mem)) g mem

private theorem sorts_ok {gs : Slice Library} {im back} (ran : group_loop1 ⟨gs,0⟩ (fun im => im) = ok (im,back)) :
    List.Forall₂ Turned gs.val (back im).slice.val := by
  unfold group_loop1 at ran
  refine returns (fun s => ∃ done, MutWalk.Walk gs s.1 s.2 done ∧ List.Forall₂ Turned (gs.val.take done.length) done)
    (fun r => List.Forall₂ Turned gs.val (r.2 r.1).slice.val) ?_ ⟨[],MutWalk.starts gs,by simp⟩ ran
  rintro ⟨it,back⟩ r ⟨done_,walk,so_far⟩ ran
  dsimp only at walk so_far
  unfold group_loop1.body at ran
  obtain ⟨⟨o,it',put⟩,took,ran⟩ := bound ran
  rcases MutWalk.next_ok walk took with ⟨rfl,over,all⟩ | ⟨g,rfl,here,next⟩
  · cases same ran
    dsimp only
    rw [all,List.drop_of_length_le over,List.append_nil]
    rwa [List.take_of_length_le over] at so_far
  · obtain ⟨⟨s,put_⟩,e,ran⟩ := bound ran
    cases same e
    obtain ⟨s1,sorted,ran⟩ := bound ran
    cases same ran
    refine ⟨_,next _,?_⟩
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem lt,is]
    exact List.rel_append so_far (.cons ⟨rfl,symbols.arranged sorted⟩ .nil)

/-- **Every import goes to one library, with its name.** -/
theorem group_ok {needed : Slice Needed} {gnu gs} (ran : group needed gnu = ok gs) :
    Named gs.val ∧ Full gs.val ∧ (gs.val.flatMap fun g => g.2.val).Perm needed.val := by
  unfold group at ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨gs1,looped,ran⟩ := bound ran
  obtain ⟨named,full,flat⟩ := joined_ok looped
  cases gnu with
  | true => cases same ran; exact ⟨named,full,flat⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    obtain ⟨⟨it,put⟩,e,ran⟩ := bound ran
    cases same e
    obtain ⟨⟨im,back⟩,sorted,ran⟩ := bound ran
    cases same ran
    have turned := sorts_ok sorted
    change Named (back im).slice.val ∧ Full (back im).slice.val ∧ ((back im).slice.val.flatMap fun g => g.2.val).Perm needed.val
    obtain ⟨one,two,three⟩ := turned_ok turned named
    exact ⟨one,three full,two.trans flat⟩

#print axioms join_ok
#print axioms joined_ok
#print axioms group_ok
end ImportGroups
