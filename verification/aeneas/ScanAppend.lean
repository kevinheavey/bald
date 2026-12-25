import ServeStep
import LoopRounds

/-! The rows that `append` goes through. Without a prepared list these are all rows of the member. With one, they are the
rows on the list, in its order. The loop over them also prefetches a name of a later row, which changes nothing. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
set_option linter.unusedSimpArgs false
namespace ScanAppend
open DrainRun AppendRows ServeStep
open SeedNeeds (Table Entry)
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem sum (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) : ∃ c, a + b = ok c ∧ c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  cases r : a + b with
  | ret c => rw [r] at this; exact ⟨c,rfl,this.2.1⟩
  | vis e k => rw [r] at this; exfalso; simp at this; scalar_tac
  | div => rw [r] at this; exact this.elim

/-- A range gives its numbers. -/
theorem range_gives (b : Std.Usize) : ∀ (n : Nat) (a : Std.Usize), a.val + n = b.val →
    ∃ l, Gives range ⟨a,b⟩ l ∧ l.map (·.val) = List.range' a.val n := by
  intro n
  induction n with
  | zero => intro a h; exact ⟨[],.none (LoopRounds.noNumber a b (by omega)),rfl⟩
  | succ n ih =>
    intro a h
    obtain ⟨m,hm,next⟩ := LoopRounds.number a b (by omega)
    obtain ⟨l,gives,vals⟩ := ih m (by omega)
    exact ⟨a :: l,.some next gives,by rw [List.map_cons,vals,hm]; rfl⟩

/-- A prefetch only returns, and the list is not so long that a number eight past its end overflows. No Rust slice is. -/
structure Fits (t : Table) (refs : Slice Std.U32) : Prop where
  fetch : ∀ e : Name, bald_resolve_lazy_table.EntryRef.prefetch { e with marker := () } t = ok ()
  short : refs.val.length + 8 ≤ Usize.max

section
variable {R : Type} (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))

abbrev counted := core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Std.U32)
abbrev step := bald_resolve_extract_walks.append.closure_3.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared10U32Usize (R := R) false names
abbrev mapped := core.iter.traits.iterator.IteratorMap counted (step names)

private theorem called {t : Table} {refs : Slice Std.U32} (fits : Fits t refs) (resolved : Slice (Option Name)) (c : Std.Usize) (row : Std.U32)
    (small : c.val < refs.val.length) :
    bald_resolve_extract_walks.append.closure_3.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared10U32Usize.call_mut false names (refs,resolved,t) (c,row) = ok (UScalar.cast .Usize row,(refs,resolved,t)) := by
  have short := fits.short
  obtain ⟨a,add,_⟩ := sum c 8#usize (by have : (8#usize : Std.Usize).val = 8 := rfl; omega)
  unfold bald_resolve_extract_walks.append.closure_3.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared10U32Usize.call_mut
  simp only [uncurry]
  simp only [add,core.slice.Slice.get,core.slice.index.Usize.get,bind_ok,lift]
  split
  · rw [bind_ok]; rfl
  · split
    · rw [bind_ok]; rfl
    · split
      · rw [bind_ok]; rfl
      · rw [fits.fetch,bind_ok]; rfl

theorem listed_gives {t : Table} {refs : Slice Std.U32} (fits : Fits t refs) (resolved : Slice (Option Name)) :
    ∀ (n k : Nat) (c : Std.Usize), k + n = refs.val.length → c.val = k →
      ∃ l, Gives (mapped names) ⟨⟨⟨refs,k⟩,c⟩,(refs,resolved,t)⟩ l ∧ l.map (·.val) = (refs.val.drop k).map (·.val) := by
  intro n
  induction n with
  | zero =>
    intro k c len at_
    have rest : refs.val.drop k = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨[],.none (i' := ⟨⟨⟨refs,k⟩,c⟩,(refs,resolved,t)⟩) ?_,by rw [rest]; rfl⟩
    have next : counted.next ⟨⟨refs,k⟩,c⟩ = ok (none,⟨⟨refs,k⟩,c⟩) := by
      change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      simp only [LoopRounds.noItem refs k rest,bind_ok]
      rfl
    change core.iter.adapters.map.Map.next counted _ _ = _
    unfold core.iter.adapters.map.Map.next
    rw [next,bind_ok]
    rfl
  | succ n ih =>
    intro k c len at_
    have inside : k < refs.val.length := by omega
    have rest := List.drop_eq_getElem_cons inside
    have short := fits.short
    obtain ⟨c',add,val⟩ := sum c 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
    have val : c'.val = c.val + 1 := val
    obtain ⟨l,gives,vals⟩ := ih (k+1) c' (by omega) (by omega)
    refine ⟨_ :: l,.some (r := UScalar.cast .Usize refs.val[k]) (i' := ⟨⟨⟨refs,k+1⟩,c'⟩,(refs,resolved,t)⟩) ?_ gives,?_⟩
    · have next : counted.next ⟨⟨refs,k⟩,c⟩ = ok (some (c,refs.val[k]),⟨⟨refs,k+1⟩,c'⟩) := by
        change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
        unfold core.iter.adapters.enumerate.IteratorEnumerate.next
        simp only [(LoopRounds.item refs k _ _ rest).1,bind_ok,uncurry,add]
      change core.iter.adapters.map.Map.next counted _ _ = _
      unfold core.iter.adapters.map.Map.next
      rw [next,bind_ok]
      dsimp only [uncurry]
      rw [called names fits resolved c _ (by omega)]
      exact bind_ok _ _
    · rw [rest,List.map_cons,List.map_cons,vals,U32.cast_Usize_val_eq]
end

/-- The rows of a member that `append` goes through. -/
def rowsOf (s : Member) : Option (Slice Std.U32) → List Nat
  | none => List.range (min s.1.val.length s.2.2.val.length)
  | some refs => refs.val.map (·.val)

theorem append_exact {R : Type} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {t : Table} {c : Claimed (σ := σ)} {s : Member}
    {rename : R} {why : Bool} {i : Std.Usize} {flags : Slice Bool} {queue : alloc.vec.Vec Entry} {causes : Causes} {refs : Option (Slice Std.U32)} {y}
    (fits : ∀ r, refs = some r → Fits t r)
    (run : bald_resolve_extract_walks.append false names none refs t c s (rename,why) i flags (queue,causes) = ok y) :
    ∃ (I : Type) (rows : core.iter.traits.iterator.Iterator I Std.Usize) (it : I) (l : List Std.Usize), Gives rows it l ∧ l.map (·.val) = rowsOf s refs ∧
      bald_resolve_extract_symbols.append_rows false names rows t c s it rename why i flags queue causes = ok y := by
  cases refs with
  | none =>
    obtain ⟨n,hn,run⟩ := append_all names run
    obtain ⟨l,gives,vals⟩ := range_gives n n.val 0#usize (by simp)
    refine ⟨_,_,_,l,gives,?_,run⟩
    have len : n.val = min s.1.val.length s.2.2.val.length := by
      rw [hn]; simp only [core.cmp.impls.OrdUsize.min]; split <;> simp_all; omega
    rw [vals,len]
    exact List.range_eq_range'.symm
  | some refs =>
    have fits := fits refs rfl
    obtain ⟨a,b,d⟩ := s
    obtain ⟨l,gives,vals⟩ := listed_gives names fits d refs.val.length 0 0#usize (by simp) rfl
    refine ⟨_,mapped names,⟨⟨⟨refs,0⟩,0#usize⟩,(refs,d,t)⟩,l,gives,by rw [vals]; rfl,?_⟩
    delta bald_resolve_extract_walks.append at run
    generalize bald_resolve_extract_symbols.append_rows (σ := σ) false names (mapped names) t c = g at run ⊢
    replace run := bound run
    obtain ⟨o,h1,run⟩ := run
    cases ok_inj (show ok none = ok o from h1)
    replace run := bound run
    obtain ⟨o,h2,run⟩ := run
    cases ok_inj (show ok none = ok o from h2)
    replace run := bound run
    obtain ⟨o,h3,run⟩ := run
    have h3 : ok (some refs) = ok o := by
      rw [← h3]
      simp [core.option.Option.filter,bald_resolve_extract_walks.append.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared11Shared10SliceU32Bool.call_once]
    cases ok_inj h3
    dsimp only at run
    replace run := bound run
    obtain ⟨i1,h4,run⟩ := run
    cases ok_inj (show ok (⟨refs,0⟩ : core.slice.iter.Iter Std.U32) = ok i1 from h4)
    replace run := bound run
    obtain ⟨i2,h5,run⟩ := run
    cases ok_inj (show ok (⟨⟨refs,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U32)) = ok i2 from h5)
    replace run := bound run
    obtain ⟨i3,h6,run⟩ := run
    cases ok_inj (show ok ⟨⟨⟨refs,0⟩,0#usize⟩,(refs,d,t)⟩ = ok i3 from h6)
    exact run
#print axioms append_exact
end ScanAppend
