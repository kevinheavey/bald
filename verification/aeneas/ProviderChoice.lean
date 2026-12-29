import ProviderLists
import IteratorStream

/-! Archive extraction order. The provider chosen for a symbol is the first member in archive order that defines it and
is not selected yet, whatever was selected or released before. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_archive_providers
namespace ProviderLists
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Whether member `m` defines an ID. -/
def defines (xs : List (List Std.Usize)) (m id : Nat) : Bool := (xs[m]?).elim false (fun x => (x.map (·.val)).contains id)

private theorem find_ones (k id : Nat) (x : List Std.Usize) (p : Nat → Bool) :
    (row (ones k x) id).find? p = if p k && (x.map (·.val)).contains id then some k else none := by
  induction x with
  | nil => simp [ones,row]
  | cons a x ih =>
    have shape : row (ones k (a :: x)) id = (if a.val = id then [k] else []) ++ row (ones k x) id := by
      by_cases e : a.val = id <;> simp [ones,row,e]
    rw [shape,List.find?_append,ih]
    by_cases e : a.val = id <;> by_cases q : p k <;> simp [e,q,Ne.symm]
    all_goals (intro h; exact absurd h.symm e)

private theorem find_claims (id : Nat) (p : Nat → Bool) : ∀ (xs : List (List Std.Usize)) (k : Nat),
    (row (claims k xs) id).find? p = (List.range' k xs.length).find? (fun m => p m && defines xs (m - k) id)
  | [],_ => rfl
  | x :: xs,k => by
    rw [claims,row_append,List.find?_append,find_ones,find_claims id p xs (k + 1),List.length_cons,List.range'_succ,List.find?_cons]
    have here : defines (x :: xs) (k - k) id = (x.map (·.val)).contains id := by simp [defines]
    have later : (List.range' (k + 1) xs.length).find? (fun m => p m && defines xs (m - (k + 1)) id) =
        (List.range' (k + 1) xs.length).find? (fun m => p m && defines (x :: xs) (m - k) id) := by
      refine List.find?_congr fun m hm => ?_
      have := (List.mem_range'_1.mp hm).1
      obtain ⟨d,e⟩ : ∃ d, m = k + 1 + d := ⟨m - (k + 1),by omega⟩
      have a : m - (k + 1) = d := by omega
      have b : m - k = d + 1 := by omega
      simp [defines,a,b]
    rw [here,later]
    cases p k && (x.map (·.val)).contains id <;> simp

theorem claims_small (xs : List (List Std.Usize)) (k : Nat) : ∀ c ∈ claims k xs, c.2 < k + xs.length := by
  induction xs generalizing k with
  | nil => simp [claims]
  | cons x xs ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨i,_,e⟩ := List.mem_map.mp hc
      rw [← e]; simp
    · have := ih (k + 1) c hc; simp only [List.length_cons]; omega

private theorem row_member {l : List Claim} {id m : Nat} (h : m ∈ row l id) : (id,m) ∈ l := by
  obtain ⟨c,hc,e⟩ := List.mem_map.mp h
  obtain ⟨hc,i⟩ := List.mem_filter.mp hc
  have : c = (id,m) := by ext <;> simp_all
  rw [← this]; exact hc

/-- Whether a member can still be selected. -/
def open_ (v : alloc.vec.Vec Bool) (m : Nat) : Bool := !(v.val[m]?).getD true

/-- The first member in archive order that is not selected and defines the ID. -/
def firstOpen (xs : List (List Std.Usize)) (v : alloc.vec.Vec Bool) (id : Nat) : Option Nat :=
  (List.range xs.length).find? fun m => open_ v m && defines xs m id

private theorem firstOpen_row (xs : List (List Std.Usize)) (v : alloc.vec.Vec Bool) (id : Nat) :
    (row (claims 0 xs) id).find? (open_ v) = firstOpen xs v id := by
  rw [find_claims]; simp [firstOpen,List.range_eq_range']

theorem flag (v : alloc.vec.Vec Bool) (i : Std.Usize) (h : i.val < v.val.length) :
    ∃ b, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i = ok b ∧ (!b) = open_ v i.val := by
  obtain ⟨b,run,e⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v i h)
  exact ⟨b,run,by rw [e]; simp [open_,h]⟩

private theorem copied (s : Slice Std.Usize) (k : Nat) :
    IteratorStream.Reads (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Std.Usize) core.marker.CopyUsize).next
      ⟨⟨s,k⟩⟩ (s.val.drop k) := by
  by_cases h : k < s.val.length
  · rw [List.drop_eq_getElem_cons h]
    refine .cons (j := ⟨⟨s,k + 1⟩⟩) ?_ (copied s (k + 1))
    simp [core.iter.traits.iterator.IteratorCopied,core.iter.adapters.copied.IteratorCopied.next,core.slice.iter.IteratorSliceIter.next,h]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil (j := ⟨⟨s,k⟩⟩) (by
      simp [core.iter.traits.iterator.IteratorCopied,core.iter.adapters.copied.IteratorCopied.next,core.slice.iter.IteratorSliceIter.next,h])
termination_by s.val.length - k

/-- The symbol's provider is its first open member, for either form of the index and any selection. -/
theorem choose_exact (o : IdMemberOrder) (xs : List (List Std.Usize)) (n : Nat) (id : Std.Usize)
    (g : Groups o.providers (claims 0 xs) n) (size : o.selected.val.length = xs.length) (room : (claims 0 xs).length ≤ Usize.max) :
    ∃ r, IdMemberOrder.first_unselected_provider o id = ok r ∧ r.map (·.val) = firstOpen xs o.selected id.val := by
  have fits : xs.length ≤ Usize.max := by rw [← size]; exact o.selected.property
  have small : ∀ c ∈ claims 0 xs, c.2 < xs.length := by intro c hc; have := claims_small xs 0 c hc; omega
  rw [← firstOpen_row]
  have outside (inside : ∀ c ∈ claims 0 xs, c.1 < n) (h : ¬ id.val < n) : row (claims 0 xs) id.val = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun m hm => h ?_
    exact inside _ (row_member hm)
  unfold IdMemberOrder.first_unselected_provider
  cases hp : o.providers with
  | Single v =>
    rw [hp] at g
    obtain ⟨u,r⟩ := g
    have sized := r.size
    by_cases h : id.val < n
    · obtain ⟨x,read,ex⟩ := r.read id h
      have at_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) (alloc.vec.Vec.deref v) id = ok (some x) := by
        have lt : id.val < v.slice.val.length := by omega
        have e : v.slice.val[id.val] = x := by
          obtain ⟨y,run,ey⟩ := Straight.result (Slice.index_usize_spec v.slice id lt)
          have same : x = y := by simpa [read] using run
          rw [← ey,same]
        simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,alloc.vec.Vec.deref,alloc.vec.Vec.val,lt,e]
      simp only [at_,core.option.Try.branch,bind_ok,bind_tc_ok]
      have vac := vacant (claims 0 xs) (fun c hc => by have := small c hc; omega) id.val
      by_cases free : row (claims 0 xs) id.val = []
      · have is : x = core.num.Usize.MAX := (UScalar.eq_equiv _ _).mpr (by rw [ex,vac.mpr free]; simp [core.num.Usize.MAX])
        refine ⟨none,?_,by rw [free]; rfl⟩
        simp [is,core.bool.Bool.then_some]
      · have is : (x != core.num.Usize.MAX) = true := by
          refine bne_iff_ne.mpr fun e => free (vac.mp ?_)
          rw [← ex,e]; simp [core.num.Usize.MAX]
        obtain ⟨m,hm⟩ : ∃ m, row (claims 0 xs) id.val = [m] := by
          have := u.2 id.val
          match hr : row (claims 0 xs) id.val with
          | [] => exact absurd hr free
          | [m] => exact ⟨m,rfl⟩
          | _ :: _ :: _ => rw [hr] at this; simp at this
        have xm : x.val = m := by rw [ex]; unfold sole; rw [hm]; rfl
        have lt := small _ (row_member (show m ∈ row (claims 0 xs) id.val by rw [hm]; simp))
        obtain ⟨b,look,eb⟩ := flag o.selected x (by rw [xm,size]; exact lt)
        rw [xm] at eb
        rw [hm]
        simp only [is,ite_true,look,bind_ok,bind_tc_ok]
        cases b <;> simp_all [core.bool.Bool.then_some]
    · have at_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) (alloc.vec.Vec.deref v) id = ok none := by
        have ge : v.slice.val.length ≤ id.val := by omega
        simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,alloc.vec.Vec.deref,alloc.vec.Vec.val,ge]
      refine ⟨none,?_,by rw [outside u.1 h]; rfl⟩
      simp only [at_,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
  | Multiple t =>
    rw [hp] at g
    obtain ⟨inside,s⟩ := g
    unfold bald_ragged_table.RaggedTable.get
    by_cases h : id.val < n
    · have e := congrArg (·[id.val]?) s
      simp only [List.getElem?_map,table_get _ h] at e
      obtain ⟨x,hx,ex⟩ := Option.map_eq_some_iff.mp e
      have len : x.length ≤ Usize.max := by
        have := congrArg List.length ex
        rw [List.length_map] at this
        have := row_le (claims 0 xs) id.val; omega
      obtain ⟨j,run⟩ := IteratorStream.findOn (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Std.Usize) core.marker.CopyUsize)
        IdMemberOrder.first_unselected_provider.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool o (fun m => open_ o.selected m.val)
        (copied (Slice.from x len) 0) (by
          intro m hm
          rw [List.drop_zero,Slice.from_val] at hm
          have mem : m.val ∈ row (claims 0 xs) id.val := by rw [← ex]; exact List.mem_map.mpr ⟨m,hm,rfl⟩
          have lt := small _ (row_member mem)
          obtain ⟨b,look,eb⟩ := flag o.selected m (by rw [size]; exact lt)
          show IdMemberOrder.first_unselected_provider.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut o m = _
          unfold IdMemberOrder.first_unselected_provider.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut
          simp only [look,bind_ok,bind_tc_ok,← eb]
          cases b <;> rfl)
      rw [List.drop_zero,Slice.from_val] at run
      refine ⟨x.find? fun m => open_ o.selected m.val,?_,?_⟩
      · simp only [hx,Option.map_some,len,_root_.dite_true,core.option.Try.branch,core.slice.Slice.iter,
          core.iter.traits.iterator.Iterator.copied.default,run,uncurry,bind_ok,bind_tc_ok]
      · rw [← ex,List.find?_map]; rfl
    · have none_ : t[id.val]? = none := by
        have := congrArg List.length s
        rw [List.length_map,table_length] at this
        exact List.getElem?_eq_none (by omega)
      refine ⟨none,?_,by rw [outside inside h]; rfl⟩
      simp only [none_,Option.map_none,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]

private theorem forward (v : alloc.vec.Vec Bool) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i = ok (v.val[i.val],v.set i) := by
  obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [alloc.vec.Vec.index_mut_slice_index]
  exact run

/-- Selecting a member closes it alone, and reports whether it was open. -/
theorem select_exact (o : IdMemberOrder) (i : Std.Usize) (h : i.val < o.selected.val.length) :
    ∃ p, IdMemberOrder.select_member o i = ok (open_ o.selected i.val,p) ∧ p.providers = o.providers ∧
      p.selected.val.length = o.selected.val.length ∧ ∀ m, open_ p.selected m = (open_ o.selected m && decide (m ≠ i.val)) := by
  refine ⟨{ o with selected := o.selected.set i true },?_,rfl,by simp,fun m => ?_⟩
  · unfold IdMemberOrder.select_member
    simp only [forward o.selected i h,core.mem.replace,uncurry,bind_ok,bind_tc_ok]
    simp [open_,h]
  · by_cases e : i.val = m
    · subst e; simp [open_,h]
    · simp [open_,List.getElem?_set,e,Ne.symm e]

/-- Releasing a member opens it alone. -/
theorem release_exact (o : IdMemberOrder) (i : Std.Usize) (h : i.val < o.selected.val.length) :
    ∃ p, IdMemberOrder.deselect o i = ok p ∧ p.providers = o.providers ∧
      p.selected.val.length = o.selected.val.length ∧ ∀ m, open_ p.selected m = (open_ o.selected m || decide (m = i.val)) := by
  refine ⟨{ o with selected := o.selected.set i false },?_,rfl,by simp,fun m => ?_⟩
  · unfold IdMemberOrder.deselect
    simp only [forward o.selected i h,uncurry,bind_ok,bind_tc_ok]
  · by_cases e : i.val = m
    · subst e; simp [open_,h]
    · simp [open_,List.getElem?_set,e,Ne.symm e]

theorem selected_exact (o : IdMemberOrder) (i : Std.Usize) (h : i.val < o.selected.val.length) :
    IdMemberOrder.is_selected o i = ok (!open_ o.selected i.val) := by
  obtain ⟨b,run,e⟩ := flag o.selected i h
  unfold IdMemberOrder.is_selected
  rw [run,← e,Bool.not_not]

private theorem first_row (xs : List (List Std.Usize)) (id : Nat) :
    (row (claims 0 xs) id).head? = (List.range xs.length).find? fun m => defines xs m id := by
  have := find_claims id (fun _ => true) xs 0
  simp only [Bool.true_and,Nat.sub_zero,← List.range_eq_range'] at this
  rw [← this]
  cases row (claims 0 xs) id <;> rfl

/-- The first provider is the first member that defines the ID, whether it is selected or not. -/
theorem first_exact (o : IdMemberOrder) (xs : List (List Std.Usize)) (n : Nat) (id : Std.Usize)
    (g : Groups o.providers (claims 0 xs) n) (fits : xs.length ≤ Usize.max) (room : (claims 0 xs).length ≤ Usize.max) :
    ∃ r, IdMemberOrder.first_provider o id = ok r ∧ r.map (·.val) = (List.range xs.length).find? fun m => defines xs m id.val := by
  have small : ∀ c ∈ claims 0 xs, c.2 < xs.length := by intro c hc; have := claims_small xs 0 c hc; omega
  rw [← first_row]
  have outside (inside : ∀ c ∈ claims 0 xs, c.1 < n) (h : ¬ id.val < n) : row (claims 0 xs) id.val = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun m hm => h (inside _ (row_member hm))
  unfold IdMemberOrder.first_provider
  cases hp : o.providers with
  | Single v =>
    rw [hp] at g
    obtain ⟨u,r⟩ := g
    have sized := r.size
    by_cases h : id.val < n
    · obtain ⟨x,read,ex⟩ := r.read id h
      have at_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) (alloc.vec.Vec.deref v) id = ok (some x) := by
        have lt : id.val < v.slice.val.length := by omega
        have e : v.slice.val[id.val] = x := by
          obtain ⟨y,run,ey⟩ := Straight.result (Slice.index_usize_spec v.slice id lt)
          have same : x = y := by simpa [read] using run
          rw [← ey,same]
        simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,alloc.vec.Vec.deref,alloc.vec.Vec.val,lt,e]
      have vac := vacant (claims 0 xs) (fun c hc => by have := small c hc; omega) id.val
      refine ⟨if x != core.num.Usize.MAX then some x else none,?_,?_⟩
      · simp [at_,core.option.Option.copied,core.option.Option.filter,
          IdMemberOrder.first_provider.closure.Insts.CoreOpsFunctionFnOnceTupleShared1UsizeBool.call_once]
      by_cases free : row (claims 0 xs) id.val = []
      · have is : x = core.num.Usize.MAX := (UScalar.eq_equiv _ _).mpr (by rw [ex,vac.mpr free]; simp [core.num.Usize.MAX])
        rw [free]; simp [is]
      · have is : (x != core.num.Usize.MAX) = true := by
          refine bne_iff_ne.mpr fun e => free (vac.mp ?_)
          rw [← ex,e]; simp [core.num.Usize.MAX]
        obtain ⟨m,hm⟩ : ∃ m, row (claims 0 xs) id.val = [m] := by
          have := u.2 id.val
          match hr : row (claims 0 xs) id.val with
          | [] => exact absurd hr free
          | [m] => exact ⟨m,rfl⟩
          | _ :: _ :: _ => rw [hr] at this; simp at this
        have xm : x.val = m := by rw [ex]; unfold sole; rw [hm]; rfl
        rw [is,hm,ite_eq_left rfl]; simp [xm]
    · have at_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) (alloc.vec.Vec.deref v) id = ok none := by
        have ge : v.slice.val.length ≤ id.val := by omega
        simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,alloc.vec.Vec.deref,alloc.vec.Vec.val,ge]
      refine ⟨none,?_,by rw [outside u.1 h]; rfl⟩
      simp [at_,core.option.Option.copied,core.option.Option.filter]
  | Multiple t =>
    rw [hp] at g
    obtain ⟨inside,s⟩ := g
    unfold bald_ragged_table.RaggedTable.get
    by_cases h : id.val < n
    · have e := congrArg (·[id.val]?) s
      simp only [List.getElem?_map,table_get _ h] at e
      obtain ⟨x,hx,ex⟩ := Option.map_eq_some_iff.mp e
      have len : x.length ≤ Usize.max := by
        have := congrArg List.length ex
        rw [List.length_map] at this
        have := row_le (claims 0 xs) id.val; omega
      refine ⟨x.head?,?_,by rw [← ex,List.head?_map]⟩
      simp only [hx,Option.map_some,len,_root_.dite_true]
      cases x <;> simp [core.option.Option.and_then,core.slice.Slice.first,core.option.Option.copied,
        IdMemberOrder.first_provider.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1SliceUsizeOptionUsize.call_once]
    · have none_ : t[id.val]? = none := by
        have := congrArg List.length s
        rw [List.length_map,table_length] at this
        exact List.getElem?_eq_none (by omega)
      refine ⟨none,?_,by rw [outside inside h]; rfl⟩
      simp [none_,core.option.Option.and_then]

#print axioms choose_exact
#print axioms first_exact
#print axioms select_exact
#print axioms release_exact
#print axioms selected_exact
end ProviderLists
