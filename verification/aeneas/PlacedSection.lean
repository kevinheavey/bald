import DynamicRows

/-! Every section number that `section_at` finds is one from its table, and a linker's or script's symbol gets a real section or `SHN_ABS`
unless a script leaves it undefined. The table has no zero, which would say that the symbol isn't defined. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives bound)
open bald_output_dyn_entry
open bald_input_types (GlobalId)
open bald_resolve_types (Global ScriptSection)
namespace PlacedSection
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

abbrev Entry := Std.U64 × Std.U64 × Std.U16

/-- A search from the back only gives something that the slice holds. -/
theorem found {T P : Type} (pred : core.ops.function.FnMut P T Bool) (l : List T) (i : core.slice.iter.Iter T) (p : P)
    (inside : ∀ x ∈ i.slice.val, x ∈ l) :
    Gives (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.find
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT T) pred ⟨i⟩ p) fun r => ∀ x, r.1 = some x → x ∈ l := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.find
    core.iter.traits.double_ended.DoubleEndedIterator.rfind.default core.iter.traits.iterator.Iterator.find.default
  refine Gives.step fun r ran => Gives.ret ?_
  refine Gives.loops (inv := fun s : core.slice.iter.Iter T × P => ∀ x ∈ s.1.slice.val, x ∈ l)
    (post := fun r => ∀ x, r.1 = some x → x ∈ l) ?_ inside r ran
  intro ⟨j,q⟩ here
  refine Gives.step fun ⟨o,k⟩ back => ?_
  have both : (∀ x, o = some x → x ∈ l) ∧ ∀ x ∈ k.slice.val, x ∈ l := by
    change core.slice.iter.IteratorSliceIter.next_back j = _ at back
    unfold core.slice.iter.IteratorSliceIter.next_back at back
    split at back
    · simp only [ok.injEq,Prod.mk.injEq] at back
      obtain ⟨rfl,rfl⟩ := back
      refine ⟨fun x eq => ?_,fun x m => ?_⟩
      · obtain rfl := Option.some.inj eq
        exact here _ (List.getElem_mem _)
      · rw [Slice.from_val] at m
        exact here _ (List.mem_of_mem_take m)
    · simp only [ok.injEq,Prod.mk.injEq] at back
      obtain ⟨rfl,rfl⟩ := back
      exact ⟨fun _ eq => (nomatch eq),here⟩
  cases o with
  | none => exact Gives.ret fun x eq => (nomatch eq)
  | some a =>
    refine Gives.step fun ⟨yes,q'⟩ _ => ?_
    by_cases y : yes
    · simp only [y,ite_true]
      exact Gives.ret fun x eq => both.1 x eq
    · simp only [y,ite_false]
      exact Gives.ret both.2

private theorem front {T : Type} (s : Slice T) (e : Std.Usize) :
    Gives (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := e }) fun b => ∀ x ∈ b.val, x ∈ s.val := by
  intro b ran x m
  change core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ = _ at ran
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at ran
  split at ran
  · simp only [ok.injEq] at ran
    subst ran
    rw [Slice.from_val] at m
    exact List.mem_of_mem_take (by simpa [List.slice] using m)
  · simp at ran

/-- The number that `section_at` gives is in the table. -/
theorem section_at_in (l : Slice Entry) (value : Std.U64) :
    Gives (section_at l value) fun o => ∀ n, o = some n → ∃ e ∈ l.val, e.2.2 = n := by
  unfold section_at
  refine Gives.step fun i _ => Gives.step fun below cut => Gives.step fun it start => Gives.step fun r turned => Gives.step fun ⟨o,_⟩ one => ?_
  have cut := front l i below cut
  obtain rfl : it = ⟨below,0⟩ := by simpa [core.slice.Slice.iter] using start.symm
  obtain rfl : r = ⟨⟨below,0⟩⟩ := by simpa [core.iter.traits.iterator.Iterator.rev.trait_default,core.iter.traits.iterator.Iterator.rev.default] using turned.symm
  have one := found _ l.val _ _ cut _ one
  refine Gives.step fun o1 two => Gives.step fun o2 three => ?_
  have two : ∀ x, o1 = some x → x ∈ l.val := by
    unfold core.option.Option.or_else at two
    cases o with
    | some a => simp only [ok.injEq] at two; subst two; exact one
    | none =>
      simp only at two
      unfold section_at.closure_2.Insts.CoreOpsFunctionFnOnceTupleOptionShared1TupleU64U64U16.call_once at two
      obtain ⟨it,start,two⟩ := bound two
      obtain ⟨r,turned,two⟩ := bound two
      obtain rfl : it = ⟨below,0⟩ := by simpa [core.slice.Slice.iter] using start.symm
      obtain rfl : r = ⟨⟨below,0⟩⟩ := by simpa [core.iter.traits.iterator.Iterator.rev.trait_default,core.iter.traits.iterator.Iterator.rev.default] using turned.symm
      obtain ⟨⟨o,_⟩,ran,two⟩ := bound two
      obtain rfl : o = o1 := by simpa using two
      exact found _ l.val _ _ cut _ ran
  have three : ∀ x, o2 = some x → x ∈ l.val := by
    unfold core.option.Option.or_else at three
    cases o1 with
    | some a => simp only [ok.injEq] at three; subst three; exact two
    | none =>
      simp only at three
      unfold section_at.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionShared1TupleU64U64U16.call_once at three
      obtain ⟨o,last,three⟩ := bound three
      obtain rfl : o = below.val.getLast? := by simpa [core.slice.Slice.last] using last.symm
      intro x eq
      subst eq
      unfold core.option.Option.filter at three
      split at three
      · simp at three
      · rename_i a is
        obtain ⟨keep,_,three⟩ := bound three
        cases keep with
        | false => simp at three
        | true =>
          obtain rfl : a = x := by simpa using three
          exact cut _ (List.mem_of_getLast? is)
  intro o eq n is
  subst is
  cases o2 with
  | none => simp [core.option.Option.map] at eq
  | some x =>
    refine ⟨x,three x rfl,?_⟩
    obtain ⟨a,b,c⟩ := x
    simpa [core.option.Option.map,section_at.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared1TupleU64U64U16U16.call_once,
      section_at.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared1TupleU64U64U16U16] using eq

theorem absolute : bald_elf_types.SHN_ABS ≠ 0#u16 := by simp only [global_simps]; decide

private theorem or_abs {l : Slice Entry} (rows : ∀ e ∈ l.val, e.2.2 ≠ 0#u16) {value : Std.U64} {o} (ran : section_at l value = ok o) :
    core.option.Option.unwrap_or o bald_elf_types.SHN_ABS ≠ 0#u16 := by
  cases o with
  | none => exact absolute
  | some n =>
    obtain ⟨e,m,eq⟩ := section_at_in l value _ ran n rfl
    exact eq ▸ rows e m

variable {σ : Type} [Foreign σ] [Calls σ]

theorem scripted (r : Records (σ := σ)) (gidx : GlobalId) : Gives (Records.script_section r gidx) fun o => ∀ n, o = some n → n ≠ 0#u16 := by
  unfold Records.script_section
  refine Gives.step fun o _ => Gives.step fun cf _ => ?_
  have broken : ∀ x, Gives (core.option.FromResidual.from_residual Std.U16 x) fun o => ∀ n, o = some n → n ≠ 0#u16 := by
    intro x o ran n eq
    subst eq
    cases x with
    | none => simp [core.option.FromResidual.from_residual] at ran
    | some no => exact nomatch no
  split
  · refine Gives.step fun o _ => Gives.step fun cf _ => ?_
    split
    · split
      · exact Gives.ret fun n eq => Option.some.inj eq ▸ absolute
      · refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun index _ => ?_
        split
        · exact Gives.ret fun n eq => Option.some.inj eq ▸ absolute
        · rename_i ne
          exact Gives.ret fun n eq => Option.some.inj eq ▸ ne
    · exact broken _
  · exact broken _

/-- The nearest section is one of the table. -/
theorem nearest (r : Records (σ := σ)) (rows : ∀ e ∈ r.by_addr.val, e.2.2 ≠ 0#u16) (value : Std.U64) :
    Gives (Records.nearest_section r value) (· ≠ 0#u16) := by
  unfold Records.nearest_section Records.section_of_value
  refine Gives.step fun i _ => Gives.step fun s cut => Gives.step fun o last => Gives.step fun o1 first => Gives.step fun o2 one => Gives.step fun near map =>
    Gives.step fun o3 at_ => Gives.step fun o4 or => Gives.ret ?_
  have cut := front _ _ s cut
  obtain rfl : o = s.val.getLast? := by simpa [core.slice.Slice.last] using last.symm
  obtain rfl : o1 = r.by_addr.val.head? := by simpa [core.slice.Slice.first] using first.symm
  have inside : ∀ e, o2 = some e → e ∈ r.by_addr.val := by
    intro e eq
    subst eq
    unfold core.option.Option.or at one
    cases l : s.val.getLast? with
    | none => rw [l] at one; exact List.mem_of_head? (by simpa using one)
    | some a => rw [l] at one; exact (by simpa using one : a = e) ▸ cut _ (List.mem_of_getLast? l)
  have near_ : ∀ n, near = some n → n ≠ 0#u16 := by
    intro n eq
    subst eq
    cases o2 with
    | none => simp [core.option.Option.map] at map
    | some e =>
      have := rows e (inside e rfl)
      obtain ⟨a,b,c⟩ := e
      have same : c = n := by
        simpa [core.option.Option.map,Records.nearest_section.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3TupleU64U64U16U16.call_once,
          Records.nearest_section.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3TupleU64U64U16U16] using map
      exact same ▸ this
  unfold core.option.Option.or at or
  cases o3 with
  | none =>
    obtain rfl : near = o4 := by simpa using or
    cases near with
    | none => exact absolute
    | some n => exact near_ n rfl
  | some n =>
    obtain rfl : some n = o4 := by simpa using or
    exact or_abs rows at_

/-- A symbol without a rule of its own has a section, unless a script leaves it undefined. -/
theorem assigned (r : Records (σ := σ)) (rows : ∀ e ∈ r.by_addr.val, e.2.2 ≠ 0#u16) (gidx : GlobalId) (g : Global)
    (script : Option (Std.U8 × ScriptSection)) (value : Std.U64) (fixed : Bool) :
    Gives (Records.assigned_section r gidx g script value fixed) fun n => n = 0#u16 →
      ∃ i, core.slice.Slice.binary_search bald_input_types.GlobalId.Insts.CoreCmpOrd (alloc.vec.Vec.deref r.resolution.undefined_assigned) gidx =
        ok (.Ok i) := by
  have abs : Gives (ok bald_elf_types.SHN_ABS) (· ≠ 0#u16) := Gives.ret absolute
  have near := nearest r rows value
  have at_ : ∀ v, Gives (do let o ← section_at r.by_addr v; ok (core.option.Option.unwrap_or o bald_elf_types.SHN_ABS)) (· ≠ 0#u16) :=
    fun v => Gives.step fun _ ran => Gives.ret (or_abs rows ran)
  have put : ∀ b, Gives (Records.placed_section r g b value) (· ≠ 0#u16) := by
    intro b
    unfold Records.placed_section Records.section_of_value
    exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ ran => Gives.ret (or_abs rows ran)
  unfold Records.assigned_section Records.section_of_value
  rcases script with _ | ⟨kind,_ | _ | base⟩
  all_goals
    refine Gives.step fun s ran => Gives.step fun b is => ?_
    split
    · rename_i yes
      cases s with
      | Ok i => exact Gives.ret fun _ => ⟨i,ran⟩
      | Err _ => simp [core.result.Result.is_ok,yes] at is
    · refine Gives.imp (p := (· ≠ 0#u16)) ?_ fun _ ne eq => absurd eq ne
      have rest : ∀ o, Records.script_section r gidx = ok o → ∀ {m : Result Std.U16}, Gives m (· ≠ 0#u16) →
          Gives (match o with | none => m | some n => ok n) (· ≠ 0#u16) := by
        intro o ran m gives
        cases o with
        | none => exact gives
        | some n => exact Gives.ret (scripted r gidx _ ran n rfl)
      split
      · refine Gives.step fun o ran => rest o ran ?_
        first
          | exact abs
          | exact Gives.step fun _ _ => Gives.step fun _ _ => at_ _
      · refine Gives.step fun _ _ => Gives.step fun _ _ => ?_
        split
        · exact near
        · refine Gives.step fun o ran => rest o ran ?_
          first
            | exact abs
            | exact put _
            | exact Gives.step fun _ _ => Gives.step fun _ _ => at_ _

/-- What `min_by_key` gives has every property that all items of the iterator have. -/
theorem least {I K F Item : Type} (it : core.iter.traits.iterator.Iterator I Item) (ord : core.cmp.Ord K)
    (key : core.ops.function.FnMut F Item K) (inv : I → Prop) (q : Item → Prop)
    (next : ∀ i, inv i → Gives (it.next i) fun r => inv r.2 ∧ ∀ x, r.1 = some x → q x) (i : I) (here : inv i) (f : F) :
    Gives (core.iter.traits.iterator.Iterator.min_by_key.default it ord key i f) fun o => ∀ x, o = some x → q x := by
  unfold core.iter.traits.iterator.Iterator.min_by_key.default
  refine Gives.step fun ⟨item,j⟩ ran => ?_
  obtain ⟨there,good⟩ := next i here _ ran
  cases item with
  | none => exact Gives.ret fun _ eq => (nomatch eq)
  | some first =>
    refine Gives.step fun ⟨k,f⟩ _ => ?_
    refine Gives.loops (inv := fun s : I × (K × Item) × F => inv s.1 ∧ q s.2.1.2) ?_ ⟨there,good first rfl⟩
    intro ⟨i,best,f⟩ ⟨here,held⟩
    refine Gives.step fun ⟨item,j⟩ ran => ?_
    obtain ⟨there,good⟩ := next i here _ ran
    cases item with
    | none => exact Gives.ret fun x eq => Option.some.inj eq ▸ held
    | some x =>
      refine Gives.step fun ⟨k,f⟩ _ => Gives.step fun order _ => ?_
      cases order
      · exact Gives.ret ⟨there,held⟩
      · exact Gives.ret ⟨there,held⟩
      · exact Gives.ret ⟨there,good x rfl⟩

/-- The first section has a header, or there is none. -/
theorem first (r : Records (σ := σ)) : Gives (Records.first_section r) (· ≠ 0#u16) := by
  unfold Records.first_section
  refine Gives.step fun i _ => Gives.step fun e _ => Gives.step fun f made => Gives.step fun o ran => ?_
  obtain rfl : f = ⟨e,r.sec_shndx⟩ := by simpa [core.iter.traits.iterator.Iterator.filter.default] using made.symm
  have good := least _ _ _ (fun s => s.pred = r.sec_shndx)
    (fun x : Std.Usize × bald_layout_merge_types.OutputSection => ∀ n, Slice.index_usize r.sec_shndx x.1 = ok n → n ≠ 0#u16) (by
      intro s eq
      change Gives (core.iter.adapters.filter.Filter.next _ _ _) _
      unfold core.iter.adapters.filter.Filter.next
      refine Gives.loops (inv := fun s : core.iter.adapters.filter.Filter _ (Slice Std.U16) => s.pred = r.sec_shndx) ?_ eq
      intro s eq
      refine Gives.step fun ⟨x,j⟩ _ => ?_
      cases x with
      | none => exact Gives.ret ⟨eq,fun _ no => (nomatch no)⟩
      | some a =>
        obtain ⟨at_,sec⟩ := a
        refine Gives.step fun ⟨take,p⟩ ran => ?_
        simp only [Records.first_section.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeShared3OutputSectionBool] at ran
        unfold Records.first_section.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeShared3OutputSectionBool.call_mut at ran
        obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        split at ran
        · obtain ⟨n,got,ran⟩ := bound ran
          simp only [ok.injEq,Prod.mk.injEq] at ran
          obtain ⟨rfl,rfl⟩ := ran
          generalize t : (n != 0#u16) = take
          cases take with
          | false => exact Gives.ret eq
          | true =>
            refine Gives.ret ⟨eq,?_⟩
            intro x is n' got'
            obtain rfl := Option.some.inj is
            rw [eq,got'] at got
            obtain rfl : n' = n := by simpa using got
            simpa using t
        · simp only [ok.injEq,Prod.mk.injEq] at ran
          obtain ⟨rfl,rfl⟩ := ran
          exact Gives.ret eq) _ rfl _ _ ran
  cases o with
  | none => exact Gives.ret absolute
  | some x => exact fun n got => good x rfl n got

/-- The section of a symbol that the linker or a script defines. It is zero, which leaves the symbol undefined, only where a script does.
`marker` and `pointer` are about sections that must have a header: the one whose start or end a marker names, and `.sdata`. -/
theorem numbered (r : Records (σ := σ)) (rows : ∀ e ∈ r.by_addr.val, e.2.2 ≠ 0#u16) (gidx : GlobalId) (g : Global)
    (marker : ∀ i n, std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket GlobalId) GlobalId.Insts.CoreCmpEq r.marker_sections gidx =
      ok (some (some i)) → Slice.index_usize r.sec_shndx i = ok n → n ≠ 0#u16)
    (pointer : Gives (Records.global_pointer_section r) (· ≠ 0#u16))
    (script : Option (Std.U8 × ScriptSection)) (resolver value : Std.U64) :
    Gives (Records.linker_section r gidx g script resolver value) fun n => n = 0#u16 →
      ∃ i, core.slice.Slice.binary_search bald_input_types.GlobalId.Insts.CoreCmpOrd (alloc.vec.Vec.deref r.resolution.undefined_assigned) gidx =
        ok (.Ok i) := by
  have some_ : ∀ {m : Result Std.U16}, Gives m (· ≠ 0#u16) → Gives m fun n => n = 0#u16 →
      ∃ i, core.slice.Slice.binary_search bald_input_types.GlobalId.Insts.CoreCmpOrd (alloc.vec.Vec.deref r.resolution.undefined_assigned) gidx =
        ok (.Ok i) := fun h => Gives.imp h fun _ ne eq => absurd eq ne
  have last := assigned r rows gidx g script value
  have start := some_ (first r)
  have pointer := some_ pointer
  have at_ : ∀ v, Gives (do let o ← section_at r.by_addr v; ok (core.option.Option.unwrap_or o bald_elf_types.SHN_ABS)) (· ≠ 0#u16) :=
    fun v => Gives.step fun _ ran => Gives.ret (or_abs rows ran)
  unfold Records.linker_section Records.section_of_value
  refine Gives.step fun o asked => ?_
  split
  · refine Gives.step fun _ _ => ?_
    repeat' first
      | exact last _
      | exact start
      | exact pointer
      | exact some_ (at_ _)
      | dsimp only
      | split
      | refine Gives.step fun _ _ => ?_
  · split
    · split
      · exact some_ (at_ _)
      · exact some_ (Gives.ret absolute)
    · exact some_ fun n got => marker _ n asked got

#print axioms section_at_in
#print axioms numbered
end PlacedSection
