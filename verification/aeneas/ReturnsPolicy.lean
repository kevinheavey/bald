import ReturnsSections

/-! The functions about merged sections and COMMON symbols return. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr)

/-- The bits are there from the first merged section on, one for each section. -/
def Marks (l : Slice Shdr) (bits : alloc.vec.Vec Std.U64) : Prop := bits.val.length = 0 ∨ bits.val.length = (l.val.length + 63) / 64

theorem merge_step {l : Slice Shdr} {merge k it bits} (at_ : Before l k it) (marks : Marks l bits) :
    bald_input_policy.merge_section_bits_loop.body l merge it bits ⦃ r => match r with
      | .cont y => Before l (k+1) y.1 ∧ k < l.val.length ∧ Marks l y.2
      | .done _ => True ⦄ := by
  unfold bald_input_policy.merge_section_bits_loop.body
  obtain ⟨⟨o,it'⟩,next⟩ := next_returns at_
  refine Std.WP.spec_bind (Pₘ := fun r => r = (o,it')) (by
    show Std.WP.spec (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Shdr) it) _
    rw [next]; exact (Std.WP.spec_ok _).mpr rfl) fun r e => ?_
  subst e
  obtain ⟨rfl,_⟩ | ⟨place,x,rfl,pos,here,at'⟩ := next_ok at_ next
  · simp
  have lt := (List.getElem?_eq_some_iff.mp here).1
  dsimp only [Std.uncurry]
  step*
  · refine Std.WP.spec_bind (Pₘ := fun r => r.val.length = (l.val.length + 63) / 64) ?_ fun bits1 full => ?_
    · split
      · rename_i empty
        have none_ : bits.val.length = 0 := by simpa [empty] using b_post
        step*
        rw [r_post,List.resize_length,i2_post,Nat.ceilDiv_eq_add_pred_div]
        simp
      · rename_i some_
        exact (Std.WP.spec_ok _).mpr (marks.resolve_left fun none_ => some_ (b_post ▸ none_))
    · have room : place.val / 64 < bits1.val.length := by omega
      step*
      exact ⟨at',lt,.inr (by rw [index_mut_back_post]; simpa using full)⟩

theorem merge_section_bits_returns (l : Slice Shdr) : Returns (bald_input_policy.merge_section_bits l) := by
  unfold bald_input_policy.merge_section_bits
  over i _m
  over i1 _a
  over merge _o
  refine step ⟨_,rfl⟩ fun it0 first => ?_
  refine step ⟨_,rfl⟩ fun it start => ?_
  cases ParseRun.same first
  cases ParseRun.same start
  unfold bald_input_policy.merge_section_bits_loop
  have each_ (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Shdr) × alloc.vec.Vec Std.U64)
      (inv : ∃ k, Before l k x.1 ∧ Marks l x.2) :=
    merge_step (merge := merge) inv.choose_spec.1 inv.choose_spec.2
  refine looped (fun x => ∃ k, Before l k x.1 ∧ Marks l x.2) (fun x => l.val.length - x.1.count.val)
    (fun x inv => specified (each_ x inv)) (fun x y inv run => ?_) _ ⟨0,⟨rfl,rfl⟩,.inl rfl⟩
  obtain ⟨k,at_,marks⟩ := inv
  have spec := merge_step (merge := merge) at_ marks
  rw [run] at spec
  simp only [WP.spec_ok] at spec
  refine ⟨⟨k+1,spec.1,spec.2.2⟩,?_⟩
  have := at_.2
  have := spec.1.2
  omega

theorem number_returns {ext} : Returns (core.option.Option.map_or
    bald_input_policy.names_merge_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleShared4U32Usize ext core.num.Usize.MAX ()) := by
  cases ext <;> exact ⟨_,rfl⟩

theorem marked_returns {o : Option Std.U64} {n : Std.Usize} : Returns (core.option.Option.is_none_or
    bald_input_policy.names_merge_bytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4U64Bool o n) := by
  refine none_or_returns fun word => ?_
  simp only [bald_input_policy.names_merge_bytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4U64Bool.call_once,
    Shared0U64.Insts.CoreOpsBitShrUsizeU64.shr]
  exact specified (p := fun _ => True) (by step*)

theorem names_merge_bytes_returns (merged : Slice Std.U64) (x : bald_elf_abi.Sym) (ext : Option Std.U32) (names : Slice Std.U8)
    (inside : x.st_name.val ≤ names.val.length) : Returns (bald_input_policy.names_merge_bytes merged x ext names) := by
  unfold bald_input_policy.names_merge_bytes
  through
  all_goals first
    | exact number_returns
    | exact marked_returns
    | (rename_i cast_ out
       cases ParseRun.same cast_
       exact (out (by simpa using inside)).elim)

theorem iter_returns {T : Type} {it : core.slice.iter.Iter T} : Returns (core.slice.iter.IteratorSliceIter.next it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  split <;> exact value

/-- `find` returns if the test returns for each element and keeps what it captured. -/
theorem find_returns {T P : Type} {pred : core.ops.function.FnMut P T Bool} {l : Slice T} {p : P}
    (keeps : ∀ x r q, pred.call_mut p x = ok (r,q) → q = p) (h : ∀ x ∈ l.val, Returns (pred.call_mut p x)) :
    Returns (core.iter.traits.iterator.Iterator.find.default (core.iter.traits.iterator.IteratorSliceIter T) pred ⟨l,0⟩ p) := by
  unfold core.iter.traits.iterator.Iterator.find.default
  refine looped (fun a => a.1.slice = l ∧ a.2 = p) (fun a => a.1.slice.val.length - a.1.i) ?_ ?_ _ ⟨rfl,rfl⟩
  · rintro ⟨it,q⟩ ⟨whole,rfl⟩
    dsimp only at whole ⊢
    refine step iter_returns fun r run => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,_⟩ := take_ok run
    · exact value
    · refine step (h x (whole ▸ List.mem_of_getElem? here)) fun r _ => ?_
      obtain ⟨b,q⟩ := r
      show Returns (if b = true then _ else _)
      split <;> exact value
  · rintro ⟨it,q⟩ y ⟨whole,rfl⟩ run
    dsimp only at whole run
    peel run with r step
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok step
    · cases same run
    peel run with r call
    obtain ⟨b,q'⟩ := r
    cases keeps _ _ _ call
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · cases same run
    · cases same run
      have := (List.getElem?_eq_some_iff.mp here).1
      exact ⟨⟨whole,rfl⟩,by dsimp only at *; omega⟩

theorem common_returns {f s} : Returns (bald_input_parse_tables.observe_common f s) := by
  unfold bald_input_parse_tables.observe_common
  refine step value fun it start => ?_
  cases ParseRun.same start
  refine step (find_returns (fun x r q run => ?_) fun x _ => step ⟨_,rfl⟩ fun _ _ => value) fun r _ => ?_
  · exact Subsingleton.elim (α := Unit) _ _
  · obtain ⟨o,_⟩ := r
    cases o with
    | none => exact value
    | some x => exact SymbolFeatures_observe_returns _ _

attribute [returns ↓] common_returns merge_section_bits_returns names_merge_bytes_returns

end bald_input_parse
