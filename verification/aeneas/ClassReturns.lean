import ClassSteps

/-! `classify_object` returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_section_classify
open bald_section_class (SectionClass)
open core.slice.iter (IterMut)
open core.iter.adapters.enumerate (Enumerate IteratorEnumerate.next_mut)
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The parts of the classification that are not translated return, and so does the function that guesses where a section goes. -/
class QuietClasses (σ : Type) [Foreign σ] [Calls σ] : Prop where
  hinter : ∀ s, Yields (bald_input_storage.LinkStorage.section_hinter (σ := σ) s) fun o => ∀ p, o = some p → ∀ a b c d e, Returns (p.2 a b c d e)
  /-- Rayon has at most 65535 threads. -/
  threads : Yields (threads (σ := σ)) fun n => n.val ≤ 65535
  chunks : ∀ {par} {q : Inputs (σ := σ)} {per} {classes : Slice SectionClass} {hints}, Fits q.relas q.hinter q.names.sections q.names.lengths 0 classes.val.length hints →
    Returns (classify_chunks (σ := σ) par q per classes hints)

theorem chunk_returns [QuietClasses σ] {n} : Returns (chunk_len (σ := σ) n) := by
  unfold chunk_len
  obtain ⟨threads,run,few⟩ := QuietClasses.threads (σ := σ)
  refine step ⟨threads,run⟩ fun t again => ?_
  cases same (run.symm.trans again)
  refine step (m := if n ≥ PARALLEL_SECTIONS then ok (decide (threads > 1#usize)) else ok false) (either (fun _ => value) fun _ => value) fun b tested_ => ?_
  cases b with
  | false => exact ⟨none,rfl⟩
  | true =>
    have many : 1 < threads.val := by
      obtain ⟨_,yes⟩ | ⟨_,no⟩ := ParseRun.tested tested_
      · have : threads > 1#usize := by simpa using same yes
        simpa using this
      · cases same no
    unfold core.bool.Bool.then
    refine step ?_ fun _ _ => value
    dsimp only [chunk_len.closure.Insts.CoreOpsFunctionFnOnceTupleUsize]
    unfold chunk_len.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once
    dsimp only [Std.uncurry]
    obtain ⟨four,run,wrap,is⟩ := Straight.timesSize threads 4#usize (by scalar_tac)
    first
      | (refine step ⟨four,run⟩ fun f again => ?_
         cases same (run.symm.trans again))
      | (rw [wrap]
         refine step ⟨four,rfl⟩ fun f again => ?_
         cases same again)
    have is : four.val = threads.val*4 := is
    exact step (specified (core.num.Usize.div_ceil.spec n four (by omega))) fun _ _ => value

attribute [returns ↓] chunk_returns

theorem summary_yields : Yields Summary.Insts.CoreDefaultDefault.default fun s => s.link_order_sections.val = [] := by
  unfold Summary.Insts.CoreDefaultDefault.default
  refine Yields.step (by unfold bald_section_class.features.NameFlags.Insts.CoreDefaultDefault.default; exact value) fun _ _ => ?_
  refine Yields.step ⟨_,rfl⟩ fun _ _ => ?_
  refine Yields.next (Q := fun v => v.val = []) ⟨_,rfl,rfl⟩ fun _ _ none_ => Yields.value none_

theorem range_returns [Quiet σ] {q : Inputs (σ := σ)} {first : Std.Usize} {classes : Slice SectionClass} {hints}
    (fits : Fits q.relas q.hinter q.names.sections q.names.lengths first.val classes.val.length hints) :
    Returns (classify_range (σ := σ) q first classes hints) := by
  unfold classify_range
  obtain ⟨sum,fresh,none_⟩ := summary_yields
  refine step ⟨sum,fresh⟩ fun sum' again => ?_
  cases same (fresh.symm.trans again)
  refine step ⟨_,rfl⟩ fun p opened => ?_
  cases same opened
  refine step ⟨_,rfl⟩ fun p counted => ?_
  cases same counted
  refine step ?_ fun r _ => by obtain ⟨_,_,_⟩ := r; exact value
  unfold classify_range_loop
  have top := classes.property
  refine looped (fun p => p.1.iter.slice.val.length = classes.val.length ∧ Keeps classes.val.length p.2.1 ∧ p.1.count.val = p.1.iter.i ∧
      p.1.iter.i ≤ classes.val.length ∧ p.2.2.1 = q.hinter ∧ p.2.2.2.1.val.length = hints.val.length ∧
      p.2.2.2.2.link_order_sections.val.length ≤ p.1.iter.i) (fun p => classes.val.length - p.1.iter.i) ?_ ?_ _
    ⟨rfl,fun _ is => is,rfl,Nat.zero_le _,rfl,rfl,by simp [none_]⟩
  · rintro ⟨it,back,o,hs,sum⟩ ⟨size,keeps,count,upto,own,wide,links⟩
    dsimp only at size keeps count upto own wide links ⊢
    subst own
    exact range_step_returns size count ⟨fits.tables,fun p has => ⟨wide ▸ (fits.hint p has).1,(fits.hint p has).2⟩,fits.placed,fits.named⟩
      fun (more : it.iter.i < classes.val.length) => by omega
  · rintro ⟨it,back,o,hs,sum⟩ y ⟨size,keeps,count,upto,own,wide,links⟩ run
    dsimp only at size keeps count upto own wide links run
    obtain ⟨a,b,c,d,e,f,g,h⟩ := range_step_tells size keeps _ run
    have b : y.1.iter.i = it.iter.i + 1 := b
    have c : it.iter.i < classes.val.length := c
    have d : y.1.count.val = it.count.val + 1 := d
    refine ⟨⟨a,e,by omega,by omega,g.trans own,f.trans wide,by omega⟩,?_⟩
    show classes.val.length - y.1.iter.i < classes.val.length - it.iter.i
    omega

/-- `classify_object` returns if the tables of the relocations lead to rows. -/
theorem classify_returns [Quiet σ] [QuietTables σ] [QuietClasses σ] {par storage} {q : Object (σ := σ)}
    (tables : ∀ i : Std.Usize, i.val < q.names.sections.val.length → Returns (bald_input_relocations.RelaTables.get q.relas i))
    (named : q.names.lengths.val.length = q.names.sections.val.length) : Returns (classify_object (σ := σ) par storage q) := by
  unfold classify_object
  refine step (by unfold SectionClass.Insts.CoreDefaultDefault.default; through) fun none_ _ => ?_
  refine step ⟨_,rfl⟩ fun classes made => ?_
  have size : classes.val.length = q.names.sections.val.length := by
    unfold bald_input_storage.LinkStorage.slice at made
    rw [← same made]; simp
  obtain ⟨hinter,found,guess⟩ := QuietClasses.hinter storage
  refine step ⟨hinter,found⟩ fun h again => ?_
  cases same (found.symm.trans again)
  refine step (either (fun _ => ⟨_,rfl⟩) fun _ => step ⟨_,rfl⟩ fun p _ => by obtain ⟨_,_⟩ := p; exact value) fun hints wide => ?_
  have wide : hints.val.length = if core.option.Option.is_some hinter then q.names.sections.val.length else 0 := hints_size wide
  refine step (by called) fun gc _ => ?_
  have fits : Fits q.relas hinter q.names.sections q.names.lengths 0 classes.val.length hints :=
    ⟨tables,fun p has => ⟨by rw [wide,has,size]; exact Nat.le_refl _,guess p has⟩,by omega,named⟩
  refine step ?_ fun r _ => ?_
  · unfold classify
    dsimp only
    refine step (by called) fun _ _ => either (fun _ => by through) fun _ => ?_
    refine step (either (fun _ => value) fun _ => value) fun _ _ => ?_
    refine step (by called) fun _ _ => either (fun _ => by through) fun _ => ?_
    refine step (by called) fun o _ => ?_
    cases o with
    | none => exact range_returns (first := 0#usize) (by simpa using fits)
    | some per => exact QuietClasses.chunks fits
  obtain ⟨r,cs,hs⟩ := r
  dsimp only [Std.uncurry]
  through

#print axioms classify_returns

end bald_input_parse
