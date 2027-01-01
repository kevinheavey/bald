import ReturnsTables
import ReturnsFacts
import ParseRefuse

/-! The walk over the sections returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_parse_tables
open bald_input_section_classify (NameScan)
-- Each overflow mode needs one of two tactics, and only one mode needs the bounds.
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem starts_returns {s t : Slice Std.U8} : Returns (core.slice.Slice.starts_with core.cmp.PartialEqU8 s t) := by
  unfold core.slice.Slice.starts_with
  split
  · rw [core.slice.cmp.PartialEqSlice.eq_u8]; exact value
  · exact value

omit [Foreign σ] [Calls σ] in
theorem get_slot_returns {T : Type} {s : Slice T} {i} :
    Returns (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i) := by
  exact ⟨_,by simp [core.slice.Slice.get]; rfl⟩

omit [Foreign σ] [Calls σ] in
theorem get_rest_returns {T : Type} {s : Slice T} {r} :
    Returns (core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice T) s r) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split <;> exact value

omit [Foreign σ] [Calls σ] in
theorem prefetch_returns {hs i} : Returns (prefetch_name hs i) := by
  unfold prefetch_name bald_parallel_write.prefetch_read
  through

omit [Foreign σ] [Calls σ] in
theorem name_returns {s : Slice Std.U8} {off} : Returns (name_at s off) := by
  unfold name_at
  exact step value fun _ _ => step get_rest_returns fun _ _ => step value fun _ _ => value

omit [Foreign σ] [Calls σ] in
theorem inside_returns {d : Slice Std.U8} {x} : Returns (stored_inside d x) := by
  unfold stored_inside bald_binary_read.slice_u64
  through

attribute [returns ↓] starts_returns get_slot_returns get_rest_returns prefetch_returns name_returns inside_returns

omit [Foreign σ] [Calls σ] in
theorem companion_returns {a b c} : Returns (bald_elf64_view.select_symtab_companion a b c) := by
  unfold bald_elf64_view.select_symtab_companion
  split
  · unfold core.option.Option.is_none_or
    split <;> exact value
  · split
    · unfold core.cmp.PartialEq.ne.trait_default
      refine step ?_ fun _ _ => value
      cases b <;> exact value
    · exact value

omit [Foreign σ] [Calls σ] in
theorem id_returns {i : Std.Usize} (h : i.val < 4294967296) : Returns (bald_input_types.SectionId.from_usize_unchecked i) := by
  unfold bald_input_types.SectionId.from_usize_unchecked
  first
  | exact step value fun _ _ => value
  | refine step value fun m max => ?_
    have : i ≤ m := by
      show i.val ≤ m.val
      rw [← same max,widened,show (core.num.U32.MAX).val = 4294967295 by decide]
      omega
    simp only [massert,this,↓reduceIte]
    exact step value fun _ _ => step value fun _ _ => value

omit [Foreign σ] [Calls σ] in
theorem push_returns {T : Type} {v : alloc.vec.Vec T} {x : T} (h : v.val.length < Std.Usize.max) : Returns (alloc.vec.Vec.push v x) := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · exact value
  · rename_i no
    exact (no (by simp; exact .inr h)).elim

omit [Foreign σ] [Calls σ] in
theorem one_more {i : Std.Usize} (h : i.val < Std.Usize.max) : Returns (i + 1#usize) := plus (by scalar_tac)

omit [Foreign σ] [Calls σ] in
theorem compressed_returns : Returns bald_elf_types.SHF_COMPRESSED := by
  unfold bald_elf_types.SHF_COMPRESSED
  through

omit [Foreign σ] [Calls σ] in
theorem byte_option_returns {a b} : Returns (core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) a b) := by
  cases a <;> cases b <;> exact value

attribute [returns ↓] companion_returns compressed_returns byte_option_returns

variable [Quiet σ]

theorem gnu_returns {s : SectionScan} {x nm p} : Returns (SectionScan.note_gnu s x nm p) := by
  unfold SectionScan.note_gnu
  through

theorem kind_returns {s : SectionScan} {i x nm} (rows : s.relocation_tables.val < Std.Usize.max)
    (groups : s.groups.val.length < Std.Usize.max) (few : i.val < 4294967296) : Returns (SectionScan.note_kind s i x nm) := by
  unfold SectionScan.note_kind
  through
  all_goals first
    | exact one_more rows
    | exact id_returns few
    | exact push_returns groups
    | (unfold core.option.Option.filter; through)
    | (unfold core.option.Option.map; through)

theorem note_returns {s : SectionScan} {i x nm p} (rows : s.relocation_tables.val < Std.Usize.max)
    (groups : s.groups.val.length < Std.Usize.max) (few : i.val < 4294967296) : Returns (SectionScan.note s i x nm p) := by
  unfold SectionScan.note
  have flags : Returns SectionScan.ordinary.FLAGS := by
    unfold SectionScan.ordinary.FLAGS bald_elf_types.SHF_GROUP bald_elf_types.SHF_INFO_LINK
      bald_elf_types.SHF_ALLOC bald_elf_types.SHF_EXECINSTR bald_elf_types.SHF_WRITE
      bald_elf_types.SHF_STRINGS bald_elf_types.SHF_MERGE
    through
  refine step (by unfold SectionScan.ordinary; refine step flags fun _ _ => ?_; through) fun _ _ => ?_
  refine either (fun _ => ?_) (fun _ => ?_)
  · exact step (kind_returns rows groups few) fun _ _ => value
  unfold SectionScan.note_special
  over a _a
  over b _b
  over c _c
  over g _g
  refine either (fun _ => ?_) (fun _ => ?_)
  · refine step gnu_returns fun r run => ?_
    obtain ⟨stop,s'⟩ := r
    obtain ⟨_,_,rows',groups'⟩ := gnu_same run
    refine either (fun _ => value) (fun _ => ?_)
    refine step (by through) fun _ _ => step value fun _ _ => step (by through) fun _ _ => ?_
    exact step (kind_returns (by rw [rows']; exact rows) (by rw [groups']; exact groups) few) fun _ _ => value
  · refine step (by through) fun _ _ => step value fun _ _ => step (by through) fun _ _ => ?_
    exact step (kind_returns rows groups few) fun _ _ => value

theorem lazy_returns {k} : Returns (bald_input_section_classify.section_name_is_lazy k) := by
  unfold bald_input_section_classify.section_name_is_lazy
  split <;> exact value

theorem measure_returns {l : Slice Shdr} {names : Slice Std.U8} {k} {s : NameScan} (at_ : Measured l names k s) (lt : k < l.val.length)
    (inside : (l.val[k]).sh_name.val < names.val.length) : Returns (NameScan.measure_next s) := by
  obtain ⟨rfl,rfl,rfl,_,wide⟩ := at_
  have room := s.sections.property
  unfold NameScan.measure_next
  refine step get_slot_returns fun o get => ?_
  cases got get
  refine step ⟨_,by simp [core.slice.Slice.get_mut]; rfl⟩ fun r write => ?_
  have slot : r = (s.lengths.val[s.next.val]?,s.lengths.set_opt s.next) := by
    have : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice _) s.lengths s.next =
        ok (s.lengths.val[s.next.val]?,s.lengths.set_opt s.next) := by simp [core.slice.Slice.get_mut]
    exact same (write.symm.trans this)
  subst slot
  rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (by omega : s.next.val < s.lengths.val.length)]
  dsimp only
  refine step lazy_returns fun _ _ => ?_
  refine either (fun _ => ?_) (fun _ => ?_)
  · exact step (by first | exact one_more (by omega) | exact value) fun _ _ => value
  · refine step (c_str_returns) fun v _ => ?_
    refine step value fun m max_ => step value fun c test => ?_
    refine either (fun _ => ?_) (fun no => ?_)
    · through
    · have small : v.val.length < 4294967295 := by
        rw [← same test,← same max_] at no
        simpa [core.num.U32.MAX,widened,U32.rMax] using no
      refine step (SectionNameLength_from_validated_length_returns _ small) fun _ _ => ?_
      exact step (by first | exact one_more (by omega) | exact value) fun _ _ => value

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem finish_returns {s : NameScan} : Returns (NameScan.finish s) := by
  unfold NameScan.finish
  refine step value fun _ _ => either (fun _ => ?_) (fun _ => ?_)
  · through
  · exact value

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem next_returns {T : Type} {l : Slice T} {k it} (at_ : Before l k it) : Returns
    (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it) := by
  obtain ⟨iter,count⟩ := it
  obtain ⟨whole,here⟩ := at_
  dsimp only at whole here
  subst whole here
  have room := l.property
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  dsimp only
  simp only [core.slice.iter.IteratorSliceIter.next]
  by_cases lt : count.val < l.val.length
  · simp only [show count.val < l.len.val from lt,_root_.dite_true]
    exact step value fun _ e => by cases same e; exact step (one_more (by omega)) fun _ _ => value
  · simp only [show ¬count.val < l.len.val from lt,_root_.dite_false]
    exact step value fun _ e => by cases same e; exact value

theorem step_returns {nm : Str} {d : Slice Std.U8} {e l names policy it back s ns} {k}
    (small : l.val.length * 64 ≤ Std.Usize.max) (few : l.val.length < 4294967296)
    (at_ : Before l k it) (seen : Seen l.val k s) (measured_ : Measured l names k ns) :
    Returns (walk_sections_loop.body nm d e l names policy it back s ns) := by
  have groups : s.groups.val.length ≤ k := by
    rw [← List.length_map (·.val),seen.groups (by omega)]
    exact (List.length_filter_le _ _).trans (by simp)
  have rows := seen.few
  unfold walk_sections_loop.body
  refine step (next_returns at_) fun r step_ => ?_
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,over⟩ | ⟨i,x,rfl,count,here,at'⟩ := next_ok at_ step_
  · dsimp only
    over a _a
    refine step finish_returns fun r _ => ?_
    obtain ⟨r,_⟩ := r
    refine step branch fun cf _ => ?_
    cases cf <;> through
  · have lt := (List.getElem?_eq_some_iff.mp here).1
    have is : x = l.val[k] := (List.getElem?_eq_some_iff.mp here).2.symm
    subst is
    refine step (by first | exact plus (by scalar_tac) | exact value) fun _ _ => ?_
    refine step prefetch_returns fun _ _ => ?_
    refine either (fun _ => ?_) (fun _ => ?_)
    on_goal 2 =>
      refine step value fun _ _ => step value fun _ _ => ?_
      refine either (fun _ => value) (fun _ => ?_)
    all_goals
      refine step value fun _ cast => ?_
      refine either (fun _ => by through) (fun inside => ?_)
      have inside : (l.val[k]).sh_name.val < names.val.length := by
        rw [← same cast] at inside
        have : ¬names.len.val ≤ (UScalar.cast .Usize (l.val[k]).sh_name : Std.Usize).val := inside
        rw [widened] at this
        exact Nat.lt_of_not_le this
      refine step value fun _ _ => ?_
      refine either (fun _ => by through) (fun _ => ?_)
      refine step value fun _ _ => step value fun _ _ => ?_
      refine either (fun _ => by through) (fun _ => ?_)
      refine step name_returns fun _ _ => ?_
      refine step (measure_returns measured_ lt inside) fun r _ => ?_
      obtain ⟨r,ns',back'⟩ := r
      refine step branch fun cf _ => ?_
      cases cf with
      | Break r => through
      | Continue u =>
        refine step (note_returns (by omega) (by omega) (by omega)) fun r _ => ?_
        obtain ⟨stop,s'⟩ := r
        refine either (fun _ => value) (fun _ => ?_)
        over ins _i
        through

theorem loop_returns {nm : Str} {d : Slice Std.U8} {e l names policy it back s ns}
    (one : OneExtra l.val) (small : l.val.length * 64 ≤ Std.Usize.max) (few : l.val.length < 4294967296)
    (short : names.val.length < 4294967295)
    (at_ : Before l 0 it) (seen : Seen l.val 0 s) (measured_ : Measured l names 0 ns) :
    Returns (walk_sections_loop it back nm d e l names policy s ns) := by
  unfold walk_sections_loop
  refine looped (fun a => ∃ k, Before l k a.1 ∧ Seen l.val k a.2.2.1 ∧ Measured l names k a.2.2.2 ∧
      ∀ (j : Nat) x, j < k → l.val[j]? = some x → Checked names x) (fun a => l.val.length - a.1.iter.i) ?_ ?_ _
    ⟨0,at_,seen,measured_,fun _ _ lt => by omega⟩
  · rintro ⟨it,back,s,ns⟩ ⟨k,at_,seen,measured_,_⟩
    exact step_returns small few at_ seen measured_
  · rintro ⟨it,back,s,ns⟩ y ⟨k,at_,seen,measured_,old⟩ run
    obtain ⟨it1,b1,s1,n1,e1,lt,at',seen',old'⟩ | ⟨_,e1,_⟩ := steps_ok one at_ seen old run
    · obtain ⟨it2,b2,s2,n2,e2,_,_,measured'⟩ | ⟨_,e2,_⟩ := step_refuses short at_ measured_ run
      · cases e1
        cases e2
        refine ⟨⟨k+1,at',seen',measured',old'⟩,?_⟩
        dsimp only at at_ at' ⊢
        rw [at_.1,at'.1]
        dsimp only
        omega
      · cases e1.symm.trans e2
    · cases e1

omit [Calls σ] [Quiet σ] in
theorem walk_returns {storage} {nm : Str} {headers policy}
    (one : OneExtra headers.sections.val) (small : headers.sections.val.length * 64 ≤ Std.Usize.max)
    (few : headers.sections.val.length < 4294967296) (short : headers.shstrtab.val.length < 4294967295) :
    Returns (walk_sections (σ := σ) storage nm headers policy) := by
  unfold walk_sections
  over a _a
  over b _b
  over c _c
  refine step value fun d blank => ?_
  refine step ?_ fun r new_ => ?_
  · unfold NameScan.new
    refine step value fun _ _ => either (fun _ => by through) (fun _ => value)
  obtain ⟨r,_⟩ := r
  obtain ⟨m,rfl,measured_⟩ := measured_new (by
    simp only [bald_input_storage.LinkStorage.slice_zeroed] at blank
    rw [← same blank]
    simp) new_
  refine step ⟨_,rfl⟩ fun cf go => ?_
  obtain ⟨cf,_⟩ := cf
  simp only [core.result.Result.Insts.CoreOpsTry.branch_mut] at go
  cases (same go)
  refine step value fun it first => ?_
  cases same first
  refine step value fun it start => ?_
  cases same start
  exact loop_returns one small few short ⟨rfl,rfl⟩
    (by constructor <;> intros <;> first | omega | contradiction | simp [alloc.vec.Vec.new]) measured_

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem next_mut_returns {T : Type} {it : core.slice.iter.IterMut T} : Returns (core.slice.iter.IteratorIterMut.next it) := by
  unfold core.slice.iter.IteratorIterMut.next
  split <;> exact value

omit [Calls σ] [Quiet σ] in
theorem repair_returns {storage} {l : Slice Shdr} : Returns (bald_input_parse_tables.normalize.normalize_section_alignments (σ := σ) storage l) := by
  unfold bald_input_parse_tables.normalize.normalize_section_alignments
  refine step value fun c copy => ?_
  cases same copy
  refine step value fun i iter => ?_
  cases same iter
  refine step ?_ fun _ _ => value
  unfold bald_input_parse_tables.normalize.normalize_section_alignments_loop
  refine looped (fun p => ∃ k, p.1.i = k ∧ Repairs l.val k p.2 ∧ p.1.slice.val = l.val) (fun p => l.val.length - p.1.i) ?_ ?_ _
    ⟨0,rfl,fun im len => ⟨len,fun j => ⟨by omega,fun _ => rfl⟩⟩,rfl⟩
  · rintro ⟨it,back⟩ _
    unfold bald_input_parse_tables.normalize.normalize_section_alignments_loop.body
    refine step next_mut_returns fun r _ => ?_
    obtain ⟨o,it',back'⟩ := r
    cases o with
    | none => exact value
    | some x => exact step value fun _ _ => step value fun _ _ => value
  · rintro ⟨it,back⟩ y ⟨k,at_,seen,cur⟩ run
    obtain ⟨it',back',e,at',lt,cur',rest⟩ | ⟨_,e,_⟩ := repair_step at_ seen cur run
    · cases e
      refine ⟨⟨k+1,at',rest,cur'⟩,?_⟩
      dsimp only at at_ ⊢
      omega
    · cases e

omit [Calls σ] [Quiet σ] in
theorem scan_sections_returns {storage} {nm : Str} {headers policy}
    (one : OneExtra headers.sections.val) (small : headers.sections.val.length * 64 ≤ Std.Usize.max)
    (few : headers.sections.val.length < 4294967296) (short : headers.shstrtab.val.length < 4294967295) :
    Returns (scan_sections (σ := σ) storage nm headers policy) := by
  unfold scan_sections
  refine step (walk_returns one small few short) fun r walk => ?_
  refine step branch fun cf go => ?_
  cases cf with
  | Break _ => through
  | Continue v =>
    refine step (by split <;> exact value) fun p e => ?_
    obtain ⟨v',again⟩ := p
    refine either (fun _ => ?_) (fun _ => value)
    refine step repair_returns fun l norm => ?_
    have all := repaired_ok norm
    have len := all.length_eq
    have one' : OneExtra l.val := by
      have back {i : Nat} {y} (h : l.val[i]? = some y) :
          ∃ x, headers.sections.val[i]? = some x ∧ y.sh_type = x.sh_type := by
        obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
        have lt' : i < headers.sections.val.length := by rw [all.length_eq]; exact lt
        refine ⟨_,List.getElem?_eq_getElem lt',?_⟩
        have := (List.forall₂_iff_get.mp all).2 i lt' lt
        unfold Repaired at this
        simp only [List.get_eq_getElem] at this
        rw [this]
      intro i j x y a b c d
      obtain ⟨x',a,ea⟩ := back a
      obtain ⟨y',b,eb⟩ := back b
      exact one i j x' y' a b (ea ▸ c) (eb ▸ d)
    exact step (walk_returns one' (by dsimp only; omega) (by dsimp only; omega) short) fun _ _ => value

end bald_input_parse
