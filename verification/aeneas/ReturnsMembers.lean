import ReturnsCopies

/-! The estimate of what the sections of each group add to the output returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_elf_abi (Shdr)
open bald_input_types (SectionId ComdatGroup)
open bald_section_class (SectionClass)
variable {σ : Type} [Foreign σ]

@[step]
theorem copied_ok (c : SectionClass) : Std.WP.spec (SectionClass.copied c) fun _ => True := by
  unfold SectionClass.copied SectionClass.COPIED
  step*

/-- The bits of all sections are there. -/
def Bits (sections : Slice Shdr) (seen : Slice Std.U64) : Prop := sections.val.length ≤ seen.val.length * 64

theorem member_step {sections : Slice Shdr} {classes : Slice SectionClass} {it seen total}
    (bits : Bits sections seen)
    (sized : classes.val.length = sections.val.length) (inside : ∀ id ∈ it.slice.val, id.val < sections.val.length) :
    Std.WP.spec (bald_input_groups.member_bytes_loop.body sections classes it seen total) fun r =>
      match r with
      | .cont (it',seen',_) => it'.slice = it.slice ∧ it.i < it.slice.val.length ∧ it'.i = it.i+1 ∧ Bits sections seen'
      | .done (_,seen') => Bits sections seen' := by
  unfold bald_input_groups.member_bytes_loop.body
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i lt
    have here := inside _ (List.getElem_mem (h := lt))
    have lt' : it.i < it.slice.val.length := lt
    unfold Bits at *
    simp only [bald_input_types.SectionId.index]
    step*
    all_goals simp_all [lift]
  · step*

/-- A loop with a specification for each step returns, and its result has the property. -/
theorem looped_ok {α β : Type} {body : α → Result (ControlFlow α β)} {Inv : α → Prop} {left : α → Nat} {Post : β → Prop}
    (each_ : ∀ x, Inv x → Std.WP.spec (body x) fun r =>
      match r with
      | .cont y => Inv y ∧ left y < left x
      | .done z => Post z) {x} (inv : Inv x) : Std.WP.spec (loop body x) Post := by
  have run (x) (inv : Inv x) : ∃ r, body x = ok r ∧ match r with | .cont y => Inv y ∧ left y < left x | .done z => Post z := by
    have ok_ := each_ x inv
    obtain ⟨r,eq⟩ := specified ok_
    rw [eq] at ok_
    exact ⟨r,eq,by simpa using ok_⟩
  obtain ⟨z,eq⟩ := looped Inv left (fun x inv => by obtain ⟨r,eq,_⟩ := run x inv; exact ⟨r,eq⟩) (fun x y inv eq => by
    obtain ⟨r,eq',post⟩ := run x inv
    cases same (eq.symm.trans eq')
    exact post) x inv
  rw [eq]
  refine (Std.WP.spec_ok z).mpr (loop_ok Inv left Post (fun x y inv eq => ?_) (fun x z inv eq => ?_) x z inv eq)
  all_goals
    obtain ⟨r,eq',post⟩ := run x inv
    cases same (eq.symm.trans eq')
    exact post

@[step]
theorem members_ok {sections : Slice Shdr} {classes : Slice SectionClass} {members : Slice SectionId} {seen}
    (bits : Bits sections seen) (sized : classes.val.length = sections.val.length)
    (inside : ∀ id ∈ members.val, id.val < sections.val.length) :
    Std.WP.spec (bald_input_groups.member_bytes sections classes members seen) fun r => Bits sections r.2 := by
  unfold bald_input_groups.member_bytes SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter bald_input_groups.member_bytes_loop
  step*
  refine looped_ok (Inv := fun x => x.1.slice = members ∧ Bits sections x.2.1) (left := fun x => members.val.length - x.1.i) ?_ ?_
  · rintro ⟨it,seen,total⟩ ⟨rfl,bits⟩
    refine Std.WP.spec_mono (member_step bits sized inside) fun r post => ?_
    split at post
    · obtain ⟨a,b,c,d⟩ := post
      exact ⟨⟨a,d⟩,by dsimp only at *; omega⟩
    · exact post
  · exact ⟨rfl,bits⟩

theorem group_step {sections : Slice Shdr} {classes : Slice SectionClass} {groups : Slice ComdatGroup} {it k bytes} {seen : alloc.vec.Vec Std.U64}
    (at_ : Before groups k it) (bits : sections.val.length ≤ seen.val.length * 64) (rows : bytes.val.length = groups.val.length)
    (sized : classes.val.length = sections.val.length) (inside : ∀ g ∈ groups.val, ∀ id ∈ g.members.val, id.val < sections.val.length) :
    Std.WP.spec (bald_input_groups.comdat_group_bytes_loop.body sections classes it bytes seen) fun r =>
      match r with
      | .cont (it',bytes',seen') => k < groups.val.length ∧ Before groups (k+1) it' ∧ bytes'.val.length = groups.val.length ∧
          sections.val.length ≤ seen'.val.length * 64
      | .done _ => True := by
  unfold bald_input_groups.comdat_group_bytes_loop.body
  obtain ⟨r,next⟩ := next_returns at_
  rw [next]
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,g,rfl,pos,here,at'⟩ := next_ok at_ next
  · simp
  · have mem := inside g (List.mem_of_getElem? here)
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have bits' : Bits sections (alloc.vec.Vec.deref_mut seen).1 := bits
    simp only [lift]
    simp only [alloc.vec.Vec.deref_mut] at bits' ⊢
    step*
    exact ⟨lt,at',by rw [s2_post]; simpa using rows,total_post⟩

theorem group_bytes_ok {storage} {sections : Slice Shdr} {classes : Slice SectionClass} {groups : Slice ComdatGroup}
    (sized : classes.val.length = sections.val.length) (inside : ∀ g ∈ groups.val, ∀ id ∈ g.members.val, id.val < sections.val.length) :
    Std.WP.spec (bald_input_groups.comdat_group_bytes (σ := σ) storage sections classes groups) fun _ => True := by
  unfold bald_input_groups.comdat_group_bytes
  simp only [core.slice.Slice.is_empty,bald_input_storage.LinkStorage.slice,bald_input_groups.comdat_group_bytes_loop]
  step*
  refine Std.WP.spec_bind (Pₘ := fun x => x = ⟨groups,0⟩) ((Std.WP.spec_ok _).mpr rfl) fun x e => ?_
  subst e
  refine Std.WP.spec_bind (Pₘ := fun x => x = ⟨⟨groups,0⟩,0#usize⟩) ((Std.WP.spec_ok _).mpr rfl) fun x e => ?_
  subst e
  refine looped_ok (Inv := fun x => ∃ k, Before groups k x.1 ∧ sections.val.length ≤ x.2.2.val.length * 64 ∧ x.2.1.val.length = groups.val.length)
    (left := fun x => groups.val.length - x.1.iter.i) ?_ ?_
  · rintro ⟨it,bytes,seen⟩ ⟨k,at_,bits,rows⟩
    refine Std.WP.spec_mono (group_step at_ bits rows sized inside) fun r post => ?_
    split at post
    · obtain ⟨a,b,c,d⟩ := post
      refine ⟨⟨k+1,b,d,c⟩,?_⟩
      dsimp only at *
      rw [at_.1,b.1]
      dsimp only
      omega
    · trivial
  · refine ⟨0,⟨rfl,rfl⟩,?_,by simp⟩
    have wide := le_smul_ceilDiv (a := 64) (b := sections.val.length) (by omega)
    have count : seen.val.length = sections.val.length ⌈/⌉ 64 := by
      rw [seen_post,List.length_replicate,i2_post]
      rfl
    dsimp only
    rw [count]
    simp only [smul_eq_mul] at wide
    omega

omit [Foreign σ] in
/-- The members of the groups of an object are sections. -/
theorem comdats_inside [Foreign σ] [Calls σ] (ids_ : Ids σ) {o : bald_input_parse_groups.Object (σ := σ)} {ids : Slice SectionId} {record ct}
    (few : o.headers.sections.val.length < 4294967296)
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok false)
    (h : bald_input_parse_groups.comdat_tables o ids record = ok (.Ok ct)) :
    ∀ g ∈ ct.groups.val, ∀ id ∈ g.members.val, id.val < o.headers.sections.val.length := by
  intro g mem id member
  obtain ⟨_,empty⟩ | ⟨ps,words,kept,_,_,each_⟩ := comdats_read gnu h
  · rw [empty] at mem
    cases mem
  · obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨n,row,_,run⟩ := (List.forall₂_iff_get.mp each_).2 i (by rw [each_.length_eq]; exact lt) lt
    obtain ⟨_,_,w,_,_,_,keep⟩ := read_group_ok ids_ few run
    have : id.val ∈ (w.val.drop 1).map (·.val) := by
      rw [← keep.members]
      exact List.mem_map_of_mem member
    obtain ⟨v,there,eq⟩ := List.mem_map.mp this
    rw [← eq]
    exact (keep.inside v there).2

/-! `standalone` asks for the measured name of each section. -/

/-- `all` over the numbered elements of a slice returns if the test does and keeps what it captured. -/
theorem all_returns {T P : Type} {pred : core.ops.function.FnMut P (Std.Usize × T) Bool} {l : Slice T} {p : P}
    (h : ∀ (i : Std.Usize) x, i.val < l.val.length → Std.WP.spec (pred.call_mut p (i,x)) fun r => r.2 = p) {k it} (at_ : Before l k it) :
    Returns (core.iter.traits.iterator.Iterator.all.default
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter T)) pred it p) := by
  unfold core.iter.traits.iterator.Iterator.all.default
  refine step ?_ fun _ _ => value
  unfold core.iter.traits.iterator.Iterator.find.default
  refine specified (p := fun _ => True) (looped_ok (Inv := fun x => (∃ k, Before l k x.1) ∧ x.2 = p) (left := fun x => l.val.length - x.1.iter.i)
    ?_ ⟨⟨k,at_⟩,rfl⟩)
  rintro ⟨it,q⟩ ⟨⟨k,at_⟩,rfl⟩
  dsimp only at at_ ⊢
  obtain ⟨r,next⟩ := next_returns at_
  obtain ⟨o,it'⟩ := r
  refine Std.WP.spec_bind (Pₘ := fun r => r = (o,it')) (by
    show Std.WP.spec (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it) _
    rw [next]; exact (Std.WP.spec_ok _).mpr rfl) fun r e => ?_
  subst e
  obtain ⟨rfl,_⟩ | ⟨i,x,rfl,pos,here,at'⟩ := next_ok at_ next
  · simp
  · have lt := (List.getElem?_eq_some_iff.mp here).1
    refine Std.WP.spec_bind (Pₘ := fun r => r.2 = q) ?_ fun r e => ?_
    · unfold core.ops.function.FnMut.negate
      refine Std.WP.spec_bind (h i x (by omega)) fun r e => ?_
      obtain ⟨_,_⟩ := r
      exact (Std.WP.spec_ok _).mpr e
    · obtain ⟨yes,q'⟩ := r
      dsimp only at e
      subst e
      dsimp only [Std.uncurry]
      split
      · simp
      · refine (Std.WP.spec_ok _).mpr ⟨⟨⟨k+1,at'⟩,rfl⟩,?_⟩
        dsimp only
        rw [at_.1,at'.1]
        dsimp only
        omega

variable [Calls σ] [Quiet σ]

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem group_flag : Returns bald_elf_types.SHF_GROUP := by
  unfold bald_elf_types.SHF_GROUP
  exact specified (p := fun _ => True) (by step*)

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem alloc_flag : Returns bald_elf_types.SHF_ALLOC := by
  unfold bald_elf_types.SHF_ALLOC
  exact specified (p := fun _ => True) (by step*)

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem code_flag : Returns bald_elf_types.SHF_EXECINSTR := by
  unfold bald_elf_types.SHF_EXECINSTR
  exact specified (p := fun _ => True) (by step*)

attribute [returns ↓] group_flag alloc_flag code_flag

omit [Foreign σ] [Calls σ] [Quiet σ] in
/-- Comparing a name with a text of the same length returns. -/
theorem compare_returns {n : Std.Usize} {l : Slice Std.U8} {a : Std.Array Std.U8 n} {s : Slice Std.U8} (long : l.len = n)
    (text : lift a.to_slice = ok s) : Returns (core.intrinsics.slice_prefix_mismatch l s n) := by
  cases same text
  refine specified (core.intrinsics.slice_prefix_mismatch.spec _ _ _ ?_ ?_)
  · rw [← long]; exact Nat.le_refl _
  · simp

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem get_prefix_returns {T : Type} {s : Slice T} {r} :
    Returns (core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T) s r) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get]
  split <;> exact value

local macro_rules | `(tactic| called) => `(tactic| exact compare_returns (by assumption) (by assumption))

/-- The name of a section returns if its length was measured. -/
theorem name_ok {lengths : Slice bald_input_types.SectionNameLength} {names : Slice Std.U8} {i : Std.Usize} {x : Shdr} (lt : i.val < lengths.val.length) :
    Returns (standalone.closure.Insts.CoreOpsFunctionFnPairUsizeShared4ShdrShared1SliceU8.call (σ := σ) (lengths,names) (i,x)) := by
  unfold standalone.closure.Insts.CoreOpsFunctionFnPairUsizeShared4ShdrShared1SliceU8.call bald_input_types.SectionNameLength.get
  dsimp only [Std.uncurry]
  refine step (slot_there lt) fun k _ => ?_
  refine step (either (fun _ => value) (fun some_ => ?_)) fun o _ => ?_
  · have : 1 ≤ k.val := by
      by_contra zero
      exact some_ (UScalar.eq_of_val_eq (by simp; omega))
    exact step (by first | exact minus (by simpa using this) | exact value) fun _ _ => step value fun _ _ => value
  · cases o with
    | none => exact Quiet.bald_input_name_c_str _ _
    | some n => exact step name_returns fun _ _ => step get_prefix_returns fun o _ => by cases o <;> exact value

/-- The test of one section. -/
abbrev test (lengths : Slice bald_input_types.SectionNameLength) (names : Slice Std.U8) (text i : Std.Usize) (x : Shdr) :=
  bald_input_facts.symbol_features.standalone_function.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3ShdrBool.call_mut
    (standalone.closure.Insts.CoreOpsFunctionFnPairUsizeShared4ShdrShared1SliceU8 (σ := σ)) ((lengths,names),text) (i,x)

theorem test_returns {lengths : Slice bald_input_types.SectionNameLength} {names : Slice Std.U8} {text i : Std.Usize} {x : Shdr}
    (lt : i.val < lengths.val.length) : Returns (test (σ := σ) lengths names text i x) := by
  have named := name_ok (σ := σ) (names := names) (x := x) lt
  unfold test bald_input_facts.symbol_features.standalone_function.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3ShdrBool.call_mut
  dsimp only [Std.uncurry,standalone.closure.Insts.CoreOpsFunctionFnPairUsizeShared4ShdrShared1SliceU8]
  through

omit [Quiet σ] in
theorem test_keeps {lengths : Slice bald_input_types.SectionNameLength} {names : Slice Std.U8} {text i : Std.Usize} {x : Shdr} {r}
    (h : test (σ := σ) lengths names text i x = ok r) : r.2 = ((lengths,names),text) := by
  unfold test bald_input_facts.symbol_features.standalone_function.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3ShdrBool.call_mut at h
  dsimp only [Std.uncurry] at h
  repeat' first
    | (cases same h; rfl)
    | (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    | (obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h)

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem contains_returns {s : Slice Std.U8} {x} : Returns (core.slice.Slice.contains core.cmp.PartialEqU8 s x) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => exact value
  | cons a l ih =>
    simp only [List.anyM]
    exact step value fun b _ => by cases b <;> first | exact ih | exact value

omit [Quiet σ] in
theorem code_returns {o c} : Returns (core.option.Option.is_some_and
    (bald_input_facts.symbol_features.standalone_function.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool
      (standalone.closure.Insts.CoreOpsFunctionFnPairUsizeShared4ShdrShared1SliceU8 (σ := σ))) o c) := by
  unfold core.option.Option.is_some_and
  cases o with
  | none => exact value
  | some x =>
    simp only [bald_input_facts.symbol_features.standalone_function.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool.call_once]
    through

local macro_rules | `(tactic| called) => `(tactic| exact contains_returns)
local macro_rules | `(tactic| called) => `(tactic| exact code_returns)

/-- `standalone` returns if there is a global and the name of each section was measured. -/
theorem standalone_returns {t : bald_input_parse_tables.SymbolTables (σ := σ)} {hs : bald_input_parse_tables.Headers}
    {lengths : Slice bald_input_types.SectionNameLength} {row} (some_ : t.first_global.val < t.symbols.val.length)
    (sized : lengths.val.length = hs.sections.val.length) : Returns (standalone (σ := σ) t hs lengths row) := by
  unfold standalone
  refine step (slot_there some_) fun x _ => ?_
  refine either (fun _ => ?_) (fun _ => value)
  refine step name_returns fun _ _ => step value fun _ _ => step get_prefix_returns fun o _ => ?_
  refine step (by cases o <;> exact value) fun s _ => ?_
  unfold bald_input_facts.symbol_features.standalone_function
  through
  rename_i _ iter _ enum
  cases same iter
  cases same enum
  exact all_returns (l := hs.sections) (fun i x lt => by
    obtain ⟨r,eq⟩ := test_returns (σ := σ) (lengths := lengths) (names := hs.shstrtab) (x := x) (by rw [sized]; exact lt)
    show Std.WP.spec (test (σ := σ) lengths hs.shstrtab _ i x) _
    rw [eq]
    exact (Std.WP.spec_ok _).mpr (test_keeps eq)) ⟨rfl,rfl⟩

#print axioms group_bytes_ok
#print axioms standalone_returns
end bald_input_parse
