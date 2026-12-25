import ReturnsSmall
import ReaderSlots
import GroupFill
import ParseSymbolErrors

/-! `classify_object` refuses only an object with a section that is placed in the order of one that does not exist. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_section_classify
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `SHF_LINK_ORDER` with a section number past the table. -/
def Unordered (sections : Slice Shdr) : Prop :=
  ∃ x ∈ sections.val, x.sh_flags &&& 0x80#u64 ≠ 0#u64 ∧ sections.val.length ≤ x.sh_link.val

theorem order_flag : bald_elf_types.SHF_LINK_ORDER = ok 0x80#u64 := by
  unfold bald_elf_types.SHF_LINK_ORDER; rfl

theorem unordered {sections : Slice Shdr} {i : Std.Usize} {x m n l} (at_ : Slice.index_usize sections i = ok x) (flag : bald_elf_types.SHF_LINK_ORDER = ok m)
    (masked : lift (x.sh_flags &&& m) = ok n) (yes : (n != 0#u64) = true) (cast_ : lift (UScalar.cast .Usize x.sh_link) = ok l)
    (past : l ≥ sections.len) : Unordered sections := by
  cases same (order_flag.symm.trans flag)
  cases same masked
  refine ⟨x,List.mem_of_getElem? (at_ok at_),by simpa using yes,?_⟩
  have : sections.len.val ≤ l.val := past
  rw [← same cast_,widened] at this
  exact this

open core.slice.iter (IterMut)
open core.iter.adapters.enumerate (Enumerate IteratorEnumerate.next_mut)
open bald_section_class (SectionClass)

/-- How a class is written back. -/
abbrev Back := SectionClass → Enumerate (IterMut SectionClass) → Enumerate (IterMut SectionClass)

/-- Writing back keeps the number of classes. -/
def Keeps (n : Nat) (back : Enumerate (IterMut SectionClass) → Enumerate (IterMut SectionClass)) : Prop :=
  ∀ e, e.iter.slice.val.length = n → (back e).iter.slice.val.length = n

/-- What one step of the loop says about its error and the number of classes. -/
def Classes (n : Nat) (sections : Slice Shdr) (hints : Slice Std.U32) (it : Enumerate (IterMut SectionClass)) {γ : Type} (hinter : γ) (sum : Summary) :
    ControlFlow (Enumerate (IterMut SectionClass) × (Enumerate (IterMut SectionClass) → Enumerate (IterMut SectionClass)) × γ × Slice Std.U32 × Summary)
      (core.result.Result Summary anyhow.Error × Slice Std.U32 × Enumerate (IterMut SectionClass)) → Prop
  | .cont y => y.1.iter.slice.val.length = n ∧ y.1.iter.i = it.iter.i + 1 ∧ it.iter.i < n ∧ y.1.count.val = it.count.val + 1 ∧ Keeps n y.2.1 ∧
      y.2.2.2.1.val.length = hints.val.length ∧ y.2.2.1 = hinter ∧ y.2.2.2.2.link_order_sections.val.length ≤ sum.link_order_sections.val.length + 1
  | .done z => (∀ e, z.1 = .Err e → Unordered sections) ∧ z.2.2.iter.slice.val.length = n ∧ z.2.1.val.length = hints.val.length

omit [Foreign σ] [Calls σ] in
/-- What the iterator gives. -/
theorem class_step {n : Nat} {it it' : Enumerate (IterMut SectionClass)} {o restore} (size : it.iter.slice.val.length = n)
    (h : IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut SectionClass) it = ok (o,it',restore)) :
    it'.iter.slice.val.length = n ∧ (∀ y, Keeps n fun e => restore e y) ∧
      (o = none ∨ ∃ x, o = some (it.count,x) ∧ it.iter.i < n ∧ it'.iter.i = it.iter.i + 1 ∧ it'.count.val = it.count.val + 1) := by
  have back_ : ∀ y, Keeps n fun e => restore e y := by
    simp only [IteratorEnumerate.next_mut,core.slice.iter.IteratorIterMut.next] at h
    split at h
    all_goals
      peel h with r first
      cases same first
      try peel h with m _m
      cases same h
      intro y e is
      cases y <;> simp [Slice.setAtNat,is]
  obtain ⟨rfl,_,is,_⟩ | ⟨x,rfl,lt,whole,at_,count,_⟩ := slot_step h
  · exact ⟨by rw [is]; exact size,back_,.inl rfl⟩
  · exact ⟨by rw [whole]; exact size,back_,.inr ⟨x,rfl,by omega,at_,count⟩⟩

omit [Foreign σ] [Calls σ] in
theorem index_mut_keeps {T : Type} {s : Slice T} {i} : Every (Slice.index_mut_usize s i) fun r => ∀ w, (r.2 w).val.length = s.val.length := by
  unfold Slice.index_mut_usize
  exact .step fun _ _ => .value fun w => by simp

set_option maxHeartbeats 4000000 in
omit [Calls σ] in
theorem range_step_tells {a b c slots tables e lz first nm sections names lengths hinter hints sum n} {it : Enumerate (IterMut SectionClass)} {back}
    (size : it.iter.slice.val.length = n) (keeps : Keeps n back) :
    Every (classify_range_loop.body (σ := σ) a b c slots tables e lz first nm sections names lengths it back hinter hints sum)
      (Classes n sections hints it hinter sum) := by
  unfold classify_range_loop.body
  refine Every.step fun p took => ?_
  obtain ⟨o,it',restore⟩ := p
  obtain ⟨size',kept,rfl | ⟨x,rfl,lt,at_,count⟩⟩ := class_step size took
  · exact .value ⟨nofun,keeps _ (kept none _ size'),rfl⟩
  have on (w : SectionClass) : Keeps n fun e => back (restore e (some (it.count,w))) := fun e is => keeps _ (kept _ e is)
  dsimp only [Std.uncurry]
  repeat' first
    | with_reducible refine Every.value ?_
    | (with_reducible_and_instances refine Every.next (Q := fun r : Summary × Enumerate (IterMut SectionClass) × Back =>
          r.2.1 = it' ∧ r.2.2 = (fun w e => restore e (some (it.count,w))) ∧ r.1.link_order_sections = sum.link_order_sections) ?_ ?_
       rotate_left
       rintro ⟨_,_,_⟩ ⟨rfl,rfl,_⟩)
    | (with_reducible_and_instances refine Every.next (Q := fun r : Summary × Back =>
          r.2 = (fun w e => restore e (some (it.count,w))) ∧ r.1.link_order_sections = sum.link_order_sections) ?_ ?_
       rotate_left
       rintro ⟨_,_⟩ ⟨rfl,_⟩)
    | (with_reducible_and_instances refine Every.next (Q := fun r : Summary => r.link_order_sections = sum.link_order_sections) ?_ fun _ _ => ?_)
    | (with_reducible_and_instances refine Every.next (Q := fun r : Bool × alloc.vec.Vec Std.U32 =>
          r.2.val.length ≤ sum.link_order_sections.val.length + 1) ?_ fun _ _ => ?_)
    | (with_reducible_and_instances refine Every.next (Q := fun r : Bool × Back =>
          r.2 = fun w e => restore e (some (it.count,w))) ?_ ?_
       rotate_left
       rintro ⟨_,_⟩ rfl)
    | with_reducible_and_instances refine Every.next (index_mut_keeps (s := hints)) fun _ _ => ?_
    | (with_reducible_and_instances refine Every.next (Q := fun r : Slice Std.U32 => r.val.length = hints.val.length) ?_ fun _ _ => ?_)
    | with_reducible_and_instances refine Every.step fun _ _ => ?_
    | with_reducible_and_instances refine Every.either (fun _ => ?_) (fun _ => ?_)
    | dsimp only [Aeneas.Std.uncurry]
    | split
  all_goals first
    | exact ⟨rfl,rfl,rfl⟩
    | exact ⟨rfl,rfl,‹Summary.link_order_sections _ = _›⟩
    | exact ⟨rfl,rfl⟩
    | (rw [push_is ‹_›,‹Summary.link_order_sections _ = _›]
       simp)
    | (rw [‹Summary.link_order_sections _ = _›]
       exact Nat.le_succ _)
    | exact fun _ up => by rw [(slot_ok up).2]; simp
    | exact ⟨size',at_,lt,count,on _,by first | rfl | assumption | exact (‹∀ w, ((_ : Std.U32 × (Std.U32 → Slice Std.U32)).2 w).val.length = _›) _,
        rfl,by first | assumption | exact Nat.le_succ _⟩
    | exact ⟨fun _ _ => unordered ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›,on _ _ size',by first | rfl | assumption⟩

/-- What holds for the value of a call holds for its result. -/
theorem kept_by {α : Type} {m : Result α} {P : α → Prop} {r} (h : Yields m P) (run : m = ok r) : P r := by
  obtain ⟨x,again,is⟩ := h
  exact same (again.symm.trans run) ▸ is

/-- What is assumed of the parallel classification of an object with 8192 sections or more: it refuses what the loop
refuses and keeps the number of classes. -/
structure Chunked (σ : Type) [Foreign σ] [Calls σ] : Prop where
  chunks : ∀ {par q per classes hints r}, classify_chunks (σ := σ) par q per classes hints = ok r →
    (∀ e, r.1 = .Err e → Unordered q.names.sections) ∧ r.2.1.val.length = classes.val.length

omit [Calls σ] in
theorem range_tells {q : Inputs (σ := σ)} {first classes hints} :
    Every (classify_range (σ := σ) q first classes hints) fun r =>
      (∀ e, r.1 = .Err e → Unordered q.names.sections) ∧ r.2.1.val.length = classes.val.length := by
  unfold classify_range
  refine .step fun sum _ => .step fun p opened => ?_
  cases same opened
  refine .step fun p counted => ?_
  cases same counted
  refine .next (Q := fun r => (∀ e, r.1 = .Err e → Unordered q.names.sections) ∧ r.2.2.iter.slice.val.length = classes.val.length) ?_ ?_
  · intro r run
    unfold classify_range_loop at run
    have post := loop_ok (fun p => p.1.iter.slice.val.length = classes.val.length ∧ Keeps classes.val.length p.2.1)
      (fun p => classes.val.length - p.1.iter.i) (fun z => (∀ e, z.1 = .Err e → Unordered q.names.sections) ∧ z.2.2.iter.slice.val.length = classes.val.length)
      ?_ ?_ _ _ ⟨rfl,fun _ is => is⟩ run
    · exact post
    · rintro ⟨it,back,o,hs,sum⟩ y ⟨size,keeps⟩ step
      obtain ⟨a,b,c,_,d,_⟩ := range_step_tells size keeps _ step
      refine ⟨⟨a,d⟩,?_⟩
      dsimp only at b c ⊢
      omega
    · rintro ⟨it,back,o,hs,sum⟩ z ⟨size,keeps⟩ step
      obtain ⟨a,b,_⟩ := range_step_tells size keeps _ step
      exact ⟨a,b⟩
  · rintro ⟨r,hs,e⟩ ⟨bad,size⟩
    exact .value ⟨bad,size⟩

omit [Calls σ] in
/-- There is a hint for each section if something gives hints. -/
theorem hints_size {storage : bald_input_storage.LinkStorage (σ := σ)} {b : Bool} {count : Std.Usize} {h}
    (made : (if b = true then bald_input_storage.LinkStorage.slice core.marker.CopyU32 storage count 0#u32
      else do let (h,_) ← lift (Array.to_slice_mut (Std.Array.empty Std.U32)); ok h) = ok h) : h.val.length = if b then count.val else 0 := by
  obtain ⟨yes,made⟩ | ⟨no,made⟩ := tested made
  · unfold bald_input_storage.LinkStorage.slice at made
    rw [← same made,yes]; simp
  · peel made with p open_
    cases same open_
    rw [← same made,ite_eq_right no]
    simp [Std.Array.empty]

/-- An error of `classify_object` has this reason, and otherwise there is a class for each section. -/
theorem classify_tells (chunked : Chunked σ) {par storage} {q : Object (σ := σ)} :
    Every (classify_object (σ := σ) par storage q) fun r =>
      (∀ e, r = .Err e → Unordered q.names.sections) ∧ ∀ c, r = .Ok c → c.classes.val.length = q.names.sections.val.length := by
  unfold classify_object
  refine .step fun none_ _ => .step fun classes made => ?_
  have size : classes.val.length = q.names.sections.val.length := by
    unfold bald_input_storage.LinkStorage.slice at made
    rw [← same made]; simp
  refine .step fun hinter _ => ?_
  refine .next (Q := fun h => h.val.length = if core.option.Option.is_some hinter then q.names.sections.val.length else 0) ?_ fun hints wide => ?_
  · exact fun h made => hints_size made
  refine .step fun gc _ => ?_
  refine .next (Q := fun r => (∀ e, r.1 = .Err e → Unordered q.names.sections) ∧ r.2.1.val.length = q.names.sections.val.length) ?_ ?_
  · unfold classify
    dsimp only
    refine .step fun b test => ?_
    have eq : q.names.sections.len = classes.len := UScalar.eq_of_val_eq size.symm
    rw [eq] at test
    simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not] at test
    cases same test
    refine .either (fun no => by simp at no) fun _ => ?_
    refine .step fun count counted => ?_
    refine .step fun b test => ?_
    have eq : hints.len = count := by
      refine UScalar.eq_of_val_eq ?_
      show hints.val.length = _
      rw [wide]
      obtain ⟨yes,counted⟩ | ⟨no,counted⟩ := tested counted
      · rw [← same counted,yes]; rfl
      · rw [← same counted,ite_eq_right no]; simp
    rw [eq] at test
    simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not] at test
    cases same test
    refine .either (fun no => by simp at no) fun _ => ?_
    refine .step fun o _ => ?_
    cases o with
    | none => exact fun r run => by have := range_tells _ run; exact ⟨this.1,this.2.trans size⟩
    | some per => exact fun r run => by have := chunked.chunks run; exact ⟨this.1,this.2.trans size⟩
  rintro ⟨r,cs,hs⟩ ⟨bad,size'⟩
  dsimp only [Std.uncurry] at bad size' ⊢
  refine .step fun cf go => ?_
  obtain ⟨sum,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · refine .next (Q := fun r => r.1.val.length = q.names.sections.val.length) ?_ ?_
    · refine .either (fun _ => ?_) fun _ => .value size'
      refine .step fun r marked => ?_
      have := kept_by stabs_yields marked
      obtain ⟨n,cs'⟩ := r
      exact .step fun _ _ => .value (this.trans size')
    · rintro ⟨cs',sum'⟩ size''
      exact .step fun _ _ => .value ⟨nofun,fun c is => by cases is; exact size''⟩
  · exact fun r left => ⟨fun _ _ => bad e rfl,fun c is => by rw [is] at left; exact (residual left).elim⟩

#print axioms classify_tells

theorem classify_sized (chunked : Chunked σ) {par storage} {q : Object (σ := σ)} {c} (h : classify_object (σ := σ) par storage q = ok (.Ok c)) :
    c.classes.val.length = q.names.sections.val.length := (classify_tells chunked _ h).2 _ rfl

omit [Foreign σ] [Calls σ] in
/-- This is one of the reasons in the list. -/
theorem unordered_malformed {b : ByteArray} {f : Relr.Elf.Objects.FileInfo} {l : Slice Shdr} (agree : Agree l.val f) (h : Unordered l) :
    LinkReference.Equivalence.Malformed b f := by
  obtain ⟨x,mem,flag,past⟩ := h
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨s,there,_,_,_,_,link,_,_,flags⟩ := agree.rows i x at_
  refine .order (Array.mem_of_getElem? there) (fun zero => flag (UScalar.eq_of_val_eq ?_)) (by rw [← agree.count]; omega)
  rw [← flags] at zero
  simpa using zero

end bald_input_parse
