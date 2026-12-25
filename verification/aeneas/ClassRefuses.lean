import ClassChunks

/-! `classify_object` refuses only an object with a section that is placed in the order of one that does not exist. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_section_classify
variable {σ : Type} [Foreign σ] [Calls σ]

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
theorem classify_tells {par storage} {q : Object (σ := σ)} :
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
    | none => exact fun r run => by have := range_tells _ run; exact ⟨this.1,this.2.1.trans size⟩
    | some per => exact fun r run => by have := chunks_tells _ run; exact ⟨this.1,this.2.trans size⟩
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

theorem classify_sized {par storage} {q : Object (σ := σ)} {c} (h : classify_object (σ := σ) par storage q = ok (.Ok c)) :
    c.classes.val.length = q.names.sections.val.length := (classify_tells _ h).2 _ rfl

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
