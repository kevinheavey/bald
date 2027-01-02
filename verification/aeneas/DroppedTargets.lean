import DroppedSites
/-! What the sites name that a link leaves out: definitions in sections of the kind SHF_EXCLUDE that aren't in the output. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_inputs AllPaths
set_option linter.unusedSimpArgs false
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DroppedSites
open bald_input_types (ObjectFile SectionRelocationId FileId SectionId SymbolId GlobalId)
open bald_layout_placement (Placement)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- Symbol `n` of file `f` is in a section with SHF_EXCLUDE that the output doesn't have. -/
def Out (files : Slice (ObjectFile (σ := σ))) (placements : Slice (Slice Placement)) (f : FileId) (n : Std.Usize) : Prop :=
  ∃ i file sec j header row place, FileId.index f = ok i ∧ Slice.index_usize files i = ok file ∧ ObjectFile.sym_real_section file n = ok (some sec) ∧ SectionId.index sec = ok j ∧
    Slice.index_usize file.sections j = ok header ∧ header.sh_flags &&& bald_elf_types.SHF_EXCLUDE ≠ 0#u64 ∧ Slice.index_usize placements i = ok row ∧ Slice.index_usize row j = ok place ∧
    place.out_sec = bald_layout_placement.DROPPED

/-- The link has this definition of symbol `n` of the file, which is a global one. -/
def Bound (res : bald_resolve_types.Resolution (σ := σ)) (o : ObjectFile (σ := σ)) (f : FileId) (n : Std.Usize) (d : bald_resolve_types.Definition) : Prop :=
  ∃ i row m id j g, FileId.index f = ok i ∧ alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice GlobalId)) res.file_globals i = ok row ∧ m.val = n.val - o.first_global.val ∧
    Slice.index_usize row m = ok id ∧ GlobalId.index id = ok j ∧ alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) res.globals j = ok g ∧ g.def = d

/-- The name has its definition in such a section. In GNU mode this also counts for the file's own definition if the link has none. -/
def Excluded (files : Slice (ObjectFile (σ := σ))) (placements : Slice (Slice Placement)) (f : FileId) (res : bald_resolve_types.Resolution (σ := σ)) (lld : Bool) (o : ObjectFile (σ := σ))
    (n : Std.Usize) : Prop :=
  o.first_global ≤ n ∧ ((∃ r m, Bound res o f n (.Section r) ∧ SymbolId.index r.sym = ok m ∧ Out files placements r.file m) ∨
    (lld = false ∧ (∃ x y, Bound res o f n (.Dynamic bald_resolve_types.DynamicSource.UNRESOLVED x y false)) ∧ Out files placements f n))

omit [ForeignCalls σ] in
theorem out_ (files : Slice (ObjectFile (σ := σ))) (placements : Slice (Slice Placement)) (f : FileId) (n : Std.Usize) :
    Every (bald_reloc_recovery.excluded.retain.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairFileIdUsizeBool.call_once (files,placements) (f,n)) fun b => b = true ↔ Out files placements f n := by
  unfold bald_reloc_recovery.excluded.retain.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairFileIdUsizeBool.call_once
  refine Every.step fun i e1 => Every.step fun file e2 => Every.step fun s e3 => ?_
  cases s with
  | none =>
    refine Every.value ⟨fun no => (by cases no),?_⟩
    rintro ⟨_,_,_,_,_,_,_,a,b,c,_⟩
    rw [e1,ok.injEq] at a; subst a
    rw [e2,ok.injEq] at b; subst b
    rw [e3] at c; simp at c
  | some sec =>
    simp only [core.option.Option.is_some_and]
    unfold bald_reloc_recovery.excluded.retain.closure.closure.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once
    refine Every.known e1 (Every.step fun j e4 => Every.known e2 (Every.step fun header e5 => Every.known rfl ?_))
    have less (h : ¬ header.sh_flags &&& bald_elf_types.SHF_EXCLUDE ≠ 0#u64) : ¬ Out files placements f n := by
      rintro ⟨_,_,_,_,_,_,_,a,b,c,d,e,g,_⟩
      rw [e1,ok.injEq] at a; subst a
      rw [e2,ok.injEq] at b; subst b
      rw [e3,ok.injEq,Option.some.injEq] at c; subst c
      rw [e4,ok.injEq] at d; subst d
      rw [e5,ok.injEq] at e; subst e
      exact h g
    refine Every.either (fun x => ?_) (fun x => Every.value ⟨fun no => (by cases no),fun no => absurd no (less (by simpa using x))⟩)
    refine Every.step fun row e6 => Every.step fun _ read => ?_
    obtain ⟨place,e7,rfl⟩ := target_read row j read
    unfold bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq
    refine Every.value ?_
    rw [decide_eq_true_iff]
    refine ⟨fun is => ⟨i,file,sec,j,header,row,place,e1,e2,e3,e4,e5,by simpa using x,e6,e7,is⟩,?_⟩
    rintro ⟨_,_,_,_,_,_,_,a,b,c,d,e,g,h,k,l⟩
    rw [e1,ok.injEq] at a; subst a
    rw [e2,ok.injEq] at b; subst b
    rw [e3,ok.injEq,Option.some.injEq] at c; subst c
    rw [e4,ok.injEq] at d; subst d
    rw [e6,ok.injEq] at h; subst h
    rw [e7,ok.injEq] at k; subst k
    exact l

omit [ForeignCalls σ] in
/-- What the test says of a symbol. -/
theorem excludes (files : Slice (ObjectFile (σ := σ))) (placements : Slice (Slice Placement)) (f : FileId) (res : bald_resolve_types.Resolution (σ := σ)) (lld : Bool) (o : ObjectFile (σ := σ)) (n : Std.Usize) :
    Every (bald_reloc_recovery.excluded.retain.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut (o,res,f,lld,files,placements) n) fun r =>
      r.2 = (o,res,f,lld,files,placements) ∧ (r.1 = false ↔ Excluded files placements f res lld o n) := by
  obtain ⟨i,e1⟩ : ∃ i, FileId.index f = ok i := ⟨_,rfl⟩
  unfold bald_reloc_recovery.excluded.retain.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
  refine Every.either (fun x => Every.value ⟨rfl,⟨fun no => (by cases no),fun h => absurd h.1 (by scalar_tac)⟩⟩) (fun x => ?_)
  refine Every.known e1 (Every.step fun row e3 => Every.step fun m e4 => Every.step fun id e5 => Every.step fun j e6 => Every.step fun g e7 => ?_)
  have mv : m.val = n.val - o.first_global.val := by
    obtain ⟨z,a,b,c⟩ := Straight.minusSize n o.first_global (by scalar_tac)
    first
    | (rw [a,ok.injEq] at e4; rw [← e4]; exact c)
    | (simp only [lift,b,ok.injEq] at e4; rw [← e4]; exact c)
  have one : ∀ d, Bound res o f n d ↔ g.def = d := by
    intro d
    refine ⟨?_,fun is => ⟨i,row,m,id,j,g,e1,e3,mv,e5,e6,e7,is⟩⟩
    rintro ⟨_,_,_,_,_,_,a,b,c,d,e,h,k⟩
    rw [e1,ok.injEq] at a; subst a
    rw [e3,ok.injEq] at b; subst b
    have c := UScalar.eq_of_val_eq (c.trans mv.symm); subst c
    rw [e5,ok.injEq] at d; subst d
    rw [e6,ok.injEq] at e; subst e
    rw [e7,ok.injEq] at h; subst h
    exact k
  have first : o.first_global ≤ n := by scalar_tac
  have none_ : (∀ r, g.def ≠ .Section r) → (lld = true ∨ ∀ x y, g.def ≠ .Dynamic bald_resolve_types.DynamicSource.UNRESOLVED x y false) → ¬ Excluded files placements f res lld o n := by
    rintro no no' ⟨_,⟨r,_,a,_⟩ | ⟨a,⟨x,y,b⟩,_⟩⟩
    · exact no r ((one _).1 a)
    · rcases no' with h | h
      · rw [h] at a; cases a
      · exact h x y ((one _).1 b)
  have quiet : ¬ Excluded files placements f res lld o n → Every (do
      let b1 ← core.option.Option.is_some_and bald_reloc_recovery.excluded.retain.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairFileIdUsizeBool none (files,placements)
      ok ((¬ b1 : Bool),((o,res,f,lld,files,placements) : bald_reloc_recovery.excluded.retain.closure))) fun r => r.2 = (o,res,f,lld,files,placements) ∧ (r.1 = false ↔ Excluded files placements f res lld o n) := by
    intro no
    exact Every.known rfl (Every.value ⟨rfl,fun h => (by simp at h),fun h => absurd h no⟩)
  have asks : ∀ (h : FileId) (m : Std.Usize), (Out files placements h m ↔ Excluded files placements f res lld o n) → Every (do
      let b1 ← core.option.Option.is_some_and bald_reloc_recovery.excluded.retain.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairFileIdUsizeBool (some (h,m)) (files,placements)
      ok ((¬ b1 : Bool),((o,res,f,lld,files,placements) : bald_reloc_recovery.excluded.retain.closure))) fun r => r.2 = (o,res,f,lld,files,placements) ∧ (r.1 = false ↔ Excluded files placements f res lld o n) := by
    intro h m is
    refine Every.step fun b run => Every.value ⟨rfl,?_⟩
    have := out_ files placements h m b run
    simp only at this
    rw [← is,← this]
    simp
  cases d : g.def with
  | Section r =>
    refine Every.step fun q e => ?_
    simp only at e
    obtain ⟨m',e8,rfl⟩ : ∃ m', SymbolId.index r.sym = ok m' ∧ q = some (r.file,m') := by
      cases k : SymbolId.index r.sym <;> rw [k] at e <;> simp at e
      exact ⟨_,rfl,e.symm⟩
    refine asks r.file m' ⟨fun h => ⟨first,.inl ⟨r,m',(one _).2 d,e8,h⟩⟩,?_⟩
    rintro ⟨_,⟨r',_,a,b,c⟩ | ⟨_,⟨x,y,b⟩,_⟩⟩
    · have := (one _).1 a
      rw [d,bald_resolve_types.Definition.Section.injEq] at this; subst this
      rw [e8,ok.injEq] at b; subst b
      exact c
    · have := (one _).1 b; rw [d] at this; cases this
  | Dynamic source x y weak =>
    have other : (weak = true ∨ lld = true ∨ source ≠ bald_resolve_types.DynamicSource.UNRESOLVED) → ¬ Excluded files placements f res lld o n := by
      intro h
      refine none_ (by simp [d]) ?_
      rcases h with h | h | h
      · right; intro x' y' no; rw [d] at no; cases no; cases h
      · exact .inl h
      · right; intro x' y' no; rw [d] at no; cases no; exact h rfl
    cases weak with
    | true => exact Every.known rfl (quiet (other (.inl rfl)))
    | false =>
      cases lld with
      | true => exact Every.known rfl (quiet (other (.inr (.inl rfl))))
      | false =>
        by_cases u : source = bald_resolve_types.DynamicSource.UNRESOLVED
        · refine Every.known (x := some (f,n)) (by simp [bald_resolve_types.DynamicSource.Insts.CoreCmpPartialEqDynamicSource.eq,u]) ?_
          refine asks f n ⟨fun h => ⟨first,.inr ⟨rfl,⟨x,y,(one _).2 (by rw [d,u])⟩,h⟩⟩,?_⟩
          rintro ⟨_,⟨r',_,a,_⟩ | ⟨_,_,c⟩⟩
          · have := (one _).1 a; rw [d] at this; cases this
          · exact c
        · refine Every.known (x := none) (by simp [bald_resolve_types.DynamicSource.Insts.CoreCmpPartialEqDynamicSource.eq,u]) ?_
          exact quiet (other (.inr (.inr u)))
  | _ => exact Every.known rfl (quiet (none_ (by simp [d]) (.inr (by simp [d]))))

/-- **`excluded::retain` leaves out exactly the sites that name something in a section with SHF_EXCLUDE that the output doesn't have.** -/
theorem excluded (files : Slice (ObjectFile (σ := σ))) (placements : Slice (Slice Placement)) (f : FileId) (res : bald_resolve_types.Resolution (σ := σ)) (lld : Bool)
    (sites : alloc.vec.Vec SectionRelocationId) :
    Every (bald_reloc_recovery.excluded.retain files placements f res lld sites) fun r => r.1 = .Ok () →
      ∃ i o, FileId.index f = ok i ∧ Slice.index_usize files i = ok o ∧ Leaves o (Excluded files placements f res lld o) sites.val r.2.val := by
  unfold bald_reloc_recovery.excluded.retain
  refine Every.step fun i e1 => Every.step fun o e2 => fun _ run fine => ⟨i,o,e1,e2,?_⟩
  exact leaves (fun n => excludes files placements f res lld o n) _ run fine
#print axioms excluded
end DroppedSites
