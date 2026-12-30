import GrownStorage

/-! What becomes of each name with tentative storage, before the names that a weak definition interrupted get their sizes again. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_resolve_dso_commons
open bald_dso_definitions (DsoSym)
open bald_dynamic (SharedObject)
open bald_resolve_types (Global Definition PositionalHistory DynamicSource)
open bald_input_types (GlobalId)
open bald_version_script (VersionScript)
open GrownEvents
open ForLoops (over over_early left numbered reads reads_numbered)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The first library with the name, and its definition. -/
def provider (defs : SharedObject (σ := σ) → Option DsoSym) (us : List (SharedObject (σ := σ))) : Option (Nat × DsoSym) :=
  us.zipIdx.findSome? fun x => (defs x.1).map (x.2,·)

/-- The version script neither hides the name nor spells it out. -/
def Allows (script : Option (VersionScript (σ := σ))) (n : Slice Std.U8) : Prop :=
  script = none ∨ ∃ s v, script = some s ∧ s.classify n = ok (some v) ∧ s.lists n = ok false

/-- Storage of this size gives way to the definition `d` of library `k`: the first one, large enough and with a value. -/
structure Takes (defs : SharedObject (σ := σ) → Option DsoSym) (us : List (SharedObject (σ := σ))) (script : Option (VersionScript (σ := σ))) (n : Slice Std.U8) (size k : Nat)
    (d : DsoSym) : Prop where
  first : provider defs us = some (k,d)
  fits : size ≤ d.size.val
  valued : ∃ u, us[k]? = some u ∧ u.displaces_common d = ok true
  allowed : Allows script n

/-- The type of an imported variable. -/
def importType (d : DsoSym) : Std.U8 := if d.sym_type = 0#u8 then 1#u8 else if d.sym_type = 10#u8 then 2#u8 else d.sym_type

/-- Who asks for a name that the output takes from a library: an earlier strong reference, or else the output itself (`StrongReference::Expression`). -/
def named (strong : Std.U32) : Std.U32 := if strong = 0#u32 then 2#u32 else strong

/-- `h` is what the loop makes of the name `g`. `free` says that no weak definition stood before the storage. -/
inductive Settled (defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym) (aligns : SharedObject (σ := σ) → DsoSym → Nat) (us : List (SharedObject (σ := σ)))
    (script : Option (VersionScript (σ := σ))) (free : Prop) (n : Slice Std.U8) (g : Global (σ := σ)) : Global (σ := σ) → Prop
  | other : (∀ s a, g.def ≠ .Common s a) → Settled defs aligns us script free n g g
  | storage {s a s' a'} : g.def = .Common s a → a'.val = grownAlign (defs n) aligns us a.val → (free → s'.val = grownSize (defs n) us s.val) → (¬free → s' = s) →
      (free → g.visibility = 0#u8 → ∀ k d, ¬Takes (defs n) us script n s.val k d) → Settled defs aligns us script free n g {g with «def» := .Common s' a'}
  | given {s a k d} {source : Std.U32} : free → g.def = .Common s a → g.visibility = 0#u8 → Takes (defs n) us script n s.val k d → source.val = k+1 →
      Settled defs aligns us script free n g {g with strong := named g.strong, «def» := .Dynamic source (importType d) d.size false, rank := 0#u8}

theorem provider_exact {defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym} {aligns} (told : Told defs aligns) {n : Slice Std.U8} {us : Slice (SharedObject (σ := σ))} {o it}
    (ran : core.iter.traits.iterator.Iterator.find_map.default (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter (SharedObject (σ := σ))))
      lld.grow.closure_3.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared9SharedObjectOptionPairUsizeShared11Shared12DsoSym ⟨⟨us,0⟩,0#usize⟩ n = ok (o,it)) :
    o.map (fun p => (p.1.val,p.2)) = provider (defs n) us.val := by
  unfold core.iter.traits.iterator.Iterator.find_map.default at ran
  refine over_early (rem := numbered) (inv := fun seen (c : lld.grow.closure_3) => c = n ∧ seen.findSome? (fun x => (defs n x.1).map (x.2,·)) = none)
    (post := fun r => r.1.map (fun p => (p.1.val,p.2)) = provider (defs n) us.val) ran ⟨rfl,rfl⟩ ?_
  rintro seen jt c r cut ⟨rfl,none_⟩ run
  obtain ⟨⟨x,jt'⟩,took,run⟩ := bound run
  have step := reads_numbered _ _ _ took
  cases x with
  | none => cases same run; exact .inl ⟨step,fun h => by simpa [provider,numbered,left] using h.2.symm⟩
  | some p =>
    obtain ⟨k,u⟩ := p
    obtain ⟨⟨y,c'⟩,call,run⟩ := bound run
    unfold lld.grow.closure_3.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared9SharedObjectOptionPairUsizeShared11Shared12DsoSym at call
    dsimp only at call
    unfold lld.grow.closure_3.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared9SharedObjectOptionPairUsizeShared11Shared12DsoSym.call_mut at call
    obtain ⟨d,def_,call⟩ := bound call
    cases same (def_.symm.trans (told.definition c u))
    cases is : defs c u with
    | none =>
      rw [is] at call
      obtain ⟨rfl,rfl⟩ : none = y ∧ c = c' := by simpa [core.option.Try.branch,core.option.FromResidual.from_residual] using call
      cases same run
      exact ⟨_,step,rfl,by rw [List.findSome?_append,none_]; simp [is]⟩
    | some d =>
      rw [is] at call
      obtain ⟨rfl,rfl⟩ : some (k,d) = y ∧ c = c' := by simpa [core.option.Try.branch] using call
      cases same run
      refine .inr ?_
      have : us.val.zipIdx = seen ++ (u,k.val) :: numbered jt' := by
        rw [← step,← cut]; simp [numbered,left]
      rw [provider,this,List.findSome?_append,none_]
      simp [is]

/-- The name had storage, and a library has it now. -/
def Gave (g g' : Global (σ := σ)) : Prop := (∃ s a, g.def = .Common s a) ∧ ∃ w x y z, g'.def = .Dynamic w x y z

private theorem allows_exact {script : Option (VersionScript (σ := σ))} {n b}
    (run : core.option.Option.is_none_or lld.grow.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared9VersionScriptBool script n = ok b) : Allows script n ↔ b = true := by
  cases script with
  | none => cases same run; simp [Allows]
  | some s =>
    have run : lld.grow.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared9VersionScriptBool.call_once n s = ok b := run
    unfold lld.grow.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared9VersionScriptBool.call_once at run
    obtain ⟨o,cl,run⟩ := bound run
    cases o with
    | none =>
      cases same run
      simp [Allows,cl]
    | some v =>
      obtain ⟨b1,li,run⟩ := bound (show (do let b1 ← s.lists n; ok (¬b1)) = ok b from run)
      cases same run
      simp [Allows,cl,li]

omit [Calls σ] in
private theorem fits_exact {us : Slice (SharedObject (σ := σ))} {size : Std.U64} {o o' : Option (Std.Usize × DsoSym)}
    (run : core.option.Option.filter lld.grow.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared15PairUsizeShared9Shared10DsoSymBool o (size,us) = ok o') :
    (o' = none ∧ ∀ k d, o = some (k,d) → ¬(size.val ≤ d.size.val ∧ ∃ u, us.val[k.val]? = some u ∧ u.displaces_common d = ok true)) ∨
      ∃ k d, o' = some (k,d) ∧ o = some (k,d) ∧ size.val ≤ d.size.val ∧ ∃ u, us.val[k.val]? = some u ∧ u.displaces_common d = ok true := by
  cases o with
  | none => cases same run; exact .inl ⟨rfl,fun _ _ h => by cases h⟩
  | some p =>
    obtain ⟨k,d⟩ := p
    obtain ⟨b,call,run⟩ := bound run
    have call : lld.grow.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared15PairUsizeShared9Shared10DsoSymBool.call_once (size,us) (k,d) = ok b := call
    unfold lld.grow.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared15PairUsizeShared9Shared10DsoSymBool.call_once at call
    replace call : (if d.size ≥ size then (do let so ← us.index_usize k; so.displaces_common d) else ok false) = ok b := call
    have fine : b = true ↔ size.val ≤ d.size.val ∧ ∃ u, us.val[k.val]? = some u ∧ u.displaces_common d = ok true := by
      by_cases le : d.size ≥ size
      · rw [ite_eq_left le] at call
        obtain ⟨u,at_,call⟩ := bound call
        have at_ : us.val[k.val]? = some u := by
          unfold Slice.index_usize at at_
          split at at_ <;> simp_all
        rw [at_]
        constructor
        · rintro rfl; exact ⟨by scalar_tac,u,rfl,call⟩
        · rintro ⟨_,w,is,yes⟩
          cases Option.some.inj is
          exact same (call.symm.trans yes)
      · rw [ite_eq_right le] at call
        cases same call
        exact ⟨fun h => (by cases h),fun h => absurd h.1 (by scalar_tac)⟩
    cases b with
    | false => cases same run; exact .inl ⟨rfl,fun k' d' h => by cases h; exact fun yes => by cases fine.mpr yes⟩
    | true => cases same run; exact .inr ⟨k,d,rfl,rfl,fine.mp rfl⟩

private theorem import_exact {d : DsoSym} {t} (run : (if d.sym_type = bald_elf_types.STT_NOTYPE then ok bald_elf_types.STT_OBJECT else d.import_type) = ok t) : t = importType d := by
  unfold importType
  simp only [DsoSym.import_type,bald_elf_types.STT_NOTYPE,bald_elf_types.STT_OBJECT,bald_elf_types.STT_GNU_IFUNC,bald_elf_types.STT_FUNC] at run
  split at run
  · rename_i h; rw [ite_eq_left h]; exact (same run).symm
  · rename_i h
    rw [ite_eq_right h]
    split at run
    · rename_i h; rw [ite_eq_left h]; exact (same run).symm
    · rename_i h; rw [ite_eq_right h]; exact (same run).symm

/-- One round of the loop, for the name with the number `i`. The map `m` has the events of the interrupted names. -/
def Round (defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym) (aligns : SharedObject (σ := σ) → DsoSym → Nat) (us : List (SharedObject (σ := σ)))
    (ranks : Slice Std.Usize) (script : Option (VersionScript (σ := σ))) (i : Std.Usize) (id_ : GlobalId) (v : List (Global (σ := σ))) (m : Events) (gave : List GlobalId)
    (v' : List (Global (σ := σ))) (m' : Events) (gave' : List GlobalId) : Prop :=
  ∃ g n g', v[i.val]? = some g ∧ bald_resolve_types.Global.impl.name g = ok n ∧ v' = v.set i.val g' ∧ Settled defs aligns us script (heard m id_ = none) n g g' ∧ Once m' ∧
    (∀ k, k ≠ id_ → heard m' k = heard m k) ∧ (heard m id_ = none → heard m' id_ = none) ∧
    (∀ l, heard m id_ = some l → ((∀ s a, g.def ≠ .Common s a) → heard m' id_ = some l) ∧
      ∀ s a, g.def = .Common s a → ∃ l', heard m' id_ = some (l++l') ∧ l'.map view = us.zipIdx.filterMap (libraryEvent (defs n) ranks)) ∧
    (Gave g g' ∧ gave' = gave ++ [id_] ∨ ¬Gave g g' ∧ gave' = gave)

-- With overflow checks these also test that the number fits.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem number {i : Std.Usize} {id_} (run : GlobalId.from_usize_unchecked i = ok id_) : id_ = UScalar.cast .U32 i := by
  unfold GlobalId.from_usize_unchecked at run
  first
  | exact (by simpa [lift] using run : UScalar.cast .U32 i = id_).symm
  | (obtain ⟨_,_,run⟩ := bound run; exact (by simpa [lift] using run : UScalar.cast .U32 i = id_).symm)
  | (obtain ⟨_,_,run⟩ := bound run; obtain ⟨_,_,run⟩ := bound run; exact (by simpa [lift] using run : UScalar.cast .U32 i = id_).symm)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem library_number {i : Std.Usize} {id_} (run : bald_input_types.DsoId.from_usize_unchecked i = ok id_) : id_ = UScalar.cast .U32 i := by
  unfold bald_input_types.DsoId.from_usize_unchecked at run
  first
  | exact (by simpa [lift] using run : UScalar.cast .U32 i = id_).symm
  | (obtain ⟨_,_,run⟩ := bound run; exact (by simpa [lift] using run : UScalar.cast .U32 i = id_).symm)
  | (obtain ⟨_,_,run⟩ := bound run; obtain ⟨_,_,run⟩ := bound run; exact (by simpa [lift] using run : UScalar.cast .U32 i = id_).symm)

-- Each overflow mode has one of these.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem provided {d : bald_input_types.DsoId} {source} (run : DynamicSource.provider d = ok source) :
    (d : Std.U32) + 1#u32 = ok source ∨ Std.U32.wrapping_add d 1#u32 = source := by
  unfold DynamicSource.provider at run
  first
  | exact .inr (by simpa [bald_input_types.DsoId.get,lift] using run)
  | exact .inl (by simpa [bald_input_types.DsoId.get,lift] using run)
  | (obtain ⟨x,_,run⟩ := bound run; exact .inl (by simpa [bald_input_types.DsoId.get,lift] using run))
  | (obtain ⟨x,is,run⟩ := bound run; obtain ⟨_,_,run⟩ := bound run; cases same is; exact .inl (by simpa [bald_input_types.DsoId.get,lift] using run))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
omit [Calls σ] in
private theorem asked {g : Global (σ := σ)} {o} (run : g.strong_reference = ok o) : core.option.Option.is_none o = decide (g.strong = 0#u32) := by
  unfold bald_resolve_types.Global.strong_reference bald_resolve_types.Global.strong_ref at run
  by_cases z : g.strong = 0#u32
  · rw [z] at run
    cases same run; simp [z]
  · rw [decide_eq_false z]
    split at run
    · rename_i h; exact absurd h z
    all_goals (first | (cases same run; rfl) | (obtain ⟨_,_,run⟩ := bound run; first | (cases same run; rfl) | (obtain ⟨_,_,run⟩ := bound run; cases same run; rfl)))

theorem round_exact {defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym} {aligns} (told : Told defs aligns) {us : Slice (SharedObject (σ := σ))}
    (few : us.val.length < 2^32) {ranks : Slice Std.Usize} {script} {it it' : alloc.vec.into_iter.IntoIter Std.Usize} {v : alloc.vec.Vec (Global (σ := σ))} {m : Events} {gave : alloc.vec.Vec GlobalId}
    (once : Once m) {i : Std.Usize} (took : alloc.vec.into_iter.IteratorIntoIter.next it = ok (some i,it'))
    {r} (run : lld.grow_loop1.body us ranks script it v m gave = ok r) :
    ∃ v' m' gave', r = .cont (it',v',m',gave') ∧ Round defs aligns us.val ranks script i (UScalar.cast .U32 i) v.val m gave.val v'.val m' gave'.val := by
  unfold lld.grow_loop1.body at run
  obtain ⟨⟨x,it1⟩,took',run⟩ := bound run
  cases same (took'.symm.trans took)
  obtain ⟨⟨g,back⟩,at_,run⟩ := bound run
  obtain ⟨here,put⟩ := got_mut _ at_
  dsimp only at here put run
  obtain ⟨n,called,run⟩ := bound run
  cases is : g.def with
  | Section | LinkerDefined | Absolute | WeakUndef | DeferredUndef | Dynamic | DiscardedCommon =>
    rw [is] at run
    cases same run
    have no : ∀ s a, g.def ≠ .Common s a := fun _ _ e => by rw [is] at e; cases e
    exact ⟨_,_,_,rfl,g,n,g,here,called,put g,.other no,once,fun _ _ => rfl,id,fun l h => ⟨fun _ => h,fun _ _ e => absurd e (no _ _)⟩,.inr ⟨fun h => h.1.elim fun _ h => h.elim (no _),rfl⟩⟩
  | Common size align =>
    rw [is] at run
    obtain ⟨i2,iter2,run⟩ := bound run
    cases same iter2
    obtain ⟨align1,al,run⟩ := bound run
    have al := aligns_exact told al
    obtain ⟨id_,num,run⟩ := bound run
    cases number num
    obtain ⟨⟨events,mback⟩,get,run⟩ := bound run
    obtain ⟨one,two,three,four,five⟩ := found get once
    generalize hid : (UScalar.cast .U32 i : GlobalId) = id_ at *
    cases events with
    | some l0 =>
      -- A weak definition stood before the storage.
      have old : heard m id_ = some l0.val := one.symm
      have absent {p : Prop} (no : heard m id_ = none) : p := absurd (old.symm.trans no) (by simp)
      obtain ⟨u1,iter1,run⟩ := bound run
      obtain ⟨u2,iter2,run⟩ := bound run
      cases same iter1; cases same iter2
      obtain ⟨events2,more,run⟩ := bound run
      cases same run
      obtain ⟨l,eq,seen⟩ := library_events told more
      have now := five events2 (by simp)
      refine ⟨_,_,_,rfl,g,n,_,here,called,put _,.storage is al absent (fun _ => rfl) absent,two _,fun k ne => (now k).trans (ite_eq_right ne),absent,fun l1 h => ?_,.inr ⟨fun h => ?_,rfl⟩⟩
      · cases Option.some.inj (h.symm.trans old)
        exact ⟨fun no => absurd is (no _ _),fun _ _ _ => ⟨l,by rw [now,ite_eq_left rfl,eq],seen⟩⟩
      · obtain ⟨_,_,_,_,_,e⟩ := h; cases e
    | none =>
      have old : heard m id_ = none := one.symm
      have still := four rfl
      obtain ⟨u1,iter1,run⟩ := bound run
      cases same iter1
      obtain ⟨size1,sz,run⟩ := bound run
      have sz := sizes_exact told sz
      obtain ⟨vis,seen,run⟩ := bound run
      cases same seen
      dsimp only at run
      have stays (h : g.visibility = 0#u8 → ∀ k d, ¬Takes (defs n) us.val script n size.val k d) :
          Round defs aligns us.val ranks script i id_ v.val m gave.val (back {g with «def» := .Common size1 align1}).val (mback none) gave.val := by
        refine ⟨g,n,_,here,called,put _,.storage is al (fun _ => sz) (fun no => absurd old no) (fun _ => h),two _,fun k _ => by rw [still],fun _ => by rw [still]; exact old,
          fun l h => absurd (h.symm.trans old) (by simp),.inr ⟨fun h => ?_,rfl⟩⟩
        obtain ⟨_,_,_,_,_,e⟩ := h; cases e
      by_cases vis : g.visibility = 0#u8
      case neg => rw [ite_eq_right vis] at run; cases same run; exact ⟨_,_,_,rfl,stays fun h => absurd h vis⟩
      rw [ite_eq_left vis] at run
      obtain ⟨i1,iter1,run⟩ := bound run
      obtain ⟨e1,iter2,run⟩ := bound run
      cases same iter1; cases same iter2
      obtain ⟨⟨o1,rest_⟩,find,run⟩ := bound run
      have first := provider_exact told find
      obtain ⟨o2,filter,run⟩ := bound run
      rcases fits_exact filter with ⟨no2,no⟩ | ⟨k,d,yes2,yes1,fits,valued⟩
      · rw [no2] at run
        cases same run
        refine ⟨_,_,_,rfl,stays fun _ k d takes => ?_⟩
        rw [takes.first] at first
        cases o1 with
        | none => cases first
        | some p => cases first; exact no _ _ rfl ⟨takes.fits,takes.valued⟩
      rw [yes1] at first
      rw [yes2] at run
      obtain ⟨b,script_,run⟩ := bound run
      have allowed := allows_exact script_
      cases b with
      | false => cases same run; exact ⟨_,_,_,rfl,stays fun _ _ _ takes => by cases allowed.mp takes.allowed⟩
      | true =>
        obtain ⟨id1,num1,run⟩ := bound run
        rw [(number num1).trans hid] at run
        obtain ⟨di,num2,run⟩ := bound run
        obtain ⟨source,num3,run⟩ := bound run
        obtain ⟨t,type,run⟩ := bound run
        cases import_exact type
        obtain ⟨o,asks,run⟩ := bound run
        obtain ⟨fields,strong_,run⟩ := bound run
        have asks := asked asks
        dsimp only at asks
        have strong_ : fields = (g.name,named g.strong,Definition.Dynamic source (importType d) d.size false,bald_resolve_types.RANK_UNDEF,g.undef_type,g.visibility,g.tls,g.lost_copy,
            g.version_alias,g.variant_cc,g.unique) := by
          rw [asks] at strong_
          by_cases z : g.strong = 0#u32
          · rw [ite_eq_left (by simp [z])] at strong_
            obtain ⟨g1,set_,strong_⟩ := bound strong_
            cases same set_
            simp [named,z,← same strong_]
          · rw [ite_eq_right (by simp [z])] at strong_
            simp [named,z,← same strong_]
        subst strong_
        obtain ⟨gave1,push,run⟩ := bound run
        cases same run
        have inside : k.val < us.val.length := by obtain ⟨u,at_,_⟩ := valued; exact (List.getElem?_eq_some_iff.mp at_).1
        have numbered_ : source.val = k.val+1 := by
          cases library_number num2
          have : (UScalar.cast .U32 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using Nat.lt_trans inside few)
          rcases provided num3 with sum | sum
          · have add := UScalar.add_equiv (UScalar.cast .U32 k) 1#u32
            rw [sum] at add
            simpa [this] using add.2.1
          · rw [← sum,U32.wrapping_add_val_eq,this]
            exact Nat.mod_eq_of_lt (by have := U32.size_eq; scalar_tac)
        refine ⟨_,_,_,rfl,g,n,_,here,called,put _,?_,two _,fun k _ => by rw [still],fun _ => by rw [still]; exact old,fun l h => absurd (h.symm.trans old) (by simp),
          .inl ⟨⟨⟨_,_,is⟩,_,_,_,_,rfl⟩,pushed _ push⟩⟩
        have := Settled.given (aligns := aligns) (free := heard m id_ = none) old is vis ⟨first.symm,fits,valued,allowed.mpr rfl⟩ numbered_
        rw [bald_resolve_types.RANK_UNDEF]
        exact this

#print axioms round_exact
end bald_resolve_dso_commons
