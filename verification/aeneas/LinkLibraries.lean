import LinkedNames
import ParLaws

/-! The libraries of a real link while Bald binds names. Bald looks up each name in the libraries before it binds the first, and what it
found is what it binds, whatever else it asks the link on the way. This is about GNU mode: in LLD mode a weak definition can stay weak. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_bind_undefined
open bald_resolve_types (Global Definition)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The surroundings of a real link. -/
abbrev real : bind.Surroundings (σ := σ) (around.Around (σ := σ)) := around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings

local macro "walk" ran:ident : tactic => `(tactic|
  repeat' first
    | (split at $ran:ident)
    | (with_reducible have more := passed $ran:ident
       clear $ran:ident
       obtain ⟨x,step,$ran:ident⟩ := more
       try obtain ⟨_,_⟩ : _ × _ := x
       try simp only [uncurry] at $ran:ident))

/-- The input and what Bald found in the libraries are the same. -/
def Same (a b : around.Around (σ := σ)) : Prop := b.providers = a.providers ∧ b.inputs = a.inputs

private theorem names_same {a b : around.Around (σ := σ)} {s} (ran : around.Around.impl.output_names a = ok (s,b)) : Same a b := by
  unfold around.Around.impl.output_names at ran
  walk ran
  cases equal ran
  exact ⟨rfl,rfl⟩

private theorem strong_same {a b : around.Around (σ := σ)} {n x} (ran : around.Around.has_strong_reference a n = ok (x,b)) : Same a b := by
  unfold around.Around.has_strong_reference at ran
  walk ran
  cases equal ran
  exact ⟨rfl,rfl⟩

private theorem Same.trans {a b c : around.Around (σ := σ)} (x : Same a b) (y : Same b c) : Same a c := ⟨y.1.trans x.1,y.2.trans x.2⟩

private theorem weak_same {a b : around.Around (σ := σ)} {g d x} (ran : around.Around.binds_weakly a g d = ok (x,b)) : Same a b := by
  unfold around.Around.binds_weakly at ran
  walk ran
  all_goals (cases equal ran; first | exact ⟨rfl,rfl⟩ | exact strong_same ‹around.Around.has_strong_reference _ _ = _›)

/-- No question that Bald asks the link changes them. -/
theorem real_keeps (a : around.Around (σ := σ)) : Keeps real (Same a) where
  has_section := by
    intro s n b t ran h
    replace ran : around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.has_section s n = ok (b,t) := ran
    unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.has_section at ran
    walk ran
    all_goals (cases equal ran; exact h)
  has_input_section := by
    intro s n b t ran h
    replace ran : around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.has_input_section s n = ok (b,t) := ran
    unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.has_input_section at ran
    walk ran
    all_goals (cases equal ran; exact h)
  has_output_section := by
    intro s n b t ran h
    replace ran : around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.has_output_section s n = ok (b,t) := ran
    unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.has_output_section at ran
    walk ran
    · cases equal ran; exact h
    · rename_i step _ _ _ _
      cases equal ran
      have := names_same (by assumption)
      exact ⟨this.1.trans h.1,this.2.trans h.2⟩
  renamed := by
    intro s n b t ran h
    replace ran : around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.renamed s n = ok (b,t) := ran
    unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.renamed at ran
    walk ran
    all_goals (cases equal ran; exact h)
  spelled := by
    intro s n b t ran h
    replace ran : around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.spelled s n = ok (b,t) := ran
    unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.spelled at ran
    walk ran
    cases equal ran
    have := names_same (by assumption)
    exact ⟨this.1.trans h.1,this.2.trans h.2⟩
  assigned := by
    intro s n b t ran h
    replace ran : around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.assigned s n = ok (b,t) := ran
    unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.assigned at ran
    walk ran
    all_goals (cases equal ran; exact h)
  library_needs := by
    intro s n b t ran h
    replace ran : around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.library_needs s n = ok (b,t) := ran
    unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.library_needs at ran
    walk ran
    all_goals (cases equal ran; exact h)
  provided := by
    intro s i g b t ran h
    replace ran : around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.provided s i g = ok (b,t) := ran
    unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.provided at ran
    walk ran
    all_goals (cases equal ran; first | exact h | exact h.trans (weak_same ‹around.Around.binds_weakly _ _ _ = _›))

/-- The type of an import. An IFUNC is a function to the modules that import it. -/
def importType (d : bald_dso_definitions.DsoSym) : Std.U8 := if d.sym_type = bald_elf_types.STT_GNU_IFUNC then bald_elf_types.STT_FUNC else d.sym_type

/-- The definition that a name gets from the library at a place in the list. The import is weak if no object needs the name. -/
def Import (found : Option (Std.Usize × bald_dso_definitions.DsoSym)) (strong : Std.U32) : Option Definition :=
  found.map fun x => .Dynamic ⟨BitVec.ofNat _ (x.1.val+1)⟩ (importType x.2) x.2.size (decide (strong = 0#u32))

private theorem needed {g : Global (σ := σ)} {o} (ran : bald_resolve_types.Global.strong_ref g = ok o) : o.isNone = decide (g.strong = 0#u32) := by
  unfold bald_resolve_types.Global.strong_ref at ran
  by_cases zero : g.strong = 0#u32
  · rw [zero] at ran
    cases equal (show ok none = ok o from ran)
    simp [zero]
  · simp only [zero,decide_false]
    split at ran
    · rename_i is
      exact absurd is zero
    · cases equal ran; rfl
    · cases equal ran; rfl
    · obtain ⟨_,_,ran⟩ := passed ran
      obtain ⟨_,_,ran⟩ := passed ran
      cases equal ran; rfl

private theorem weakly {a b : around.Around (σ := σ)} (gnu : a.inputs.symbols.ld_lld = false) {g : Global (σ := σ)} {d x}
    (ran : around.Around.binds_weakly a g d = ok (x,b)) : x = decide (g.strong = 0#u32) := by
  unfold around.Around.binds_weakly at ran
  obtain ⟨o,strong,ran⟩ := passed ran
  rw [← needed strong]
  cases o with
  | none => cases equal ran; rfl
  | some r =>
    simp only [gnu,Bool.false_eq_true,ite_false] at ran
    cases equal ran; rfl

private theorem largest : U32.rMax = 2^32-1 := by simp [U32.rMax]

/-- Without overflow checks, the number of a library is cut to 32 bits. -/
private theorem source_exact {k : Std.Usize} {i s} (one : bald_input_types.DsoId.from_usize_unchecked k = ok i)
    (two : bald_resolve_types.DynamicSource.provider i = ok s) : s = ⟨BitVec.ofNat _ (k.val+1)⟩ := by
  have cast_ : i = UScalar.cast .U32 k := by
    unfold bald_input_types.DsoId.from_usize_unchecked at one
    first
      | (obtain ⟨j,small,one⟩ := passed one
         cases equal one
         exact (equal (show ok _ = ok i from small)).symm)
      | (obtain ⟨m,big,one⟩ := passed one
         obtain ⟨_,fits,one⟩ := passed one
         obtain ⟨j,small,one⟩ := passed one
         cases equal one
         exact (equal (show ok _ = ok i from small)).symm)
  have value : i.val = k.val % 2^32 := by rw [cast_,UScalar.cast_val_eq]; rfl
  have more : s.val = (i.val + 1) % 2^32 := by
    unfold bald_resolve_types.DynamicSource.provider at two
    obtain ⟨j,same,two⟩ := passed two
    cases equal (show ok i = ok j from same)
    first
      | (obtain ⟨n,add_,two⟩ := passed two
         have at_ : n = s := equal two
         have sum : Std.U32.wrapping_add i 1#u32 = n := equal (show ok _ = ok n from add_)
         rw [← at_,← sum]
         simp [U32.wrapping_add_val_eq,U32.size,U32.numBits])
      | (obtain ⟨_,below,two⟩ := passed two
         obtain ⟨n,add_,two⟩ := passed two
         cases equal two
         have less : i.val < U32.rMax := by
           by_contra no
           have : ¬ i < core.num.U32.MAX := by simpa [core.num.U32.MAX] using no
           simp [massert,this] at below
         rw [largest] at less
         obtain ⟨z,run,is⟩ := Straight.result (Std.U32.add_spec (x := i) (y := 1#u32) (by rw [show (1#u32 : Std.U32).val = 1 from rfl]; scalar_tac))
         cases equal (run.symm.trans add_)
         rw [is,Nat.mod_eq_of_lt (by simp; omega)]
         rfl)
  refine UScalar.eq_of_val_eq ?_
  show s.val = (k.val+1) % 2^32
  rw [more,value,Nat.mod_add_mod]

private theorem type_exact {d : bald_dso_definitions.DsoSym} {t} (ran : bald_dso_definitions.DsoSym.import_type d = ok t) : t = importType d := by
  unfold bald_dso_definitions.DsoSym.import_type at ran
  unfold importType
  split at ran <;> (cases equal ran; simp [*])

/-- `provided` answers with what Bald found before. -/
theorem provided_exact {a b : around.Around (σ := σ)} (gnu : a.inputs.symbols.ld_lld = false) {at_ : Std.Usize} {g : Global (σ := σ)} {o}
    (ran : real.provided a at_ g = ok (o,b)) : o = Import a.providers.val[at_.val]?.join g.strong := by
  replace ran : around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.provided a at_ g = ok (o,b) := ran
  unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.provided at ran
  obtain ⟨found,read,ran⟩ := passed ran
  have is : found = a.providers.val[at_.val]? := by
    have := equal (show ok _ = ok found from read)
    rw [← this]
    simp [alloc.vec.Vec.deref]
  rw [← is]
  obtain ⟨c,branch,ran⟩ := passed ran
  rcases found with _ | _ | ⟨k,d⟩
  · cases equal (show ok _ = ok c from branch)
    obtain ⟨r,rest,ran⟩ := passed ran
    cases equal (show ok none = ok r from rest)
    cases equal ran
    rfl
  · cases equal (show ok _ = ok c from branch)
    obtain ⟨c,branch,ran⟩ := passed ran
    cases equal (show ok _ = ok c from branch)
    obtain ⟨r,rest,ran⟩ := passed ran
    cases equal (show ok none = ok r from rest)
    cases equal ran
    rfl
  · cases equal (show ok _ = ok c from branch)
    obtain ⟨c,branch,ran⟩ := passed ran
    cases equal (show ok _ = ok c from branch)
    obtain ⟨⟨weak,_⟩,weaker,ran⟩ := passed ran
    obtain ⟨i,one,ran⟩ := passed ran
    obtain ⟨s,two,ran⟩ := passed ran
    obtain ⟨t,kind,ran⟩ := passed ran
    cases equal ran
    rw [weakly gnu weaker,source_exact one two,type_exact kind]
    rfl

/-- Bald looks up every name of the list before it binds the first, one by one or in parallel. `found` is what the search returns. -/
theorem new_exact {par inputs} {names markers : Slice (Slice Std.U8)} {a : around.Around (σ := σ)}
    (ran : around.Around.new par inputs names markers = ok a) {found : Slice Std.U8 → Option (Std.Usize × bald_dso_definitions.DsoSym)}
    (finds : ∀ v first, v.val = inputs.dsos.val → bald_dso_first_definition.FirstDefinitions.new par v (Slice.len names) = ok first →
      ∀ n ∈ names.val, bald_dso_first_definition.FirstDefinitions.get first n = ok (found n))
    (empty : inputs.dsos.val = [] → ∀ n ∈ names.val, found n = none) :
    a.inputs = inputs ∧ ∀ (i : Nat) n, names.val[i]? = some n → a.providers.val[i]?.join = found n := by
  unfold around.Around.new at ran
  obtain ⟨it,start,ran⟩ := passed ran
  cases equal (show ok _ = ok it from start)
  obtain ⟨v,copied,ran⟩ := passed ran
  have whole : v.val = inputs.dsos.val := by
    obtain ⟨w,run,is⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice inputs.dsos 0).collect (by simp)
    cases equal (run.symm.trans copied)
    simpa using is
  obtain ⟨first,made,ran⟩ := passed ran
  have asks := finds v first whole made
  obtain ⟨b,none_,ran⟩ := passed ran
  have picked {ps : alloc.vec.Vec (Option (Std.Usize × bald_dso_definitions.DsoSym))} (is : ps.val = names.val.map found) (i : Nat) (n)
      (at_ : names.val[i]? = some n) : ps.val[i]?.join = found n := by
    simp [is,at_]
  split at ran
  · rename_i yes
    cases equal ran
    refine ⟨rfl,fun i n at_ => ?_⟩
    have := empty (by
      cases equal (show ok _ = ok b from none_)
      simpa using yes) n (List.mem_of_getElem? at_)
    simp [this]
  · obtain ⟨_,_,ran⟩ := passed ran
    obtain ⟨_,_,ran⟩ := passed ran
    split at ran
    · obtain ⟨p1,s1,ran⟩ := passed ran
      obtain ⟨p2,s2,ran⟩ := passed ran
      obtain ⟨p3,s3,ran⟩ := passed ran
      obtain ⟨ps,s4,ran⟩ := passed ran
      cases equal ran
      refine ⟨rfl,picked ?_⟩
      cases equal (show ok _ = ok p1 from s1)
      cases equal (show ok _ = ok p2 from s2)
      cases equal (show ok _ = ok p3 from s3)
      have all := ParLaws.collect_map (inst := rayon.iter.len.MinLen.Insts.RayonIterParallelIterator
        (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Slice Std.U8))) (xs := names.val) (ParLaws.gives_iter par names) _ first s4
      exact (equal ((ParLaws.each_pure _ found _ asks).symm.trans all)).symm
    · obtain ⟨p1,s1,ran⟩ := passed ran
      obtain ⟨p2,s2,ran⟩ := passed ran
      obtain ⟨ps,s3,ran⟩ := passed ran
      cases equal ran
      refine ⟨rfl,picked ?_⟩
      cases equal (show ok _ = ok p1 from s1)
      cases equal (show ok _ = ok p2 from s2)
      obtain ⟨w,run,is⟩ := ((core.iter.traits.iterator.Iterator.Yields.ofSlice names 0).map
        around.Around.new.closure.Insts.CoreOpsFunctionFnMutTupleShared7Shared1SliceU8OptionPairUsizeShared2DsoSym first found (fun n mem => by
        have asked := asks n (by simpa using mem)
        exact (Straight.pass asked (fun o => ok (o,first))).trans rfl)).collect (by simp)
      cases equal (run.symm.trans s3)
      simpa using is

/-- The libraries of a real link answer by name. -/
theorem real_answers {par inputs} {names markers : Slice (Slice Std.U8)} {a : around.Around (σ := σ)}
    (ran : around.Around.new par inputs names markers = ok a) (gnu : inputs.symbols.ld_lld = false)
    {found : Slice Std.U8 → Option (Std.Usize × bald_dso_definitions.DsoSym)}
    (finds : ∀ v first, v.val = inputs.dsos.val → bald_dso_first_definition.FirstDefinitions.new par v (Slice.len names) = ok first →
      ∀ n ∈ names.val, bald_dso_first_definition.FirstDefinitions.get first n = ok (found n))
    (empty : inputs.dsos.val = [] → ∀ n ∈ names.val, found n = none) :
    Answers real a (fun i n => names.val[i]? = some n) (fun n strong => Import (found n) strong) := by
  obtain ⟨same_,has⟩ := new_exact ran finds empty
  intro s at_ g o t n from_ _ place asked
  have kept := from_ _ (real_keeps a) ⟨rfl,rfl⟩
  rw [provided_exact (by rw [kept.2,same_]; exact gnu) asked,kept.1,has _ _ place]

/-- **In a real link, an ordinary name that no object defines gets what the search in the libraries found**: the first theorem of
[LinkedNames](LinkedNames.lean) for the surroundings that `classify` makes. `names` are the names on the list, as `classify` reads them. -/
theorem real_linked {rules : bind.Rules} (usual : Usual rules) {par inputs} {names markers : Slice (Slice Std.U8)} {a a' : around.Around (σ := σ)}
    (made : around.Around.new par inputs names markers = ok a) (gnu : inputs.symbols.ld_lld = false)
    {found : Slice Std.U8 → Option (Std.Usize × bald_dso_definitions.DsoSym)}
    (finds : ∀ v first, v.val = inputs.dsos.val → bald_dso_first_definition.FirstDefinitions.new par v (Slice.len names) = ok first →
      ∀ n ∈ names.val, bald_dso_first_definition.FirstDefinitions.get first n = ok (found n))
    (empty : inputs.dsos.val = [] → ∀ n ∈ names.val, found n = none)
    {undefined : Slice Std.Usize} (once : (undefined.val.map (·.val)).Nodup) {gs gs' : Slice (Global (σ := σ))} {out out'}
    (listed : ∀ (k i : Nat) g n, (undefined.val.map (·.val))[k]? = some i → gs.val[i]? = some g → bald_resolve_types.Global.impl.name g = ok n →
      names.val[k]? = some n)
    (ran : bind.bind_all real rules a gs undefined out = ok (gs',out',a')) :
    gs'.val.length = gs.val.length ∧ ∀ (i : Nat) g g', gs.val[i]? = some g → gs'.val[i]? = some g' →
      (i ∉ undefined.val.map (·.val) → g' = g) ∧
      (i ∈ undefined.val.map (·.val) → Ordinary g → Linked rules (fun n strong => Import (found n) strong) g g') :=
  all_linked usual (real_answers made gnu finds empty) once listed ran

#print axioms real_keeps
#print axioms provided_exact
#print axioms new_exact
#print axioms real_linked
#print axioms real_answers
end bald_resolve_bind_undefined
