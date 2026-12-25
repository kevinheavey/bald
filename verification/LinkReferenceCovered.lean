import LinkReferenceEquivalence

/-! Decide the conditions of `Equivalence.Asks` for one command. Each procedure comes with a proof that it decides the
condition as the claim states it, so a survey of real links cannot measure something else. Only `Passed` has none: it allows any contents of
the files that a thin archive names. -/
namespace LinkReference.Equivalence
open LinkObjects Command

private theorem some_all {α} {o : Option α} {P : α → Prop} : (∀ t, o = some t → P t) ↔ ∀ t ∈ o.toList, P t := by
  cases o <;> simp

instance (words) : Decidable (levels words) := by unfold levels; infer_instance
instance (words) : Decidable (plugins words) := by unfold plugins; infer_instance

/-! ## Names -/

/-- No selected file refers to `__etext`. -/
def Plain (i : LinkResolve.Input) : Prop := ∀ o ∈ LinkResolve.select i, ∀ x ∈ o.refs, x.key ≠ etext
instance (i) : Decidable (Plain i) := by unfold Plain; infer_instance

instance (i) : Decidable (Unassigned i) :=
  decidable_of_iff (∀ o ∈ LinkResolve.select i, ∀ t ∈ o.defs, ∀ n ∈ ["_edata","__bss_start","_end"].map LinkReserved.ascii, t.key ≠ key n) Iff.rfl

/-- The definitions of the archive members that the link takes. -/
private def loaded (i : LinkResolve.Input) := ((LinkResolve.select i).filter (i.archive.contains ·)).flatMap LinkResolve.Object.defs
instance (i ps) : Decidable (Lasting i ps) :=
  decidable_of_iff (∀ t ∈ loaded i, ∃ a ∈ LinkResolve.select i, a.fileSlot ≠ none ∧ ∃ e ∈ a.defs, e.key = t.key ∧ Stays i ps e) <| by
    unfold loaded Lasting
    simp only [List.mem_flatMap,List.mem_filter,List.contains_iff_mem]
    exact ⟨fun h o mo here t mt => h t ⟨o,⟨mo,here⟩,mt⟩,fun h t ⟨o,⟨mo,here⟩,mt⟩ => h o mo here t mt⟩

/-- The definitions of the selected files. -/
private def defined (i : LinkResolve.Input) := (LinkResolve.select i).flatMap LinkResolve.Object.defs

theorem overtaken_iff {i} : Overtaken i ↔ ∃ x ∈ (defined i).filter (·.weak), ∃ y ∈ (defined i).filter (·.common.isSome), x.key = y.key ∧
    ∃ z ∈ defined i, z.key = x.key ∧ z.weak = false ∧ z.common = none := by
  constructor
  · rintro ⟨a,ha,x,hx,b,hb,y,hy,c,hc,z,hz,xz,yz,w,m,s,n⟩
    exact ⟨x,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,ha,hx⟩,w⟩,y,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b,hb,hy⟩,m⟩,xz.trans yz.symm,
      z,List.mem_flatMap.mpr ⟨c,hc,hz⟩,xz.symm,s,n⟩
  · rintro ⟨x,hx,y,hy,xy,z,hz,zx,s,n⟩
    obtain ⟨hx,w⟩ := List.mem_filter.mp hx
    obtain ⟨hy,m⟩ := List.mem_filter.mp hy
    obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨c,hc,hz⟩ := List.mem_flatMap.mp hz
    exact ⟨a,ha,x,hx,b,hb,y,hy,c,hc,z,hz,zx.symm,xy.symm.trans zx.symm,w,m,s,n⟩
instance (i) : Decidable (Overtaken i) := decidable_of_iff _ overtaken_iff.symm

/-! ## Sections -/

/-- The allocated sections of a file. -/
def sectionsOf (b : ByteArray) : List Contribution :=
  match Relr.Elf.Objects.readInfoAs 8 1 b with
  | .error _ => []
  | .ok f => match f.sections[Relr.Elf.Objects.sectionNames b]? with
    | none => []
    | some t => f.sections.toList.filterMap fun h =>
      if h.flags &&& 2 = 0 then none else
        let row := Relr.Elf.number b 40 8 + 64*h.index
        match Relr.Elf.Objects.nameAt b t (Relr.Elf.number b row 4) with
        | .error _ => none
        | .ok name => some ⟨h,name,Relr.Elf.number b (row+48) 8⟩

theorem sections_iff {b x} : x ∈ sectionsOf b ↔ ∃ f t, Relr.Elf.Objects.readInfoAs 8 1 b = .ok f ∧ x.header ∈ f.sections ∧
    x.header.flags &&& 2 ≠ 0 ∧ f.sections[Relr.Elf.Objects.sectionNames b]? = some t ∧
    let row := Relr.Elf.number b 40 8 + 64*x.header.index
    Relr.Elf.Objects.nameAt b t (Relr.Elf.number b row 4) = .ok x.name ∧ x.align = Relr.Elf.number b (row+48) 8 := by
  unfold sectionsOf
  cases read : Relr.Elf.Objects.readInfoAs 8 1 b with
  | error => simp
  | ok f =>
    cases names : f.sections[Relr.Elf.Objects.sectionNames b]? with
    | none => simp [names]
    | some t =>
      simp only [names,List.mem_filterMap,Array.mem_toList_iff]
      constructor
      · rintro ⟨h,mem,made⟩
        split at made
        · cases made
        · rename_i alloc
          split at made
          · cases made
          · rename_i name named
            cases made
            exact ⟨f,t,rfl,mem,alloc,names,named,rfl⟩
      · rintro ⟨_,_,same,mem,alloc,at_,named,align⟩
        cases same
        cases names.symm.trans at_
        obtain ⟨h,name,al⟩ := x
        refine ⟨h,mem,?_⟩
        dsimp only at alloc named align
        rw [ite_eq_right alloc,named]
        simp [align]

/-- The sections that `Contributes` describes. -/
def contributions (files : List ByteArray) (i : LinkResolve.Input) : List Contribution :=
  ((LinkResolve.select i).filterMap LinkResolve.Object.fileSlot).flatMap fun k => (files[k]?).toList.flatMap sectionsOf

theorem contributes_iff {files i x} : Contributes files i x ↔ x ∈ contributions files i := by
  unfold Contributes contributions
  simp only [List.mem_flatMap,List.mem_filterMap,Option.mem_toList,List.mem_map,sections_iff]
  constructor
  · rintro ⟨k,b,f,t,⟨o,ho,slot⟩,at_,read,mem,alloc,names,rest⟩
    exact ⟨k,⟨o,ho,slot⟩,b,at_,f,t,read,mem,alloc,names,rest⟩
  · rintro ⟨k,⟨o,ho,slot⟩,b,at_,f,t,read,mem,alloc,names,rest⟩
    exact ⟨k,b,f,t,⟨o,ho,slot⟩,at_,read,mem,alloc,names,rest⟩

/-- The parts of `Separate`, with their names. -/
def Separate.parts (gc : Bool) (xs : List Contribution) : List (String × Bool) :=
  [("access",xs.all fun x => x.access &&& 1 == 0 || xs.all fun y => x.output != y.output || y.access &&& 4 == 0),
   ("threads",xs.all fun x => xs.all fun y => x.header.flags &&& 0x400 == y.header.flags &&& 0x400 || x.output != y.output),
   ("commons",xs.all fun x => x.header.flags &&& 0x400 == 0 || !([".bss",".lbss"].map LinkReserved.ascii).contains x.output),
   ("spare",xs.all fun x => !(x.header.size == 0 || gc) || xs.all fun y => x.output != y.output || y.header.size == 0 || x.access &&& y.access == x.access),
   ("routines",xs.all fun x => !([".init",".fini"].map LinkReserved.ascii).contains x.name || x.header.size == 0 ||
     startup x.name x.header.flags && x.header.kind != 8),
   ("traces",xs.all fun x => !(x.name == LinkReserved.ascii ".sframe" || (LinkReserved.ascii ".eh_frame.").isPrefixOf x.name)),
   ("arrays",xs.all fun x => !(LinkArrays.family x.name).isSome || x.header.size == 0 || x.align == 8)]

theorem Separate.parts_iff {gc files i} : Separate gc files i ↔ ∀ p ∈ Separate.parts gc (contributions files i), p.2 = true := by
  have made : Separate gc files i ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨fun h => ⟨h.access,h.threads,h.commons,h.spare,h.routines,h.traces,h.arrays⟩,fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩
  rw [made]
  simp only [Separate.parts,List.forall_mem_cons,contributes_iff,Traced,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq,bne_iff_ne,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨?_,?_,?_,?_,?_,?_,?_⟩,fun ⟨a,b,c,d,e,f,g⟩ => ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩ <;> grind

instance (gc files i) : Decidable (Separate gc files i) := decidable_of_iff _ Separate.parts_iff.symm

/-! ## Parts -/

instance (i ps) : Decidable (Unread i ps) := by
  unfold Unread
  simp only [some_all]
  infer_instance
instance (opt i ps) : Decidable (Unpooled opt i ps) := by unfold Unpooled; infer_instance

/-! ## Together -/

private def flat (xs : List ScriptSource.Argument) : Bool :=
  xs.all fun | .group ys => ys.all fun | .group _ => false | _ => true
             | _ => true
instance (xs) : Decidable (Flat xs) := decidable_of_iff (flat xs = true) <| by
  simp only [flat,Flat,List.all_eq_true]
  constructor
  · intro h ys mem zs bad
    have ok : ys.all (fun | .group _ => false | _ => true) = true := h _ mem
    simpa using List.all_eq_true.mp ok _ bad
  · intro h x mem
    split
    · refine List.all_eq_true.mpr fun y hy => ?_
      split
      · exact absurd hy (h _ mem _)
      · rfl
    · rfl

/-- The conditions of `Comparable` that fail for these files, apart from `Passed`. -/
def failing (r : Request) (ms : List ByteArray) (i : LinkResolve.Input) (ps : List Part) : List String :=
  (if Plain i then [] else ["__etext"]) ++ ((Separate.parts r.gc (contributions (r.regular ++ ms) i)).filter (!·.2)).map (s!"Separate.{·.1}") ++
  (if Unread i ps then [] else ["Unread"]) ++ (if Unpooled r.options i ps then [] else ["Unpooled"]) ++
  (if Overtaken i then ["Overtaken"] else []) ++ (if Unassigned i then [] else ["Unassigned"]) ++
  if Lasting i ps then [] else ["Lasting"]

/-- The list has all of them. -/
theorem comparable_iff {files inputs r mode ms i ps} :
    Comparable files inputs r mode ms i ps ↔ failing r ms i ps = [] ∧ ¬Passed files inputs r.options mode i := by
  simp only [Comparable,failing,Separate.parts_iff,Plain,List.append_eq_nil_iff,List.map_eq_nil_iff,List.filter_eq_nil_iff]
  simp only [ite_eq_left_iff,ite_eq_right_iff,List.cons_ne_nil,imp_false,Decidable.not_not,Bool.not_eq_true',Bool.not_eq_false]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩,h⟩,e⟩,fun ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩,h⟩,e⟩ => ⟨a,b,c,d,e,f,g,h⟩⟩

end LinkReference.Equivalence
