import LinkReferenceTargets

/-! Which COMDAT groups the reference reads: those of each selected file, in the order of loading. -/
namespace LinkReference.Targets
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192

private theorem catalogue_groups {mode idx b f md} (static : Static mode) (ok : catalogue idx b mode f = .ok md) :
    (groupHeaders b f true).mapM (readGroup idx b f) = .ok md.object.groups ∧
      (∃ os, (groupHeaders b f false).mapM (readGroupAs 0 idx b f) = .ok os) ∧ (f.table ≠ 0 → orderedBindings f = true) := by
  unfold catalogue declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨gs,groups,ok⟩ := bind_read ok
  obtain ⟨os,ordinary,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,order,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  refine ⟨groups,⟨os,ordinary⟩,fun table => ?_⟩
  have order := checked order
  rcases static with rfl | rfl <;> (simp only [beq_eq_false_iff_ne.mpr table,Bool.or_false,Bool.or_eq_true] at order; exact order.resolve_left (by decide))

/-- Section 0 of an input has no type. -/
theorem read_null {b : ByteArray} {f : FileInfo} (ok : readInfoAs 8 1 b = .ok f) : ∀ s ∈ f.sections.toList, s.index = 0 → s.kind = 0 := by
  unfold readInfoAs readInfoFor at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  generalize Array.map _ (Array.mk (List.range _)) = sections at ok
  simp only [beq_self_eq_true,ite_true,pure,Except.pure] at ok
  obtain ⟨_,extents,ok⟩ := bind_read ok
  have same : f.sections = sections := by
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_read ok
      exact (congrArg FileInfo.sections (Except.ok.inj ok)).symm
    split at ok
    · split at ok
      · obtain ⟨_,_,ok⟩ := bind_read ok
        obtain ⟨_,_,ok⟩ := bind_read ok
        exact (congrArg FileInfo.sections (Except.ok.inj ok)).symm
      · cases ok
    · cases ok
  rw [same]
  intro s ms none_
  have := List.all_eq_true.mp (checked extents) s ms
  simpa [none_] using this

/-- A file of the link with its groups. -/
structure Grouping where
  slot : Nat
  bytes : ByteArray
  info : FileInfo
  groups : List Group

/-- The groups that compete, for links without .gnu.linkonce sections. -/
theorem group_rows {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (plain : ∀ o ∈ select i, o.linkonce.entries = []) :
    ∃ files : List Grouping, (select i).map Object.fileSlot = none :: files.map (some ·.slot) ∧
      (∀ x ∈ files, (reg ++ arc)[x.slot]? = some x.bytes ∧ readInfoAs 8 1 x.bytes = .ok x.info ∧
        (groupHeaders x.bytes x.info true).mapM (readGroup x.slot x.bytes x.info) = .ok x.groups ∧
        (∃ os, (groupHeaders x.bytes x.info false).mapM (readGroupAs 0 x.slot x.bytes x.info) = .ok os) ∧ (x.info.table ≠ 0 → orderedBindings x.info = true)) ∧
      competing (select i) = files.flatMap (·.groups) ∧
      ∀ o ∈ select i, (o.fileSlot = none ∧ o.groups = []) ∨ ∃ x ∈ files, o.fileSlot = some x.slot ∧ o.groups = x.groups := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,_,_⟩ := assembled
  obtain ⟨rest,eq,pool⟩ := select_split i
  have extra : opt.extra mode = [opt.command] := by rcases static with rfl | rfl <;> rfl
  have front : i.regular = opt.command :: (units.map UnitFile.object).take reg.length := by rw [← input,unitInput,extra]; rfl
  have back : i.archive = (units.map UnitFile.object).drop reg.length := by rw [← input]; rfl
  rw [front,List.cons_append] at eq
  have each : ∀ os : List Object, (∀ o ∈ os, o ∈ units.map UnitFile.object) → ∃ files : List Grouping,
      os.map Object.fileSlot = files.map (some ·.slot) ∧ (∀ x ∈ files, (reg ++ arc)[x.slot]? = some x.bytes ∧ readInfoAs 8 1 x.bytes = .ok x.info ∧
        (groupHeaders x.bytes x.info true).mapM (readGroup x.slot x.bytes x.info) = .ok x.groups ∧
        (∃ os, (groupHeaders x.bytes x.info false).mapM (readGroupAs 0 x.slot x.bytes x.info) = .ok os) ∧ (x.info.table ≠ 0 → orderedBindings x.info = true)) ∧
      os.flatMap Object.groups = files.flatMap (·.groups) ∧ ∀ o ∈ os, ∃ x ∈ files, o.fileSlot = some x.slot ∧ o.groups = x.groups := by
    intro os
    induction os with
    | nil => intro _; exact ⟨[],rfl,by simp,rfl,by simp⟩
    | cons o os ih =>
      intro sub
      obtain ⟨files,slots,good,same,own⟩ := ih fun x m => sub x (List.mem_cons_of_mem _ m)
      obtain ⟨u,unit,rfl⟩ := List.mem_map.mp (sub _ List.mem_cons_self)
      obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map mapped _).mp unit
      obtain ⟨f,md,file,info,obj,_⟩ := input_facts parsed
      obtain ⟨groups,ordinary,order⟩ := catalogue_groups static info
      refine ⟨⟨idx,b,f,md.object.groups⟩::files,?_,?_,?_,?_⟩
      · rw [List.map_cons,List.map_cons,slots,obj,(catalogued static file info).2]
      · intro x m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨List.mk_mem_indexed_iff_getElem?.mp at_,file,groups,ordinary,order⟩
        · exact good x m
      · rw [List.flatMap_cons,same,obj,List.flatMap_cons]
      · intro o m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨_,List.mem_cons_self,by rw [obj,(catalogued static file info).2],by rw [obj]⟩
        · obtain ⟨x,mx,eq⟩ := own o m; exact ⟨x,List.mem_cons_of_mem _ mx,eq⟩
  obtain ⟨files,slots,good,same,own⟩ := each ((units.map UnitFile.object).take reg.length ++ rest) (by
    intro o mem
    rcases List.mem_append.mp mem with h | h
    · exact List.mem_of_mem_take h
    · have := pool o h
      rw [back] at this
      exact List.mem_of_mem_drop this)
  refine ⟨files,by rw [eq,List.map_cons,slots]; rfl,good,?_,fun o m => ?_⟩
  rotate_left
  · rw [eq] at m
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (own o m)
  have simple : competing (select i) = (select i).flatMap Object.groups := by
    unfold competing
    rw [List.flatMap_def,List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun o m => ?_)
    rw [plain o m,List.flatMap_nil,List.append_nil]
  rw [simple,eq,List.flatMap_cons,same]; rfl

#print axioms group_rows
#print axioms read_null
end LinkReference.Targets
