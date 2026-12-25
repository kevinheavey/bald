import LinkReferenceTargets

/-! Which definitions the reference reads from an object: one for each global symbol with a section, in the order of the
symbol table. -/
namespace LinkReference.Targets
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192

/-- A global symbol that has a section, or is absolute or COMMON. -/
def Defines (s : Objects.Symbol) : Bool := s.binding != 0 && s.sect != 0

private theorem declared {mode idx f row x r} (ok : readDeclaration idx mode f row = .ok (x,r)) (own : row.2.binding ≠ 0) :
    x = if row.2.sect = 0 then none else some (fromSymbol idx row.1 row.2) := by
  obtain ⟨i,s⟩ := row
  dsimp only at own ⊢
  unfold readDeclaration at ok
  simp only [beq_iff_eq,own,ite_false] at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · rename_i h; cases ok; simp [h]
  rename_i h
  rw [ite_eq_right_iff.mpr fun e => absurd e h]
  split at ok
  · cases ok; rfl
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok; rfl
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok; rfl

private theorem indexed {idx f row x r} (ok : indexDeclaration idx f row = .ok (x,r)) (own : row.2.binding ≠ 0) :
    x = if row.2.sect = 0 then none else some (fromSymbol idx row.1 row.2) := by
  obtain ⟨i,s⟩ := row
  unfold indexDeclaration at ok
  dsimp only at ok own ⊢
  split at ok
  · exact declared ok own
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · rename_i h
    obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok; simp only [beq_iff_eq] at h; simp [h]
  rename_i h
  simp only [beq_iff_eq] at h
  rw [ite_eq_right_iff.mpr fun e => absurd e h]
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok; rfl

private theorem runtimed {idx f row x r} (ok : runtimeDeclaration idx f row = .ok (x,r)) (own : row.2.binding ≠ 0) :
    x = if row.2.sect = 0 then none else some (fromSymbol idx row.1 row.2) := by
  obtain ⟨i,s⟩ := row
  unfold runtimeDeclaration at ok
  dsimp only at ok own ⊢
  split at ok
  · rename_i h
    simp only [gotDeclaration,Bool.and_eq_true,beq_iff_eq] at h
    cases ok; simp [h.1.1.1]
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    exact declared ok own
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · rename_i h
    obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok; simp only [beq_iff_eq] at h; simp [h]
  rename_i h
  simp only [beq_iff_eq] at h
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok; simp [h]

/-- Whatever a row defines carries its own binding. -/
private theorem declared_from {mode idx f row d r} (ok : readDeclaration idx mode f row = .ok (some d,r)) : d = fromSymbol idx row.1 row.2 := by
  unfold readDeclaration at ok
  dsimp only at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; rfl)
    | (obtain ⟨_,_,ok⟩ := bind_read ok; repeat' split at ok
       all_goals first
         | (cases ok; done)
         | (cases ok; rfl)
         | (obtain ⟨_,_,ok⟩ := bind_read ok; cases ok; rfl))

private theorem indexed_from {idx f row d r} (ok : indexDeclaration idx f row = .ok (some d,r)) : d = fromSymbol idx row.1 row.2 := by
  unfold indexDeclaration at ok
  dsimp only at ok
  split at ok
  · exact declared_from ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok; cases ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok; rfl

private theorem runtimed_from {idx f row d r} (ok : runtimeDeclaration idx f row = .ok (some d,r)) : d = fromSymbol idx row.1 row.2 := by
  unfold runtimeDeclaration at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    exact declared_from ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok; cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok; rfl

private theorem rows {idx : Nat} {read : Nat × Objects.Symbol → ResultOf Declaration} : ∀ {xs : List (Nat × Objects.Symbol)} {out : List Declaration},
    xs.mapM read = .ok out → (∀ x ∈ xs, ∀ d r, read x = .ok (some d,r) → d = fromSymbol idx x.1 x.2) →
    (∀ x ∈ xs, ∀ y r, read x = .ok (y,r) → x.2.binding ≠ 0 → y = if x.2.sect = 0 then none else some (fromSymbol idx x.1 x.2)) →
    (out.filterMap Prod.fst).filter (fun d => d.binding != 0) = (xs.filter fun x => Defines x.2).map fun x => fromSymbol idx x.1 x.2 := by
  intro xs
  induction xs with
  | nil => intro out ok _ _; cases ok; rfl
  | cons x xs ih =>
    intro out ok stands known
    rw [List.mapM_cons] at ok
    obtain ⟨⟨y,r⟩,one,ok⟩ := bind_read ok
    obtain ⟨rest,more,ok⟩ := bind_read ok
    cases ok
    have tail := ih more (fun z m => stands z (List.mem_cons_of_mem _ m)) fun z m => known z (List.mem_cons_of_mem _ m)
    have stands := stands x List.mem_cons_self
    have known := known x List.mem_cons_self y r one
    by_cases own : x.2.binding = 0
    · have no : Defines x.2 = false := by simp [Defines,own]
      rw [List.filter_cons_of_neg (by simp [no]),← tail]
      cases y with
      | none => rfl
      | some d =>
        have : d.binding = x.2.binding := by rw [stands d r one]; rfl
        simp [this,own]
    · have known := known own
      by_cases empty : x.2.sect = 0
      · have no : Defines x.2 = false := by simp [Defines,empty]
        rw [List.filter_cons_of_neg (by simp [no]),← tail,known,ite_eq_left_iff.mpr fun h => absurd empty h]
        rfl
      · have yes : Defines x.2 = true := by simp [Defines,empty,own]
        rw [List.filter_cons_of_pos (by simp [yes]),List.map_cons,← tail,known,ite_eq_right_iff.mpr fun h => absurd h empty]
        have : (fromSymbol idx x.1 x.2).binding = x.2.binding := rfl
        simp [this,own]

/-- The global definitions of a file are its global symbols with a section, in their order. -/
theorem global_rows {mode idx b f md} (static : Static mode) (ok : catalogue idx b mode f = .ok md) :
    md.object.defs.filter (fun d => d.binding != 0) =
        ((f.symbols.toList.indexed.filter fun x => Defines x.2).map fun x => fromSymbol idx x.1 x.2) ∧
      ∀ d ∈ md.object.defs, ∃ i s, d = fromSymbol idx i s := by
  unfold catalogue declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨out,read,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  have source {x : Nat × Objects.Symbol} {d r} (made : (match mode with
      | .certificate => readDeclaration idx mode f
      | .reference => indexDeclaration idx f
      | .pic => fun row => if gotDeclaration row.2 then pure (none,none) else indexDeclaration idx f row
      | .runtime | .picRuntime => fun row => if runtimeKind row.2 then runtimeDeclaration idx f row else indexDeclaration idx f row) x = .ok (some d,r)) :
      d = fromSymbol idx x.1 x.2 := by
    rcases static with rfl | rfl
    · exact indexed_from made
    · dsimp only at made
      split at made
      · exact runtimed_from made
      · exact indexed_from made
  refine ⟨rows read (fun x _ d r made => source made) fun x _ y r made own => ?_,fun d mem => ?_⟩
  · rcases static with rfl | rfl
    · exact indexed made own
    · dsimp only at made
      split at made
      · exact runtimed made own
      · exact indexed made own
  · obtain ⟨⟨y,r⟩,here,rfl⟩ := List.mem_filterMap.mp mem
    obtain ⟨x,_,made⟩ := (read_map read _).mp here
    exact ⟨_,_,source made⟩

#print axioms global_rows

/-- The definitions of a public name in one file. -/
def named (idx : Nat) (f : FileInfo) (k : Nat) : List Defn :=
  (f.symbols.toList.indexed.filter fun x => Defines x.2 && key x.2.name == k).map fun x => fromSymbol idx x.1 x.2

theorem named_rows {mode idx b f md k} (static : Static mode) (ok : catalogue idx b mode f = .ok md) (public_ : external k = true) :
    md.object.defs.filter (fun d => d.key == k) = named idx f k := by
  obtain ⟨all,source⟩ := global_rows static ok
  have own : md.object.defs.filter (fun d => d.key == k) = (md.object.defs.filter fun d => d.binding != 0).filter fun d => d.key == k := by
    rw [List.filter_filter]
    refine List.filter_congr fun d mem => ?_
    obtain ⟨i,s,rfl⟩ := source d mem
    by_cases h : s.binding = 0
    · have no : (fromSymbol idx i s).key ≠ k := by
        intro e
        simp only [fromSymbol,h,ite_true] at e
        rw [← e,local_key] at public_; cases public_
      simp [no]
    · have : (fromSymbol idx i s).binding ≠ 0 := h
      simp [this]
  rw [own,all,List.filter_map,List.filter_filter,named]
  congr 1
  refine List.filter_congr fun x _ => ?_
  cases h : Defines x.2 with
  | false => simp
  | true =>
    simp only [Defines,Bool.and_eq_true,bne_iff_ne] at h
    simp [fromSymbol,h.1]

/-- The definitions of a name that the reference chooses from: the command's own, then those of each selected file in its
order of loading, without the ones in groups that lost. -/
theorem name_rows {reg arc opt mode i ps xs k} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) (public_ : external k = true) :
    ∃ files : List (Nat × ByteArray × FileInfo), (select i).map Object.fileSlot = none :: files.map (some ·.1) ∧
      (∀ x ∈ files, (reg ++ arc)[x.1]? = some x.2.1 ∧ readInfoAs 8 1 x.2.1 = .ok x.2.2) ∧
      (unmasked i).filter (fun d => d.key == k) =
        (opt.command.defs.filter fun d => d.key == k && !(discarded i).contains d.sectionId) ++
          (files.flatMap fun x => named x.1 x.2.2 k).filter fun d => !(discarded i).contains d.sectionId := by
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
  have each : ∀ os : List Object, (∀ o ∈ os, o ∈ units.map UnitFile.object) → ∃ files : List (Nat × ByteArray × FileInfo),
      os.map Object.fileSlot = files.map (some ·.1) ∧ (∀ x ∈ files, (reg ++ arc)[x.1]? = some x.2.1 ∧ readInfoAs 8 1 x.2.1 = .ok x.2.2) ∧
      (os.flatMap Object.defs).filter (fun d => d.key == k) = files.flatMap fun x => named x.1 x.2.2 k := by
    intro os
    induction os with
    | nil => intro _; exact ⟨[],rfl,by simp,rfl⟩
    | cons o os ih =>
      intro sub
      obtain ⟨files,slots,good,same⟩ := ih fun x m => sub x (List.mem_cons_of_mem _ m)
      obtain ⟨u,unit,rfl⟩ := List.mem_map.mp (sub _ List.mem_cons_self)
      obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map mapped _).mp unit
      obtain ⟨f,md,file,info,obj,_⟩ := input_facts parsed
      refine ⟨(idx,b,f)::files,?_,?_,?_⟩
      · rw [List.map_cons,List.map_cons,slots,obj,(catalogued static file info).2]
      · intro x m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨List.mk_mem_indexed_iff_getElem?.mp at_,file⟩
        · exact good x m
      · rw [List.flatMap_cons,List.filter_append,same,obj,named_rows static info public_,List.flatMap_cons]
  obtain ⟨files,slots,good,same⟩ := each ((units.map UnitFile.object).take reg.length ++ rest) (by
    intro o mem
    rcases List.mem_append.mp mem with h | h
    · exact List.mem_of_mem_take h
    · have := pool o h
      rw [back] at this
      exact List.mem_of_mem_drop this)
  refine ⟨files,by rw [eq,List.map_cons,slots]; rfl,good,?_⟩
  unfold unmasked
  rw [eq,List.flatMap_cons,List.filter_append,List.filter_append,← same]
  simp only [List.filter_filter,Bool.and_comm]

/-- Each global definition of a selected file is one of its symbols. -/
theorem file_defines {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) {o : Object} (mem : o ∈ select i)
    (file : o.fileSlot ≠ none) {e : Defn} (def_ : e ∈ o.defs) (public_ : external e.key = true) :
    ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Objects.Symbol), some idx ∈ (select i).map Object.fileSlot ∧ (reg ++ arc)[idx]? = some b ∧
      readInfoAs 8 1 b = .ok f ∧ f.symbols[j]? = some s ∧ Defines s = true ∧ key s.name = e.key := by
  obtain ⟨rest,lists,filed⟩ := listed static ok
  have there := mem
  rw [lists] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact absurd rfl file
  obtain ⟨idx,b,f,md,at_,read,made,rfl,slot⟩ := filed o mem
  have row : e ∈ md.object.defs.filter fun d => d.key == e.key := List.mem_filter.mpr ⟨def_,beq_self_eq_true _⟩
  rw [named_rows static made public_] at row
  obtain ⟨⟨j,s⟩,ms,_⟩ := List.mem_map.mp row
  obtain ⟨ms,own⟩ := List.mem_filter.mp ms
  rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at ms
  simp only [Bool.and_eq_true,beq_iff_eq] at own
  exact ⟨idx,b,f,j,s,List.mem_map.mpr ⟨_,there,slot⟩,at_,read,ms,own.1,own.2⟩

#print axioms name_rows
#print axioms file_defines

/-! ## Objects that the reference edits first -/

/-- Editing an object keeps its global symbols, with their names and in their order. This is about links without --wrap and
symbol versions, which change names. -/
structure KeepsNames (f g : FileInfo) (symbol : Nat → Nat) : Prop where
  names : ∀ i s t, f.symbols[i]? = some s → s.binding ≠ 0 → g.symbols[symbol i]? = some t → t.name = s.name
  onto : ∀ j t, g.symbols[j]? = some t → Defines t = true → ∃ i s, f.symbols[i]? = some s ∧ s.binding ≠ 0 ∧ symbol i = j
  rising : ∀ i j s t, f.symbols[i]? = some s → f.symbols[j]? = some t → s.binding ≠ 0 → t.binding ≠ 0 → i < j → symbol i < symbol j

private theorem same_list {α : Type} {xs ys : List (Nat × α)} (a : xs.Pairwise fun x y => x.1 < y.1) (b : ys.Pairwise fun x y => x.1 < y.1)
    (mem : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact absurd ((mem y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd ((mem x).mp List.mem_cons_self) List.not_mem_nil
    | cons y ys =>
      rw [List.pairwise_cons] at a b
      have same : x = y := by
        rcases List.mem_cons.mp ((mem x).mp List.mem_cons_self) with h | h
        · exact h
        rcases List.mem_cons.mp ((mem y).mpr List.mem_cons_self) with h' | h'
        · exact h'.symm
        have := b.1 x h; have := a.1 y h'; omega
      subst same
      rw [ih a.2 b.2 fun z => ?_]
      constructor
      · intro m
        rcases List.mem_cons.mp ((mem z).mp (List.mem_cons_of_mem _ m)) with h | h
        · subst h; have := a.1 _ m; omega
        · exact h
      · intro m
        rcases List.mem_cons.mp ((mem z).mpr (List.mem_cons_of_mem _ m)) with h | h
        · subst h; have := b.1 _ m; omega
        · exact h

private theorem indexed_rising {α : Type} (xs : List α) : xs.indexed.Pairwise fun x y => x.1 < y.1 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  simpa [List.getElem_indexed] using lt

/-- The definitions of a name in an edited object come from the same symbols as before, in the same order. `new i` is the
symbol with the new number of `i`. `defined` says that these symbols have a section before exactly if they have one after. -/
theorem moved_rows {f g : FileInfo} {symbol : Nat → Nat} (keeps : KeepsNames f g symbol) {new : Nat → Objects.Symbol}
    (moved : ∀ i s, f.symbols[i]? = some s → s.binding ≠ 0 → g.symbols[symbol i]? = some (new i) ∧ (new i).binding = s.binding)
    (defined : ∀ i s, f.symbols[i]? = some s → s.binding ≠ 0 → (s.sect = 0 ↔ (new i).sect = 0)) (idx k : Nat) :
    named idx g k = (f.symbols.toList.indexed.filter fun x => Defines x.2 && key x.2.name == k).map fun x => fromSymbol idx (symbol x.1) (new x.1) := by
  have have_ {h : FileInfo} {x : Nat × Objects.Symbol} : x ∈ h.symbols.toList.indexed ↔ h.symbols[x.1]? = some x.2 := by
    obtain ⟨i,s⟩ := x
    rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList]
  have list : (g.symbols.toList.indexed.filter fun x => Defines x.2 && key x.2.name == k) =
      (f.symbols.toList.indexed.filter fun x => Defines x.2 && key x.2.name == k).map fun x => (symbol x.1,new x.1) := by
    refine same_list ((indexed_rising _).filter _) ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ ((indexed_rising f.symbols.toList).filter _)
      intro x y mx my lt
      obtain ⟨mx,px⟩ := List.mem_filter.mp mx
      obtain ⟨my,py⟩ := List.mem_filter.mp my
      simp only [Defines,Bool.and_eq_true,bne_iff_ne] at px py
      exact keeps.rising _ _ _ _ (have_.mp mx) (have_.mp my) px.1.1 py.1.1 lt
    · rintro ⟨j,t⟩
      rw [List.mem_filter,have_]
      constructor
      · rintro ⟨at_,p⟩
        dsimp only at at_ p
        rw [Bool.and_eq_true] at p
        obtain ⟨i,s,old,own,rfl⟩ := keeps.onto j t at_ p.1
        obtain ⟨here,bind⟩ := moved i s old own
        obtain rfl := Option.some.inj (at_.symm.trans here)
        refine List.mem_map.mpr ⟨(i,s),List.mem_filter.mpr ⟨have_.mpr old,?_⟩,rfl⟩
        have sect := defined i s old own
        have p1 := p.1
        simp only [Defines,Bool.and_eq_true,bne_iff_ne] at p1
        have : s.sect ≠ 0 := fun h => p1.2 (sect.mp h)
        simp [Defines,own,this,← keeps.names i s _ old own here,p.2]
      · intro m
        obtain ⟨⟨i,s⟩,m,e⟩ := List.mem_map.mp m
        obtain ⟨old,p⟩ := List.mem_filter.mp m
        have old := have_.mp old
        cases e
        simp only [Bool.and_eq_true,Defines,bne_iff_ne] at p old
        obtain ⟨here,bind⟩ := moved i s old p.1.1
        have : (new i).sect ≠ 0 := fun h => p.1.2 ((defined i s old p.1.1).mpr h)
        refine ⟨here,?_⟩
        simp [Defines,bind,p.1.1,this,keeps.names i s _ old p.1.1 here,p.2]
  rw [named,list,List.map_map]
  rfl

#print axioms moved_rows

/-- The reference makes a part for each COMMON symbol that it allocates. -/
theorem common_parts {reg arc opt mode i ps xs} (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) :
    ∀ c ∈ allocations (unmasked i), commonPart opt c ∈ ps := by
  obtain ⟨units,_,more⟩ := bind_read ok
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨rfl,rfl,_⟩ := assembled
  exact fun c m => List.mem_append_right _ (List.mem_map_of_mem m)

#print axioms common_parts
end LinkReference.Targets
