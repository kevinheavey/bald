import ShortInsistProofs

/-! Both descriptions give a name the same visibility: the strictest one that any object asks for. -/
namespace Short
open SystemLink (Choosing Note Loaded Resolved ObjectFile strict noted)
open CoreLink (letters)

/-- `v` is the strictest of these visibilities. The number 0 is the one that asks for nothing. -/
def Strictest (all : Nat → Prop) (v : Nat) : Prop := (v = 0 ∨ all v) ∧ ∀ w, all w → w ≠ 0 → v ≠ 0 ∧ v ≤ w

variable {all more : Nat → Prop} {v w : Nat}

theorem Strictest.unique (h : Strictest all v) (k : Strictest all w) : v = w := by
  by_cases z : v = 0
  · by_cases y : w = 0
    · omega
    · exact absurd z (h.2 w (k.1.resolve_left y) y).1
  · have := k.2 v (h.1.resolve_left z) z
    have := h.2 w (k.1.resolve_left this.1) this.1
    omega

theorem Strictest.congr (h : Strictest all v) (same : ∀ w, w ≠ 0 → (all w ↔ more w)) : Strictest more v := by
  refine ⟨?_,fun w mem some_ => h.2 w ((same w some_).mpr mem) some_⟩
  by_cases z : v = 0
  · exact .inl z
  · exact .inr ((same v z).mp (h.1.resolve_left z))

theorem Strictest.add (h : Strictest all v) (w : Nat) : Strictest (fun u => all u ∨ u = w) (strict v w) := by
  unfold strict
  by_cases z : v = 0
  · rw [ite_eq_left (by simpa using z)]
    refine ⟨.inr (.inr rfl),?_⟩
    rintro u (mem | rfl) some_
    · exact absurd z (h.2 u mem some_).1
    · exact ⟨some_,Nat.le_refl _⟩
  · rw [ite_eq_right (by simpa using z)]
    by_cases y : w = 0
    · rw [ite_eq_left (by simpa using y)]
      refine ⟨.inr (.inl (h.1.resolve_left z)),?_⟩
      rintro u (mem | rfl) some_
      · exact h.2 u mem some_
      · exact absurd y some_
    · rw [ite_eq_right (by simpa using y)]
      refine ⟨?_,?_⟩
      · rcases Nat.le_total v w with le | le
        · rw [Nat.min_eq_left le]; exact .inr (.inl (h.1.resolve_left z))
        · rw [Nat.min_eq_right le]; exact .inr (.inr rfl)
      · rintro u (mem | rfl) some_
        · have := h.2 u mem some_; omega
        · omega

/-- Going through a list keeps the strictest visibility so far. -/
theorem strictest_fold {α : Type} {step : Nat → α → Nat} {asks : α → Nat → Prop} (one : ∀ {all v} a, Strictest all v → Strictest (fun u => all u ∨ asks a u) (step v a)) :
    ∀ (xs : List α) {all : Nat → Prop} {v : Nat}, Strictest all v → Strictest (fun u => all u ∨ ∃ a ∈ xs, asks a u) (xs.foldl step v)
  | [], _, _, h => h.congr fun w _ => by simp
  | a :: xs, _, _, h => by
    rw [List.foldl_cons]
    refine (strictest_fold one xs (one a h)).congr fun w _ => ?_
    simp only [List.mem_cons,exists_eq_or_imp,or_assoc]

theorem strictest_none : Strictest (fun _ => False) 0 := ⟨.inl rfl,fun _ no => no.elim⟩

/-- What the short description reads as the visibility of symbol `i`. -/
def Object.seen (o : Object) (i : Nat) : Nat := byte o.bytes ((o.sections.toList.find? (·.kind == 2)).elim 0 (·.offset)+24*i+5) % 4

/-- The visibility that the short description gives a name by GNU ld's rules, if no `--defsym` has it. -/
theorem visibility_strictest {x : Inputs} {n : Name} (gnu : ∀ o ∈ plainObjects x, o.lld = false) (alone : ∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.name = n → s.same = none) :
    Strictest (fun w => ∃ o ∈ plainObjects x, ∃ i s, o.symbols[i]? = some s ∧ s.name = n ∧ s.bind ≠ 0 ∧ o.seen i = w) (visibility x n) := by
  unfold visibility
  have only : (plainObjects x).toList.flatMap (fun o => o.symbols.toList.filterMap fun s => if s.name = n ∧ !o.lld then s.same.map (·.1) else none) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro o mo
    rw [List.filterMap_eq_nil_iff]
    intro s ms
    split
    · rename_i called; rw [alone o (Array.mem_toList_iff.mp mo) s (Array.mem_toList_iff.mp ms) called.1]; rfl
    · rfl
  rw [only]
  dsimp only
  rw [← Array.foldl_toList]
  refine (strictest_fold (asks := fun (o : Object) w => ∃ i s, o.judged[i]? = some s ∧ s.name = n ∧ s.bind ≠ 0 ∧ o.seen i = w) ?_ _ strictest_none).congr fun w _ => by
    simp only [false_or,Array.mem_toList_iff]
    refine exists_congr fun o => and_congr_right fun mo => ?_
    unfold Object.judged
    rw [gnu o mo]
    simp only [Bool.false_eq_true,ite_false]
  intro all v o h
  refine (strictest_fold (asks := fun (p : Symbol × Nat) w => p.1.name = n ∧ p.1.bind ≠ 0 ∧ o.seen p.2 = w) ?_ _ h).congr fun w _ => ?_
  · rintro all v ⟨s,i⟩ h
    dsimp only
    change Strictest _ (if ([n].contains s.name = false || s.bind == 0 || o.seen i == 0) = true then v else if (v == 0) = true then o.seen i else min v (o.seen i))
    by_cases takes : s.name = n ∧ s.bind ≠ 0
    · have := h.add (o.seen i)
      have equal : (if ([n].contains s.name = false || s.bind == 0 || o.seen i == 0) = true then v else if (v == 0) = true then o.seen i else min v (o.seen i)) = strict v (o.seen i) := by
        unfold strict
        by_cases z : o.seen i = 0 <;> by_cases y : v = 0 <;> simp [takes.1,takes.2,z,y]
      rw [equal]
      exact this.congr fun u _ => by simp [takes.1,takes.2,eq_comm]
    · have equal : (if ([n].contains s.name = false || s.bind == 0 || o.seen i == 0) = true then v else if (v == 0) = true then o.seen i else min v (o.seen i)) = v := by
        rw [ite_eq_left]
        by_cases called : s.name = n
        · have : s.bind = 0 := by apply Classical.byContradiction; intro no; exact takes ⟨called,no⟩
          simp [this]
        · simp [called]
      rw [equal]
      exact h.congr fun u _ => by simp only [← and_assoc]; simp [takes]
  · refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨⟨s,i⟩,mem,rest⟩
      exact ⟨i,s,by simpa [List.mem_zipIdx_iff_getElem?] using mem,rest⟩
    · rintro ⟨i,s,at_,rest⟩
      exact ⟨(s,i),by simpa [List.mem_zipIdx_iff_getElem?] using at_,rest⟩

theorem noted_strictest (log : List Note) (n : String) : Strictest (fun w => ∃ m ∈ log, m.name = n ∧ m.visibility = w) (noted log n) := by
  unfold noted
  refine (strictest_fold (asks := fun (m : Note) w => m.visibility = w) (fun m h => (h.add m.visibility).congr fun u _ => by rw [eq_comm]) _ strictest_none).congr fun w _ => ?_
  simp only [false_or,List.mem_filter,beq_iff_eq,and_assoc]

/-- --exclude-libs hides this symbol: its archive is named, and the definition stays. For LLD it also has to win. -/
def conceals (c : Choosing) (f i : Nat) : Bool :=
  let file := c.files[f]!
  let s := file.symbols[i]!
  file.withheld && s.location != .undefined && !file.loses c.dropped[f]! s &&
    (!c.strictest || ((c.owner ((SystemLink.definedNames s.name).headD s.name)).1 matches .common ..) || (c.owner ((SystemLink.definedNames s.name).headD s.name)).1 == .regular f i)

/-- What a symbol without a version makes the Lean linker note. -/
private theorem one_note {ch : Choosing} (plain : ∀ f ∈ ch.files, ∀ s ∈ f.symbols, s.binding ≠ 0 → s.name.splitOn "@" = [s.name]) {f i : Nat}
    (lt : f < ch.files.size) (li : i < ch.files[f]!.symbols.size) (global : ch.files[f]!.symbols[i]!.binding ≠ 0) : ch.mentions f i =
      [⟨ch.files[f]!.symbols[i]!.name,ch.files[f]!.symbols[i]!.location == .undefined && ch.files[f]!.symbols[i]!.binding != 2 || ch.files[f]!.symbols[i]!.location == .common,true,false,
        ch.machine.variant ch.files[f]!.symbols[i]!.other,if ch.overruled f i then 0 else if conceals ch f i then SystemLink.strict ch.files[f]!.symbols[i]!.visibility 2
          else ch.files[f]!.symbols[i]!.visibility⟩] := by
  have mf : ch.files[f]! ∈ ch.files := by rw [getElem!_pos _ f lt]; exact Array.getElem_mem lt
  have ms : ch.files[f]!.symbols[i]! ∈ ch.files[f]!.symbols := by rw [getElem!_pos ch.files[f]!.symbols i li]; exact Array.getElem_mem li
  have names := plain _ mf _ ms global
  have reference := (plain_names names).1
  have definition : SystemLink.definedNames ch.files[f]!.symbols[i]!.name = [ch.files[f]!.symbols[i]!.name] := by unfold SystemLink.definedNames; rw [names]
  change (ch.files[f]!.symbols[i]!.notes ch.machine ch.files[f]! ch.dropped[f]!).map (fun n =>
    {n with visibility := (if ch.overruled f i then 0 else if conceals ch f i then SystemLink.strict n.visibility 2 else n.visibility)}) = _
  generalize conceals ch f i = c
  unfold SystemLink.InputSymbol.notes
  simp only [reference,definition]
  rw [ite_eq_right (by simpa using global)]
  split <;> simp

/-- What a symbol of an object says about the visibility of its name. GNU ld doesn't listen to a definition that loses with --allow-multiple-definition
(`overruled`). No option hides one of these symbols. -/
theorem noted_heard {ch : Choosing} {roots : List String} {n : String} {w : Nat} (some_ : w ≠ 0)
    (clear : ∀ f i, Mentioned ch n f i → ch.files[f]!.symbols[i]!.name = n → ch.overruled f i = false → conceals ch f i = false)
    (plain : ∀ f ∈ ch.files, ∀ s ∈ f.symbols, s.binding ≠ 0 → s.name.splitOn "@" = [s.name]) (order : ∀ f, Loaded.object f ∈ ch.order → f < ch.files.size) :
    (∃ m ∈ Resolved.notes ch roots, m.name = n ∧ m.visibility = w) ↔
      ∃ f i, Mentioned ch n f i ∧ ch.files[f]!.symbols[i]!.name = n ∧ ch.files[f]!.symbols[i]!.visibility = w ∧ ch.overruled f i = false := by
  constructor
  · rintro ⟨m,mem,name,seen⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
      exact absurd seen.symm some_
    · obtain ⟨l,ml,mem⟩ := List.mem_flatMap.mp mem
      have ml := Array.mem_toList_iff.mp ml
      match l,mem with
      | .script,mem => cases mem
      | .shared l,mem =>
        unfold Loaded.notes SystemLink.SharedFile.notes at mem
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        exact absurd seen.symm some_
      | .object f,mem =>
        obtain ⟨i,mi,mem⟩ := List.mem_flatMap.mp mem
        rw [List.mem_range'_1] at mi
        have global : ch.files[f]!.symbols[i]!.binding ≠ 0 := by
          intro z
          unfold Choosing.mentions SystemLink.InputSymbol.notes at mem
          simp [z] at mem
        rw [one_note plain (order f ml) (by omega) global] at mem
        cases List.mem_singleton.mp mem
        dsimp only at name seen
        have there : Mentioned ch n f i := ⟨ml,by omega,global⟩
        cases over : ch.overruled f i with
        | true => rw [over] at seen; exact absurd seen.symm some_
        | false =>
          rw [over,clear f i there name over] at seen
          exact ⟨f,i,there,name,seen,over⟩
  · rintro ⟨f,i,there,name,seen,heard⟩
    refine ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr there.file,List.mem_flatMap.mpr ⟨i,?_,by
      rw [one_note plain (order f there.file) there.symbol.2 there.global]; exact List.mem_singleton_self _⟩⟩),name,?_⟩
    · rw [List.mem_range'_1]; have := there.symbol; omega
    · dsimp only
      rw [heard,clear f i there name heard]; exact seen

/-- If a name stays visible to other modules, no option hides a symbol with it. -/
theorem noted_open {ch : Choosing} {roots : List String} {n : String} (visible : noted (Resolved.notes ch roots) n = 0 ∨ noted (Resolved.notes ch roots) n = 3)
    (plain : ∀ f ∈ ch.files, ∀ s ∈ f.symbols, s.binding ≠ 0 → s.name.splitOn "@" = [s.name]) (order : ∀ f, Loaded.object f ∈ ch.order → f < ch.files.size)
    {f i : Nat} (there : Mentioned ch n f i) (name : ch.files[f]!.symbols[i]!.name = n) (heard : ch.overruled f i = false) : conceals ch f i = false := by
  rw [Bool.eq_false_iff]
  intro yes
  have low : SystemLink.strict ch.files[f]!.symbols[i]!.visibility 2 ≠ 0 ∧ SystemLink.strict ch.files[f]!.symbols[i]!.visibility 2 ≤ 2 := by
    unfold SystemLink.strict; split
    · decide
    · next h => simp at h ⊢; omega
  have says : ∃ m ∈ Resolved.notes ch roots, m.name = n ∧ m.visibility = SystemLink.strict ch.files[f]!.symbols[i]!.visibility 2 := by
    refine ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr there.file,List.mem_flatMap.mpr ⟨i,?_,by
      rw [one_note plain (order f there.file) there.symbol.2 there.global]; exact List.mem_singleton_self _⟩⟩),name,?_⟩
    · rw [List.mem_range'_1]; have := there.symbol; omega
    · dsimp only; rw [heard,yes]; rfl
  have least := (noted_strictest (Resolved.notes ch roots) n).2 _ says low.1
  omega

/-- What a symbol of an object says about the visibility of its name. No option hides the names of an archive or keeps the first of several definitions. -/
theorem noted_seen {ch : Choosing} {roots : List String} {n : String} {w : Nat} (some_ : w ≠ 0) (first : ch.multiple = false) (shown : ∀ f ∈ ch.files, f.withheld = false)
    (plain : ∀ f ∈ ch.files, ∀ s ∈ f.symbols, s.binding ≠ 0 → s.name.splitOn "@" = [s.name]) (order : ∀ f, Loaded.object f ∈ ch.order → f < ch.files.size) :
    (∃ m ∈ Resolved.notes ch roots, m.name = n ∧ m.visibility = w) ↔
      ∃ f i, Mentioned ch n f i ∧ ch.files[f]!.symbols[i]!.name = n ∧ ch.files[f]!.symbols[i]!.visibility = w := by
  rw [noted_heard some_ (fun f i there _ _ => by
    have : ch.files[f]!.withheld = false := shown _ (by rw [getElem!_pos _ f (order f there.file)]; exact Array.getElem_mem _)
    simp [conceals,this]) plain order]
  refine exists_congr fun f => exists_congr fun i => and_congr Iff.rfl (and_congr Iff.rfl ⟨(·.1),fun h => ⟨h,?_⟩⟩)
  simp [Choosing.overruled,first]

/-- **Both descriptions give a name the same visibility.** `log` is what the Lean linker notes about names, and `seen` says that both read the same visibilities in the objects. -/
theorem seen_same {x : Inputs} (gnu : ∀ o ∈ plainObjects x, o.lld = false) {ch : Choosing} {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} {es : List SystemLink.Entered} (h : ch.History base needs es)
    (same : SameObjects x ch) (seen : ∀ f < ch.files.size, ∀ i < ch.files[f]!.symbols.size, i ≠ 0 → (plainObjects x)[f]!.seen i = ch.files[f]!.symbols[i]!.visibility)
    (first : ch.multiple = false) (shown : ∀ f ∈ ch.files, f.withheld = false) {log : List Note} {roots : List String}
    (marks : ∀ m : Note, m ≠ {name := m.name} → (m ∈ log ↔ m ∈ Resolved.notes ch roots)) (n : String) : visibility x (letters n) = noted log n := by
  have order : ∀ f, Loaded.object f ∈ ch.order → f < ch.files.size := fun f mem => ordered_file h mem
  have object_ : ∀ o ∈ plainObjects x, ∃ f, f < ch.files.size ∧ o = (plainObjects x)[f]! := by
    intro o mo
    obtain ⟨f,lt,rfl⟩ := Array.mem_iff_getElem.mp mo
    exact ⟨f,same.size ▸ lt,(getElem!_pos _ f lt).symm⟩
  have plain : ∀ f ∈ ch.files, ∀ s ∈ f.symbols, s.binding ≠ 0 → s.name.splitOn "@" = [s.name] := by
    intro g mg s ms _
    obtain ⟨f,lt,rfl⟩ := Array.mem_iff_getElem.mp mg
    obtain ⟨i,li,rfl⟩ := Array.mem_iff_getElem.mp ms
    have := (same.same f (same.size ▸ lt)).plain i (by rw [getElem!_pos ch.files f lt]; exact li)
    rwa [getElem!_pos ch.files f lt,getElem!_pos ch.files[f].symbols i li] at this
  have alone : ∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.name = letters n → s.same = none := by
    intro o mo s ms _
    obtain ⟨f,lt,rfl⟩ := object_ o mo
    obtain ⟨i,at_⟩ := Array.getElem?_of_mem ms
    have o := same.same f (same.size ▸ lt)
    by_cases z : i = 0
    · subst z; exact (o.first s at_).2.1
    · exact (o.symbols i s at_ z).2.2.2.1
  refine (visibility_strictest gnu alone).unique ((noted_strictest log n).congr fun w some_ => ?_)
  have notes : (∃ m ∈ log, m.name = n ∧ m.visibility = w) ↔ ∃ m ∈ Resolved.notes ch roots, m.name = n ∧ m.visibility = w := by
    refine exists_congr fun m => ⟨fun ⟨mem,name,v⟩ => ⟨(marks m fun e => ?_).mp mem,name,v⟩,fun ⟨mem,name,v⟩ => ⟨(marks m fun e => ?_).mpr mem,name,v⟩⟩ <;>
      (rw [e] at v; exact some_ v.symm)
  rw [notes,noted_seen some_ first shown plain order]
  constructor
  · rintro ⟨f,i,there,name,v⟩
    have lt := order f there.file
    have o := same.same f (same.size ▸ lt)
    have li : i < (plainObjects x)[f]!.symbols.size := o.count ▸ there.symbol.2
    have row : (plainObjects x)[f]!.symbols[i]? = some (plainObjects x)[f]!.symbols[i]! := by rw [getElem!_pos _ i li]; exact Array.getElem?_eq_getElem li
    have ne : i ≠ 0 := by have := there.symbol.1; omega
    obtain ⟨called,bind,_⟩ := o.symbols i _ row ne
    refine ⟨(plainObjects x)[f]!,?_,i,_,row,by rw [← called,name],by rw [← bind]; exact there.global,by rw [seen f lt i there.symbol.2 ne]; exact v⟩
    have := same.size ▸ lt
    rw [getElem!_pos _ f this]; exact Array.getElem_mem this
  · rintro ⟨o,mo,i,s,row,name,global,v⟩
    obtain ⟨f,lt,rfl⟩ := object_ o mo
    have o := same.same f (same.size ▸ lt)
    have ne : i ≠ 0 := by rintro rfl; exact global (o.first s row).1
    have li : i < ch.files[f]!.symbols.size := by rw [o.count]; exact (Array.getElem?_eq_some_iff.mp row).1
    obtain ⟨called,bind,_⟩ := o.symbols i _ row ne
    have name : ch.files[f]!.symbols[i]!.name = n := SystemLink.letters_injective (called.trans name)
    exact ⟨f,i,⟨same.listed f lt,⟨by omega,li⟩,by rw [bind]; exact global⟩,name,by rw [← seen f lt i li ne]; exact v⟩

end Short
