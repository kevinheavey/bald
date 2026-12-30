import ShortOfferProofs
import SystemLinkProviderProofs

/-! Both descriptions take a name that no object defines from the same library: the first one that has it. -/
namespace Short
open SystemLink (SharedFile Outlook Choosing Entered Input)
open CoreLink (letters)

/-- What a library is for one name, in both descriptions: the same symbols, and only one of them has the name. -/
structure Answers (n : String) (look : Outlook) (o : Object) (lib : SharedFile) : Prop where
  same : SameLibrary o.rows lib
  usual : ∀ r ∈ o.rows, UsualRow r
  small : ∀ r ∈ o.rows, r.visibility < 4
  plain : ∀ r ∈ o.rows, VersionRow r → letters n ∉ r.names
  once : ∀ r ∈ o.rows, ∀ s ∈ o.rows, r.defines = true → s.defines = true → letters n ∈ r.names → letters n ∈ s.names → r = s

/-- The row of a library that defines a name. -/
def Object.row (o : Object) (n : Name) : Option NameRow := o.rows.find? fun r => r.defines && r.names.contains n

variable {n : String} {look : Outlook} {o : Object} {lib : SharedFile}

private theorem supplier_offers : (lib.supplier look n).isSome = true ↔ ∃ a ∈ (lib.summary look).offers, a.name = n := by
  rw [← SharedFile.first_offer,Option.isSome_map,List.find?_isSome]
  simp only [Array.mem_toList_iff,beq_iff_eq]

/-- A library has the name in one description exactly if it has it in the other. -/
theorem Answers.has (h : Answers n look o lib) (free : n ∉ look.supplied) : (o.row (letters n)).isSome = true ↔ (lib.supplier look n).isSome = true := by
  rw [supplier_offers,library_offers h.same h.usual h.small free h.plain]
  unfold Object.row
  rw [List.find?_isSome]
  simp only [Bool.and_eq_true,List.contains_iff_mem]

/-- And then it's the same symbol. -/
theorem Answers.symbol (h : Answers n look o lib) (free : n ∉ look.supplied) {i : Nat} (at_ : lib.supplier look n = some i) :
    ∃ r, o.row (letters n) = some r ∧ SameShared r lib.symbols[i]! := by
  obtain ⟨lt,answers⟩ : i < lib.symbols.size ∧ lib.answersTo look n i = true :=
    ⟨List.mem_range.mp (List.mem_of_find?_eq_some at_),List.find?_some at_⟩
  unfold SharedFile.answersTo at answers
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,Option.any_eq_true] at answers
  have my : lib.symbols[i]! ∈ lib.symbols := by rw [getElem!_pos lib.symbols i lt]; exact Array.getElem_mem lt
  obtain ⟨r,mr,s,def_,has⟩ := symbol_row h.same h.usual h.small my answers.1 (n := n)
    (answers.2.imp (fun a => ⟨a.1.1,a.2.symm⟩) fun ⟨v,version,same⟩ => ⟨v,version,same.symm⟩)
  obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp ((h.has free).mpr (by rw [at_]; rfl))
  have real := List.find?_some found
  simp only [Bool.and_eq_true,List.contains_iff_mem] at real
  exact ⟨r,by rw [found,h.once t (List.mem_of_find?_eq_some found) r mr real.1 def_ real.2 has],s⟩

private theorem agree_split {R : Object → SharedFile → Prop} : ∀ {os : List Object} {before after : List SharedFile} {l : SharedFile}, Agree R os (before ++ l :: after) →
    ∃ bs o as, os = bs ++ o :: as ∧ Agree R bs before ∧ R o l ∧ Agree R as after
  | _, [], _, _, h => by cases h with | cons r rest => exact ⟨[],_,_,rfl,.nil,r,rest⟩
  | _, b :: before, _, _, h => by
    cases h with
    | cons r rest =>
      obtain ⟨bs,o,as,rfl,h1,h2,h3⟩ := agree_split rest
      exact ⟨_ :: bs,o,as,rfl,.cons r h1,h2,h3⟩

private theorem none_supplied {os : List Object} {ls : List SharedFile} (h : ∀ o ∈ os, ∃ l ∈ ls, Answers n look o l) (free : n ∉ look.supplied)
    (none_ : ∀ l ∈ ls, l.supplier look n = none) : os.findSome? (fun o => (o.row (letters n)).map (o,·)) = none := by
  rw [List.findSome?_eq_none_iff]
  intro o mem
  obtain ⟨l,ml,a⟩ := h o mem
  cases at_ : o.row (letters n) with
  | none => rfl
  | some r => have := (a.has free).mp (by rw [at_]; rfl); rw [none_ l ml] at this; cases this

/-- **The first library that has the name supplies it, in both descriptions**, and the symbol is the same. Neither the script nor an object defines the name. -/
theorem supplied_same {x : Inputs} {q : SystemLink.Request} {inputs : List Input} {c : Choosing} {es : List Entered} (h : q.Chooses inputs c es)
    (script : n ∉ q.assigned) (objects : ∀ a b lost, Entered.object a b lost ∈ es → ∀ o ∈ (a.summary lost).offers, o.name ≠ n)
    (same : Agree (Answers n q.supplied) (libraries x) (es.filterMap Entered.library?)) (free : n ∉ q.supplied.supplied) :
    supplied x (letters n) = none ∧ c.owner n = (.undefined,false) ∨
      ∃ o l r k i, Answers n q.supplied o l ∧ supplied x (letters n) = some (o,r) ∧ c.libraries[k]? = some l ∧ c.owner n = (.shared k i,false) ∧
        SameShared r l.symbols[i]! := by
  have shape : supplied x (letters n) = (libraries x).findSome? fun o => (o.row (letters n)).map (o,·) := rfl
  rw [shape]
  rcases h.provider script objects with ⟨none_,own⟩ | ⟨before,l,s,after,i,k,rfl,none_,at_,lib,own⟩
  · refine .inl ⟨none_supplied (fun _ => same.mem_left) free fun l ml => ?_,own⟩
    obtain ⟨e,me,at_⟩ := List.mem_filterMap.mp ml
    cases e with
    | object _ _ _ => cases at_
    | shared l' s => cases at_; exact none_ _ _ me
  · rw [List.filterMap_append,List.filterMap_cons] at same
    obtain ⟨bs,o,as,split_,h1,a,_⟩ := agree_split same
    obtain ⟨r,row,t⟩ := a.symbol free at_
    refine .inr ⟨o,l,r,k,i,a,?_,lib,own,t⟩
    rw [split_,List.findSome?_append,none_supplied (fun _ => h1.mem_left) free fun l' ml => ?_]
    · simp [row]
    · obtain ⟨e,me,at_⟩ := List.mem_filterMap.mp ml
      cases e with
      | object _ _ _ => cases at_
      | shared l'' s => cases at_; exact none_ _ _ me

/-- Where a name that no object defines comes from, in both descriptions: nowhere, or from the same symbol of the same library. -/
def SuppliedAlike (n : String) (look : Outlook) (x : Inputs) (c : Choosing) : Prop :=
  supplied x (letters n) = none ∧ c.owner n = (.undefined,false) ∨
    ∃ o l r k i, Answers n look o l ∧ supplied x (letters n) = some (o,r) ∧ c.libraries[k]? = some l ∧ c.owner n = (.shared k i,false) ∧ SameShared r l.symbols[i]!

/-- Each library of the one list is in the other. A command can name a library twice, and then the Lean linker takes it once. -/
structure SameLibraries (R : Object → SharedFile → Prop) (os : List Object) (ls : List SharedFile) : Prop where
  left : ∀ o ∈ os, ∃ l ∈ ls, R o l
  right : ∀ l ∈ ls, ∃ o ∈ os, R o l

/-- The same without the order of loading, which a group can change, if only one library has the name. -/
theorem supplied_single {x : Inputs} {q : SystemLink.Request} {inputs : List Input} {c : Choosing} {es : List Entered} (h : q.Chooses inputs c es)
    (script : n ∉ q.assigned) (objects : ∀ a b lost, Entered.object a b lost ∈ es → ∀ o ∈ (a.summary lost).offers, o.name ≠ n)
    (same : SameLibraries (Answers n q.supplied) (libraries x) c.libraries.toList) (free : n ∉ q.supplied.supplied)
    (one : ∀ o ∈ libraries x, ∀ u ∈ libraries x, (o.row (letters n)).isSome = true → (u.row (letters n)).isSome = true → o.bytes = u.bytes) : SuppliedAlike n q.supplied x c := by
  have shape : supplied x (letters n) = (libraries x).findSome? fun o => (o.row (letters n)).map (o,·) := rfl
  have perm := h.history.libraries
  unfold SuppliedAlike
  rw [shape]
  rcases h.provider script objects with ⟨none_,own⟩ | ⟨before,l,s,after,i,k,rfl,_,at_,lib,own⟩
  · refine .inl ⟨none_supplied same.left free fun l ml => ?_,own⟩
    obtain ⟨e,me,at_⟩ := List.mem_filterMap.mp (perm.mem_iff.mp ml)
    cases e with
    | object _ _ _ => cases at_
    | shared l' s => cases at_; exact none_ _ _ me
  · obtain ⟨o,mo,a⟩ := same.right l (Array.mem_toList_iff.mpr (Array.mem_of_getElem? lib))
    obtain ⟨r,row,t⟩ := a.symbol free at_
    have some_ : ((libraries x).findSome? fun o => (o.row (letters n)).map (o,·)).isSome = true := by
      rw [List.findSome?_isSome_iff]; exact ⟨o,mo,by rw [row]; rfl⟩
    obtain ⟨⟨o',r'⟩,found⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨_,w,_,split_,here,_⟩ := List.findSome?_eq_some_iff.mp found
    obtain ⟨t',row',made⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj made
    have twin : w.rows = o.rows := by
      have := one w (by rw [split_]; simp) o mo (by rw [row']; rfl) (by rw [row]; rfl)
      unfold Object.rows
      rw [this]
    have same_ : t' = r := by
      unfold Object.row at row row'
      rw [twin,row] at row'
      exact (Option.some.inj row').symm
    subst same_
    exact .inr ⟨w,l,_,k,i,⟨twin ▸ a.same,twin ▸ a.usual,twin ▸ a.small,twin ▸ a.plain,twin ▸ a.once⟩,found,lib,own,t⟩

end Short
