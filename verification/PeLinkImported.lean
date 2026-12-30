import PeLinkStages

/-! Which imports in a file make the stage `Imported` true. `ImportNeed` is a row of Bald's import planner in plain types, and `Grants` says what a file has
to import for such rows. A proof about Bald's Rust shows `Grants`, and this shows what follows for the claim. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Std

/-- An import that the program needs: the DLL, the symbol that objects use and what the DLL exports. -/
structure ImportNeed where
  library : String
  symbol : String
  source : ImportName
  deriving DecidableEq, Repr, Inhabited

/-- What the file has for an import. A DLL that is loaded late is asked by name alone, so there is no hint. -/
def shown (late : Bool) : ImportName → ImportName
  | .named a h => .named a (if late then 0 else h)
  | .ordinal n => .ordinal n

theorem shown_now (s : ImportName) : shown false s = s := by cases s <;> rfl

/-- **What the libraries of a file have to be for `needs`.** The slot of a symbol is at `slot`. Nothing comes without need, since Windows does not
start a program if a DLL or a name is missing. -/
structure ImportNeed.Grants (libraries : List Import) (needs : List ImportNeed) (slot : String → Option Nat) (delayed : Bool) : Prop where
  every : ∀ n ∈ needs, ∃ a, slot n.symbol = some a ∧ ∃ m ∈ libraries, m.library.toLower = n.library.toLower ∧ (a,shown delayed n.source) ∈ m.slots
  nothing_else : ∀ m ∈ libraries, m.delayed = delayed ∧ m.slots ≠ #[] ∧
    ∀ s ∈ m.slots, ∃ n ∈ needs, slot n.symbol = some s.1 ∧ m.library.toLower = n.library.toLower ∧ s.2 = shown delayed n.source

/-- A symbol has one meaning and a slot of its own. -/
structure ImportNeed.Apart (needs : List ImportNeed) (slot : String → Option Nat) : Prop where
  slots : ∀ n ∈ needs, ∀ m ∈ needs, ∀ a, slot n.symbol = some a → slot m.symbol = some a → n = m

/-- The addresses of two tables as one. -/
def ImportNeed.both (one two : String → Option Nat) (name : String) : Option Nat := one name <|> two name

/-- **Ordinary and delayed imports are in two tables**, each with slots of its own. Together they are as one, if no symbol is in both. -/
theorem ImportNeed.join {early late : List ImportNeed} {now later : List Import} {one two : String → Option Nat} (first : ImportNeed.Grants now early one false)
    (second : ImportNeed.Grants later late two true) (a : ImportNeed.Apart early one) (b : ImportNeed.Apart late two) (other : ∀ n ∈ late, one n.symbol = none)
    (away : ∀ n ∈ early, ∀ m ∈ late, ∀ p, one n.symbol = some p → two m.symbol ≠ some p) :
    ImportNeed.Grants now early (ImportNeed.both one two) false ∧ ImportNeed.Grants later late (ImportNeed.both one two) true ∧ ImportNeed.Apart (early ++ late) (ImportNeed.both one two) := by
  have left_ : ∀ n ∈ early, ImportNeed.both one two n.symbol = one n.symbol := by
    intro n hn
    obtain ⟨p,at_,_⟩ := first.every n hn
    simp [ImportNeed.both,at_]
  have right_ : ∀ n ∈ late, ImportNeed.both one two n.symbol = two n.symbol := by
    intro n hn
    simp [ImportNeed.both,other n hn]
  refine ⟨⟨fun n hn => by rw [left_ n hn]; exact first.every n hn,fun m hm => ?_⟩,⟨fun n hn => by rw [right_ n hn]; exact second.every n hn,fun m hm => ?_⟩,⟨?_⟩⟩
  · obtain ⟨slow,full,each⟩ := first.nothing_else m hm
    refine ⟨slow,full,fun s hs => ?_⟩
    obtain ⟨n,hn,at_,rest⟩ := each s hs
    exact ⟨n,hn,by rw [left_ n hn]; exact at_,rest⟩
  · obtain ⟨slow,full,each⟩ := second.nothing_else m hm
    refine ⟨slow,full,fun s hs => ?_⟩
    obtain ⟨n,hn,at_,rest⟩ := each s hs
    exact ⟨n,hn,by rw [right_ n hn]; exact at_,rest⟩
  · intro n hn m hm p one_ two_
    rcases List.mem_append.mp hn with hn | hn <;> rcases List.mem_append.mp hm with hm | hm
    · rw [left_ n hn] at one_; rw [left_ m hm] at two_
      exact a.slots n hn m hm p one_ two_
    · rw [left_ n hn] at one_; rw [right_ m hm] at two_
      exact absurd two_ (away n hn m hm p one_)
    · rw [right_ n hn] at one_; rw [left_ m hm] at two_
      exact absurd one_ (away m hm n hn p two_)
    · rw [right_ n hn] at one_; rw [right_ m hm] at two_
      exact b.slots n hn m hm p one_ two_

/-- The needs come from import records of the link. -/
def ImportNeed.From (l : Link) (needs : List ImportNeed) : Prop :=
  ∀ n ∈ needs, ∃ (f : Nat) (i : ImportFile), l.resolved.files[f]? = some (.import i) ∧ n = ⟨i.library,i.symbol,i.source⟩

private theorem found {β : Type} {a : Nat} {v : β} : ∀ (l : List (Nat × β)) (m : HashMap Nat β), (∀ p ∈ l, p.1 = a → p.2 = v) →
    (m[a]? = some v ∨ (a,v) ∈ l) → (m.insertMany l)[a]? = some v
  | [], m, _, h => by simpa using h
  | p :: l, m, only, h => by
    rw [HashMap.insertMany_cons]
    refine found l _ (fun q mem => only q (List.mem_cons_of_mem _ mem)) ?_
    rw [HashMap.getElem?_insert]
    by_cases eq : p.1 = a
    · exact .inl (by simp [eq,only p (List.mem_cons_self ..) eq])
    · rcases h with h | h
      · exact .inl (by simp [eq,h])
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl eq
        · exact .inr h

/-- What the loader has for an address, if all entries for it say the same. -/
theorem output_imports {b : ByteArray} {v : View} {r : Runtime} {x : Output} (read : output b v r = .ok x) {m : Import} (mem : m ∈ v.imports.toList)
    {a : Nat} {source : ImportName} (at_ : (a,source) ∈ m.slots)
    (only : ∀ k ∈ v.imports.toList, ∀ s ∈ k.slots, s.1 = a → (k.library.toLower,k.delayed,s.2) = (m.library.toLower,m.delayed,source)) :
    x.imports[a]? = some (m.library.toLower,m.delayed,source) := by
  have is : x.imports = .ofList (v.imports.toList.flatMap fun m => m.slots.toList.map fun s => (s.1,m.library.toLower,m.delayed,s.2)) := by
    unfold output at read
    split at read <;> obtain ⟨_,_,read⟩ := bind_ok.mp read <;> cases read <;> rfl
  rw [is,HashMap.ofList_eq_insertMany_empty]
  refine found _ _ ?_ (.inr (List.mem_flatMap.mpr ⟨m,mem,List.mem_map.mpr ⟨_,Array.mem_toList_iff.mpr at_,rfl⟩⟩))
  intro p hp here
  obtain ⟨k,hk,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  exact only k hk s (Array.mem_toList_iff.mp hs) here

private theorem same_source (late : Bool) (s : ImportName) : sameSource late s (shown late s) = true := by
  cases s <;> cases late <;> simp [sameSource,shown]

/-- What an import record offers. -/
theorem slot_of {l : Link} {f : Nat} {i : ImportFile} (at_ : l.resolved.files[f]? = some (.import i)) : l.slotOf f 0 = some (i.library.toLower,i.source) := by
  simp [Link.slotOf,at_]

section
variable {l : Link} {b : ByteArray} {v : View} {r : Runtime} {x : Output} {im : Image} {early late : List ImportNeed} {now later : List Import}
  {slot : String → Option Nat}

/-- The imports of a link are those that Windows binds when it starts the program and those of delayed DLLs. -/
structure ImportNeed.Split (l : Link) (early late : List ImportNeed) : Prop where
  now : ∀ n ∈ early, l.options.delayed.contains n.library.toLower = false
  later : ∀ n ∈ late, l.options.delayed.contains n.library.toLower = true

private theorem origin (all : v.imports.toList = now ++ later) (one : ImportNeed.Grants now early slot false) (two : ImportNeed.Grants later late slot true)
    (split_ : ImportNeed.Split l early late) {k : Import} (hk : k ∈ v.imports.toList) : k.slots ≠ #[] ∧ ∀ s ∈ k.slots, ∃ n ∈ early ++ late,
      slot n.symbol = some s.1 ∧ k.library.toLower = n.library.toLower ∧ s.2 = shown k.delayed n.source ∧ k.delayed = l.options.delayed.contains n.library.toLower := by
  rw [all] at hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨slow,full,each⟩ := one.nothing_else k hk
    refine ⟨full,fun s hs => ?_⟩
    obtain ⟨n,hn,at',lib,src⟩ := each s hs
    exact ⟨n,List.mem_append_left _ hn,at',lib,by rw [slow]; exact src,by rw [slow,split_.now n hn]⟩
  · obtain ⟨slow,full,each⟩ := two.nothing_else k hk
    refine ⟨full,fun s hs => ?_⟩
    obtain ⟨n,hn,at',lib,src⟩ := each s hs
    exact ⟨n,List.mem_append_right _ hn,at',lib,by rw [slow]; exact src,by rw [slow,split_.later n hn]⟩

/-- **A slot has the import of its record.** -/
theorem slot_binds (read : output b v r = .ok x) (all : v.imports.toList = now ++ later) (one : ImportNeed.Grants now early slot false)
    (two : ImportNeed.Grants later late slot true) (split_ : ImportNeed.Split l early late) (apart : ImportNeed.Apart (early ++ late) slot) {i : ImportFile}
    (needed : (⟨i.library,i.symbol,i.source⟩ : ImportNeed) ∈ early ++ late) :
    ∃ a, slot i.symbol = some a ∧ x.imports[a]? = some (i.library.toLower,l.options.delayed.contains i.library.toLower,shown (l.options.delayed.contains i.library.toLower) i.source) := by
  obtain ⟨a,has,m,hm,name_,entry⟩ : ∃ a, slot i.symbol = some a ∧ ∃ m ∈ v.imports.toList, m.library.toLower = i.library.toLower ∧ (a,shown (l.options.delayed.contains i.library.toLower) i.source) ∈ m.slots := by
    rw [all]
    rcases List.mem_append.mp needed with needed | needed
    · obtain ⟨a,has,m,hm,name_,entry⟩ := one.every _ needed
      exact ⟨a,has,m,List.mem_append_left _ hm,name_,by rw [split_.now _ needed]; exact entry⟩
    · obtain ⟨a,has,m,hm,name_,entry⟩ := two.every _ needed
      exact ⟨a,has,m,List.mem_append_right _ hm,name_,by rw [split_.later _ needed]; exact entry⟩
  have same_ : ∀ k ∈ v.imports.toList, ∀ s ∈ k.slots, s.1 = a →
      (k.library.toLower,k.delayed,s.2) = (i.library.toLower,l.options.delayed.contains i.library.toLower,shown (l.options.delayed.contains i.library.toLower) i.source) := by
    intro k hk s hs here
    obtain ⟨n,hn,at',lib,src,slow⟩ := (origin all one two split_ hk).2 s hs
    rw [here] at at'
    obtain rfl := apart.slots n hn _ needed a at' has
    rw [lib,src,slow]
  refine ⟨a,has,?_⟩
  rw [← same_ m hm _ entry rfl]
  exact output_imports read hm entry fun k hk s hs here => (same_ k hk s hs here).trans (same_ m hm _ entry rfl).symm

/-- A slot that Windows fills when it starts the program is as the claim wants it. -/
theorem slot_placed (read : output b v r = .ok x) (all : v.imports.toList = now ++ later) (one : ImportNeed.Grants now early slot false)
    (two : ImportNeed.Grants later late slot true) (split_ : ImportNeed.Split l early late) (apart : ImportNeed.Apart (early ++ late) slot) {f : Nat} {i : ImportFile}
    (at_ : l.resolved.files[f]? = some (.import i)) (needed : (⟨i.library,i.symbol,i.source⟩ : ImportNeed) ∈ early) {a : Nat} (here : slot i.symbol = some a) :
    l.Placed x im (.slot f 0) a := by
  obtain ⟨a',has,binds⟩ := slot_binds (i := i) read all one two split_ apart (List.mem_append_left _ needed)
  cases here.symm.trans has
  have soon := split_.now _ needed
  dsimp only at soon
  refine ⟨_,_,slot_of at_,by rw [binds]; simp [same_source],fun slow => ?_⟩
  rw [soon] at slow
  cases slow

/-- **The file imports nothing that its inputs do not.** -/
theorem invites (all : v.imports.toList = now ++ later) (one : ImportNeed.Grants now early slot false) (two : ImportNeed.Grants later late slot true)
    (split_ : ImportNeed.Split l early late) (from_ : ImportNeed.From l (early ++ late)) : l.Invites v := by
  have offered : ∀ n ∈ early ++ late, (n.library.toLower,n.source) ∈ l.sources := by
    intro n hn
    obtain ⟨f,i,at_,rfl⟩ := from_ n hn
    refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (Array.getElem?_eq_some_iff.mp at_).1,List.mem_filterMap.mpr ⟨0,?_,slot_of at_⟩⟩
    simp [Link.object?,at_]
  intro m hm
  obtain ⟨full,each⟩ := origin all one two split_ hm
  obtain ⟨s,hs⟩ := Array.exists_mem_of_ne_empty _ full
  obtain ⟨n,hn,_,lib,_,slow⟩ := each s hs
  refine ⟨by rw [slow,lib],⟨_,offered n hn,lib.symm⟩,fun s hs => ?_⟩
  obtain ⟨n,hn,_,lib,src,_⟩ := each s (Array.mem_toList_iff.mp hs)
  exact ⟨_,offered n hn,lib.symm,by rw [src]; exact same_source _ _⟩

/-- The first contents of a delayed slot load the DLL that the slot is of, with the row of number `j`. -/
def Loads (l : Link) (x : Output) (im : Image) (later : List Import) (a : Nat) : Prop :=
  ∃ (j : Nat) (m : Import) (s : ImportName) (helper : Nat), later[j]? = some m ∧ (a,s) ∈ m.slots ∧ x.late a = some ((x.view.directory 13).1+32*j,helper) ∧
    ∃ t offset, l.named l.options.helper = .ok (.place t offset) ∧ im.reach t offset = some helper

/-- A delayed slot is as the claim wants it. -/
theorem late_placed (read : output b v r = .ok x) (all : v.imports.toList = now ++ later) (one : ImportNeed.Grants now early slot false)
    (two : ImportNeed.Grants later late slot true) (split_ : ImportNeed.Split l early late) (apart : ImportNeed.Apart (early ++ late) slot) {f : Nat} {i : ImportFile}
    (at_ : l.resolved.files[f]? = some (.import i)) (needed : (⟨i.library,i.symbol,i.source⟩ : ImportNeed) ∈ late) {a : Nat} (here : slot i.symbol = some a)
    (loads : Loads l x im later a) : l.Placed x im (.slot f 0) a := by
  obtain ⟨a',has,binds⟩ := slot_binds (i := i) read all one two split_ apart (List.mem_append_right _ needed)
  cases here.symm.trans has
  have slow := split_.later _ needed
  dsimp only at slow
  obtain ⟨j,m,s,helper,nth,entry,code,t,offset,named,there⟩ := loads
  refine ⟨_,_,slot_of at_,by rw [binds]; simp [same_source],fun _ => ⟨_,helper,code,?_,t,offset,named,there⟩⟩
  have view : x.view = v := by
    unfold output at read
    split at read <;> obtain ⟨_,_,read⟩ := bind_ok.mp read <;> cases read <;> rfl
  have listed : x.view.imports.toList.filter (·.delayed) = later := by
    rw [view,all,List.filter_append,List.filter_eq_nil_iff.mpr fun m hm => by simp [(one.nothing_else m hm).1],List.nil_append]
    exact List.filter_eq_self.mpr fun m hm => (two.nothing_else m hm).1
  unfold Output.delays
  rw [listed]
  refine List.any_eq_true.mpr ⟨((x.view.directory 13).1+32*j,m),List.mem_map.mpr ⟨(m,j),?_,rfl⟩,?_⟩
  · rw [List.mem_zipIdx_iff_getElem?]; exact nth
  · simp only [beq_self_eq_true,Bool.true_and]
    rw [Array.any_eq_true']
    exact ⟨_,entry,by simp⟩

/-- **The stage for imports**, if each slot that has an address is that of an import record. The libraries of the older kind are not such. -/
theorem imported (read : output b v r = .ok x) (all : v.imports.toList = now ++ later) (one : ImportNeed.Grants now early slot false)
    (two : ImportNeed.Grants later late slot true) (split_ : ImportNeed.Split l early late) (apart : ImportNeed.Apart (early ++ late) slot) (from_ : ImportNeed.From l (early ++ late))
    (slots : ∀ f n a, im.at (.slot f n) = some a → n = 0 ∧ ∃ i, l.resolved.files[f]? = some (.import i) ∧ (⟨i.library,i.symbol,i.source⟩ : ImportNeed) ∈ early ++ late ∧
      slot i.symbol = some a)
    (loads : ∀ n ∈ late, ∀ a, slot n.symbol = some a → Loads l x im later a)
    (jumps : ∀ f a, im.at (.jump f) = some a → ∃ slot, im.at (.slot f 0) = some slot ∧ x.through a = some slot) : Imported l x im := by
  have view : x.view = v := by
    unfold output at read
    split at read <;> obtain ⟨_,_,read⟩ := bind_ok.mp read <;> cases read <;> rfl
  refine ⟨fun f n a here => ?_,jumps,by rw [view]; exact invites all one two split_ from_⟩
  obtain ⟨rfl,i,at_,needed,has⟩ := slots f n a here
  rcases List.mem_append.mp needed with needed | needed
  · exact slot_placed read all one two split_ apart at_ needed has
  · exact late_placed read all one two split_ apart at_ needed has (loads _ needed a has)

end

#print axioms late_placed
#print axioms imported
#print axioms ImportNeed.join
#print axioms slot_binds
#print axioms slot_placed
#print axioms invites
end PeLink.Meaning
