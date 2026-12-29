import PeLinkBald

/-! What the stage of places owes, in terms of Bald's own layout. See clanker-docs/pe-link-claim.md.

Bald gives each section of an input a position in an output section, and each output section an address. `Laid` has both in plain types,
and `Sound` says that nothing overlaps there, without a word about links. `Stands` says which `Thing` of the claim each entry is.
`placed` proves from these that the addresses are those of an `Image` which meets the stage. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr

/-- What gets a position in an output section. -/
inductive Key where
  /-- Section `n` of an object in Bald's list, if the claim gives it an address. -/
  | part (object n : Nat)
  /-- Tentative storage, by the row of the definition that counts. -/
  | common (object row : Nat)
  /-- A pointer that the linker makes for `__imp_NAME`. -/
  | cell (name : String)
  /-- A section of an object whose bytes don't stay together or don't stay at all, such as exception rows, which Bald sorts. No `Thing` stands for it. -/
  | hidden (object n : Nat)
  /-- A table or code of the linker. -/
  | own (n : Nat)
  /-- Section `n` of the claim's first file, which has the linker's own definitions: an end of a list of constructors. -/
  | ends (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What a key needs of its place. -/
structure Need where
  size : Nat
  align : Nat
  /-- Equal contents may share the place. -/
  shared : Bool
  deriving DecidableEq, Repr, Inhabited

/-- **Bald's layout.** -/
structure Laid where
  /-- Address and size of the output sections, by Bald's number. -/
  outs : List (Nat × Nat)
  /-- The number of the output section and the offset there. -/
  spot : Key → Option (Nat × Nat)
  /-- A pointer to data of a DLL that Bald leaves out: the address of the slot that does as well. -/
  pointer : Nat → Nat → Option Nat
  slot : String → Option Nat
  jump : String → Option Nat
  made : List (String × Nat)
  /-- Only the first so many `Key.ends` can have a place. -/
  ends : Nat
  corrections : List (Nat × Nat × Nat)

namespace Laid

/-- The address of a key. -/
def address (y : Laid) (k : Key) : Option Nat := do
  let (i,p) ← y.spot k
  return (← y.outs[i]?).1+p

def assigned (y : Laid) : Assigned where
  part o n := (y.address (.part o n)).or (y.pointer o n)
  common o k := y.address (.common o k)
  slot := y.slot
  jump := y.jump
  cell name := y.address (.cell name)
  made name := y.made.lookup name
  own n := if n < y.ends then y.address (.ends n) else none
  corrections := y.corrections

/-- **Nothing overlaps.** This is about Bald's numbers alone. -/
structure Sound (y : Laid) (need : Key → Need) : Prop where
  /-- Each position is in its output section and aligned, wherever the image is. -/
  room : ∀ k i p, y.spot k = some (i,p) → ∃ a n, y.outs[i]? = some (a,n) ∧ p+(need k).size ≤ n ∧ (need k).align ∣ p ∧ (need k).align ∣ a
  /-- An empty one can be anywhere. -/
  outs : y.outs.Pairwise fun s t => s.2 ≠ 0 → t.2 ≠ 0 → s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1
  apart : ∀ k k' i p p', k ≠ k' → y.spot k = some (i,p) → y.spot k' = some (i,p') → (need k).size ≠ 0 → (need k').size ≠ 0 →
    p+(need k).size ≤ p' ∨ p'+(need k').size ≤ p ∨ ((need k).shared = true ∧ (need k').shared = true)

theorem Sound.aligned {y : Laid} {need : Key → Need} (h : y.Sound need) {k : Key} {a : Nat} (at_ : y.address k = some a) : (need k).align ∣ a := by
  unfold address at at_
  obtain ⟨⟨i,p⟩,hs,at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨⟨b,n⟩,ho,at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨b',n',ho',_,hp,hb⟩ := h.room k i p hs
  cases ho.symm.trans ho'
  cases at_
  exact Nat.dvd_add hb hp

/-- Different keys have memory of their own, or share it. -/
theorem Sound.separate {y : Laid} {need : Key → Need} (h : y.Sound need) {k k' : Key} {a a' : Nat} (ne : k ≠ k') (at_ : y.address k = some a)
    (at' : y.address k' = some a') (full : (need k).size ≠ 0) (full' : (need k').size ≠ 0) :
    a+(need k).size ≤ a' ∨ a'+(need k').size ≤ a ∨ ((need k).shared = true ∧ (need k').shared = true) := by
  unfold address at at_ at'
  obtain ⟨⟨i,p⟩,hs,at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨⟨b,n⟩,ho,at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨⟨i',p'⟩,hs',at'⟩ := Option.bind_eq_some_iff.mp at'
  obtain ⟨⟨b',n'⟩,ho',at'⟩ := Option.bind_eq_some_iff.mp at'
  cases at_
  cases at'
  obtain ⟨_,_,e,fits,_,_⟩ := h.room k i p hs
  cases ho.symm.trans e
  obtain ⟨_,_,e,fits',_,_⟩ := h.room k' i' p' hs'
  cases ho'.symm.trans e
  dsimp only at *
  by_cases same : i = i'
  · subst same
    cases ho.symm.trans ho'
    rcases h.apart k k' i p p' ne hs hs' full full' with h | h | h
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · exact .inr (.inr h)
  · obtain ⟨li,ei⟩ := List.getElem?_eq_some_iff.mp ho
    obtain ⟨lj,ej⟩ := List.getElem?_eq_some_iff.mp ho'
    have pairs := List.pairwise_iff_getElem.mp h.outs
    rcases Nat.lt_or_gt_of_ne same with lt | gt
    · have := pairs i i' li lj lt
      rw [ei,ej] at this
      rcases this (show n ≠ 0 by omega) (show n' ≠ 0 by omega) with h | h <;> dsimp only at h <;> omega
    · have := pairs i' i lj li gt
      rw [ei,ej] at this
      rcases this (show n' ≠ 0 by omega) (show n ≠ 0 by omega) with h | h <;> dsimp only at h <;> omega

end Laid

/-! ## What the keys are in the claim -/

/-- The thing that section `n` of file `f` is. In an import library of the older kind, sections are slots. -/
def Link.thing (l : Link) (f n : Nat) : Thing := if (l.slotOf f n).isSome then .slot f n else .part f n

/-- Section `n` of file `f` is what this key stands for. -/
inductive Key.Is (x : Selected) (l : Link) : Key → Nat → Nat → Prop
  | part {f o n b} : x.object f = some o → x.file o = some b → n < b.sections.size → (Key.part o n).Is x l f n
  | common {f o b p k s t n} : x.object f = some o → x.file o = some b → l.object? f = some p → p.symbols[k]? = some s → b.symbols[k]? = some t →
      t.location = .common → s.location = .inside n → (Key.common o k).Is x l f n
  | cell {f name} : l.object? f = some (localImport l.options.machine name) → (Key.cell name).Is x l f 0
  | ends {n} : (Key.ends n).Is x l 0 n

/-- `t` has this address in Bald's layout. -/
inductive Stands (x : Selected) (l : Link) (a : Assigned) : Thing → Nat → Prop
  | part {f o n b v} : x.object f = some o → x.file o = some b → n < b.sections.size → a.part o n = some v → Stands x l a (l.thing f n) v
  | common {f o b p k s t n v} : x.object f = some o → x.file o = some b → l.object? f = some p → p.symbols[k]? = some s → b.symbols[k]? = some t →
      t.location = .common → s.location = .inside n → a.common o k = some v → Stands x l a (l.thing f n) v
  | cell {f name v} : l.object? f = some (localImport l.options.machine name) → a.cell name = some v → Stands x l a (.part f 0) v
  | slot {f i v} : l.resolved.files[f]? = some (.import i) → a.slot i.symbol = some v → Stands x l a (.slot f 0) v
  | jump {f i v} : l.resolved.files[f]? = some (.import i) → a.jump i.symbol = some v → Stands x l a (.jump f) v
  | made {name v} : a.made name = some v → Stands x l a (.made name) v
  | own {n v} : a.own n = some v → Stands x l a (.part 0 n) v

/-- **What reading and selection owe the layout,** besides `Selected.Fits`. -/
structure Kinds (x : Selected) (l : Link) : Prop where
  /-- Bald's list has no pointers of the linker, and there is one for each name. -/
  cells : ∀ f name, l.object? f = some (localImport l.options.machine name) → x.object f = none
  cell : ∀ f g name, l.object? f = some (localImport l.options.machine name) → l.object? g = some (localImport l.options.machine name) → f = g
  /-- The first file has the linker's own definitions, and is no such pointer. -/
  own : ∀ name, l.object? 0 ≠ some (localImport l.options.machine name)
  /-- No such pointer looks like the slot of an import library. -/
  plain : ∀ f name, l.object? f = some (localImport l.options.machine name) → l.slotOf f 0 = none
  /-- Each tentative definition that counts has a section of its own. -/
  common : ∀ (f : Nat) (p b : ObjectFile) (o j k : Nat) (s t s' t' : Symbol) (n : Nat), x.object f = some o → x.file o = some b → l.object? f = some p → p.symbols[j]? = some s → p.symbols[k]? = some t →
    b.symbols[j]? = some s' → b.symbols[k]? = some t' → s'.location = .common → t'.location = .common → s.location = .inside n → t.location = .inside n → j = k

/-- **What the layout asks for each key is what the claim asks for its section.** -/
structure Needs (x : Selected) (l : Link) (y : Laid) (need : Key → Need) : Prop where
  meets : ∀ k f n s, k.Is x l f n → (y.address k).isSome = true → l.section? f n = some s → s.size = (need k).size ∧ l.align s ∣ (need k).align ∧
    ((need k).shared = true → s.flags &&& 0x80000000 = 0 ∧ l.options.folds = true)
  /-- A pointer that is left out is one, and leads to the slot that it stands for. -/
  pointer : ∀ f o n b v, x.object f = some o → x.file o = some b → n < b.sections.size → y.address (.part o n) = none → y.pointer o n = some v →
    ∃ t, l.pointer? f n = some t ∧ Stands x l y.assigned t v

/-! ## The image -/

theorem Link.object_file {l : Link} {f : Nat} {p : ObjectFile} (h : l.object? f = some p) : l.resolved.files[f]? = some (.object p) := by
  unfold Link.object? at h
  split at h
  · rename_i e; cases h; exact e
  · cases h

theorem Link.thing_eq {l : Link} {f n g m : Nat} (h : l.thing f n = l.thing g m) : f = g ∧ n = m := by
  unfold Link.thing at h
  split at h <;> split at h <;> cases h <;> exact ⟨rfl,rfl⟩

theorem Link.thing_part {l : Link} {f n g m : Nat} (h : l.thing f n = .part g m) : f = g ∧ n = m ∧ l.slotOf f n = none := by
  unfold Link.thing at h
  split at h
  · cases h
  · rename_i no
    cases h
    exact ⟨rfl,rfl,by simpa using no⟩

theorem Link.thing_slot {l : Link} {f n g m : Nat} (h : l.thing f n = .slot g m) : f = g ∧ n = m := by
  unfold Link.thing at h
  split at h <;> cases h
  exact ⟨rfl,rfl⟩

private theorem localImport_name {m : Machine} {name name' : String} (h : localImport m name = localImport m name') : name = name' := by
  have := congrArg (fun o : ObjectFile => (o.symbols[1]?).map (·.name)) h
  simpa [localImport] using this

/-- The section of a tentative definition comes after those of the file. -/
private theorem common_after {x : Selected} {l : Link} (hx : x.Fits l) {f o n k : Nat} {b p : ObjectFile} {s t : Symbol} (hf : x.object f = some o)
    (hb : x.file o = some b) (hp : l.object? f = some p) (hs : p.symbols[k]? = some s) (ht : b.symbols[k]? = some t) (loc : t.location = .common)
    (at_ : s.location = .inside n) : b.sections.size ≤ n := by
  obtain ⟨b',p',hb',hp',same⟩ := hx.same f o hf
  cases hb.symm.trans hb'
  cases hp.symm.trans hp'
  obtain ⟨t',ht',_,_,kind⟩ := same.symbols k s hs
  cases ht.symm.trans ht'
  rcases kind with ⟨e,_,_⟩ | ⟨_,_,m,e,le⟩
  · rw [loc,at_] at e; cases e
  · rw [at_] at e; cases e; exact le

namespace Stands
variable {x : Selected} {l : Link} {a : Assigned}

theorem part_iff (hx : x.Fits l) (hk : Kinds x l) {f o n v : Nat} {b : ObjectFile} (hf : x.object f = some o) (hb : x.file o = some b)
    (lt : n < b.sections.size) : Stands x l a (l.thing f n) v ↔ a.part o n = some v := by
  refine ⟨fun h => ?_,.part hf hb lt⟩
  obtain ⟨_,p,_,hp,_⟩ := hx.same f o hf
  have file := Link.object_file hp
  generalize e : l.thing f n = t at h
  cases h with
  | part hf' hb' lt' h =>
    obtain ⟨rfl,rfl⟩ := Link.thing_eq e
    cases hf.symm.trans hf'
    exact h
  | common hf' hb' hp' hs ht loc at_ h =>
    obtain ⟨rfl,rfl⟩ := Link.thing_eq e
    cases hf.symm.trans hf'
    cases hb.symm.trans hb'
    have := common_after hx hf hb hp' hs ht loc at_
    omega
  | cell hc h =>
    obtain ⟨rfl,_,_⟩ := Link.thing_part e
    rw [hk.cells _ _ hc] at hf; cases hf
  | slot hi h =>
    obtain ⟨rfl,_⟩ := Link.thing_slot e
    rw [file] at hi; cases hi
  | jump => unfold Link.thing at e; split at e <;> cases e
  | made => unfold Link.thing at e; split at e <;> cases e
  | own h =>
    obtain ⟨rfl,_,_⟩ := Link.thing_part e
    rw [hx.own] at hf; cases hf

theorem common_iff (hx : x.Fits l) (hk : Kinds x l) {f o n k v : Nat} {b p : ObjectFile} {s t : Symbol} (hf : x.object f = some o)
    (hb : x.file o = some b) (hp : l.object? f = some p) (hs : p.symbols[k]? = some s) (ht : b.symbols[k]? = some t) (loc : t.location = .common)
    (at_ : s.location = .inside n) : Stands x l a (l.thing f n) v ↔ a.common o k = some v := by
  refine ⟨fun h => ?_,.common hf hb hp hs ht loc at_⟩
  have after := common_after hx hf hb hp hs ht loc at_
  have file := Link.object_file hp
  generalize e : l.thing f n = t' at h
  cases h with
  | part hf' hb' lt' h =>
    obtain ⟨rfl,rfl⟩ := Link.thing_eq e
    cases hf.symm.trans hf'
    cases hb.symm.trans hb'
    omega
  | common hf' hb' hp' hs' ht' loc' at' h =>
    obtain ⟨rfl,rfl⟩ := Link.thing_eq e
    cases hf.symm.trans hf'
    cases hb.symm.trans hb'
    cases hp.symm.trans hp'
    cases hk.common _ _ _ _ _ _ _ _ _ _ _ hf hb hp hs hs' ht ht' loc loc' at_ at'
    exact h
  | cell hc h =>
    obtain ⟨rfl,_,_⟩ := Link.thing_part e
    rw [hk.cells _ _ hc] at hf; cases hf
  | slot hi h =>
    obtain ⟨rfl,_⟩ := Link.thing_slot e
    rw [file] at hi; cases hi
  | jump => unfold Link.thing at e; split at e <;> cases e
  | made => unfold Link.thing at e; split at e <;> cases e
  | own h =>
    obtain ⟨rfl,_,_⟩ := Link.thing_part e
    rw [hx.own] at hf; cases hf

theorem cell_iff (hk : Kinds x l) {f v : Nat} {name : String} (hc : l.object? f = some (localImport l.options.machine name)) :
    Stands x l a (.part f 0) v ↔ a.cell name = some v := by
  refine ⟨fun h => ?_,.cell hc⟩
  generalize e : Thing.part f 0 = t at h
  cases h with
  | part hf hb lt h =>
    obtain ⟨rfl,_,_⟩ := Link.thing_part e.symm
    rw [hk.cells _ _ hc] at hf; cases hf
  | common hf =>
    obtain ⟨rfl,_,_⟩ := Link.thing_part e.symm
    rw [hk.cells _ _ hc] at hf; cases hf
  | cell hc' h =>
    cases e
    cases localImport_name (Option.some.inj (hc.symm.trans hc'))
    exact h
  | own h => cases e; exact (hk.own _ hc).elim
  | slot | jump | made => cases e

theorem slot_iff (hx : x.Fits l) {f v : Nat} {i : ImportFile} (hi : l.resolved.files[f]? = some (.import i)) :
    Stands x l a (.slot f 0) v ↔ a.slot i.symbol = some v := by
  refine ⟨fun h => ?_,.slot hi⟩
  have none_ : ∀ {o}, x.object f ≠ some o := fun hf => by
    obtain ⟨_,p,_,hp,_⟩ := hx.same _ _ hf
    rw [Link.object_file hp] at hi; cases hi
  generalize e : Thing.slot f 0 = t at h
  cases h with
  | part hf => obtain ⟨rfl,_⟩ := Link.thing_slot e.symm; exact (none_ hf).elim
  | common hf => obtain ⟨rfl,_⟩ := Link.thing_slot e.symm; exact (none_ hf).elim
  | slot hi' h => cases e; cases hi.symm.trans hi'; exact h
  | cell | jump | made | own => cases e

theorem jump_iff {f v : Nat} {i : ImportFile} (hi : l.resolved.files[f]? = some (.import i)) :
    Stands x l a (.jump f) v ↔ a.jump i.symbol = some v := by
  refine ⟨fun h => ?_,.jump hi⟩
  generalize e : Thing.jump f = t at h
  cases h with
  | part | common => unfold Link.thing at e; split at e <;> cases e
  | jump hi' h => cases e; cases hi.symm.trans hi'; exact h
  | cell | slot | made | own => cases e

theorem made_iff {name : String} {v : Nat} : Stands x l a (.made name) v ↔ a.made name = some v := by
  refine ⟨fun h => ?_,.made⟩
  generalize e : Thing.made name = t at h
  cases h with
  | part | common => unfold Link.thing at e; split at e <;> cases e
  | made h => cases e; exact h
  | cell | slot | jump | own => cases e

theorem own_iff (hx : x.Fits l) (hk : Kinds x l) {n v : Nat} : Stands x l a (.part 0 n) v ↔ a.own n = some v := by
  refine ⟨fun h => ?_,.own⟩
  generalize e : Thing.part 0 n = t at h
  cases h with
  | part hf | common hf =>
    obtain ⟨rfl,_,_⟩ := Link.thing_part e.symm
    rw [hx.own] at hf; cases hf
  | cell hc => cases e; exact (hk.own _ hc).elim
  | own h => cases e; exact h
  | slot | jump | made => cases e

/-- A thing has one address. -/
theorem unique (hx : x.Fits l) (hk : Kinds x l) {t : Thing} {v w : Nat} (h : Stands x l a t v) (h' : Stands x l a t w) : v = w := by
  cases h with
  | part hf hb lt h => exact Option.some.inj (h.symm.trans ((part_iff hx hk hf hb lt).mp h'))
  | common hf hb hp hs ht loc at_ h => exact Option.some.inj (h.symm.trans ((common_iff hx hk hf hb hp hs ht loc at_).mp h'))
  | cell hc h => exact Option.some.inj (h.symm.trans ((cell_iff hk hc).mp h'))
  | slot hi h => exact Option.some.inj (h.symm.trans ((slot_iff hx hi).mp h'))
  | jump hi h => exact Option.some.inj (h.symm.trans ((jump_iff hi).mp h'))
  | made h => exact Option.some.inj (h.symm.trans (made_iff.mp h'))
  | own h => exact Option.some.inj (h.symm.trans ((own_iff hx hk).mp h'))

end Stands

/-- The files and sections that things of a link can be. -/
private def candidates (l : Link) (names : List String) (ends : Nat) : List Thing :=
  (names.map .made ++ (List.range ends).map (.part 0)) ++ (List.range l.resolved.files.size).flatMap fun f => [.slot f 0,.jump f,.part f 0] ++
    match l.object? f with
    | some p => (List.range p.sections.size ++ p.symbols.toList.filterMap fun s => match s.location with
        | .inside n => some n
        | _ => none).flatMap fun n => [.slot f n,.part f n]
    | none => []

private theorem lookup_mem {name : String} {v : Nat} : ∀ {l : List (String × Nat)}, l.lookup name = some v → name ∈ l.map (·.1)
  | (k,w) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; simp [eq_of_beq e]
    · exact .tail _ (lookup_mem h)

private theorem mem_candidates {x : Selected} {l : Link} {y : Laid} (hx : x.Fits l) {t : Thing} {v : Nat} (h : Stands x l y.assigned t v) :
    t ∈ candidates l (y.made.map (·.1)) y.ends := by
  have file : ∀ {f p}, l.object? f = some p → f < l.resolved.files.size := fun h => (Array.getElem?_eq_some_iff.mp (Link.object_file h)).1
  have inside : ∀ {f p n}, l.object? f = some p → n ∈ (List.range p.sections.size ++ p.symbols.toList.filterMap fun s => match s.location with
      | .inside n => some n
      | _ => none) → l.thing f n ∈ candidates l (y.made.map (·.1)) y.ends := by
    intro f p n hp mem
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (file hp),List.mem_append_right _ ?_⟩)
    rw [hp]
    refine List.mem_flatMap.mpr ⟨n,mem,?_⟩
    unfold Link.thing
    split <;> simp
  have own : ∀ {f u}, f < l.resolved.files.size → u ∈ [Thing.slot f 0,.jump f,.part f 0] → u ∈ candidates l (y.made.map (·.1)) y.ends := fun lt mem =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr lt,List.mem_append_left _ mem⟩)
  cases h with
  | part hf hb lt =>
    obtain ⟨b',p,hb',hp,same⟩ := hx.same _ _ hf
    cases hb.symm.trans hb'
    have e := same.sections _ lt
    rw [Array.getElem?_eq_getElem lt] at e
    exact inside hp (List.mem_append_left _ (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp e).1))
  | common _ _ hp hs _ _ at_ =>
    exact inside hp (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,Array.mem_toList_iff.mpr (Array.mem_of_getElem? hs),by simp [at_]⟩))
  | cell hc => exact own (file hc) (by simp)
  | slot hi => exact own (Array.getElem?_eq_some_iff.mp hi).1 (by simp)
  | jump hi => exact own (Array.getElem?_eq_some_iff.mp hi).1 (by simp)
  | made h => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (lookup_mem h)))
  | own h =>
    simp only [Laid.assigned] at h
    split at h
    · rename_i lt; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr lt)))
    · cases h

open Classical in
private noncomputable def addressOf (x : Selected) (l : Link) (a : Assigned) (t : Thing) : Option Nat :=
  if h : ∃ v, Stands x l a t v then some h.choose else none

private theorem filled (f : Thing → Option Nat) (t : Thing) : ∀ (ts : List Thing) (m : Std.HashMap Thing Nat),
    (ts.foldl (fun m t => (f t).elim m (m.insert t)) m)[t]? = if t ∈ ts then (f t).or m[t]? else m[t]?
  | [], m => by simp
  | u :: ts, m => by
    rw [List.foldl_cons,filled f t ts]
    by_cases e : u = t
    · subst e
      cases h : f u <;> simp
    · have e' : t ≠ u := fun h => e h.symm
      cases h : f u <;> simp [e,e',Std.HashMap.getElem?_insert]

/-- Bald's addresses as an image. -/
noncomputable def Laid.image (y : Laid) (x : Selected) (l : Link) : Image where
  place := (candidates l (y.made.map (·.1)) y.ends).foldl (fun m t => (addressOf x l y.assigned t).elim m (m.insert t)) {}
  corrections := y.corrections

theorem Laid.image_at {y : Laid} {x : Selected} {l : Link} (hx : x.Fits l) (hk : Kinds x l) {t : Thing} {v : Nat} :
    (y.image x l).at t = some v ↔ Stands x l y.assigned t v := by
  have address : ∀ {u w}, addressOf x l y.assigned u = some w ↔ Stands x l y.assigned u w := by
    intro u w
    unfold addressOf
    split
    · rename_i h
      exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,fun s => congrArg some (h.choose_spec.unique hx hk s)⟩
    · rename_i h
      exact ⟨by simp,fun s => (h ⟨w,s⟩).elim⟩
  unfold Laid.image Image.at
  simp only [filled]
  constructor
  · intro h
    split at h <;> simp at h
    exact address.mp h
  · intro h
    simp [mem_candidates hx h,address.mpr h]

/-- **The addresses are those of an image.** -/
theorem Laid.fits {y : Laid} {x : Selected} {l : Link} (hx : x.Fits l) (hk : Kinds x l) : y.assigned.Fits x l (y.image x l) where
  part _ _ _ _ hf hb lt := Option.ext fun _ => (image_at hx hk).trans (Stands.part_iff hx hk hf hb lt)
  common _ _ _ _ _ _ _ _ hf hb hp hs ht loc at_ := Option.ext fun _ => (image_at hx hk).trans (Stands.common_iff hx hk hf hb hp hs ht loc at_)
  slot _ _ hi := Option.ext fun _ => (image_at hx hk).trans (Stands.slot_iff hx hi)
  jump _ _ hi := Option.ext fun _ => (image_at hx hk).trans (Stands.jump_iff hi)
  cell _ _ hc := Option.ext fun _ => (image_at hx hk).trans (Stands.cell_iff hk hc)
  made _ := Option.ext fun _ => (image_at hx hk).trans Stands.made_iff
  own _ := Option.ext fun _ => (image_at hx hk).trans (Stands.own_iff hx hk)
  corrections := rfl
  fresh := rfl

/-! ## The stage -/

/-- **The members of each table are in order and next to each other.** -/
def Lined (x : Selected) (l : Link) (y : Laid) (kept : Thing → Bool) : Prop :=
  ∀ t ∈ (l.tablesOf kept).toList, (∃ m ∈ t.2, kept (.part m.file m.number) = true) → ∃ places : List (Member × Nat),
    (∀ p ∈ places, l.section? p.1.file p.1.number = some p.1.section_ ∧ Stands x l y.assigned (.part p.1.file p.1.number) p.2) ∧
    (∀ m ∈ t.2, ∃ p ∈ places, p.1.file = m.file ∧ p.1.number = m.number) ∧
    ((places.map (·.1)).Pairwise fun p q => l.before t.1 p q = true) ∧
    match places with
    | [] => True
    | (m,a) :: rest => l.Near (l.spaced t.1) (a+m.section_.size) rest

private theorem key_inj {x : Selected} {l : Link} (hx : x.Fits l) (hk : Kinds x l) {k : Key} {f n g m : Nat} (h : k.Is x l f n)
    (h' : k.Is x l g m) : f = g ∧ n = m := by
  cases h with
  | part hf => cases h' with | part hg => exact ⟨hx.apart _ _ _ hf hg,rfl⟩
  | common hf hb hp hs _ _ at_ =>
    cases h' with
    | common hg hb' hp' hs' _ _ at' =>
      cases hx.apart _ _ _ hf hg
      cases hp.symm.trans hp'
      cases hs.symm.trans hs'
      rw [at_] at at'
      cases at'
      exact ⟨rfl,rfl⟩
  | cell hc => cases h' with | cell hc' => exact ⟨hk.cell _ _ _ hc hc',rfl⟩
  | ends => cases h'; exact ⟨rfl,rfl⟩

/-- A section has the address of its key, or is a pointer that a slot replaces. -/
private theorem key_of {x : Selected} {l : Link} {y : Laid} {need : Key → Need} (hn : Needs x l y need) {f n v : Nat}
    (h : Stands x l y.assigned (.part f n) v) : (∃ k, k.Is x l f n ∧ y.address k = some v) ∨ ∃ t, l.pointer? f n = some t ∧ Stands x l y.assigned t v := by
  generalize e : Thing.part f n = t at h
  cases h with
  | @part f' o n' _ _ hf hb lt h =>
    obtain ⟨ef,en,_⟩ := Link.thing_part e.symm
    rw [← ef,← en]
    cases ha : y.address (.part o n') with
    | some w =>
      simp only [Laid.assigned,ha,Option.some_or,Option.some.injEq] at h
      exact .inl ⟨_,.part hf hb lt,h ▸ ha⟩
    | none =>
      simp only [Laid.assigned,ha,Option.none_or] at h
      exact .inr (hn.pointer _ _ _ _ _ hf hb lt ha h)
  | common hf hb hp hs ht loc at_ h =>
    obtain ⟨rfl,rfl,_⟩ := Link.thing_part e.symm
    exact .inl ⟨_,.common hf hb hp hs ht loc at_,h⟩
  | cell hc h => cases e; exact .inl ⟨_,.cell hc,h⟩
  | own h =>
    cases e
    simp only [Laid.assigned] at h
    split at h
    · exact .inl ⟨_,.ends,h⟩
    · cases h
  | slot | jump | made => cases e

/-- **The stage of places, from Bald's layout.** `kept` has what liveness and the choice of imports keep. -/
theorem Laid.placed {y : Laid} {x : Selected} {l : Link} {need : Key → Need} {kept : Thing → Bool} (hx : x.Fits l) (hk : Kinds x l)
    (sound : y.Sound need) (needs : Needs x l y need) (keeps : ∀ t, (∃ v, Stands x l y.assigned t v) ↔ kept t = true) (lined : Lined x l y kept)
    (base : ∀ name a, y.made.lookup name = some a → (name = l.options.machine.decorate "__ImageBase" ∨ name = "__image_base__") → a = 0) :
    y.assigned.Fits x l (y.image x l) ∧ Places l kept (y.image x l) := by
  have at_ : ∀ {t v}, (y.image x l).at t = some v ↔ Stands x l y.assigned t v := image_at hx hk
  have all : ∀ t, ((y.image x l).at t).isSome = kept t := fun t => Bool.eq_iff_iff.mpr <| by
    rw [Option.isSome_iff_exists,← keeps]
    exact exists_congr fun _ => at_
  have own : ∀ {f n v}, (y.image x l).at (.part f n) = some v → ((l.pointer? f n).any fun slot => (y.image x l).at slot == some v) = false →
      ∃ k, k.Is x l f n ∧ y.address k = some v := fun h no => (key_of needs (at_.mp h)).resolve_right fun ⟨t,ht,hs⟩ => by simp [ht,at_.mpr hs] at no
  refine ⟨fits hx hk,{all,aligned := ?_,apart := ?_,tables := ?_,base := ?_}⟩
  · intro f n v s h hs
    cases no : (l.pointer? f n).any fun slot => (y.image x l).at slot == some v with
    | true => exact .inl rfl
    | false =>
      obtain ⟨k,is,ha⟩ := own h no
      exact .inr (Nat.dvd_trans (needs.meets k f n s is (by simp [ha]) hs).2.1 (sound.aligned ha))
  · simp only [Image.jumps,Laid.image,Std.HashMap.toList_empty,List.map_nil,List.append_nil]
    change (List.filterMap (l.span? (y.image x l)) (y.image x l).place.toList).Pairwise _
    refine List.pairwise_filterMap.mpr (List.Pairwise.imp_of_mem ?_ (Std.HashMap.distinct_keys_toList (m := (y.image x l).place)))
    rintro ⟨t,v⟩ ⟨u,w⟩ mem mem' ne s hs s' hs'
    replace mem : (y.image x l).at t = some v := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
    replace mem' : (y.image x l).at u = some w := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem'
    have part : ∀ {t v s}, (y.image x l).at t = some v → l.span? (y.image x l) (t,v) = some s → ∃ f n k, t = .part f n ∧ k.Is x l f n ∧
        y.address k = some v ∧ (need k).size ≠ 0 ∧ s.start = v ∧ s.size = (need k).size ∧ ((need k).shared = true → s.use = .shared) := by
      intro t v s h hs
      cases t with
      | part f n =>
        simp only [Link.span?] at hs
        split at hs
        · cases hs
        rename_i no
        obtain ⟨k,is,ha⟩ := own h (by simpa using no)
        obtain ⟨c,hc,hs⟩ := Option.bind_eq_some_iff.mp hs
        obtain ⟨size,_,shared⟩ := needs.meets k f n c is (by simp [ha]) hc
        split at hs
        · cases hs
        rename_i full
        cases hs
        refine ⟨f,n,k,rfl,is,ha,size ▸ full,rfl,size,fun h => ?_⟩
        obtain ⟨ro,folds⟩ := shared h
        simp [ro,folds]
      | _ => cases hs
    obtain ⟨f,n,k,rfl,is,ha,full,start,size,shared⟩ := part mem hs
    obtain ⟨g,m,j,rfl,is',ha',full',start',size',shared'⟩ := part mem' hs'
    have keys : k ≠ j := by
      rintro rfl
      obtain ⟨rfl,rfl⟩ := key_inj hx hk is is'
      simp at ne
    unfold Compatible
    rw [start,start',size,size']
    rcases sound.separate keys ha ha' full full' with h | h | ⟨h,h'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (by simp [shared h,shared' h']))
  · intro t mem some_
    have same : l.tables (y.image x l) = l.tablesOf kept := by unfold Link.tables; exact congrArg _ (funext all)
    rw [same] at mem
    obtain ⟨places,known,members,ordered,near⟩ := lined t mem (by simpa only [all] using some_)
    exact ⟨places,fun p hp => ⟨(known p hp).1,at_.mpr (known p hp).2⟩,fun m hm => by
      obtain ⟨p,hp,e,e'⟩ := members m hm
      exact ⟨p,hp,e,e',e ▸ e' ▸ at_.mpr (known p hp).2⟩,ordered,near⟩
  · exact fun name a h is => base name a (Stands.made_iff.mp (at_.mp h)) is

end PeLink.Meaning
