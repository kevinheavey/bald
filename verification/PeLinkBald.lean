import PeLinkStages

/-! How Bald's records are read in the words of the claim about PE links. See clanker-docs/pe-link-claim.md.

Selection, liveness, places and the writers are proved apart. They meet here: `Selected` has what reading and selection decide, and
`Assigned` the addresses that the layout gives out, both in plain types. `Selected.Fits` and `Assigned.Fits` say what they stand for. Each
step is proved with these in place of the Rust types, so that only the reading of the Rust's own tables depends on how they are stored.

Rows of symbols count as in the claim, without auxiliary records, which Bald's own numbers include.

Bald keeps objects in a list, without import records and without what the linker defines itself. It looks names up in a table. A
relocation of a local symbol leads to a row of its own object, and any other to what the table has for the name. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr

/-! ## Selection -/

/-- What a name or a symbol stands for. -/
inductive Sense where
  /-- A row of the symbols of an object: a place in a section, tentative storage or a number. -/
  | symbol (object row : Nat)
  /-- The address slot of an import record, by the name of its symbol. -/
  | slot (name : String)
  /-- The function that jumps to where that slot points. -/
  | jump (name : String)
  /-- Data of a DLL that the object doesn't know to be imported. The field is for the slot, and corrected when the program starts. -/
  | data (inner : Sense)
  /-- A pointer that the linker makes for `__imp_NAME`, where the program itself defines the name. -/
  | cell (name : String)
  /-- A weak name that nothing defines is zero. -/
  | number (n : Nat)
  /-- Defined by the linker, such as `__ImageBase`. -/
  | made (name : String)
  /-- A section of the linker's own file: an end of a list of constructors. -/
  | own (number : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- **What reading and selection decide.** -/
structure Selected where
  /-- The place of a file of the link in Bald's list of objects. None for an import record and the linker's own files. -/
  object : Nat → Option Nat
  /-- What Bald has read of each object. -/
  file : Nat → Option ObjectFile
  /-- What a name means, after weak and alternate names. -/
  names : String → Option Sense

/-- `o` is a file of the link as Bald read it, and `p` the same in the claim. There the tentative definition that counts for a name has a section
of its own, after those of the file. -/
structure Same (o p : ObjectFile) : Prop where
  sections : ∀ n : Nat, n < o.sections.size → p.sections[n]? = o.sections[n]?
  symbols : ∀ (k : Nat) (s : Symbol), p.symbols[k]? = some s → ∃ t : Symbol, o.symbols[k]? = some t ∧ t.name = s.name ∧ t.storage = s.storage ∧
    (t.location = s.location ∧ t.value = s.value ∧ (∀ n, s.location = .inside n → n < o.sections.size) ∨
      t.location = .common ∧ s.value = 0 ∧ ∃ n, s.location = .inside n ∧ o.sections.size ≤ n)

/-- What a `Sense` stands for in a link. -/
def Sense.Is (x : Selected) (l : Link) : Sense → Link.Referent → Prop
  | .symbol o k, r => ∃ (f : Nat) (p : ObjectFile) (s : Symbol), x.object f = some o ∧ l.object? f = some p ∧ p.symbols[k]? = some s ∧ match s.location with
    | .absolute => r = .number s.value
    | .inside n => r = .place (if (l.slotOf f n).isSome then .slot f n else .part f n) s.value
    | _ => False
  | .slot name, r => ∃ (f : Nat) (i : ImportFile), l.resolved.files[f]? = some (.import i) ∧ i.symbol = name ∧ r = .place (.slot f 0) 0
  | .jump name, r => ∃ (f : Nat) (i : ImportFile), l.resolved.files[f]? = some (.import i) ∧ i.symbol = name ∧ r = .place (.jump f) 0
  | .data inner, r => ∃ t, r = .imported t ∧ inner.Is x l (.place t 0)
  | .cell name, r => ∃ f, l.object? f = some (localImport l.options.machine name) ∧ r = .place (.part f 0) 0
  | .number n, r => r = .number n
  | .made name, r => r = .place (.made name) 0
  | .own n, r => r = .place (.part 0 n) 0

/-- The names that a command asks for, whatever the files say. -/
def Link.wanted (l : Link) : List String :=
  l.entry.toList ++ l.asked.filterMap (·.target.getRight?) ++ l.directories ++
    if l.options.delayed.isEmpty then [] else [l.options.helper]

namespace Selected

/-- What a relocation leads to that names this symbol of an object. -/
def to (x : Selected) (o k : Nat) : Option Sense := do
  let s ← (← x.file o).symbols[k]?
  if s.isGlobal then x.names s.name else return .symbol o k

/-- **How that stands for a link.** Reading and selection owe this, and the later steps use it. -/
structure Fits (x : Selected) (l : Link) : Prop where
  apart : ∀ f g o, x.object f = some o → x.object g = some o → f = g
  /-- The first file of the claim has the linker's own definitions. -/
  own : x.object 0 = none
  same : ∀ f o, x.object f = some o → ∃ b p, x.file o = some b ∧ l.object? f = some p ∧ Same b p
  /-- A name means the same for each object that uses it. If it has no meaning, a program that needs it is refused. -/
  names : ∀ (f o : Nat) (p : ObjectFile) (k : Nat) (s : Symbol) (r : Link.Referent), x.object f = some o → l.object? f = some p → p.symbols[k]? = some s → s.isGlobal = true →
    l.referent f k = .ok r → ∃ h, x.names s.name = some h ∧ h.Is x l r
  /-- So do the names that the command asks for. -/
  wanted : ∀ name ∈ l.wanted, ∀ r, l.named name = .ok r → ∃ h, x.names name = some h ∧ h.Is x l r
  /-- For a pointer that the linker makes, the claim has a file, whose only field is for the name. -/
  cells : ∀ f name, l.object? f = some (localImport l.options.machine name) → x.object f = none ∧
    ∀ r, l.referent f 1 = .ok r → ∃ h, x.names name = some h ∧ h.Is x l r

end Selected

private theorem must_ok {x : Option α} {m : String} {y : α} (h : must x m = .ok y) : x = some y := by
  cases x <;> cases h; rfl

/-- A local symbol stands for itself. -/
private theorem definition_local {l : Link} {f k : Nat} {p : ObjectFile} {s : Symbol} (hp : l.object? f = some p) (hs : p.symbols[k]? = some s)
    (here : s.isGlobal = false) : l.resolved.definition f k = some (f,k) := by
  have file : l.resolved.files[f]? = some (.object p) := by
    unfold Link.object? at hp
    split at hp
    · rename_i h; cases hp; exact h
    · cases hp
  simp [Resolved.definition,Resolved.follow,file,hs,here]

theorem Selected.Fits.to_is {x : Selected} {l : Link} (h : x.Fits l) {f o k : Nat} {r : Link.Referent} (at_ : x.object f = some o)
    (means : l.referent f k = .ok r) (there : ((l.object? f).bind (·.symbols[k]?)).isSome = true) : ∃ held, x.to o k = some held ∧ held.Is x l r := by
  obtain ⟨b,p,hb,hp,same⟩ := h.same f o at_
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp there
  rw [hp,Option.bind_some] at hs
  obtain ⟨t,ht,name,storage,_⟩ := same.symbols k s hs
  have global : t.isGlobal = s.isGlobal := by simp [Symbol.isGlobal,storage]
  cases here : s.isGlobal with
  | true =>
    obtain ⟨held,hn,is⟩ := h.names f o p k s r at_ hp hs here means
    exact ⟨held,by simp [Selected.to,hb,ht,global,here,name,hn],is⟩
  | false =>
    refine ⟨.symbol o k,by simp [Selected.to,hb,ht,global,here],f,p,s,at_,hp,hs,?_⟩
    have own : f ≠ 0 := by rintro rfl; rw [h.own] at at_; cases at_
    have file : l.resolved.files[f]? = some (.object p) := by
      unfold Link.object? at hp
      split at hp
      · rename_i h; cases hp; exact h
      · cases hp
    unfold Link.referent at means
    split at means
    · cases means
    simp only [definition_local hp hs here] at means
    unfold Link.meaning at means
    simp only [file,hs,must,Option.elim] at means
    obtain ⟨_,e,means⟩ := bind_ok.mp means
    cases e
    split at means
    · rename_i loc; cases means; simp [loc]
    · rename_i n loc
      simp only [own,false_and,ite_false] at means
      obtain ⟨_,_,means⟩ := bind_ok.mp means
      cases means; simp [loc]
    · cases means

/-! ## Addresses -/

/-- **The addresses that the layout gives out,** relative to the image base. Sections go by Bald's object and their number there. -/
structure Assigned where
  /-- A pointer to data of a DLL that Bald leaves out, because the slot does as well, has the address of the slot. -/
  part : Nat → Nat → Option Nat
  /-- Tentative storage, by the object and the row of the definition that counts. -/
  common : Nat → Nat → Option Nat
  slot : String → Option Nat
  jump : String → Option Nat
  cell : String → Option Nat
  made : String → Option Nat
  /-- The ends of the lists of constructors, by the number of their section in the linker's own file. -/
  own : Nat → Option Nat
  /-- The list for MinGW's startup code: slot, field and width in bits. -/
  corrections : List (Nat × Nat × Nat)

/-- What a relocated field is computed for. -/
inductive Meant where
  | address (a : Nat)
  /-- A number that doesn't move with the image. -/
  | number (n : Nat)
  /-- The address of a slot. What the loader writes there is added when the program starts. -/
  | corrected (slot : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Assigned

/-- What Bald computes a field for that leads to this. -/
def meant (a : Assigned) (x : Selected) : Sense → Option Meant
  | .symbol o k => do
    let s ← (← x.file o).symbols[k]?
    match s.location with
    | .absolute => return .number s.value
    | .inside n => return .address ((← a.part o n)+s.value)
    | .common => return .address (← a.common o k)
    | _ => none
  | .slot name => (a.slot name).map .address
  | .jump name => (a.jump name).map .address
  | .data inner => match a.meant x inner with
    | some (.address n) => some (.corrected n)
    | _ => none
  | .cell name => (a.cell name).map .address
  | .number n => some (.number n)
  | .made name => (a.made name).map .address
  | .own n => (a.own n).map .address

/-- **How the addresses stand for an image.** The layout owes this. Contents, imports, exports and the tables are then written from it. -/
structure Fits (a : Assigned) (x : Selected) (l : Link) (im : Image) : Prop where
  /-- In an import library of the older kind, sections are slots. -/
  part : ∀ (f o : Nat) (b : ObjectFile) (n : Nat), x.object f = some o → x.file o = some b → n < b.sections.size →
    im.at (if (l.slotOf f n).isSome then .slot f n else .part f n) = a.part o n
  common : ∀ (f o : Nat) (b p : ObjectFile) (k : Nat) (s t : Symbol) (n : Nat), x.object f = some o → x.file o = some b → l.object? f = some p → p.symbols[k]? = some s → b.symbols[k]? = some t →
    t.location = .common → s.location = .inside n → im.at (if (l.slotOf f n).isSome then .slot f n else .part f n) = a.common o k
  slot : ∀ (f : Nat) (i : ImportFile), l.resolved.files[f]? = some (.import i) → im.at (.slot f 0) = a.slot i.symbol
  jump : ∀ (f : Nat) (i : ImportFile), l.resolved.files[f]? = some (.import i) → im.at (.jump f) = a.jump i.symbol
  cell : ∀ f name, l.object? f = some (localImport l.options.machine name) → im.at (.part f 0) = a.cell name
  made : ∀ name, im.at (.made name) = a.made name
  own : ∀ n, im.at (.part 0 n) = a.own n
  corrections : im.corrections = a.corrections
  /-- Only an incremental link that patches an older file leaves jumps where functions were. -/
  fresh : im.routes = {}

end Assigned

private theorem reach_fresh {l : Link} {im : Image} (fresh : im.routes = {}) (f k : Nat) (t : Thing) (offset : Nat) :
    l.reach im f k t offset = (im.at t).map (·+offset) := by
  unfold Link.reach
  split
  · rfl
  · unfold Image.reach
    cases t <;> simp [fresh]

/-- What a `Sense` is, has the address that Bald computes with. -/
theorem meant_place {x : Selected} {a : Assigned} {l : Link} {im : Image} (hx : x.Fits l) (ha : a.Fits x l im) {held : Sense} {t : Thing}
    {offset v : Nat} (is : held.Is x l (.place t offset)) (at_ : im.at t = some v) : a.meant x held = some (.address (v+offset)) := by
  cases held with
  | symbol o k =>
    obtain ⟨f,p,s,hf,hp,hs,is⟩ := is
    obtain ⟨b,p',hb,hp',same⟩ := hx.same f o hf
    cases hp.symm.trans hp'
    obtain ⟨u,hu,_,_,kind⟩ := same.symbols k s hs
    split at is
    · cases is
    · rename_i n loc
      cases is
      rcases kind with ⟨el,ev,inside⟩ | ⟨el,ev,_⟩
      · have := ha.part f o b n hf hb (inside n loc)
        rw [at_] at this
        simp [Assigned.meant,hb,hu,el,loc,← this,ev]
      · have := ha.common f o b p k s u n hf hb hp hs hu el loc
        rw [at_] at this
        simp [Assigned.meant,hb,hu,el,← this,ev]
    · exact is.elim
  | slot name => obtain ⟨f,i,hf,rfl,is⟩ := is; cases is; simp [Assigned.meant,← ha.slot f i hf,at_]
  | jump name => obtain ⟨f,i,hf,rfl,is⟩ := is; cases is; simp [Assigned.meant,← ha.jump f i hf,at_]
  | data => obtain ⟨_,is,_⟩ := is; cases is
  | cell name => obtain ⟨f,hf,is⟩ := is; cases is; simp [Assigned.meant,← ha.cell f name hf,at_]
  | number => cases is
  | made name => cases is; simp [Assigned.meant,← ha.made name,at_]
  | own n => cases is; simp [Assigned.meant,← ha.own n,at_]

/-- What the claim computes a field for, given what Bald does. -/
def Meant.For (base : Nat) : Meant → Reloc.Target × Option Nat → Prop
  | .address v, (t,c) => t.rva = v ∧ t.absolute = false ∧ c = none
  | .number n, (t,c) => t = { rva := (n : Int)-base, absolute := true } ∧ c = none
  | .corrected v, (t,c) => t.rva = v ∧ t.absolute = false ∧ c = some v

/-- **A relocated field is computed for the same in Bald as in the claim.** Contents, base relocations and corrections start from this. -/
theorem target_sense {x : Selected} {a : Assigned} {l : Link} {im : Image} (hx : x.Fits l) (ha : a.Fits x l im) {out : Output} {f : Nat}
    {q : Fixup} {r : Link.Referent} {held : Sense} {t : Reloc.Target × Option Nat} (hr : l.referent f q.target = .ok r) (is : held.Is x l r)
    (h : l.target out im f q = .ok t) : ∃ m, a.meant x held = some m ∧ m.For out.view.base t := by
  obtain ⟨r',hr',h⟩ := bind_ok.mp h
  cases hr.symm.trans hr'
  cases r with
  | number n =>
    cases h
    refine ⟨.number n,?_,rfl,rfl⟩
    cases held with
    | symbol o' k =>
      obtain ⟨g,p,s,hg,hp,hs,is⟩ := is
      obtain ⟨b,p',hb,hp',same⟩ := hx.same g o' hg
      cases hp.symm.trans hp'
      obtain ⟨u,hu,_,_,kind⟩ := same.symbols k s hs
      split at is
      · rename_i loc
        cases is
        rcases kind with ⟨el,ev,_⟩ | ⟨_,_,_,other,_⟩
        · simp [Assigned.meant,hb,hu,el,loc,ev]
        · rw [loc] at other; cases other
      · cases is
      · exact is.elim
    | slot | jump => obtain ⟨_,_,_,_,is⟩ := is; cases is
    | data | cell => obtain ⟨_,_,_⟩ := is; simp_all
    | number => cases is; rfl
    | made | own => cases is
  | place g offset =>
    obtain ⟨⟨_,_⟩,h,e⟩ := bind_ok.mp h
    cases e
    obtain ⟨⟨_,_⟩,h,e⟩ := bind_ok.mp h
    cases e
    obtain ⟨_,hw,e⟩ := bind_ok.mp h
    cases e
    have hw := must_ok hw
    rw [reach_fresh ha.fresh] at hw
    obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp hw
    exact ⟨.address (n+offset),meant_place hx ha is hn,rfl,rfl,rfl⟩
  | imported g =>
    obtain ⟨⟨_,_⟩,h,e⟩ := bind_ok.mp h
    cases e
    obtain ⟨⟨_,_⟩,h,e⟩ := bind_ok.mp h
    cases e
    obtain ⟨_,hw,e⟩ := bind_ok.mp h
    cases e
    have hw := must_ok hw
    rw [reach_fresh ha.fresh] at hw
    obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp hw
    cases held with
    | data slot =>
      obtain ⟨_,e,is⟩ := is
      cases e
      exact ⟨.corrected n,by simp [Assigned.meant,meant_place hx ha is hn],rfl,rfl,rfl⟩
    | symbol =>
      obtain ⟨_,_,s,_,_,_,is⟩ := is
      split at is
      · cases is
      · cases is
      · exact is.elim
    | slot | jump => obtain ⟨_,_,_,_,is⟩ := is; cases is
    | cell => obtain ⟨_,_,is⟩ := is; cases is
    | number | made | own => cases is

theorem target_meant {x : Selected} {a : Assigned} {l : Link} {im : Image} (hx : x.Fits l) (ha : a.Fits x l im) {out : Output} {f o : Nat}
    {q : Fixup} {t : Reloc.Target × Option Nat} (hf : x.object f = some o) (there : ((l.object? f).bind (·.symbols[q.target]?)).isSome = true)
    (h : l.target out im f q = .ok t) : ∃ m, (x.to o q.target).bind (a.meant x) = some m ∧ m.For out.view.base t := by
  obtain ⟨r,hr,_⟩ := bind_ok.mp h
  obtain ⟨held,to,is⟩ := hx.to_is hf hr there
  rw [to,Option.bind_some]
  exact target_sense hx ha hr is h

/-! ## The records of each step -/

/-- **The meaning of Bald's records**, given how the Rust's are read as those above. `κ` and `ι` are what liveness and layout return.
`kept` is what liveness has marked, which that stage reads. -/
def bald {σ κ ι : Type} (selected : σ → Selected) (kept : σ → κ → (Thing → Bool) → Prop) (assigned : σ → κ → ι → Assigned) :
    Meanings Gathered (Thing → Bool) Image σ κ ι where
  selected x g := (selected x).Fits g.link
  kept := kept
  placed x y w im := ∃ g : Gathered, (selected x).Fits g.link ∧ (assigned x y w).Fits (selected x) g.link im

end PeLink.Meaning
