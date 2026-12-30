import SystemLinkAccepted
import SystemLinkFollow
import SystemLinkSelectProofs

/-! Which sections the Lean linker drops with COMDAT groups, in terms of the groups that the files have. A group is lost if an earlier one has its signature, in an earlier
file or in the same one, and the sections that describe a lost one with SHF_LINK_ORDER go with it. -/
namespace SystemLink.Groups
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open LinkObjects (groupName groupHeaders)
open CoreLink (letters ofLetters)

/-- The signature of a group, as the shared reader has it. -/
def title (b : ByteArray) (f : FileInfo) (s : Section) : List Nat :=
  match f.symbols[s.info]? with
  | some sym => match groupName b f sym with
    | .ok n => n
    | .error _ => []
  | none => []

/-- The sections that a group lists. -/
def listed (b : ByteArray) (s : Section) : List Nat := (List.range (s.size/4 - 1)).map fun j => number b (s.start+4+4*j) 4

/-- The COMDAT groups of a file: signature and sections. -/
def groups (b : ByteArray) (f : FileInfo) : List (List Nat × List Nat) := (groupHeaders b f true).map fun s => (title b f s,listed b s)

/-- The shared reader finds the signatures of the COMDAT groups. -/
def Signed (b : ByteArray) (f : FileInfo) : Prop := ∀ s ∈ groupHeaders b f true, ∃ sym n, f.symbols[s.info]? = some sym ∧ groupName b f sym = .ok n ∧ ∀ x ∈ n, x < 256

variable {b : ByteArray} {f : FileInfo} {o : ObjectFile} {path : String}

private theorem empty_iff {n : List Nat} (small : ∀ x ∈ n, x < 256) : (ofLetters n).isEmpty = n.isEmpty := by
  cases n with
  | nil => rfl
  | cons x n =>
    have ne : ofLetters (x::n) ≠ "" := fun e => by
      have := congrArg letters e
      rw [CoreLink.letters_exact small] at this
      cases this
    cases h : (ofLetters (x::n)).isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) ne

/-- The Lean linker's groups are those of the shared reader. -/
theorem comdats_exact (r : Reader.Retained path b o f) (names : Accepted.Names b o f) (signed : Signed b f) :
    o.comdats = (groups b f).map fun g => ⟨ofLetters g.1,follow (linkedSections f.sections.toList) g.2⟩ := by
  have d := r.decoded
  have heads : groupHeaders b f true = f.sections.toList.filter fun s => s.kind == 17 && Short.num b s.start 4 == 1 := by
    unfold groupHeaders
    exact List.filter_congr fun s _ => by simp only [Short.num_eq]; cases s.kind == 17 <;> simp
  rw [d.comdats,groups,List.map_map,← heads]
  refine List.map_congr_left fun s ms => ?_
  obtain ⟨sym,n,at_,named,small⟩ := signed s ms
  have title_ : title b f s = n := by simp only [title,at_,named]
  have mem : s ∈ f.sections ∧ s.kind = 17 := by
    rw [heads] at ms
    obtain ⟨m,p⟩ := List.mem_filter.mp ms
    simp only [Bool.and_eq_true,beq_iff_eq] at p
    exact ⟨Array.mem_toList_iff.mp m,p.1⟩
  obtain ⟨_,_,some_,_⟩ := d.groups s mem.1 mem.2
  simp only [Function.comp,title_,listed,Short.num_eq]
  congr 1
  have spelt : o.symbols[s.info]!.name = ofLetters sym.name := by
    by_cases zero : s.info = 0
    · rw [zero] at at_ ⊢; exact (d.empty sym at_).1
    · exact (d.symbols _ _ at_ zero).1
  unfold groupName at named
  by_cases e : sym.name.isEmpty
  · -- The section symbol stands for its section.
    have none_ : sym.name = [] := by simpa using e
    simp only [e,Bool.not_true,Bool.false_eq_true,ite_false] at named
    obtain ⟨_,_,named⟩ := CoreLink.bind_ok.mp named
    split at named
    case h_2 => cases named
    rename_i sec at_sec
    split at named
    case h_2 => cases named
    rename_i t at_t
    obtain ⟨_,_,named⟩ := CoreLink.bind_ok.mp named
    have blank : o.symbols[s.info]!.name = "" := by rw [spelt,none_]; rfl
    unfold Short.signature at some_ ⊢
    rw [blank] at some_ ⊢
    cases loc : o.symbols[s.info]!.location with
    | inside k =>
      have three : o.symbols[s.info]!.kind = 3 := Classical.byContradiction fun no => by
        rw [loc] at some_
        simp [no] at some_
      dsimp only
      rw [three,ite_eq_left (show (("" : String).isEmpty && 3 == 3) = true from rfl)]
      have nz : s.info ≠ 0 := fun zero => by
        rw [zero] at at_ loc
        rw [(d.empty sym at_).2] at loc; cases loc
      have where_ := (d.symbols _ _ at_ nz).2.2.2.1
      rw [loc] at where_
      obtain rfl := (Accepted.placed_inside where_.symm).1
      obtain ⟨t',at_t',each⟩ := names.titles
      cases Option.some.inj (at_t'.symm.trans at_t)
      obtain ⟨x,named',eq⟩ := each _ sec at_sec
      cases Except.ok.inj (named'.symm.trans named)
      exact eq
    | undefined | common | absolute => rw [loc] at some_; cases some_
  · have some_ : sym.name.isEmpty = false := by simpa using e
    simp only [some_,Bool.not_false,ite_true] at named
    cases named
    unfold Short.signature
    have : (ofLetters sym.name).isEmpty = false := (empty_iff small).trans some_
    rw [spelt]
    split
    · rw [this]; rfl
    · rfl

#print axioms comdats_exact

/-- The object at a place among the loaded files, with the tables that the shared reader has for it. -/
def Tables (es : List Entered) (B : Nat → ByteArray) (F : Nat → FileInfo) : Prop := ∀ (p : Nat) o tidy lost, es[p]? = some (Entered.object o tidy lost) →
  o.machine = .x86 ∧ Reader.Retained o.path (B p) o (F p) ∧ Accepted.Names (B p) o (F p) ∧ Signed (B p) (F p)

private theorem title_small {b : ByteArray} {f : FileInfo} (signed : Signed b f) {g} (mem : g ∈ groups b f) : ∀ x ∈ g.1, x < 256 := by
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mem
  obtain ⟨sym,n,at_,named,small⟩ := signed s ms
  simpa [title,at_,named] using small

/-- The group `g` of the file at place `p` is lost: a group before it has the same signature. -/
def Lost (es : List Entered) (B : Nat → ByteArray) (F : Nat → FileInfo) (p : Nat) (g : List Nat × List Nat) : Prop :=
  ∃ before after, groups (B p) (F p) = before ++ g :: after ∧
    (g.1 ∈ before.map (·.1) ∨ ∃ q < p, ∃ o tidy lost, es[q]? = some (Entered.object o tidy lost) ∧ g.1 ∈ (groups (B q) (F q)).map (·.1))

/-- **What the Lean linker drops from a file**: the sections of its lost groups, and those that follow them. -/
theorem dropped_exact {base : CoreLink.Summary Claim} {needs : List CoreLink.Demand} {c : Choosing} {es : List Entered} (h : c.History base needs es) {B : Nat → ByteArray} {F : Nat → FileInfo}
    (tables : Tables es B F) {p : Nat} {o tidy : ObjectFile} {lost : Std.HashSet Nat} (at_ : es[p]? = some (Entered.object o tidy lost)) (j : Nat) :
    lost.contains j = true ↔ ∃ g, Lost es B F p g ∧ Goes (linkedSections (F p).sections.toList) g.2 j := by
  have alone : ∀ {q : Nat} {o tidy : ObjectFile} {lost : Std.HashSet Nat}, es[q]? = some (Entered.object o tidy lost) →
      tidy.comdats = (groups (B q) (F q)).map (fun g => (⟨ofLetters g.1,follow (linkedSections (F q).sections.toList) g.2⟩ : Comdat)) := by
    intro q o tidy lost at_
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨tidied,_⟩ := h.groups (es.take q) o tidy lost (es.drop (q+1)) (by rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop])
    obtain ⟨x86,r,names,signed⟩ := tables q o tidy lost at_
    rw [tidy_x86 x86 tidied]
    exact comdats_exact r names signed
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
  have split : es = es.take p ++ Entered.object o tidy lost :: es.drop (p+1) := by rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  obtain ⟨_,drops⟩ := h.groups _ o tidy lost _ split
  have signed := (tables p o tidy lost at_).2.2.2
  rw [Std.HashSet.contains_iff_mem,drops j,alone at_]
  -- Equal signatures are the same letters.
  have same {q : Nat} {o' t' l'} (at' : es[q]? = some (Entered.object o' t' l')) {g : List Nat × List Nat} (mg : g ∈ groups (B p) (F p)) {gs : List (List Nat × List Nat)} (sub : ∀ x ∈ gs, x ∈ groups (B q) (F q)) :
      ofLetters g.1 ∈ gs.map (fun x => ofLetters x.1) ↔ g.1 ∈ gs.map (·.1) := by
    simp only [List.mem_map]
    refine exists_congr fun x => and_congr_right fun mx => ⟨fun e => ?_,fun e => by rw [e]⟩
    have := congrArg letters e
    rwa [CoreLink.letters_exact (title_small (tables q _ _ _ at').2.2.2 (sub x mx)),CoreLink.letters_exact (title_small signed mg)] at this
  constructor
  · rintro ⟨before,k,after,cut,mem,seen⟩
    obtain ⟨l1,l2,e1,rfl,e2⟩ := List.map_eq_append_iff.mp cut
    obtain ⟨g,l3,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp e2
    have mg : g ∈ groups (B p) (F p) := by rw [e1]; simp
    refine ⟨g,⟨l1,l3,e1,?_⟩,(follow_exact _ _ j).mp mem⟩
    rcases seen with ⟨e,me,sig⟩ | old
    · right
      obtain ⟨q,lq,rfl⟩ := List.mem_iff_getElem.mp me
      rw [List.length_take] at lq
      have at' : es[q]? = some (es.take p)[q] := by rw [List.getElem_take]; exact List.getElem?_eq_getElem _
      cases kind : (es.take p)[q] with
      | shared => rw [kind] at sig; cases sig
      | object o' t' l' =>
        rw [kind] at sig at'
        refine ⟨q,by omega,o',t',l',at',?_⟩
        rw [Entered.signatures,alone at',List.map_map] at sig
        exact (same at' mg fun _ h => h).mp sig
    · left
      rw [List.map_map] at old
      exact (same at_ mg fun x mx => by rw [e1]; exact List.mem_append_left _ mx).mp old
  · rintro ⟨g,⟨before,after,e1,seen⟩,goes⟩
    have mg : g ∈ groups (B p) (F p) := by rw [e1]; simp
    refine ⟨_,_,_,by rw [e1,List.map_append,List.map_cons],(follow_exact _ _ j).mpr goes,?_⟩
    rcases seen with old | ⟨q,lq,o',t',l',at',old⟩
    · right
      rw [List.map_map]
      exact (same at_ mg fun x mx => by rw [e1]; exact List.mem_append_left _ mx).mpr old
    · left
      refine ⟨_,List.mem_of_getElem? (i := q) (by rw [List.getElem?_take]; rw [ite_eq_left lq]; exact at'),?_⟩
      rw [Entered.signatures,alone at',List.map_map]
      exact (same at' mg fun _ h => h).mpr old

#print axioms dropped_exact

/-! ## A walk over the files -/

private theorem cut_parts {A B : Type} {R : A → List B} : ∀ {walk : List A} {before : List B} {g : B} {after : List B}, walk.flatMap R = before ++ g :: after →
    ∃ w1 a w2 b1 a1, walk = w1 ++ a :: w2 ∧ R a = b1 ++ g :: a1 ∧ before = w1.flatMap R ++ b1
  | [], before, g, after, eq => by simp at eq
  | a::walk, before, g, after, eq => by
    rw [List.flatMap_cons] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨l,rfl,rest⟩ | ⟨l,one,rest⟩
    · obtain ⟨w1,c,w2,b1,a1,rfl,own,rfl⟩ := cut_parts rest
      exact ⟨a::w1,c,w2,b1,a1,rfl,own,by simp⟩
    · cases l with
      | nil =>
        obtain ⟨w1,c,w2,b1,a1,rfl,own,none_⟩ := cut_parts (before := []) rest.symm
        exact ⟨a::w1,c,w2,b1,a1,rfl,own,by rw [List.flatMap_cons,List.append_assoc,← none_,one]; simp⟩
      | cons x l =>
        cases rest
        exact ⟨[],a,walk,before,l,rfl,one,by simp⟩

/-- A list of groups, file by file: a group with a rival before it has one in its own file or in an earlier one. -/
theorem by_parts {A B : Type} {R : A → List B} {P : B → Prop} {Q : B → B → Prop} {walk : List A} :
    (∃ before g after, walk.flatMap R = before ++ g :: after ∧ P g ∧ ∃ x ∈ before, Q x g) ↔
      ∃ w1 a w2, walk = w1 ++ a :: w2 ∧ ∃ before g after, R a = before ++ g :: after ∧ P g ∧ ((∃ x ∈ before, Q x g) ∨ ∃ y ∈ w1, ∃ x ∈ R y, Q x g) := by
  constructor
  · rintro ⟨before,g,after,eq,p,x,mx,q⟩
    obtain ⟨w1,a,w2,b1,a1,cut,own,rfl⟩ := cut_parts eq
    refine ⟨w1,a,w2,cut,b1,g,a1,own,p,?_⟩
    rcases List.mem_append.mp mx with mx | mx
    · obtain ⟨y,my,mx⟩ := List.mem_flatMap.mp mx
      exact .inr ⟨y,my,x,mx,q⟩
    · exact .inl ⟨x,mx,q⟩
  · rintro ⟨w1,a,w2,rfl,before,g,after,own,p,seen⟩
    refine ⟨w1.flatMap R ++ before,g,after ++ w2.flatMap R,by simp [own],p,?_⟩
    rcases seen with ⟨x,mx,q⟩ | ⟨y,my,x,mx,q⟩
    · exact ⟨x,List.mem_append_right _ mx,q⟩
    · exact ⟨x,List.mem_append_left _ (List.mem_flatMap.mpr ⟨y,my,mx⟩),q⟩

#print axioms by_parts
end SystemLink.Groups
