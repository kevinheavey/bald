import MachoRelocRead

/-! Where the strings of an object went, for Bald and for the claim. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open MachoLink (Section Atom ObjectFile)
open MachoLink.Read (Tiles atomAt divide)
open MachoLink.Bald (Held Parts Piece Numbered)
namespace MachoRelocPlaced
open MachoTargets (Object Sect)
open MachoRelocRead
open MachoRelocStrings (Holds)

variable {x : Object} {h : Held} {parts : Parts} {allowed : Nat → Nat → Prop} {file : ObjectFile}

/-- Each place of a section is in an atom. The end belongs to the last one. -/
theorem atom_some {k : Nat} {sc : Section} {atoms : Array Atom} (cut : Atoms allowed k sc atoms) (some_ : 0 < sc.size) {off : Nat} (le : off ≤ sc.size) :
    ∃ i, atomAt atoms off = some i := by
  have at_ {t : Nat} (lt : t < sc.size) : ∃ (i : Nat) (a : Atom), atoms[i]? = some a ∧ a.start ≤ t ∧ t < a.start+a.size := by
    obtain ⟨i,z,hz,low,high⟩ := MachoLink.Read.tiles_cover cut.tiles (Nat.zero_le _) lt
    simp only [List.getElem?_map,Option.map_eq_some_iff,Array.getElem?_toList] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    exact ⟨i,a,ha,low,high⟩
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · obtain ⟨i,a,ha,low,high⟩ := at_ lt
    exact ⟨i,MachoLink.Read.atomAt_is cut.tiles ha low high⟩
  · obtain ⟨i,a,ha,low,high⟩ := at_ (Nat.sub_lt some_ Nat.one_pos)
    have within {j : Nat} {b : Atom} (hb : atoms[j]? = some b) : b.start+b.size ≤ sc.size ∧ 0 < b.size :=
      ⟨(MachoLink.Read.tiles_in cut.tiles (x := (b.start,b.size)) (List.mem_of_getElem? (i := j) (by simp [hb]))).2,cut.some_ b (Array.mem_of_getElem? hb)⟩
    have order {i j : Nat} {x y : Atom} (lt : i < j) (hx : atoms[i]? = some x) (hy : atoms[j]? = some y) : x.start+x.size ≤ y.start :=
      MachoLink.Read.tiles_order cut.tiles lt (x := (x.start,x.size)) (y := (y.start,y.size)) (by simp [hx]) (by simp [hy])
    have get {i : Nat} (h : i < atoms.size) : atoms[i]? = some atoms[i]! := by simp [h]
    have i_in := (Array.getElem?_eq_some_iff.mp ha).1
    have first := within (get (i := 0) (by omega))
    obtain ⟨m_in,le,next⟩ := MachoLink.Read.lastBefore_is (start := (atoms[·]!.start)) (n := atoms.size) (p := sc.size) (by omega) (by omega)
    have own := within ha
    refine ⟨i,?_⟩
    unfold atomAt
    generalize MachoLink.Read.lastBefore (atoms[·]!.start) atoms.size sc.size = m at m_in le next
    have : m = i := by
      rcases Nat.lt_trichotomy m i with lt | eq | gt
      · have := next (by omega)
        have := within (get (i := m+1) (by omega)); omega
      · exact eq
      · have := order gt ha (get m_in)
        have := within (get m_in); omega
    subst this
    simp only [ha]
    rw [ite_eq_left (by omega)]

open MachoRelocWorld (World)

/-- **What the layout owes about strings**: the image has those of the pieces that Bald gave a place, and no others. -/
def Shown (C : RelocContext) (w : World) (o : bald_macho_ids.ObjectId) (f : Nat) (x : Object) : Prop :=
  ∀ (q : bald_macho_ids.InputSectionId) (p : Sect) (t i off : Nat), x.sections.val[q.val]? = some p → p.flags.val % 256 = 2 → p.addr.val ≤ t → t < p.addr.val+p.size.val →
    w.l.pieces.locate w.l.job.resolved f p.input_section.val t = some (i,off) → ((w.im.at i).isSome = true ↔ ∃ start, MachoTargets.Went (MachoRelocLookups.targets C) o q start)

/-- **Bald and the claim mean the same by a place in a string.** -/
theorem strings_is {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {f : Nat} (cuts : Cuts x h parts allowed) (means : h.Reads file) (well : file.WellFormed)
    (held : w.l.files[f]? = some file)
    /- No section of strings is called `__eh_frame`. -/
    (plain : ∀ s ∈ file.sections, s.flags % 256 = 2 → MachoLink.Read.isFrames s = false) (low : ∀ s ∈ x.sections.val, s.addr.val+s.size.val < 2^63) (many : x.sections.val.length ≤ U32.max) (spots : MachoRelocSpots.Spots C w o f x) (shown : Shown C w o f x)
    /- How the claim numbers the atoms of a section with strings. -/
    (numbered : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → p.flags.val % 256 = 2 → 0 < p.size.val ∧ ∃ sc atoms first, file.sections[p.input_section.val]? = some sc ∧
      Numbered w.l.pieces w.l.job.resolved f p.input_section.val sc atoms first ∧ Atoms allowed p.input_section.val sc atoms) :
    MachoRelocRuns.Strings C w o f x where
  run q p at_ kind := by
    obtain ⟨_,sc,atoms,first,sect,num,cut⟩ := numbered q p at_ kind
    obtain ⟨file1,rows,divided⟩ := num.divided
    refine ⟨sc,atoms,first,num,run_is cuts means well at_ kind sect divided cut.may (plain sc (Array.mem_of_getElem? sect) ?_)⟩
    obtain ⟨sc1,_,_,_,_,hsc,_,_,_,_,_,_,flags,_⟩ := piece_is cuts means at_
    rw [sect] at hsc; cases hsc
    rw [← flags]; exact kind
  small q p at_ := low p (List.mem_of_getElem? at_)
  kinds q p at_ := by
    obtain ⟨sc,_,_,_,_,hsc,_,_,_,_,_,_,flags,_⟩ := piece_is cuts means at_
    exact ⟨sc,by rw [held]; exact hsc,by rw [flags]⟩
  own q p at_ kind t from_ to_ := by
    refine ⟨p,at_,rfl,from_,Nat.le_of_lt to_,fun j n lt hj same => ?_⟩
    rcases order_is cuts means lt at_ hj with less | ⟨_,le⟩
    · rw [same] at less; omega
    · omega
  found q p at_ kind t := by
    obtain ⟨some_,sc,atoms,first,sect,num,cut⟩ := numbered q p at_ kind
    obtain ⟨sc1,_,_,a,b,hsc,_,_,_,_,_,_,_,pa,pz,ab,bz⟩ := piece_is cuts means at_
    rw [sect] at hsc; cases hsc
    have holds := holds_iff cuts means at_ sect t
    have number : (∃ q' : bald_macho_ids.InputSectionId, Holds x p t q'.val) ↔ ∃ n, Holds x p t n := by
      refine ⟨fun ⟨q',h⟩ => ⟨_,h⟩,fun ⟨n,h⟩ => ?_⟩
      have lt : n < x.sections.val.length := by obtain ⟨_,there,_⟩ := h; exact (List.getElem?_eq_some_iff.mp there).1
      exact ⟨UScalar.ofNatCore n (by have : U32.max = 2^32 - 1 := by simp [U32.max,U32.numBits]
                                     show n < 2^32; omega),by rw [UScalar.ofNatCore_val_eq]; exact h⟩
    rw [number,holds,MachoLink.Bald.locate_is num]
    constructor
    · intro some_
      split at some_
      · cases some_
      · rename_i le
        cases found : atomAt atoms (t-sc.address) with
        | none => rw [found] at some_; cases some_
        | some m =>
          obtain ⟨y,hy,_,high⟩ := MachoLink.Read.atomAt_contains found
          have := (MachoLink.Read.tiles_in cut.tiles (x := (y.start,y.size)) (List.mem_of_getElem? (i := m) (by simp [hy]))).2
          dsimp only at this; omega
    · rintro ⟨le,high⟩
      obtain ⟨m,found⟩ := atom_some cut (off := t-sc.address) (by omega) (by omega)
      obtain ⟨y,hy,_⟩ := MachoLink.Read.atomAt_contains found
      rw [ite_eq_right (by omega),found]
      simp [hy]
  went q p at_ kind t q' p' i off holds at' of_ v := by
    obtain ⟨_,sc,atoms,first,sect,num,cut⟩ := numbered q p at_ kind
    have same : p'.input_section = p.input_section := by
      obtain ⟨p1,there_,same,_⟩ := holds
      exact Option.some.inj (at'.symm.trans there_) ▸ same
    have kind' : p'.flags.val % 256 = 2 := by
      obtain ⟨_,_,_,_,_,hsc,_,_,_,_,_,_,flags,_⟩ := piece_is cuts means at_
      obtain ⟨_,_,_,_,_,hsc',_,_,_,_,_,_,flags',_⟩ := piece_is cuts means at'
      rw [same,hsc] at hsc'
      cases hsc'
      rw [flags',← flags]; exact kind
    obtain ⟨some_,_⟩ := numbered _ p' at' kind'
    have own : Holds x p' t q'.val := by unfold Holds at holds ⊢; rw [same]; exact holds
    -- The atom that has the place.
    have where_ := of_
    rw [MachoLink.Bald.locate_is num] at where_
    split at where_
    · cases where_
    rename_i le
    obtain ⟨m,found,rest⟩ := Option.bind_eq_some_iff.mp where_
    obtain ⟨y,hy,ylow,yhigh⟩ := MachoLink.Read.atomAt_contains found
    rw [hy] at rest
    cases rest
    obtain ⟨start_,end_⟩ := atom_in cuts means at' some_ (by rw [same]; exact sect) (by rw [same]; exact cut) own found hy
    have positive := cut.some_ y (Array.mem_of_getElem? hy)
    have first_ : w.l.pieces.locate w.l.job.resolved f p'.input_section.val (sc.address+y.start) = some (first+m,0) := by
      rw [same,MachoLink.Bald.locate_is num,ite_eq_right (by omega),Nat.add_sub_cancel_left,MachoLink.Read.atomAt_is cut.tiles hy (Nat.le_refl _) (by omega)]
      simp [hy]
    have both := shown q' p' _ _ _ at' kind' start_ end_ first_
    have value {b start} (hb : w.im.at (first+m) = some b) (went : MachoTargets.Went (MachoRelocLookups.targets C) o q' start) :
        b+(t-sc.address-y.start) = start+(t-p'.addr.val) :=
      spots q' p' t at' some_ own _ start (by unfold MachoRelocRuns.there; rw [same,of_]; simp [hb]) went
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨start,went⟩ := both.mp (by rw [hb]; rfl)
      exact ⟨start,went,value hb went⟩
    · rintro ⟨start,went,rfl⟩
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (both.mpr ⟨start,went⟩)
      exact ⟨b,hb,(value hb went).symm⟩

#print axioms strings_is

end MachoRelocPlaced
