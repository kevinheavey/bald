import MachoLinkWalked
import MachoLinkBaldUnwind
import MachoLinkBaldCuts

/-! What `-dead_strip` takes as given of an object (`Parts.Reads`), from what reading and cutting make of it. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink Read

/-- The object `x` as the walk gets it. After cutting, Bald has put `__objc_imageinfo` of all objects into one section and has given `__eh_frame` the relocations that the
assembler left out. The rest is as before. -/
structure Merged (x q : Parts) : Prop where
  arch : q.held.arch = x.held.arch
  rows : q.held.rows = x.held.rows
  records : ∀ (n : Nat) (s : Section), x.held.sections[n]? = some s → isInfo s = false → isFrames s = false → q.held.records[n]? = x.held.records[n]?
  count : q.held.sections.length = x.held.sections.length
  sections : ∀ (n : Nat) (s : Section), x.held.sections[n]? = some s → isInfo s = false → ∃ t, q.held.sections[n]? = some t ∧ t.name = s.name ∧ t.flags = s.flags
  pieces : q.pieces = x.pieces
  home : q.home = x.home

/-- Where Bald may cut: at the end of a section, and where the Lean linker's atoms start. -/
def Atoms (h : Held) (f : ObjectFile) (k c : Nat) : Prop := ∀ atoms, f.divide = .ok atoms → ∃ s, h.sections[k]? = some s ∧ (c = s.size ∨ Starts atoms k c)

/-- Every section has an atom at its start, also an empty one. -/
theorem first_atom {f : ObjectFile} {atoms : Array (Array Atom)} (ok : f.divide = .ok atoms) {k : Nat} {p : Section} (hp : f.sections[k]? = some p) {as : Array Atom} (has : atoms[k]? = some as) :
    ∃ (i : Nat) (a : Atom), as[i]? = some a ∧ a.start = 0 := by
  obtain ⟨as',rows,has',run,_⟩ := divided ok hp
  cases has.symm.trans has'
  have tiles := divide_tiles run
  have some_ : as.toList ≠ [] := by
    intro none_
    unfold Read.divide at run
    obtain ⟨cuts,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases run
    have go : ∀ (cs : List Nat) (n : Nat), Read.pieces p.size n cs ≠ [] := by
      intro cs
      induction cs with
      | nil => intro n; simp [Read.pieces]
      | cons c cs ih =>
        intro n
        unfold Read.pieces
        split
        · simp
        · exact ih n
    exact go cuts 0 (by simpa using none_)
  match h : as.toList with
  | [] => exact absurd h some_
  | a :: l =>
    rw [h] at tiles
    exact ⟨0,a,by rw [← Array.getElem?_toList,h]; rfl,tiles.1⟩

/-- **What the walk takes as given of an object follows from reading and cutting it.** Left are two things that no compiler does: an alias that others can't see,
and a record that leads to an empty piece. -/
theorem reads_of {h : Held} {x q : Parts} {f : ObjectFile} (means : h.Means f) (well : f.WellFormed) (cut : CutFrom h (Atoms h f) x) (merged : Merged x q)
    (aliases : ∀ s ∈ f.symbols, ∀ t, s.location = .alias t → s.external = true)
    (firm : ∀ n m, Refers q (fun _ _ => False) n (.inl m) → ∀ (k : Nat) (ps : List Piece), q.pieces[k]? = some ps → ∀ a b, (a,b,m) ∈ ps → Firm ps (a,b,m)) : q.Reads f := by
  have old : ∀ {k : Nat} {p : Section}, f.sections[k]? = some p → ∃ s, h.sections[k]? = some s ∧ SameSection s p := fun {k p} hp => by
    have lt : k < h.sections.length := by rw [← means.count]; exact (Array.getElem?_eq_some_iff.mp hp).1
    exact ⟨_,List.getElem?_eq_getElem lt,means.sections k _ p (List.getElem?_eq_getElem lt) hp⟩
  have listed : ∀ {k : Nat} {ps : List Piece}, x.pieces[k]? = some ps → ∃ s, h.sections[k]? = some s := fun {k ps} hs => by
    have lt := (List.getElem?_eq_some_iff.mp hs).1
    rw [cut.count] at lt
    exact ⟨_,List.getElem?_eq_getElem lt⟩
  constructor
  case follow =>
    intro k s hs _ _
    obtain ⟨t,ht,same⟩ := old hs
    have lt : k < x.pieces.length := by rw [cut.count]; exact (List.getElem?_eq_some_iff.mp ht).1
    obtain ⟨some_,follow⟩ := cut.follow k t _ ht (List.getElem?_eq_getElem lt)
    exact ⟨_,by rw [merged.pieces]; exact List.getElem?_eq_getElem lt,some_,by rw [same.size]; exact follow⟩
  case known =>
    intro k ps hs p mem
    rw [merged.pieces] at hs
    rw [merged.count]
    have : p.2.2 ∈ x.pieces.flatten.map (·.2.2) := List.mem_map_of_mem (List.mem_flatten.mpr ⟨ps,List.mem_of_getElem? hs,mem⟩)
    rw [cut.numbers] at this
    exact List.mem_range.mp this
  case coarse =>
    intro atoms k as ps ok has hs p mem tight
    rw [merged.pieces] at hs
    obtain ⟨s,hsec⟩ := listed hs
    obtain ⟨_,follow⟩ := cut.follow k s ps hsec hs
    have ltf : k < f.sections.size := by rw [means.count]; exact (List.getElem?_eq_some_iff.mp hsec).1
    by_cases z : p.1 = 0
    · rw [z]; exact first_atom ok (Array.getElem?_eq_getElem ltf) has
    · obtain ⟨s',hs',at_⟩ := cut.cuts k ps hs p mem z atoms ok
      cases hsec.symm.trans hs'
      rcases at_ with e | ⟨as',a,has',ma,e⟩
      · -- A piece at the end is empty, and another is before it.
        exfalso
        rcases tight with some_ | only_
        · have bounds := follow.bounds.2.1 p mem
          omega
        · rw [only_] at follow
          exact z follow.1
      · cases has.symm.trans has'
        obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp ma
        exact ⟨i,_,Array.getElem?_eq_getElem lt,e⟩
  case empty =>
    intro k s ps hs hp z
    obtain ⟨t,ht,same⟩ := old hs
    exact Nat.le_of_eq (cut.empty k t ps ht (merged.pieces ▸ hp) (by rw [← same.size]; exact z))
  case named =>
    intro k s ps hs _ info hp p mem
    obtain ⟨t,ht,same⟩ := old hs
    obtain ⟨u,hu,piece⟩ := cut.parts k t ps ht (merged.pieces ▸ hp) p mem
    obtain ⟨v,hv,name,flags⟩ := merged.sections _ u hu (by unfold isInfo at info ⊢; rw [piece.name,← same.name]; exact info)
    exact ⟨v,hv,by rw [name,piece.name,same.name],by rw [flags,piece.flags,same.flags]⟩
  case fixups =>
    intro k s ps hs plain info frames hp p mem
    obtain ⟨t,ht,same⟩ := old hs
    obtain ⟨u,hu,piece⟩ := cut.parts k t ps ht (merged.pieces ▸ hp) p mem
    obtain ⟨rs,fs,hr,join,pairs⟩ := piece_fixups cut means well hs (by
      intro d; unfold debug at d; unfold Section.dropped at plain; rw [d] at plain; simp at plain) (merged.pieces ▸ hp) mem
    refine ⟨rs,fs,?_,?_,by rw [merged.pieces]; exact pairs⟩
    · rw [merged.records _ u hu (by unfold isInfo at info ⊢; rw [piece.name,← same.name]; exact info)
        (by unfold isFrames at frames ⊢; rw [piece.name,piece.segment,← same.name,← same.segment]; exact frames)]
      exact hr
    have target : q.held.target = x.held.target := by unfold Held.target; rw [merged.count,merged.rows]
    rw [merged.arch,target]; exact join
  case rows =>
    intro r i num
    have num' : h.number r = some i := by unfold Held.number at num ⊢; rw [← cut.rows,← merged.rows]; exact num
    have there : (numbering h.rows 0)[r]? = some (some i) := by
      unfold Held.number at num'
      cases e : (numbering h.rows 0)[r]? with
      | none => rw [e] at num'; cases num'
      | some y => rw [e] at num'; exact congrArg some num'
    obtain ⟨_,y,hy,stab,_⟩ := numbering_kept there
    obtain ⟨i',s,num2,hs,reads⟩ := means.symbols r y hy stab
    cases num'.symm.trans num2
    refine ⟨y,s,by rw [merged.rows,cut.rows]; exact hy,hs,?_⟩
    unfold readSymbol at reads
    obtain ⟨loc,locates,reads⟩ := bind_ok.mp reads
    obtain ⟨_,defined,reads⟩ := bind_ok.mp reads
    obtain ⟨_,_,reads⟩ := bind_ok.mp reads
    cases reads
    refine ⟨rfl,rfl,fun t loc => aliases _ (Array.mem_of_getElem? hs) t loc,fun size align loc => ?_,fun k loc => ?_⟩
    · dsimp only at loc ⊢
      subst loc
      simpa using require_ok.mp defined
    · dsimp only at loc ⊢
      subst loc
      unfold symbolLocation at locates
      split at locates
      · split at locates <;> cases locates
      · cases locates
      · cases locates
      · next kind =>
        split at locates
        case h_2 => cases locates
        next t ht =>
        obtain ⟨_,sect,locates⟩ := bind_ok.mp locates
        obtain ⟨_,_,locates⟩ := bind_ok.mp locates
        cases locates
        have sect : y.sect ≠ 0 := by simpa using require_ok.mp sect
        have ht : h.sections[y.sect-1]? = some t := by simpa using ht
        have lt : y.sect-1 < x.pieces.length := by rw [cut.count]; exact (List.getElem?_eq_some_iff.mp ht).1
        have homes : r < x.home.length := by rw [cut.home.1]; exact (List.getElem?_eq_some_iff.mp hy).1
        have ltf : y.sect-1 < f.sections.size := by rw [means.count]; exact (List.getElem?_eq_some_iff.mp ht).1
        have same := means.sections _ t _ ht (Array.getElem?_eq_getElem ltf)
        refine ⟨kind,_,_,_,Array.getElem?_eq_getElem ltf,by rw [merged.pieces]; exact List.getElem?_eq_getElem lt,by rw [merged.home]; exact List.getElem?_eq_getElem homes,?_⟩
        rw [same.address]
        exact cut.home.2 r y _ hy stab kind sect (List.getElem?_eq_getElem homes) _ t (List.getElem?_eq_getElem lt) ht
      · cases locates
  case firm => exact firm

#print axioms reads_of
end MachoLink.Bald
