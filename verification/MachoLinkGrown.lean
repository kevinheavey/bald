import MachoLinkFrameReads
import MachoLinkBaldFile

/-! What the Lean linker leaves as it was when it gives the unwind records of an object relocations (`ObjectFile.explicit`): all but the records
themselves. New symbols come after the old ones. -/
namespace MachoLink
open CoreLink

/-- The symbols of `x` come first in `y`. Other files don't see those that follow, and these don't divide a section. -/
def Frames.State.Before (x y : State) : Prop := ∃ l : List Symbol, y.symbols.toList = x.symbols.toList ++ l ∧ ∀ s ∈ l, s.external = false ∧ Read.Symbol.divides s = false

namespace Frames
theorem State.Before.refl (x : State) : x.Before x := ⟨[],by simp,by simp⟩
theorem State.Before.trans {x y z : State} (a : x.Before y) (b : y.Before z) : x.Before z := by
  obtain ⟨l,is,own⟩ := a
  obtain ⟨m,is',own'⟩ := b
  exact ⟨l ++ m,by rw [is',is,List.append_assoc],fun s h => (List.mem_append.mp h).elim (own s) (own' s)⟩

theorem State.Before.at_ {x y : State} (h : x.Before y) (i : Nat) (s : Symbol) (at_ : x.symbols[i]? = some s) : y.symbols[i]? = some s := by
  obtain ⟨l,is,_⟩ := h
  rw [← Array.getElem?_toList] at at_ ⊢
  rw [is,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_

theorem State.name_before {x : State} {k a : Nat} : x.Before (x.name k a).1 := ⟨[mark k a],by simp [State.name],by simp [mark,Read.Symbol.divides]⟩

theorem State.find_before {x : State} {f : ObjectFile} {a : Int} {r : State × Nat} (run : x.find f a = .ok r) : x.Before r.1 := by
  unfold State.find at run
  split at run
  · cases run; exact State.name_before
  · cases run

theorem State.point_before {x : State} {f : ObjectFile} {k : Nat} {fixups} {p e : Nat} {r : State × Nat} (run : x.point f k fixups p e = .ok r) : x.Before r.1 := by
  unfold State.point at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨y,found,run⟩ := bind_ok.mp run
  cases run
  exact (State.find_before found).trans (State.name_before (x := y.1))

theorem State.common_before {x y : State} {f : ObjectFile} {k p next : Nat} (run : x.common f k p next = .ok y) : x.Before y := by
  unfold State.common at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  have done_ : ∀ (person : Option Nat) (c : Runtime.Frames.Common), (pure { (x.name k ((f.sections[k]!).address+p)).1 with
      commons := (x.name k ((f.sections[k]!).address+p)).1.commons.insert p ⟨(x.name k ((f.sections[k]!).address+p)).2,person,c⟩ } : Result State) = .ok y → x.Before y := by
    intro _ _ run; cases run; exact State.name_before (x := x)
  simp only at run
  split at run
  · exact done_ _ _ run
  · obtain ⟨_,_,run⟩ := bind_ok.mp run
    split at run
    · exact done_ _ _ run
    · cases run
  · cases run

theorem State.frame_before {x y : State} {f : ObjectFile} {k : Nat} {fixups} {p next : Nat} (run : x.frame f k fixups p next = .ok y) : x.Before y := by
  unfold State.frame at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  simp only at run
  split at run
  case h_2 => cases run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨z,first,run⟩ := bind_ok.mp run
  have start : x.Before z.1 := by
    obtain ⟨l,is,own⟩ := State.point_before first
    obtain ⟨m,is',own'⟩ := State.name_before (x := x) (k := k) (a := (f.sections[k]!).address+p+4)
    exact ⟨m ++ l,by rw [is,← List.append_assoc,← is']; rfl,fun s h => (List.mem_append.mp h).elim (own' s) (own s)⟩
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok.mp run
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      split at run
      · obtain ⟨u,second,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        cases run
        exact start.trans (State.point_before second)
      · obtain ⟨_,_,run⟩ := bind_ok.mp run
        cases run; exact start
    · obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases run; exact start
  · obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases run; exact start

theorem Records.before {f : ObjectFile} {k : Nat} {fixups} {p : Nat} {x y : State} {ps : List (Nat × Nat)} (r : Records f k fixups p x ps y) : x.Before y := by
  induction r with
  | done => exact .refl _
  | stop => exact .refl _
  | skip _ _ ih => exact ih
  | next _ _ _ _ one _ ih =>
    refine .trans ?_ ih
    unfold State.one at one
    obtain ⟨_,_,one⟩ := bind_ok.mp one
    obtain ⟨_,_,one⟩ := bind_ok.mp one
    split at one
    · exact State.common_before one
    · exact State.frame_before one

/-- Only the contents and relocations of the section change. -/
theorem section_same {f : ObjectFile} {k : Nat} {x y : State} {s : Section} (run : section_ f k x = .ok (y,s)) :
    x.Before y ∧ s = { f.sections[k]! with data := s.data, fixups := s.fixups } := by
  obtain ⟨_,records⟩ := section_ok run
  refine ⟨records.before,?_⟩
  unfold section_ at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  cases run; rfl
end Frames

/-- **File `g`, as it was read, and the same file `f` with relocations for its unwind records.** -/
structure ObjectFile.Grown (g f : ObjectFile) : Prop where
  arch : f.arch = g.arch
  atoms : f.atoms = g.atoms
  count : f.sections.size = g.sections.size
  sections : ∀ (k : Nat) (p q : Section), g.sections[k]? = some p → f.sections[k]? = some q → q = { p with data := q.data, fixups := q.fixups } ∧ (Read.isFrames p = false → q = p)
  added : ∃ l : List Symbol, f.symbols.toList = g.symbols.toList ++ l ∧ ∀ s ∈ l, s.external = false ∧ Read.Symbol.divides s = false

theorem ObjectFile.Grown.refl (f : ObjectFile) : f.Grown f := ⟨rfl,rfl,rfl,fun _ p q hp hq => by rw [hp] at hq; cases hq; exact ⟨rfl,fun _ => rfl⟩,[],by simp,by simp⟩

theorem ObjectFile.Grown.symbols {g f : ObjectFile} (h : g.Grown f) (i : Nat) (s : Symbol) (at_ : g.symbols[i]? = some s) : f.symbols[i]? = some s := by
  obtain ⟨l,is,_⟩ := h.added
  rw [← Array.getElem?_toList] at at_ ⊢
  rw [is,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_

theorem ObjectFile.explicit_grown {g f : ObjectFile} (run : g.explicit = .ok f) : g.Grown f := by
  unfold ObjectFile.explicit at run
  have run := Pieces.label_ok.mp run
  obtain ⟨z,loop,run⟩ := bind_ok.mp run
  cases run
  -- What holds after section `n`.
  have kept := Pieces.range_loop (I := fun _ (s : Frames.State × Array Section) => s.2.size = g.sections.size ∧
      (∀ (k : Nat) (p q : Section), g.sections[k]? = some p → s.2[k]? = some q → q = { p with data := q.data, fixups := q.fixups } ∧ (Read.isFrames p = false → q = p)) ∧
      ({ symbols := g.symbols } : Frames.State).Before s.1) (fun n lt b r now one => by
    obtain ⟨size,same,symbols⟩ := now
    simp only at one
    split at one
    · next frames =>
      obtain ⟨⟨y,s⟩,ran,one⟩ := bind_ok.mp one
      cases one
      obtain ⟨before,is⟩ := Frames.section_same (Pieces.label_ok.mp ran)
      refine ⟨_,rfl,by simpa using size,fun k p q hp hq => ?_,symbols.trans before⟩
      simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hq
      split at hq
      · next e =>
        subst e
        split at hq
        · cases hq
          have own : g.sections[n]! = p := by rw [getElem!_def,hp]
          rw [own] at is frames
          exact ⟨is,fun no => by rw [no] at frames; cases frames⟩
        · cases hq
      · exact same k p q hp hq
    · cases one; exact ⟨_,rfl,size,same,symbols⟩) ⟨rfl,fun _ p q hp hq => by rw [hp] at hq; cases hq; exact ⟨rfl,fun _ => rfl⟩,.refl _⟩ loop
  exact ⟨rfl,rfl,kept.1,kept.2.1,kept.2.2⟩

/-- **What Bald read stands for a file of the link.** The file as it was read (`g`) has fewer symbols if it has unwind records. -/
def Bald.Held.Reads (h : Bald.Held) (f : ObjectFile) : Prop := ∃ g : ObjectFile, h.Means g ∧ g.Grown f

theorem Bald.Held.Reads.symbols {h : Bald.Held} {f : ObjectFile} (reads : h.Reads f) {k : Nat} {r : Read.Row} (at_ : h.rows[k]? = some r) (stab : r.stab = false) :
    ∃ i s, h.number k = some i ∧ f.symbols[i]? = some s ∧ Read.readSymbol r h.sections.toArray = .ok s := by
  obtain ⟨g,means,grown⟩ := reads
  obtain ⟨i,s,num,hs,run⟩ := means.symbols k r at_ stab
  exact ⟨i,s,num,grown.symbols i s hs,run⟩

/-- A symbol without a row is one that the Lean linker added. -/
theorem Bald.Held.Reads.rowed {h : Bald.Held} {f : ObjectFile} (reads : h.Reads f) {i : Nat} {s : Symbol} (at_ : f.symbols[i]? = some s) :
    (∃ k, h.number k = some i) ∨ s.external = false ∧ Read.Symbol.divides s = false := by
  obtain ⟨g,means,grown⟩ := reads
  refine Decidable.or_iff_not_imp_right.mpr fun other => (means.numbered i).mp ?_
  obtain ⟨l,is,own⟩ := grown.added
  rw [← Array.getElem?_toList,is] at at_
  refine Decidable.byContradiction fun no => ?_
  rw [List.getElem?_append_right (by simpa using no)] at at_
  exact other (own s (List.mem_of_getElem? at_))

/-- Symbols that other files see have a row. -/
theorem Bald.Held.Reads.numbered {h : Bald.Held} {f : ObjectFile} (reads : h.Reads f) {i : Nat} {s : Symbol} (at_ : f.symbols[i]? = some s) (ext : s.external = true) : ∃ k, h.number k = some i :=
  (reads.rowed at_).resolve_right fun ⟨no,_⟩ => by rw [no] at ext; cases ext

/-- So have those that divide a section. -/
theorem Bald.Held.Reads.dividing {h : Bald.Held} {f : ObjectFile} (reads : h.Reads f) {i : Nat} {s : Symbol} (at_ : f.symbols[i]? = some s) (divides : Read.Symbol.divides s = true) :
    ∃ k, h.number k = some i :=
  (reads.rowed at_).resolve_right fun ⟨_,no⟩ => by rw [no] at divides; cases divides

theorem Bald.Held.Reads.arch {h : Bald.Held} {f : ObjectFile} (reads : h.Reads f) : f.arch = h.arch := by
  obtain ⟨g,means,grown⟩ := reads; exact grown.arch.trans means.arch
theorem Bald.Held.Reads.atoms {h : Bald.Held} {f : ObjectFile} (reads : h.Reads f) : f.atoms = h.atoms := by
  obtain ⟨g,means,grown⟩ := reads; exact grown.atoms.trans means.atoms
theorem Bald.Held.Reads.count {h : Bald.Held} {f : ObjectFile} (reads : h.Reads f) : f.sections.size = h.sections.length := by
  obtain ⟨g,means,grown⟩ := reads; exact grown.count.trans means.count

/-- A section is as Bald read it, but the bytes of unwind records can have changed. -/
theorem Bald.Held.Reads.sections {h : Bald.Held} {f : ObjectFile} (reads : h.Reads f) (n : Nat) (s p : Section) (hs : h.sections[n]? = some s) (hp : f.sections[n]? = some p) :
    p.flags = s.flags ∧ p.address = s.address ∧ p.size = s.size ∧ (Read.isFrames p = false → Bald.SameSection s p) := by
  obtain ⟨g,means,grown⟩ := reads
  have ⟨q,hq⟩ : ∃ q, g.sections[n]? = some q := ⟨_,Array.getElem?_eq_getElem (by rw [← grown.count]; exact (Array.getElem?_eq_some_iff.mp hp).1)⟩
  have same := means.sections n s q hs hq
  obtain ⟨is,plain⟩ := grown.sections n q p hq hp
  refine ⟨by rw [is]; exact same.flags,by rw [is]; exact same.address,by rw [is]; exact same.size,fun no => ?_⟩
  rw [plain (by rw [is] at no; exact no)]; exact same

#print axioms ObjectFile.explicit_grown
end MachoLink
