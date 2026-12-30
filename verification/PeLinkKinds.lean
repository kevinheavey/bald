import PeLinkLined
import PeLinkPrepare

/-! Sections that only the claim has: one for each tentative definition that counts, and one for each pointer that the linker makes. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink (Table)

/-- What `lowerCommons` does to one file: `p` is `q` with storage for some of its symbols, no two of which share it. -/
structure Lowered (q p : ObjectFile) : Prop where
  more : q.sections.size ≤ p.sections.size
  apart : ∀ (k : Nat) (s : Symbol) (n : Nat), p.symbols[k]? = some s → s.location = .inside n → q.sections.size ≤ n →
    n < p.sections.size ∧ ∀ (j : Nat) (t : Symbol), p.symbols[j]? = some t → t.location = .inside n → j = k

theorem Lowered.start {q : ObjectFile} (own : ∀ (k : Nat) (s : Symbol) (n : Nat), q.symbols[k]? = some s → s.location = .inside n → n < q.sections.size) : Lowered q q :=
  ⟨Nat.le_refl _,fun k s n h e le => absurd (own k s n h e) (Nat.not_lt.mpr le)⟩

/-- One more. -/
theorem Lowered.more_ {q p : ObjectFile} (h : Lowered q p) (storage : Section) (k : Nat) : Lowered q { p with
    sections := p.sections.push storage
    symbols := p.symbols.modify k fun s => { s with location := .inside p.sections.size, value := 0 } } := by
  refine ⟨by simp only [Array.size_push]; have := h.more; omega,fun j s n hj e le => ?_⟩
  -- The symbol that changed is the only one in the new section.
  have cases_ : ∀ {j : Nat} {s : Symbol} {n : Nat}, (p.symbols.modify k fun s => { s with location := .inside p.sections.size, value := 0 })[j]? = some s → s.location = .inside n →
      j = k ∧ n = p.sections.size ∨ j ≠ k ∧ p.symbols[j]? = some s := by
    intro j s n hj e
    rw [Array.getElem?_modify] at hj
    split at hj
    · rename_i same
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hj
      cases e
      exact .inl ⟨same.symm,rfl⟩
    · rename_i other
      exact .inr ⟨fun e => other e.symm,hj⟩
  simp only [Array.size_push]
  rcases cases_ hj e with ⟨rfl,rfl⟩ | ⟨ne,old⟩
  · refine ⟨by omega,fun i t hi e' => ?_⟩
    rcases cases_ hi e' with ⟨rfl,_⟩ | ⟨_,old'⟩
    · rfl
    · exact absurd (h.apart i t _ old' e' h.more).1 (Nat.lt_irrefl _)
  · obtain ⟨lt,only⟩ := h.apart j s n old e le
    refine ⟨by omega,fun i t hi e' => ?_⟩
    rcases cases_ hi e' with ⟨_,rfl⟩ | ⟨_,old'⟩
    · exact absurd lt (Nat.lt_irrefl _)
    · exact only i t old' e'

/-- Each file is lowered, or stays an import. -/
def AllLowered (files out : Array Loaded) : Prop :=
  ∀ (f : Nat) (q : ObjectFile), files[f]? = some (.object q) → (∀ (k : Nat) (s : Symbol) (n : Nat), q.symbols[k]? = some s → s.location = .inside n → n < q.sections.size) →
    ∃ p, out[f]? = some (.object p) ∧ Lowered q p

theorem lowered (limit : Nat) (alignments : Array (String × Nat)) (t : Table Claim) (files : Array Loaded) : AllLowered files (PeLink.Link.lowerCommons limit alignments t files) := by
  unfold PeLink.Link.lowerCommons
  simp only [Id.run_bind,Id.run_pure]
  rw [← Array.forIn_toList]
  refine kept_true (AllLowered files) _ _ _ (fun f q h own => ⟨q,h,.start own⟩) fun g _ out hout => ?_
  split
  · rename_i f k n _
    intro f' q hq own
    obtain ⟨p,hp,low⟩ := hout f' q hq own
    unfold PeLink.Link.changeObject
    simp only [Id.run_pure,ForInStep.value]
    rw [Array.getElem?_modify]
    split
    · rw [hp]
      exact ⟨_,rfl,low.more_ _ k⟩
    · exact ⟨p,hp,low⟩
  · exact hout

/-- A pointer that the linker makes doesn't look like the slot of an import library. -/
theorem plain (l : Link) {f : Nat} {name : String} (h : l.object? f = some (localImport l.options.machine name)) : l.slotOf f 0 = none := by
  unfold Link.slotOf
  rw [Link.object_file h]
  simp [localImport]

/-- **What the layout asks of the claim's files.** `files` are those before tentative storage gets sections, and `read` says that Bald read as many sections as the claim. Left are
the pointers that the linker makes: the first file is none, and there is one for each name. -/
theorem kinds {x : Selected} {l : Link} (hx : x.Fits l) {limit : Nat} {alignments : Array (String × Nat)} {table : Table Claim} {files : Array Loaded}
    (is : l.resolved.files = PeLink.Link.lowerCommons limit alignments table files)
    (read : ∀ (f o : Nat) (b : ObjectFile), x.object f = some o → x.file o = some b → ∃ q, files[f]? = some (.object q) ∧ q.sections.size = b.sections.size ∧
      ∀ (k : Nat) (s : Symbol) (n : Nat), q.symbols[k]? = some s → s.location = .inside n → n < q.sections.size)
    (own : ∀ name, l.object? 0 ≠ some (localImport l.options.machine name))
    (cell : ∀ f g name, l.object? f = some (localImport l.options.machine name) → l.object? g = some (localImport l.options.machine name) → f = g) : Kinds x l where
  cells f name h := (hx.cells f name h).1
  cell := cell
  own := own
  plain _ _ := plain l
  common f p b o j k s t s' t' n hf hb hp hs ht hs' ht' loc loc' at_ at' := by
    obtain ⟨q,hq,size,inside⟩ := read f o b hf hb
    obtain ⟨p',hp',low⟩ := lowered limit alignments table files f q hq inside
    rw [← is,Link.object_file hp] at hp'
    cases hp'
    obtain ⟨b',p',hb',hp',same⟩ := hx.same f o hf
    cases hb.symm.trans hb'
    cases hp.symm.trans hp'
    obtain ⟨u,hu,_,_,kind⟩ := same.symbols k t ht
    cases ht'.symm.trans hu
    have after : b.sections.size ≤ n := by
      rcases kind with ⟨e,_⟩ | ⟨_,_,m,e,le⟩
      · rw [loc',at'] at e; cases e
      · rw [at'] at e; cases e; exact le
    exact (low.apart k t n ht at' (size ▸ after)).2 j s hs at_

#print axioms lowered
#print axioms kinds
end PeLink.Meaning
