import SelectionStage
import SystemLinkPrepareProofs

/-! The sections of a `Selection` come in the order of the files and, within a file, of their numbers, each once. The stage for the layout uses it. -/
namespace SystemLink.Stages
open Meaning
open Choosing (Pairs)
open Live (places candidate_place at')

/-- The sections of each input have their places as numbers. Every reader gives them these. -/
def Numbered (r : Resolved) : Prop := ∀ f n, Live.Place r f n → (at' r f n).index = n

/-- The order of the files, and then of the sections. -/
def Before (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

private theorem places_ordered (r : Resolved) : (places r).Pairwise Before := by
  unfold places
  rw [List.pairwise_flatMap]
  refine ⟨fun f _ => ?_,?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun lt => .inr ⟨rfl,lt⟩
  · refine List.pairwise_lt_range.imp fun lt x hx y hy => ?_
    simp only [List.mem_map] at hx hy
    obtain ⟨_,_,rfl⟩ := hx
    obtain ⟨_,_,rfl⟩ := hy
    exact .inl lt

private theorem rebuild_index (c : Contribution) (rs : Array Frames.Record) (keep : Frames.Record → Bool) (m : Machine) :
    (Frames.rebuild c rs keep m).index = c.index := by
  unfold Frames.rebuild
  rfl

private theorem fitted_rows {as bs : List Atom} (h : Pairs Fitted as bs) :
    bs.map (fun a => (a.file,a.data.index)) = as.map fun a => (a.file,a.data.index) := by
  induction h with
  | nil => rfl
  | cons one _ ih => simp [ih,one.file,one.index]

theorem gather_ordered {fate : Fate} {index : Std.HashMap String Nat} {atoms : List Atom} (ok : gather fate index = .ok atoms)
    (numbered : Numbered fate.link.source) : (atoms.map fun a => (a.file,a.data.index)).Pairwise Before := by
  obtain ⟨out,pairs,sound⟩ := gather_sections ok
  rw [fitted_rows pairs,List.map_map]
  have same : out.map ((fun a => (a.file,a.data.index)) ∘ (·.2)) = out.map (·.1) := by
    refine List.map_congr_left fun p mem => ?_
    obtain ⟨file,cand⟩ := sound.files p mem
    have place := candidate_place cand
    have right := numbered _ _ place
    refine Prod.ext file ?_
    show p.2.data.index = p.1.2
    by_cases n : Frames.named (at' fate.link.source p.1.1 p.1.2) = true
    · obtain ⟨rs,keep,_,_,_,all,_⟩ := sound.frames _ _ place cand n
      rw [all p.2 mem]
      exact (rebuild_index ..).trans right
    · rw [sound.copied p mem (by simpa using n)]
      exact right
  rw [same]
  exact (places_ordered fate.link.source).sublist sound.order

theorem choose_ordered {o : Options} {inputs : List Input} {named : List Nat} {p : Meaning.Selection} (ok : Chosen.choose o inputs named = .ok p)
    (numbered : Numbered p.link.source) : (p.atoms.toList.map fun a => (a.file,a.data.index)).Pairwise Before := by
  unfold Chosen.choose at ok
  obtain ⟨⟨fate,index⟩,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨⟨last,atoms⟩,trimmed,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  exact gather_ordered (trim_exact trimmed).1 numbered

/-- No section comes twice. -/
theorem choose_distinct {o : Options} {inputs : List Input} {named : List Nat} {p : Meaning.Selection} (ok : Chosen.choose o inputs named = .ok p)
    (numbered : Numbered p.link.source) : ((List.range p.atoms.size).map fun i => (p.atoms[i]!.file,p.atoms[i]!.data.index)).Nodup := by
  have same : (List.range p.atoms.size).map (fun i => (p.atoms[i]!.file,p.atoms[i]!.data.index)) = p.atoms.toList.map fun a => (a.file,a.data.index) := by
    refine List.ext_getElem (by simp) fun i a b => ?_
    simp only [List.length_map,List.length_range] at a
    simp [getElem!_pos p.atoms i a]
  rw [same]
  refine (choose_ordered ok numbered).imp fun {a b} h e => ?_
  subst e
  rcases h with h | h <;> omega

/-- The sections of one file come in the order of their numbers. -/
theorem choose_orderly {o : Options} {inputs : List Input} {named : List Nat} {p : Meaning.Selection} (ok : Chosen.choose o inputs named = .ok p)
    (numbered : Numbered p.link.source) (i j : Nat) (hi : i < p.atoms.size) (hj : j < p.atoms.size) (file : p.atoms[i]!.file = p.atoms[j]!.file) :
    i < j ↔ p.atoms[i]!.data.index < p.atoms[j]!.data.index := by
  have all := List.pairwise_iff_getElem.mp (choose_ordered ok numbered)
  have step : ∀ m n, (hm : m < p.atoms.size) → (hn : n < p.atoms.size) → m < n → Before (p.atoms[m]!.file,p.atoms[m]!.data.index) (p.atoms[n]!.file,p.atoms[n]!.data.index) := by
    intro m n hm hn lt
    have := all m n (by simpa using hm) (by simpa using hn) lt
    simpa [getElem!_pos p.atoms m hm,getElem!_pos p.atoms n hn] using this
  constructor
  · intro lt
    rcases step i j hi hj lt with h | h
    · simp only at h; omega
    · exact h.2
  · intro lt
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact h
    · omega
    · rcases step j i hj hi h with h | h <;> simp only at h <;> omega

end SystemLink.Stages
