import DsoAcceptParse
import DsoRequests
import DsoIntact

/-! What `tidy` says about a library, clause by clause. -/
open Aeneas Aeneas.Std Result
namespace bald_dynamic
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Machine SharedFile)
open SystemLink.Stages hiding asked
open bald_dso_tables (aligned_needs aligned_asks)

/-- This section is a string table in the file: empty, or with a zero byte at both ends. -/
structure Text (b : ByteArray) (t : Section) : Prop where
  kind : t.kind = 3
  fits : t.start + t.size ≤ b.size
  ends : t.size = 0 ∨ Relr.Elf.bytes b t.start = 0 ∧ Relr.Elf.bytes b (t.start + t.size - 1) = 0

structure Tidy (b : ByteArray) (f : FileInfo) : Prop where
  small : b.size < 2^32
  even : number b 40 8 % 8 = 0
  loaded : number b 56 2 = 0 ∨ number b 54 2 = 56 ∧ number b 32 8 % 8 = 0 ∧ number b 32 8 + 56 * number b 56 2 ≤ b.size
  alone : (f.sections.toList.filter (·.kind == 6)).length ≤ 1
  links : ∀ x y, x ∈ f.sections.toList → x.kind = 0x6ffffffd ∨ x.kind = 0x6ffffffe → f.sections.toList.find? (·.kind == 6) = some y → x.link = y.link
  inside : ∀ s ∈ f.sections.toList, s.kind ≠ 8 → s.start + s.size ≤ b.size
  symbols : ∀ s ∈ f.sections.toList, s.kind = 11 → s.stride = 24 ∧ s.size % 24 = 0 ∧ s.start % 8 = 0 ∧ s.info ≤ s.size/24 ∧
    ∃ t, f.sections[s.link]? = some t ∧ Text b t
  dynamic : ∀ s ∈ f.sections.toList, s.kind = 6 → s.stride = 16 ∧ s.size % 16 = 0 ∧ s.start % 8 = 0 ∧
    ∃ t, f.sections[s.link]? = some t ∧ Text b t ∧ ∀ p ∈ SharedFile.tags .x86 b s, p.1 ∈ [1,14,15,29,0x6ffffefc] → p.2 < t.size
  index : ∀ s ∈ f.sections.toList, s.kind = 0x6fffffff → s.stride = 2 ∧ s.size % 2 = 0 ∧ s.start % 2 = 0 ∧
    ∀ i < f.symbols.size, f.symbols[i]!.sect = 0 → 1 < number b (s.start+2*i) 2 % 0x8000 →
      ∃ n, f.sections.toList.find? (·.kind == 0x6ffffffe) = some n ∧ number b (s.start+2*i) 2 % 0x8000 ∈ SystemLink.Stages.asked b (n.start+n.size) n.info n.start
  defined : ∀ s ∈ f.sections.toList, s.kind = 0x6ffffffd → s.start % 4 = 0 ∧
    ∃ t, f.sections[s.link]? = some t ∧ Text b t ∧ chained b (s.start+s.size) t.size s.info s.start = true
  needed : ∀ s ∈ f.sections.toList, s.kind = 0x6ffffffe → (∃ t, f.sections[s.link]? = some t ∧ Text b t) ∧ aligned_needs b s.info s.start

theorem tidy_ok {b : ByteArray} {f : FileInfo} (info : (Machine.format .x86).readInfo 3 62 b 11 = .ok f) (ok : tidy b = true) : Tidy b f := by
  unfold tidy at ok
  rw [info] at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩ := ok
  have text {link : Nat} (h : ((f.sections[link]?).any fun s => s.kind == 3 && decide (s.start+s.size ≤ b.size) &&
      (s.size == 0 || Relr.Elf.bytes b s.start == 0 && Relr.Elf.bytes b (s.start+s.size-1) == 0)) = true) :
      ∃ t, f.sections[link]? = some t ∧ Text b t := by
    cases at_ : f.sections[link]? with
    | none => rw [at_] at h; cases h
    | some t =>
      rw [at_,Option.any_some] at h
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      exact ⟨t,rfl,h.1.1,h.1.2,h.2⟩
  have each (s : Section) (mem : s ∈ f.sections.toList) := List.all_eq_true.mp a6 s mem
  simp only [Bool.and_eq_true] at each
  refine ⟨by simpa using a1,by simpa using a2,?_,by simpa using a4,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a3
    exact a3.imp id fun h => ⟨h.1.1,h.1.2,h.2⟩
  · intro x y mem kind hy
    have h := List.all_eq_true.mp a5 x mem
    rw [Bool.or_eq_true] at h
    have h := h.resolve_left (by rcases kind with k | k <;> simp [k])
    obtain ⟨z,mz,h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have one : ∀ u ∈ f.sections.toList, u.kind = 6 → u = y := by
      intro u mu ku
      have mu : u ∈ f.sections.toList.filter (·.kind == 6) := List.mem_filter.mpr ⟨mu,by simpa using ku⟩
      have my : y ∈ f.sections.toList.filter (·.kind == 6) := List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hy,by simpa using List.find?_some hy⟩
      have few : (f.sections.toList.filter (·.kind == 6)).length ≤ 1 := by simpa using a4
      obtain ⟨w,l⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm few (List.length_pos_of_mem mu))
      rw [l] at mu my; rw [List.mem_singleton.mp mu,List.mem_singleton.mp my]
    rw [← h.2,one z mz h.1]
  · intro s mem kind
    have h := (each s mem).1
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact h.resolve_left kind
  · intro s mem kind
    have h := (each s mem).2
    rw [ite_eq_left (by simpa using kind)] at h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    exact ⟨h1,h2,h3,h4,text h5⟩
  · intro s mem kind
    have h := (each s mem).2
    rw [ite_eq_right (by simp [kind]),ite_eq_left (by simpa using kind)] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    obtain ⟨t,at_,t_⟩ := text h4
    refine ⟨h1,h2,h3,t,at_,t_,fun p mem tag => ?_⟩
    have := List.all_eq_true.mp h5 p mem
    rw [at_,Option.elim_some,Bool.or_eq_true] at this
    have := this.resolve_left (by
      rw [Bool.not_eq_true',Bool.not_eq_false]; exact List.contains_iff_mem.mpr tag)
    simpa using this
  · intro s mem kind
    have h := (each s mem).2
    rw [ite_eq_right (by simp [kind]),ite_eq_right (by simp [kind]),ite_eq_left (by simpa using kind)] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    refine ⟨h1,h2,h3,fun i inside undef big => ?_⟩
    have := List.all_eq_true.mp h4 i (List.mem_range.mpr inside)
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at this
    have := (this.resolve_left (by rintro (h | h); exacts [h undef,by omega]))
    cases found : f.sections.toList.find? (·.kind == 0x6ffffffe) with
    | none => rw [found] at this; cases this
    | some n => rw [found,Option.any_some] at this; exact ⟨n,rfl,by simpa using this⟩
  · intro s mem kind
    have h := (each s mem).2
    rw [ite_eq_right (by simp [kind]),ite_eq_right (by simp [kind]),ite_eq_right (by simp [kind]),ite_eq_left (by simpa using kind)] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨h1,h2⟩,h3⟩ := h
    obtain ⟨t,at_,t_⟩ := text h1
    rw [at_,Option.elim_some] at h3
    exact ⟨h2,t,at_,t_,h3⟩
  · intro s mem kind
    have h := (each s mem).2
    rw [ite_eq_right (by simp [kind]),ite_eq_right (by simp [kind]),ite_eq_right (by simp [kind]),ite_eq_right (by simp [kind]),
      ite_eq_left (by simpa using kind)] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨text h.1,evenNeeds_ok h.2⟩

/-- What LLD checks beyond that. -/
structure Strict (b : ByteArray) (f : FileInfo) : Prop where
  symbols : ∀ s ∈ f.sections.toList, s.kind = 11 → s.info ≠ 0 ∧ ∀ i < f.symbols.size, s.info ≤ i → f.symbols[i]!.binding ≠ 0
  index : ∀ s ∈ f.sections.toList, s.kind = 0x6fffffff → (∃ t, f.sections[s.link]? = some t ∧ t.kind = 11) ∧
    ∀ i < f.symbols.size, f.symbols[i]!.binding ≠ 0 → f.symbols[i]!.sect ≠ 0 → ¬ (f.symbols[i]!.other % 4 = 1 ∨ f.symbols[i]!.other % 4 = 2) →
      number b (s.start+2*i) 2 % 0x8000 ≠ 0
  needed : ∀ s ∈ f.sections.toList, s.kind = 0x6ffffffe → wholeNeeds b (s.start+s.size) ((f.sections[s.link]?).elim 0 (·.size)) s.info s.start = true

theorem strict_ok {b : ByteArray} {f : FileInfo} (info : (Machine.format .x86).readInfo 3 62 b 11 = .ok f) (ok : strict b = true) : Strict b f := by
  unfold strict at ok
  rw [info] at ok
  dsimp only at ok
  have each (s : Section) (mem : s ∈ f.sections.toList) := List.all_eq_true.mp ok s mem
  refine ⟨fun s mem kind => ?_,fun s mem kind => ?_,fun s mem kind => ?_⟩
  · have h := each s mem
    rw [ite_eq_left (by simpa using kind),Bool.and_eq_true] at h
    refine ⟨by simpa using h.1,fun i inside low => ?_⟩
    have := List.all_eq_true.mp h.2 i (List.mem_range.mpr inside)
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at this
    exact this.resolve_left (by omega)
  · have h := each s mem
    rw [ite_eq_right (by simp [kind]),ite_eq_left (by simpa using kind),Bool.and_eq_true] at h
    refine ⟨?_,fun i inside own there open_ => ?_⟩
    · cases at_ : f.sections[s.link]? with
      | none => rw [at_] at h; cases h.1
      | some t => rw [at_,Option.any_some] at h; exact ⟨t,rfl,by simpa using h.1⟩
    · have := List.all_eq_true.mp h.2 i (List.mem_range.mpr inside)
      simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at this
      rcases this with (((h | h) | h) | h) | h
      · exact absurd h own
      · exact absurd h there
      · exact absurd (.inl h) open_
      · exact absurd (.inr h) open_
      · exact h
  · have h := each s mem
    rwa [ite_eq_right (by simp [kind]),ite_eq_right (by simp [kind]),ite_eq_left (by simpa using kind)] at h

#print axioms tidy_ok
#print axioms strict_ok
end bald_dynamic
