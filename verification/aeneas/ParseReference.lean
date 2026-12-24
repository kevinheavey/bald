import LinkReferenceTables

/-! What a successful read by the reference says about the file, in the
form that the proof of the object parser needs. -/
namespace bald_input_parse
open Relr.Elf Relr.Elf.Objects LinkObjects

/-- The header of an x86-64 relocatable file. -/
structure Header (b : ByteArray) : Prop where
  size : 64 ≤ b.size
  elf64 : number b 4 1 = 2
  little : number b 5 1 = 1
  relocatable : number b 16 2 = 1
  machine : number b 18 2 = 62
  start : 64 ≤ number b 40 8
  count : 0 < sectionCount b
  names : sectionNames b < sectionCount b

private theorem halves (b : ByteArray) : number b 5 2 = number b 5 1 + 256 * number b 6 1 := by
  simp [number,Relr.Store.read,List.range_succ,Relr.value]

private theorem small (b : ByteArray) (p : Nat) : number b p 1 < 256 := by
  simp only [number,Relr.Store.read,List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil,Relr.value,bytes]
  split
  · have := UInt8.toNat_lt b[p+0]
    omega
  · omega

/-- The symbol table that the reference reads, and its extended indices. -/
def Chosen (b : ByteArray) (f : FileInfo) : Prop :=
  (∃ st, f.sections.toList.filter (fun s => s.kind == 2) = [st] ∧ st.index = f.table ∧
    ∃ extra, indexTable b f.sections st = .ok extra) ∨
  (f.sections.toList.all symbolIndependent ∧ f.table = 0 ∧ f.symbols = #[])

theorem header_of {b f} (ok : readInfoAs 8 1 b = .ok f) : Header b ∧ Chosen b f ∧
    ∀ s ∈ f.sections.toList, (s.index = 0 → s.kind = 0) ∧ (s.kind = 0 ∨ s.kind = 8 ∨ s.start + s.size ≤ b.size) := by
  obtain ⟨_,header,more⟩ := bind_read ok
  have hdr := checked header
  simp at hdr
  obtain ⟨_,limits,more⟩ := bind_read more
  simp only [show (8 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte] at more
  have lim := checked limits
  simp [indexedFile] at lim
  have head : Header b := by
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨size,_⟩,cls⟩,data⟩,kind⟩,machine⟩,_⟩,_⟩,_⟩ := hdr
    refine ⟨size,cls,?_,kind,machine,lim.1.1.2,lim.1.1.1.1,?_⟩
    · have := halves b
      have := small b 5
      omega
    · have := lim.2
      simp [directoryEncoding] at this
      exact this.2
  simp only [show (1 == 1) = true from rfl,↓reduceIte] at more
  obtain ⟨_,ext,more⟩ := bind_read more
  have ext := checked ext
  have inside {l : Array Section} (h : (l.toList.all fun s => if (s.index == 0) = true then s.kind == 0
      else s.kind != 0 && (s.kind == 8 || decide (s.start + s.size ≤ b.size))) = true) :
      ∀ s ∈ l.toList, (s.index = 0 → s.kind = 0) ∧ (s.kind = 0 ∨ s.kind = 8 ∨ s.start + s.size ≤ b.size) := by
    intro s mem
    have := List.all_eq_true.mp h s mem
    split at this
    · have : s.kind = 0 := by simpa using this
      exact ⟨fun _ => this,.inl this⟩
    · rename_i no
      simp at this no
      exact ⟨fun h => (no h).elim,.inr this.2⟩
  split at more
  · rename_i free
    obtain ⟨_,_,eq⟩ := bind_read more
    simp only [pure,Except.pure,Except.ok.injEq] at eq
    subst f
    exact ⟨head,.inr ⟨by simpa only [show (8 == 8) = true from rfl,show (2 == 2) = true from rfl,Bool.true_and] using free,rfl,rfl⟩,inside ext⟩
  · split at more <;> try contradiction
    rename_i st header
    split at more <;> try contradiction
    obtain ⟨_,_,more⟩ := bind_read more
    obtain ⟨syms,read,h⟩ := bind_read more
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst f
    rw [ite_eq_left (by rfl)] at read
    obtain ⟨extra,index,_⟩ := bind_read read
    exact ⟨head,.inl ⟨st,header,rfl,extra,index⟩,inside ext⟩

/-- A table of extended indices that the reference accepts. -/
theorem extra_of {b sections st t} (ok : indexTable b sections st = .ok (some t)) :
    sections.toList.filter (·.kind == 18) = [t] ∧ t.link = st.index := by
  unfold indexTable at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok <;> try contradiction
  rename_i u only_
  obtain ⟨_,check,eq⟩ := bind_read ok
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq] at eq
  subst t
  have := checked check
  simp at this
  exact ⟨only_,this.1.1.1.1.1.1.1⟩

theorem no_extra {b sections st} (ok : indexTable b sections st = .ok none) :
    sections.toList.filter (·.kind == 18) = [] := by
  unfold indexTable at ok
  dsimp only at ok
  split at ok
  · rename_i h; simpa using h
  split at ok <;> try contradiction
  obtain ⟨_,_,eq⟩ := bind_read ok
  cases eq

end bald_input_parse
