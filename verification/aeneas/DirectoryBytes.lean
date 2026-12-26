import SystemLinkVersionBytes

/-! The claim's reader of the dynamic section finds the entries up to DT_NULL, if no tag is there twice but those that may be. -/
open Relr
open SystemLink (View)
open SystemLink.VersionBytes (Has octets_length)
namespace DirectoryBytes

/-- One entry in the file. -/
def bytes (p : Nat × Nat) : List Nat := octets 8 p.1 ++ octets 8 p.2

theorem bytes_length (p : Nat × Nat) : (bytes p).length = 16 := by simp [bytes,octets_length]

theorem entry_at : ∀ {l : List (Nat × Nat)} {i : Nat} {p : Nat × Nat}, l[i]? = some p → ∃ pre post, l.flatMap bytes = pre ++ bytes p ++ post ∧ pre.length = 16*i
  | [], _, _, h => by simp at h
  | x :: l, 0, p, h => by
    obtain rfl : x = p := by simpa using h
    exact ⟨[],l.flatMap bytes,by simp,rfl⟩
  | x :: l, i+1, p, h => by
    obtain ⟨pre,post,is,long⟩ := entry_at (l := l) (i := i) (p := p) (by simpa using h)
    exact ⟨bytes x ++ pre,post,by simp [is],by simp [bytes_length,long]; omega⟩

theorem no_dups : ∀ {l : List Nat}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨no,rest⟩ := List.nodup_cons.1 h
    rw [List.eraseDups_cons,List.filter_eq_self.2 (fun y mem => by simpa using fun same : y = x => no (same ▸ mem)),no_dups rest]

/-- The reader's list ends before the first empty entry. -/
theorem directory_read {b : ByteArray} {s : Mapping.Segment} {tags : List (Nat × Nat)} {k : Nat} (size : s.filesz = 16*(tags.length+1+k))
    (has : Has b s.offset ((tags ++ (0,0) :: List.replicate k (0,0)).flatMap bytes)) (small : ∀ p ∈ tags, p.1 < 2^64 ∧ p.2 < 2^64) (some_ : ∀ p ∈ tags, p.1 ≠ 0)
    (once : ((tags.filter fun t => t.1 != 1 && t.1 != 0x7ffffffd).map (·.1)).Nodup) : View.directory .x86 b s = .ok tags := by
  generalize whole : tags ++ (0,0) :: List.replicate k (0,0) = all at has
  have long : all.length = tags.length+1+k := by rw [← whole]; simp; omega
  have small' : ∀ p ∈ all, p.1 < 256^8 ∧ p.2 < 256^8 := by
    rw [← whole]
    intro p mem
    rcases List.mem_append.1 mem with m | m
    · exact small p m
    · rcases List.mem_cons.1 m with rfl | m
      · decide
      · rw [List.eq_of_mem_replicate m]; decide
  have read : ((List.range (s.filesz/(2*8))).map fun i => (Elf.number b (s.offset+2*8*i) 8,Elf.number b (s.offset+2*8*i+8) 8)) = all := by
    rw [size,show 16*(tags.length+1+k)/(2*8) = all.length by omega]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have at_ := List.getElem?_eq_getElem h2
    generalize all[i] = p at at_ ⊢
    obtain ⟨pre,post,is,pre_⟩ := entry_at at_
    have here := has
    rw [is] at here
    have part := here.part
    rw [pre_] at part
    obtain ⟨one,two⟩ := small' p (List.mem_of_getElem? at_)
    have first : Has b (s.offset+16*i) (octets 8 p.1) := SystemLink.VersionBytes.Has.part (x := []) (z := octets 8 p.2) (by simpa [bytes] using part)
    have second := SystemLink.VersionBytes.Has.part (x := octets 8 p.1) (z := []) (y := octets 8 p.2) (by simpa [bytes] using part)
    rw [octets_length] at second
    simp only [List.getElem_map,List.getElem_range]
    rw [show 2*8*i = 16*i by omega,first.value one,second.value two]
  have cut : all.takeWhile (·.1 != 0) = tags := by
    rw [← whole,List.takeWhile_append_of_pos (fun p m => by simpa using some_ p m)]
    simp
  unfold View.directory
  have read : ((List.range (s.filesz/(2*SystemLink.Machine.x86.word))).map fun i => (SystemLink.Machine.x86.read b (s.offset+2*SystemLink.Machine.x86.word*i) SystemLink.Machine.x86.word,
      SystemLink.Machine.x86.read b (s.offset+2*SystemLink.Machine.x86.word*i+SystemLink.Machine.x86.word) SystemLink.Machine.x86.word)) = all := read
  simp only [read,cut,no_dups once,long,show tags.length < tags.length+1+k by omega,decide_true,beq_self_eq_true]
  rfl

#print axioms directory_read

end DirectoryBytes
