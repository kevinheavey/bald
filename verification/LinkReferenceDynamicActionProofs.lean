import LinkReferenceDynamicActions

/-! An accepted action graph terminates at every call-site root.
The proof follows the encoded displacement relative to the second
byte of the pair, even when an edge skips other records. -/
namespace LinkReference.Dynamic.Exceptions
open LinkObjects Relr.Elf

variable {b : ByteArray} {a : Actions} {start last : Nat} {roots : List Nat}

theorem valid {rust : Bool} (ok : actions b start last roots rust = .ok a) :
    a.Valid rust b start last roots := by
  unfold actions at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,accept,ok⟩ := bind_read ok
  cases ok
  exact of_decide_eq_true (checked accept)

/-- At an action address the first byte is the filter and the
second is either zero or a one-byte negative SLEB. All records are
below the type entries. A zero filter is a cleanup. -/
inductive Walk (b : ByteArray) (start last : Nat) (a : Actions) : Nat → List Nat → Prop
  | stop {p : Nat} (lo : start ≤ p) (hi : p+2+4*a.types ≤ last)
      (filter : a.filterOK (bytes b p)) (done : bytes b (p+1) = 0) :
      Walk b start last a p [bytes b p]
  | step {p q : Nat} {rest : List Nat} (hi : p+2+4*a.types ≤ last)
      (filter : a.filterOK (bytes b p)) (negative : 64 ≤ bytes b (p+1))
      (one : bytes b (p+1) < 128) (relative : q + 128 = p+1+bytes b (p+1))
      (back : q+2 ≤ p) (next : Walk b start last a q rest) :
      Walk b start last a p (bytes b p :: rest)

theorem walk {rust : Bool} (h : a.Valid rust b start last roots) {i : Nat} (lt : i < a.count) :
    ∃ fs, fs.length ≤ i+1 ∧ Walk b start last a (start+2*i) fs := by
  obtain ⟨_,_,span,_,_,rows,_⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨filter,edge⟩ := rows i (List.mem_range.mpr lt)
    rcases edge with stop | back
    · exact ⟨_,by simp,.stop (by omega) (by omega) filter stop⟩
    obtain ⟨neg,small,odd,reach⟩ := back
    let j := i-(127-linkAt b start i)/2
    have prior : j < i := by unfold j; omega
    obtain ⟨fs,len,next⟩ := ih j prior (by omega)
    refine ⟨_,?_,.step (by omega) filter neg (by unfold linkAt at small; omega)
      ?_ (by omega) next⟩
    · simp; omega
    · change start+2*j+128 = start+2*i+1+linkAt b start i
      unfold j
      omega

theorem Walk.validFilters {p : Nat} {fs : List Nat} (h : Walk b start last a p fs) :
    ∀ f ∈ fs, a.filterOK f := by
  induction h with
  | stop _ _ filter _ => simpa
  | step _ filter _ _ _ _ _ ih =>
    intro f mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact filter
    · exact ih _ tail

theorem terminal {k i : Nat} (done : a.terminal b start k)
    (mem : i < a.count) (filter : filterAt b start i = k) : linkAt b start i = 0 := by
  have row := List.all_eq_true.mp done i (List.mem_range.mpr mem)
  simpa [filter] using row

end LinkReference.Dynamic.Exceptions

namespace LinkReference.Dynamic.Libc
open Exceptions

/-- Every nonzero action offset from the call-site table gives a
finite sequence of cleanup and catch filters inside this LSDA. -/
theorem filters {b : ByteArray} {start last root : Nat} {roots : List Nat} {a : Actions}
    (ok : actions b start last roots = .ok a) (use : root ∈ roots) :
    0 < a.types ∧ a.types < 64 ∧
      ∃ fs, fs.length ≤ a.count ∧ Walk b start last a (start+root-1) fs ∧
        ∀ f ∈ fs, f ≤ a.types := by
  obtain ⟨nonempty,small,_,_,entries,_,_,_,negative,_⟩ := valid ok
  obtain ⟨odd,lt⟩ := entries root use
  obtain ⟨fs,len,walked⟩ := walk (valid ok) (i := root/2) (by omega)
  rw [show start+root-1 = start+2*(root/2) by omega]
  have pos : a.negative ≠ true := fun neg => Bool.false_ne_true (negative neg).1
  refine ⟨nonempty.resolve_right pos,small,fs,by omega,walked,?_⟩
  exact fun f mem => (walked.validFilters f mem).resolve_right (fun h => pos h.1)

/-- Even without a call-site root every emitted C++ type field
has an action using it. Starting at that record still gives a finite
chain of in-bounds filters. -/
theorem dormant {b : ByteArray} {start last k : Nat} {a : Actions}
    (ok : actions b start last [] = .ok a) (field : k ∈ List.range' 1 a.types) :
    ∃ i < a.count, filterAt b start i = k ∧
      ∃ fs, fs.length ≤ a.count ∧ Walk b start last a (start+2*i) fs ∧
        ∀ f ∈ fs, f ≤ a.types := by
  obtain ⟨_,_,_,_,_,_,uses,_,negative,_⟩ := valid ok
  obtain ⟨i,mem,filter⟩ := uses k field
  have bound := List.mem_range.mp mem
  obtain ⟨fs,len,chain⟩ := walk (valid ok) bound
  have pos : a.negative ≠ true := fun neg => Bool.false_ne_true (negative neg).1
  exact ⟨i,bound,filter,fs,by omega,chain,fun f live =>
    (chain.validFilters f live).resolve_right (fun h => pos h.1)⟩

/-- LLVM action roots can enter at a catch, a cleanup, or a
negative filter. Filter -1 refers to the empty specification stored
immediately after the type array. No other negative filter is accepted. -/
theorem rustFilters {b : ByteArray} {start last root : Nat} {roots : List Nat} {a : Actions}
    (ok : actions b start last roots true = .ok a) (use : root ∈ roots) :
    a.types ≤ 1 ∧ ∃ fs, fs.length ≤ a.count ∧ Walk b start last a (start+root-1) fs ∧
      ∀ f ∈ fs, f = 0 ∨ (f = 1 ∧ a.types = 1) ∨
        (f = 127 ∧ last < b.size ∧ Relr.Elf.bytes b last = 0) := by
  have h := valid ok
  obtain ⟨_,_,_,_,entries,_,_,_,negative,limit⟩ := h
  obtain ⟨odd,lt⟩ := entries root use
  obtain ⟨fs,len,walked⟩ := walk (valid ok) (i := root/2) (by omega)
  have small := limit rfl
  rw [show start+root-1 = start+2*(root/2) by omega]
  refine ⟨small,fs,by omega,walked,?_⟩
  intro f live
  rcases walked.validFilters f live with bound | ⟨neg,n⟩
  · omega
  · exact .inr (.inr ⟨n,(negative neg).2⟩)

end LinkReference.Dynamic.Libc
