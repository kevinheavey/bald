import LinkReferenceDynamicActions

/-! An accepted action graph terminates at every call-site root.
The proof follows the encoded displacement relative to the second
byte of the pair, even when an edge skips other records. -/
namespace LinkReference.Dynamic.Exceptions
open LinkObjects Relr.Elf

variable {b : ByteArray} {a : Actions} {start last : Nat} {roots : List Nat}

theorem valid (ok : actions b start last roots = .ok a) : a.Valid b start last roots := by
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
inductive Walk (b : ByteArray) (start last types : Nat) : Nat → List Nat → Prop
  | stop {p : Nat} (lo : start ≤ p) (hi : p+2+4*types ≤ last)
      (filter : bytes b p ≤ types) (done : bytes b (p+1) = 0) :
      Walk b start last types p [bytes b p]
  | step {p q : Nat} {rest : List Nat} (hi : p+2+4*types ≤ last)
      (filter : bytes b p ≤ types) (negative : 64 ≤ bytes b (p+1))
      (one : bytes b (p+1) < 128) (relative : q + 128 = p+1+bytes b (p+1))
      (back : q+2 ≤ p) (next : Walk b start last types q rest) :
      Walk b start last types p (bytes b p :: rest)

theorem walk (h : a.Valid b start last roots) {i : Nat} (lt : i < a.count) :
    ∃ fs, fs.length ≤ i+1 ∧ Walk b start last a.types (start+2*i) fs := by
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
      ∃ fs, fs.length ≤ a.count ∧ Walk b start last a.types (start+root-1) fs := by
  have h := valid ok
  obtain ⟨odd,lt⟩ := h.2.2.2.2.1 root use
  obtain ⟨fs,len,walked⟩ := walk h (i := root/2) (by omega)
  rw [show start+root-1 = start+2*(root/2) by omega]
  exact ⟨h.1,h.2.1,fs,by omega,walked⟩

end LinkReference.Dynamic.Libc
