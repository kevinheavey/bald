import SystemLinkCompare

/-! What it means that a function has moved. A call to its old address runs one or two
instructions, which change nothing, and continues in the compared function. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf

/-- Running from one address continues at another, by way of instructions that
change neither registers nor memory. -/
inductive Goes (memory : Nat → Nat) : Nat → Nat → Prop where
  | stay (a) : Goes memory a a
  | land {a c} : (∀ i ∈ List.range 4, memory (a+i) = [0xf3,0x0f,0x1e,0xfa].getD i 0) →
      Goes memory (a+4) c → Goes memory a c
  | jump {a c} : memory a = 0xe9 →
      Goes memory (jumpTarget a (value (Store.read memory (a+1) 4))) c → Goes memory a c
  /-- A jump through a word, as in a PLT entry. The displacement counts from the end of
  the instruction. -/
  | through {a c} : memory a = 0xff → memory (a+1) = 0x25 →
      Goes memory (value (Store.read memory (jumpTarget (a+1) (value (Store.read memory (a+2) 4))) 8)) c → Goes memory a c

/-- The loader does not write to these bytes, so they are the ones of the file. -/
theorem Relay.loaded {v : View} {b : ByteArray} (r : Relay v b (writes v b)) {bias : Nat} {memory : Nat → Nat}
    (loads : Loads v b bias memory) {q : Nat} (inside : q < r.size) :
    memory (bias+r.start+q) = bytes b (r.position+q) := by
  apply loads r.start _ r.position q r.mapped inside
  intro w hw
  have apart := r.fixed.2.2 w hw
  simp only [Relay.size] at inside
  omega

/-- The displacement counts from the end of the jump, wherever the file is loaded. -/
theorem jumpTarget_bias (bias a d : Nat) : jumpTarget (bias+a) d = (bias+jumpTarget a d) % 2^64 := by
  unfold jumpTarget
  split <;> omega

/-- A call to the old address reaches the new one. -/
theorem Relay.goes {v : View} {b : ByteArray} (r : Relay v b (writes v b)) {bias : Nat} {memory : Nat → Nat}
    (loads : Loads v b bias memory) : Goes memory (bias+r.start) ((bias+r.body) % 2^64) := by
  have at_ := fun {q : Nat} (h : q < r.size) => r.loaded loads h
  have code := r.code
  have leads := r.leads
  have jump : ∀ n, n = (landing r.guarded).length →
      Goes memory (bias+r.start+n) ((bias+r.body) % 2^64) := by
    intro n hn
    subst hn
    refine .jump ?_ ?_
    · rw [at_ (by simp [Relay.size])]
      have := code (landing r.guarded).length (by simp)
      simpa using this
    · have same : Store.read memory (bias+r.start+(landing r.guarded).length+1) 4 =
          Store.read (bytes b) (r.position+(landing r.guarded).length+1) 4 := by
        simp only [Store.read]
        apply List.map_congr_left
        intro i hi
        have hi := List.mem_range.mp hi
        have := at_ (q := (landing r.guarded).length+1+i) (by simp only [Relay.size]; omega)
        simpa only [Nat.add_assoc] using this
      rw [same,Nat.add_assoc bias,jumpTarget_bias]
      rw [leads]
      exact .stay _
  cases g : r.guarded with
  | false => simpa [landing,g] using jump 0 (by simp [landing,g])
  | true =>
    refine .land ?_ (jump 4 (by simp [landing,g]))
    intro i hi
    have hi := List.mem_range.mp hi
    rw [at_ (by simp [Relay.size,landing,g]; omega)]
    have := code i (by simp [landing,g]; omega)
    rw [this]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp [landing,g]

/-- A function that has moved is one of the compared sections, and a call to
its old address reaches it. `loaded_byte` says which instructions are there. -/
theorem moved_function {x : Image} {b : ByteArray} {f : Option Folding} (a : Agreement x b f) {n : Nat × Nat} {m : Moved x a.view b}
    (moved : (n,m) ∈ a.report.moved.toList) {bias : Nat} {memory : Nat → Nat} (loads : Loads a.view b bias memory) :
    ∃ s ∈ a.report.contents, s.atom = m.atom ∧
      Goes memory (bias+m.relay.start) ((bias+s.base+m.off) % 2^64) := by
  have landed := a.landed _ moved
  simp only [Moved.lands,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at landed
  obtain ⟨s,hs,atom,at_⟩ := landed
  refine ⟨s,Array.mem_of_getElem? hs,atom,?_⟩
  rw [Nat.add_assoc,at_]
  exact m.relay.goes loads

/-- Everything that needs the address of a function gets the same one: pointers,
instructions and the symbol table for other modules. -/
theorem one_address {x : Image} {b : ByteArray} {f : Option Folding} (a : Agreement x b f) {s t : (Nat × Nat) × Nat}
    (hs : s ∈ a.report.taken) (ht : t ∈ a.report.taken) (same : s.1 = t.1) : s.2 = t.2 := by
  rw [← a.single s (Array.mem_toList_iff.mpr hs),← a.single t (Array.mem_toList_iff.mpr ht),same]

end SystemLink.Compare
