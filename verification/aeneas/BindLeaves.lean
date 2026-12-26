import BindDefinition
import BindLeavesRows

/-! Build the extra mask from the header test in resolve_symbol. Direct files keep their
section numbers and input order. Group masks are handled separately. -/
namespace bald_resolve_walk
open Aeneas Aeneas.Std Result
open bald_input_types (ObjectFile)
open LinkObjects (decodeWith excluded)
open BindLeaves (Direct Ordinary omitted membership)
open Relr.Elf.Objects (FileInfo readInfoAs)
variable {σ : Type} [Foreign σ] {inputs : Inputs (σ := σ)} {on : Contents}

def exclusions (inputs : Inputs (σ := σ)) (on : Contents) : List (List Bool) :=
  inputs.files.val.indexed.map fun (a,v) =>
    v.sections.val.map fun h => on.leaves a && h.sh_flags.val.testBit 31

theorem file_bits {a : Nat} {v : ObjectFile (σ := σ)} (file : inputs.files.val[a]? = some v) :
    (exclusions inputs on)[a]? = some (v.sections.val.map fun h => on.leaves a && h.sh_flags.val.testBit 31) := by
  simp [exclusions,List.indexed,List.getElem?_indexedFrom,file]

private theorem header_bit (n : Nat) : (n &&& 2^31 != 0) = n.testBit 31 := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,Ne,Nat.eq_iff_testBit_eq (n := n &&& 2^31) (m := 0),Nat.testBit_and,
    Nat.testBit_two_pow,Nat.zero_testBit]
  constructor
  · intro h
    apply Classical.byContradiction; intro t
    apply h
    intro i
    by_cases e : 31 = i
    · subst i; simpa using t
    · simp [e]
  · intro t h
    have := h 31
    simp [t] at this

/-- Only a one-way condition on the per-file fast path is needed. A positive
summary is harmless when a section has no exclusion flag. -/
structure DirectHeaders (inputs : Inputs (σ := σ)) (on : Contents) (reg : List ByteArray) : Prop where
  file : ∀ (a : Nat) b f, reg[a]? = some b → readInfoAs 8 1 b = .ok f →
    ∃ v, inputs.files.val[a]? = some v ∧
      (∀ (k : Nat) s, f.sections[k]? = some s → ∃ h, v.sections.val[k]? = some h ∧ h.sh_flags.val = s.flags ∧
        (s.flags &&& 2 ≠ 0 → h.sh_flags.val.testBit 31 = true → on.leaves a = true)) ∧
      ∀ (n : Nat) x, f.symbols[n]? = some x → x.sect ≠ 0 → x.sect < 2^32 →
        ∃ s, f.sections[x.sect]? = some s ∧ Ordinary s

variable {reg : List ByteArray} {opt : LinkObjects.LinkOptions} {mode : LinkObjects.ReadMode}
  {i : LinkResolve.Input} {ps : List LinkObjects.Part} {xs : List LinkObjects.Absolute}

theorem DirectHeaders.bits (headers : DirectHeaders inputs on reg) : Direct (exclusions inputs on) reg := by
  constructor
  intro a b f at_ read n x row nz low
  obtain ⟨v,file,flags,homes⟩ := headers.file a b f at_ read
  obtain ⟨s,sec,ordinary⟩ := homes n x row nz low
  obtain ⟨h,here,same,gate⟩ := flags _ _ sec
  refine ⟨s,_,sec,ordinary,file_bits file,?_⟩
  rw [List.getElem?_map,here,Option.map_some,excluded,← same,show (0x80000000 : Nat) = 2^31 from rfl,header_bit]
  cases e : h.sh_flags.val.testBit 31 with
  | true => rw [gate ordinary.alloc e]; rfl
  | false => simp

/-- The mask premise of BindDefinition and BindJoined, computed from the walk. -/
theorem DirectHeaders.leaves (headers : DirectHeaders inputs on reg) (static : LinkReference.Targets.Static mode)
    (decoded : decodeWith reg [] opt mode = .ok (i,ps,xs)) (plain : opt.definitions = [])
    (order : BindLeaves.Owners i ps) : Leaves i ps (omitted (exclusions inputs on)) :=
  let rows := headers.bits.rows static decoded plain order
  ⟨fun d mem => (rows d mem).1,fun d mem => (rows d mem).2⟩

/-- The two mask obligations of OneObject, including the reserved indices. -/
theorem walk_mask {a : Nat} {v : ObjectFile (σ := σ)} (file : inputs.files.val[a]? = some v)
    (groups : ∀ k < 2^32, ((maskOf inputs a).any (·.val.getD k false)) =
      (LinkResolve.discarded i).contains (k + LinkIndex.stride * a))
    (real : ∀ k, 2^32 ≤ k → k < LinkIndex.stride →
      (LinkResolve.discarded i).contains (k + LinkIndex.stride * a) = false) :
    let ids := LinkResolve.discarded i ++ omitted (exclusions inputs on)
    (∀ k < 2^32, ((on.leaves a && (v.sections.val[k]?).any fun h => h.sh_flags.val.testBit 31) ||
      (maskOf inputs a).any (·.val.getD k false)) = ids.contains (k + LinkIndex.stride * a)) ∧
    ∀ k, 2^32 ≤ k → k < LinkIndex.stride → ids.contains (k + LinkIndex.stride * a) = false := by
  constructor
  · intro k low
    rw [groups k low,Bool.eq_iff_iff]
    simp only [Bool.or_eq_true,List.contains_iff_mem,List.mem_append]
    rw [← List.contains_iff_mem («as» := omitted (exclusions inputs on)),membership (by unfold LinkIndex.stride; omega)]
    rw [and_iff_right low]
    cases e : v.sections.val[k]? <;> simp [file_bits file,e,or_comm]
  · intro k high small
    rw [← Bool.not_eq_true]
    simp only [List.contains_iff_mem,List.mem_append]
    rw [← List.contains_iff_mem,real k high small,← List.contains_iff_mem,membership small]
    simp only [Nat.not_lt.mpr high,false_and,or_false,Bool.false_eq_true,not_false_eq_true]

#print axioms file_bits
#print axioms DirectHeaders.bits
#print axioms DirectHeaders.leaves
#print axioms walk_mask
end bald_resolve_walk
