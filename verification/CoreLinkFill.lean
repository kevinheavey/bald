import CoreLinkPatch
import RelrNumber

/-! What contents hold after a linker copied them and then wrote one number after another over them. The formats share this. -/
namespace CoreLink.Patch
open Relr

/-! ## One field after another -/

/-- Two places, each with its number of bytes, share none. -/
def Clear (p q : Nat × Nat) : Prop := p.1+p.2 ≤ q.1 ∨ q.1+q.2 ≤ p.1

/-- `c` is `b` with the number `v` in the `n` bytes from `p`. -/
structure Put (b c : ByteArray) (p n v : Nat) : Prop where
  room : p+n ≤ b.size
  size : c.size = b.size
  value : Elf.number c p n = v
  others : ∀ i, i < p ∨ p+n ≤ i → c.data[i]? = b.data[i]?

variable {ι : Type}

/-- `d` is `b` after a number for each item that has a place, in this order. `place` is where, and how many bytes. `gives` says which number may
replace the one that was there. If one relocation writes several places, make an item for each. -/
inductive Filled (place : ι → Option (Nat × Nat)) (gives : ι → Nat → Nat → Prop) : List ι → ByteArray → ByteArray → Prop
  | done {b} : Filled place gives [] b b
  | skip {q qs b d} (none_ : place q = none) (rest : Filled place gives qs b d) : Filled place gives (q :: qs) b d
  | field {q qs b c d p n v} (some_ : place q = some (p,n)) (put : Put b c p n v) (right : gives q (Elf.number b p n) v)
      (rest : Filled place gives qs c d) : Filled place gives (q :: qs) b d

private theorem bytes_same {b c : ByteArray} {i : Nat} (h : c.data[i]? = b.data[i]?) : Elf.bytes c i = Elf.bytes b i := by
  have e : ∀ d : ByteArray, Elf.bytes d i = (d.data[i]?.map UInt8.toNat).getD 0 := by
    intro d
    unfold Elf.bytes
    split
    · rename_i lt
      rw [Array.getElem?_eq_getElem (show i < d.data.size from lt)]
      rfl
    · rename_i ge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt ge)]
      rfl
  rw [e,e,h]

/-- A number only depends on its own bytes. -/
theorem number_same {b c : ByteArray} : ∀ {n p : Nat}, (∀ i, p ≤ i → i < p+n → c.data[i]? = b.data[i]?) → Elf.number c p n = Elf.number b p n := by
  intro n p h
  unfold Elf.number
  congr 1
  unfold Store.read
  exact List.map_congr_left fun i mem => bytes_same (h (p+i) (by omega) (by have := List.mem_range.mp mem; omega))

section
variable {place : ι → Option (Nat × Nat)} {gives : ι → Nat → Nat → Prop}

theorem Filled.size {qs : List ι} {b d : ByteArray} (h : Filled place gives qs b d) : d.size = b.size := by
  induction h with
  | done => rfl
  | skip _ _ ih => exact ih
  | field _ put _ _ ih => exact ih.trans put.size

/-- Bytes that no field covers stay. -/
theorem Filled.others {qs : List ι} {b d : ByteArray} (h : Filled place gives qs b d) {i : Nat}
    (out : ∀ t ∈ qs.filterMap place, i < t.1 ∨ t.1+t.2 ≤ i) : d.data[i]? = b.data[i]? := by
  induction h with
  | done => rfl
  | skip none_ _ ih => exact ih fun t mem => out t (by simp only [List.filterMap_cons,none_]; exact mem)
  | field some_ put _ _ ih =>
    rw [List.filterMap_cons,some_] at out
    exact (ih fun t mem => out t (.tail _ mem)).trans (put.others i (out _ (.head _)))

/-- If no two fields share a byte, each holds what it should for the number that was there at first. -/
theorem Filled.each {qs : List ι} {b d : ByteArray} (h : Filled place gives qs b d) (apart : (qs.filterMap place).Pairwise Clear) :
    ∀ q ∈ qs, ∀ p n, place q = some (p,n) → p+n ≤ b.size ∧ gives q (Elf.number b p n) (Elf.number d p n) := by
  induction h with
  | done => simp
  | skip none_ _ ih =>
    intro q mem p n is
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [none_] at is; cases is
    · exact ih (by simpa only [List.filterMap_cons,none_] using apart) q mem p n is
  | @field q₀ qs b c d p₀ n₀ v some_ put right rest ih =>
    rw [List.filterMap_cons,some_] at apart
    have apart := List.pairwise_cons.mp apart
    intro q mem p n is
    rcases List.mem_cons.mp mem with rfl | mem
    · cases some_.symm.trans is
      refine ⟨put.room,?_⟩
      rw [number_same fun i lo hi => rest.others fun t ht => ?_,put.value]
      · exact right
      · have := apart.1 t ht
        simp only [Clear] at this
        omega
    · obtain ⟨room,ok⟩ := ih apart.2 q mem p n is
      have far := apart.1 (p,n) (List.mem_filterMap.mpr ⟨q,mem,is⟩)
      simp only [Clear] at far
      rw [put.size] at room
      rw [number_same fun i lo hi => put.others i (by omega)] at ok
      exact ⟨room,ok⟩

theorem Filled.weaken {other : ι → Nat → Nat → Prop} {qs : List ι} {b d : ByteArray} (h : Filled place gives qs b d)
    (all : ∀ q ∈ qs, ∀ old v, gives q old v → other q old v) : Filled place other qs b d := by
  induction h with
  | done => exact .done
  | skip none_ _ ih => exact .skip none_ (ih fun q mem => all q (.tail _ mem))
  | field some_ put right _ ih => exact .field some_ put (all _ (.head _) _ _ right) (ih fun q mem => all q (.tail _ mem))

end

/-! ## Comparing contents outside of fields -/

private theorem set_get (d : ByteArray) (i j : Nat) (v : UInt8) :
    (d.set! i v).data[j]? = if i = j then d.data[j]?.map fun _ => v else d.data[j]? := by
  change (d.data.set! i v)[j]? = _
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  split
  · subst i
    split
    · rename_i h; rw [Array.getElem?_eq_getElem h]; rfl
    · rename_i h; rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl
  · rfl

private theorem wiped (is : List Nat) (d : ByteArray) (p j : Nat) : (is.foldl (fun d i => d.set! (p+i) 0) d).data[j]? =
    if ∃ i ∈ is, p+i = j then d.data[j]?.map fun _ => 0 else d.data[j]? := by
  induction is generalizing d with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons,ih,set_get]
    by_cases here : p+i = j <;> by_cases later : ∃ i ∈ is, p+i = j <;> simp_all [Function.comp_def]

private theorem wipe_get (spans : List (Nat × Nat)) (d : ByteArray) (j : Nat) : (wipe d spans).data[j]? =
    if ∃ t ∈ spans, t.1 ≤ j ∧ j < t.1+t.2 then d.data[j]?.map fun _ => 0 else d.data[j]? := by
  induction spans generalizing d with
  | nil => simp [wipe]
  | cons t rest ih =>
    unfold wipe at ih ⊢
    rw [List.foldl_cons,ih,wiped]
    have e : (∃ i ∈ List.range t.2, t.1+i = j) ↔ t.1 ≤ j ∧ j < t.1+t.2 := by
      constructor
      · rintro ⟨i,h,rfl⟩; have := List.mem_range.mp h; omega
      · intro h; exact ⟨j-t.1,List.mem_range.mpr (by omega),by omega⟩
    have cons : (∃ u ∈ t :: rest, u.1 ≤ j ∧ j < u.1+u.2) ↔ (t.1 ≤ j ∧ j < t.1+t.2) ∨ ∃ u ∈ rest, u.1 ≤ j ∧ j < u.1+u.2 := by simp
    simp only [e,cons]
    by_cases here : t.1 ≤ j ∧ j < t.1+t.2 <;> by_cases later : ∃ u ∈ rest, u.1 ≤ j ∧ j < u.1+u.2 <;>
      simp only [here,later,and_self,or_true,or_self,or_false,ite_true,ite_false,Option.map_map,Function.comp_def]

/-- Contents that agree outside of some spans are equal without these. -/
theorem wipe_same {b d : ByteArray} {spans : List (Nat × Nat)} (size : d.size = b.size)
    (same : ∀ j, (∀ t ∈ spans, j < t.1 ∨ t.1+t.2 ≤ j) → d.data[j]? = b.data[j]?) : (wipe d spans).data = (wipe b spans).data := by
  apply Array.ext_getElem?
  intro j
  rw [wipe_get,wipe_get]
  split
  · have size : d.data.size = b.data.size := size
    by_cases lt : j < b.data.size
    · rw [Array.getElem?_eq_getElem lt,Array.getElem?_eq_getElem (size ▸ lt)]; rfl
    · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
  · rename_i no
    exact same j fun t mem => by
      by_cases h : t.1 ≤ j ∧ j < t.1+t.2
      · exact absurd ⟨t,mem,h⟩ no
      · omega

end CoreLink.Patch
