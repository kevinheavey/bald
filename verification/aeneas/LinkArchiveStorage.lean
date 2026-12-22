import LinkArchiveCapture
import LinkArchivePolicy

/-! Resolve member blocks into one retained array. Offsets count
words. An address lookup sees the last nonempty block published
under the requested metadata address. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Archive.Cache
set_option maxHeartbeats 3000000

structure Block where
  address : Std.Usize
  entries : List Std.Usize

structure Region where
  address : Std.Usize
  start : Nat
  count : Nat

def directory (base : Nat) : List Block → List Region
  | [] => []
  | b :: bs =>
    let tail := directory (base + b.entries.length) bs
    if b.entries.isEmpty then tail else ⟨b.address,base,b.entries.length⟩ :: tail

def entries (bs : List Block) := bs.flatMap Block.entries

def fetch (xs : List Std.Usize) (start count : Nat) := (xs.drop start).take count

variable {d : Region} {bs : List Block} {base : Nat} {addr : Std.Usize}

theorem region (hit : d ∈ directory base bs) :
    base ≤ d.start ∧ 0 < d.count ∧ d.start + d.count ≤ base + (entries bs).length ∧
      ∃ b ∈ bs, d.address = b.address ∧ d.count = b.entries.length ∧
        fetch (entries bs) (d.start-base) d.count = b.entries := by
  induction bs generalizing base with
  | nil => simp [directory] at hit
  | cons b bs ih =>
    have split : entries (b :: bs) = b.entries ++ entries bs := by simp [entries]
    rw [directory] at hit
    by_cases tail : d ∈ directory (base + b.entries.length) bs
    · obtain ⟨atBase,nonempty,endAt,y,mem,addr,count,read⟩ := ih tail
      rw [split,List.length_append]
      refine ⟨by omega,nonempty,by omega,y,List.mem_cons_of_mem _ mem,addr,count,?_⟩
      rw [fetch,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.sub_sub]
      exact read
    · by_cases empty : b.entries = []
      · simp [empty] at hit tail
        exact False.elim (tail hit)
      · have eq : d = ⟨b.address,base,b.entries.length⟩ := by simpa [empty,tail] using hit
        subst d
        refine ⟨le_rfl,List.length_pos_of_ne_nil empty,?_,b,by simp,rfl,rfl,?_⟩
        · simp [split]
        · simp [fetch,split]

def lookup (bs : List Block) (address : Std.Usize) :=
  (directory 0 bs).reverse.find? fun d => d.address == address

theorem located (hit : lookup bs addr = some d) :
    0 < d.count ∧ d.start + d.count ≤ (entries bs).length ∧
      ∃ b ∈ bs, b.address = addr ∧ d.count = b.entries.length ∧
        fetch (entries bs) d.start d.count = b.entries := by
  have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hit)
  have accepted := List.find?_some hit
  have same : d.address = addr := eq_of_beq accepted
  obtain ⟨_,pos,last,b,inside,address,count,read⟩ := region mem
  exact ⟨pos,by simpa using last,b,inside,address.symm.trans same,count,by simpa using read⟩

theorem registered {b : Block} (mem : b ∈ bs) (nonempty : b.entries ≠ []) :
    ∃ d ∈ directory base bs, d.address = b.address := by
  induction bs generalizing base with
  | nil => contradiction
  | cons y ys ih =>
    rw [directory]
    rcases List.mem_cons.mp mem with eq | tail
    · subst y
      exact ⟨⟨b.address,base,b.entries.length⟩,by simp [nonempty],rfl⟩
    · obtain ⟨d,hit,eq⟩ := ih tail (base := base+y.entries.length)
      exact ⟨d,by split <;> simp [hit],eq⟩

theorem found {b : Block} (mem : b ∈ bs) (nonempty : b.entries ≠ []) :
    ∃ d, lookup bs b.address = some d := by
  obtain ⟨x,h,addr⟩ := registered (base := 0) mem nonempty
  cases eq : lookup bs b.address with
  | some d => exact ⟨_,rfl⟩
  | none =>
    have bad := List.find?_eq_none.mp eq x (List.mem_reverse.mpr h)
    simp [addr] at bad

end LinkReference.Archive.Cache
