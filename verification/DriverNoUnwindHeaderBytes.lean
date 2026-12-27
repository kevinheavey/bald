import CoreLinkPatch
import ElfFormat

/-! Reading little-endian fields in the prefix installed by the system writer. -/
namespace DriverNoUnwindHeader
open Relr Relr.Elf

theorem joined (xs : List ByteArray) :
    (CoreLink.join xs).data.toList = xs.flatMap (·.data.toList) := by
  suffices ∀ b : ByteArray, (xs.foldl (· ++ ·) b).data.toList =
      b.data.toList ++ xs.flatMap (·.data.toList) by
    simpa [CoreLink.join] using this .empty
  induction xs with
  | nil => simp
  | cons x xs ih => intro b; simp [ih]

theorem installed {old out head : ByteArray} (put : CoreLink.Patch.put old 0 head = .ok out)
    (tail : ByteArray) :
    ∃ rest, (out ++ tail).data.toList = head.data.toList ++ rest := by
  unfold CoreLink.Patch.put at put
  split at put
  · cases put
    rw [ByteArray.copySlice_eq_append]
    have size : min head.size (head.data.size-0) = head.size := by
      show min head.size (head.size-0) = _; omega
    rw [size,Nat.zero_add,ByteArray.extract_zero_size]
    simp [ByteArray.data_extract]
  · contradiction

private theorem decoded (n v : Nat) : (digits n v).map UInt8.toNat = octets n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [digits,octets,ih]

theorem field {b : ByteArray} {p n v : Nat} (pre post : List UInt8)
    (size : pre.length = p) (eq : b.data.toList = pre ++ digits n v ++ post)
    (fit : v < 256^n) : number b p n = v := by
  subst p
  have read : Store.read (bytes b) pre.length n = (digits n v).map UInt8.toNat := by
    apply List.ext_getElem (by simp [digits_length])
    intro i hi hj
    have lt : i < (digits n v).length := by simpa using hj
    have room : pre.length+i < b.data.toList.length := by
      rw [eq,List.length_append,List.length_append]
      omega
    rw [Store.read_at,List.getElem_map,bytes,dite_eq_left (show pre.length+i < b.size by
      simpa using room)]
    change b.data.toList[pre.length+i].toNat = _
    simp [eq,List.append_assoc,List.getElem_append_right,List.getElem_append_left,lt]
  rw [number,read,decoded,octetsValue _ _ fit]

/-- The program table follows the fixed 64-byte ELF64 header. Only the
locator, stride and count matter here. -/
theorem locator {b : ByteArray} {n : Nat} (a d rest : List UInt8)
    (first : a.length = 32) (middle : d.length = 14)
    (written : b.data.toList =
      a ++ digits 8 64 ++ d ++ digits 2 56 ++ digits 2 n ++ rest)
    (fits : n < 65536) :
    number b 32 8 = 64 ∧ number b 54 2 = 56 ∧ number b 56 2 = n := by
  refine ⟨field a (d ++ digits 2 56 ++ digits 2 n ++ rest) first ?_ (by decide),
    field (a ++ digits 8 64 ++ d) (digits 2 n ++ rest) ?_ ?_ (by decide),
    field (a ++ digits 8 64 ++ d ++ digits 2 56) rest ?_ written fits⟩
  · simpa only [List.append_assoc] using written
  · simp [digits_length,first,middle]
  · simpa only [List.append_assoc] using written
  · simp [digits_length,first,middle]

/-- The four-byte tag begins every row. The rest of each row may differ. -/
theorem tag {α : Type} (kind : α → Nat) (row : α → List UInt8)
    (shape : ∀ s, ∃ tail, row s = digits 4 (kind s) ++ tail ∧ tail.length = 52)
    {b : ByteArray} (pre post : List UInt8) (xs : List α)
    (written : b.data.toList = pre ++ xs.flatMap row ++ post)
    (fit : ∀ s ∈ xs, kind s < 256^4) (i : Nat) (hi : i < xs.length) :
    number b (pre.length+i*56) 4 = kind xs[i] := by
  induction xs generalizing pre i with
  | nil => simp at hi
  | cons s xs ih =>
    obtain ⟨tail,eq,len⟩ := shape s
    rw [List.flatMap_cons] at written
    cases i with
    | zero =>
      exact field pre (tail ++ xs.flatMap row ++ post) (by simp)
        (by simpa only [eq,List.append_assoc,List.getElem_cons_zero] using written)
        (fit s List.mem_cons_self)
    | succ i =>
      have next := ih (pre ++ row s) (by simpa only [List.append_assoc] using written)
        (fun t m => fit t (List.mem_cons_of_mem _ m)) i (Nat.lt_of_succ_lt_succ hi)
      rw [List.length_append,eq,List.length_append,digits_length,len] at next
      rw [List.getElem_cons_succ,show pre.length+(i+1)*56 = pre.length+(4+52)+i*56 by omega]
      exact next

end DriverNoUnwindHeader
