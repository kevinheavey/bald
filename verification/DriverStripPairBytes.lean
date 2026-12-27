import RelrElf

/-! Random access to the rebuilt file without reducing the unchanged
loadable region to a large array during every read. -/
namespace LinkReference.Equivalence.DriverStripPair
open Relr.Elf

def rebuilt (head b : ByteArray) (start cut : Nat) (tail : ByteArray) :=
  head ++ (b.extract start cut ++ tail)

private theorem atByte (b : ByteArray) (i : Nat) :
    bytes b i = (b.data[i]?.getD 0).toNat := by
  unfold bytes
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem (show i < b.data.size from h)]; rfl
  · rename_i h
    rw [Array.getElem?_eq_none (show b.data.size ≤ i from Nat.le_of_not_lt h)]; rfl

private theorem appended (a b : ByteArray) (i : Nat) :
    bytes (a ++ b) i = if i < a.size then bytes a i else bytes b (i-a.size) := by
  simp only [atByte,ByteArray.data_append,Array.getElem?_append,ByteArray.size]
  split <;> rfl

variable (h b : ByteArray) (s c : Nat) (t : ByteArray)

theorem rebuilt_size : (rebuilt h b s c t).size = h.size + (min c b.size - s + t.size) := by
  simp only [rebuilt,ByteArray.data_append,Array.size_append,ByteArray.size,ByteArray.data_extract,Array.size_extract]

theorem rebuilt_bytes (i : Nat) :
    bytes (rebuilt h b s c t) i =
      if i < h.size then bytes h i else
      if i-h.size < min c b.size - s then bytes b (s + (i-h.size))
      else bytes t (i-h.size - (min c b.size - s)) := by
  have size : (b.extract s c).size = min c b.size - s := by
    simp only [ByteArray.size,ByteArray.data_extract,Array.size_extract]
  rw [rebuilt,appended,appended,size]
  split
  · rfl
  split
  · rename_i inside
    rw [atByte,ByteArray.data_extract,Array.getElem?_extract,ByteArray.size_data,ite_eq_left inside,← atByte]
  · rfl

theorem rebuilt_extract (i j : Nat) :
    (rebuilt h b s c t).extract i j =
      ⟨((List.range (min j (rebuilt h b s c t).size - i)).map fun k =>
        UInt8.ofNat (bytes (rebuilt h b s c t) (i+k))).toArray⟩ := by
  generalize rebuilt h b s c t = a
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro k
  rw [ByteArray.data_extract,Array.getElem?_extract,show a.data.size = a.size from rfl]
  by_cases lt : k < min j a.size - i
  · rw [ite_eq_left lt]
    simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_range lt,Option.map_some]
    have bound : i+k < a.size := by omega
    rw [Array.getElem?_eq_getElem (show i+k < a.data.size from bound)]
    simp [bytes,bound,ByteArray.get]
  · rw [ite_eq_right lt]; simp [Nat.not_lt.mp lt]

end LinkReference.Equivalence.DriverStripPair
