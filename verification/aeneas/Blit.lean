/-! Bytes written over a file. -/
namespace bald_elf_replace_elf.copies

/-- `bytes` over the image from `at_` on. -/
def blit {α} (image : List α) (at_ : Nat) (bytes : List α) : List α :=
  image.take at_ ++ bytes ++ image.drop (at_ + bytes.length)

theorem blit_length {α} {image : List α} {k : Nat} {bytes : List α} (fit : k + bytes.length ≤ image.length) :
    (blit image k bytes).length = image.length := by simp [blit]; omega

theorem blit_get {α} {image : List α} {k : Nat} {bytes : List α} (fit : k + bytes.length ≤ image.length) (i : Nat) :
    (blit image k bytes)[i]? = if k ≤ i ∧ i < k + bytes.length then bytes[i - k]? else image[i]? := by
  have t : (image.take k).length = k := by simp; omega
  unfold blit
  by_cases a : i < k
  · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt a,ite_eq_right (by omega)]
  · by_cases b : i < k + bytes.length
    · rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by omega),t,ite_eq_left (by omega)]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop,ite_eq_right (by omega)]
      congr 1; simp; omega

end bald_elf_replace_elf.copies
