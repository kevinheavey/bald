/-! Fast ways to see that an ASCII character does not occur in a string. Most symbol names have no
version, so `splitOn "@"` has nothing to do, and no character needs to be decoded for that. -/
namespace CoreLink.Split
open String

private theorem get_mem (cs : List Char) (i p : Pos.Raw) : Pos.Raw.utf8GetAux cs i p ∈ cs ∨ Pos.Raw.utf8GetAux cs i p = default := by
  induction cs generalizing i with
  | nil => exact .inr rfl
  | cons c cs ih =>
    unfold Pos.Raw.utf8GetAux
    split
    · exact .inl List.mem_cons_self
    · exact (ih _).imp (List.mem_cons_of_mem _) id

private def width (cs : List Char) : Nat := (cs.map Char.utf8Size).sum

private theorem size_width (s : String) : s.utf8ByteSize = width s.toList := by
  rw [← String.size_toByteArray]
  conv => lhs; rw [← String.ofList_toList (s := s)]
  rw [String.toByteArray_ofList]
  generalize s.toList = cs
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.utf8Encode_cons,ByteArray.size_append,ih,List.utf8Encode_singleton]; simp [width]

private theorem taken (cs : List Char) (i e : Pos.Raw) (far : i.byteIdx+width cs ≤ e.byteIdx) : Pos.Raw.extract.go₂ cs i e = cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    have size := c.utf8Size_pos
    simp only [width,List.map_cons,List.sum_cons] at far
    unfold Pos.Raw.extract.go₂
    rw [ite_eq_right (by rintro rfl; omega),ih]
    simp only [Pos.Raw.byteIdx_add_char,width]
    omega

private theorem all_of_it (s : String) (e : Pos.Raw) (end_ : e.atEnd s = true) : Pos.Raw.extract s 0 e = s := by
  have far : s.utf8ByteSize ≤ e.byteIdx := by simpa [Pos.Raw.atEnd,Pos.Raw.le_iff] using end_
  rw [size_width] at far
  change (if 0 ≥ e.byteIdx then "" else String.ofList (Pos.Raw.extract.go₁ s.toList 0 0 e)) = s
  split
  · rename_i zero
    have none_ : width s.toList = 0 := by omega
    rw [← size_width] at none_
    exact (String.utf8ByteSize_eq_zero_iff.mp none_).symm
  · apply String.toList_injective
    rw [String.toList_ofList]
    cases h : s.toList with
    | nil => rfl
    | cons c cs =>
      unfold Pos.Raw.extract.go₁
      rw [ite_eq_left rfl]
      exact taken _ _ _ (by rw [h] at far; simpa using far)

private theorem aux (s sep : String) (c : Char) (is : sep = String.singleton c) (other : c ≠ default) (none_ : c ∉ s.toList) (i : Pos.Raw) :
    splitOnAux s sep 0 i 0 [] = [s] := by
  unfold splitOnAux
  split
  · rename_i h; simp [all_of_it s i h]
  · rename_i inside
    have low : i.byteIdx < s.utf8ByteSize := by simpa [Pos.Raw.atEnd,Pos.Raw.le_iff] using inside
    have first : Pos.Raw.get sep 0 = c := by subst is; simp [Pos.Raw.get,Pos.Raw.utf8GetAux]
    have differs : (Pos.Raw.get s i == Pos.Raw.get sep 0) = false := by
      rw [first,beq_eq_false_iff_ne]
      rcases get_mem s.toList 0 i with h | h
      · intro eq; exact none_ (eq ▸ h)
      · intro eq; exact other (eq ▸ h)
    rw [ite_eq_right (by simp [differs])]
    have : i.unoffsetBy 0 = i := by simp [Pos.Raw.unoffsetBy]
    rw [this]
    exact aux s sep c is other none_ _
termination_by s.utf8ByteSize-i.byteIdx
decreasing_by
  have := Pos.Raw.lt_next s i
  simp only [Pos.Raw.lt_iff] at this
  omega

private theorem next {b : ByteArray} {i : USize} (h : i < b.usize) : (i+1).toNat = i.toNat+1 := by
  have low := USize.lt_iff_toNat_lt.mp h
  have top := USize.toNat_lt_two_pow_numBits b.usize
  rw [USize.toNat_add,USize.toNat_one,Nat.mod_eq_of_lt (by omega)]

/-- Whether the byte occurs from position `i` on. -/
def within (b : ByteArray) (whole : b.usize.toNat = b.size) (x : UInt8) (i : USize) : Bool :=
  if h : i < b.usize then b.uget i (whole ▸ USize.lt_iff_toNat_lt.mp h) == x || within b whole x (i+1) else false
termination_by b.usize.toNat-i.toNat
decreasing_by
  have low := USize.lt_iff_toNat_lt.mp h
  rw [next h]
  omega

private theorem within_not {b : ByteArray} {x : UInt8} (whole : b.usize.toNat = b.size) (i : USize) (no : within b whole x i = false) :
    ∀ (j : Nat) (lt : j < b.size), i.toNat ≤ j → b[j] ≠ x := by
  intro j lt le
  unfold within at no
  have here : i < b.usize := USize.lt_iff_toNat_lt.mpr (by omega)
  rw [dite_eq_left here,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at no
  by_cases eq : i.toNat = j
  · subst eq; exact no.1
  · exact within_not whole (i+1) no.2 j lt (by rw [next here]; omega)
termination_by b.size-i.toNat
decreasing_by
  rw [next here]
  omega

/-- Whether an ASCII character certainly does not occur. -/
def lacks (s : String) (c : Char) : Bool :=
  let b := s.toByteArray
  c.toNat < 128 && if whole : b.usize.toNat = b.size then !within b whole c.toNat.toUInt8 0 else false

private theorem encoded {c : Char} {cs : List Char} (mem : c ∈ cs) (small : c.toNat < 128) :
    ∃ i, ∃ lt : i < cs.utf8Encode.size, cs.utf8Encode[i] = c.toNat.toUInt8 := by
  suffices h : c.toNat.toUInt8 ∈ cs.utf8Encode.data by
    obtain ⟨i,lt,eq⟩ := Array.getElem_of_mem h
    exact ⟨i,lt,eq⟩
  induction cs with
  | nil => cases mem
  | cons d cs ih =>
    rw [List.utf8Encode_cons]
    simp only [ByteArray.data_append,Array.mem_append]
    rcases List.mem_cons.mp mem with rfl | mem
    · left
      rw [List.utf8Encode_singleton,show String.utf8EncodeChar c = [c.toNat.toUInt8] from
        ite_eq_left (Nat.le_of_lt_succ small)]
      simp
    · exact .inr (ih mem)

private theorem absent {s : String} {c : Char} (h : lacks s c = true) : c ∉ s.toList := by
  simp only [lacks,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨small,h⟩ := h
  split at h
  case isFalse => cases h
  rename_i whole
  simp only [Bool.not_eq_true'] at h
  intro mem
  obtain ⟨i,lt,eq⟩ := encoded mem small
  have same : s.toList.utf8Encode = s.toByteArray := by rw [← String.toByteArray_ofList,String.ofList_toList]
  exact within_not whole 0 h i (by rw [← same]; exact lt) (by simp) (by simp only [← same]; exact eq)

/-- Whether the character occurs. -/
def has (s : String) (c : Char) : Bool := s.contains c

def hasFast (s : String) (c : Char) : Bool :=
  if lacks s c then false else s.contains c

@[csimp] theorem has_fast : has = hasFast := by
  funext s c
  unfold has hasFast
  split
  · rename_i h
    have := absent h
    simpa using this
  · rfl

/-- `s.splitOn sep` -/
def splitOnFast (s sep : String) : List String :=
  let c := (Pos.Raw.get sep 0)
  if sep == String.singleton c && c != default && lacks s c then [s] else s.splitOn sep

@[csimp] theorem splitOn_fast : @String.splitOn = @splitOnFast := by
  funext s sep
  unfold splitOnFast
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨⟨one,other⟩,no⟩ := h
    rw [String.splitOn,ite_eq_right]
    · exact aux s sep _ one other (absent no) 0
    · rw [one]; simp
  · rfl

end CoreLink.Split
