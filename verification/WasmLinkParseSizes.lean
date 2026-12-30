import WasmLinkParseShares

/-! A file is at least as long as all that is in it. -/
namespace WasmLink.Parse
open CoreLink
open _root_.WasmLink.Tables

/-- `g` takes a byte or more. -/
def Takes (g : Get α) : Prop := ∀ b p v q, g b p = .ok (v, q) → p < q

theorem Takes.bind {g : Get α} {f : α → Get β} (h : Takes g) (k : ∀ v, Onward (f v)) : Takes (g >>= f) := fun b p v q r => by
  obtain ⟨x, m, one, rest⟩ := get_bind.1 r
  exact Nat.lt_of_lt_of_le (h _ _ _ _ one) (k _ _ _ _ _ rest)

theorem Takes.byte : Takes Get.byte := fun _ _ _ _ h => by have := (byte_moves h).2; omega

theorem Takes.unsigned (bits : Nat) : Takes (getUnsigned bits) := fun b p v q h => by
  unfold getUnsigned at h
  obtain ⟨c, m, one, rest⟩ := get_bind.1 h
  have := (byte_moves one).2
  have : m ≤ q := by
    split at rest
    · exact Onward.bind .check (fun _ => .pure _) _ _ _ _ rest
    · split at rest
      · exact (get_fail rest).elim
      · exact Onward.bind (.unsigned _) (fun _ => .pure _) _ _ _ _ rest
  omega

theorem Onward.bytes (n : Nat) : Onward (Get.bytes n) := fun b p v q h => by
  unfold Get.bytes at h
  split at h
  · cases h; omega
  · cases h

theorem Takes.blob : Takes Codec.blob.get := .bind (.unsigned 32) fun _ => .bytes _
theorem Onward.of {g : Get α} (h : Takes g) : Onward g := fun b p v q r => Nat.le_of_lt (h b p v q r)
theorem Takes.name : Takes Codec.name.get := .bind .blob fun _ => .pure _

private theorem many_size {g : Get α} (takes : Takes g) (n : Nat) : ∀ {b : ByteArray} {p q : Nat} {found vs : Array α},
    g.many n found b p = .ok (vs, q) → p + vs.size ≤ q + found.size := by
  induction n with
  | zero =>
    intro b p q found vs h
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    exact Nat.le_refl _
  | succ n ih =>
    intro b p q found vs h
    obtain ⟨x, r, one, h⟩ := get_bind.1 h
    have := ih h
    have := takes _ _ _ _ one
    simp only [Array.size_push] at *
    omega

theorem vec_size {g : Get α} (takes : Takes g) {b : ByteArray} {p q : Nat} {vs : Array α} (h : vec g b p = .ok (vs, q)) : p + vs.size ≤ q := by
  obtain ⟨n, r, one, h⟩ := get_bind.1 h
  have := many_size takes n h
  have := unsigned_moves 32 one
  simp only [List.size_toArray, List.length_nil] at *
  omega

private theorem fill_sum (n : Nat) : ∀ {b : ByteArray} {p q : Nat} {found w : Array WasmLink.Tables.Part}, p ≤ b.size →
    Get.fill (Codec.pair .byte .blob).get n found b p = .ok (w, q) →
    p + (w.toList.map (·.2.size + 1)).sum ≤ b.size + (found.toList.map (·.2.size + 1)).sum := by
  induction n with
  | zero =>
    intro b p q found w le h
    unfold Get.fill at h
    split at h
    · cases h; omega
    · cases h
  | succ n ih =>
    intro b p q found w le h
    unfold Get.fill at h
    split at h
    · cases h; omega
    · obtain ⟨x, r, one, h⟩ := get_bind.1 h
      obtain ⟨id, r1, a, one⟩ := get_bind.1 one
      obtain ⟨body, r2, c, one⟩ := get_bind.1 one
      obtain ⟨rfl, rfl⟩ := get_pure.1 one
      have first := (byte_moves a).2
      have ends := blob_ends c
      have inside : r2 ≤ b.size := by
        obtain ⟨k, r3, -, d⟩ := get_bind.1 c
        unfold Get.bytes at d
        split at d
        · cases d; assumption
        · cases d
      have := ih inside h
      simp only [Array.toList_push, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
      omega

/-- All sections together, with a byte for the id of each, fit in the file. -/
theorem frames_sum {b : ByteArray} {parts : Array WasmLink.Tables.Part} (h : frames.get b = .ok parts) : (parts.toList.map (·.2.size + 1)).sum ≤ b.size := by
  unfold frames Codec.all at h
  obtain ⟨⟨w, q⟩, fill, h⟩ := bind_ok.1 h
  cases h
  simpa using fill_sum _ (Nat.zero_le _) fill

theorem Takes.data : Takes dataEntry.get := .bind (.unsigned 32) fun flags => by
  dsimp only
  split
  · refine .bind (.bind ?_ fun _ => .bind (.of .blob) fun _ => .pure _) fun _ => .pure _
    unfold placement
    split
    · exact .form .expr
    · exact .pure _
    · exact .form (.bind (.unsigned 32) fun _ => .bind .expr fun _ => .pure _)
    · exact .pure _
  · exact .fail

theorem Takes.valType : Takes valType.get := .bind .byte fun c => by
  dsimp only
  split <;> first
    | exact .pure _
    | exact .form (.filter (.signed 33))
    | (split <;> first | exact .pure _ | exact .fail)

theorem Onward.mutability : Onward mutability.get := .bind .byte fun c => by
  split
  · exact .pure _
  · exact .fail

theorem Takes.globalType : Takes globalType.get := .bind (.bind .valType fun _ => .bind .mutability fun _ => .pure _) fun _ => .pure _

theorem Takes.global : Takes globalEntry.get := .bind (.bind .globalType fun _ => .bind .expr fun _ => .pure _) fun _ => .pure _

theorem Takes.located {g : Get α} (h : Takes g) (bytes : α → ByteArray) : Takes (located g bytes) := fun _ _ v _ r =>
  h _ _ _ _ (located_ok (s := v.1) (v := v.2) r).1

/-- A list has as many items as its count says, which has 32 bits. -/
theorem vec_count {g : Get α} {b : ByteArray} {p q : Nat} {vs : Array α} (h : vec g b p = .ok (vs, q)) : vs.size < 2^32 := by
  obtain ⟨n, r, one, h⟩ := get_bind.1 h
  have small := unsigned_small 32 (by omega) one
  suffices all : ∀ (n p : Nat) (found : Array α), g.many n found b p = .ok (vs, q) → vs.size = found.size + n by
    have := all n r #[] h
    simp only [List.size_toArray, List.length_nil] at this
    omega
  intro n
  induction n with
  | zero => intro p found h; obtain ⟨rfl, _⟩ := get_pure.1 h; rfl
  | succ n ih =>
    intro p found h
    obtain ⟨x, r, _, h⟩ := get_bind.1 h
    have := ih r _ h
    simp only [Array.size_push] at this
    omega

theorem sum_member {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem lookup_member {parts : List WasmLink.Tables.Part} {n : UInt8} {b : ByteArray} (h : parts.lookup n = some b) : (n, b) ∈ parts := by
  induction parts with
  | nil => cases h
  | cons p parts ih =>
    obtain ⟨m, c⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      have : n = m := by simpa using e
      subst this
      exact .head _
    · exact .tail _ (ih h)

#print axioms frames_sum
#print axioms vec_size
end WasmLink.Parse
