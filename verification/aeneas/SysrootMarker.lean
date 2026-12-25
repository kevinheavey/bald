import LibraryReference
import ScriptPlaces
import Straight

/-! The bytes in front of a path that stand for the directory of `--sysroot`. Bald and the reference replace the same ones. -/
open Aeneas Aeneas.Std Result
open bald_input_selection
open LibraryReference (Bytes)
open LinkReference.ScriptSource (rooted)
open ScriptPlaces (bytes bytes_text)
set_option linter.unusedSimpArgs false
namespace SysrootMarker

/-- A byte below 128 is the whole character. -/
private theorem ascii {c : Char} {b : UInt8} (m : b ∈ String.utf8EncodeChar c) (small : b.toNat < 128) : c.toNat = b.toNat := by
  by_cases low : c.val.toNat ≤ 0x7f
  · simp only [String.utf8EncodeChar,low,ite_true,List.mem_singleton] at m
    subst m
    change c.toNat = c.val.toNat % 256
    change c.val.toNat = _
    omega
  · exfalso
    simp only [String.utf8EncodeChar,low,ite_false] at m
    split at m
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> · simp only [UInt8.toNat_ofNat'] at small; omega
    split at m <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    · rcases m with rfl | rfl | rfl <;> · simp only [UInt8.toNat_ofNat'] at small; omega
    · rcases m with rfl | rfl | rfl | rfl <;> · simp only [UInt8.toNat_ofNat'] at small; omega

private theorem single {c : Char} (low : c.toNat < 128) : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  have : c.val.toNat ≤ 0x7f := Nat.le_of_lt_succ low
  simp only [String.utf8EncodeChar,this,ite_true]
  rfl

/-- A text whose bytes begin with those of ASCII characters begins with these characters. -/
private theorem begins (ps cs : List Char) (rest : List UInt8) (low : ∀ c ∈ ps, c.toNat < 128) (h : bytes cs = bytes ps ++ rest) :
    ∃ ds, cs = ps ++ ds := by
  induction ps generalizing cs with
  | nil => exact ⟨cs,rfl⟩
  | cons p ps ih =>
    have small := low p (by simp)
    have front : bytes (p :: ps) = p.toNat.toUInt8 :: bytes ps := by
      unfold bytes
      rw [List.flatMap_cons,single small]
      rfl
    have value : p.toNat.toUInt8.toNat = p.toNat := by
      change p.toNat % 256 = _
      omega
    rw [front] at h
    cases cs with
    | nil => simp [bytes] at h
    | cons c cs =>
      have some_ : String.utf8EncodeChar c ≠ [] := by
        have pos := Char.utf8Size_pos c
        have := String.length_utf8EncodeChar c
        intro e
        rw [e,List.length_nil] at this
        omega
      obtain ⟨b,bs,shape⟩ := List.exists_cons_of_ne_nil some_
      have split_ : bytes (c :: cs) = b :: (bs ++ bytes cs) := by
        unfold bytes
        rw [List.flatMap_cons,shape]
        rfl
      rw [split_] at h
      obtain ⟨first,after⟩ := List.cons.inj h
      have same : c = p := by
        apply Char.toNat_inj.mp
        rw [ascii (b := b) (by rw [shape]; simp) (by rw [first,value]; exact small),first,value]
      subst same
      rw [single small] at shape
      obtain ⟨-,rfl⟩ := List.cons.inj shape
      obtain ⟨ds,rfl⟩ := ih cs (fun x m => low x (by simp [m])) (by simpa using after)
      exact ⟨ds,rfl⟩

private theorem prefix_iff {path : Slice Std.U8} {p key : String} (text : Bytes path p) (low : key.toList.all (·.toNat < 128) = true) :
    p.startsWith key = true ↔ bytes key.toList <+: path.val.map (·.val.toUInt8) := by
  have whole : path.val.map (·.val.toUInt8) = bytes p.toList := by
    unfold Bytes at text
    rw [text,← bytes_text,String.ofList_toList]
  rw [String.startsWith_string_iff,whole]
  constructor
  · rintro ⟨ds,h⟩
    exact ⟨bytes ds,by rw [← h]; simp [bytes]⟩
  · rintro ⟨rest,h⟩
    obtain ⟨ds,e⟩ := begins _ _ rest (fun c m => by simpa using List.all_eq_true.mp low c m) h.symm
    exact ⟨ds,e.symm⟩

private theorem byte (b : Std.U8) (k : UInt8) : b.val.toUInt8 = k ↔ b.val = k.toNat := by
  have small := b.hBounds
  have : UScalarTy.U8.numBits = 8 := rfl
  rw [this] at small
  constructor
  · rintro rfl
    simp only [Nat.toUInt8,UInt8.toNat_ofNat']
    omega
  · intro h
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8,UInt8.toNat_ofNat']
    omega

private theorem same (b k : Std.U8) : b = k ↔ b.val = k.val := by
  constructor
  · rintro rfl; rfl
  · intro h; scalar_tac

/-- The bytes of `$SYSROOT`. -/
private theorem eight_bytes (l : List Std.U8) (h : 8 ≤ l.length) : [36,83,89,83,82,79,79,84] <+: l.map (·.val.toUInt8) ↔
    l[0] = 36#u8 ∧ l[1] = 83#u8 ∧ l[2] = 89#u8 ∧ l[3] = 83#u8 ∧ l[4] = 82#u8 ∧ l[5] = 79#u8 ∧ l[6] = 79#u8 ∧ l[7] = 84#u8 := by
  match l,h with
  | a :: b :: c :: d :: e :: f :: g :: h :: l,_ =>
    simp only [List.map_cons,List.cons_prefix_cons,List.nil_prefix,and_true,List.getElem_cons_zero,List.getElem_cons_succ]
    have turn (b : Std.U8) (k : UInt8) (m : Std.U8) (e : m.val = k.toNat) : k = b.val.toUInt8 ↔ b = m := by
      rw [eq_comm,byte,same,e]
    rw [turn a 36 36#u8 rfl,turn b 83 83#u8 rfl,turn c 89 89#u8 rfl,turn d 83 83#u8 rfl,turn e 82 82#u8 rfl,turn f 79 79#u8 rfl,
      turn g 79 79#u8 rfl,turn h 84 84#u8 rfl]

/-- `sysroot_marker` compares the bytes of the two names. -/
private theorem marks (path : Slice Std.U8) : sysroot_marker path = ok (
    if [61] <+: path.val.map (·.val.toUInt8) then 1#usize else
    if [36,83,89,83,82,79,79,84] <+: path.val.map (·.val.toUInt8) then 8#usize else 0#usize) := by
  have read (k : Std.Usize) (n : Nat) (e : k.val = n) (h : n < path.val.length) : Slice.index_usize path k = ok (path.val[n]'h) := by
    subst e
    obtain ⟨b,run,bv⟩ := Straight.result (Slice.index_usize_spec path k (by scalar_tac))
    rw [run,bv]
  have long (h : ¬ 8 ≤ path.val.length) : ¬ [36,83,89,83,82,79,79,84] <+: path.val.map (·.val.toUInt8) := by
    intro p
    have := p.length_le
    simp at this
    omega
  unfold sysroot_marker
  by_cases none_ : path.val = []
  · have : core.slice.Slice.is_empty path = ok true := by simp [core.slice.Slice.is_empty,none_]
    simp [this,none_]
  have pos : 0 < path.val.length := List.length_pos_iff.mpr none_
  have full : core.slice.Slice.is_empty path = ok false := by simp [core.slice.Slice.is_empty,none_]
  simp only [full,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,read 0#usize 0 rfl pos]
  have one : [61] <+: path.val.map (·.val.toUInt8) ↔ path.val[0] = 61#u8 := by
    obtain ⟨a,tl,e⟩ := List.exists_cons_of_ne_nil none_
    simp only [e,List.map_cons,List.cons_prefix_cons,List.nil_prefix,and_true,List.getElem_cons_zero]
    rw [eq_comm,byte,same]
    rfl
  by_cases first : path.val[0] = 61#u8
  · rw [ite_eq_left first,ite_eq_left (one.mpr first)]
  rw [ite_eq_right first,ite_eq_right (mt one.mp first)]
  by_cases eight : 8 ≤ path.val.length
  · have big : path.len ≥ 8#usize := by scalar_tac
    rw [ite_eq_left big]
    simp only [read 1#usize 1 rfl (by omega),read 2#usize 2 rfl (by omega),read 3#usize 3 rfl (by omega),read 4#usize 4 rfl (by omega),
      read 5#usize 5 rfl (by omega),read 6#usize 6 rfl (by omega),read 7#usize 7 rfl (by omega),bind_ok,bind_tc_ok]
    have eq := eight_bytes path.val eight
    by_cases all : [36,83,89,83,82,79,79,84] <+: path.val.map (·.val.toUInt8)
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := eq.mp all
      rw [ite_eq_left all]
      simp only [a,b,c,d,e,f,g,h,ite_true]
    · rw [ite_eq_right all]
      have := mt eq.mpr all
      repeat' split
      all_goals first | rfl | exact (this ⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩).elim
  · have small : ¬ path.len ≥ 8#usize := by scalar_tac
    rw [ite_eq_right small,ite_eq_right (long eight)]

private theorem cut {p key : String} (h : p.startsWith key = true) : ∃ r, p.dropPrefix? key = some r ∧ p = key ++ r.toString := by
  cases e : p.dropPrefix? key with
  | none =>
    rw [← String.dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,String.startsWith_toSlice,h] at e
    cases e
  | some r => exact ⟨r,rfl,String.eq_append_of_dropPrefix?_string_eq_some e⟩

private theorem uncut {p key : String} (h : p.startsWith key = false) : p.dropPrefix? key = none := by
  rw [← String.dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,String.startsWith_toSlice,h]

/-- **The sysroot in front of a path.** Bald drops as many bytes as the reference replaces by the sysroot. -/
theorem marker_exact {path : Slice Std.U8} {p : String} (text : Bytes path p) (root : String) : ∃ n : Std.Usize,
    sysroot_marker path = ok n ∧ (rooted root p).toByteArray.data.toList =
      if n.val = 0 then path.val.map (·.val.toUInt8) else
        root.toByteArray.data.toList ++ (path.val.drop n.val).map (·.val.toUInt8) := by
  refine ⟨_,marks path,?_⟩
  have equals := prefix_iff (key := "=") text (by decide +kernel)
  have dollar := prefix_iff (key := "$SYSROOT") text (by decide +kernel)
  rw [show bytes "=".toList = [61] by decide +kernel] at equals
  rw [show bytes "$SYSROOT".toList = [36,83,89,83,82,79,79,84] by decide +kernel] at dollar
  have tail {key : String} {n : Nat} {r : String} (e : p = key ++ r) (len : key.toByteArray.data.toList.length = n) :
      r.toByteArray.data.toList = (path.val.drop n).map (·.val.toUInt8) := by
    unfold Bytes at text
    rw [List.map_drop,text,e,String.toByteArray_append]
    simp [← len]
  have joined (a b : String) : (a ++ b).toByteArray.data.toList = a.toByteArray.data.toList ++ b.toByteArray.data.toList := by
    rw [String.toByteArray_append]
    simp
  unfold rooted
  by_cases one : p.startsWith "=" = true
  · obtain ⟨r,found,e⟩ := cut one
    rw [ite_eq_left (equals.mp one),found]
    simp only
    rw [joined,tail e (n := 1) (by decide +kernel)]
    rfl
  rw [ite_eq_right (mt equals.mpr one),uncut (Bool.not_eq_true _ ▸ one)]
  by_cases two : p.startsWith "$SYSROOT" = true
  · obtain ⟨r,found,e⟩ := cut two
    rw [ite_eq_left (dollar.mp two),found]
    simp only
    rw [joined,tail e (n := 8) (by decide +kernel)]
    rfl
  rw [ite_eq_right (mt dollar.mpr two),uncut (Bool.not_eq_true _ ▸ two)]
  exact text.symm

/-- Bald's path `q` for `p`: the directory `base` in front of what `sysroot_marker` leaves, or `p` itself if it finds nothing.
A text that does not fit into the memory has the path of the reference. -/
def Placed (base p q : String) : Prop :=
  (∃ (path : Slice Std.U8) (n : Std.Usize), Bytes path p ∧ sysroot_marker path = ok n ∧ q.toByteArray.data.toList =
    if n.val = 0 then path.val.map (·.val.toUInt8) else base.toByteArray.data.toList ++ (path.val.drop n.val).map (·.val.toUInt8)) ∨
  (Usize.max < p.utf8ByteSize ∧ q = rooted base p)

theorem placed (base p : String) : Placed base p (rooted base p) := by
  by_cases fits : p.utf8ByteSize ≤ Usize.max
  · let bs : List Std.U8 := p.toByteArray.data.toList.map fun b => UScalar.ofNat b.toNat (by have := b.toNat_lt; scalar_tac)
    have short : bs.length ≤ Usize.max := by simpa [bs] using fits
    have text : Bytes (Slice.from bs short) p := by
      simp [Bytes,bs,Function.comp_def]
    obtain ⟨n,run,same⟩ := marker_exact text base
    exact .inl ⟨_,n,text,run,same⟩
  · exact .inr ⟨by omega,rfl⟩

#print axioms marker_exact
#print axioms placed
end SysrootMarker
