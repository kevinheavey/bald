import CliPrefix.Funs
import CliIdentities

/-! Decode each row from the compiled GNU table and compare the resulting
names and pass identities with the vocabulary in declaration order. -/
open Aeneas Aeneas.Std Result CliText CliPrefix
namespace CliAbbrev

attribute [local implicit_reducible] Str
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

abbrev Row := Std.U16 × Std.U8 × Std.U16

def rest (r : Row) : Str :=
  Slice.from ((bytes GNU_OPTION_NAMES).drop r.1.val) (by
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans (Slice.length_ineq _))

def valid (r : Row) : Bool :=
  Str.boundary GNU_OPTION_NAMES r.1.val && Str.boundary (rest r) r.2.1.val

def unpack (r : Row) : Str × Std.U16 :=
  (Slice.from ((bytes (rest r)).take r.2.1.val)
    (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans (Slice.length_ineq _)), r.2.2)

private def layout : Nat → List Row → List (Str × Std.U16) → Bool
  | _, [], [] => true
  | n, r :: rs, (key,id) :: es =>
    r.1.val == n && r.2.1.val == (bytes key).length && r.2.2 == id &&
      layout (n + (bytes key).length) rs es
  | _, _, _ => false

private def ascii (b : Std.U8) := decide (b.val < 128)

private theorem cut (s : Str) (h : (bytes s).all ascii) (i : Nat) (bound : i ≤ (bytes s).length) :
    Str.boundary s i := by
  have safe (b : Std.U8) (m : b ∈ bytes s) : b.val < 128 :=
    of_decide_eq_true (List.all_eq_true.mp h b m)
  rcases Nat.eq_or_lt_of_le bound with eq | lt
  · simp [Str.boundary, eq, bytes]
  · have atI : (bytes s)[i]? = some (bytes s)[i] := List.getElem?_eq_getElem lt
    have small := safe _ (List.getElem_mem lt)
    simp only [bytes] at atI small
    simp [Str.boundary, atI, small]

private theorem walk (plain : (bytes GNU_OPTION_NAMES).all ascii)
    (rs : List Row) (es : List (Str × Std.U16)) (n : Nat)
    (bound : n ≤ (bytes GNU_OPTION_NAMES).length) (order : layout n rs es)
    (data : (bytes GNU_OPTION_NAMES).drop n = es.flatMap (fun e => bytes e.1)) :
    rs.all valid ∧ rs.map unpack = es := by
  induction rs generalizing n es with
  | nil => cases es <;> simp_all [layout]
  | cons r rs ih =>
    match es with
    | [] => simp [layout] at order
    | (key,id) :: es =>
      simp only [layout, Bool.and_eq_true, beq_iff_eq] at order
      obtain ⟨⟨⟨offset,width⟩,tag⟩,more⟩ := order
      simp only [List.flatMap_cons] at data
      have enough := congrArg List.length data
      rw [List.length_drop, List.length_append] at enough
      have raw : bytes (rest r) = (bytes GNU_OPTION_NAMES).drop r.1.val := by
        simp only [rest, bytes, Slice.from_val]
      have restEq : bytes (rest r) = bytes key ++ es.flatMap (fun e => bytes e.1) := by
        rw [raw, offset, data]
      have asciiRest : (bytes (rest r)).all ascii := by
        apply List.all_eq_true.mpr
        intro b m
        apply List.all_eq_true.mp plain
        rw [raw] at m
        exact List.mem_of_mem_drop m
      have fit : r.2.1.val ≤ (bytes (rest r)).length := by
        rw [restEq, List.length_append, width]
        omega
      have good : valid r := Bool.and_eq_true_iff.mpr
        ⟨offset.symm ▸ cut GNU_OPTION_NAMES plain n bound, cut _ asciiRest _ fit⟩
      have head : unpack r = (key,id) := by
        apply Prod.ext _ tag
        apply CliText.same.mpr
        simp only [unpack, bytes, Slice.from_val]
        change (bytes (rest r)).take r.2.1.val = bytes key
        rw [width, restEq, List.take_left]
      have tail := ih es (n + (bytes key).length) (by omega) more (by
        rw [← List.drop_drop, data, List.drop_left])
      simp [good, head, tail.1, tail.2]

private theorem packed :
    (bytes GNU_OPTION_NAMES).all ascii ∧ layout 0 GNU_LONG_OPTIONS.val declared ∧
    bytes GNU_OPTION_NAMES = declared.flatMap (fun e => bytes e.1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold GNU_OPTION_NAMES toStrChunks
    decide +kernel
  · unfold GNU_LONG_OPTIONS declared
    decide +kernel
  · apply beq_iff_eq.mp
    unfold GNU_OPTION_NAMES toStrChunks declared
    decide +kernel

theorem catalogue :
    GNU_LONG_OPTIONS.val.all valid ∧ GNU_LONG_OPTIONS.val.map unpack = declared :=
  walk packed.1 _ _ 0 (Nat.zero_le _) packed.2.1 packed.2.2

end CliAbbrev
