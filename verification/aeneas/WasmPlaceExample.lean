import WasmPlaceCases
import WasmPlaceAll
import WasmSegmentNumbers

/-! The segments of `WasmPlaceCases.file`, for which all that `segments_ok` assumes holds. That `segments` returns is observed: the checker runs it. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_layout
open WasmPlaceCases (file strings slice)
namespace WasmPlace.Example

def data : Slice Key := slice [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize), (0#usize, 4#usize)]
def starts : Slice Std.Usize := slice [0#usize, 2#usize, 5#usize]

theorem known : Known (slice [file]) data.val := by
  have all : data.val = [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize), (0#usize, 4#usize)] := Slice.from_val _ _
  intro k mem
  rw [all] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide⟩

theorem sound : Sound strings where
  within k j off h := by
    unfold hit at h
    split at h
    next i _ =>
      -- There are two pieces, both in pool 0.
      revert h
      generalize i.val = n
      match n with
      | 0 => intro h; cases h; exact Nat.zero_le _
      | 1 => intro h; cases h; change 4 ≤ 8; decide
      | n+2 => intro h; cases h
    · cases h
  room j b h := by
    match j with
    | 0 => cases h
    | j+1 => cases h

#guard match (place.segments (slice [file]) data starts strings none 1030#u64).match with
  | .ok (.Ok _, _) => true
  | _ => false

/-- **The second segment, of 3 bytes, is aligned to 8 and inside the data.** -/
theorem second {p s'} (run : place.segments (slice [file]) data starts strings none 1030#u64 = ok (.Ok p, s')) :
    ∃ x : Std.U64, look p.addresses (0#usize, 1#usize) = some (some x) ∧ x.val % 8 = 0 ∧ 1030 ≤ x.val ∧ x.val+3 ≤ p.«end».val := by
  have all : data.val = [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize), (0#usize, 4#usize)] := Slice.from_val _ _
  obtain ⟨_, _, xs, rows, t0, placing, puts, _⟩ := segments_ok known (by constructor <;> rfl) sound 1030#u64 _ run p rfl
  have at_ : data.val[1]? = some (0#usize, 1#usize) := by rw [all]; rfl
  have long : ∀ {t ks xs t'}, Puts t ks xs t' → ks.length = xs.length := by
    intro t ks xs t' h
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have lt : 1 < xs.length := by rw [← long puts, all]; decide
  have hx : xs[1]? = some (xs[1]'lt) := List.getElem?_eq_getElem lt
  obtain ⟨x, there, value⟩ := puts.holds (by rw [all]; decide) at_ hx
  refine ⟨x, there, ?_⟩
  rcases placing.at_ at_ hx with ⟨_, aligned, mem⟩ | ⟨_, _, _, pooled, _⟩
  · have inside := Placing.Ordered.mem placing.ordered _ mem
    rw [value]
    exact ⟨aligned, inside⟩
  · cases pooled

/-- Two segments of one object, of 5 bytes and of 4 that are aligned to 8. -/
def two : Rules Key where
  align k := if k.2 = 0#usize then 0 else 3
  size k := if k.2 = 0#usize then 5 else 4
  pool? _ := none
  length _ := 0

theorem placed : Placing two 1024 (fun _ => none) [(0#usize, 0#usize), (0#usize, 1#usize)] [1024, 1032] 1036 (fun _ => none)
    [(.own (0#usize, 0#usize), 1024, 5), (.own (0#usize, 1#usize), 1032, 4)] :=
  .own rfl (by simp [Least, two]) (.own rfl (by simp [Least, two]) .nil)

theorem puts : Puts [[none, none]] [(0#usize, 0#usize), (0#usize, 1#usize)] [1024, 1032] [[some 1024#u64, some 1032#u64]] :=
  .cons (set_put (t := [[none, none]]) (k := (0#usize, 0#usize)) (a := 1024#u64) rfl (by decide))
    (.cons (set_put (t := [[some 1024#u64, none]]) (k := (0#usize, 1#usize)) (a := 1032#u64) rfl (by decide)) .nil)

theorem fresh (k : Key) (a : Std.U64) : look [[none, none]] k ≠ some (some a) := by
  intro h
  unfold look at h
  generalize k.1.val = i, k.2.val = j at h
  match i, j with
  | 0, 0 | 0, 1 => cases h
  | 0, j+2 => simp at h
  | i+1, _ => simp at h

theorem short (o i : Nat) (a : Std.U64) (h : (([[some 1024#u64, some 1032#u64]] : Table)[o]?).bind (·[i]?) = some (some a)) : o ≤ Std.Usize.max ∧ i ≤ Std.Usize.max := by
  match o, i with
  | 0, 0 | 0, 1 => exact ⟨Nat.zero_le _, by scalar_tac⟩
  | 0, i+2 => simp at h
  | o+1, _ => simp at h

/-- **The table has the address of the second segment,** and a third one has none. -/
theorem numbered : (∃ i : Nat, ([(0, 0), (0, 1)] : List (Nat × Nat))[i]? = some (0, 1) ∧ [1024, 1032][i]? = some 1032) ∧
    (address [[some 1024#u64, some 1032#u64]] (0, 2)).isSome = false := by
  refine ⟨(segments_given placed puts fresh (by decide) short).2.2 (0, 1) 1032 rfl, ?_⟩
  have := mt (segments_marked puts fresh (by decide) short (0, 2)).mp (by simp [rowOf])
  simpa using this

#print axioms second
#print axioms numbered
end WasmPlace.Example
