import WasmPlaceCases
import WasmPlaceAll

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

#print axioms second
end WasmPlace.Example
