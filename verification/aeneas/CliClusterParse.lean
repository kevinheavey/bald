import CliClusterBounds

/-! Complete word classification. Only single-dash words with at least
two bytes after the dash can be clusters. Exact GNU long options take
precedence, including words whose value follows an equals sign. -/
open Aeneas Aeneas.Std Result CliText
open core.slice.index
namespace CliCluster
attribute [local implicit_reducible] Str
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Parsed := Slice Std.U8 × Option Std.Usize
abbrev Plan := List Std.U8 × Option Nat

def view : Verdict Parsed → Verdict Plan
  | .Err e => .Err e
  | .Ok selection => .Ok (selection.map fun (s,t) => (s.val, t.map UScalar.val))

def finish (xs : List Std.U8) : Verdict Nat → Verdict Plan
  | .Err e => .Err e
  | .Ok none => .Ok none
  | .Ok (some n) => .Ok (some (xs.take n, if n = xs.length then none else some (n+1)))

def expected (w : Str) (quiet : Bool) : Verdict Plan :=
  match bytes w with
  | d :: b :: c :: tail =>
    if d = 45#u8 ∧ b ∈ switches ∧ !CliGnu.known w then
      let letters := b :: c :: tail
      finish letters (analyze 0 quiet letters)
    else .Ok none
  | _ => .Ok none

private theorem cut (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) :
    ∃ v, SliceIndexRangeToUsizeSlice.index ⟨n⟩ s = ok v ∧ v.val = s.val.take n.val := by
  obtain ⟨v,call,eq,_⟩ := CliTrie.returned (SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ s h)
  exact ⟨v,call,by simpa [List.slice] using eq⟩

private theorem letters (w : Str) (size : 1 ≤ (bytes w).length) :
    ∃ v, SliceIndexRangeFromUsizeSlice.index ⟨1#usize⟩ w = ok v ∧
      v.val = (bytes w).tail := by
  obtain ⟨v,call,eq,_⟩ := CliTrie.returned (SliceIndexRangeFromUsizeSlice.index.step_spec ⟨1#usize⟩ w size)
  exact ⟨v,call,by simpa [bytes] using eq⟩

private theorem eligible (w : Str) (quiet : Bool) (b c : Std.U8) (bs : List Std.U8)
    (word : bytes w = 45#u8 :: b :: c :: bs) (switch : b ∈ switches)
    (foreign : CliGnu.known w = false) :
    ∃ r, parse w quiet = ok r ∧ view r = expected w quiet := by
  obtain ⟨s,after,eq⟩ := letters w (by simp [word])
  have text : s.val = b :: c :: bs := by simp [eq, word]
  obtain ⟨r,read,shape⟩ := scanned s quiet
  have known : bald_args_spelling.known_gnu_long_option w = ok false :=
    (CliGnu.recognize w).trans (by rw [foreign])
  simp [expected, word, switch, foreign, parse, core.str.Str.as_bytes,
    UScalar.le_equiv, Slice.index_usize, spelling, nameOfByte,
    core.option.Option.is_none, known, after, read]
  cases r with
  | Err e =>
    simp only [position, text] at shape
    simp [← shape, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      finish, view]
  | Ok selection =>
    simp only [position, text] at shape
    cases selection with
    | none =>
      simp [← shape, core.result.Result.Insts.CoreOpsTry.branch, finish, view]
    | some n =>
      have hit : analyze 0 quiet (b :: c :: bs) = .Ok (some n.val) := shape.symm
      have bound : n.val ≤ s.val.length := by
        rw [text]
        exact (nonempty _ _ _ switch hit).2.bound
      obtain ⟨v,take,exactBytes⟩ := cut s n bound
      have endAt : n = s.len ↔ n.val = s.val.length := UScalar.eq_equiv _ _
      rw [← text] at hit
      by_cases final : n.val = s.val.length
      · simp [hit, finish, core.result.Result.Insts.CoreOpsTry.branch, endAt, final,
          ← text, take, view, exactBytes]
      · have room : n.val + 1 ≤ Usize.max :=
          Nat.le_trans (Nat.lt_of_le_of_ne bound final) (Slice.length_ineq s)
        obtain ⟨m,add,val⟩ := CliTrie.returned
          (Usize.add_spec (x := n) (y := 1#usize) room)
        change m.val = n.val + 1 at val
        simp [hit, finish, core.result.Result.Insts.CoreOpsTry.branch, endAt, final,
          ← text, add, take, view, exactBytes, val]

theorem parse_eq (w : Str) (quiet : Bool) :
    ∃ r, parse w quiet = ok r ∧ view r = expected w quiet := by
  match word : bytes w with
  | [] | [_] | [_,_] =>
    unfold bytes at word
    exact ⟨.Ok none, by simp [parse, core.str.Str.as_bytes, UScalar.le_equiv, word],
      by simp [view, expected, bytes, word]⟩
  | d :: b :: c :: bs =>
    by_cases beginDash : d = 45#u8
    · subst d
      by_cases switch : b ∈ switches
      · cases known : CliGnu.known w with
        | false => exact eligible w quiet b c bs word switch known
        | true =>
          have table : bald_args_spelling.known_gnu_long_option w = ok true :=
            (CliGnu.recognize w).trans (by rw [known])
          unfold bytes at word
          exact ⟨.Ok none, by simp [parse, core.str.Str.as_bytes, UScalar.le_equiv, word,
            Slice.index_usize, spelling, nameOfByte, core.option.Option.is_none, table],
            by simp [expected, view, known, bytes, word]⟩
      · unfold bytes at word
        exact ⟨.Ok none, by simp [parse, core.str.Str.as_bytes, UScalar.le_equiv, word,
          Slice.index_usize, spelling, nameOfByte, switch, core.option.Option.is_none],
          by simp [expected, view, switch, bytes, word]⟩
    · unfold bytes at word
      have other : d.val ≠ 45 := fun h => beginDash (UScalar.eq_of_val_eq h)
      exact ⟨.Ok none, by simp [parse, core.str.Str.as_bytes, UScalar.le_equiv, word, Slice.index_usize,
        other], by simp [expected, view, beginDash, bytes, word]⟩

end CliCluster
