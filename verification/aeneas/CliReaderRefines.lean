import CliChoiceRefines

/-! Connect the mutable scanner, grammar-dependent loop and cached
searches to one argv. The classifier supplies only the meaning of the
single group already handed to it, with no access to unrelated words. -/
open Aeneas Aeneas.Std Result bald_driver_options
open CliGroups CliDriver CliDriver.Extracted
namespace CliChoice.Extracted

variable {T R S σ : Type} [scan.Arity σ]

abbrev Classifier (T : Type) := Driver → Str → Slice Str → Result (Option (scan.Selection T))

def readOne (classify : Classifier T) (args : Slice Str) (d : Driver) (i : Std.Usize) :
    Result (Std.Usize × Option (scan.Selection T)) := do
  let pair ← advance ⟨args, i, d⟩
  match pair.1 with
  | none => ok (pair.2.at, none)
  | some (w, values) =>
    let choice ← classify pair.2.driver w values
    ok (pair.2.at, choice)

variable (read : Reader T R) (r : R) (ws : List String) (word : String → Str) (args : Slice Str)
    (full : args.val = ws.map word) (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (width : Grammar → Arity)
    (tables : ∀ (g : Grammar) (x : String) (y : Option String), ∃ n : Std.Usize,
      scan.operand_count (driver g) (word x) (y.map word) = ok n ∧ n.val = width g x y)
    (decode : Grammar → Group → Option (Offer T)) (classify : Classifier T)
    (meaning : ∀ g x xs (values : Slice Str), values.val = xs.map word →
      classify (driver g) (word x) values = ok ((decode g ⟨x, xs⟩).map encode))
    (one : ∀ d i, read.call r (d, i) = readOne classify args d i)

include full sep tables meaning one in
theorem groups : Reads read r (ofArgs ws width decode) := by
  intro g i inside
  change i.val < ws.length at inside
  have rest : args.val.drop i.val = (ws.drop i.val).map word := by rw [full, List.map_drop]
  cases h : ws.drop i.val with
  | nil =>
    have := congrArg List.length h
    simp at this
    omega
  | cons x xs =>
    have len := congrArg List.length h
    simp only [List.length_drop, List.length_cons] at len
    rw [h, List.map_cons] at rest
    by_cases last : x = "--"
    · subst x
      rw [(sep "--").mpr rfl] at rest
      refine ⟨Slice.len args, none, ?_, ?_⟩
      · simp [ofArgs, readGroup, h, full]
      · simp only [one, readOne, CliDriver.Extracted.stop ⟨args, i, driver g⟩ _ rest,
          bind_ok, Option.map_none]
    · obtain ⟨n, count, size⟩ := tables g x xs.head?
      rw [← List.head?_map] at count
      obtain ⟨vs, j, hit, values, endPos, _⟩ := CliDriver.Extracted.owned
        ⟨args, i, driver g⟩ _ _ n rest (mt (sep x).mp last) count
      rw [← List.map_take, size] at values
      refine ⟨j, decode g ⟨x, xs.take (width g x xs.head?)⟩, ?_, ?_⟩
      · simp only [ofArgs, readGroup, h]
        simp only [Prod.mk.injEq, and_true]
        simp only [size, List.length_map] at endPos
        change j.val = i.val + 1 + min _ _ at endPos
        omega
      · simp only [one, readOne, hit, bind_ok, meaning _ _ _ _ values]

include full sep tables meaning one in
theorem selected (find : Searcher S) (s : S) (o : Origin) (fallback : Bool)
    (query : ∀ d start target, find.call s (d, start, target) = scan.Options.seek args d start target) :
    scan.choose read find (origin o) (Slice.len args) fallback r s =
      ok (result o none (history (ofArgs ws width decode) o fallback 0)) := by
  have length : args.val.length = ws.length := by simp [full]
  have inputs := groups read r ws word args full sep width tables decode classify meaning one
  exact argv read find o (Slice.len args) r s _ (by simp [ofArgs, length]) inputs fallback
    ws word sep args full length width tables (fun _ => rfl) query

end CliChoice.Extracted
