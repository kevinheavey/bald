import CliSortedFind

/-! Compare the translated binary search to the first row whose name
is at least the query. This also proves a failed search returns an index
suitable for checking a possible abbreviation. -/

open Aeneas Aeneas.Std Result CliText
open bald_driver_options_trie core.slice.Slice
namespace CliSorted

attribute [local implicit_reducible] Str sorted.find.closure

def position (s : Str) (rows : Slice Row) (k : Str) : Std.Usize :=
  Usize.ofNatCore (index s rows k) (by
    have h := bounded (s := s) (rows := rows) (k := k)
    have := rows.property
    scalar_tac)

def lookup (s : Str) (rows : Slice Row) (k : Str) : Option Bool :=
  if h : index s rows k < rows.val.length then
    let row := rows.val[index s rows k]
    if label s row = bytes k then some row.2.2 else none
  else none

def result (s : Str) (rows : Slice Row) (k : Str) : core.result.Result Bool Std.Usize :=
  match lookup s rows k with
  | some b => .Ok b
  | none => .Err (position s rows k)

variable {s : Str} {rows : Slice Row} {k : Str}


theorem divided (h : good s rows) (k : Str) (hi : Nat)
    (stop : hi = index s rows k ∨ hi = index s rows k + 1)
    (hit : ∀ b : index s rows k < rows.val.length,
      label s rows.val[index s rows k] = bytes k ↔ index s rows k < hi) :
    binary_search_by.ordered compareRow rows (s,k) (index s rows k) hi := by
  intro i inside
  rw [compareName _ (rowOk h (List.getElem_mem inside))]
  rcases lt_trichotomy i (index s rows k) with lt | eq | gt
  · simp [lt, before lt]
  · subst i
    simp [not_lt.mpr (atIndex inside), hit inside]
  · have bigger := after h inside gt
    have ne : label s rows.val[i] ≠ bytes k := fun e => bigger.ne (congrArg codes e.symm)
    simp [bigger.not_gt, ne, gt.not_gt, show ¬i < hi by omega]

theorem find (h : good s rows) (k : Str) :
    sorted.find s rows k = ok (result s rows k) := by
  unfold sorted.find
  by_cases hit : ∃ b : index s rows k < rows.val.length, label s rows.val[index s rows k] = bytes k
  · obtain ⟨b, eq⟩ := hit
    have run := binary_search_by.eq compareRow rows (s,k) _ _ (Nat.le_succ _) b
      (divided h k _ (Or.inr rfl) (fun _ => by simp [eq]))
    simp only [run, binary_search_by.answer, Nat.lt_succ_self, ↓reduceIte, Nat.succ_sub_one,
      bind_ok, core.result.Result.Insts.CoreOpsTry.branch, Slice.index_usize, Slice.getElem?_Usize_eq,
      Usize.ofNatCore_val_eq, List.getElem?_eq_getElem b, uncurry, result, lookup, eq, b, ↓reduceDIte]
  · push Not at hit
    have run := binary_search_by.eq compareRow rows (s,k) _ _ le_rfl bounded
      (divided h k _ (Or.inl rfl) (fun b => by simp [hit b]))
    simp [run, binary_search_by.answer, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, result, lookup, hit, position]

/-- A match is exactly an entry with the supplied name and that bit.
This characterization does not mention either search algorithm. -/
theorem lookup_iff (h : good s rows) (b : Bool) :
    lookup s rows k = some b ↔
      ∃ r ∈ rows.val, label s r = bytes k ∧ r.2.2 = b := by
  constructor
  · unfold lookup
    split
    · rename_i valid
      dsimp
      split
      · exact fun e => ⟨_, List.getElem_mem valid, by assumption, Option.some.inj e⟩
      · simp
    · simp
  · rintro ⟨r, mem, eq, bit⟩
    obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp mem
    rcases lt_trichotomy i (index s rows k) with lo | pos | hi
    · exact False.elim ((before lo).ne (congrArg codes eq))
    · subst i
      simp [lookup, inside, eq, bit]
    · exact False.elim ((after h inside hi).ne (congrArg codes eq.symm))

end CliSorted
