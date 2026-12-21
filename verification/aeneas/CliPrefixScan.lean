import CliPrefixChoice
import IteratorStream

/-! Check the two candidate sets accumulated by the extracted iterator
against filtering and grouping the entire list. The parser uses &str,
with identity borrowing, shared-reference copy and content equality. -/
open Aeneas Aeneas.Std Result CliText CliPrefix
open core.iter.traits.iterator IteratorStream
namespace CliAbbrev

attribute [local implicit_reducible] Str
set_option maxHeartbeats 1800000

def borrow : core.convert.AsRef Str Str := ⟨ok⟩

def update (key : Str) (target : Target) (double byName : Bool)
    (old : Candidate) (w : Word) : Candidate :=
  match pick key target double byName w with
  | none => old
  | some x => vote byName old x

theorem extend (key : Str) (target : Target) (double byName : Bool) (ws : List Word) (w : Word) :
    update key target double byName (pass key target double byName ws) w =
      pass key target double byName (ws ++ [w]) := by
  simp only [pass, List.filterMap_append, update]
  cases h : pick key target double byName w <;> simp [h, vote_eq]

variable {I : Type} (it : Iterator I Word) (key : Str) (em : Target) (double : Bool)

theorem step (a b : Candidate) (i j : I) (w : Word) (read : it.next i = ok (some w,j)) :
    gnu_match_loop.body borrow core.cmp.PartialEqStr (BuiltinCopy Str) it key double em i a b =
      ok (.cont (j, update key em double true a w, update key em double false b w)) := by
  rcases w with ⟨full, id⟩
  simp only [gnu_match_loop.body, read, bind_ok, borrow, starts]
  cases hit : (bytes key).isPrefixOf (bytes full) with
  | false => simp [-List.isPrefixOf_iff_prefix, update, pick, visibleWord, hit]
  | true =>
    cases id with
    | none =>
      simp [-List.isPrefixOf_iff_prefix, update, pick, visibleWord, hit, core.option.Option.is_none,
        core.option.Option.unwrap_or, Aeneas.Std.lift, add_eq, regular]
    | some n =>
      cases e : allowed (owner full owners) em <;> cases h : regular n <;> cases double <;>
        simp [-List.isPrefixOf_iff_prefix, update, pick, visibleWord, hit, core.option.Option.is_none,
          core.option.Option.unwrap_or, Aeneas.Std.lift, add_eq, visible, e, lowBit, h]

def tally (i : I) (ws : List Word) :=
  gnu_match_loop borrow core.cmp.PartialEqStr (BuiltinCopy Str) it i key double em
    (pass key em double true ws) (pass key em double false ws)

theorem count (i : I) (ws seen : List Word) (input : Reads it.next i ws) :
    tally it key em double i seen = ok (pass key em double true (seen ++ ws),
      pass key em double false (seen ++ ws)) := by
  induction input generalizing seen with
  | nil read =>
    unfold tally gnu_match_loop
    rw [loop.eq_1]
    simp [gnu_match_loop.body, read]
  | @cons i j w xs read _ ih =>
    have next : tally it key em double i seen = tally it key em double j (seen ++ [w]) := by
      unfold tally gnu_match_loop
      rw [loop.eq_1]
      simp [step it key em double _ _ i j w read, extend]
    rw [next, ih]
    simp

def select (first second : Candidate) : core.result.Result (Option Str) Unit :=
  match first, second with
  | .Ok (some (key, _)), _ => .Ok (some key)
  | _, .Ok (some (key, _)) => .Ok (some key)
  | .Ok none, .Ok none => .Ok none
  | _, _ => .Err ()

theorem resolve (i : I) (ws : List Word) (input : Reads it.next i ws) :
    gnu_match borrow core.cmp.PartialEqStr (BuiltinCopy Str) it key double em i =
      ok (select (pass key em double true ws) (pass key em double false ws)) := by
  have run := count it key em double i ws [] input
  have empty (b : Bool) : pass key em double b [] = .Ok none := rfl
  simp only [tally, List.nil_append, empty] at run
  unfold gnu_match
  rw [run, bind_ok]
  rcases pass key em double true ws with (_ | ⟨a,n⟩) | ⟨⟩ <;>
    rcases pass key em double false ws with (_ | ⟨b,m⟩) | ⟨⟩ <;>
      simp [select, core.result.Result.map, core.option.Option.map,
        gnu_match.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairTU16Option.call_once,
        gnu_match.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairTU16T.call_once]

end CliAbbrev
