import CliChoice
import CliCursorRefines

/-! Prove the winner-selection loop against the full history, allowing
the next group's width and spelling to depend on the current grammar.
The two destination cursors are cached separately in the Rust array. -/
open Aeneas Aeneas.Std Result ControlFlow bald_driver_options
open CliDriver CliDriver.Extracted CliGroups
namespace CliChoice.Extracted
set_option maxHeartbeats 2200000

abbrev Reader (T R : Type) :=
  core.ops.function.Fn R (Driver × Std.Usize) (Std.Usize × Option (scan.Selection T))

abbrev Searcher (S : Type) :=
  core.ops.function.Fn S (Driver × Std.Usize × Std.Usize) (Bool × Std.Usize)

variable {T R S : Type}

def encode (a : Offer T) : scan.Selection T := ⟨a.pe, a.name⟩

private def array (c : Bool → Std.Usize) : Std.Array Std.Usize 2#usize :=
  Std.Array.make 2#usize [c false, c true]

private abbrev index := core.convert.num.FromUsizeBool.from

private theorem get (c : Bool → Std.Usize) (pe : Bool) :
    (array c).index_usize (index pe) = ok (c pe) := by
  cases pe <;> rfl

private theorem set (c : Bool → Std.Usize) (pe : Bool) (i : Std.Usize) :
    (array c).set (index pe) i = array (Function.update c pe i) := by
  cases pe <;> rfl

private theorem elf (o : Origin) :
    ProgramDriver.Insts.CoreCmpPartialEqProgramDriver.eq (origin o) .Elf = ok (decide (o = .elf)) := by
  cases o <;> simp [origin, ProgramDriver.Insts.CoreCmpPartialEqProgramDriver.eq,
    Discriminant.read_discriminant, ProgramDriver.read_discriminant]

variable (read : Reader T R) (find : Searcher S)
  (o : Origin) (len : Std.Usize) (r : R) (s : S)

private theorem finished (pe : Bool) (prev : Option T) (i : Std.Usize) (c : Bool → Std.Usize)
    (stop : len.val ≤ i.val) :
    scan.choose_loop read find (origin o) len r s pe prev i (array c) = ok prev := by
  unfold scan.choose_loop
  rw [loop.eq_1]
  simp [scan.choose_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr stop]

private theorem skip (pe : Bool) (prev : Option T) (i j : Std.Usize) (c : Bool → Std.Usize)
    (go : i.val < len.val) (head : read.call r (driver (grammar o pe false), i) = ok (j, none)) :
    scan.choose_loop read find (origin o) len r s pe prev i (array c) =
    scan.choose_loop read find (origin o) len r s pe prev j (array c) := by
  unfold scan.choose_loop
  rw [loop.eq_1]
  simp [scan.choose_loop.body, UScalar.lt_equiv, go, base, head]

private theorem stay (pe : Bool) (prev : Option T) (i j : Std.Usize) (c : Bool → Std.Usize)
    (go : i.val < len.val) (a : Offer T)
    (head : read.call r (driver (grammar o pe false), i) = ok (j, some (encode a)))
    (same : a.pe = pe) :
    scan.choose_loop read find (origin o) len r s pe prev i (array c) =
    if o = .elf then ok a.name else
      scan.choose_loop read find (origin o) len r s a.pe a.name j (array c) := by
  subst pe
  unfold scan.choose_loop
  rw [loop.eq_1]
  simp [scan.choose_loop.body, UScalar.lt_equiv, go, base, head, encode, elf]
  split <;> simp_all

private theorem switch_grammar (pe : Bool) (prev : Option T) (i j : Std.Usize)
    (c : Bool → Std.Usize) (go : i.val < len.val) (a : Offer T)
    (head : read.call r (driver (grammar o pe false), i) = ok (j, some (encode a)))
    (different : a.pe ≠ pe) (success : Bool) (k : Std.Usize)
    (check : find.call s (driver (grammar o a.pe false), c a.pe, i) = ok (success, k)) :
    let later := array (Function.update c a.pe k)
    scan.choose_loop read find (origin o) len r s pe prev i (array c) =
    if success then
      if o = .elf then ok a.name else
        scan.choose_loop read find (origin o) len r s a.pe a.name j later
    else scan.choose_loop read find (origin o) len r s pe prev j later := by
  unfold scan.choose_loop
  rw [loop.eq_1]
  simp [scan.choose_loop.body, UScalar.lt_equiv, go, base, head, encode, different, lift,
    Std.Array.index_mut_usize, get, check, elf, set]
  cases success <;> simp
  split <;> simp_all


def Reads (p : Plan T) : Prop :=
  ∀ (g : Grammar) (i : Std.Usize), i.val < p.limit →
    ∃ (j : Std.Usize) (next : Option (Offer T)),
      p.read g i.val = (j.val, next) ∧ read.call r (driver g, i) = ok (j, next.map encode)

def Searches (p : Plan T) : Prop :=
  ∀ (g : Grammar) (i pos : Std.Usize), i.val < p.limit →
    Ready i.val p.limit (p.positions g) pos.val →
    ∃ success k, find.call s (driver g, pos, i) = ok (success, k) ∧
      (success = true ↔ i.val ∈ p.positions g) ∧ Ready i.val p.limit (p.positions g) k.val

private def Valid (p : Plan T) (o : Origin) (i : Std.Usize) (c : Bool → Std.Usize) : Prop :=
  ∀ pe, Ready i.val p.limit (p.positions (grammar o pe false)) (c pe).val

/-- The mutable winner represents the prefix already seen. Both cached
indices can still answer any query from the current position onwards. -/
private theorem run (p : Plan T) (size : len.val = p.limit)
    (reads : Reads read r p) (searches : Searches find s p)
    (i : Std.Usize) (pe : Bool) (prev : Option T) (c : Bool → Std.Usize)
    (valid : Valid p o i c) (fuel : Nat) (enough : p.limit ≤ i.val + fuel) :
    scan.choose_loop read find (origin o) len r s pe prev i (array c) =
    ok (result o prev (history p o pe i)) := by
  induction fuel generalizing i pe prev c with
  | zero =>
    rw [finished read find o len r s pe prev i c (by omega), history, dite_eq_right (by omega)]
    unfold result
    split <;> rfl
  | succ fuel ih =>
    by_cases go : i.val < p.limit
    case neg =>
      rw [finished read find o len r s pe prev i c (by omega), history, dite_eq_right go]
      unfold result
      split <;> rfl
    have running : i.val < len.val := by omega
    obtain ⟨j, next, spec, call⟩ := reads (grammar o pe false) i go
    have step := p.progress (grammar o pe false) i.val go
    rw [spec] at step
    have lt : i.val < j.val := step.1
    have budget : p.limit ≤ j.val + fuel := by omega
    have later : Valid p o j c := fun d => (valid d).later lt.le
    cases next with
    | none =>
      rw [skip read find o len r s pe prev i j c running call, ih j pe prev c later budget]
      conv_rhs => rw [history, dite_eq_left go, spec]
      rfl
    | some a =>
      by_cases same : a.pe = pe
      · rw [stay read find o len r s pe prev i j c running a call same,
          keep p o pe i a j go spec (.inl same), cons, ih j _ _ c later budget]
        split <;> rfl
      obtain ⟨success, k, query, cuts, fresh⟩ :=
        searches (grammar o a.pe false) i (c a.pe) go (valid a.pe)
      have updated : Valid p o j (Function.update c a.pe k) := by
        intro d
        by_cases h : d = a.pe
        · subst d; rw [Function.update_self]; exact fresh.later lt.le
        · rw [Function.update_of_ne h]; exact later d
      rw [switch_grammar read find o len r s pe prev i j c running a call same success k query]
      cases success
      · rw [veto p o pe i a j go spec same (fun h => Bool.false_ne_true (cuts.mpr h))]
        exact ih j _ _ _ updated budget
      · rw [keep p o pe i a j go spec (.inr (cuts.mp rfl)), cons, ite_eq_left (rfl : true = true)]
        split
        · rfl
        · exact ih j _ _ _ updated budget

/-- For all input lengths and deterministic callback implementations
satisfying these two contracts, the extracted loop terminates and returns
the first eligible name for ELF, the last one for the other drivers. -/
theorem winner (p : Plan T) (size : len.val = p.limit) (zero : ∀ g, 0 ∈ p.positions g)
    (reads : Reads read r p) (searches : Searches find s p) (fallback : Bool) :
    scan.choose read find (origin o) len fallback r s =
    ok (result o none (history p o fallback 0)) := by
  have valid : Valid p o 0#usize (fun _ => 0#usize) :=
    fun _ => ⟨Nat.zero_le _, .inl (zero _), fun _ _ _ => Nat.zero_le _⟩
  exact run read find o len r s p size reads searches 0#usize fallback none _ valid p.limit (by simp)


/-- Instantiate the destination search with the actual iterator and
seek loop. Only the group reader and the arities are supplied here.
Different grammars may give completely different partitions. -/
theorem argv {σ : Type} [scan.Arity σ]
    (p : Plan T) (size : len.val = p.limit) (reads : Reads read r p) (fallback : Bool)
    (ws : List String) (word : String → Str) (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (args : Slice Str) (full : args.val = ws.map word) (length : args.val.length = p.limit)
    (arity : Grammar → Arity)
    (tables : ∀ (g : Grammar) (x : String) (y : Option String), ∃ n : Std.Usize,
      scan.operand_count (driver g) (word x) (y.map word) = ok n ∧ n.val = arity g x y)
    (positions : ∀ g, p.positions g = cuts 0 (split (arity g) ws).options)
    (query : ∀ (d : Driver) (start target : Std.Usize),
      find.call s (d, start, target) = scan.Options.seek args d start target) :
    scan.choose read find (origin o) len fallback r s =
    ok (result o none (history p o fallback 0)) := by
  apply winner read find o len r s p size _ reads _ fallback
  · intro g; rw [positions]; apply initial
  · intro g i pos bound ready
    rw [← length, positions] at ready
    simp only [query, ← length, positions]
    exact seek_again word (arity g) sep _ (tables g) args ws full i (by omega) pos ready

end CliChoice.Extracted
