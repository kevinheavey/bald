import ArgsPe

/-! The entry point of a PE link after any `/ENTRY`, `/NOENTRY` and MinGW `-e` options. -/
open Aeneas Aeneas.Std Result bald_args_pe
namespace PeEntry
set_option linter.unusedSimpArgs false

/-- An option about the entry point. -/
inductive Event where
  | entry (text : Str)
  | noEntry
  | mingw (text : Str)

def Event.apply (r : entry.Request) : Event → Result entry.Request
  | .entry text => entry.Request.coff_name r text
  | .noEntry => entry.Request.omit r
  | .mingw text => entry.Request.mingw_name r text

abbrev empty (s : Str) : Bool := (Slice.val s).isEmpty

/-- MinGW's empty text is `/NOENTRY`. -/
def Event.omits : Event → Bool
  | .noEntry => true
  | .mingw text => empty text
  | .entry _ => false

/-- A MinGW text starts again without an omission. -/
def Event.restores : Event → Bool
  | .mingw text => !empty text
  | _ => false

/-- `/NOENTRY` leaves the question of a missing text open. -/
def Event.names : Event → Bool
  | .noEntry => false
  | _ => true

def Event.missing : Event → Bool
  | .entry text => empty text
  | _ => false

def Event.named : Event → Bool
  | .entry text => !empty text
  | _ => false

/-- The entry point is omitted by some option which no later MinGW text restores. -/
def omitted (history : List Event) : Bool := (history.reverse.takeWhile (!·.restores)).any Event.omits
/-- The last option with an operand is `/ENTRY:` without a text. -/
def missing (history : List Event) : Bool := (history.reverse.find? Event.names).any Event.missing
/-- The last option of all is `/ENTRY:` with a text. -/
def renamed (history : List Event) : Bool := history.getLast?.any Event.named

def state (history : List Event) : entry.Request :=
  if missing history then .MissingName (omitted history)
  else if omitted history then (if renamed history then .NamedAfterOmission else .Omitted) else .Enabled

theorem reaches (history : List Event) : history.foldlM Event.apply entry.Request.Enabled = ok (state history) := by
  induction history using List.reverseRecOn with
  | nil => rfl
  | append_singleton history e ih =>
    rw [List.foldlM_append,ih]
    have is_empty (s : Str) : core.str.Str.is_empty s = ok (empty s) := rfl
    have fact : ∀ e : Event, omitted (history ++ [e]) = (e.omits || !e.restores && omitted history) := by
      intro e
      simp only [omitted,List.reverse_append,List.reverse_singleton,List.singleton_append,List.takeWhile_cons]
      cases r : e.restores <;> cases e <;> simp_all [Event.omits,Event.restores]
    have fact2 : ∀ e : Event, missing (history ++ [e]) = (if e.names then e.missing else missing history) := by
      intro e
      simp only [missing,List.reverse_append,List.reverse_singleton,List.singleton_append,List.find?_cons]
      cases e.names <;> simp
    have fact3 : ∀ e : Event, renamed (history ++ [e]) = e.named := by simp [renamed]
    simp only [state,fact,fact2,fact3,bind_ok,List.foldlM_cons,List.foldlM_nil]
    cases missing history <;> cases omitted history <;> cases renamed history <;> rcases e with s | _ | s <;>
      (try cases h : empty s) <;>
      simp_all [Event.apply,Event.omits,Event.restores,Event.names,Event.missing,Event.named,entry.Request.coff_name,
        entry.Request.omit,entry.Request.mingw_name]

/-- What a link reads after any options: whether the header has no entry address, and whether a text is missing.
A native Microsoft link takes the last `/ENTRY` text even after `/NOENTRY`. -/
theorem entry_exact (history : List Event) (native : Bool) :
    ∃ s, (history.foldlM Event.apply entry.Request.Enabled >>= (entry.Request.resolve · native)) = ok s ∧
      entry.Selection.omitted s = ok (omitted history && !(native && renamed history)) ∧
      ((∃ e, entry.Selection.validate_name s = ok (.Err e)) ↔ missing history = true) ∧
      (entry.Selection.validate_name s = ok (.Ok ()) ↔ missing history = false) := by
  have exclusive : missing history = true → renamed history = false := by
    rcases List.eq_nil_or_concat history with rfl | ⟨h,e,rfl⟩
    · simp [renamed]
    · simp only [List.concat_eq_append,missing,renamed,List.reverse_append,List.reverse_singleton,List.singleton_append,List.find?_cons]
      cases e <;> simp [Event.names,Event.missing,Event.named]
  rw [reaches,bind_tc_ok]
  unfold state
  cases m : missing history <;> cases o : omitted history <;> cases n : renamed history <;> cases native <;>
    first
    | (refine ⟨_,rfl,?_⟩; simp [entry.Selection.omitted,entry.Selection.validate_name]; done)
    | simp [m,n] at exclusive

#print axioms entry_exact
end PeEntry
