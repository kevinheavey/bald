import MachoSymtabEvents

/-! A forwarded debug map keeps the size of a function exactly if it keeps the function. -/
open Aeneas Aeneas.Std Result bald_macho_symtab_events
namespace DebugMapSizes

set_option linter.unusedSimpArgs false

abbrev Symbol := bald_macho_types.Nlist64

abbrev Place (E : Type) := core.result.Result (Option (Std.U8 × Std.U64)) E

/-- A callback which gives `r`, or fails if `r` does. -/
def once (T : Type) : core.ops.function.FnOnce (Result T) Unit T := ⟨fun r _ => r⟩

/-- One N_FUN record: a function which another has replaced, a function with its label and the result of its translation, or a size. -/
inductive Row (E : Type)
  | folded (symbol : Symbol)
  | function (symbol : Symbol) (label : Name) (place : Place E)
  | size (symbol : Symbol) (label : Name)

/-- Forward one record. Callbacks which should not be needed fail. -/
def Row.forward {E : Type} (state : FunctionStabs) : Row E → Result (core.result.Result (Option Event) E × FunctionStabs)
  | .folded symbol => FunctionStabs.forward (once Bool) (once Name) (once (Place E)) state symbol false (ok true) (fail .panic) (fail .panic)
  | .function symbol label place => FunctionStabs.forward (once Bool) (once Name) (once (Place E)) state symbol false (ok false) (ok label) (ok place)
  | .size symbol label => FunctionStabs.forward (once Bool) (once Name) (once (Place E)) state symbol true (fail .panic)
      (if state.omitted then fail .panic else ok label) (fail .panic)

/-- Forward records until a translation fails. -/
def stream {E : Type} (state : FunctionStabs) : List (Row E) → Result (List Event × Option E)
  | [] => ok ([],none)
  | row :: rows => do
    let (r,state) ← row.forward state
    match r with
    | .Err e => ok ([],some e)
    | .Ok event => do
      let (events,error) ← stream state rows
      ok (event.toList ++ events,error)

/-- Whether the last function up to `row` has no row of its own. -/
def Row.gone {E : Type} (before : Bool) : Row E → Bool
  | .function _ _ (.Ok (some _)) => false
  | .size _ _ => before
  | _ => true

/-- What one record becomes. -/
def Row.event {E : Type} (gone : Bool) : Row E → Option Event
  | .function symbol label (.Ok (some (sect,value))) => some (.Symbol label symbol.n_type sect symbol.n_desc value)
  | .function _ label _ => some (.Intern label)
  | .folded _ => none
  | .size symbol label => if gone then none else some (.Symbol label symbol.n_type symbol.n_sect symbol.n_desc symbol.n_value)

def Row.error {E : Type} : Row E → Option E
  | .function _ _ (.Err e) => some e
  | _ => none

def expected {E : Type} (gone : Bool) : List (Row E) → List Event × Option E
  | [] => ([],none)
  | row :: rows =>
    match row.error with
    | some e => ([],some e)
    | none => ((row.event gone).toList ++ (expected (row.gone gone) rows).1,(expected (row.gone gone) rows).2)

theorem step {E : Type} (state : FunctionStabs) (row : Row E) :
    (∃ e s, row.error = some e ∧ row.forward state = ok (.Err e,s)) ∨
    (row.error = none ∧ row.forward state = ok (.Ok (row.event state.omitted),⟨row.gone state.omitted⟩)) := by
  obtain ⟨omitted⟩ := state
  rcases row with symbol | ⟨symbol,label,(_ | ⟨sect,value⟩) | e⟩ | ⟨symbol,label⟩
  · refine .inr ⟨rfl,?_⟩
    simp [Row.forward,Row.event,Row.gone,FunctionStabs.forward,once]
  · refine .inr ⟨rfl,?_⟩
    simp [Row.forward,Row.event,Row.gone,FunctionStabs.forward,once,core.result.Result.Insts.CoreOpsTry.branch]
  · refine .inr ⟨rfl,?_⟩
    simp [Row.forward,Row.event,Row.gone,FunctionStabs.forward,once,core.result.Result.Insts.CoreOpsTry.branch]
  · refine .inl ⟨e,⟨false⟩,rfl,?_⟩
    simp [Row.forward,FunctionStabs.forward,once,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · refine .inr ⟨rfl,?_⟩
    cases omitted <;> simp [Row.forward,Row.event,Row.gone,FunctionStabs.forward,once]

/-- For any records from either state, each function that is folded, stripped or kept, and each size, gives exactly its event.
The records end at the first translation error, and no callback is called without need. -/
theorem stream_exact {E : Type} (rows : List (Row E)) (state : FunctionStabs) : stream state rows = ok (expected state.omitted rows) := by
  induction rows generalizing state with
  | nil => rfl
  | cons row rows ih =>
    rw [stream,expected]
    rcases step state row with ⟨e,s,error,run⟩ | ⟨error,run⟩
    · simp only [run,error,bind_ok,bind_tc_ok]; rfl
    · simp only [run,error,bind_ok,bind_tc_ok,ih]; rfl

theorem sizes_only {E : Type} (gone : Bool) (sizes : List (Symbol × Name)) :
    expected gone (sizes.map fun s => (.size s.1 s.2 : Row E)) =
      (if gone then [] else sizes.map fun s => Event.Symbol s.2 s.1.n_type s.1.n_sect s.1.n_desc s.1.n_value,none) := by
  induction sizes with
  | nil => cases gone <;> rfl
  | cons s sizes ih => cases gone <;> simp_all [expected,Row.error,Row.event,Row.gone]

/-- The sizes that follow a function are kept if and only if it has a row, whatever came before. -/
theorem sizes_follow {E : Type} (state : FunctionStabs) (function : Row E) (named : ∀ symbol label, function ≠ .size symbol label)
    (clean : function.error = none) (sizes : List (Symbol × Name)) :
    stream state (function :: sizes.map fun s => (.size s.1 s.2 : Row E)) =
      ok ((function.event state.omitted).toList ++ (match function with
        | .function _ _ (.Ok (some _)) => sizes.map fun s => Event.Symbol s.2 s.1.n_type s.1.n_sect s.1.n_desc s.1.n_value
        | _ => []),none) := by
  rw [stream_exact]
  rcases function with symbol | ⟨symbol,label,(_ | ⟨sect,value⟩) | e⟩ | ⟨symbol,label⟩
  · simp [expected,Row.error,Row.gone,sizes_only]
  · simp [expected,Row.error,Row.gone,sizes_only]
  · simp [expected,Row.error,Row.gone,sizes_only]
  · cases clean
  · exact absurd rfl (named symbol label)

#print axioms stream_exact
#print axioms sizes_follow

end DebugMapSizes
