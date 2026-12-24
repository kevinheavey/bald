import ArgsPeConflicts

/-! Which of lld-link's conflicting options and malformed sizes are reported, under any error limit. -/
open Aeneas Aeneas.Std Result bald_args_pe_conflicts
namespace PeConflicts
variable {σ : Type} [Foreign σ]

/-- The size error that counts: the one of `/stack`, then the one of `/heap`. -/
def size (sizes : bald_args_state.pe_sizes.SizeErrors) : Option anyhow.Error := sizes.stack.or sizes.heap

/-- The notice of each driver when a limit of one error leaves no room for the second. -/
def stopped (mingw : Bool) : Str :=
  if mingw then toStr "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"
  else toStr "too many errors emitted, stopping now (use /errorlimit:0 to see all errors)"

/-- A relocation conflict comes first and a size error follows it if the limit allows. An ordering conflict is
only reported without a size error. -/
def expected (conflict : Conflict) (error : Option anyhow.Error) (limit : Nat) (mingw : Bool) : Report :=
  match conflict, error with
  | .Relocation, none => .Single (.Text (toStr "/FIXED must not be specified with /DYNAMICBASE"))
  | .Relocation, some e => .RelocationThen (if limit = 1 then .Text (stopped mingw) else .Size e)
  | .Ordering, none => .Single (.Text (toStr "/order and /call-graph-order-file may not be used together"))
  | .Ordering, some e => .Single (.Size e)

theorem report_exact (conflict : Conflict) (sizes : bald_args_state.pe_sizes.SizeErrors) (limit : Std.Usize) (mingw : Bool) :
    ∃ left, Conflict.report conflict sizes limit mingw = ok (expected conflict (size sizes) limit.val mingw,left) := by
  have one : limit = 1#usize ↔ limit.val = 1 := by scalar_tac
  obtain ⟨stack,heap⟩ := sizes
  cases conflict <;> cases stack <;> cases heap <;> cases mingw <;> by_cases h : limit.val = 1 <;>
    simp [Conflict.report,bald_args_state.pe_sizes.SizeErrors.finish,core.option.Option.take,core.option.Option.or,size,expected,
      stopped,one,h,toStrChunks_eq,RELOCATION,ORDERING]

#print axioms report_exact
end PeConflicts
