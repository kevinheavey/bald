import DriverClashesBridge
import DriverReportExtractGuards
import DriverReportExtract

/-! Compile with the shared ResolveWalk. The receiver borrows one fixed
Inputs. Preserve the full error vector, including messages and old errors. -/
open Aeneas Aeneas.Std Result bald_resolve_walk bald_resolve_types region
open DriverReportExtract
namespace DriverClashesBridge.Production

variable {σ : Type} [Foreign σ]

def view (i : Inputs (σ := σ)) : View where
  lld := i.policy.lld_duplicates
  many := i.policy.allow_multiple_def
  files := i.files.val.map fun v =>
    ⟨v.first_global.val, v.gsym_meta.val.map fun m => m.flags.val,
      v.symbols.val.map fun x => (x.st_shndx.val,x.st_value.val)⟩

private theorem flags (i : Inputs (σ := σ)) (f j : Nat) :
    (view i).just f j = justSection i f j := by
  cases h : i.files.val[f]? with
  | none => simp [View.just,view,justSection,List.getElem?_map,h]
  | some v =>
    cases m : v.gsym_meta.val[j - v.first_global.val]? <;>
      simp [View.just,view,justSection,List.getElem?_map,h,m]

private theorem values (i : Inputs (σ := σ)) (f j : Nat) :
    (view i).absolute f j = absolute i f j := by
  cases h : i.files.val[f]? with
  | none => simp [View.absolute,view,absolute,List.getElem?_map,h]
  | some v =>
    cases m : v.symbols.val[j]? <;> simp [View.absolute,view,absolute,List.getElem?_map,h,m]

def definition : Source → Definition
  | .section a b => .Section ⟨a,b⟩
  | .common a b => .Common a b
  | .linkerDefined => .LinkerDefined
  | .absolute a b c d => .Absolute a b c d
  | .weakUndef => .WeakUndef
  | .deferredUndef => .DeferredUndef
  | .dynamic a b c d => .Dynamic a b c d
  | .discardedCommon a => .DiscardedCommon a

theorem guard_exact (i : Inputs (σ := σ)) (s : Source) (f j : Nat) :
    (view i).skip s f j = suppressed i (definition s) f j := by
  cases s <;> simp only [View.skip,definition,suppressed,flags,values]

def global (g : Row (bald_global_name.ShortBytes (σ := σ))) : Global (σ := σ) :=
  let lost := match g.lost with
    | .none => LostCopy.None
    | .strong => .Strong
    | .unique => .Unique
    | .weak => .Weak
  ⟨g.name,g.strong,definition g.source,g.rank,g.undefType,g.visibility,g.tls,lost,
    g.aliasVersion,g.variantCC,g.unique⟩

open _root_.bald_resolve_shard_state.bald_args_diagnostics (ResolveError)

def error (e : bald_args_diagnostics.ResolveError) : ResolveError :=
  ⟨e.message,match e.kind with
    | .Other => .Other
    | .Duplicate => .Duplicate
    | .TlsMismatch => .TlsMismatch
    | .UndefinedNonDefault => .UndefinedNonDefault
    | .UndefinedAlias => .UndefinedAlias⟩

def vector (v : alloc.vec.Vec bald_args_diagnostics.ResolveError) : alloc.vec.Vec ResolveError :=
  .from (v.val.map error) (by simp)

theorem push {v w : alloc.vec.Vec bald_args_diagnostics.ResolveError} {e}
    (okPush : alloc.vec.Vec.push v e = ok w) :
    alloc.vec.Vec.push (vector v) (error e) = ok (vector w) := by
  unfold alloc.vec.Vec.push at *
  dsimp only at okPush
  split at okPush
  · next h =>
    simp only [ok.injEq] at okPush
    subst w
    simp at h
    simp [vector,List.concat_eq_append,h]
  · simp at okPush

variable [Calls σ]

/-- Rebuild the borrow on entry. On the invariant subset this is the
original receiver, and every successful GNU return stays in the subset. -/
def reporter (i : Inputs (σ := σ)) :
    Reporter (view i) (bald_global_name.ShortBytes (σ := σ)) (Clashes (σ := σ)) where
  report c g f j u :=
    Clashes.Insts.Bald_resolve_walkReport.report {c with inputs := i} (global g) f j ⟨u⟩
  vector c := vector c.errors
  effect := by
    intro gnu c g f j u out ran
    have step := (gnu_push {c with inputs := i} (global g) f j ⟨u⟩ out gnu ran).2
    change (if suppressed i (definition g.source) f.val j.val then out.errors = c.errors
      else ∃ e : bald_args_diagnostics.ResolveError, e.kind = .Duplicate ∧
        alloc.vec.Vec.push c.errors e = ok out.errors) at step
    rw [guard_exact]
    by_cases h : suppressed i (definition g.source) f.val j.val = true
    · rw [ite_eq_left h] at step ⊢
      rw [step]
    · rw [ite_eq_right h] at step ⊢
      obtain ⟨e,kind,pushed⟩ := step
      exact ⟨error e,by simp [error,kind],push pushed⟩

theorem borrowed (c : Clashes (σ := σ)) (g : Row (bald_global_name.ShortBytes (σ := σ)))
    (f j : Std.Usize) (u : Bool) :
    (reporter c.inputs).report c g f j u =
      Clashes.Insts.Bald_resolve_walkReport.report c (global g) f j ⟨u⟩ := rfl

theorem preserved {i : Inputs (σ := σ)} {c out : Clashes (σ := σ)}
    {g : Row (bald_global_name.ShortBytes (σ := σ))} {f j : Std.Usize} {u : Bool}
    (gnu : i.policy.lld_duplicates = false) (run : (reporter i).report c g f j u = ok out) :
    out.inputs = i :=
  (gnu_push {c with inputs := i} (global g) f j ⟨u⟩ out gnu run).1

#print axioms guard_exact
#print axioms push
#print axioms reporter
#print axioms borrowed
#print axioms preserved
end DriverClashesBridge.Production
