import DriverRefusalWeakReference

/-! A row-local gate for the synthetic-bound case. Use the original
diagnostic and the original adapter. Row decoding remains independent. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Contents places spelling nameAt)
open bald_resolve_assign (Tabled At Three)
open Relr.Elf.Objects (FileInfo)
open bald_undefined_diagnose DriverDiagLive
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {α δ ρ σ : Type} [SharedTypes.Foreign α] [bald_undefined_diagnose.Foreign δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : Job δ}
open DriverDiagnosticRoom DriverProductionMissing

/-- Cross-extraction policy fields. Script and ignore operands have
no counterpart in bind::Rules. -/
structure Policy (r : bald_resolve_bind_undefined.bind.Rules) (j : Job δ) : Prop where
  gnu : j.args.ld_lld = r.symbols.ld_lld
  final : j.args.relocatable = r.relocatable
  action : j.args.undef_action = match r.undef_action with
    | .Fail => .Fail | .ReportOnly => .ReportOnly | .Warn => .Warn
  policy : j.args.unresolved = match r.unresolved with
    | .Default => .Default | .ReportAll => .ReportAll | .IgnoreAll => .IgnoreAll
    | .IgnoreInObjectFiles => .IgnoreInObjectFiles | .IgnoreInSharedLibs => .IgnoreInSharedLibs
  script : j.args.script = none
  ignored : j.args.ignore_unresolved.val = []

theorem Policy.strict {r} (same : Policy r j) (gnu : r.symbols.ld_lld = false)
    (final : r.relocatable = false) (fail : r.undef_action = .Fail)
    (normal : r.unresolved = .Default) : Strict j.args := by
  refine ⟨same.gnu.trans gnu,same.final.trans final,same.script,?_,?_,?_⟩
  · rw [same.action,fail]
  · rw [same.policy,normal]
  · refine Slice.ext _ _ ?_
    exact same.ignored

structure Boundary (j : Job δ) (f i : Nat) extends Flag j f i where
  strict : Strict j.args
  prefixOK : checkedPrefix j.res = true
  few : j.res.globals.val.length < 2^32
  files : j.args.files.val.length ≤ 2^32

variable [Calls δ] {f i : Nat} {rows : bald_input_types.ObjectFile (σ := δ) → Nat → List bald_elf_abi.Rela}

theorem Boundary.error (h : Boundary j f i) (site : PC32 h.ref rows)
    (host : Std.Usize.max = 2^64 - 1)
    (decoded : ∀ obj ∈ j.args.files.val, Decoded obj (rows obj))
    (extra : Beyond h.ref.source.obj)
    (small : ∀ obj ∈ j.args.files.val, fileCount rows obj < 2^32)
    (ran : j.Returns) : ∃ e, observe (some j) = .returned (.error e) := by
  obtain ⟨g,here,rank,undef,_,strong⟩ := h.chosen
  obtain ⟨result,after,back,run⟩ := ran
  obtain ⟨e,rfl⟩ := serialRefused h.strict.gnu h.strict.final run host h.few h.files decoded small
    h.prefixOK here rank undef (by intro zero; rw [zero] at strong; exact absurd strong (by decide))
    (policy h.strict g) (used h.strict site (decoded _ (List.mem_of_getElem? h.ref.source.atFile)) extra)
  exact ⟨e,(error_iff j e).mpr ⟨after,back,run⟩⟩

/-- No accepting fallback, site decoder or outer completion is inferred. -/
theorem Boundary.root {a : Between} {c : LinkRoutes.Calls (stages a α).types}
    {x : LinkRoutes.Program (stages a α).types}
    {pick : BaldStage.Program α → Option (Job δ)} {fs : CoreLink.Files} {xs : List String}
    (sel : LinkRoutes.Stage.inputs c fs xs = some x) (found : pick (program x) = some j)
    (h : Boundary j f i) (site : PC32 h.ref rows)
    (host : Std.Usize.max = 2^64 - 1)
    (decoded : ∀ obj ∈ j.args.files.val, Decoded obj (rows obj))
    (extra : Beyond h.ref.source.obj)
    (small : ∀ obj ∈ j.args.files.val, fileCount rows obj < 2^32)
    (ran : j.Returns) :
    let adapter := fromRoot (i := a) pick
    let calls := connect c adapter
    (∃ e, run c adapter x = .error (some e)) ∧
      calls.undefined x.settings x.files x.binding x.live = none ∧ (driven calls).link fs xs = none := by
  obtain ⟨e,err⟩ := h.error site host decoded extra small ran
  have bad : run c (fromRoot pick) x = .error (some e) :=
    (rustError found e).mpr ((error_iff j e).mp err)
  exact ⟨⟨e,bad⟩,reachedError (run := run c (fromRoot pick)) sel ⟨some e,bad⟩⟩

#print axioms Policy.strict
#print axioms Boundary.error
#print axioms Boundary.root
end LinkReference.Equivalence.DriverRefusalWeak
