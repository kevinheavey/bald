import DriverPreFinishProof
import Args

/-! Interpretation of the MIR columns on the matching ELF Args translation. -/
namespace DriverPreFinish
open Aeneas Aeneas.Std bald_args
variable {σ : Type} [Foreign σ]

abbrev State (σ : Type) [Foreign σ] := bald_args_state.ParseState (σ := σ)

/-- The ELF catalog erases PeArgs and Deferred. Measure PeArgs.105 (lld_link)
and whether Deferred.0 is empty at this call, independently of all the
other arguments. The latter is the Vec observation at deferred bb0. -/
structure Observe (σ : Type) [Foreign σ] where
  lldLink : bald_args_pe.PeArgs (σ := σ) → Bool
  empty : bald_args_last_wins.Deferred (σ := σ) → Bool

def request (o : Option bald_args_state.ordering.OrderFile) : Nat :=
  match o with
  | none => 0
  | some (.Symbols _) => 1
  | some (.CallGraph _) => 2
  | some .Conflict => 3

def bytes (p : std.path.PathBuf) : Bytes := p.map (fun b => b.val.toUInt8)

open bald_balanced_order_types

def balance (b : BalancedOrder (σ := σ)) : Balance where
  sectionsEmpty := b.sections.val.isEmpty
  restDefault := (match b.compression with | .None => true | _ => false) &&
    !b.startup && !b.startup_compression && !b.verbose && b.traces.isNone

def blank : BalancedOrder (σ := σ) := ⟨.None,alloc.vec.Vec.new _,false,false,false,none⟩

theorem default_blank : BalancedOrder.Insts.CoreDefaultDefault.default (σ := σ) = .ok blank := by
  simp [BalancedOrder.Insts.CoreDefaultDefault.default,Compression.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,blank]

#print axioms default_blank

theorem balance_blank {b : BalancedOrder (σ := σ)} (h : balance b = unbalanced) : b = blank := by
  obtain ⟨kind,sections,startup,compression,verbose,traces⟩ := b
  have empty : sections = alloc.vec.Vec.new _ := by
    apply alloc.vec.Vec.ext
    have e : sections.val.isEmpty = true := congrArg Balance.sectionsEmpty h
    simpa using e
  subst sections
  cases kind <;> simp [balance,unbalanced] at h
  simp_all [blank]

#print axioms balance_blank

def project (obs : Observe σ) (s : State σ) : Columns where
  output := bytes s.common.args.output
  hash := s.common.aux_hash.val.toUInt64
  peLink := obs.lldLink s.pe
  ld64 := s.macho.ld64_syntax
  outputOption := s.macho.output_option.isSome
  emulation := s.optimization.args.emulation.isSome
  format := s.common.information.print_output_format
  verbose := s.elf_link.args.verbose
  version := s.common.print_version
  filterEmpty := s.elf_dynamic.args.filter.val.isEmpty
  auxEmpty := s.elf_dynamic.args.auxiliary.val.isEmpty
  requested := s.elf_link.args.incremental_requested
  stack := s.pe_size_errors.stack.isSome
  heap := s.pe_size_errors.heap.isSome
  deferredEmpty := obs.empty s.last_wins
  order := request s.common.orders.elf
  machEmpty := s.common.orders.macho.val.isEmpty
  pending := balance s.common.orders.balanced
  installed := balance s.optimization.args.balanced_order
  profile := s.common.orders.temporal_profile.isSome

/-- The projection starts at bb195, with _281 Ok, _11 true, _46 Gnu.
The preceding worker supplies these post-finish_options fields. -/
structure Direct (obs : Observe σ) (s : State σ) : Prop where
  mode : s.common.mode = .Gnu (.Executable false)
  explicit : s.common.args.output_explicit = true
  fields : project obs s = direct s.common.aux_hash.val.toUInt64

/-- Reinsert the output PathBuf and the effects of the two Option::take
operations in SizeErrors, Requests::take and Orders::take_macho.
The ELF path takes the pending balance and absent temporal profile,
then overwrites the optimization settings with the full pending value. The
no-emulation path has no hash write. A successful Deferred::finish
on the empty Vec does not remove anything. -/
def updated (s : State σ) (p : std.path.PathBuf) : State σ :=
  { s with
    common.args.output := p
    common.orders.balanced := blank
    common.orders.temporal_profile := none
    optimization.args.balanced_order := s.common.orders.balanced
    common.orders.elf := none
    common.orders.macho := alloc.vec.Vec.new _
    pe_size_errors := ⟨none,none⟩ }

/-- The PathBuf representation is related by exact byte equality. -/
def Reaches (obs : Observe σ) (s : State σ) (env : Env) (t : State σ) : Prop :=
  s.common.mode = .Gnu (.Executable false) ∧
  ∃ x p, run (project obs s) env = some (.next x) ∧
    bytes p = x.output ∧ t = updated s p

theorem Direct.out {obs : Observe σ} {s : State σ} (d : Direct obs s) :
    bytes s.common.args.output = [111,117,116] :=
  congrArg Columns.output d.fields

theorem Direct.noRead {obs : Observe σ} {s : State σ} (d : Direct obs s) :
    elfOrder (request s.common.orders.elf) = some true ∧
    machoOrder s.common.orders.macho.val.isEmpty = some true :=
  (orderNoRead _ _).mpr ⟨congrArg Columns.order d.fields,congrArg Columns.machEmpty d.fields⟩

theorem Direct.next {obs : Observe σ} {s : State σ} (d : Direct obs s)
    {env : Env} (valid : env = none ∨ env = some [48] ∨ env = some [49]) :
    Reaches obs s env (updated s s.common.args.output) := by
  refine ⟨d.mode,direct s.common.aux_hash.val.toUInt64,s.common.args.output,?_,d.out,rfl⟩
  rw [d.fields,continuation,ite_eq_left valid]

theorem Direct.invalid {obs : Observe σ} {s : State σ} (d : Direct obs s)
    {env : Env} (bad : ¬(env = none ∨ env = some [48] ∨ env = some [49])) :
    run (project obs s) env = some (.error .incremental) := by
  rw [d.fields,continuation,ite_eq_right bad]

#print axioms Direct.out
#print axioms Direct.noRead
#print axioms Direct.next
#print axioms Direct.invalid
private theorem noRequest {r : Option bald_args_state.ordering.OrderFile}
    (h : request r = 0) : r = none := by
  cases r with
  | none => rfl
  | some o => cases o <;> contradiction

/-- The takes and the ELF balance assignment preserve the direct state. -/
theorem Direct.unchanged {obs : Observe σ} {s : State σ} (d : Direct obs s) :
    updated s s.common.args.output = s := by
  have elf : s.common.orders.elf = (none : Option bald_args_state.ordering.OrderFile) :=
    noRequest (congrArg Columns.order d.fields)
  have mach : s.common.orders.macho = alloc.vec.Vec.new _ := by
    apply alloc.vec.Vec.ext
    have h : s.common.orders.macho.val.isEmpty = true := congrArg Columns.machEmpty d.fields
    simpa using h
  have stack : s.pe_size_errors.stack.isSome = false := congrArg Columns.stack d.fields
  have heap : s.pe_size_errors.heap.isSome = false := congrArg Columns.heap d.fields
  have errors : s.pe_size_errors = ⟨none,none⟩ := by
    generalize s.pe_size_errors = e at stack heap ⊢
    obtain ⟨a,b⟩ := e
    cases a <;> cases b <;> first | rfl | contradiction
  have pending : s.common.orders.balanced = blank := balance_blank (congrArg Columns.pending d.fields)
  have installed : s.optimization.args.balanced_order = blank :=
    balance_blank (congrArg Columns.installed d.fields)
  have profile : s.common.orders.temporal_profile = none := by
    have h : s.common.orders.temporal_profile.isSome = false := congrArg Columns.profile d.fields
    simpa using h
  unfold updated
  rw [← elf,← mach,← errors,← profile,pending.trans installed.symm,← pending]

theorem Direct.same {obs : Observe σ} {s : State σ} (d : Direct obs s)
    {env : Env} (valid : env = none ∨ env = some [48] ∨ env = some [49]) :
    Reaches obs s env s := by
  have h := d.next valid
  rwa [d.unchanged] at h

/-- Changing just the filter vector triggers the real GNU error, for
any other direct input columns and any environment. -/
theorem Direct.filter {obs : Observe σ} {s : State σ} (d : Direct obs s)
    (v : alloc.vec.Vec String) (ne : v.val ≠ []) (env : Env) :
    run (project obs { s with elf_dynamic.args.filter := v }) env = some (.error .filter) := by
  have eq : project obs { s with elf_dynamic.args.filter := v } =
      { project obs s with filterEmpty := v.val.isEmpty } := rfl
  have empty : v.val.isEmpty = false := by simpa using ne
  rw [eq,d.fields,empty]
  exact (rejectFiltees _ env true).1

#print axioms Direct.unchanged
#print axioms Direct.same
#print axioms Direct.filter
end DriverPreFinish
