import DriverPostPolicy
import DriverPostPolicyArgs
import DriverPostPolicyMoves

/-! Compile next to the elf-partial-policy translation and the five
control programs. Keep the correspondence to the Rust parser explicit.
The file vector here begins after CTF. The resolution begins at the
successful return to block 436. No equality across resolution or ICF
is asserted. -/
namespace DriverPostPolicy
open Aeneas Aeneas.Std Result bald_elf_partial_policy bald_elf_partial_policy.bald_args_elf
open Control_bald_elf_partial_policy
open LinkReference.Equivalence.DriverRouteEvidence.Witness (j1 src)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable {σ : Type} [Foreign σ]

/-- The output request and export field, read at the actual LinkArgs
boundary. The reference interpreter and Rust parser are distinct. -/
structure Projects (a : LinkArgs (σ := σ)) : Prop where
  gnu : j1.options.flavor = some .gnu → a.elf.linking.ld_lld = false
  kind : j1.kind = .executable →
    OutputKind.resolve false false j1.finish.relocatable = ok (some a.elf.output_kind)
  exports : a.elf.dynamic.version_exports_section = j1.finish.exports
  dependencies : a.common.dependency_file.isSome = j1.dependencies.isSome
  script : LinkEvaluate.go j1.read LinkShared.Run.files = .ok (src,none) → a.elf.script.script_sections = none

theorem selectors {a : LinkArgs (σ := σ)} (h : Projects a) :
    a.elf.linking.ld_lld = false ∧ a.elf.output_kind = .Executable ∧
    a.elf.dynamic.version_exports_section = none ∧ a.common.dependency_file.isSome = false ∧
    a.elf.script.script_sections = none := by
  obtain ⟨_,_,read,gnu,kind,rel,ex,deps⟩ := LinkReference.Equivalence.DriverPostPolicy.command
  have k := h.kind kind
  rw [rel, (defaults (σ := σ)).1] at k
  exact ⟨h.gnu gnu, Option.some.inj (Result.ok_injective k.symm), h.exports.trans ex, by rw [h.dependencies,deps]; rfl, h.script read⟩

/-- Every seed admits these projections. Obtain the dynamic options from
the translated Rust default rather than postulating a successful call. -/
theorem inhabited (seed : LinkArgs (σ := σ)) :
    ∃ a : LinkArgs (σ := σ), Projects a ∧
      DynamicArgs.Insts.CoreDefaultDefault.default = ok a.elf.dynamic := by
  obtain ⟨kind,d,hd,ex,_⟩ := defaults (σ := σ)
  obtain ⟨_,_,_,_,_,rel,e,deps⟩ := LinkReference.Equivalence.DriverPostPolicy.command
  refine ⟨{ common := {seed.common with dependency_file := none}
            elf := {seed.elf with
              output_kind := .Executable, dynamic := d,
              linking := {seed.elf.linking with ld_lld := false},
              script := {seed.elf.script with script_sections := none}} },
    ⟨fun _ => rfl, fun _ => ?_, ex.trans e.symm, ?_, fun _ => rfl⟩, hd⟩
  · rw [rel]; exact kind
  · rw [deps]; rfl

/-- The None branch of as_ref/filter, for any implementation of the
closure, plus the complete callee trace. Its only operand roots are
_2 (shared args) and temporaries. There is no use of _3 (files). -/
theorem filtered {P : Type} (pred : core.ops.function.FnOnce P String Bool) (p : P)
    (a : ElfArgs (σ := σ)) (h : a.dynamic.version_exports_section = none) :
    (do let x ← core.option.Option.as_ref a.dynamic.version_exports_section
        core.option.Option.filter pred x p) = ok none ∧
    walk fn_exports data_fn_exports 6 0 [absent "_6"] =
      some (exportsReads ++ noChange "bald_args_elf::ElfArgs", none) := by
  refine ⟨?_, noExports⟩
  rw [h]
  simp [core.option.Option.as_ref, core.option.Option.filter]

/-- Interpret exactly the read-only trace ending in Ok(None). Reject
any additional write or call. Rejoin the unconsumed slice using the
backward function from Vec::deref_mut. -/
def readOnly {F : Type} (t : Trace) (files : alloc.vec.Vec F) :
    Option (Option (ElfArgs (σ := σ)) × alloc.vec.Vec F) := do
  let (ws, none) ← t | none
  guard (ws = exportsReads ++ noChange "bald_args_elf::ElfArgs")
  let (s, back) := alloc.vec.Vec.deref_mut files
  return (none, back s)

theorem kept {F : Type} (files : alloc.vec.Vec F) :
    readOnly (σ := σ) (walk fn_exports data_fn_exports 6 0 [absent "_6"]) files =
      some (none,files) := by
  rw [noExports]
  unfold readOnly
  simp [alloc.vec.Vec.deref_mut]

/-- These are the caller's map and unwrap_or after the Continue payload,
with any closure capturing the common options. -/
theorem fallback {P : Type} (mk : core.ops.function.FnOnce P (ElfArgs (σ := σ)) (LinkArgs (σ := σ)))
    (p : P) (a : LinkArgs (σ := σ)) :
    (do let x ← core.option.Option.as_ref (none : Option (ElfArgs (σ := σ)))
        let localArgs ← core.option.Option.map mk x p
        let y ← core.option.Option.as_ref localArgs
        ok (core.option.Option.unwrap_or y a)) = ok a := by
  simp [core.option.Option.as_ref, core.option.Option.map]

abbrev Names := alloc.vec.Vec (Slice Std.U8)

/-- Interpret the two destinations in the exact ordered store trace.
The two source values come from evaluating its moves, including the
tuple projections. -/
def afterStores (r : bald_resolve_types.Resolution (σ := σ)) (defs versions : Names) :=
  (written (caller 9 451 []) defs versions).map fun pair =>
    {r with lazy_definitions := pair.1, lazy_default_versions := pair.2}

theorem resolution [Calls σ] (a : LinkArgs (σ := σ)) (k : a.elf.output_kind ≠ .Relocatable)
    (r : bald_resolve_types.Resolution (σ := σ)) (u : Slice (bald_script_name.Name (σ := σ)))
    (arch : bald_elf_types.Arch) (defs versions : Names) :
    validate a r u arch = ok (.Ok ()) ∧
    caller 9 451 [] = some (assignments, some 460) ∧
    ∃ next, afterStores r defs versions = some next ∧
      next.lazy_definitions = defs ∧ next.lazy_default_versions = versions ∧
      next.globals = r.globals ∧ next.file_globals = r.file_globals ∧
      caller 4 460 [] = some (handoff, some 464) := by
  refine ⟨validateFinal a r u arch k, stores, ?_⟩
  unfold afterStores
  rw [installed]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,shared⟩

/-- The two caller boundaries for the command witness. There is no
premise about what either policy call returns, or about any writes.
The operand values between the two windows are the shared LinkArgs
and the resolution just returned by the resolution stage. -/
theorem direct [Calls σ] {a : LinkArgs (σ := σ)} (h : Projects a)
    {F P C : Type} (files : alloc.vec.Vec F) (pred : core.ops.function.FnOnce P String Bool) (p : P)
    (mk : core.ops.function.FnOnce C (ElfArgs (σ := σ)) (LinkArgs (σ := σ))) (c : C)
    (r : bald_resolve_types.Resolution (σ := σ)) (u : Slice (bald_script_name.Name (σ := σ)))
    (defs versions : Names) :
    a.elf.linking.ld_lld = false ∧ a.elf.script.script_sections = none ∧
    caller 10 28 [continued "_104"] = some (versionSite, some 38) ∧
    (do let x ← core.option.Option.as_ref a.elf.dynamic.version_exports_section
        core.option.Option.filter pred x p) = ok none ∧
    (∃ payload, readOnly (σ := σ) (walk fn_exports data_fn_exports 6 0 [absent "_6"]) files =
        some (payload, files) ∧ payload = none ∧
      (do let x ← core.option.Option.as_ref payload
          let localArgs ← core.option.Option.map mk x c
          let y ← core.option.Option.as_ref localArgs
          ok (core.option.Option.unwrap_or y a)) = ok a) ∧
    validate a r u .X86_64 = ok (.Ok ()) ∧
    caller 12 436 [continued (slot 605), continued (slot 819),
      bit (slot 832) a.common.dependency_file.isSome] = some (validationSite, some 451) ∧
    ∃ next, afterStores r defs versions = some next ∧
      next.lazy_definitions = defs ∧ next.lazy_default_versions = versions ∧
      next.globals = r.globals ∧ next.file_globals = r.file_globals ∧
      caller 4 460 [] = some (handoff, some 464) := by
  obtain ⟨gnu,k,e,d,s⟩ := selectors h
  obtain ⟨v,_,post⟩ := resolution a (by rw [k]; intro eq; cases eq) r u .X86_64 defs versions
  exact ⟨gnu,s,version,(filtered pred p a.elf e).1,⟨none,kept files,rfl,fallback mk c a⟩,
    v,by rw [d]; exact validation,post⟩

#print axioms selectors
#print axioms direct
#print axioms inhabited
#print axioms filtered
#print axioms kept
#print axioms fallback
#print axioms resolution
end DriverPostPolicy
