import DriverPostMaterialPrepare
import DriverPostMaterialCaller

/-! The Resolution operand is literally the value returned by afterStores.
ObjectFile and SharedObject are the element types of the caller's vectors.
The storage projection and the two Vec dereferences supply the other
shared operands. The mutable receiver is the only returned loan. -/
namespace DriverPostMaterial
open Aeneas Aeneas.Std Result DriverPostPolicy bald_elf_partial_policy
open bald_args_elf
open LinkReference.Equivalence.DriverRouteEvidence.Witness (args)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def reports := args.any fun s => s == "--print-dependencies" || s == "-print-dependencies"

theorem noReport : reports = false := by decide +kernel

/-- Rust parser correspondence for the one additional selector. -/
structure Projected {σ : Type} [Foreign σ] (a : LinkArgs (σ := σ)) : Prop extends Projects a where
  diagnostic : a.elf.diagnostics.print_dependencies = reports

variable {σ : Type} [Foreign σ]

theorem possible (seed : LinkArgs (σ := σ)) : ∃ a : LinkArgs (σ := σ), Projected a := by
  obtain ⟨a,h,_⟩ := inhabited seed
  exact ⟨{a with elf.diagnostics.print_dependencies := reports}, ⟨h.gnu,h.kind,h.exports,h.dependencies,h.script⟩, rfl⟩

/-- Instantiate the opaque shared argument types of the callee with
the caller's types. No conversion or reconstruction of a resolution. -/
inductive Boundary (σ F D S A X Y : Type) where
  | tag

abbrev operands {F D S A X Y : Type} :
    bald_symbol_insertion_names.Foreign (Boundary σ F D S A X Y) :=
  ⟨D, S, F, A, bald_resolve_types.Resolution (σ := σ), X, Y⟩

/-- The inputs at the call are explicit. Identify the no-IR preparation
projection with the incoming PreparedLink field at the same GNU selector.
The intervening preparation and entry to finish remain a caller boundary.
Take the file vector at the policy cut and the successful resolution.
The early discard snapshot operand at bb178 need not equal the later one.
The two closure implementations are arbitrary, including failure. -/
theorem direct [Calls σ] {a : LinkArgs (σ := σ)} (h : Projected a)
    {F D S A P C X Y : Type}
    (files : alloc.vec.Vec F) (dsos : alloc.vec.Vec D) (par : A) (storage : S)
    (pred : core.ops.function.FnOnce P String Bool) (p : P)
    (mk : core.ops.function.FnOnce C (ElfArgs (σ := σ)) (LinkArgs (σ := σ))) (c : C)
    (r : bald_resolve_types.Resolution (σ := σ)) (u : Slice (bald_script_name.Name (σ := σ)))
    (defs versions : Names) {B R K : Type}
    (clone : core.ops.function.FnOnce B Unit B) (before : B)
    (plan : core.ops.function.FnOnce K Unit R) (capture : K) :
    let _projection : bald_symbol_insertion_names.Foreign (Boundary σ F D S A X Y) := operands
    ∀ [bald_symbol_insertion_names.Calls (Boundary σ F D S A X Y)],
    let ins := initial (σ := Boundary σ F D S A X Y)
    a.elf.linking.ld_lld = false ∧ a.elf.diagnostics.print_dependencies = false ∧
    preparedNames (σ := Boundary σ F D S A X Y) a.elf.linking.ld_lld = some (ok ins) ∧
    Aeneas.Control.Data.at? Control_bald_elf_finish.data_fn_finish 1 "_12" =
      some (.use (mov "_8.lld_symbol_names")) ∧
    run 1 178 [] = some (reportInit, some 179) ∧
    core.bool.Bool.then clone a.elf.diagnostics.print_dependencies before = ok none ∧
    validate a r u .X86_64 = ok (.Ok ()) ∧
    ∃ next, afterStores r defs versions = some next ∧
      next.globals = r.globals ∧ next.file_globals = r.file_globals ∧
      caller 4 460 [] = some (handoff, some 464) ∧
      bald_symbol_insertion_names.deferred.Insertions.materialize_for_link
        ins par storage dsos.deref files.deref next = ok ins ∧
      run 5 464 [bit (slot 862) a.elf.linking.ld_lld, absent reportPlace] = some (gnu, some 491) ∧
      (∀ {V : Type} (locals : String → V), carried locals (caller 4 460 [])
        (run 5 464 [bit (slot 862) false, absent reportPlace]) = some (live.map locals)) ∧
      core.bool.Bool.then plan (a.elf.linking.ld_lld && !ins.parts.val.isEmpty) capture = ok none := by
  intro projection calls
  obtain ⟨lld,_,_,_,_,valid,_,next,stores,_,_,g,fg,site⟩ :=
    DriverPostPolicy.direct h.toProjects files pred p mk c r u defs versions
  have off := h.diagnostic.trans noReport
  have e := @empty (Boundary σ F D S A X Y) projection
  refine ⟨lld,off,?_,setup.1,setup.2,?_,valid,next,stores,g,fg,site,?_,?_,@frame,?_⟩
  · rw [lld]; exact @prepareGNU _ projection
  · rw [off]; exact (quiet clone before plan capture).1
  · exact @unchanged _ projection calls _ e.2.1 e.2.2 _ _ _ _ _
  · rw [lld]; exact skip
  · rw [lld]; exact (quiet clone before plan capture).2

#print axioms noReport
#print axioms possible
#print axioms direct
end DriverPostMaterial
