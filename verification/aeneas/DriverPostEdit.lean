import DriverPostEditEntry
import DriverPostEditCarry
import DriverPostEditInputs

/-! Public projection at the finish_link_expanded post-apply boundary.
The resolution supplied here is the post-apply one. Relating its flag to
the gathered lists across later resolution stages, and identifying the
parsed field with the selected driver, are explicit wiring obligations.
No claim about the body of apply or about admission to scan. -/
namespace DriverPostEdit
open Aeneas.Control Control_bald_elf_finish
open bald_args_types bald_args_elf bald_args_pe_gnu bald_resolve_shard_state
open Aeneas.Std Result

def live (gc lld common rel force noDefine : Bool) : String → Bool
  | "gc" => gc
  | "lld" => lld
  | "common" => common
  | s => fields rel force noDefine s

def isRel (k : OutputKind) := match k with | .Relocatable => true | _ => false

/-- The ordinary cut has a single path. Every observation of all ten
unmodified roots and of the original options is transported along it.
The complete effects and the two drops of moved temporaries before the
cut are given by effects and fallible. -/
theorem no_edit {α : Type} (before : String → α) (kind : OutputKind)
    (force noDefine : Bool) {gc lld common : Bool}
    (off : gc = false) (gnu : lld = false) (clear : common = false) :
    let input := live gc lld common (isRel kind) force noDefine
    let path := route (isRel kind) force noDefine
    kind.is_relocatable = ok (isRel kind) ∧
    guards input = negatives ∧
    (∀ pcs, Returns fn_postEdit (view input (guards input)) pcs ↔ pcs = path) ∧
    handoff before path = some (roots.map before ++ [before (localName 503)]) := by
  subst gc lld common
  have eq : live false false false (isRel kind) force noDefine =
      fields (isRel kind) force noDefine := by
    funext s
    unfold live
    split <;> rfl
  dsimp only
  rw [eq]
  have g := guards_false (fields (isRel kind) force noDefine) rfl rfl rfl
  refine ⟨final_projection kind, g, ?_, carried before _ _ _⟩
  rw [g]
  intro pcs
  exact (traces_exact (path_table (isRel kind) force noDefine) pcs).trans List.mem_singleton

/-- Use the actual selected GNU parser and successful shard aggregation.
The two field connections do not require either flag to be false. -/
theorem from_gather {σ α : Type} [bald_resolve_shard_state.Foreign σ]
    {shards : Slice (ShardOut (σ := σ))} {lists : ShardLists}
    (ran : ShardLists.gather shards = ok lists)
    (clear : ∀ s ∈ shards.val, s.saw_common = false)
    (before : String → α) (kind : OutputKind) (force noDefine : Bool)
    {gc lld common : Bool} (off : gc = false)
    (driver : ParserDriver.lld_semantics .Gnu = ok lld)
    (resolution : common = lists.has_common) :
    let input := live gc lld common (isRel kind) force noDefine
    let path := route (isRel kind) force noDefine
    Returns fn_postEdit (entryView true false) [504,505,506,507,508,520] ∧
    guards input = negatives ∧ Returns fn_postEdit (view input (guards input)) path ∧
    handoff before path = some (roots.map before ++ [before (localName 503)]) := by
  have gnu : lld = false := by simpa [gnu_projection.1] using driver.symm
  obtain ⟨_,g,p,h⟩ := no_edit before kind force noDefine off gnu
    (resolution.trans (common_projection ran clear))
  exact ⟨(traces_exact (entry_paths true false) _).mpr (List.mem_singleton.mpr rfl),
    g, (p _).mpr rfl, h⟩

#print axioms no_edit
#print axioms from_gather
end DriverPostEdit
