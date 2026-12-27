import GcStartStop
import DriverPositiveExampleCommand
import OrphanNames
import StoreGnu

/-! The original GNU job and the names available to prepare. Use the
translated orphan naming and get_or_add calls. The vector need not have
one row per atom, and the table need not give each row its own key. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Equivalence DriverPositiveExample
open DriverRouteEvidence.Witness (args j1)
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open OutputLookup StoreInput StoreLink StoreGnu
namespace DriverNoInterpreter
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem command : AsksSystemFor .gnu PC.files args PC.program ∧
    LinkEvaluate.go j1.read PC.files = .ok (DriverRouteEvidence.Witness.src,none) ∧
    PC.program.options.machine = .x86 ∧ PC.program.options.kind = .exec ∧
    PC.program.options.fixed = true ∧ PC.program.options.interp = none ∧
    PC.program.options.lazy = false ∧ j1.options.flavor = some .gnu := by
  open CoreLink LinkEvaluate DriverRouteEvidence.Witness in
    have hands : Hands PC.files args stateOf.job := .intro
      (show (Invocation.gnu.expand args : Snapshot _).run PC.files = .ok words from by kernel_rfl)
      plugged (by kernel_rfl) given (by kernel_rfl)
      (by change stateOf.job.options.flavor ≠ some .lld
          rw [show stateOf.job.options.flavor = some .gnu from by kernel_rfl]; decide)
      (.inr (by rw [job_]; kernel_rfl))
    rw [job_] at hands
    exact ⟨.intro hands ((go_is _ _).symm.trans PC.opens) ((go_is _ _).symm.trans PC.programs)
      PC.covers PC.within, PC.sources, by kernel_rfl, by kernel_rfl,
      by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

abbrev keyBytes := ".interp".toUTF8.data.toList.map (·.toNat)

theorem retained : PC.program.atoms.toList.map (·.data.name) =
    [".text",".data",".bss",".text",".data",".bss"] := by kernel_rfl

open bald_gc_start_stop.bald_resolve_types (start_stop_suffix)

/-- Both names are too short for either strip_prefix in the actual
bounds_spelled callee. -/
theorem short (s : Slice Std.U8) (len : s.val.length < 7) :
    start_stop_suffix s = ok none := by
  have strip {n : Std.Usize} (a : Array Std.U8 n) (large : 7 ≤ a.val.length) :
      core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 n)
        core.cmp.PartialEqU8 s a = ok none := by
    rw [core.slice.Slice.strip_prefix_u8 _ _ _ a.to_slice rfl,ite_eq_right]
    intro e
    have h := congrArg List.length e
    simp [Array.to_slice] at h large
    omega
  unfold start_stop_suffix
  rw [strip _ (by decide),bind_ok]
  simp only [core.option.Option.or_else,
    start_stop_suffix.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8.call_once]
  rw [strip _ (by decide),bind_ok]
  rfl

abbrev Renames := alloc.vec.Vec (Slice Std.U8 × Slice Std.U8)

/-- Source-level provenance still required of bind.rs. The insertion
in bounds_spelled must have obtained the suffix from a global. -/
def Origin (pairs : Renames) :=
  ∀ p ∈ pairs.val, ∃ g ∈ PC.program.link.source.globals.toList, ∃ s : Slice Std.U8,
    OutputNames.bytes s = CoreLink.letters g.name ∧ start_stop_suffix s = ok (some p.1)

theorem aliases {pairs : Renames} (origin : Origin pairs) : pairs.val = [] := by
  have names : PC.program.link.source.globals.toList.map (·.name) = ["_start","f"] := by kernel_rfl
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨g,m,s,h,ran⟩ := origin p hp
  have mem := List.mem_map_of_mem (f := fun x : SystemLink.Global => x.name) m
  rw [names] at mem
  have tiny : ∀ n ∈ ["_start","f"], (CoreLink.letters n).length < 7 := by decide
  have len := tiny _ mem
  rw [← h] at len
  have e := short s (by simpa [OutputNames.bytes] using len)
  rw [e] at ran
  simp at ran

/-- Each call can come from any retained row, including a duplicate
name or a zero-sized contribution. Titled includes a successful call
to default_orphan_name on the original input bytes. -/
def FromPair (i : Item) : Prop :=
  ∃ a ∈ PC.program.atoms.toList, OrphanNames.Titled i.called (CoreLink.letters a.data.name)

theorem different {i : Item} (h : FromPair i) : OutputNames.bytes i.called ≠ keyBytes := by
  obtain ⟨a,m,t⟩ := h
  have mem := List.mem_map_of_mem (f := fun x : SystemLink.Atom => x.data.name) m
  rw [retained] at mem
  rw [t.exact]
  have clear : ∀ n ∈ [".text",".data",".bss",".text",".data",".bss"],
      Named.outputName (CoreLink.letters n) ≠ keyBytes := by decide +kernel
  exact clear _ mem

/-- Actual serial get_or_add and store calls, starting from the
empty OutSecs. Names may repeat, and the destination section sizes and
permissions change as the bodies are appended. -/
structure Bins (out : OutSecs) : Prop where
  calls : ∃ (first : OutSecs) (rows : List Item) (places : List (Std.U32 × Std.U64)),
    Start first ∧ rows.length < 2^32 ∧ (∀ i ∈ rows, FromPair i ∧ gnu.Fit i) ∧
    Filled gnu (Serial false) first rows places out

theorem Bins.index {out : OutSecs} (b : Bins out) :
    Table out ∧ ∀ s ∈ out.secs.val, OutputNames.bytes s.name ≠ keyBytes := by
  obtain ⟨first,rows,ids,start,room,source,run⟩ := b.calls
  have fit := fun i m => (source i m).2
  have st := filled_stands gnu_rule run (start_stands start) (by simpa [start.1] using room)
    fit fun _ _ _ _ _ => serial_puts _ _ _ _
  refine ⟨st.table,?_⟩
  intro s m
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨_,p,hp,idx⟩ := st.holds j s hj
  have place := st.homes p hp
  rw [idx,Lookup.keys,List.getElem?_map,hj,Option.map_some] at place
  have eq : s.name = p.1.called := congrArg Prod.fst (Option.some.inj place)
  simp only [List.nil_append] at hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  rw [eq]
  exact different (source _ (List.of_mem_zip he).1).1

#print axioms command
#print axioms retained
#print axioms short
#print axioms aliases
#print axioms different
#print axioms Bins.index
end DriverNoInterpreter
