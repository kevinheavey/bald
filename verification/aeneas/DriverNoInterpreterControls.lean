import DriverNoInterpreter
import DriverNoInterpreterPair

/-! Nonvacuity on the original object pair. Also exercise the translated
fallback with a real key, where just returning none would be wrong. -/
open Aeneas Aeneas.Std Result LoadStage
open LinkReference LinkReference.Equivalence DriverPositiveExample
open bald_layout_script_phdr_members
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace DriverNoInterpreter

def step (s : bald_layout_bin_serial.bald_layout_merge_types.OutputSection) : Step.Section :=
  ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,
   s.rank,s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩

theorem preserved (out : OutSecs) : Preserved out (over step out.secs.slice) := by
  simp [Preserved,over,HeaderHandover.slice_val,Function.comp_def,step]

theorem pair :
    AsksSystemFor .gnu PC.files DriverRouteEvidence.Witness.args PC.program ∧
    ∃ out ps, StoreLink.Filled StoreGnu.gnu (StoreLink.Serial false) Pair.first Pair.rows ps out ∧
      Bins out ∧ OutputLookup.bound out literal = none ∧
      (∀ s ∈ (over step out.secs.slice).val, NameBytes.bytes s.name ≠ keyBytes) ∧
      interpreter_section (σ := Unit) (over readSection (over step out.secs.slice))
        out.by_name (.new _) none = ok none := by
  obtain ⟨out,ps,b,run⟩ := Pair.exists_bins
  exact ⟨command.1,out,ps,run,b,miss b,(missing b (preserved out)).2,absent b _ _ rfl⟩

/-- Feed the actual six calls through the empty-loop branch. The
caller supplies its unrelated fields, in particular the result of
dynamic planning. Neither the map nor a successful run is assumed. -/
theorem original {σ : Type} [bald_output_header_layout.Foreign σ]
    {x : HeaderHandover.Layout (σ := σ)} (gnu : x.target.lld = false) (info : x.dynamic.info = none)
    (magic : Magic) (headerless : Bool) (segments : Segments) (ends : Std.U64 × Std.U64) (required : Bool) :
    AsksSystemFor .gnu PC.files DriverRouteEvidence.Witness.args PC.program ∧
    ∃ out ps y, StoreLink.Filled StoreGnu.gnu (StoreLink.Serial false) Pair.first Pair.rows ps out ∧
      prepare x (over step out.secs.slice) out.by_name (.new _) magic headerless segments ends required = ok y ∧
      Interpreter.by_name (σ := Unit) out.by_name = ok none ∧
      y.synthetic.interp_phdr = none ∧ y.image.phdr = false ∧
      ∀ found, HeaderKinds.interpreter (LayoutFinished.writer y found) = none := by
  obtain ⟨ask,out,ps,run,b,_⟩ := pair
  have source : Origin (.new _) := by simp [Origin,alloc.vec.Vec.new]
  obtain ⟨y,ran,get,_,id,phdr,_,w⟩ := handoff b (over step out.secs.slice) source
    (fun _ => rfl) (plans := .new _) rfl gnu info magic headerless segments ends required
  exact ⟨ask,out,ps,y,run,ran,get,id,phdr,w⟩

private def row (flags size : Std.U64) : bald_layout_merge_types.OutputSection :=
  ⟨literal,flags,1#u32,none,1#u64,size,0#u64,0#u64,default,default,
    0#u16,0#u16,default,false,default,default⟩

private def sample (flags size : Std.U64) (generated : Option Std.U32) :=
  interpreter_section (σ := Unit)
    (.from [row flags size,row 2#u64 0#u64] (by scalar_tac))
    [(literal,0#u32)] (.new _) generated

theorem fallback (flags size : Std.U64) :
    sample flags size none =
      ok (if flags.val.testBit 1 && decide (0 < size.val) then some 0#u32 else none) := by
  unfold sample
  rw [Interpreter.loaded _ _ _ rfl _ (some 0#u32) (by simp)
    (fun _ => by rw [lookup]; simp) (by intro i h; cases h; simp)]
  rfl

theorem controls :
    sample 2#u64 8#u64 none = ok (some 0#u32) ∧
    sample 2#u64 0#u64 none = ok none ∧
    sample 1#u64 8#u64 none = ok none ∧
    sample 2#u64 8#u64 (some 1#u32) = ok none := by
  rw [fallback,fallback,fallback]
  refine ⟨rfl,rfl,rfl,?_⟩
  unfold sample
  rw [Interpreter.loaded _ _ _ rfl _ (some 1#u32) (fun _ => rfl) (by simp)
    (by intro i h; cases h; simp)]
  rfl

#print axioms preserved
#print axioms pair
#print axioms original
#print axioms fallback
#print axioms controls
end DriverNoInterpreter
