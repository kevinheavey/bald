import WasmPrefixTold
import WasmPrefixExample
import WasmImportSpacesExample

/-! What a loader learns of the library of WasmPrefixExample.lean. It imports its memory and the bases of memory and stack. -/
open Aeneas Aeneas.Std Result bald_wasm_image_prefix WasmPrefixImports
open WasmPrefixExample hiding env
open WasmImportSpacesExample (env stack chosen module)
open WasmLink.Meaning (isMovable isMemory memoryAlign memorySize dylink?)
namespace WasmPrefixToldExample

/-- An `i32` that doesn't change. -/
def base : bald_wasm_object.object.Import := ⟨env,toStr "__memory_base",127#u32⟩
noncomputable def loaded : Imports := {chosen with globals := slice [stack,base]}
noncomputable def shared_ : WasmLink.Module := {module with imports := (rows loaded 2).toArray, customs := #[told]}

theorem movable : isMovable shared_ = true := by
  rw [WasmPrefixTold.movable_ok (y := loaded) (n := 2) rfl,show loaded.globals.val = [stack,base] from Slice.from_val _ _]
  decide +kernel

/-- The module's memory is `env.memory`. -/
theorem memory : ∃ i ∈ shared_.imports, isMemory i.item = true ∧ (i.module,i.name) = ("env","memory") := by
  have := WasmPrefixTold.memory_imported (m := shared_) (y := loaded) (n := 2) rfl (a := env) (b := toStr "memory") rfl
  rwa [show WasmBytes.named env = "env" by decide +kernel,show WasmBytes.named (toStr "memory") = "memory" by decide +kernel] at this

/-- The loader brings the library `c`, and reserves the 64 bytes of data at a multiple of 16, as the common symbol asks. That is enough for the segment too. -/
theorem heard : (∃ d, dylink? shared_ = some d ∧ d.needed = ["c"] ∧ d.runpaths = []) ∧ memorySize shared_ = 64 ∧
    ∃ c, file.data.val[0]? = some c ∧ c.alignment_and_flags.val % 128 ≤ memoryAlign shared_ := by
  obtain ⟨⟨d,is,needs,looks⟩,size,objects,active,a,_,segments,_⟩ := WasmPrefixTold.loader_told (x := input) (m := shared_) (size := 64#u32) (align := 4#u32)
    (entries := 3#u32) (tls := tls.val) (weak := weak.val) (rest := []) (by rw [told_]; rfl) (by rw [asks_]; decide +kernel) aligned
  rw [libraries] at needs
  rw [paths] at looks
  refine ⟨⟨d,is,by rw [needs]; simp only [List.map_cons,List.map_nil]; decide +kernel,looks⟩,size movable rfl,?_⟩
  obtain rfl := Result.ok_injective (show ok files = ok objects from a)
  have one : files.val = [file] := Slice.from_val _ _
  have live : input.data.val = [(0#usize,0#usize)] := Slice.from_val _ _
  obtain ⟨o,c,object_,segment_,low⟩ := segments (0#usize,0#usize) (by simp [live])
  obtain rfl : file = o := by simpa [one] using object_
  exact ⟨c,segment_,low⟩

#print axioms movable
#print axioms memory
#print axioms heard
end WasmPrefixToldExample
