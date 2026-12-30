import WasmNamesExample
import WasmMade

/-! An example for the names of bounds: a program with a data segment in the section `x`. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_roots RunForward WasmMade
open WasmLink.Meaning (Link)
namespace WasmMadeExample
variable {σ : Type} [Foreign σ] [Calls σ]

theorem few : [120#u8].length ≤ Std.Usize.max := by simp; scalar_tac
theorem spelled : toStr "x" = Slice.from [120#u8] few := by
  apply (Slice.eq_iff _ _).mpr
  unfold toStr
  rw [Slice.from_val,Slice.from_val]
  decide +kernel

/-- **Bald names the bounds of its section, and may define them**, whatever else the object has. -/
theorem section_named (o : bald_wasm_object.object.Object (σ := σ)) (c : bald_wasm_object.object.Chunk) :
    ∃ out, made.bounded (.from [{o with data_names := .from [toStr "x"] (by simp; scalar_tac), data := .from [{c with tls := false}] (by simp; scalar_tac)}] (by simp; scalar_tac))
      (.from [true] (by simp; scalar_tac)) = Aeneas.Std.Result.ok out ∧ toStr "x" ∈ out.val ∧
    ∀ z ∈ out.val, ∃ x : String, z.val.map (·.val) = x.toByteArray.toList.map UInt8.toNat ∧
      segment_link.makes .data ("__start_" ++ x) = true ∧ segment_link.makes .data ("__stop_" ++ x) = true := by
  have ran : ∃ out, made.bounded (.from [{o with data_names := .from [toStr "x"] (by simp; scalar_tac), data := .from [{c with tls := false}] (by simp; scalar_tac)}] (by simp; scalar_tac))
      (.from [true] (by simp; scalar_tac)) = Aeneas.Std.Result.ok out ∧ toStr "x" ∈ out.val := by
    rw [spelled]
    forward [made.bounded,made.identifier,core.num.U8.is_ascii_digit,core.num.U8.is_ascii_alphanumeric]
    exact List.mem_singleton.mpr rfl
  obtain ⟨out,run,there⟩ := ran
  refine ⟨out,run,there,fun z m => ?_⟩
  refine bounds_right run (fun p i o' c' z hp _ hn _ _ => ⟨"x",?_,by simp [Link.section_,segment_link,Link.keeps,show (default : WasmLink.ObjectFile).comdats = [] from rfl]⟩) m
  match p with
  | 0 =>
    simp at hp
    subst hp
    match i with
    | 0 => simp at hn; subst hn; decide +kernel
    | _+1 => simp at hn
  | _+1 => simp at hp

#print axioms section_named
end WasmMadeExample
