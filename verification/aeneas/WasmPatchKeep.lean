import WasmPatch
import WasmCustomNames
import WasmLinkOptions

/-! Which custom sections the options keep, in terms of the claim. `Keeps` in [WasmCustomRows](WasmCustomRows.lean) asks for this. -/
open Aeneas Aeneas.Std Result bald_wasm_patch WasmCustomNames
namespace WasmPatchKeep
variable {σ : Type} [Foreign σ]

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {r : β} (h : (m >>= f) = ok r) : ∃ x, m = ok x ∧ f x = ok r := by
  cases m using Result.cases <;> simp_all
private theorem equal {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

private theorem bitcode : CoreLink.spell ".llvmbc".toByteArray = ".llvmbc" := by decide +kernel
private theorem command : CoreLink.spell ".llvmcmd".toByteArray = ".llvmcmd" := by decide +kernel
private theorem debug : CoreLink.spell ".debug_".toByteArray = ".debug_" := by decide +kernel

/-- **A name stays** unless it is one of LLVM's bitcode, or of debug information that is stripped. -/
theorem keep_ok {opts : bald_wasm_options.Options} {strip : WasmLink.Strip} {n : String} {label : Str} {b : Bool} (named : Named n label)
    (strips : bald_wasm_output_kind.link.Sections.strips_debug opts.sections = ok (strip != .nothing))
    (run : bald_wasm_options.Options.keep_custom opts label = ok b) :
    b = !(n == ".llvmbc" || n == ".llvmcmd" || (strip != .nothing && n.startsWith ".debug_")) := by
  have eq (k : String) (h) (plain : CoreLink.spell k.toByteArray = k) : core.str.traits.PartialEqStr.eq label (toStr k h) = ok (n == k) := by
    have := named.is (h := h) plain
    show ok (decide (label = toStr k h)) = _
    congr 1
    rw [Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq]
    exact this
  unfold bald_wasm_options.Options.keep_custom at run
  rw [eq _ _ bitcode] at run
  obtain ⟨x,hx,run⟩ := unbind run
  cases equal hx
  cases one : n == ".llvmbc" with
  | true =>
    rw [one] at run
    obtain ⟨y,hy,run⟩ := unbind run
    cases equal hy
    exact (equal run).symm
  | false =>
    rw [one] at run
    obtain ⟨y,hy,run⟩ := unbind run
    simp only [Bool.false_eq_true,ite_false] at hy
    rw [eq _ _ command] at hy
    obtain ⟨z,hz,hy⟩ := unbind hy
    cases equal hz
    cases two : n == ".llvmcmd" with
    | true =>
      rw [two] at hy
      cases equal hy
      exact (equal run).symm
    | false =>
      rw [two] at hy
      cases equal hy
      simp only [Bool.false_eq_true,ite_false] at run
      rw [strips] at run
      obtain ⟨u,hu,run⟩ := unbind run
      cases equal hu
      obtain ⟨v,hv,run⟩ := unbind run
      rw [← equal run]
      cases stripped : strip != .nothing with
      | true =>
        rw [stripped] at hv
        simp only [ite_true] at hv
        rw [named.starts debug] at hv
        rw [← equal hv]
        cases n.startsWith ".debug_" <;> rfl
      | false =>
        rw [stripped] at hv
        cases equal hv
        simp

#print axioms keep_ok
end WasmPatchKeep
