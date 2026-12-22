import Select

/-! The GNU duplicate policy distinguishes weak from non-weak.
The Rust selector treats STB_GNU_UNIQUE as a strong definition in
this mode, including callbacks, displacement and collision state. -/
open Aeneas Aeneas.Std Result bald_resolve_binding
open bald_resolve_binding.bald_resolve_types bald_resolve_binding.bald_input_types
namespace LinkBinding.Extracted
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem gnu (g : Global) (source : InputSymbolId) (binding : Std.U8)
    (allow extracted : Bool) (load : InputSymbolId → Result Bool)
    (notify : Displaced → Result Unit) :
    bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) g source binding
        ⟨false,allow⟩ extracted load notify =
      bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) g source
        (if binding = 2#u8 then 2#u8 else 1#u8) ⟨false,allow⟩ extracted load notify := by
  by_cases weak : binding = 2#u8
  · rw [ite_eq_left weak,weak]
  have other : (1#u8 : Std.U8) ≠ 2#u8 := by decide
  simp only [bald_resolve_binding.select,bald_elf_types.STB_WEAK,Bool.false_eq_true,
    weak,other,ite_false]

end LinkBinding.Extracted
#print axioms LinkBinding.Extracted.gnu
