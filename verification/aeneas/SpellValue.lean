import SpellTable

/-! A flag cannot take a separate inline value. When the original token
starts with `-e`, the short form owns all remaining bytes, including the
equal sign. Ordinary options retain both arguments. -/
open Aeneas Aeneas.Std Result Wasm.Text spelling
namespace Wasm.Spelling

def entry := toStr "-e"

theorem entrySize : (bytes entry).length = 2 := by decide +kernel

def answer (arg key value : Str) : Option (Str × Str) :=
  if key ∈ keys then
    if (bytes entry).isPrefixOf (bytes arg) then some (entry,Str.dropBytes arg 2) else none
  else some (key,value)

theorem route (arg key value : Str) :
    with_value arg key value = ok (answer arg key value) := by
  simp only [with_value,flags,bind_ok,strip,← show entry = toStr "-e" from rfl,entrySize]
  by_cases h : key ∈ keys
  · by_cases pref : (bytes entry).isPrefixOf (bytes arg) = true <;>
      simp [answer,h,pref,core.option.Option.map,
        with_value.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StrPairShared1StrShared2Str.call_once,
        ← show entry = toStr "-e" from rfl]
  · simp [answer,h]

theorem reject (arg key value : Str) :
    with_value arg key value = ok none ↔
      key ∈ keys ∧ ¬ (bytes entry <+: bytes arg) := by
  rw [route]
  by_cases h : key ∈ keys <;> simp [answer,h,List.isPrefixOf_iff_prefix]

theorem unchanged (arg key value : Str) (allowed : key ∉ keys) :
    with_value arg key value = ok (some (key,value)) := by
  simp [route,answer,allowed]

theorem joined (arg key value : Str) (flag : key ∈ keys) (tail : List Std.U8)
    (single : bytes arg = bytes entry ++ tail) :
    ∃ operand, with_value arg key value = ok (some (entry,operand)) ∧ bytes operand = tail ∧
      (bytes operand).length + 2 = (bytes arg).length ∧
      ∀ i, (bytes operand)[i]? = (bytes arg)[2+i]? := by
  have pref : (bytes entry).isPrefixOf (bytes arg) = true :=
    List.isPrefixOf_iff_prefix.mpr ⟨tail,single.symm⟩
  refine ⟨Str.dropBytes arg 2,by simp [route,answer,flag,pref],?_,?_,?_⟩
  · rw [remaining,single,← entrySize,List.drop_left]
  · rw [remaining,List.length_drop,single,List.length_append,entrySize]
    omega
  · intro i
    rw [remaining,List.getElem?_drop]

#print axioms route
#print axioms reject
#print axioms unchanged
#print axioms joined
end Wasm.Spelling

namespace Wasm.Spelling

/-- Classify all six normalized keys used by the former bounded proof.
The rules above allow any UTF-8 suffix for these and all other keys. -/
theorem examples :
    toStr "--emit-relocs" ∈ keys ∧ toStr "--end-lib" ∈ keys ∧
    toStr "--error-unresolved-symbols" ∈ keys ∧ toStr "--export-dynamic" ∈ keys ∧
    toStr "--entry" ∉ keys ∧ toStr "--export" ∉ keys := by
  simp only [← allowed]
  decide +kernel

#print axioms examples
end Wasm.Spelling
