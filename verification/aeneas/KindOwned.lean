import Kind
import CliText

/-! A named import splits at the first comma. No comma uses the
default module. No special case discards an empty module, an empty
field, a repeated separator or a named empty export. -/
open Aeneas Aeneas.Std Result kind kind.policy_input CliText
namespace Wasm.Kind

abbrev Interface := memory.Binding Str
abbrev Namespaces := List Std.U8 × List Std.U8

def text : memory.Name Str → Str
  | .Standard => toStr "memory"
  | .Named s => s

def path (s : Str) : Namespaces :=
  (partition 44#u8 (bytes s)).getD (bytes (toStr "env"),bytes s)

def source : Interface → Option Namespaces
  | .Imported n _ => some (path (text n))
  | _ => none

def published : Interface → Option Str
  | .PrivateDefinition => none
  | .ExportedDefinition n => some (text n)
  | .Imported _ e => e.map text

theorem owned (m : Interface) : own m = ok m := by
  have retain (n : memory.Name Str) :
      memory.InterfaceShared0Str.into_owned.own n = ok n := by
    cases n <;> simp [memory.InterfaceShared0Str.into_owned.own,core.convert.IntoFrom.into,
      alloc.boxed.FromStr.from]
  cases m with
  | PrivateDefinition => rfl
  | ExportedDefinition n => simp [own,memory.InterfaceShared0Str.into_owned,retain]
  | Imported n e =>
    cases e <;> simp [own,memory.InterfaceShared0Str.into_owned,retain,core.option.Option.map,
      P.Insts.CoreOpsFunctionFnOnceTupleNameShared0StrNameBoxStr.call_once]

theorem both (m : Interface) : after m = imported m := by
  cases m with
  | PrivateDefinition => rfl
  | ExportedDefinition n => cases n <;> rfl
  | Imported n e => cases n <;> rfl

theorem exportName (m : Interface) :
    memory.Interface.export (core.convert.AsRefShared core.convert.AsRefStr) m =
      ok (published m) := by
  have read (n : memory.Name Str) :
      memory.Name.text (core.convert.AsRefShared core.convert.AsRefStr) n = ok (text n) := by
    cases n <;> rfl
  cases m with
  | PrivateDefinition => rfl
  | ExportedDefinition n => simp [memory.Interface.export,published,read]
  | Imported n e =>
    cases e <;> simp [memory.Interface.export,published,core.option.Option.as_ref,
      core.option.Option.map,
      P.Insts.CoreOpsFunctionFnOnceTupleShared0NameShared0Str.call_once,read]

abbrev pairBytes (v : Str × Str) : Namespaces := (bytes v.1,bytes v.2)

theorem named (m : Interface) :
    ∃ fields,
      imported m = ok ((source m).isSome,fields,published m) ∧
      (own m >>= after) = ok ((source m).isSome,fields,published m) ∧
      fields.map pairBytes = source m := by
  simp only [owned,bind_tc_ok,both,and_self_left]
  simp only [imported,exportName]
  cases m with
  | PrivateDefinition => exact ⟨none,by simp [memory.Interface.imported,memory.Interface.import,source],rfl⟩
  | ExportedDefinition n => exact ⟨none,by simp [memory.Interface.imported,memory.Interface.import,source],rfl⟩
  | Imported n e =>
    obtain ⟨v,run,eq⟩ := CliText.split (text n) ',' 44#u8 (by decide +kernel)
    have read : memory.Name.text (core.convert.AsRefShared core.convert.AsRefStr) n =
        ok (text n) := by cases n <;> rfl
    refine ⟨some (v.getD (toStr "env", text n)),?_,?_⟩
    · simp [memory.Interface.imported,memory.Interface.import,read,run,source,
        core.option.Option.unwrap_or]
      cases v <;> rfl
    · rw [source,path,← eq]
      cases v <;> rfl

#print axioms owned
#print axioms both
#print axioms named
end Wasm.Kind
