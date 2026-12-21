import LinkObjects
import LinkReferenceScriptWords

/-! A static script can explicitly claim application-defined input names.
Use the rules before orphan expansion, including for archive members. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

/-- A script with no input selectors still constrains custom sections.
Only a link without a script places them by their own names and flags. -/
abbrev Rules := Option (List Script.Action)

def rules (opt : LinkOptions) : Rules :=
  opt.script.map fun src =>
    ((Script.script src).map (Script.selectors ∘ ScriptWords.commands)).getD []

def named (rs : Rules) (name : String) : Bool :=
  rs.any (·.any (Script.acceptsName name))

/-- Admission precedes ordered archive extraction. Check only the name
here and apply file guards once physical slots are assigned. -/
theorem named_iff (opt : LinkOptions) (p : Part) (ordinary : p.block.id % 65536 ≠ shnCommon) :
    named (rules opt) (String.ofList (p.name.map Char.ofNat)) ↔
      ∃ src cs, opt.script = some src ∧ Script.script src = some cs ∧
        ∃ a ∈ Script.selectors (ScriptWords.commands cs), Script.acceptsName (Script.spelling p.scriptInput) a := by
  cases h : opt.script with
  | none => simp [named,rules,h]
  | some src =>
    cases r : Script.script src <;>
      simp [named,rules,h,r,Script.spelling,Part.scriptInput,ordinary]

end LinkReference.Packing.ScriptLayout
