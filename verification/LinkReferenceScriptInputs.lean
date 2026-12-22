import LinkObjects
import LinkReferenceScriptWords

/-! A static script can explicitly claim application-defined input names.
Use the rules before orphan expansion, including for archive members. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

/-- A script with no input selectors still constrains custom sections.
An explicit orphan policy also admits unmatched application inputs so
it can diagnose, place or discard them after selection and GC. -/
abbrev Rules := Option (List Script.Action × Bool)

def rules (opt : LinkOptions) : Rules :=
  opt.script.map fun src =>
    let rules := ((Script.script src).map (Script.selectors ∘ ScriptWords.commands)).getD []
    let selectors := if opt.orphanPolicy.isSome then .select {patterns := [.starts ""]} :: rules else rules
    (selectors,opt.noteHeaders)

def named (rs : Rules) (name : String) : Bool :=
  rs.any (·.1.any (Script.acceptsName name))

/-- Admission precedes ordered archive extraction. Check only the name
here and apply file guards once physical slots are assigned. -/
theorem named_iff (opt : LinkOptions) (p : Part) (ordinary : p.block.id % LinkIndex.stride ≠ inputCommon)
    (implicitPolicy : opt.orphanPolicy = none) :
    named (rules opt) (String.ofList (p.name.map Char.ofNat)) ↔
      ∃ src cs, opt.script = some src ∧ Script.script src = some cs ∧
        ∃ a ∈ Script.selectors (ScriptWords.commands cs), Script.acceptsName (Script.spelling p.scriptInput) a := by
  cases h : opt.script with
  | none => simp [named,rules,h]
  | some src =>
    cases r : Script.script src <;>
      simp [named,rules,h,r,implicitPolicy,Script.spelling,Part.scriptInput,ordinary]

end LinkReference.Packing.ScriptLayout
