import WidthSections

/-! Three sources of memory width in a lazy archive member. The limits
and all bytes after the flags or feature entries remain arbitrary. -/
open Aeneas Aeneas.Std Result width
namespace Wasm.Width

inductive Source where
  | imported
  | defined
  | features

inductive Evidence : Source → Octets → Bool → Prop where
  | imported (count : Std.U8) (fs : List Import) (memory : Names) (flags : Std.U8) (tail : Octets)
      (room : fs.length < count.val) (lo : count.val < 128) (short : flags.val < 128) :
      Evidence .imported (count :: imports fs memory flags tail) (wide flags)
  | defined (count flags : Std.U8) (tail : Octets)
      (pos : 0 < count.val) (lo : count.val < 128) (short : flags.val < 128) :
      Evidence .defined (count :: flags :: tail) (wide flags)
  | features (fs : List Feature) (tail : Octets) (lo : fs.length < 128) :
      Evidence .features (featureBytes fs lo ++ tail) (fs.any enabled)

def observe (src : Source) (s : Bytes) (target : Option Bool) :=
  let check := MemberWidth.mk target false
  match src with
  | .imported => check.section 2#u8 s
  | .defined => check.section 5#u8 s
  | .features => check.custom (toStr "target_features") s

theorem observed (src : Source) (s : Bytes) (target : Option Bool) (value : Bool)
    (input : Evidence src s.val value) :
    observe src s target = ok (.Ok (),⟨target,target.isSome && value⟩) := by
  generalize eq : s.val = xs at input
  cases input with
  | imported count fs memory flags tail room lo short =>
    cases target with
    | none => exact noTarget false 2#u8 s
    | some w => exact fromImports s w false _ (imported s count fs memory flags tail eq room lo short)
  | defined count flags tail pos lo short =>
    cases target with
    | none => exact noTarget false 5#u8 s
    | some w => exact fromDefinition s w false count flags tail eq pos lo short
  | features fs tail lo =>
    exact custom fs tail lo s eq ⟨target,false⟩

def accepts (target : Option Bool) (value : Bool) : Bool :=
  match target with
  | some true => value
  | some false => !value
  | none => true

/-- The linking section and its custom payload neither change the observation
nor affect the final choice. The scanner can skip parsing for an unspecified
target even when the member requires 64-bit memory. -/
theorem selected (src : Source) (s : Bytes) (target : Option Bool) (value : Bool)
    (input : Evidence src s.val value) (linking payload : Bytes) :
    ∃ state : MemberWidth, observe src s target = ok (.Ok (),state) ∧
      state.memory64 = (target.isSome && value) ∧
      state.section 0#u8 linking = ok (.Ok (),state) ∧
      state.custom (toStr "linking") payload = ok (.Ok (),state) ∧
      state.matches = ok (accepts target value) := by
  refine ⟨_,observed src s target value input,rfl,zero _ _ _,ignored _ _ _ ?_,?_⟩
  · decide +kernel
  · rw [matching]
    cases target with
    | none => rfl
    | some b => cases b <;> cases value <;> rfl

#print axioms observed
#print axioms selected

end Wasm.Width
