import WidthChoice

/-! Instantiate the general scan with the single-memory or single-feature
inputs of X120. Even invalid or missing limits cannot affect this decision. -/
open Aeneas Aeneas.Std Result width
namespace Wasm.Width

def limits (shared is64 : Bool) : Std.U8 :=
  UScalar.ofNatCore (1 + (if shared then 2 else 0) + (if is64 then 4 else 0)) (by
    cases shared <;> cases is64 <;> decide)

def fixture (src : Source) (shared is64 : Bool) (low high : Std.U8) : Octets :=
  match src with
  | .imported => [1#u8,1#u8,109#u8,1#u8,102#u8,2#u8,limits shared is64,low,high]
  | .defined => [1#u8,limits shared is64,low,high]
  | .features => [1#u8,if is64 then 43#u8 else 45#u8,8#u8] ++ memoryLabel.val

theorem fixtureInput (src : Source) (shared is64 : Bool) (low high : Std.U8) :
    Evidence src (fixture src shared is64 low high) is64 := by
  have short : (limits shared is64).val < 128 := by cases shared <;> cases is64 <;> decide +kernel
  have bit : wide (limits shared is64) = is64 := by cases shared <;> cases is64 <;> decide +kernel
  cases src with
  | imported =>
    let memory : Names := ⟨⟨[109#u8],by decide⟩,⟨[102#u8],by decide⟩⟩
    have ok := Evidence.imported 1#u8 [] memory (limits shared is64) [low,high]
      (by decide) (by decide) short
    rw [bit] at ok
    exact ok
  | defined =>
    have ok := Evidence.defined 1#u8 (limits shared is64) [low,high] (by decide) (by decide) short
    rw [bit] at ok
    exact ok
  | features =>
    let f : Feature := ⟨if is64 then 43#u8 else 45#u8,memoryLabel.val,by decide +kernel⟩
    have ok := Evidence.features [f] [] (by simp)
    have yes : [f].any enabled = is64 := by cases is64 <;> rfl
    rw [yes] at ok
    exact ok

theorem fixtureChoice (src : Source) (target : Option Bool) (s : Bytes) (shared is64 : Bool)
    (low high : Std.U8) (bytes : s.val = fixture src shared is64 low high)
    (linking payload : Bytes) :
    ∃ state : MemberWidth, observe src s target = ok (.Ok (),state) ∧
      state.memory64 = (target.isSome && is64) ∧
      state.section 0#u8 linking = ok (.Ok (),state) ∧
      state.custom (toStr "linking") payload = ok (.Ok (),state) ∧
      state.matches = ok (accepts target is64) := by
  apply selected
  rw [bytes]
  apply fixtureInput

#print axioms fixtureInput
#print axioms fixtureChoice

end Wasm.Width
