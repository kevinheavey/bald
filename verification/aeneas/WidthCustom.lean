import WidthFeatures

/-! Reading a linking section never revokes an earlier observation. The
fast filter for the character '6' cannot hide a positive memory64 entry. -/
open Aeneas Aeneas.Std Result width
namespace Wasm.Width

theorem ignored (state : MemberWidth) (key : Str) (bytes : Bytes)
    (other : key ≠ toStr "target_features") :
    state.custom key bytes = ok (.Ok (),state) := by
  simp [MemberWidth.custom,core.str.traits.PartialEqStr.eq,other]

private theorem mustContain (fs : List Feature) (yes : fs.any enabled = true) :
    54#u8 ∈ fs.flatMap Feature.wire := by
  obtain ⟨f,member,hit⟩ := List.any_eq_true.mp yes
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
  exact List.mem_flatMap.mpr ⟨f,member,by
    simp only [Feature.wire,List.mem_cons]
    exact .inr (.inr (eq.symm ▸ (by decide : 54#u8 ∈ memoryLabel.val)))⟩

def featureBytes (fs : List Feature) (h : fs.length < 128) : Octets :=
  size fs.length h :: fs.flatMap Feature.wire

theorem custom (fs : List Feature) (tail : Octets) (h : fs.length < 128) (s : Bytes)
    (wire : s.val = featureBytes fs h ++ tail) (state : MemberWidth) :
    state.custom (toStr "target_features") s = ok (.Ok (),
      { state with memory64 := state.memory64 || (state.expected.isSome && fs.any enabled) }) := by
  obtain ⟨target,known⟩ := state
  cases target with
  | none => simp [MemberWidth.custom,core.option.Option.is_some]
  | some w =>
    cases known with
    | true => simp [MemberWidth.custom,core.option.Option.is_some]
    | false =>
      have initial := beginRead s
      rw [wire] at initial
      obtain ⟨n,r,start,count,input⟩ := small ⟨s,0#usize⟩ (size fs.length h)
        (fs.flatMap Feature.wire ++ tail) initial (by simpa [size] using h)
      have run := scan fs tail 0#u32 n r (by simp [count,size]) input
      by_cases seen : 54#u8 ∈ s.val
      · unfold memoryLabel at run
        simp [MemberWidth.custom,core.option.Option.is_some,core.str.traits.PartialEqStr.eq,
          contains,seen,Reader.new,start,core.result.Result.Insts.CoreOpsTry.branch,uncurry,run]
      · have missing : fs.any enabled = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          apply seen
          rw [wire,featureBytes,List.cons_append]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (mustContain fs yes))
        simp [MemberWidth.custom,core.option.Option.is_some,core.str.traits.PartialEqStr.eq,
          contains,seen,missing]

theorem matching (target : Option Bool) (wide : Bool) :
    MemberWidth.matches ⟨target,wide⟩ = ok (target.all (· == wide)) := by
  cases target <;> cases wide <;>
    simp [MemberWidth.matches,core.option.Option.is_none_or,
      MemberWidth.matches.closure.Insts.CoreOpsFunctionFnOnceTupleBoolBool.call_once]

#print axioms ignored
#print axioms custom
#print axioms matching

end Wasm.Width
