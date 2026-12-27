import DriverRawEligibilityCases

/-! Negative controls on a real ELF caller. Change exactly one byte at
a time. Even the eager directory check cannot detect these marks. -/
namespace LinkReference.Equivalence.DriverRawEligibility
open CoreLink (Files)
open DriverGnuDomain DriverGuardBound DriverUnifiedScope DriverPositiveExample
open Relr.Elf (bytes)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def mark14 : ByteArray := PC.first.set! 14 2
def mark15 : ByteArray := PC.first.set! 15 1

theorem independent :
    bytes mark14 14 = 2 ∧ bytes mark14 15 = 0 ∧
    bytes mark15 14 = 0 ∧ bytes mark15 15 = 1 := by decide +kernel

section
-- Reuse the checked byte table of the original caller during evaluation.
private def patch (i : Fin 760) (v : UInt8) := PC.one.set! i.val v

private theorem patchSize (i : Fin 760) (v : UInt8) : (patch i v).size = 760 := by
  rw [patch,ByteArray.size_set!,PC.one_size]

private theorem patchByte (i : Fin 760) (v : UInt8) (p : Nat) :
    bytes (patch i v) p = if i.val = p then v.toNat else bytes PC.one p := by
  have hi : i.val < PC.one.size := PC.one_size.symm ▸ i.isLt
  by_cases hp : p < PC.one.size
  · have room : p < (patch i v).size := by rw [patch,ByteArray.size_set!]; exact hp
    rw [bytes,dite_eq_left room,bytes,dite_eq_left hp]
    refine (congrArg UInt8.toNat (ByteArray.getElem_set! PC.one i.val p v hi hp)).trans ?_
    split <;> rfl
  · have outside : ¬ p < (patch i v).size := by rw [patch,ByteArray.size_set!]; exact hp
    rw [bytes,dite_eq_right outside,bytes,dite_eq_right hp,ite_eq_right (by omega)]

attribute [local cbv_opaque] patch
attribute [local cbv_eval] patchByte patchSize

private theorem passes :
    regular mark14 = true ∧ DriverGuardBound.directory mark14 = true ∧
    regular mark15 = true ∧ DriverGuardBound.directory mark15 = true := by
  rw [mark14,mark15,← PC.one_is]
  change regular (patch 14 2) = true ∧ DriverGuardBound.directory (patch 14 2) = true ∧
    regular (patch 15 1) = true ∧ DriverGuardBound.directory (patch 15 1) = true
  decide_cbv
end

private theorem rejected {a : ByteArray} (reg : regular a = true)
    (ok : DriverGuardBound.directory a = true) (bad : bytes a 14 = 2 ∨ bytes a 15 = 1) :
    Raw (pairFiles a) pairPaths ∧ ¬ Ordinary (pairFiles a) pairPaths ∧ Unfit a := by
  refine ⟨⟨pair reg,?_⟩,?_,fun _ _ => .marked bad⟩
  · intro p hp b read
    simp only [pairPaths,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact Option.some.inj (show some a = some b from read) ▸ ok
    · exact Option.some.inj (show some LinkShared.second = some b from read) ▸ directories.2.1
  · intro h
    have pad := h.padding "a.o" (by simp [pairPaths]) a rfl
    exact bad.elim pad.1 pad.2

theorem controls :
    (Raw (pairFiles mark14) pairPaths ∧ ¬ Ordinary (pairFiles mark14) pairPaths ∧ Unfit mark14) ∧
    (Raw (pairFiles mark15) pairPaths ∧ ¬ Ordinary (pairFiles mark15) pairPaths ∧ Unfit mark15) := by
  obtain ⟨a,b,c,d⟩ := passes
  exact ⟨rejected a b (.inl independent.1),rejected c d (.inr independent.2.2.2)⟩

/-- Raw eligibility is local. A marked unrelated object at the default
cache location is harmless with no configured path, even on the missing
case. The resulting snapshot lies outside the exact finite Scope. -/
def extraFile (k : InputKind) : Files :=
  {snapshot k with read := fun p =>
    if p = "/cache/out" then some mark14 else (snapshot k).read p}

theorem extension (k : InputKind) :
    Agrees (snapshot k) (extraFile k) pairPaths ∧
    ¬ Scope (extraFile k) (argv true pairPaths) ∧
    DriverFreshExits.loaded (extraFile k) free = false ∧
    DriverFreshExits.loaded (extraFile k) DriverFreshExits.Cases.cold = true := by
  refine ⟨?_,?_,rfl,rfl⟩
  · intro p hp
    simp only [pairPaths,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> cases k <;> exact ⟨rfl,rfl⟩
  · rintro ⟨_,a,_,eq⟩
    have wrong : some mark14 = none := congrArg (fun fs : Files => fs.read "/cache/out") eq
    contradiction

#print axioms independent
#print axioms controls
#print axioms extension
end LinkReference.Equivalence.DriverRawEligibility
