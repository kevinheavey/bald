import DriverGnuDomainExamples
import DriverPositiveExampleCommand

/-! Keep the static PC32 pair's command and provider. Rename the caller's
undefined symbol in .strtab, leaving the instruction and RELA row intact. -/
namespace LinkReference.Equivalence.DriverGnuDomain.MissingPair
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate DriverPositiveExample
open DriverRouteEvidence.Witness (args stateOf job_ j1 given plugged src o1 flag edit_b)
open LinkShared (second)
open SystemExample (b plain_is)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
set_option exponentiation.threshold 10000

def first : ByteArray := ⟨PC.first.data.set! 160 103⟩

theorem rename : bytes PC.first 160 = 102 ∧ bytes first 160 = 103 := by decide +kernel

def files : Files where
  read p := if p = "a.o" then some first else if p = "b.o" then some second else none

-- Use the same checked packed representation as the positive caller.
computed packed : Nat := PC.oneNumber + 2^(8*160)
opaque pack : {b : ByteArray // b = first} := ⟨first,rfl⟩
def one := pack.val
theorem one_is : one = first := pack.property
theorem one_size : one.size = 760 := by rw [one_is]; decide +kernel
theorem one_bytes (p : Nat) : bytes one p = packed >>> (8*p) % 256 := by
  have small : packed < 2^(8*760) := by decide +kernel
  have eq : first = Literal.file 760 packed := by kernel_rfl
  rw [one_is,eq,Literal.file_bytes small]

attribute [cbv_opaque] one
attribute [cbv_eval] one_size one_bytes
theorem one_get (p : Nat) : one.get! p = UInt8.ofNat (packed >>> (8*p) % 256) := by rw [SparseFile.get_byte,one_bytes]
theorem one_extract (i j : Nat) : one.extract i j =
    ⟨((List.range (min j one.size - i)).map fun k => UInt8.ofNat (packed >>> (8*(i+k)) % 256)).toArray⟩ :=
  SparseFile.number_extract one_bytes i j
attribute [cbv_eval] one_get one_extract

theorem regularFirst : regular first = true := by
  rw [← one_is]
  decide_cbv

theorem member : Domain files args := pair regularFirst

theorem hands : HandsFor inv files args j1 := by
  rw [← job_]
  exact .intro (words := args) (by rw [expansion member]; rfl) plugged
    (s := stateOf) (by rw [interpret member]; kernel_rfl) given (by kernel_rfl)
    ((gnuMatches member _).mpr (by kernel_rfl)) (.inr (by rw [job_]; kernel_rfl))

noncomputable def a : SystemLink.ObjectFile :=
  {PC.a0 with bytes := one, symbols := PC.a0.symbols.modify 2 fun s => {s with name := "g"}}

theorem read_a : SystemLink.ObjectFile.read "a.o" first = .ok a :=
  (plain_is "a.o" first).trans (by unfold a; rw [one_is]; kernel_rfl)

noncomputable def inputs : List SystemLink.Input := [.object a,.object b]

theorem edit_a : SystemLink.Finish.edit j1.finish o1 "a.o" false first = .ok a := by
  unfold SystemLink.Finish.edit
  rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,show j1.finish.exports = none from by kernel_rfl]
  simp only [ite_true,Option.isNone_none]
  change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read "a.o" first) = _
  rw [read_a]; kernel_rfl

theorem opens : go (System.opened j1) files = .ok (src,o1,inputs) := by
  have sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
  have target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
  have setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by
    rw [go_is]; kernel_rfl
  have reads : go (System.openInputs ⟨j1.finish,o1⟩ src.files) files = .ok inputs := by
    have da : (Disk.read "a.o" : Snapshot _).run files = .ok first := by kernel_rfl
    have db : (Disk.read "b.o" : Snapshot _).run files = .ok second := by kernel_rfl
    have oa := dispatch ⟨j1.finish,o1⟩ (flag 0) da regularFirst
    have ob := dispatch ⟨j1.finish,o1⟩ (flag 1) db callee
    rw [edit_a,← go_is] at oa
    rw [edit_b,← go_is] at ob
    rw [DriverRouteEvidence.Witness.named]
    unfold System.openInputs System.openInputs System.openInputs
    simp only [go_bind,oa,ob,Except.map,ok_bind,go_pure]
    rfl
  have gather : go (System.gathered j1 src o1) files = .ok inputs := by
    unfold System.gathered
    rw [show (o1.lazy && !j1.finish.wrap.isEmpty) = false from by kernel_rfl, ite_eq_right (by decide)]
    simp only [go_bind,reads,ok_bind]
    rw [go_is]; kernel_rfl
  unfold System.opened
  simp only [go_bind,sources,ok_bind,target,setting,gather]
  simp only [go_is]
  kernel_rfl

#print axioms opens
end LinkReference.Equivalence.DriverGnuDomain.MissingPair
