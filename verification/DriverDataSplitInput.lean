import DriverGnuDomainExamples
import DriverPositiveExampleCommand

/-! A static ld.bfd request in the Lean model. Keep the GNU as caller
(`lea f(%rip), %rax`) and both bytes of the provider's loaded payload.
Change only st_shndx of f, from .text to .data. -/
namespace LinkReference.Equivalence.DriverGnuDomain.DataSplit
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate DriverPositiveExample
open DriverRouteEvidence.Witness (args stateOf job_ j1 given plugged src o1 flag)
open PC (first a edit_a)
open SystemExample (b0 plain_is)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
set_option exponentiation.threshold 10000

-- .symtab starts at 448. ELF64 symbol 1 has st_shndx at 448 + 24 + 6.
def second : ByteArray := LinkShared.second.set! 478 2

theorem retarget : number LinkShared.second 478 2 = 1 ∧ number second 478 2 = 2 := by
  decide +kernel

def files : Files where
  read p := if p = "a.o" then some first else if p = "b.o" then some second else none

-- Check the packed value against the changed bytes before using it for cbv.
computed packed : Nat := LinkShared.Run.twoNumber + 2^(8*478)
opaque pack : {b : ByteArray // b = second} := ⟨second,rfl⟩
def two := pack.val
theorem two_is : two = second := pack.property
theorem two_size : two.size = 536 := by rw [two_is]; decide +kernel
theorem two_bytes (p : Nat) : bytes two p = packed >>> (8*p) % 256 := by
  have small : packed < 2^(8*536) := by decide +kernel
  have eq : second = Literal.file 536 packed := by kernel_rfl
  rw [two_is,eq,Literal.file_bytes small]

attribute [cbv_opaque] two
attribute [cbv_eval] two_size two_bytes
theorem two_get (p : Nat) : two.get! p = UInt8.ofNat (packed >>> (8*p) % 256) := by rw [SparseFile.get_byte,two_bytes]
theorem two_extract (i j : Nat) : two.extract i j =
    ⟨((List.range (min j two.size - i)).map fun k => UInt8.ofNat (packed >>> (8*(i+k)) % 256)).toArray⟩ :=
  SparseFile.number_extract two_bytes i j
attribute [cbv_eval] two_get two_extract

theorem regularSecond : regular second = true := by
  rw [← two_is]
  decide_cbv

theorem member : Domain files args := by
  refine ⟨true,["a.o","b.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide +kernel,by decide +kernel,rfl,first,by kernel_rfl,caller⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,second,by kernel_rfl,regularSecond⟩

theorem hands : HandsFor inv files args j1 := by
  rw [← job_]
  exact .intro (words := args) (by rw [expansion member]; rfl) plugged
    (s := stateOf) (by rw [interpret member]; kernel_rfl) given (by kernel_rfl)
    ((gnuMatches member _).mpr (by kernel_rfl)) (.inr (by rw [job_]; kernel_rfl))

noncomputable def b : SystemLink.ObjectFile :=
  {b0 with bytes := two, symbols :=
    #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"f",1,0,0,.inside 2,0,0,0⟩]}

-- Rewrite the singleton array pattern before cbv tries to generate its
-- matcher equations. Both failure cases still pass the original array.
open Relr.Elf.Objects in
private theorem singletonTable (xs : Array Relr.Elf.Objects.Section)
    (g : Relr.Elf.Objects.Section → Except String FileInfo)
    (e : Array Relr.Elf.Objects.Section → Except String FileInfo) :
    Format.readInfo.match_6 (motive := fun _ => Except String FileInfo) xs g e =
      match xs.toList with
      | [st] => g st
      | _ => e xs := by
  obtain ⟨_ | ⟨st, _ | ⟨y, ys⟩⟩⟩ := xs <;> rfl

theorem read_b : SystemLink.ObjectFile.read "b.o" second = .ok b :=
  (plain_is "b.o" second).trans (by
    rw [← two_is]
    simp only [SystemExample.plain, Format.readInfo, ↓singletonTable]
    cbv)

noncomputable def inputs : List SystemLink.Input := [.object a,.object b]

theorem edit_b : SystemLink.Finish.edit j1.finish o1 "b.o" false second = .ok b := by
  -- Keep conversion from decoding the concrete file again under the maps.
  suffices ∀ x, SystemLink.ObjectFile.read "b.o" x = .ok b →
      SystemLink.Finish.edit j1.finish o1 "b.o" false x = .ok b from this second read_b
  intro x hx
  unfold SystemLink.Finish.edit
  rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,show j1.finish.exports = none from by kernel_rfl]
  simp only [ite_true,Option.isNone_none]
  change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read "b.o" x) = _
  rw [hx]; kernel_rfl

theorem opens : go (System.opened j1) files = .ok (src,o1,inputs) := by
  have sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
  have target : go (System.target src) files = .ok .x86 := by rw [go_is]; kernel_rfl
  have setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by
    rw [go_is]; kernel_rfl
  have reads : go (System.openInputs ⟨j1.finish,o1⟩ src.files) files = .ok inputs := by
    have da : (Disk.read "a.o" : Snapshot _).run files = .ok first := by kernel_rfl
    have db : (Disk.read "b.o" : Snapshot _).run files = .ok second := by kernel_rfl
    have oa := dispatch ⟨j1.finish,o1⟩ (flag 0) da caller
    have ob := dispatch ⟨j1.finish,o1⟩ (flag 1) db regularSecond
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
end LinkReference.Equivalence.DriverGnuDomain.DataSplit
