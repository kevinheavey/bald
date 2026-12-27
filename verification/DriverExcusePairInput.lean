import DriverPositiveExampleCommand
import DriverPositiveExampleValid
import DriverDomainByteControls

/-! Change r_info in the RELA entry at 0xa8 and reopen the files under
the same GNU job. Symbol 2 is f in b.o, symbol 1 is the local section's
_start. These are controls on selection, independent of output writing. -/
namespace LinkReference.Equivalence.DriverExcusePair
open CoreLink LinkEvaluate DriverPositiveExample
open DriverRouteEvidence.Witness (args j1 src o1 stateOf job_ plugged given)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def input (sym : UInt8) : ByteArray := (PC.first.set! 0xb0 13).set! 0xb4 sym
attribute [cbv_opaque] input

def disk (sym : UInt8) : Files :=
  {PC.files with read := fun path => if path == "a.o" then some (input sym) else PC.files.read path}

def object (sym : UInt8) : SystemLink.ObjectFile :=
  {PC.a0 with bytes := input sym, sections := PC.a0.sections.modify 1 fun t =>
    {t with relocs := #[⟨3,13,sym.toNat,-4,none,none⟩]}}

noncomputable def inputs (sym : UInt8) : List SystemLink.Input :=
  [.object (object sym),.object SystemExample.b]

-- Each invocation checks two closed computations in the kernel.
namespace Cross
abbrev sym : UInt8 := 2
end Cross
namespace Same
abbrev sym : UInt8 := 1
end Same

open Lean Elab Command in
set_option hygiene false in
elab "both_targets" cs:command* "end_targets" : command => do
  for n in [`Cross,`Same] do
    let id := mkIdent n
    elabCommand (← `(namespace $id))
    for c in cs do elabCommand c
    elabCommand (← `(end $id))

-- Keep the two array updates opaque while rewriting the readers. The
-- equality restores the actual edited bytes for the remaining kernel checks.
private opaque saved (sym : UInt8) : {b : ByteArray // b = input sym} := ⟨_, rfl⟩

-- Both edits are inside the 760-byte object. Read the other bytes from
-- the checked PC32 literal, including when the parser takes bytes as a function.
open Relr.Elf in
private theorem inputBytes (sym : UInt8) (p : Nat) :
    bytes (saved sym).val p = if 0xb4 = p then sym.toNat else if 0xb0 = p then 13
      else PC.oneNumber >>> (8*p) % 256 := by
  rw [(saved sym).property]
  unfold input
  rw [← PC.one_is, DriverDomainByteControls.setByte, DriverDomainByteControls.setByte,
    ByteArray.size_set!, PC.one_size, PC.one_bytes]
  by_cases hi : 0xb4 = p
  · subst p; rfl
  by_cases lo : 0xb0 = p
  · subst p; rfl
  simp [hi, lo]

private theorem inputSize (sym : UInt8) : (saved sym).val.size = 760 := by
  rw [(saved sym).property]
  unfold input
  rw [← PC.one_is, ByteArray.size_set!, ByteArray.size_set!, PC.one_size]

both_targets
open Relr.Elf Relr.Elf.Objects in
private theorem readInput : SystemLink.ObjectFile.read "a.o" (input sym) = .ok (object sym) := by
  rw [SystemExample.plain_is, ← (saved sym).property]
  delta SystemExample.plain SystemLink.Machine.ofFile SystemLink.Machine.read
    Format.of Format.readInfo Format.sectionCount Format.sectionNames Format.sections
    Format.readSection Format.sectionAlign Format.readSymbol Format.address Format.number
    nameAt stringAt number
  -- Rewrite reads under the parser without reducing its array matches.
  simp -iota only [funext (inputBytes sym), inputSize]
  rw [(saved sym).property]
  kernel_rfl

open Relr.Elf Relr.Elf.Objects in
theorem healthy : Healthy (input sym) := by
  rw [← (saved sym).property]
  apply valid_sound
  delta valid readInfoAs readInfoFor readSection indexedSymbols indexedSymbol
    resolveIndex readSymbol indexTable directoryEncoding sectionCount sectionNames
    clean fine headerField closed number nameAt stringAt label filled StaticRelocations.row
  simp only [funext (inputBytes sym), inputSize]
  rw [(saved sym).property]
  decide +kernel

theorem hands : HandsFor (.driver "ld.bfd") (disk sym) args j1 := by
  have h : HandsFor (.driver "ld.bfd") (disk sym) args stateOf.job :=
    .intro (words := args) (by kernel_rfl) plugged (by kernel_rfl) given (by kernel_rfl)
      ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl))
      (.inr (by rw [job_]; kernel_rfl))
  rwa [job_] at h

theorem opens : go (System.opened j1) (disk sym) = .ok (src,o1,inputs sym) := by
  have comp : go (Command.compiled "a.o" (input sym)) (disk sym) = .ok () := by
    rw [← (saved sym).property]
    delta Command.compiled Command.isBitcode Command.slim Relr.Elf.number
    simp only [funext (inputBytes sym), inputSize]
    rw [go_is]; kernel_rfl
  have elf : SystemLink.isElf (input sym) = true := by decide +kernel
  have kind : ((Relr.Elf.Format.of (input sym)).number (input sym) 16 2 == 3) = false := by decide +kernel
  have edit : SystemLink.Finish.edit j1.finish o1 "a.o" false (input sym) = .ok (object sym) := by
    -- Keep the reader abstract while reducing the two option branches.
    -- Otherwise conversion can decode the concrete file again before rewriting.
    suffices ∀ b, SystemLink.ObjectFile.read "a.o" b = .ok (object sym) →
        SystemLink.Finish.edit j1.finish o1 "a.o" false b = .ok (object sym) from
      this _ readInput
    intro b read
    unfold SystemLink.Finish.edit
    rw [show j1.finish.wrap.isEmpty = true from by kernel_rfl,
      show j1.finish.exports = none from by kernel_rfl]
    simp only [ite_true,Option.isNone_none]
    change (_ <$> _ <$> _ <$> _ <$> SystemLink.ObjectFile.read "a.o" b) = _
    rw [read]; kernel_rfl
  have a : go (System.openInput ⟨j1.finish,o1⟩ (.file "a.o" (PC.flag 0))) (disk sym) =
      .ok (.object (object sym)) := by
    have bytes : go (Disk.read "a.o") (disk sym) = .ok (input sym) := by rw [go_is]; kernel_rfl
    unfold System.openInput System.Reader.object
    simp only [go_bind,bytes,ok_bind,comp,elf,kind,go_lift,edit,go_pure,ite_true,
      Bool.false_eq_true,ite_false]
  have b : go (System.openInput ⟨j1.finish,o1⟩ (.file "b.o" (PC.flag 1))) (disk sym) =
      .ok (.object SystemExample.b) := by
    have bytes : go (Disk.read "b.o") (disk sym) = .ok LinkShared.second := by rw [go_is]; kernel_rfl
    have compiled : go (Command.compiled "b.o" LinkShared.second) (disk sym) = .ok () := by
      rw [← LinkShared.Run.two_is]
      delta Command.compiled Command.isBitcode Command.slim Relr.Elf.number
      simp only [funext LinkShared.Run.two_bytes, LinkShared.Run.two_size]
      rw [go_is]; kernel_rfl
    unfold System.openInput System.Reader.object
    simp only [go_bind,bytes,ok_bind,compiled,PC.elf_b,PC.kind_b,go_lift,PC.edit_b,go_pure,
      ite_true,Bool.false_eq_true,ite_false]
  have all : go (System.openInputs ⟨j1.finish,o1⟩ src.files) (disk sym) = .ok (inputs sym) := by
    rw [PC.named]
    unfold System.openInputs System.openInputs System.openInputs
    simp only [go_bind,a,b,ok_bind,go_pure]; rfl
  have gathered : go (System.gathered j1 src o1) (disk sym) = .ok (inputs sym) := by
    unfold System.gathered
    simp only [show o1.lazy = false from by kernel_rfl,Bool.false_and,Bool.false_eq_true,
      ite_false,go_bind,all,ok_bind]
    rw [go_is]; kernel_rfl
  have sources : go j1.read (disk sym) = .ok (src,none) := by rw [go_is]; kernel_rfl
  have target : go (System.target src) (disk sym) = .ok .x86 := by rw [go_is]; kernel_rfl
  have settings : go (System.settings (System.yielding j1) .x86 none) (disk sym) = .ok o1 := by
    rw [go_is]; kernel_rfl
  have behind : go (System.behind j1 src o1 (inputs sym)) (disk sym) = .ok [] := by
    rw [go_is]; kernel_rfl
  unfold System.opened
  simp only [go_bind,sources,ok_bind,target,settings,gathered,
    show (inputs sym).isEmpty = false from rfl,Bool.false_eq_true,ite_false,behind,go_lift]
  kernel_rfl

#print axioms healthy
#print axioms hands
#print axioms opens
end_targets
end LinkReference.Equivalence.DriverExcusePair
