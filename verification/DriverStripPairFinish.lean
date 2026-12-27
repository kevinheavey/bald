import DriverStripPairBytes
import DriverPositiveExampleFinish

/-! Finish the PC32 image with its symbol table. Keep the rebuilt
header and tail separate so the ELF reader can index the result cheaply. -/
namespace LinkReference.Equivalence.DriverStripPair
open LinkObjects Relr.Elf LinkEvaluate DriverPositiveExample.PC
open DriverRouteEvidence.Witness (j1)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

private theorem join_eq (f : Format) (b : ByteArray) (cut shoff count names : Nat) (t : ByteArray) :
    LinkFinish.join f b cut shoff count names t =
      rebuilt (b.extract 0 f.tableField ++ f.encode f.word shoff ++
        b.extract (f.tableField+f.word) (f.header-4) ++ f.encode 2 count ++ f.encode 2 names)
        b f.header cut t := by
  simp only [LinkFinish.join,rebuilt,ByteArray.append_assoc]

private theorem rebuilt_get (h b : ByteArray) (s c : Nat) (t : ByteArray) (i : Nat) :
    (rebuilt h b s c t).get! i = UInt8.ofNat (bytes (rebuilt h b s c t) i) :=
  SparseFile.get_byte _ _

attribute [local cbv_opaque] LinkFinish.join rebuilt
attribute [local cbv_eval] join_eq rebuilt_size rebuilt_bytes rebuilt_get rebuilt_extract

noncomputable def stage (m : LinkFinish.Strip) :=
  SystemLink.Finish.stage {j1.finish with strip := m} image

evaluated full : ResultOf LinkFinish.Outcome := (stage .nothing).run Command.fixedBytes file
evaluated debug : ResultOf LinkFinish.Outcome := (stage .debug).run Command.fixedBytes file

noncomputable def visible : ByteArray :=
  match full with
  | .ok y => y.file
  | .error _ => .empty

theorem finished (m : LinkFinish.Strip) :
    ∃ y, (stage m).run Command.fixedBytes own = .ok y ∧
      y.file = (match m with | .all => own | _ => visible) := by
  cases m
  · rw [← file_is,full_is]; unfold full; exact ⟨_,rfl,rfl⟩
  · rw [← file_is,debug_is]; unfold debug; exact ⟨_,rfl,rfl⟩
  · exact runs

/-- Require successful ELF and symbol decoding, and distinguish an absent
table from a present table with no matching definitions. -/
def inspect (b : ByteArray) : ResultOf (Bool × Bool × Bool × Nat × Nat × Nat × Nat) := do
  let x ← LinkFinish.Image.read b
  let symbols ← x.symbols
  let found := fun (name : String) (addr : Nat) => symbols.any fun s =>
    s.name == LinkEdit.ascii name && s.defined && s.binding == 1 && !s.hidden && s.value == addr
  return (x.rows.any (·.kind == 2),found "_start" 0x401000,found "f" 0x401008,
    number b 16 2,number b 18 2,number b 24 8,number b 4099 4)

theorem present : inspect visible = .ok (true,true,true,2,62,0x401000,1) := by cbv
theorem absent : inspect own = .ok (false,false,false,2,62,0x401000,1) := by
  rw [← file_is]; cbv

#print axioms finished
#print axioms present
#print axioms absent
end LinkReference.Equivalence.DriverStripPair
