import DriverProductionParse
import ParsePlainCases

/-! Exercise the Probe boundary on an ELF64 relocatable file with a
non-power-of-two alignment and vary both IR prefixes and conversion marks. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace LinkReference.Equivalence.DriverProductionParse
open bald_input_parse bald_input_parse.Sample
open Relr.Elf.Objects (readInfoAs)
set_option maxRecDepth 16384

/-- A null section, a shared string table and a symbol table with just
the null symbol. Give the string table alignment
6. Select .gnu.lto_ or .gnu.offload_lto_.opts, varying the last byte
of the prefix. Both strings are followed by a zero. -/
private def tiny (host : Bool) (last : UInt8) (msb narrow : UInt8 := 0) : ByteArray :=
  ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,msb,narrow,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,64,0,3,0,1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
  24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,1,0,0,0,0,0,0,
  24,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,
  0,46,103,110,117,46,if host then 108 else 111,if host then 116 else 102,
  if host then 111 else 102,if host then last else 108,if host then 0 else 111,
  97,100,95,108,116,111,95,46,111,112,116,if host then 0 else last,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

private def info : Relr.Elf.Objects.FileInfo :=
  ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,3,0,256,24,0,0,0⟩,⟨2,2,0,280,24,1,1,24⟩],2,#[⟨[],0,0,0,0,0⟩]⟩

private theorem read_tiny {b : ByteArray}
    (h : (match readInfoAs 8 1 b with
      | .ok f => decide (f = info)
      | .error _ => false) = true) : readInfoAs 8 1 b = .ok info := by
  split at h
  · rename_i r
    rw [r,of_decide_eq_true h]
  · cases h

private def Check (b : ByteArray) (want : Bool) : Prop :=
  readInfoAs 8 1 b = .ok info ∧ plainSections b info = true ∧ noIR b info = want

theorem prefix_controls :
    Check (tiny true 95) false ∧ Check (tiny true 88) true ∧
    Check (tiny false 115) false ∧ Check (tiny false 88) true := by
  refine ⟨?_,?_,?_,?_⟩ <;> exact ⟨read_tiny (by decide +kernel),by decide +kernel,by decide +kernel⟩

theorem mark_controls :
    Malformed (tiny true 88 2 0) info ∧ Malformed (tiny true 88 0 1) info :=
  ⟨.marked (.inl (by decide +kernel)),.marked (.inr (by decide +kernel))⟩

/-- The near miss on the offload prefix still needs the alignment retry. -/
theorem repaired_control (wide : System.Platform.numBits = 64) (par) :
    ∃ (d : Slice Std.U8) (a : _), bytes d.val = tiny false 88 ∧
      object_file (σ := World) par storage (toStr "retry.o") d
        { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none } =
        ok (.Ok (some a)) ∧ a.cache_record = none ∧ a.data = d := by
  have domain : ordinary (tiny false 88) info = true := by decide +kernel
  have sound : ¬Malformed (tiny false 88) info := clean_sound (by decide +kernel)
  have := quiet
  have := quiet_tables
  have := quiet_classes
  obtain ⟨d,a,eq,_,run,empty,data,_⟩ := direct wide layouts relas ids (blames wide) par storage
    none "retry.o" (by rw [Std.U32.max_eq]; decide +kernel) (tiny false 88) rfl prefix_controls.2.2.2.1 domain sound
  exact ⟨d,a,eq,run,empty,data⟩

#print axioms prefix_controls
#print axioms mark_controls
#print axioms repaired_control
end LinkReference.Equivalence.DriverProductionParse
