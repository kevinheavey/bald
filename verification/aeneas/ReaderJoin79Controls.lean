import ReaderJoin79Stage
import DriverPCNumberExamples
import ReaderFlagsExamples

/-! The selected PC32 caller and standalone stack-note cases. Positive
cases exercise the returning parser model. The negative cases test the
input boundary independently of the translated parser. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.ReaderJoin79.Controls
open DriverProductionCarry Model
open scoped Model
open Relr.Elf.Objects (readInfoAs sectionNames)
open SystemLink.ReaderFlags
open SystemLink.ReaderFlags.Examples (suffix plain exec)
open bald_output_apply_types.bald_input_origin (Origin)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private instance (hs : List SystemLink.ReaderFlags.Header) : Decidable (Ordinary hs) := by
  unfold Ordinary
  infer_instance

private def accepts (b : ByteArray) : Bool :=
  match readInfoAs 8 1 b with
  | .ok f => sectionNames b != 0 && DriverProductionParse.ordinary b f && decide (Ordinary (headers b f))
  | .error _ => false

private theorem eligible {b} (h : accepts b = true) : EligibleBytes b := by
  unfold accepts at h
  split at h
  · rename_i f old
    simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
    refine ⟨h.1.1,fun g read => ?_⟩
    cases Except.ok.inj (old.symm.trans read)
    exact ⟨h.1.2,h.2⟩
  · contradiction

open DriverPCNumber.Examples DriverPositiveExample.PC in
/-- Slot zero of the selected program. Read out the actual relocated
field's record, including the two's-complement representation of -4. -/
theorem caller (wide : System.Platform.numBits = 64) (par : bald_par.Par) (origin : Origin) :
    ∃ keys, ∃ u : BaldStage.Parsed (Kept World), KeysOf (σ := World) Sample.storage keys ∧
      ReaderFlags.stack u.file.section_features = none ∧ u.file.e_flags.val = 0 ∧
      (u.rows 1).map BaldStage.record = [⟨3,2,2,2^64-4⟩] ∧
      ∀ s, let t := stage s par src.path keys
           t.parse (src.bytes,origin) = some u ∧ At t (src.bytes,origin) := by
  have path : src.path = "a.o" := by kernel_rfl
  have data : src.bytes = first := (show src.bytes = one by kernel_rfl).trans one_is
  obtain ⟨raw,f,u,keys,sel,out,hash,at_⟩ := at_selected wide par origin asked unexcused
    (Array.mem_of_getElem? srcAt) (by rw [data,← one_is,one_size]; decide)
    (by rw [path,Std.U32.max_eq]; decide +kernel) (by rw [data]; exact eligible (by decide +kernel))
  refine ⟨keys,u,hash,out.note_eq.trans (by kernel_rfl),out.flags_eq.trans (by kernel_rfl),?_,at_⟩
  have old := sel.old
  rw [data] at old
  have test : (match readInfoAs 8 1 first with
    | .ok info => info.sections.toList.any fun s => s.index == 1 && s.flags &&& 2 != 0 &&
        s.flags &&& 0x800 == 0 && Edited.rowsFor first info s == some [⟨3,2,2,2^64-4⟩]
    | .error _ => false) = true := by decide +kernel
  rw [old] at test
  obtain ⟨s,mem,ok⟩ := List.any_eq_true.mp test
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  rw [← ok.1.1.1]
  exact out.delivered.1.relocations s mem ok.1.1.2 ok.1.2 _ (by rw [data]; exact ok.2)

/-- Add a null symbol and its table so the same fixtures also exercise
the well-formedness check for the GNU presence theorem. -/
private def fixture (x y : UInt8 × UInt8 × Nat) (flags : Nat) : ByteArray :=
  let z := fun n => List.replicate n (0 : UInt8)
  let w := fun n : Nat => [n.toUInt8,(n/256).toUInt8,(n/65536).toUInt8,(n/16777216).toUInt8]
  let sec := fun (n,k,bits) => [n,0,0,0,k,0,0,0] ++ w bits ++ z 52
  ⟨Array.mk ([127,69,76,70,2,1,1] ++ z 9 ++ [1,0,62,0,1] ++ z 19 ++
    [64] ++ z 7 ++ w flags ++ [64] ++ z 5 ++ [64,0,5,0,1,0] ++
    z 64 ++ z 4 ++ [3] ++ z 19 ++ w 384 ++ z 4 ++ w 34 ++ z 28 ++
    z 4 ++ w 2 ++ z 16 ++ w 424 ++ z 4 ++ w 24 ++ z 4 ++ w 1 ++ w 1 ++ w 8 ++ z 4 ++ w 24 ++ z 4 ++
    sec x ++ sec y ++ [0] ++ ".note.GNU-stack".toUTF8.data.toList ++ [0] ++
    ".note.GNU-stackX".toUTF8.data.toList ++ [0] ++ z 6 ++ z 24)⟩

private def check (b : ByteArray) (request : Option Bool) (flags : Nat) : Bool :=
  match readInfoAs 8 1 b, SystemLink.ObjectFile.read "n.o" b with
  | .ok f, .ok o => accepts b && Sample.clean b f && o.machine == .x86 &&
      note o.sections.toList == request && o.execStack == request.getD false && o.flags == flags
  | _, _ => false

private theorem run (wide : System.Platform.numBits = 64) (par : bald_par.Par) (origin : Origin)
    {b request flags} (pass : check b request flags = true) :
    ∃ f u, Joined (reader (σ := World) par Sample.storage origin) "n.o" b origin f
      request (request.getD false) flags u := by
  have := Model.quiet
  have : QuietTables World := ⟨Sample.quiet_tables.slot⟩
  have : QuietClasses World := ⟨Sample.quiet_classes.hinter,Sample.quiet_classes.threads⟩
  unfold check at pass
  rw [SystemExample.plain_is] at pass
  split at pass
  · rename_i f o old read
    simp only [Bool.and_eq_true,beq_iff_eq] at pass
    obtain ⟨⟨⟨⟨⟨ok,clean⟩,machine⟩,seen⟩,stack⟩,word⟩ := pass
    rw [← SystemExample.plain_is] at read
    obtain ⟨u,h⟩ := ReaderJoin79.join (contracts wide par origin) Model.flags
      (by rw [Std.U32.max_eq]; decide +kernel) (Sample.clean_sound clean) old read machine (eligible ok)
    rw [seen,stack,word] at h
    exact ⟨f,u,h⟩
  · contradiction

theorem requests (wide : System.Platform.numBits = 64) (par : bald_par.Par) (origin : Origin) :
    ∀ pair ∈ [(suffix,suffix,none,0),(plain,suffix,some false,0x812345fe),
      (exec,(1,1,4),some true,0xffffffff)],
    ∃ f u, Joined (reader (σ := World) par Sample.storage origin) "n.o"
      (fixture pair.1 pair.2.1 pair.2.2.2) origin f pair.2.2.1 (pair.2.2.1.getD false) pair.2.2.2 u := by
  intro pair mem
  apply run wide par origin
  unfold check
  rw [SystemExample.plain_is]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide +kernel

/-- A conflicting request, SHF_ALLOC, SHF_EXCLUDE and the wrong type
all fail the ordinary-note test even though both reference reads succeed. -/
private def outside (b : ByteArray) :=
  match readInfoAs 8 1 b, SystemLink.ObjectFile.read "n.o" b with
  | .ok f, .ok o => sectionNames b != 0 && DriverProductionParse.ordinary b f &&
      !decide (Ordinary (headers b f)) &&
      (headers b f).foldl observe none != note o.sections.toList && !accepts b
  | _, _ => false

theorem controls :
    outside (fixture plain exec 0) = true ∧ outside (fixture (1,1,6) suffix 0) = true ∧
    outside (fixture (1,1,0x80000004) suffix 0) = true ∧ outside (fixture (1,8,4) suffix 0) = true ∧
    check (fixture plain suffix 0x812345fe) none 0x812345fe = false ∧
    check (fixture plain suffix 0x812345fe) (some false) 0x012345fe = false := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    first | unfold outside | unfold check
    rw [SystemExample.plain_is]
    decide +kernel

#print axioms caller
#print axioms requests
#print axioms controls
end LinkReference.Equivalence.ReaderJoin79.Controls
