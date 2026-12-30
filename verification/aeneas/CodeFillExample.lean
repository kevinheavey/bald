import CodeFillRoutines
import DriverNoResolversTests

/-! `CodeFillRoutines.routines` for a program whose `.init` has two pieces, of 3 bytes and of 1 byte, with a gap of 5 bytes between them. The file is that of
[DriverNoResolversTests](../DriverNoResolversTests.lean), whose code has five no-ops there. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Meaning CodeFillRoutines
open SystemLink.Meaning.DriverNoResolvers.Tests (image)
namespace CodeFillExample
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def piece (index size : Nat) : Contribution := { (default : Contribution) with index := index, «name» := ".init", kind := 1, flags := 6, align := 8, size := size }
def program : Selection := { options := {}, link := ⟨{},#[]⟩, atoms := #[⟨0,piece 1 3⟩,⟨0,piece 2 1⟩] }
def places : Places := { startup := some (0,0), base := ((∅ : Std.HashMap Section Nat).insert (0,1) 0x4000c8).insert (0,2) 0x4000d0 }

theorem at_ : places.base[((0,1) : Section)]? = some 0x4000c8 ∧ places.base[((0,2) : Section)]? = some 0x4000d0 := by
  refine ⟨?_,by simp [places]⟩
  show (((∅ : Std.HashMap Section Nat).insert (0,1) 0x4000c8).insert (0,2) 0x4000d0)[((0,1) : Section)]? = _
  rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert_self]

theorem one (f : File) : Case.parts ⟨program,places,f⟩ (·.«name» == ".init") = some [(0,0x4000c8),(1,0x4000d0)] := by
  have all : (List.range program.atoms.size).filter (fun i => let d := program.atoms[i]!.data; d.size != 0 && d.«name» == ".init") = [0,1] := by decide +kernel
  show ((((List.range program.atoms.size).filter fun i => let d := program.atoms[i]!.data; d.size != 0 && d.«name» == ".init").mapM fun i =>
    let a := program.atoms[i]!; (places.base[(a.file,a.data.index)]?).map (i,·)) >>= fun found => some (found.mergeSort fun a b => a.2 ≤ b.2)) = _
  rw [all]
  have a : (places.base[(program.atoms[0]!.file,program.atoms[0]!.data.index)]?) = some 0x4000c8 := at_.1
  have b : (places.base[(program.atoms[1]!.file,program.atoms[1]!.data.index)]?) = some 0x4000d0 := at_.2
  simp only [List.mapM_cons,List.mapM_nil,a,b,Option.map_some]
  exact congrArg some (List.mergeSort_of_pairwise (by simp))

theorem none_ (f : File) : Case.parts ⟨program,places,f⟩ (·.«name» == ".fini") = some [] := by
  have all : (List.range program.atoms.size).filter (fun i => let d := program.atoms[i]!.data; d.size != 0 && d.«name» == ".fini") = [] := by decide +kernel
  show ((((List.range program.atoms.size).filter fun i => let d := program.atoms[i]!.data; d.size != 0 && d.«name» == ".fini").mapM fun i =>
    let a := program.atoms[i]!; (places.base[(a.file,a.data.index)]?).map (i,·)) >>= fun found => some (found.mergeSort fun a b => a.2 ≤ b.2)) = _
  rw [all]; simp

theorem opens : ∃ f, File.open image places.startup = .ok f ∧ f.view.offset image 0x4000cb 5 = some 203 ∧ f.bytes = image := by
  have ok : (match File.open image places.startup with
    | .error _ => false
    | .ok f => f.view.offset image 0x4000cb 5 == some 203) = true := by decide +kernel
  split at ok
  case h_1 => cases ok
  rename_i f opened
  refine ⟨f,opened,beq_iff_eq.mp ok,?_⟩
  unfold File.open at opened
  split at opened
  · exact congrArg File.bytes (Except.ok.inj opened).symm
  · cases opened

theorem runs : ∃ f, File.open image places.startup = .ok f ∧ Case.routines ⟨program,places,f⟩ = true := by
  obtain ⟨f,opened,near,own⟩ := opens
  refine ⟨f,opened,routines ⟨⟨[(0,0x4000c8),(1,0x4000d0)],?_,?_,fun x m => ?_⟩,.inl rfl⟩ ⟨⟨[],?_,rfl,fun x m => by cases m⟩,.inl rfl⟩⟩
  · exact one f
  · show Case.inTurn (Case.ordered ⟨program,places,f⟩) _ = true
    simp [Case.inTurn,Case.ordered,program]
  · obtain rfl : x = ((0,0x4000c8),(1,0x4000d0)) := by simpa using m
    have size : (Case.data ⟨program,places,f⟩ 0).size = 3 := by with_unfolding_all rfl
    dsimp only
    rw [size]
    refine ⟨by decide,203,?_,?_⟩
    · show f.view.offset f.bytes 0x4000cb 5 = _
      rw [own]; exact near
    · show SystemLink.Meaning.Case.idle 5 ((List.range 5).map fun n => Relr.Elf.bytes f.bytes (203+n)) = true
      rw [own]; decide +kernel
  · exact none_ f

/-- A gap of 13 bytes in `.init`, with any content and in LLD mode. -/
theorem gap : ∃ out : Slice Std.U8, (do
      let t ← bald_elf_code_fill.traps true (.from [46#u8,105#u8,110#u8,105#u8,116#u8] (by scalar_tac))
      bald_elf_code_fill.code_fill_for .X86_64 t (.from (List.replicate 13 0xcc#u8) (by simp; scalar_tac)) 7#u64) = ok out ∧ out.val.length = 13 ∧
    Case.idle 13 (out.val.map (·.val)) = true ∧ LinkObjects.StartupAudit.decode 13 (out.val.map (·.val)) = true := by
  obtain ⟨out,run,long,quiet⟩ := falls (title := .from [46#u8,105#u8,110#u8,105#u8,116#u8] (by scalar_tac)) (.inl (by simp)) true (.from (List.replicate 13 0xcc#u8) (by simp; scalar_tac)) 7#u64
  obtain ⟨out',run',long',reads⟩ := CodeFill.decodes .X86_64 (.inl rfl) (.from (List.replicate 13 0xcc#u8) (by simp; scalar_tac)) 7#u64
  have size : (.from (List.replicate 13 0xcc#u8) (by simp; scalar_tac) : Slice Std.U8).val.length = 13 := by simp
  rw [size] at long quiet long'
  have same := run
  rw [spared (.inl (by simp)) true,bind_ok] at same
  obtain rfl := Result.ok_injective (same.symm.trans run')
  rw [long'] at reads
  exact ⟨out,run,long,quiet,reads⟩

#print axioms runs
#print axioms gap
end CodeFillExample
