import MachoDylibCommands
import MachoReadWitness

/-! What `Pods` assumes can hold. -/
open Aeneas Aeneas.Std Result bald_macho_dylib bald_macho_types
open Stub (field)
namespace MachoDylibWitness
open MachoInput MachoReadWitness MachoDylibCommands
set_option maxRecDepth 8192

def id : Record := ⟨DylibCommand,DylibCommand.Insts.BytemuckPodPod,24,fun l c => c.current_version.val = num l 16 4 ∧ c.compatibility_version.val = num l 20 4,fun l _ =>
  ⟨0#u32,0#u32,0#u32,0#u32,scalar l 16,scalar l 20⟩,fun l _ => ⟨word ..,word ..⟩⟩
def info : Record := ⟨DyldInfoCommand,DyldInfoCommand.Insts.BytemuckPodPod,48,fun l c => c.export_off.val = num l 40 4 ∧ c.export_size.val = num l 44 4,fun l _ =>
  ⟨0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,scalar l 40,scalar l 44⟩,fun l _ => ⟨word ..,word ..⟩⟩

def all : List Record := [header,command,segment,section_,symtab,row,linked,four,id,info]

theorem apart : Apart all where
  names := by decide
  sizes e m := by
    simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · count_fields a,b,c,d,e,f,g,h
    · count_fields a,b
    · count_fields a,b,c,d,e,f,g,h,i,j,k
    · count_fields a,b,c,d,e,f,g,h,i,j,k,l
    · count_fields a,b,c,d,e,f
    · count_fields a,b,c,d,e
    · count_fields a,b,c,d
    · exact ⟨RecordSize.Count.index (T := Std.U32)⟩
    · count_fields a,b,c,d,e,f
    · count_fields a,b,c,d,e,f,g,h,i,j,k,l
  small e m := by
    simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

structure World
instance : Foreign World := {}

noncomputable instance : Calls World := by
  constructor <;> first
    | exact sizeOf_ all
    | exact readOf all
    | (intros; exact fail .undef)

/-- **`Pods` holds in this world,** where by `size_ok` and `read_ok` all these calls return. -/
theorem pods : Pods World where
  header := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := header) (by simp [all])
  command := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := command) (by simp [all])
  segment := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := segment) (by simp [all])
  section_ := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := section_) (by simp [all])
  symtab := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := symtab) (by simp [all])
  row := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := row) (by simp [all])
  linked := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := linked) (by simp [all])
  word := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := four) (by simp [all])
  id := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := id) (by simp [all])
  info := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := info) (by simp [all])

#print axioms pods

end MachoDylibWitness
