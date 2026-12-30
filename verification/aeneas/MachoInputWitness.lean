import MachoInputBytes
import MachoReadWitness

/-! What `Pods` assumes can hold. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_types
open Stub (field)
namespace MachoInputWitness
open MachoInput MachoReadWitness
set_option maxRecDepth 8192

def dysymtab : Record := ⟨DysymtabCommand,DysymtabCommand.Insts.BytemuckPodPod,80,fun l t => t.indirectsymoff.val = num l 56 4 ∧ t.nindirectsyms.val = num l 60 4,fun l _ =>
  ⟨0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,scalar l 56,scalar l 60,0#u32,0#u32,0#u32,0#u32⟩,fun l _ => ⟨word ..,word ..⟩⟩
def reloc : Record := ⟨RelocationInfo,RelocationInfo.Insts.BytemuckPodPod,8,RelocOf,fun l _ =>
  ⟨signed l 0,scalar l 4⟩,fun l _ => ⟨signed_is ..,word ..⟩⟩
def build : Record := ⟨BuildVersionCommand,BuildVersionCommand.Insts.BytemuckPodPod,24,fun l c => c.platform.val = num l 8 4 ∧ c.minos.val = num l 12 4,fun l _ =>
  ⟨0#u32,0#u32,scalar l 8,scalar l 12,0#u32,0#u32⟩,fun l _ => ⟨word ..,word ..⟩⟩
def eight : Record := ⟨Std.U64,U64.Insts.BytemuckPodPod,8,fun l x => x.val = num l 0 8,fun l _ =>
  scalar l 0,fun l _ => wide ..⟩

def all : List Record := [header,command,segment,section_,symtab,dysymtab,row,reloc,linked,build,four,eight]

theorem apart : Apart all where
  names := by decide
  sizes e m := by
    simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · count_fields a,b,c,d,e,f,g,h
    · count_fields a,b
    · count_fields a,b,c,d,e,f,g,h,i,j,k
    · count_fields a,b,c,d,e,f,g,h,i,j,k,l
    · count_fields a,b,c,d,e,f
    · count_fields a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t
    · count_fields a,b,c,d,e
    · count_fields a,b
    · count_fields a,b,c,d
    · count_fields a,b,c,d,e,f
    · exact ⟨RecordSize.Count.index (T := Std.U32)⟩
    · exact ⟨RecordSize.Count.index (T := Std.U64)⟩
  small e m := by
    simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

structure World
instance : Foreign World := ⟨Unit⟩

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
  dysymtab := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := dysymtab) (by simp [all])
  row := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := row) (by simp [all])
  reloc := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := reloc) (by simp [all])
  linked := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := linked) (by simp [all])
  build := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := build) (by simp [all])
  word := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := four) (by simp [all])
  wide := holds apart (fun _ => rfl) (fun _ _ _ => rfl) (e := eight) (by simp [all])

#print axioms pods

end MachoInputWitness
