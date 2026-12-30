import ProgramExample
import LayoutEdges
import EdgeParts

/-! The names of the edges for the image of `PlacesExample`: a note, code, thread-local data under RELRO, data and `.bss`. -/
open Aeneas Aeneas.Std Result
set_option maxRecDepth 100000
namespace EdgeNamesExample
open Sample PlacesExample StepExample LoadStage LayoutStage EdgeStage
open bald_layout_linker_names (ImageEdges)

/-- All five sections have memory. -/
def image_ : List Out := addresses.outputs

instance (o : Out) : Decidable (zero o) := by unfold zero; infer_instance
instance (o : Out) : Decidable (EdgeStage.code o) := by unfold EdgeStage.code; infer_instance
instance (o : Out) : Decidable (writes o) := by unfold writes; infer_instance
instance (o : Out) : Decidable (bss_ o) := by unfold bss_; infer_instance
instance (r : Nat × Nat) (o : Out) : Decidable (protected_ r o) := by unfold protected_; infer_instance

/-- The number of a section says what it is. -/
theorem by_number : ∀ k : Fin 5, let o := image_[k.val]'k.isLt
    (zero o ↔ k.val = 4) ∧ (EdgeStage.code o ↔ k.val = 1) ∧ (writes o ↔ 2 ≤ k.val) ∧ (bss_ o ↔ k.val = 4) ∧ (protected_ (4206584,4206592) o ↔ k.val = 2) := by decide +kernel

theorem at_ {k : Nat} {o : Out} (f : image_[k]? = some o) : k < 5 ∧ (zero o ↔ k = 4) ∧ (EdgeStage.code o ↔ k = 1) ∧ (writes o ↔ 2 ≤ k) ∧ (bss_ o ↔ k = 4) ∧
    (protected_ (4206584,4206592) o ↔ k = 2) := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp f
  exact ⟨h,by_number ⟨k,h⟩⟩

theorem whole : Image addresses.outputs image_ := ⟨.refl _,fun _ m _ _ _ => m⟩

theorem usual_ : EdgeStage.Usual image_ where
  alive := by decide +kernel
  small := by decide +kernel
  bss := fun i j o p lt f g b => by have := (at_ f).2.2.2.2.1.mp b; have := (at_ g).1; omega
  code := fun i j k o p q lo hi f g _ x y => by have := (at_ f).2.2.1.mp x; have := (at_ g).2.2.1.mp y; omega

/-- `_end`, `_edata`, `etext` and `__bss_start`. -/
def edges_ : ImageEdges := {header := some 4194304#u64,base := 4194304#u64,exec_end := 4198500#u64,file_backed_end := 4206616#u64,bss_start := 4206624#u64,«end» := 4210720#u64,lld := false}

theorem ends : ∃ k o, LastCode image_ k ∧ image_[k]? = some o ∧ edges_.exec_end.val = fin o :=
  ⟨1,_,⟨⟨_,rfl,by decide +kernel⟩,fun o f c => by have := (at_ f).2.2.1.mp c; omega⟩,rfl,by decide +kernel⟩

theorem last_data : LastData image_ (4206584,4206592) 3 :=
  ⟨⟨_,rfl,by decide +kernel,by decide +kernel⟩,fun n o lt f => .inl ((at_ f).2.1.mpr (by have := (at_ f).1; omega))⟩

/-! ## What the linker computes -/

inductive World : Type
instance : bald_layout_symbol_range.Foreign World := by constructor <;> exact Unit
instance : bald_layout_symbol_range.Calls World := by constructor <;> (intros; exact default)

def seen (s : Step.Section) : Seen World :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := none, align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank
    mbind_node := s.mbind_node, inputs := (), script_name_primary := s.script_name_primary, backend_metadata := (), script_input_policy := () }

def outsecs : Slice (Seen World) := .from (placed.map seen) (by simp [placed]; scalar_tac)
def numbers : Slice bald_layout_symbol_range.bald_layout_merge_types.OutputSectionId := .from [0#u32,1#u32,2#u32,3#u32,4#u32] (by simp; scalar_tac)

theorem alike : List.Forall₂ Alike (placed.map seen) image_ := by
  have h (s : Step.Section) : Alike (seen s) (staged s) := ⟨rfl,rfl,rfl,rfl⟩
  exact .cons (h _) (.cons (h _) (.cons (h _) (.cons (h _) (.cons (h _) .nil))))

/-- **The linker finds the five sections**, and from them the edges, whatever its code for all other links would say. -/
theorem example_split (general : Std.U64 × Std.U64 × Std.U64 × Std.U64) :
    (∃ v image, bald_layout_symbol_range.edges.placed outsecs numbers false none = ok v ∧ List.Forall₂ Alike v.val image ∧ Image addresses.outputs image) ∧
      ∃ code_ data_ bss_ end_, bald_layout_symbol_range.edges.proved general outsecs (some (seen (settled bss 4206624#u64 12312#u64))) (4206584#u64,4206592#u64) = ok (code_,data_,bss_,end_) ∧
        ∀ e : ImageEdges, e.exec_end = code_ → e.file_backed_end = data_ → e.bss_start = bss_ → e.end.val = (end_.val + 7) / 8 * 8 →
          (∃ k o, LastCode image_ k ∧ image_[k]? = some o ∧ e.exec_end.val = fin o) ∧ Split e image_ ProgramExample.code 0 := by
  constructor
  · obtain ⟨v,image,run,same,is,-⟩ := image_taken (σ := World) (outsecs := outsecs) (order := numbers) (picked := placed.map seen)
      (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil))))) alike (by decide +kernel)
    exact ⟨v,image,run,same,is⟩
  · have late : ∀ (i j : Nat) o p, i < j → image_[i]? = some o → image_[j]? = some p → writes o → writes p := fun i j o p lt f g w =>
      (at_ g).2.2.2.1.mpr (by have := (at_ f).2.2.2.1.mp w; omega)
    obtain ⟨a,b,c,d,run,rest⟩ := proved_split (σ := World) laid whole usual_ (l := outsecs) alike (relro := (4206584#u64,4206592#u64)) ⟨3,_,rfl,by decide +kernel,by decide +kernel⟩
      ⟨_,List.mem_of_getElem? (i := 1) rfl,by decide +kernel⟩
      (fun k o ends f => last_written late ⟨_,List.mem_of_getElem? (i := 3) rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩ ends f)
      (b := some (seen (settled bss 4206624#u64 12312#u64)))
      (fun k o _ _ => .inl ⟨by decide +kernel,4,_,rfl,by decide +kernel,fun n p lt f b => by have := (at_ f).2.2.2.2.1.mp b; omega,rfl⟩) (fun s is => by cases is; exact .inr (by decide +kernel)) general
    exact ⟨a,b,c,d,run,fun e x y z w => ⟨(rest e x y z w).1,(rest e x y z w).2 _ _⟩⟩

/-! ## What the names say of the program -/

theorem split_ : Split edges_ image_ ProgramExample.code 0 := by
  have cuts (n : Nat) (lo : 4206616 ≤ n) (hi : n ≤ 4206624) : Cuts image_ n := by
    have low : ∀ k : Fin 5, k.val ≠ 4 → fin (image_[k.val]'k.isLt) ≤ 4206616 := by decide +kernel
    have high : ∀ k : Fin 5, k.val = 4 → (image_[k.val]'k.isLt).addr.val = 4206624 := by decide +kernel
    intro o m _
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
    have a := at_ f
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp f
    exact ⟨fun nz _ => le_trans (low ⟨k,h⟩ fun e => nz (a.2.1.mpr e)) lo,fun z _ => by have := high ⟨k,h⟩ (a.2.1.mp z); simp only at this; omega⟩
  exact .data (cuts _ (by decide) (by decide)) (cuts _ (by decide) (by decide)) ⟨_,rfl,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- **The names are on the right side of every section.** -/
theorem example_sides : LayoutEdges.Edges edges_ image_ :=
  LayoutEdges.sides laid whole usual_ ends split_ fun no => absurd (by unfold Plain; decide +kernel : Plain parts[3]) (no _ (List.mem_of_getElem? (l := ProgramExample.code.parts) (i := 2) rfl))

/-- **Without other data**, any address before `.bss` divides the data. -/
theorem example_cleared : ∃ image : List Out, image.length = 3 ∧ Cuts image 4206624 := by
  refine ⟨[staged (settled note 4194872#u64 568#u64),staged (settled text 4198400#u64 4096#u64),staged (settled bss 4206624#u64 12312#u64)],rfl,cleared (by decide +kernel) (by decide +kernel)⟩

/-- **The table knows each name.** For `etext` it has the end of the code. -/
theorem example_value : ∃ n : Slice Std.U8, n.val.map (·.val) = LinkReserved.ascii "etext" ∧ bald_layout_linker_names.ImageEdges.value edges_ n = ok (some 4198500#u64) := by
  refine ⟨.from [101#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac),by simp only [Slice.from_val]; decide +kernel,?_⟩
  refine (ImageNames.value_exact edges_ (s := LinkReference.Boundaries.names[3]) (List.getElem_mem _) (by simp only [Slice.from_val]; decide +kernel)).trans rfl

/-! ## The names serve the program -/

/-- Every section with memory is one that the layout went through. -/
theorem example_kept : EdgeParts.Kept addresses (placed.map staged) :=
  EdgeParts.keeps numbered (fun k s s' f g => by
    have h : ∀ k : Fin 5, (outs'.val[k.val]'k.isLt).flags = (outs.val[k.val]'k.isLt).flags := by decide +kernel
    obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp f
    obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp g
    exact h ⟨k,a⟩) rfl

def places_ : LinkPlan.Layout := kept_.layout addresses ProgramExample.program

/-- Each part lies in the output section of its name. -/
theorem parts_ : Sits ProgramExample.code places_ addresses.outputs ∧ Rests ProgramExample.code places_ addresses.outputs := by
  constructor
  · unfold Sits; decide +kernel
  · unfold Rests; decide +kernel

/-- **All names serve the program**: `_end` follows everything, `_edata` and `__bss_start` divide the data, and `etext` follows the code. -/
theorem example_names : ImageNames.Edges edges_ ProgramExample.code places_ addresses.loads :=
  edges laid whole usual_ parts_.1 parts_.2 ends (Nat.zero_le _) split_ fun _ => ⟨by decide +kernel,_,rfl,by decide +kernel⟩

#print axioms example_split
#print axioms example_kept
#print axioms example_names
#print axioms example_cleared
#print axioms example_value
#print axioms example_sides
end EdgeNamesExample
