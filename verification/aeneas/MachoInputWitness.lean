import MachoInputBytes
import RecordSize

/-! What `Pods` assumes can hold, and then each record can be read from any bytes. A cast sees a type and the name of its `Zeroable` instance.
Only the type reaches `size_of`, where the number of its values determines the size. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input bald_macho_types
open ParseRun (same)
open Stub (field unsigned)
namespace MachoInputWitness
open MachoInput
set_option maxRecDepth 8192

/-- A type, its size, and when bytes hold a value. -/
structure Record where
  type : Type
  pod : bytemuck.pod.Pod type
  size : Nat
  reads : List Std.U8 → type → Prop
  exist : ∀ l, l.length = size → ∃ x, reads l x

def Record.tag (e : Record) : String := (bytemuck.anybitpattern.AnyBitPattern.Blanket e.pod).zeroableZeroableInst.tag

theorem below (l : List Std.U8) (p n : Nat) : num l p n < 256^n := by
  unfold num
  have long : (field l p n).length ≤ n := by simp [field]
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) long)
  induction field l p n with
  | nil => simp [unsigned]
  | cons x xs ih =>
    have := x.hBounds
    simp only [unsigned,List.length_cons,Nat.pow_succ]
    simp at this
    omega

def scalar {t : UScalarTy} (l : List Std.U8) (p : Nat) : UScalar t := ⟨BitVec.ofNat _ (num l p (t.numBits/8))⟩

theorem word (l : List Std.U8) (p : Nat) : (scalar l p : Std.U32).val = num l p 4 := Nat.mod_eq_of_lt (below l p 4)
theorem wide (l : List Std.U8) (p : Nat) : (scalar l p : Std.U64).val = num l p 8 := Nat.mod_eq_of_lt (below l p 8)
theorem half (l : List Std.U8) (p : Nat) : (scalar l p : Std.U16).val = num l p 2 := Nat.mod_eq_of_lt (below l p 2)
theorem byte (l : List Std.U8) (p : Nat) : (scalar l p : Std.U8).val = num l p 1 := Nat.mod_eq_of_lt (below l p 1)

def signed (l : List Std.U8) (p : Nat) : Std.I32 := ⟨BitVec.ofNat 32 (num l p 4)⟩
theorem signed_is (l : List Std.U8) (p : Nat) : (signed l p).bv.toNat = num l p 4 := Nat.mod_eq_of_lt (below l p 4)
def text (l : List Std.U8) (p : Nat) (h : (field l p 16).length = 16) : Std.Array Std.U8 16#usize := .make 16#usize (field l p 16) (by simpa using h)
theorem text_is (l : List Std.U8) (p : Nat) (h) : (text l p h).val = field l p 16 := by simp [text]

def header : Record := ⟨MachHeader64,MachHeader64.Insts.BytemuckPodPod,32,HeaderOf,fun l _ =>
  ⟨⟨scalar l 0,signed l 4,signed l 8,scalar l 12,scalar l 16,scalar l 20,scalar l 24,0#u32⟩,word ..,signed_is ..,signed_is ..,word ..,word ..,word ..,word ..⟩⟩
def command : Record := ⟨LoadCommand,LoadCommand.Insts.BytemuckPodPod,8,CommandOf,fun l _ => ⟨⟨scalar l 0,scalar l 4⟩,word ..,word ..⟩⟩
def segment : Record := ⟨SegmentCommand64,SegmentCommand64.Insts.BytemuckPodPod,72,fun l s => s.nsects.val = num l 64 4,fun l _ =>
  ⟨⟨0#u32,0#u32,.repeat _ 0#u8,0#u64,0#u64,0#u64,0#u64,0#i32,0#i32,scalar l 64,0#u32⟩,word ..⟩⟩
def section_ : Record := ⟨Section64,Section64.Insts.BytemuckPodPod,80,SectionOf,fun l h =>
  ⟨⟨text l 0 (by simp [field,h]),text l 16 (by simp [field,h]),scalar l 32,scalar l 40,scalar l 48,scalar l 52,scalar l 56,scalar l 60,scalar l 64,scalar l 68,0#u32,0#u32⟩,
    text_is _ _ (by simp [field,h]),text_is _ _ (by simp [field,h]),wide ..,wide ..,word ..,word ..,word ..,word ..,word ..,word ..⟩⟩
def symtab : Record := ⟨SymtabCommand,SymtabCommand.Insts.BytemuckPodPod,24,SymtabOf,fun l _ =>
  ⟨⟨0#u32,0#u32,scalar l 8,scalar l 12,scalar l 16,scalar l 20⟩,word ..,word ..,word ..,word ..⟩⟩
def dysymtab : Record := ⟨DysymtabCommand,DysymtabCommand.Insts.BytemuckPodPod,80,fun l t => t.indirectsymoff.val = num l 56 4 ∧ t.nindirectsyms.val = num l 60 4,fun l _ =>
  ⟨⟨0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,scalar l 56,scalar l 60,0#u32,0#u32,0#u32,0#u32⟩,word ..,word ..⟩⟩
def row : Record := ⟨Nlist64,Nlist64.Insts.BytemuckPodPod,16,RowOf,fun l _ =>
  ⟨⟨scalar l 0,scalar l 4,scalar l 5,scalar l 6,scalar l 8⟩,word ..,byte ..,byte ..,half ..,wide ..⟩⟩
def reloc : Record := ⟨RelocationInfo,RelocationInfo.Insts.BytemuckPodPod,8,RelocOf,fun l _ => ⟨⟨signed l 0,scalar l 4⟩,signed_is ..,word ..⟩⟩
def linked : Record := ⟨LinkeditDataCommand,LinkeditDataCommand.Insts.BytemuckPodPod,16,fun l c => c.dataoff.val = num l 8 4 ∧ c.datasize.val = num l 12 4,fun l _ =>
  ⟨⟨0#u32,0#u32,scalar l 8,scalar l 12⟩,word ..,word ..⟩⟩
def build : Record := ⟨BuildVersionCommand,BuildVersionCommand.Insts.BytemuckPodPod,24,fun l c => c.platform.val = num l 8 4 ∧ c.minos.val = num l 12 4,fun l _ =>
  ⟨⟨0#u32,0#u32,scalar l 8,scalar l 12,0#u32,0#u32⟩,word ..,word ..⟩⟩
def four : Record := ⟨Std.U32,U32.Insts.BytemuckPodPod,4,fun l x => x.val = num l 0 4,fun l _ => ⟨scalar l 0,word ..⟩⟩
def eight : Record := ⟨Std.U64,U64.Insts.BytemuckPodPod,8,fun l x => x.val = num l 0 8,fun l _ => ⟨scalar l 0,wide ..⟩⟩

def all : List Record := [header,command,segment,section_,symtab,dysymtab,row,reloc,linked,build,four,eight]

/-- The names in the translation. -/
theorem tags : all.map Record.tag = ["bald_macho_types.MachHeader64","bald_macho_types.LoadCommand","bald_macho_types.SegmentCommand64","bald_macho_types.Section64",
    "bald_macho_types.SymtabCommand","bald_macho_types.DysymtabCommand","bald_macho_types.Nlist64","bald_macho_types.RelocationInfo",
    "bald_macho_types.LinkeditDataCommand","bald_macho_types.BuildVersionCommand","Std.U32","Std.U64"] := rfl

theorem unique {e e' : Record} (m : e ∈ all) (m' : e' ∈ all) (tag : e'.tag = e.tag) : e' = e :=
  List.inj_on_of_nodup_map (show (all.map Record.tag).Nodup by rw [tags]; decide) m' m tag

theorem sizes {e : Record} (m : e ∈ all) : RecordSize.Fits e.type e.size := by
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

open Classical in
/-- Some value with the property, or a failure if there is none. -/
noncomputable def pick {α : Type} (P : α → Prop) : Result α := if h : ∃ x, P x then ok h.choose else fail .undef

theorem pick_ok {α : Type} {P : α → Prop} {x : α} (h : pick P = ok x) : P x := by
  unfold pick at h
  split at h
  · rename_i e; rw [← same h]; exact e.choose_spec
  · simp at h

theorem pick_some {α : Type} {P : α → Prop} (h : ∃ x, P x) : ∃ x, pick P = ok x :=
  ⟨h.choose,by unfold pick; rw [dite_eq_left h]⟩

structure World
instance : Foreign World := ⟨Unit⟩

noncomputable def sizeOf_ (T : Type) : Result Std.Usize := pick fun m => ∀ e ∈ all, e.type = T → m.val = e.size
noncomputable def readOf {T : Type} (pod : bytemuck.anybitpattern.AnyBitPattern T) (s : Slice Std.U8) : Result T :=
  pick fun x => ∀ e ∈ all, e.tag = pod.zeroableZeroableInst.tag → ∀ h : e.type = T, e.reads s.val (cast h.symm x)

noncomputable instance : Calls World := by
  constructor <;> first
    | exact sizeOf_
    | exact readOf
    | (intros; exact fail .undef)

theorem size_ok {e : Record} (m : e ∈ all) : ∃ n, core.mem.size_of (σ := World) e.type = ok n ∧ n.val = e.size := by
  have : ∃ n : Std.Usize, ∀ e' ∈ all, e'.type = e.type → n.val = e'.size := by
    have small : e.size ≤ 80 := by
      simp only [all,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨.ofNatCore e.size (by scalar_tac),fun e' m' same => RecordSize.unique (sizes m) (sizes m') same.symm⟩
  obtain ⟨n,run⟩ := pick_some this
  exact ⟨n,run,pick_ok run e m rfl⟩

theorem read_ok {e : Record} (m : e ∈ all) (s : Slice Std.U8) (long : s.val.length = e.size) :
    ∃ x, bytemuck.pod_read_unaligned (σ := World) (bytemuck.anybitpattern.AnyBitPattern.Blanket e.pod) s = ok x ∧ e.reads s.val x := by
  have : ∃ x : e.type, ∀ e' ∈ all, e'.tag = e.tag → ∀ h : e'.type = e.type, e'.reads s.val (cast h.symm x) := by
    obtain ⟨x,h⟩ := e.exist s.val long
    refine ⟨x,fun e' m' tag same => ?_⟩
    cases unique m m' tag
    exact h
  obtain ⟨x,run⟩ := pick_some this
  exact ⟨x,run,pick_ok run e m rfl rfl⟩

theorem holds {e : Record} (m : e ∈ all) : Pod World e.pod e.size e.reads where
  size n h := by
    obtain ⟨n',run,is⟩ := size_ok m
    cases same (run.symm.trans h)
    exact is
  read s x long h := by
    obtain ⟨x',run,is⟩ := read_ok m s long
    cases same (run.symm.trans h)
    exact is

/-- **`Pods` holds in this world,** where by `size_ok` and `read_ok` all these calls return. -/
theorem pods : Pods World where
  header := holds (e := header) (by simp [all])
  command := holds (e := command) (by simp [all])
  segment := holds (e := segment) (by simp [all])
  section_ := holds (e := section_) (by simp [all])
  symtab := holds (e := symtab) (by simp [all])
  dysymtab := holds (e := dysymtab) (by simp [all])
  row := holds (e := row) (by simp [all])
  reloc := holds (e := reloc) (by simp [all])
  linked := holds (e := linked) (by simp [all])
  build := holds (e := build) (by simp [all])
  word := holds (e := four) (by simp [all])
  wide := holds (e := eight) (by simp [all])

#print axioms pods

end MachoInputWitness
