import MachoReadBytes
import RecordSize

/-! What the proofs assume about records can hold, and then each record can be read from any bytes. A cast sees a type and the name of its `Zeroable` instance.
Only the type reaches `size_of`, where the number of its values determines the size. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_types
open ParseRun (same)
open Stub (field unsigned)
namespace MachoReadWitness
open MachoInput
set_option maxRecDepth 8192

/-- A type, its size, and when bytes hold a value. -/
structure Record where
  type : Type
  pod : bytemuck.pod.Pod type
  size : Nat
  reads : List Std.U8 → type → Prop
  make : ∀ l : List Std.U8, l.length = size → type
  makes : ∀ l h, reads l (make l h)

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
  ⟨scalar l 0,signed l 4,signed l 8,scalar l 12,scalar l 16,scalar l 20,scalar l 24,0#u32⟩,fun l _ => ⟨word ..,signed_is ..,signed_is ..,word ..,word ..,word ..,word ..⟩⟩
def command : Record := ⟨LoadCommand,LoadCommand.Insts.BytemuckPodPod,8,CommandOf,fun l _ =>
  ⟨scalar l 0,scalar l 4⟩,fun l _ => ⟨word ..,word ..⟩⟩
def segment : Record := ⟨SegmentCommand64,SegmentCommand64.Insts.BytemuckPodPod,72,fun l s => s.nsects.val = num l 64 4,fun l _ =>
  ⟨0#u32,0#u32,.repeat _ 0#u8,0#u64,0#u64,0#u64,0#u64,0#i32,0#i32,scalar l 64,0#u32⟩,fun l _ => word ..⟩
def section_ : Record := ⟨Section64,Section64.Insts.BytemuckPodPod,80,SectionOf,fun l h =>
  ⟨text l 0 (by simp [field,h]),text l 16 (by simp [field,h]),scalar l 32,scalar l 40,scalar l 48,scalar l 52,scalar l 56,scalar l 60,scalar l 64,scalar l 68,0#u32,0#u32⟩,fun l h => ⟨
    text_is _ _ (by simp [field,h]),text_is _ _ (by simp [field,h]),wide ..,wide ..,word ..,word ..,word ..,word ..,word ..,word ..⟩⟩
def symtab : Record := ⟨SymtabCommand,SymtabCommand.Insts.BytemuckPodPod,24,SymtabOf,fun l _ =>
  ⟨0#u32,0#u32,scalar l 8,scalar l 12,scalar l 16,scalar l 20⟩,fun l _ => ⟨word ..,word ..,word ..,word ..⟩⟩
def row : Record := ⟨Nlist64,Nlist64.Insts.BytemuckPodPod,16,RowOf,fun l _ =>
  ⟨scalar l 0,scalar l 4,scalar l 5,scalar l 6,scalar l 8⟩,fun l _ => ⟨word ..,byte ..,byte ..,half ..,wide ..⟩⟩
def linked : Record := ⟨LinkeditDataCommand,LinkeditDataCommand.Insts.BytemuckPodPod,16,fun l c => c.dataoff.val = num l 8 4 ∧ c.datasize.val = num l 12 4,fun l _ =>
  ⟨0#u32,0#u32,scalar l 8,scalar l 12⟩,fun l _ => ⟨word ..,word ..⟩⟩
def four : Record := ⟨Std.U32,U32.Insts.BytemuckPodPod,4,fun l x => x.val = num l 0 4,fun l _ =>
  scalar l 0,fun l _ => word ..⟩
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

/-! ## A world for a list of records -/

noncomputable def sizeOf_ (all : List Record) (T : Type) : Result Std.Usize := pick fun m => ∀ e ∈ all, e.type = T → m.val = e.size
noncomputable def readOf (all : List Record) {T : Type} (pod : bytemuck.anybitpattern.AnyBitPattern T) (s : Slice Std.U8) : Result T :=
  pick fun x => ∀ e ∈ all, e.tag = pod.zeroableZeroableInst.tag → ∀ h : e.type = T, ∃ long, x = cast h (e.make s.val long)

/-- The names tell the records apart, and the types have these sizes. -/
structure Apart (all : List Record) : Prop where
  names : (all.map Record.tag).Nodup
  sizes : ∀ e ∈ all, RecordSize.Fits e.type e.size
  small : ∀ e ∈ all, e.size ≤ 80

theorem size_ok {all : List Record} (h : Apart all) {e : Record} (m : e ∈ all) : ∃ n, sizeOf_ all e.type = ok n ∧ n.val = e.size := by
  have : ∃ n : Std.Usize, ∀ e' ∈ all, e'.type = e.type → n.val = e'.size := by
    have small := h.small e m
    exact ⟨.ofNatCore e.size (by scalar_tac),fun e' m' same => RecordSize.unique (h.sizes e m) (h.sizes e' m') same.symm⟩
  obtain ⟨n,run⟩ := pick_some this
  exact ⟨n,run,pick_ok run e m rfl⟩

theorem read_is {all : List Record} (h : Apart all) {e : Record} (m : e ∈ all) (s : Slice Std.U8) (long : s.val.length = e.size) :
    readOf all (bytemuck.anybitpattern.AnyBitPattern.Blanket e.pod) s = ok (e.make s.val long) := by
  have : ∃ x : e.type, ∀ e' ∈ all, e'.tag = e.tag → ∀ h : e'.type = e.type, ∃ long, x = cast h (e'.make s.val long) := by
    refine ⟨e.make s.val long,fun e' m' tag same => ?_⟩
    cases List.inj_on_of_nodup_map h.names m' m tag
    exact ⟨long,rfl⟩
  obtain ⟨x,run⟩ := pick_some this
  obtain ⟨_,rfl⟩ := pick_ok run e m rfl rfl
  exact run

theorem read_ok {all : List Record} (h : Apart all) {e : Record} (m : e ∈ all) (s : Slice Std.U8) (long : s.val.length = e.size) :
    ∃ x, readOf all (bytemuck.anybitpattern.AnyBitPattern.Blanket e.pod) s = ok x ∧ e.reads s.val x := ⟨_,read_is h m s long,e.makes _ _⟩

theorem size_is {all : List Record} (h : Apart all) {e : Record} (m : e ∈ all) {n : Std.Usize} (is : n.val = e.size) : sizeOf_ all e.type = ok n := by
  obtain ⟨n',run,is'⟩ := size_ok h m
  rw [run,show n' = n from UScalar.eq_of_val_eq (is'.trans is.symm)]

/-- `size` and `read` are the two functions of an entry's world. -/
theorem holds {σ : Type} [Foreign σ] [Calls σ] {all : List Record} (h : Apart all) (size : ∀ T, core.mem.size_of (σ := σ) T = sizeOf_ all T)
    (read : ∀ T pod s, bytemuck.pod_read_unaligned (σ := σ) (T := T) pod s = readOf all pod s) {e : Record} (m : e ∈ all) : Pod σ e.pod e.size e.reads where
  size n r := by
    obtain ⟨n',run,is⟩ := size_ok h m
    cases same (run.symm.trans ((size _).symm.trans r))
    exact is
  read s x long r := by
    obtain ⟨x',run,is⟩ := read_ok h m s long
    cases same (run.symm.trans ((read _ _ _).symm.trans r))
    exact is

end MachoReadWitness
