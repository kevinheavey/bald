import RecordSize
import ObjectParses

/-! The assumptions about the functions outside the object parser's translation don't contradict each other: here is a world in which all of them hold.

The cast sees a type and its Zeroable name. Only the type reaches `size_of`, where the
number of possible values already determines the size. -/
open Aeneas Aeneas.Std Result
open Stub (unsigned field)
open ParseRun (same)
open ParseReturns
namespace bald_input_parse.Sample
set_option maxRecDepth 8192

/-- What the assumptions say about reading a type from bytes: its size, and when bytes hold a value. -/
structure Record where
  type : Type
  pod : bytemuck.pod.Pod type
  size : Nat
  reads : List Std.U8 → type → Prop

def Record.tag (e : Record) : String :=
  (bytemuck.anybitpattern.AnyBitPattern.Blanket e.pod).zeroableZeroableInst.tag

def recEhdr : Record := ⟨bald_elf_abi.Ehdr,bald_elf_abi.Ehdr.Insts.BytemuckPodPod,64,EhdrOf⟩
def recShdr : Record := ⟨bald_elf_abi.Shdr,bald_elf_abi.Shdr.Insts.BytemuckPodPod,64,ShdrOf⟩
def recSym : Record := ⟨bald_elf_abi.Sym,bald_elf_abi.Sym.Insts.BytemuckPodPod,24,SymOf⟩
def recRela : Record := ⟨bald_elf_abi.Rela,bald_elf_abi.Rela.Insts.BytemuckPodPod,24,RelaOf⟩
def recU32 : Record := ⟨Std.U32,U32.Insts.BytemuckPodPod,4,fun l x => x.val = unsigned l⟩

def fileRecords : List Record := [recEhdr, recShdr, recSym, recRela, recU32]

/-- Check the actual blanket implementations, independently of the generator. -/
theorem record_tags : fileRecords.map Record.tag =
    ["bald_elf_abi.Ehdr", "bald_elf_abi.Shdr", "bald_elf_abi.Sym", "bald_elf_abi.Rela", "Std.U32"] := rfl

theorem record_unique {e e' : Record} (m : e ∈ fileRecords) (m' : e' ∈ fileRecords) (tag : e'.tag = e.tag) : e' = e := by
  have distinct : (fileRecords.map Record.tag).Nodup := by rw [record_tags]; decide
  exact List.inj_on_of_nodup_map distinct m' m tag

theorem sizes {e : Record} (m : e ∈ fileRecords) : RecordSize.Fits e.type e.size := by
  simp only [fileRecords,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · count_fields a,b,c,d,e,f,g,h,i,j,k,l,m,n
  · count_fields a,b,c,d,e,f,g,h,i,j
  · count_fields a,b,c,d,e,f
  · count_fields a,b,c
  · exact ⟨RecordSize.Count.index (T := Std.U32)⟩

/-! # Functions with a given result -/

open Classical in
/-- Some value with the property, or a failure if there is none. -/
noncomputable def pick {α : Type} (P : α → Prop) : Result α := if h : ∃ x, P x then ok h.choose else fail .undef

theorem pick_ok {α : Type} {P : α → Prop} {x : α} (h : pick P = ok x) : P x := by
  unfold pick at h
  split at h
  · rename_i e; rw [← same h]; exact e.choose_spec
  · simp at h

theorem pick_some {α : Type} {P : α → Prop} (h : ∃ x, P x) : Returns (pick P) := by
  refine ⟨h.choose,?_⟩
  unfold pick
  rw [dite_eq_left h]

def Known (T : Type) (tag : String) : Prop := ∃ e ∈ fileRecords, e.tag = tag ∧ e.type = T

/-- Check both the target type and the dictionary name before interpreting its values. -/
def Holds {T : Type} (tag : String) (s : List Std.U8) (t : List T) : Prop :=
  (Known T tag ∨ t = []) ∧
  ∀ e ∈ fileRecords, e.tag = tag → ∀ h : e.type = T, Rows e.size (fun l x => e.reads l (cast h.symm x)) s t

/-- What a cast gives: the values that bytes hold, and words as they are. -/
def Same {A T : Type} (tag : String) (s : Slice A) (t : Slice T) : Prop :=
  (∀ h : A = Std.U8, Holds tag (s.val.map (cast h)) t.val) ∧ ∀ (h : A = Std.U32) (h' : T = Std.U32), t.val.map (cast h') = s.val.map (cast h)

open Classical in
noncomputable def triedOf {A T : Type} (tag : String) (s : Slice A) : Result (core.result.Result (Slice T) bytemuck.PodCastError) :=
  if h : Known T tag ∧ ∃ t : Slice T, Same tag s t then ok (.Ok h.2.choose) else ok (.Err .SizeMismatch)

/-- The decoder of this world makes zeros. -/
noncomputable def decodeOf (s : bald_input_decompress.Stream) : Result (core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) :=
  if h : s.size.val ≤ Std.Usize.max then ok (.Ok (.from (List.replicate s.size.val 0#u8) (by simpa using h))) else ok (.Err ())

open Classical in
/-- An empty pointer, if the type has a value. -/
noncomputable def cellOf (T : Type) : Result (core.sync.atomic.Atomic (MutRawPtr T) (core.sync.atomic.private.Align8 (MutRawPtr T))) :=
  if h : Nonempty T then ok (⟨h.some⟩,id) else fail .undef

open Classical in
/-- A pointer to some value, if the type has one. -/
noncomputable def pointerOf (T : Type) : Result (ConstRawPtr T) := if h : Nonempty T then ok ⟨h.some⟩ else fail .undef

/-! # The world -/

structure World

instance : Foreign World := by constructor <;> exact Unit

noncomputable instance : Calls World := by
  constructor <;> first
    | exact fun T => pick fun m : Std.Usize => ∀ e ∈ fileRecords, e.type = T → m.val = e.size
    | exact fun {T} _ => pointerOf T
    | exact fun T => cellOf T
    | exact fun s => decodeOf s
    | exact fun _ pattern s => triedOf pattern.zeroableZeroableInst.tag s
    | exact fun _ pattern s => pick (Same pattern.zeroableZeroableInst.tag s)
    | exact fun o _ => ok o
    | (intros; exact ok false)
    | (intros; exact ok ())
    | (intros; exact ok none)
    | (intros; exact ok "")
    | (intros; exact ok 1#usize)
    | (intros; exact ok 0#u32)
    | (intros; exact ok 0#u64)
    | (intros; exact ok (alloc.vec.Vec.new _))
    | (intros; exact ok (Std.Array.repeat 1026#usize 0#u64))
    | (intros; exact ok (.from [] (by simp)))
    | (intros; exact fail .undef)

/-! # Reading types from bytes -/

theorem word_byte : Std.U32 ≠ Std.U8 := fun h =>
  absurd (RecordSize.unique (sizes (e := recU32) (by simp [fileRecords]))
    (show RecordSize.Fits Std.U8 1 from ⟨RecordSize.Count.index⟩) h) (by decide)

theorem sizes_exist (T : Type) : ∃ n : Std.Usize, ∀ e ∈ fileRecords, e.type = T → n.val = e.size := by
  by_cases h : ∃ e ∈ fileRecords, e.type = T
  · obtain ⟨e,m,rfl⟩ := h
    have small : e.size ≤ 64 := by
      simp only [fileRecords,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨.ofNatCore e.size (by scalar_tac),fun e' m' same => RecordSize.unique (sizes m) (sizes m') same.symm⟩
  · exact ⟨0#usize,fun e m is => absurd ⟨e,m,is⟩ h⟩

theorem byte_holds {tag : String} {T : Type} {s : Slice Std.U8} {t : Slice T} (h : Same tag s t) : Holds tag s.val t.val := by
  have := h.1 rfl
  rwa [show s.val.map (cast rfl) = s.val from List.map_id _] at this

theorem casts_law (e : Record) (m : e ∈ fileRecords) : Casts World e.pod e.size e.reads where
  size _ h := pick_ok (P := fun m : Std.Usize => ∀ e' ∈ fileRecords, e'.type = e.type → m.val = e'.size) h e m rfl
  tried s t h := by
    change triedOf e.tag s = _ at h
    unfold triedOf at h
    split at h
    · rename_i found
      cases same h
      exact (byte_holds found.2.choose_spec).2 e m rfl rfl
    · cases same h
  cast _ _ h := (byte_holds (pick_ok h)).2 e m rfl rfl

theorem below (l : List Std.U8) : unsigned l < 256^l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    have : b.val < 256 := by scalar_tac
    rw [unsigned,List.length_cons,Nat.pow_succ]; omega

/-- A number of `n` bytes. -/
theorem word {ty : UScalarTy} (l : List Std.U8) (k n : Nat) (bits : ty.numBits = 8*n) : ∃ x : UScalar ty, x.val = unsigned (field l k n) := by
  have small : unsigned (field l k n) < 2^ty.numBits := by
    refine Nat.lt_of_lt_of_le (below _) ?_
    rw [bits,Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)
  exact ⟨.ofNatCore _ small,rfl⟩

/-- Any bytes of the right number are a record. -/
theorem shapes (e : Record) (m : e ∈ fileRecords) (l : List Std.U8) (long : l.length = e.size) : ∃ x, e.reads l x := by
  simp only [fileRecords,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a,a_⟩ := word (ty := .U16) l 16 2 rfl
    obtain ⟨b,b_⟩ := word (ty := .U16) l 18 2 rfl
    obtain ⟨c,c_⟩ := word (ty := .U32) l 48 4 rfl
    exact ⟨⟨Array.make 16#usize (field l 0 16) (by simp [field]; change l.length = 64 at long; omega),a,b,0#u32,0#u64,0#u64,0#u64,c,0#u16,0#u16,0#u16,0#u16,0#u16,0#u16⟩,⟨by simp,a_,b_,c_⟩⟩
  · obtain ⟨a,a_⟩ := word (ty := .U32) l 0 4 rfl
    obtain ⟨b,b_⟩ := word (ty := .U32) l 4 4 rfl
    obtain ⟨c,c_⟩ := word (ty := .U64) l 8 8 rfl
    obtain ⟨d,d_⟩ := word (ty := .U64) l 24 8 rfl
    obtain ⟨e,e_⟩ := word (ty := .U64) l 32 8 rfl
    obtain ⟨f,f_⟩ := word (ty := .U32) l 40 4 rfl
    obtain ⟨g,g_⟩ := word (ty := .U32) l 44 4 rfl
    obtain ⟨h,h_⟩ := word (ty := .U64) l 48 8 rfl
    obtain ⟨i,i_⟩ := word (ty := .U64) l 56 8 rfl
    exact ⟨⟨a,b,c,0#u64,d,e,f,g,h,i⟩,⟨a_,b_,c_,d_,e_,f_,g_,h_,i_⟩⟩
  · obtain ⟨a,a_⟩ := word (ty := .U32) l 0 4 rfl
    obtain ⟨b,b_⟩ := word (ty := .U8) l 4 1 rfl
    obtain ⟨c,c_⟩ := word (ty := .U8) l 5 1 rfl
    obtain ⟨d,d_⟩ := word (ty := .U16) l 6 2 rfl
    obtain ⟨e,e_⟩ := word (ty := .U64) l 8 8 rfl
    obtain ⟨f,f_⟩ := word (ty := .U64) l 16 8 rfl
    exact ⟨⟨a,b,c,d,e,f⟩,⟨a_,b_,c_,d_,e_,f_⟩⟩
  · obtain ⟨a,a_⟩ := word (ty := .U64) l 0 8 rfl
    obtain ⟨b,b_⟩ := word (ty := .U64) l 8 8 rfl
    obtain ⟨c,c_⟩ := word (ty := .U64) l 16 8 rfl
    exact ⟨⟨a,b,⟨c.bv⟩⟩,⟨a_,b_,c_⟩⟩
  · obtain ⟨a,a_⟩ := word (ty := .U32) l 0 4 rfl
    refine ⟨a,a_.trans ?_⟩
    rw [field,List.drop_zero,List.take_of_length_le (by change l.length = 4 at long; omega)]

/-- Whole records can be read. Quiet.cast also asks for a return value for an
arbitrary Pod. An unrecognized pair gets an empty table as a witness, with no
layout law. The fallible cast rejects such pairs. -/
theorem casts_exist {T : Type} {tag : String} (s : Slice Std.U8) (whole : ∀ e ∈ fileRecords, e.type = T → e.size ∣ s.val.length) : ∃ t : Slice T, Same tag s t := by
  have second {t : Slice T} : ∀ (h : Std.U8 = Std.U32) (h' : T = Std.U32), t.val.map (cast h') = s.val.map (cast h) := fun h => absurd h.symm word_byte
  by_cases known : Known T tag
  · obtain ⟨e,m,rfl,rfl⟩ := known
    have positive : 0 < e.size := by
      simp only [fileRecords,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨k,k_⟩ := whole e m rfl
    have rows (i : Fin k) : ∃ x, e.reads (field s.val (i.val*e.size) e.size) x := by
      apply shapes e m
      have : (i.val+1)*e.size ≤ k*e.size := Nat.mul_le_mul_right _ i.isLt
      rw [Nat.add_mul] at this
      rw [field,List.length_take,List.length_drop,k_,Nat.mul_comm e.size k]
      omega
    choose f read using rows
    have few : (List.ofFn f).length ≤ Std.Usize.max := by
      have := s.property
      rw [List.length_ofFn]
      have : k ≤ e.size*k := Nat.le_mul_of_pos_left _ positive
      omega
    refine ⟨.from (List.ofFn f) few,fun h => ?_,second⟩
    refine ⟨.inl ⟨e,m,rfl,rfl⟩,?_⟩
    intro e' m' tag same
    obtain rfl := record_unique m m' tag
    rw [Slice.from_val,show s.val.map (cast h) = s.val from List.map_id _]
    refine ⟨by rw [List.length_ofFn,k_,Nat.mul_comm],fun i x at_ => ?_⟩
    rw [List.getElem?_ofFn] at at_
    split at at_
    · rename_i h; cases at_; exact read ⟨i,h⟩
    · cases at_
  · refine ⟨.from [] (by simp),fun _ => ⟨.inr rfl,?_⟩,second⟩
    intro e m tag eqType
    exact absurd ⟨e,m,tag,eqType⟩ known

/-! # Each assumption -/

theorem layouts : Layouts World where
  ehdr := casts_law recEhdr (by simp [fileRecords])
  shdr := casts_law recShdr (by simp [fileRecords])
  sym := casts_law recSym (by simp [fileRecords])
  word := casts_law recU32 (by simp [fileRecords])

theorem relas : Casts World bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf := casts_law recRela (by simp [fileRecords])

theorem ids : Ids World := by
  intro s t h
  have := (pick_ok (P := Same bald_input_types.SectionId.Insts.BytemuckPodPod.zeroableZeroableInst.tag s) h).2 rfl rfl
  have id_ (l : List Std.U32) : l.map (cast rfl) = l := List.map_id _
  rw [id_,id_] at this
  rw [this]

theorem tried_known {A T : Type} {s : Slice A} {t : Slice T} {tag : String}
    (h : triedOf tag s = ok (.Ok t)) : Known T tag := by
  unfold triedOf at h
  split at h
  · rename_i found; exact found.1
  · cases same h

theorem tried_returns {tag : String} {A T : Type} (s : Slice A) : Returns (triedOf (T := T) tag s) := by
  unfold triedOf
  split <;> exact ⟨_,rfl⟩

theorem quiet : Quiet World where
  bald_input_name_NameHashContext_keys _ := ⟨_,rfl⟩
  bald_input_parse_groups_is_aligned _ := ⟨_,rfl⟩
  bald_input_parse_tables_advise_heap _ _ _ := ⟨_,rfl⟩
  byte_search _ _ := ⟨_,rfl⟩
  bald_input_parse_tables_SymbolRules_error _ _ _ _ _ := ⟨_,rfl⟩
  bald_input_storage_native_names_LinkStorage_has_native_name _ _ := ⟨_,rfl⟩
  probe_hash _ := ⟨_,rfl⟩
  lookup _ _ _ _ _ _ _ _ := ⟨_,rfl⟩
  record _ _ := ⟨_,rfl⟩
  classifier _ := ⟨_,rfl⟩
  class_of _ _ := ⟨_,rfl⟩
  address _ := by
    have some_ : Nonempty bald_elf_abi.Shdr := ⟨⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩⟩
    refine ⟨⟨some_.some⟩,1#usize,?_,rfl⟩
    change pointerOf bald_elf_abi.Shdr = _
    unfold pointerOf
    rw [dite_eq_left some_]
  stream s := by
    change Returns (decodeOf s)
    unfold decodeOf
    split <;> exact ⟨_,rfl⟩
  relocation_threads := ⟨_,rfl⟩
  size_of T := pick_some (sizes_exist T)
  try_cast _ s := tried_returns s
  cast {T} _ s whole := by
    refine pick_some (casts_exist s fun e m is => ?_)
    obtain ⟨n,run⟩ := pick_some (sizes_exist T)
    have := whole n run
    rwa [pick_ok run e m is] at this
  cast_ids s := pick_some ⟨s,fun h => absurd h word_byte,fun _ _ => rfl⟩
  cast_symbols s := by
    have sym := sizes (e := recSym) (by simp [fileRecords])
    have byte : RecordSize.Fits Std.U8 1 := ⟨RecordSize.Count.index⟩
    exact pick_some ⟨.from [] (by simp),fun h => absurd (RecordSize.unique sym byte h) (by decide),fun h =>
      absurd (RecordSize.unique sym (sizes (e := recU32) (by simp [fileRecords])) h) (by decide)⟩

theorem quiet_tables : QuietTables World where
  slot := by
    change Returns (cellOf Unit)
    unfold cellOf
    rw [dite_eq_left ⟨()⟩]
    exact ⟨_,rfl⟩

theorem quiet_classes : QuietClasses World where
  hinter _ := ⟨none,rfl,fun _ is => nomatch is⟩
  threads := ⟨1#usize,rfl,by decide⟩

theorem quiet_contents : QuietContents World where
  zlib _ _ _ := ⟨_,rfl⟩
  zstd _ _ _ := ⟨_,rfl⟩
  listed _ := ⟨_,rfl⟩
  text _ _ := ⟨_,rfl⟩
  workers := ⟨_,rfl⟩
  retain _ _ := ⟨_,rfl⟩

theorem blames (wide : System.Platform.numBits = 64) : Blames World where
  whole {s _} h bad := by
    change triedOf recRela.tag s = _ at h
    unfold triedOf at h
    have known : Known bald_elf_abi.Rela recRela.tag := ⟨recRela,by simp [fileRecords],rfl,rfl⟩
    rw [dite_eq_left (And.intro known (casts_exist (T := bald_elf_abi.Rela) (tag := recRela.tag) s fun e m is => by
      rw [RecordSize.unique (sizes m) (sizes (e := recRela) (by simp [fileRecords])) is]
      exact Nat.dvd_of_mod_eq_zero bad))] at h
    cases same h
  stream {s _} h sound := by
    change decodeOf s = _ at h
    unfold decodeOf at h
    have : (2:Nat)^32 ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,wide]
    rw [dite_eq_left (Nat.le_trans sound.small this)] at h
    cases same h
  expanded {s _} h := by
    change decodeOf s = _ at h
    unfold decodeOf at h
    split at h
    · cases same h; simp
    · cases same h

#print axioms quiet
#print axioms blames
end bald_input_parse.Sample
