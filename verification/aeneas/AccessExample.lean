import SectionSlots
import SectionExample
import AccessProgram

/-! Bald's loop makes the accesses of `AccessProgram` cheaper as the file there has them, and the claim accepts the section. Two of the turns take the call behind the access with them. The last two are for the
descriptor of the block, whose symbol `_TLS_MODULE_BASE_` is at the thread pointer in a program. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace AccessExample
open SystemLink SystemLink.Meaning FieldsExample LinkReference.TlsLower
open SectionExample (Bare lookups)

def before : List Std.U8 := AccessProgram.text.map Apply.byte
def section_ : Slice Std.U8 := .from before (by simp [before,AccessProgram.text]; scalar_tac)
theorem was : section_.val = before := Slice.from_val _ _
theorem long : before.length = 64 := by decide

noncomputable def object : bald_input_types.ObjectFile := {(by fill : bald_input_types.ObjectFile) with
  sections := .from SectionExample.sections (by simp [SectionExample.sections]; scalar_tac), first_global := 4#usize, elf32 := false}
noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Bare) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Bare)) with
  arch := .X86_64, shared := false, pie := false, lld := false, unapplied := none, tp_addr := 0x4000f8#u64, tls_vaddr := 0x4000f0#u64}

def values : List Std.U64 := [0#u64,0x4000b0#u64,0x4000f0#u64,0x4000f8#u64]
/-- The symbols by their flags: the last two are thread-local. -/
def flags : List Std.U8 := [0#u8,0#u8,bald_input_types.symbol_flags.TLS,bald_input_types.symbol_flags.TLS]
noncomputable def bald : Section (σ := Bare) := {(by fill : Section (σ := Bare)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x4000b0#u64, «section» := {(by fill : bald_input_types.InputSectionId) with «section» := 1#u32}}
  obj := object, layout := layout, src := section_, base := 0#usize, values := .from values (by simp [values]; scalar_tac), symbol_flags := .from flags (by simp [flags]; scalar_tac)
  shared_dyn := none, branch_routes := none, weak_calls := false, unallocated := false, tls_offsets := false, debug := none, deletions := none, jump_flip := none, direct_words := false}

def rows : List bald_elf_abi.Rela := [⟨8#u64,0x200000013#u64,(-4)#i64⟩,⟨16#u64,0x100000004#u64,(-4)#i64⟩,⟨23#u64,0x200000014#u64,(-4)#i64⟩,⟨28#u64,0x100000004#u64,(-4)#i64⟩,
  ⟨35#u64,0x200000015#u64,0#i64⟩,⟨42#u64,0x200000022#u64,(-4)#i64⟩,⟨46#u64,0x200000023#u64,0#i64⟩,⟨51#u64,0x300000022#u64,(-4)#i64⟩,⟨55#u64,0x300000023#u64,0#i64⟩]
def relas : bald_reloc_records.Relocations := .Full (.from rows (by simp [rows]; scalar_tac))

theorem row (i : Std.Usize) (h : i.val < 9) : bald_reloc_records.Relocations.at relas i = ok (rows[i.val]'h) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) (.from rows (by simp [rows]; scalar_tac)) i = ok (some (rows[i.val]'h)) := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get,rows,h]
  simp only [bald_reloc_records.Relocations.at,relas,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,bind_ok,bind_tc_ok]
  rfl

theorem settled : Apply.Settled bald where
  shared := rfl
  pie := rfl
  gnu := rfl
  unapplied := rfl
  whole := rfl
  preempted := rfl
  routes := rfl
  weak := rfl
  tls := rfl
  live := rfl
  kept := rfl
  flip := rfl
  guard := by simp [bald,Slice.from_val,values,flags]

/-- `x` is an ordinary symbol for the loop. -/
theorem goes {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize} (known : Apply.Record bald r t 2#u32 k) (kind : t ≠ bald_elf_types.R_X86_64_NONE) :
    Apply.Goes false lookups () bald r t 2#u32 k (UScalar.hcast .I64 0x4000f0#u64) r.r_addend :=
  (Apply.settled_plain false settled known kind (by rw [show bald.values.val = values from Slice.from_val _ _]; rfl) (by decide) rfl (f := bald_input_types.symbol_flags.TLS)
    (by rw [show bald.symbol_flags.val = flags from Slice.from_val _ _]; rfl) (by decide +kernel) (by decide +kernel)).goes

/-- So is the symbol of the block. -/
theorem goes_base {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize} (known : Apply.Record bald r t 3#u32 k) (kind : t ≠ bald_elf_types.R_X86_64_NONE) :
    Apply.Goes false lookups () bald r t 3#u32 k (UScalar.hcast .I64 0x4000f8#u64) r.r_addend :=
  (Apply.settled_plain false settled known kind (by rw [show bald.values.val = values from Slice.from_val _ _]; rfl) (by decide) rfl (f := bald_input_types.symbol_flags.TLS)
    (by rw [show bald.symbol_flags.val = flags from Slice.from_val _ _]; rfl) (by decide +kernel) (by decide +kernel)).goes

/-- What `apply` gets for the record of type `t` at offset `k`. -/
@[reducible] noncomputable def access (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (a : Std.I64) : ApplyInput (σ := Bare) := Apply.input bald r t 2#u32 k (UScalar.hcast .I64 0x4000f0#u64) a
variable {r : bald_elf_abi.Rela} {t y : Std.U32} {k : Std.Usize} {v a : Std.I64}

theorem own (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (a : Std.I64) (low : y.val < 4 := by decide) : tls.imported (Apply.input bald r t y k v a) = ok false := by
  have none_ : Usize.checked_sub (Apply.input bald r t y k v a).sym_idx (Apply.input bald r t y k v a).obj.first_global = none := by
    have := Usize.checked_sub_bv_spec (Apply.input bald r t y k v a).sym_idx (Apply.input bald r t y k v a).obj.first_global
    cases e : Usize.checked_sub (Apply.input bald r t y k v a).sym_idx (Apply.input bald r t y k v a).obj.first_global with
    | none => rfl
    | some z => rw [e] at this; exact absurd this.1 (by 
        have := Apply.number y
        simp [Apply.input,bald,object,this]; omega)
  unfold tls.imported
  simp only [ApplyInput.global_flags,ApplyInput.global,none_,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok]
  rfl

theorem local_ (s : Slice Std.U8) (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (a : Std.I64) : Apply.Local s (access r t k a) (-8) := by
  obtain ⟨v,run,is⟩ := ThreadWritten.distance (i := access r t k a) (x := 0x4000f0) (p := 0x4000f8) rfl (by simp [Apply.Is,access,Apply.input]) (by simp [Apply.Is,access,Apply.input,bald,layout])
  exact ⟨rfl,own r t k a,rfl,⟨v,run,is⟩,by decide⟩

theorem local_base (s : Slice Std.U8) (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (a : Std.I64) : Apply.Local s (Apply.input bald r t 3#u32 k (UScalar.hcast .I64 0x4000f8#u64) a) 0 := by
  obtain ⟨v,run,is⟩ := ThreadWritten.distance (i := Apply.input bald r t 3#u32 k (UScalar.hcast .I64 0x4000f8#u64) a) (x := 0x4000f8) (p := 0x4000f8) rfl (by simp [Apply.Is,Apply.input]) (by simp [Apply.Is,Apply.input,bald,layout])
  exact ⟨rfl,own r t k a,rfl,⟨v,run,is⟩,by decide⟩

theorem no_slot (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (a : Std.I64) : tls.shared_initial_exec (Apply.input bald r t y k v a) = ok false := rfl

theorem site {s : Slice Std.U8} {n : Nat} (size : s.val.length = 64) (code : AccessProgram.code.relocs[n]!.code = t.val) (addend : AccessProgram.code.relocs[n]!.addend = a.val)
    (offset : AccessProgram.code.relocs[n]!.offset = k.val) (flat : r.r_offset.val = k.val) (room : k.val+4 ≤ 64) : ThreadWritten.Site s (Apply.input bald r t y k v a) 0x4000b0 AccessProgram.code AccessProgram.code.relocs[n]! := by
  have src : (Apply.input bald r t y k v a).src.val = before := was
  refine { code := code, addend := addend, offset := offset, same := flat, size := by rw [src]; decide, data := ?_, place := by rw [offset]; exact SectionExample.place_of rfl .., room := by rw [size]; exact room }
  have all : ∀ k < 64, some (Relr.Elf.bytes AccessProgram.code.data k) = (before.map (·.val))[k]? := by decide +kernel
  intro k h
  have lt : k < 64 := by have := h; rw [src] at this; exact this.trans_eq long
  have := all k lt
  rw [← src,List.getElem?_map,List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

/-! ## The turns -/

theorem src (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (a : Std.I64) : (Apply.input bald r t y k v a).src.val = before := was

noncomputable def pair : ApplyInput (σ := Bare) := access ⟨8#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 8#usize (-4)#i64
noncomputable def module : ApplyInput (σ := Bare) := access ⟨23#u64,0x200000014#u64,(-4)#i64⟩ 20#u32 23#usize (-4)#i64
noncomputable def address : ApplyInput (σ := Bare) := access ⟨42#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 42#usize (-4)#i64
noncomputable def called : ApplyInput (σ := Bare) := access ⟨46#u64,0x200000023#u64,0#i64⟩ 35#u32 46#usize 0#i64

noncomputable def base : ApplyInput (σ := Bare) := Apply.input bald ⟨51#u64,0x300000022#u64,(-4)#i64⟩ 34#u32 3#u32 51#usize (UScalar.hcast .I64 0x4000f8#u64) (-4)#i64
noncomputable def last : ApplyInput (σ := Bare) := Apply.input bald ⟨55#u64,0x300000023#u64,0#i64⟩ 35#u32 3#u32 55#usize (UScalar.hcast .I64 0x4000f8#u64) 0#i64

def smaller : Form := ⟨4,loadTP++addOffset,some 12⟩
def whole : Form := ⟨3,[0x66,0x66,0x66]++loadTP,none⟩
def number : Form := ⟨3,[0x48,0xc7,0xc0,0,0,0,0],some 3⟩

variable {s : Slice Std.U8}

theorem pair_right (I : Bool) (size : s.val.length = 64) : ∃ t, tls.apply I s pair .GeneralDynamic = ok (.Ok true,t) ∧ t.val = Apply.replaced s.val smaller 8 (-8) ∧
    ∀ (c : Case) (y : Option Reloc) (from_ : Option Nat), ThreadWritten.Filed c 0x4000b0 t 8 4 16 → ThreadRelax.Calls c 0 AccessProgram.code.relocs[0]! y ⟨8,[2,4],2^64-4⟩ → c.shared = false →
      c.owns (c.link.key 0 2) ((c.block.2 : Int)-8) 0 = true →
      ∃ a, c.access 0x4000b0 0 AccessProgram.code AccessProgram.code.relocs[0]! y from_ = some a ∧ a.ok = true ∧ a.change = (4,16) ∧ a.joined = true ∧ a.descriptor = none := by
  obtain ⟨t,run,is,right⟩ := ThreadWritten.general_right (I := I) (s := s) (i := pair) (base := 0x4000b0) (d := AccessProgram.code) (r := AccessProgram.code.relocs[0]!) (site size rfl rfl rfl rfl (by decide))
    (local_ s _ _ _ _) rfl (f := smaller) (k := ⟨8,[2,4],2^64-4⟩) (no_slot _ _ _ _) (by unfold pair; rw [src]; decide +kernel) (by unfold pair; rw [src]; decide) (by rw [size]; decide) (by decide)
  exact ⟨t,run,is,fun c y from_ => right c 0 y from_⟩

theorem module_right (I : Bool) (size : s.val.length = 64) (big : Apply.Roomy s) : ∃ t, tls.apply I s module .LocalDynamic = ok (.Ok true,t) ∧ t.val = s.val.setSlice! 20 (Apply.codes whole.code) ∧
    ∀ (c : Case) (y : Option Reloc) (from_ : Option Nat), ThreadWritten.Filed c 0x4000b0 t 23 3 12 → ThreadRelax.Calls c 0 AccessProgram.code.relocs[2]! y ⟨5,[2,4],2^64-4⟩ → c.shared = false →
      ∃ a, c.access 0x4000b0 0 AccessProgram.code AccessProgram.code.relocs[2]! y from_ = some a ∧ a.ok = true ∧ a.change = (20,12) ∧ a.joined = true ∧ a.descriptor = none ∧ a.start = some c.block.2 := by
  obtain ⟨t,run,is,right⟩ := ThreadWritten.module_right (I := I) (s := s) (i := module) (base := 0x4000b0) (d := AccessProgram.code) (r := AccessProgram.code.relocs[2]!) (site size rfl rfl rfl rfl (by decide))
    rfl rfl rfl rfl (f := whole) (k := ⟨5,[2,4],2^64-4⟩) (by unfold module; rw [src]; decide +kernel) (by unfold module; rw [src]; decide) big (by rw [size]; decide)
  exact ⟨t,run,is,fun c y from_ => right c 0 y from_⟩

theorem fresh (same : Steps.Same (39,7) s.val before) : Apply.Fresh s address 3 := fun k le _ => by
  unfold address
  rw [src]
  exact same _ (by change 39 ≤ 42-k; omega) (by change 42-k < 39+7; omega)

theorem address_right (I : Bool) (size : s.val.length = 64) (same : Steps.Same (39,7) s.val before) : ∃ t, tls.apply I s address .Descriptor = ok (.Ok false,t) ∧ t.val = Apply.replaced s.val number 42 (-8) ∧
    ∀ (c : Case) (y : Option Reloc) (from_ : Option Nat), ThreadWritten.Filed c 0x4000b0 t 42 3 7 → c.shared = false → c.label (c.link.key 0 2) ≠ Case.moduleBase → c.owns (c.link.key 0 2) ((c.block.2 : Int)-8) 0 = true →
      ∃ a, c.access 0x4000b0 0 AccessProgram.code AccessProgram.code.relocs[5]! y from_ = some a ∧ a.ok = true ∧ a.change = (39,7) ∧ a.joined = false ∧ a.descriptor = some false := by
  obtain ⟨t,run,is,right⟩ := ThreadWritten.descriptor_right (I := I) (s := s) (i := address) (base := 0x4000b0) (d := AccessProgram.code) (r := AccessProgram.code.relocs[5]!) (site size rfl rfl rfl rfl (by decide))
    (local_ s _ _ _ _) (f := number) rfl (no_slot _ _ _ _) (.inl rfl) (by unfold address; rw [src]; decide +kernel) (fresh same) (by unfold address; rw [src]; decide) (by decide)
  exact ⟨t,run,is,fun c y from_ => right c 0 y from_⟩

theorem called_right (I : Bool) (size : s.val.length = 64) : ∃ t, tls.apply I s called .DescriptorCall = ok (.Ok false,t) ∧ t.val = s.val.setSlice! 46 (Apply.codes [0x66,0x90]) ∧
    ∀ (c : Case) (y : Option Reloc) (from_ : Option Nat), ThreadWritten.Filed c 0x4000b0 t 46 0 2 →
      ∃ a, c.access 0x4000b0 0 AccessProgram.code AccessProgram.code.relocs[6]! y from_ = some a ∧ a.ok = true ∧ a.change = (46,2) ∧ a.joined = false ∧ a.descriptor = some false := by
  obtain ⟨t,run,is,right⟩ := ThreadWritten.descriptor_call_right (I := I) (s := s) (i := called) (base := 0x4000b0) (d := AccessProgram.code) (r := AccessProgram.code.relocs[6]!) (site size rfl rfl rfl rfl (by decide))
    (.inl rfl) rfl rfl (by decide +kernel)
  exact ⟨t,run,is,fun c y from_ => right c 0 y from_⟩

theorem fresh_base (same : Steps.Same (48,7) s.val before) : Apply.Fresh s base 3 := fun k le _ => by
  unfold base
  rw [src]
  exact same _ (by change 48 ≤ 51-k; omega) (by change 51-k < 48+7; omega)

theorem base_right (I : Bool) (size : s.val.length = 64) (same : Steps.Same (48,7) s.val before) : ∃ t, tls.apply I s base .Descriptor = ok (.Ok false,t) ∧ t.val = Apply.replaced s.val number 51 0 ∧
    ∀ (c : Case) (y : Option Reloc) (from_ : Option Nat), ThreadWritten.Filed c 0x4000b0 t 51 3 7 → c.shared = false → c.label (c.link.key 0 3) = Case.moduleBase →
      ∃ a, c.access 0x4000b0 0 AccessProgram.code AccessProgram.code.relocs[7]! y from_ = some a ∧ a.ok = true ∧ a.change = (48,7) ∧ a.joined = false ∧ a.descriptor = some false ∧
        a.start = some (((c.block.2 : Int)+0) % 2^64).toNat := by
  obtain ⟨t,run,is,right⟩ := ThreadWritten.descriptor_base_right (I := I) (s := s) (i := base) (base := 0x4000b0) (d := AccessProgram.code) (r := AccessProgram.code.relocs[7]!) (site size rfl rfl rfl rfl (by decide))
    (local_base s _ _ _ _) (f := number) (no_slot _ _ _ _) (.inl rfl) (by unfold base; rw [src]; decide +kernel) (fresh_base same) (by unfold base; rw [src]; decide) (by decide)
  exact ⟨t,run,is,fun c y from_ => right c 0 y from_⟩

theorem last_right (I : Bool) (size : s.val.length = 64) : ∃ t, tls.apply I s last .DescriptorCall = ok (.Ok false,t) ∧ t.val = s.val.setSlice! 55 (Apply.codes [0x66,0x90]) ∧
    ∀ (c : Case) (y : Option Reloc) (from_ : Option Nat), ThreadWritten.Filed c 0x4000b0 t 55 0 2 →
      ∃ a, c.access 0x4000b0 0 AccessProgram.code AccessProgram.code.relocs[8]! y from_ = some a ∧ a.ok = true ∧ a.change = (55,2) ∧ a.joined = false ∧ a.descriptor = some false := by
  obtain ⟨t,run,is,right⟩ := ThreadWritten.descriptor_call_right (I := I) (s := s) (i := last) (base := 0x4000b0) (d := AccessProgram.code) (r := AccessProgram.code.relocs[8]!) (site size rfl rfl rfl rfl (by decide))
    (.inl rfl) rfl rfl (by decide +kernel)
  exact ⟨t,run,is,fun c y from_ => right c 0 y from_⟩

/-- The offset in the block, which counts from the thread pointer after the relaxed access to the block. -/
def there : SystemLink.Meaning := ⟨0x4000f0,0x4000f0,0,fun _ => 0,0,0x4000f8,0x4000f8,0⟩
def offset : Apply.Known := ⟨⟨35#u64,0x200000015#u64,0#i64⟩,21#u32,2#u32,35#usize,UScalar.hcast .I64 0x4000f0#u64,0#i64,there,0x4000d3,.whole .templateOffset 4 .signed⟩

def Pair (I : Bool) := Steps.Left (Steps.Ran I pair .GeneralDynamic true before (4,16)) before (4,16)
def Module (I : Bool) := Steps.Left (Steps.Ran I module .LocalDynamic true before (20,12)) before (20,12)
def Address (I : Bool) := Steps.Left (Steps.Ran I address .Descriptor false before (39,7)) before (39,7)
def Called (I : Bool) := Steps.Left (Steps.Ran I called .DescriptorCall false before (46,2)) before (46,2)
def Base (I : Bool) := Steps.Left (Steps.Ran I base .Descriptor false before (48,7)) before (48,7)
def Last (I : Bool) := Steps.Left (Steps.Ran I last .DescriptorCall false before (55,2)) before (55,2)

/-- Bytes stored at `a` stay inside. -/
theorem stored_rest {l : List Std.U8} {a q : Nat} {x : List Nat} (out : Steps.Outside (a,x.length) q) : (l.setSlice! a (Apply.codes x))[q]? = l[q]? := by
  rw [Apply.edited,ite_eq_right (by unfold Steps.Outside at out; dsimp only at out; simp only [Apply.codes,List.length_map]; omega)]

theorem pair_step (I : Bool) : Steps.Step false false I lookups bald relas before 0#usize 2#usize () () ⟨0,true,(4,16),Pair I⟩ := by
  have known : Apply.Record bald ⟨8#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 8#usize := SectionExample.record_of rfl (by decide) (by decide)
  refine Steps.thread_step (row 0#usize (by decide)) (goes known (by simp [bald_elf_types.R_X86_64_NONE])) (.inl rfl) rfl (by decide) (by decide)
    (fun s big size => (Steps.thread_kind I (i := pair) big (by rw [size]; decide)).1 rfl) fun s _ size same => ?_
  obtain ⟨t,run,is,_⟩ := pair_right I (size.trans long)
  exact ⟨t,run,by rw [is,Steps.replaced_length],fun q out => by rw [is]; exact Steps.replaced_rest (f := smaller) (off := 8) ⟨by decide,by intro k e; cases e; decide,by decide⟩ out⟩

theorem module_step (I : Bool) : Steps.Step false false I lookups bald relas before 2#usize 4#usize () () ⟨2,true,(20,12),Module I⟩ := by
  have known : Apply.Record bald ⟨23#u64,0x200000014#u64,(-4)#i64⟩ 20#u32 2#u32 23#usize := SectionExample.record_of rfl (by decide) (by decide)
  refine Steps.thread_step (row 2#usize (by decide)) (goes known (by simp [bald_elf_types.R_X86_64_NONE])) (.inr (.inl rfl)) rfl (by decide) (by decide)
    (fun s big size => (Steps.thread_kind I (i := module) big (by rw [size]; decide)).2.1 rfl) fun s big size same => ?_
  obtain ⟨t,run,is,_⟩ := module_right I (size.trans long) big
  exact ⟨t,run,by rw [is,Apply.edited_length],fun q out => by rw [is]; exact stored_rest out⟩

theorem offset_step (I : Bool) : Steps.Step false false I lookups bald relas before 4#usize 5#usize () () ⟨4,false,(35,4),Steps.Field offset 0 before⟩ := by
  have known : Apply.Record bald offset.rela offset.type offset.symbol offset.offset := SectionExample.record_of rfl (by decide) (by decide)
  refine Steps.goes_step (x := offset) 0 (row 4#usize (by decide)) settled.guard rfl (goes known (by simp [offset,bald_elf_types.R_X86_64_NONE])) (fun s _ _ => ?_) (SectionExample.place_of rfl ..) (by decide +kernel) rfl (by decide)
    (by decide)
  have number_ : (UScalar.cast .Usize (1#u32 : Std.U32) : Std.Usize) = 1#usize := SectionExample.number_one
  have base : tls.dtp_base (Apply.input bald offset.rela offset.type offset.symbol offset.offset offset.value offset.addend) = ok (UScalar.hcast .I64 0x4000f8#u64) := by
    generalize e : Apply.input bald offset.rela offset.type offset.symbol offset.offset offset.value offset.addend = i
    have shared : i.layout.shared = false := by rw [← e]; rfl
    have gnu : i.layout.lld = false := by rw [← e]; rfl
    have pointer : i.thread_pointer = UScalar.hcast .I64 0x4000f8#u64 := by rw [← e]; rfl
    have which : i.job.section.section = 1#u32 := by rw [← e]; rfl
    obtain ⟨z,read,flags⟩ : ∃ z, Slice.index_usize i.obj.sections 1#usize = ok z ∧ z.sh_flags = 6#u64 := by
      refine ⟨SectionExample.sections[1],?_,rfl⟩
      rw [← e]
      simp [Slice.index_usize,Apply.input,bald,object,Slice.from_val,SectionExample.sections]
    have executable : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
      unfold bald_elf_types.SHF_EXECINSTR
      first | rfl | (rw [Straight.shl 1#u64 2#i32 (by decide)]; rfl)
    have some_ : ((6#u64 &&& 4#u64 : Std.U64) != 0#u64) = true := by decide +kernel
    simp only [tls.dtp_base,tls.counts_from_thread_pointer,shared,gnu,which,number_,read,flags,executable,some_,pointer,bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,
      lift,bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
  exact ⟨_,base,Apply.Is.unsigned _,Apply.Is.unsigned _⟩

theorem address_step (I : Bool) : Steps.Step false false I lookups bald relas before 5#usize 6#usize () () ⟨5,false,(39,7),Address I⟩ := by
  have known : Apply.Record bald ⟨42#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 2#u32 42#usize := SectionExample.record_of rfl (by decide) (by decide)
  refine Steps.thread_step (row 5#usize (by decide)) (goes known (by simp [bald_elf_types.R_X86_64_NONE])) (.inr (.inr (.inr (.inl rfl)))) rfl (by decide) (by decide)
    (fun s big size => (Steps.thread_kind I (i := address) big (by rw [size]; decide)).2.2.2 (.inl rfl)) fun s _ size same => ?_
  obtain ⟨t,run,is,_⟩ := address_right I (size.trans long) same
  exact ⟨t,run,by rw [is,Steps.replaced_length],fun q out => by rw [is]; exact Steps.replaced_rest (f := number) (off := 42) ⟨by decide,by intro k e; cases e; decide,by decide⟩ out⟩

theorem called_step (I : Bool) : Steps.Step false false I lookups bald relas before 6#usize 7#usize () () ⟨6,false,(46,2),Called I⟩ := by
  have known : Apply.Record bald ⟨46#u64,0x200000023#u64,0#i64⟩ 35#u32 2#u32 46#usize := SectionExample.record_of rfl (by decide) (by decide)
  refine Steps.thread_step (row 6#usize (by decide)) (goes known (by simp [bald_elf_types.R_X86_64_NONE])) (.inr (.inr (.inr (.inr (.inl rfl))))) rfl (by decide) (by decide)
    (fun s big size => Steps.call_kind I (i := called) big (by rw [size]; decide) rfl) fun s _ size same => ?_
  obtain ⟨t,run,is,_⟩ := called_right I (size.trans long)
  exact ⟨t,run,by rw [is,Apply.edited_length],fun q out => by rw [is]; exact stored_rest out⟩

theorem base_step (I : Bool) : Steps.Step false false I lookups bald relas before 7#usize 8#usize () () ⟨7,false,(48,7),Base I⟩ := by
  have known : Apply.Record bald ⟨51#u64,0x300000022#u64,(-4)#i64⟩ 34#u32 3#u32 51#usize := SectionExample.record_of rfl (by decide) (by decide)
  refine Steps.thread_step (row 7#usize (by decide)) (goes_base known (by simp [bald_elf_types.R_X86_64_NONE])) (.inr (.inr (.inr (.inl rfl)))) rfl (by decide) (by decide)
    (fun s big size => (Steps.thread_kind I (i := base) big (by rw [size]; decide)).2.2.2 (.inl rfl)) fun s _ size same => ?_
  obtain ⟨t,run,is,_⟩ := base_right I (size.trans long) same
  exact ⟨t,run,by rw [is,Steps.replaced_length],fun q out => by rw [is]; exact Steps.replaced_rest (f := number) (off := 51) ⟨by decide,by intro k e; cases e; decide,by decide⟩ out⟩

theorem last_step (I : Bool) : Steps.Step false false I lookups bald relas before 8#usize 9#usize () () ⟨8,false,(55,2),Last I⟩ := by
  have known : Apply.Record bald ⟨55#u64,0x300000023#u64,0#i64⟩ 35#u32 3#u32 55#usize := SectionExample.record_of rfl (by decide) (by decide)
  refine Steps.thread_step (row 8#usize (by decide)) (goes_base known (by simp [bald_elf_types.R_X86_64_NONE])) (.inr (.inr (.inr (.inr (.inl rfl))))) rfl (by decide) (by decide)
    (fun s big size => Steps.call_kind I (i := last) big (by rw [size]; decide) rfl) fun s _ size same => ?_
  obtain ⟨t,run,is,_⟩ := last_right I (size.trans long)
  exact ⟨t,run,by rw [is,Apply.edited_length],fun q out => by rw [is]; exact stored_rest out⟩

/-! ## The section -/

def effects (I : Bool) : List Steps.Effect := [⟨0,true,(4,16),Pair I⟩,⟨2,true,(20,12),Module I⟩,⟨4,false,(35,4),Steps.Field offset 0 before⟩,⟨5,false,(39,7),Address I⟩,⟨6,false,(46,2),Called I⟩,
  ⟨7,false,(48,7),Base I⟩,⟨8,false,(55,2),Last I⟩]

theorem all (I : Bool) : Steps.All false false I lookups bald relas 9#usize before () 9 0#usize 0 () (effects I) :=
  .step (by decide) (pair_step I) (.step (by decide) (module_step I) (.step (by decide) (offset_step I) (.step (by decide) (address_step I) (.step (by decide) (called_step I) (.step (by decide) (base_step I) (.step (by decide) (last_step I) (.done (by decide))))))))

/-- Bytes in a part of a section, by their numbers. -/
theorem read {l : List Std.U8} {w : List Nat} {a n : Nat} (is : ((l.drop a).take n).map (·.val) = w) {q : Nat} (low : a ≤ q) (high : q < a+n) : (l[q]?).map (·.val) = w[q-a]? := by
  rw [← is,List.getElem?_map,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  congr 2; omega

/-- The bytes that the loop leaves. -/
theorem left {I : Bool} {u : Slice Std.U8} (size : u.val.length = 64) (holds : ∀ e ∈ effects I, e.holds u.val) (rest : ∀ q, (∀ e ∈ effects I, Steps.Outside e.part q) → u.val[q]? = before[q]?) :
    u.val.map (·.val) = AccessProgram.loaded := by
  have one : Pair I u.val := holds ⟨0,true,(4,16),Pair I⟩ (by simp [effects])
  have two : Module I u.val := holds ⟨2,true,(20,12),Module I⟩ (by simp [effects])
  have three : Steps.Field offset 0 before u.val := holds ⟨4,false,(35,4),Steps.Field offset 0 before⟩ (by simp [effects])
  have four : Address I u.val := holds ⟨5,false,(39,7),Address I⟩ (by simp [effects])
  have five : Called I u.val := holds ⟨6,false,(46,2),Called I⟩ (by simp [effects])
  have six : Base I u.val := holds ⟨7,false,(48,7),Base I⟩ (by simp [effects])
  have seven : Last I u.val := holds ⟨8,false,(55,2),Last I⟩ (by simp [effects])
  have w1 : ((u.val.drop 4).take 16).map (·.val) = [0x64,0x48,0x8b,0x04,0x25,0,0,0,0,0x48,0x8d,0x80,0xf8,0xff,0xff,0xff] := by
    obtain ⟨t,_,_,same,s,_,size',fresh,run⟩ := one
    obtain ⟨t',run',is,_⟩ := pair_right I (size'.trans long)
    cases ParseRun.same (run.symm.trans run')
    rw [← Steps.window same (lo := 4) (k := 16) (by decide) (by decide),is]
    exact (ThreadWritten.taken (f := smaller) (off := 8) (k := 12) (by decide) (by rw [size']; decide) ⟨by decide,by intro k e; cases e; decide,by decide⟩ rfl).trans (by decide +kernel)
  have w2 : ((u.val.drop 20).take 12).map (·.val) = [0x66,0x66,0x66,0x64,0x48,0x8b,0x04,0x25,0,0,0,0] := by
    obtain ⟨t,_,_,same,s,big,size',fresh,run⟩ := two
    obtain ⟨t',run',is,_⟩ := module_right I (size'.trans long) big
    cases ParseRun.same (run.symm.trans run')
    rw [← Steps.window same (lo := 20) (k := 12) (by decide) (by decide),is]
    exact (congrArg _ (GotWritten.put_there (l := s.val) (k := 20) (x := Apply.codes whole.code) (by rw [size']; decide))).trans (by decide +kernel)
  have w3 : ((u.val.drop 35).take 4).map (·.val) = [0xf8,0xff,0xff,0xff] := (congrArg _ three.2.1).trans (by decide +kernel)
  have w4 : ((u.val.drop 39).take 7).map (·.val) = [0x48,0xc7,0xc0,0xf8,0xff,0xff,0xff] := by
    obtain ⟨t,_,_,same,s,_,size',fresh,run⟩ := four
    obtain ⟨t',run',is,_⟩ := address_right I (size'.trans long) fresh
    cases ParseRun.same (run.symm.trans run')
    rw [← Steps.window same (lo := 39) (k := 7) (by decide) (by decide),is]
    exact (ThreadWritten.taken (f := number) (off := 42) (k := 3) (by decide) (by rw [size']; decide) ⟨by decide,by intro k e; cases e; decide,by decide⟩ rfl).trans (by decide +kernel)
  have w5 : ((u.val.drop 46).take 2).map (·.val) = [0x66,0x90] := by
    obtain ⟨t,_,_,same,s,_,size',fresh,run⟩ := five
    obtain ⟨t',run',is,_⟩ := called_right I (size'.trans long)
    cases ParseRun.same (run.symm.trans run')
    rw [← Steps.window same (lo := 46) (k := 2) (by decide) (by decide),is]
    exact (congrArg _ (GotWritten.put_there (l := s.val) (k := 46) (x := Apply.codes [0x66,0x90]) (by rw [size']; decide))).trans (by decide +kernel)
  have w6 : ((u.val.drop 48).take 7).map (·.val) = [0x48,0xc7,0xc0,0,0,0,0] := by
    obtain ⟨t,_,_,same,s,_,size',fresh,run⟩ := six
    obtain ⟨t',run',is,_⟩ := base_right I (size'.trans long) fresh
    cases ParseRun.same (run.symm.trans run')
    rw [← Steps.window same (lo := 48) (k := 7) (by decide) (by decide),is]
    exact (ThreadWritten.taken (f := number) (off := 51) (k := 3) (by decide) (by rw [size']; decide) ⟨by decide,by intro k e; cases e; decide,by decide⟩ rfl).trans (by decide +kernel)
  have w7 : ((u.val.drop 55).take 2).map (·.val) = [0x66,0x90] := by
    obtain ⟨t,_,_,same,s,_,size',fresh,run⟩ := seven
    obtain ⟨t',run',is,_⟩ := last_right I (size'.trans long)
    cases ParseRun.same (run.symm.trans run')
    rw [← Steps.window same (lo := 55) (k := 2) (by decide) (by decide),is]
    exact (congrArg _ (GotWritten.put_there (l := s.val) (k := 55) (x := Apply.codes [0x66,0x90]) (by rw [size']; decide))).trans (by decide +kernel)
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_map]
  by_cases lt : q < 64
  case neg => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [AccessProgram.loaded]; omega)]; rfl
  by_cases a : 4 ≤ q ∧ q < 20
  · rw [read w1 a.1 a.2]; revert q; decide +kernel
  by_cases b : 20 ≤ q ∧ q < 32
  · rw [read w2 b.1 b.2]; revert q; decide +kernel
  by_cases c : 35 ≤ q ∧ q < 39
  · rw [read w3 c.1 c.2]; revert q; decide +kernel
  by_cases d : 39 ≤ q ∧ q < 46
  · rw [read w4 d.1 d.2]; clear a b c; revert q; decide +kernel
  by_cases e : 46 ≤ q ∧ q < 48
  · rw [read w5 e.1 e.2]; clear a b c d; revert q; decide +kernel
  by_cases g : 48 ≤ q ∧ q < 55
  · rw [read w6 g.1 g.2]; clear a b c d e; revert q; decide +kernel
  by_cases h : 55 ≤ q ∧ q < 57
  · rw [read w7 h.1 h.2]; clear a b c d e g; revert q; decide +kernel
  rw [rest q (by simp only [effects,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Steps.Outside]; omega)]
  have same : ∀ q < 64, q < 4 ∨ 32 ≤ q ∧ q < 35 ∨ 57 ≤ q → (before[q]?).map (·.val) = AccessProgram.loaded[q]? := by decide +kernel
  exact same q lt (by omega)

/-- **The loop leaves the bytes of the file, and the claim accepts the section.** -/
theorem accesses_right (I : Bool) : ∃ (c : Case) (u : Slice Std.U8), File.open c.bytes (some (0,0)) = .ok c.file ∧
    run false false I lookups bald () section_ relas 0#usize 9#usize = ok (.Ok false,(),u) ∧ u.val.map (·.val) = AccessProgram.loaded ∧ c.holds 0 0x4000b0 = true := by
  obtain ⟨f,opened,own,facts⟩ := AccessProgram.opens
  have there_ := AccessProgram.there own facts
  have apart : (effects I).Pairwise fun a b => Steps.Apart a.part b.part := by
    unfold effects
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,false_implies,implies_true,List.Pairwise.nil,and_true]
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> intro q <;> unfold Steps.Outside <;> dsimp only <;> omega
  obtain ⟨u,run,size,holds,rest,right⟩ := (all I).right apart section_ (by unfold Apply.Roomy; rw [was,long]; scalar_tac) was
  have is := left (size.trans long) holds rest
  have wide : u.val.length = 64 := size.trans long
  have bytes : ∀ q (h : q < u.val.length), Relr.Elf.bytes (AccessProgram.case f).bytes (176+q) = u.val[q].val := by
    intro q h
    rw [there_.bytes q ((h.trans_eq wide).trans_eq (by decide : 64 = AccessProgram.loaded.length))]
    simp only [← is,List.getElem_map]
  have near : (AccessProgram.case f).near 0x4000b0 u.val.length = some 176 := by rw [wide]; exact there_.placed.near
  have more : ∀ k < 64, ((AccessProgram.case f).near (0x4000b0+k) 0).isSome = true := fun k lt => by
    unfold Case.near View.offset at near ⊢
    rw [show Relr.Mapping.mapRange (AccessProgram.case f).view.segments (AccessProgram.case f).bytes.size (0x4000b0+k) 0 = _ from Relr.Mapping.mapRange_subrange f.read.layout near k 0 (by omega) (by omega)]
    rfl
  have data : ∀ q (h : q < before.length), Relr.Elf.bytes AccessProgram.code.data q = before[q].val := by
    have all : ∀ q < 64, some (Relr.Elf.bytes AccessProgram.code.data q) = (before[q]?).map (·.val) := by decide +kernel
    intro q h
    have := all q (h.trans_eq long)
    rw [List.getElem?_eq_getElem h] at this
    exact Option.some.inj this
  have constant : ∀ k m, 0 < m → k+m ≤ 64 → (AccessProgram.case f).constant (0x4000b0+k) m 5 = true := fun k m some_ fits => FileRows.constant_part there_.constant some_ fits
  have block : (AccessProgram.case f).block.2 = 0x4000f8 := by unfold Case.block; rw [there_.template]; rfl
  have calls : ∀ {n k : Nat} {e : Callee}, AccessProgram.code.relocs[n]!.offset+e.delta = AccessProgram.code.relocs[k]!.offset → AccessProgram.code.relocs[n+1]? = some AccessProgram.code.relocs[k]! → e.codes.contains 4 = true →
      AccessProgram.code.relocs[k]!.code = 4 → AccessProgram.code.relocs[k]!.symbol = 1 → ThreadRelax.Calls (AccessProgram.case f) 0 AccessProgram.code.relocs[n]! AccessProgram.code.relocs[n+1]? e :=
    fun a b c d e => ⟨_,b,a.symm,by rw [d]; exact c,by rw [e]; exact there_.named.1⟩
  have right := right (AccessProgram.case f) 0 0x4000b0 176 (some (AccessProgram.case f).block.2) (fun _ => false)
  rw [AccessProgram.data f] at right
  have two : Module I u.val := holds ⟨2,true,(20,12),Module I⟩ (by simp [effects])
  -- The access to the block, whatever came before it.
  have whole_ : ∀ from_ : Option Nat, ∃ a, (AccessProgram.case f).access 0x4000b0 0 AccessProgram.code AccessProgram.code.relocs[2]! AccessProgram.code.relocs[2+1]? from_ = some a ∧ a.ok = true ∧
      a.change = (20,12) ∧ a.joined = true ∧ a.descriptor = none ∧ a.start = some (AccessProgram.case f).block.2 := fun from_ => by
    obtain ⟨t,_,_,same,s,big,size',_,run⟩ := two
    obtain ⟨t',run',_,right⟩ := module_right I (size'.trans long) big
    cases ParseRun.same (run.symm.trans run')
    refine right _ _ from_ ⟨?_,more 32 (by decide)⟩ (calls (k := 3) rfl rfl rfl rfl rfl) rfl
    have code := Steps.code_in near bytes (lo := 20) (m := 12) (by rw [wide]; decide) (constant 20 12 (by decide) (by decide))
    rwa [← Steps.window same (Nat.le_refl _) (Nat.le_refl _)] at code
  have six : Base I u.val := holds ⟨7,false,(48,7),Base I⟩ (by simp [effects])
  -- The same for the descriptor of the block.
  have base_ : ∀ from_ : Option Nat, ∃ a, (AccessProgram.case f).access 0x4000b0 0 AccessProgram.code AccessProgram.code.relocs[7]! AccessProgram.code.relocs[7+1]? from_ = some a ∧ a.ok = true ∧
      a.change = (48,7) ∧ a.joined = false ∧ a.descriptor = some false ∧ a.start = some (AccessProgram.case f).block.2 := fun from_ => by
    obtain ⟨t,_,_,same,s,_,size',fresh,run⟩ := six
    obtain ⟨t',run',_,right⟩ := base_right I (size'.trans long) fresh
    cases ParseRun.same (run.symm.trans run')
    have code := Steps.code_in near bytes (lo := 48) (m := 7) (by rw [wide]; decide) (constant 48 7 (by decide) (by decide))
    rw [← Steps.window same (Nat.le_refl _) (Nat.le_refl _)] at code
    obtain ⟨a,access,ok_,change,joined,kind,start⟩ := right (AccessProgram.case f) AccessProgram.code.relocs[7+1]? from_ ⟨code,more 55 (by decide)⟩ rfl there_.named.2.2
    exact ⟨a,access,ok_,change,joined,kind,by rw [start,block]; rfl⟩
  have none_ : ∀ n < 9, n ≠ 2 → n ≠ 7 → SectionMeans.anchors (AccessProgram.case f) 0 AccessProgram.code.relocs[n]! = false := by
    have codes : ∀ n < 9, n ≠ 2 → n ≠ 7 → (AccessProgram.code.relocs[n]!.code == 20) = false ∧ (n = 5 ∧ AccessProgram.code.relocs[n]!.symbol = 2 ∨ [34,45].contains AccessProgram.code.relocs[n]!.code = false) := by decide +kernel
    intro n lt other further
    obtain ⟨a,b⟩ := codes n lt other further
    unfold SectionMeans.anchors
    rw [a,Bool.false_or]
    rcases b with ⟨_,b⟩ | b
    · rw [b,there_.named.2.1]; simp [Case.moduleBase]
    · rw [b]; rfl
  have from_ : SectionMeans.origin (AccessProgram.case f) 0x4000b0 0 AccessProgram.code (some (AccessProgram.case f).block.2) = some (AccessProgram.case f).block.2 := by
    unfold SectionMeans.origin
    rw [ite_eq_right]
    intro h
    simp only [Bool.and_eq_true] at h
    have := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp h.1) 2 (by decide)
    exact this rfl
  refine ⟨AccessProgram.case f,u,by rw [show (AccessProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,right rfl rfl data there_.placed bytes ?_ ?_ ?_ (by rw [there_.writes]; simp)⟩
  · intro n lt mark
    by_cases e : n = 2
    · subst e
      obtain ⟨a,access,_,_,_,_,start⟩ := whole_ none
      exact ⟨a,access,start⟩
    by_cases further : n = 7
    · subst further
      obtain ⟨a,access,_,_,_,_,start⟩ := base_ none
      exact ⟨a,access,start⟩
    · exact absurd (mark.symm.trans (none_ n lt e further)) (by decide)
  · intro h
    have both : false = true := (h 2 (by decide)).symm.trans (rfl : SectionMeans.anchors (AccessProgram.case f) 0 AccessProgram.code.relocs[2]! = true)
    cases both
  change ∀ e ∈ effects I, Steps.Right (AccessProgram.case f) 0x4000b0 0 AccessProgram.code (SectionMeans.origin (AccessProgram.case f) 0x4000b0 0 AccessProgram.code (some (AccessProgram.case f).block.2)) _ before u.val e
  rw [from_]
  intro e mem
  have hold := holds e mem
  unfold effects at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine Steps.thread_changed hold (by decide) near bytes (constant 4 16 (by decide) (by decide)) rfl (by decide) (fun s t _ size' _ run code => ?_) _
    obtain ⟨t',run',_,right⟩ := pair_right I (size'.trans long)
    cases ParseRun.same (run.symm.trans run')
    have filed : ThreadWritten.Filed (AccessProgram.case f) 0x4000b0 t 8 4 16 := ⟨code,more 20 (by decide)⟩
    have called_ : ThreadRelax.Calls (AccessProgram.case f) 0 AccessProgram.code.relocs[0]! AccessProgram.code.relocs[0+1]? ⟨8,[2,4],2^64-4⟩ := calls (k := 1) (by decide) (by rfl) (by decide) (by decide) (by decide)
    obtain ⟨a,access,ok_,change,joined,plain⟩ := right (AccessProgram.case f) _ _ filed called_ rfl there_.owns
    exact ⟨a,access,ok_,change,joined,.inl plain⟩
  · refine Steps.thread_changed hold (by decide) near bytes (constant 20 12 (by decide) (by decide)) rfl (by decide) (fun _ _ _ _ _ _ _ => ?_) _
    obtain ⟨a,access,ok_,change,joined,plain,_⟩ := whole_ (some (AccessProgram.case f).block.2)
    exact ⟨a,access,ok_,change,joined,.inl plain⟩
  · have still : (AccessProgram.case f).file.still (0x4000b0+offset.offset.val) offset.rule.width = true := by
      have := constant 35 4 (by decide) (by decide)
      unfold Case.constant at this
      simp only [Bool.and_eq_true] at this
      exact this.2
    have placed : Steps.Placed (AccessProgram.case f) 0x4000b0 176 AccessProgram.code offset 0 before u.val 4 :=
      ⟨hold,rfl,by decide,by decide,by decide,by decide,by decide,by decide,by decide,data,near,bytes,by decide +kernel,still⟩
    have symbol : AccessProgram.code.relocs[4]!.symbol = 2 := by decide
    refine Steps.distance_right (x := offset) (lead := 0) (start_ := some (AccessProgram.case f).block.2) placed (by decide) (.inr ⟨.inr rfl,(show (0x4000f8 : Nat) = (AccessProgram.case f).block.2 from block.symm)⟩) (.inr ⟨⟨0,2,0,?_⟩,?_,?_⟩) _
    · rw [symbol]; exact AccessProgram.place_x
    · rw [there_.template]; rfl
    · rw [symbol]; exact AccessProgram.stands_x f 0
  · refine Steps.thread_changed hold (by decide) near bytes (constant 39 7 (by decide) (by decide)) rfl (by decide) (fun s t _ size' fresh run code => ?_) _
    obtain ⟨t',run',_,right⟩ := address_right I (size'.trans long) fresh
    cases ParseRun.same (run.symm.trans run')
    obtain ⟨a,access,ok_,change,joined,kind⟩ := right (AccessProgram.case f) _ _ ⟨code,more 46 (by decide)⟩ rfl (by rw [there_.named.2.1]; decide) there_.owns
    exact ⟨a,access,ok_,change,joined,.inr kind⟩
  · refine Steps.thread_changed hold (by decide) near bytes (constant 46 2 (by decide) (by decide)) rfl (by decide) (fun s t _ size' _ run code => ?_) _
    obtain ⟨t',run',_,right⟩ := called_right I (size'.trans long)
    cases ParseRun.same (run.symm.trans run')
    obtain ⟨a,access,ok_,change,joined,kind⟩ := right (AccessProgram.case f) _ _ ⟨code,more 48 (by decide)⟩
    exact ⟨a,access,ok_,change,joined,.inr kind⟩
  · refine Steps.thread_changed hold (by decide) near bytes (constant 48 7 (by decide) (by decide)) rfl (by decide) (fun _ _ _ _ _ _ _ => ?_) _
    obtain ⟨a,access,ok_,change,joined,kind,_⟩ := base_ (some (AccessProgram.case f).block.2)
    exact ⟨a,access,ok_,change,joined,.inr kind⟩
  · refine Steps.thread_changed hold (by decide) near bytes (constant 55 2 (by decide) (by decide)) rfl (by decide) (fun s t _ size' _ run code => ?_) _
    obtain ⟨t',run',_,right⟩ := last_right I (size'.trans long)
    cases ParseRun.same (run.symm.trans run')
    obtain ⟨a,access,ok_,change,joined,kind⟩ := right (AccessProgram.case f) _ _ ⟨code,more 57 (by decide)⟩
    exact ⟨a,access,ok_,change,joined,.inr kind⟩

#print axioms accesses_right
end AccessExample
