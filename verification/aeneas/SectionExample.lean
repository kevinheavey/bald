import SectionWords
import SectionThreads
import SectionProgram
import ApplyImage
import FieldsExample
import GotExample
import ForeignFields

/-! The assumptions of `Steps.All.right` hold together: Bald's loop over the section of `SectionProgram` leaves the bytes that the file there has, and the claim accepts the section.
The fields of the three relocations are only the opcodes of the next instruction apart. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace SectionExample
open SystemLink SystemLink.Meaning FieldsExample

/-- Foreign values without content. No section lost bytes. -/
inductive Bare
instance : Foreign Bare := by constructor <;> exact Unit
instance : ForeignCalls Bare := by
  constructor
  foreign_fn bald_layout_placement.Deletions.is_empty => fun _ => ok true
  all_goals intros; exact fail .panic

def before : List Std.U8 := [0xc3#u8,0x90#u8,0x90#u8,0x90#u8, 0xe8#u8,0#u8,0#u8,0#u8,0#u8, 0x48#u8,0x8b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8, 0x48#u8,0x8b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8,
  0xc3#u8, 0x90#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8]
def section_ : Slice Std.U8 := .from before (by simp [before]; scalar_tac)
theorem was : section_.val = before := Slice.from_val _ _

noncomputable def symbols : List bald_elf_abi.Sym := [by fill,{(by fill : bald_elf_abi.Sym) with st_info := 2#u8, st_shndx := 1#u16},{(by fill : bald_elf_abi.Sym) with st_info := 6#u8, st_shndx := 2#u16}]
noncomputable def sections : List bald_elf_abi.Shdr := [by fill,{(by fill : bald_elf_abi.Shdr) with sh_flags := 6#u64},by fill]
noncomputable def object : bald_input_types.ObjectFile := {(by fill : bald_input_types.ObjectFile) with
  symbols := .from symbols (by simp [symbols]; scalar_tac), sections := .from sections (by simp [sections]; scalar_tac), first_global := 3#usize, elf32 := false}
noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Bare) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Bare)) with
  arch := .X86_64, shared := false, pie := false, lld := false, unapplied := none, x86_relax := true, x86_call_nop := {byte := 103#u8, suffix := false}, tp_addr := 0x4000d8#u64}

def values : List Std.U64 := [0#u64,0x4000b0#u64,0x4000d0#u64]
/-- The symbols of the object by their flags: the last is thread-local. -/
def flags : List Std.U8 := [0#u8,0#u8,bald_input_types.symbol_flags.TLS]

noncomputable def bald : Section (σ := Bare) := {(by fill : Section (σ := Bare)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x4000b0#u64, «section» := {(by fill : bald_input_types.InputSectionId) with «section» := 1#u32}}
  obj := object, layout := layout, src := section_, base := 0#usize, values := .from values (by simp [values]; scalar_tac), symbol_flags := .from flags (by simp [flags]; scalar_tac)
  shared_dyn := none, branch_routes := none, weak_calls := false, unallocated := false, tls_offsets := false, debug := none, deletions := none, jump_flip := none, direct_words := false}

def lookups : Lookups Unit := {merges := fun _ _ => ok false, merged := fun _ _ _ => fail .panic, twin := fun _ _ _ => fail .panic}

def rows : List bald_elf_abi.Rela := [⟨5#u64,0x100000004#u64,(-4)#i64⟩,⟨12#u64,0x10000002a#u64,(-4)#i64⟩,⟨19#u64,0x200000016#u64,(-4)#i64⟩]
def relas : bald_reloc_records.Relocations := .Full (.from rows (by simp [rows]; scalar_tac))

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

theorem record_of {σ : Type} [Foreign σ] {S : Section (σ := σ)} (zero : S.base = 0#usize) {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} (info : r.r_info.val = 2^32*n.val+t.val)
    (off : r.r_offset.val = k.val) : Apply.Record S r t n k where
  type := by
    have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = t.val := by
      have : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
        change r.r_info.val &&& (2^32-1) = _
        exact Nat.and_two_pow_sub_one_eq_mod _ _
      have small : t.val < 2^32 := t.hBounds
      omega
    obtain ⟨y,run,fits,-⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX))
    obtain ⟨z,rfl,is⟩ := fits (by rw [low]; have := t.hBounds; scalar_tac)
    have : z = t := (UScalar.eq_equiv _ _).mpr (is.trans low)
    subst this
    simp only [bald_elf_abi.Rela.rtype,run,core.result.Result.expect,lift,bind_ok,bind_tc_ok]
  symbol := by
    have shift : r.r_info >>> 32#i32 = ok ⟨r.r_info.bv >>> 32⟩ := Straight.shr r.r_info 32#i32 (by decide)
    have high : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val = n.val := by
      change (r.r_info.bv >>> 32).toNat = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      have small : t.val < 2^32 := t.hBounds
      have info : r.r_info.bv.toNat = 2^32*n.val+t.val := info
      omega
    obtain ⟨y,run,fits,-⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec ⟨r.r_info.bv >>> 32⟩)
    obtain ⟨z,rfl,is⟩ := fits (by rw [high]; have := n.hBounds; scalar_tac)
    have : z = n := (UScalar.eq_equiv _ _).mpr (is.trans high)
    subst this
    simp only [bald_elf_abi.Rela.sym,shift,Straight.shrU64 _ 32#i32 (by decide),show (32#i32).toNat = 32 from rfl,run,core.result.Result.expect,lift,bind_ok,bind_tc_ok]
  offset := by
    apply (UScalar.eq_equiv _ _).mpr
    have small := k.hBounds
    have cast_ : (UScalar.cast .Usize r.r_offset : Std.Usize).val = k.val := by rw [UScalar.cast_val_eq,off]; exact Nat.mod_eq_of_lt small
    rw [zero,core.num.Usize.wrapping_sub_val_eq,cast_,show (0#usize : Std.Usize).val = 0 from rfl,Nat.sub_zero,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact small)

theorem record {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} (info : r.r_info.val = 2^32*n.val+t.val) (off : r.r_offset.val = k.val) : Apply.Record bald r t n k := record_of rfl info off

theorem row (i : Std.Usize) (h : i.val < 3) : bald_reloc_records.Relocations.at relas i = ok (rows[i.val]'h) := by
  have there : (Slice.from rows (by simp [rows]; scalar_tac)).val = rows := Slice.from_val _ _
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) (.from rows (by simp [rows]; scalar_tac)) i = ok (some (rows[i.val]'h)) := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get,there,rows,h]
  simp only [bald_reloc_records.Relocations.at,relas,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,bind_ok,bind_tc_ok]
  rfl

theorem old_values : bald.values.val = values := Slice.from_val _ _
theorem old_flags : bald.symbol_flags.val = flags := Slice.from_val _ _

/-- A symbol of the object is an ordinary one for the loop. -/
theorem plain {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {w : Std.U64} (known : Apply.Record bald r t n k) (kind : t ≠ bald_elf_types.R_X86_64_NONE)
    (which : n.val = 1 ∧ w = 0x4000b0#u64 ∨ n.val = 2 ∧ w = 0x4000d0#u64) : Apply.Plain false lookups () bald r t n k (UScalar.hcast .I64 w) r.r_addend := by
  rcases which with ⟨num,rfl⟩ | ⟨num,rfl⟩
  · exact Apply.settled_plain false settled known kind (by rw [old_values,num]; rfl) (by decide) rfl (f := 0#u8) (by rw [old_flags,num]; rfl) (by decide +kernel) (by decide +kernel)
  · exact Apply.settled_plain false settled known kind (by rw [old_values,num]; rfl) (by decide) rfl (f := bald_input_types.symbol_flags.TLS) (by rw [old_flags,num]; rfl)
      (by decide +kernel) (by decide +kernel)

/-- The address of a field. -/
theorem place_of {σ : Type} [Foreign σ] {S : Section (σ := σ)} (zero : S.base = 0#usize) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (v a : Std.I64) :
    Apply.At (Apply.input S r t n k v a).place (S.job.addr.val+k.val) := by
  have sum : (core.num.Usize.wrapping_add k 0#usize).val = k.val := by
    rw [core.num.Usize.wrapping_add_val_eq,show (0#usize : Std.Usize).val = 0 from rfl,Nat.add_zero]
    exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact k.hBounds)
  have cast_ : (UScalar.cast .U64 (core.num.Usize.wrapping_add k 0#usize) : Std.U64).val = k.val := by
    rw [UScalar.cast_val_eq,sum]
    refine Nat.mod_eq_of_lt ?_
    have small := k.hBounds
    rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits,h] at small ⊢ <;> omega
  have := Apply.Is.address S.job.addr (UScalar.cast .U64 (core.num.Usize.wrapping_add k 0#usize))
  rw [cast_] at this
  unfold Apply.input
  rw [zero]
  exact_mod_cast this

theorem place (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (v a : Std.I64) : Apply.At (Apply.input bald r t n k v a).place (0x4000b0+k.val) := place_of rfl ..

/-! ## The call -/

/-- What the reference calls the addresses. -/
def there : SystemLink.Meaning := ⟨0x4000b0,0x4000b0,0,fun _ => 0,0,0,0x4000d8,0⟩
def call : Apply.Known := ⟨⟨5#u64,0x100000004#u64,(-4)#i64⟩,4#u32,1#u32,5#usize,UScalar.hcast .I64 0x4000b0#u64,(-4)#i64,there,0x4000b5,.whole .branch 4 .signed⟩

theorem call_step (I : Bool) : Steps.Step false false I lookups bald relas before 0#usize 1#usize () () ⟨0,false,(5,4),Steps.Field call 0 before⟩ := by
  have known : Apply.Record bald call.rela call.type call.symbol call.offset := record (by decide) (by decide)
  have place : Apply.At (Apply.input bald call.rela call.type call.symbol call.offset call.value call.addend).place call.address := place ..
  obtain ⟨agrees,reads⟩ := Apply.static_known (look := lookups) (l := ()) (w := 0x4000b0#u64) false settled
    ⟨by rw [old_values]; rfl,⟨0#u8,by rw [old_flags]; rfl,by decide +kernel⟩,rfl,by decide⟩ known there rfl rfl rfl (by decide) (rule := call.rule) rfl 0x4000b5 place (size := 32) (by decide)
  exact Steps.word_step (x := call) 0 (row 0#usize (by decide)) settled.guard rfl reads (fun s _ _ => agrees.finds s) place (by decide +kernel) rfl (by decide) (by decide)

/-! ## The load of an address -/

noncomputable def load : ApplyInput (σ := Bare) := Apply.input bald ⟨12#u64,0x10000002a#u64,(-4)#i64⟩ 42#u32 1#u32 12#usize (UScalar.hcast .I64 0x4000b0#u64) (-4)#i64

theorem number_one : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := (UScalar.eq_equiv _ _).mpr (Apply.number 1#u32)

theorem load_flags : load.global_flags = ok none := by
  have none_ : Usize.checked_sub load.sym_idx load.obj.first_global = none := by
    have := Usize.checked_sub_bv_spec load.sym_idx load.obj.first_global
    cases e : Usize.checked_sub load.sym_idx load.obj.first_global with
    | none => rfl
    | some z => rw [e] at this; exact absurd this.1 (by simp [load,Apply.input,bald,object])
  simp only [ApplyInput.global_flags,ApplyInput.global,none_,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok]

theorem load_use : got.got_use load none (Apply.pic load) = ok .RelaxMovToLea := by
  refine GotExample.found (y := symbols[1]) (z := sections[1]) (n := 1#usize) ?_ rfl rfl number_one ?_ rfl rfl rfl (by simp [alloc.vec.Vec.is_empty,load,Apply.input,bald,layout]) ?_ ?_
  · rw [show load.sym_idx = 1#usize from number_one]
    simp [Slice.index_usize,load,Apply.input,bald,object,Slice.from_val,symbols]
  · simp [Slice.index_usize,load,Apply.input,bald,object,Slice.from_val,sections]
  · rw [show load.src.val = before from was]
    decide +kernel
  · rw [show load.src.val = before from was]
    decide +kernel

/-- Whatever else the section holds, the load becomes `mov $f, %rax`. -/
theorem load_moved {s : Slice Std.U8} (size : s.val.length = 32) (same : Steps.Same (9,7) s.val before) :
    ∃ t, Apply.Relaxed s load true t ∧ (t.val.drop 9).take 7 = [0x48#u8,0xc7#u8,0xc0#u8,0xb0#u8,0#u8,0x40#u8,0#u8] := by
  obtain ⟨t,done,bytes⟩ := GotExample.moved (s := s) (i := load) load_flags load_use rfl rfl rfl rfl (by decide) (by rw [size]; decide)
    ⟨(same 9 (by decide) (by decide)).trans rfl,(same 10 (by decide) (by decide)).trans rfl,(same 11 (by decide) (by decide)).trans rfl⟩ (by decide +kernel)
  exact ⟨t,done,bytes.trans (by decide +kernel)⟩

/-- A relaxed instruction is the only one that Bald writes for a section. -/
theorem relaxed_same {σ : Type} [Foreign σ] [ForeignCalls σ] {s t t' : Slice Std.U8} {i : ApplyInput (σ := σ)} (h : Apply.Relaxed s i true t) (h' : Apply.Relaxed s i true t') : t = t' := by
  obtain ⟨f,u,m,a,b,c,d⟩ := h
  obtain ⟨f',u',m',a',b',c',d'⟩ := h'
  cases ParseRun.same (a.symm.trans a')
  cases ParseRun.same (b.symm.trans b')
  cases ParseRun.same (c.symm.trans c')
  cases ParseRun.same (d.symm.trans d')
  rfl

/-- What is known about the section after the load is relaxed. -/
def Loaded (l : List Std.U8) : Prop := Steps.Left (fun u => ∃ s : Slice Std.U8, s.val.length = before.length ∧ Steps.Same (Steps.got_part 42#u32 12#usize) s.val before ∧ Apply.Relaxed s load true u)
  before (Steps.got_part 42#u32 12#usize) l

theorem part : Steps.got_part 42#u32 12#usize = (9,7) := by decide

theorem load_step (I : Bool) : Steps.Step false false I lookups bald relas before 1#usize 2#usize () () ⟨1,false,Steps.got_part 42#u32 12#usize,Loaded⟩ := by
  have known : Apply.Record bald ⟨12#u64,0x10000002a#u64,(-4)#i64⟩ 42#u32 1#u32 12#usize := record (by decide) (by decide)
  obtain ⟨t,done,_⟩ := load_moved (s := section_) (by rw [was]; decide) (fun q _ _ => by rw [was])
  refine Steps.got_step (row 1#usize (by decide)) (plain known (by simp [bald_elf_types.R_X86_64_NONE]) (.inl ⟨rfl,rfl⟩)).goes (.inr (.inr (.inl rfl))) (Apply.named_symbol ..) rfl rfl (by decide) (by decide) (fun q _ => ?_)
    (by intro _ h; exact absurd h (by decide)) (s₀ := section_) (by rw [was]; decide) done
  rw [show bald.src.val = before from was]

/-! ## The load of a distance -/

noncomputable def thread : ApplyInput (σ := Bare) := Apply.input bald ⟨19#u64,0x200000016#u64,(-4)#i64⟩ 22#u32 2#u32 19#usize (UScalar.hcast .I64 0x4000d0#u64) (-4)#i64
def form : LinkReference.TlsLower.Form := ⟨3,[0x48,0xc7,0xc0,0,0,0,0],some 3⟩

theorem thread_flags : thread.global_flags = ok none := by
  have none_ : Usize.checked_sub thread.sym_idx thread.obj.first_global = none := by
    have := Usize.checked_sub_bv_spec thread.sym_idx thread.obj.first_global
    cases e : Usize.checked_sub thread.sym_idx thread.obj.first_global with
    | none => rfl
    | some z => rw [e] at this; exact absurd this.1 (by simp [thread,Apply.input,bald,object])
  simp only [ApplyInput.global_flags,ApplyInput.global,none_,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok]

theorem thread_local (s : Slice Std.U8) : Apply.Local s thread (-8) := by
  obtain ⟨v,run,is⟩ := ThreadWritten.distance (i := thread) (x := 0x4000d0) (p := 0x4000d8) rfl (by simp [Apply.Is,thread,Apply.input]) (by simp [Apply.Is,thread,Apply.input,bald,layout])
  refine ⟨rfl,?_,rfl,⟨v,run,is⟩,by decide⟩
  unfold tls.imported
  rw [thread_flags,bind_ok]; rfl

theorem thread_site {s : Slice Std.U8} (size : s.val.length = 32) : ThreadWritten.Site s thread 0x4000b0 SectionProgram.code SectionProgram.code.relocs[2]! := by
  have src : thread.src.val = before := was
  refine { code := rfl, addend := rfl, offset := rfl, same := rfl, size := by rw [src]; rfl, data := ?_, place := place .., room := by rw [size]; decide }
  have all : ∀ k < 32, some (Relr.Elf.bytes SectionProgram.code.data k) = (before.map (·.val))[k]? := by decide +kernel
  intro k h
  have lt : k < 32 := by have := h; rw [src] at this; exact this
  have := all k lt
  rw [← src,List.getElem?_map,List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

theorem fresh {s : Slice Std.U8} (same : Steps.Same (16,7) s.val before) : Apply.Fresh s thread 3 := fun k le _ => by
  rw [show thread.src.val = before from was]
  exact same _ (by change 16 ≤ 19-k; omega) (by change 19-k < 16+7; omega)

/-- What Bald writes there, and why the claim accepts it. -/
theorem thread_right (I : Bool) {s : Slice Std.U8} (size : s.val.length = 32) (same : Steps.Same (16,7) s.val before) :
    ∃ t, tls.apply I s thread .GotTpOffset = ok (.Ok false,t) ∧ t.val = Apply.replaced s.val form 19 (-8) ∧ ∀ (c : Case) (y : Option Reloc) (from_ : Option Nat),
      ThreadWritten.Filed c 0x4000b0 t 19 3 7 → c.shared = false → c.owns (c.link.key 0 2) ((c.block.2 : Int)-8) 0 = true →
      ∃ a, c.access 0x4000b0 0 SectionProgram.code SectionProgram.code.relocs[2]! y from_ = some a ∧ a.ok = true ∧ a.change = (16,7) ∧ a.joined = false ∧ a.descriptor = none := by
  obtain ⟨t,run,is,right⟩ := ThreadWritten.initial_right (I := I) (s := s) (i := thread) (base := 0x4000b0) (d := SectionProgram.code) (r := SectionProgram.code.relocs[2]!) (f := form)
    (thread_site size) (thread_local s) rfl (.inl rfl) (by rw [show thread.src.val = before from was]; decide +kernel) (fresh same) (by rw [show thread.src.val = before from was]; decide) (by decide)
  exact ⟨t,run,is,fun c y from_ => right c 0 y from_⟩

def Threaded (I : Bool) (l : List Std.U8) : Prop := Steps.Left (Steps.Ran I thread .GotTpOffset false before (16,7)) before (16,7) l

theorem thread_step (I : Bool) : Steps.Step false false I lookups bald relas before 2#usize 3#usize () () ⟨2,false,(16,7),Threaded I⟩ := by
  have known : Apply.Record bald ⟨19#u64,0x200000016#u64,(-4)#i64⟩ 22#u32 2#u32 19#usize := record (by decide) (by decide)
  refine Steps.thread_step (row 2#usize (by decide)) (plain known (by simp [bald_elf_types.R_X86_64_NONE]) (.inr ⟨rfl,rfl⟩)).goes (.inr (.inr (.inl rfl))) rfl (by decide) (by decide)
    (fun s big size => (Steps.thread_kind I (i := thread) big (by rw [size]; decide)).2.2.1 (.inl rfl)) fun s _ size same => ?_
  obtain ⟨t,run,is,_⟩ := thread_right I size same
  exact ⟨t,run,by rw [is,Steps.replaced_length],fun q out => by
    rw [is]
    exact Steps.replaced_rest (f := form) (off := 19) ⟨by decide,by intro k e; cases e; decide,by decide⟩ out⟩

/-! ## The section -/

def effects (I : Bool) : List Steps.Effect := [⟨0,false,(5,4),Steps.Field call 0 before⟩,⟨1,false,Steps.got_part 42#u32 12#usize,Loaded⟩,⟨2,false,(16,7),Threaded I⟩]

theorem all (I : Bool) : Steps.All false false I lookups bald relas 3#usize before () 3 0#usize 0 () (effects I) :=
  .step (by decide) (call_step I) (.step (by decide) (load_step I) (.step (by decide) (thread_step I) (.done (by decide))))

theorem read {l w : List Std.U8} {a n : Nat} (is : (l.drop a).take n = w) {q : Nat} (low : a ≤ q) (high : q < a+n) : l[q]? = w[q-a]? := by
  rw [← is,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  congr 1; omega

/-- The section in the end. -/
def after : List Std.U8 := SectionProgram.loaded.map Apply.byte

/-- The bytes that the loop leaves. -/
theorem left {I : Bool} {u : Slice Std.U8} (size : u.val.length = 32) (holds : ∀ e ∈ effects I, e.holds u.val) (rest : ∀ q, (∀ e ∈ effects I, Steps.Outside e.part q) → u.val[q]? = before[q]?) :
    u.val = after := by
  have one := holds _ (List.mem_cons_self ..)
  have two := holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have three := holds _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have first : (u.val.drop 5).take 4 = [0xf7#u8,0xff#u8,0xff#u8,0xff#u8] := one.2.1.trans (by decide +kernel)
  have second : (u.val.drop 9).take 7 = [0x48#u8,0xc7#u8,0xc0#u8,0xb0#u8,0#u8,0x40#u8,0#u8] := by
    obtain ⟨t,_,_,same,s,size',fresh,done⟩ := two
    obtain ⟨t',done',bytes⟩ := load_moved size' (part ▸ fresh)
    cases relaxed_same done done'
    rw [← bytes]
    exact (Steps.window same (lo := 9) (k := 7) (by decide) (by decide)).symm
  have third : (u.val.drop 16).take 7 = [0x48#u8,0xc7#u8,0xc0#u8,0xf8#u8,0xff#u8,0xff#u8,0xff#u8] := by
    obtain ⟨t,_,_,same,s,_,size',fresh,run⟩ := three
    obtain ⟨t',run',is,_⟩ := thread_right I size' fresh
    cases ParseRun.same (run.symm.trans run')
    rw [← Steps.window same (lo := 16) (k := 7) (by decide) (by decide),is]
    have long : s.val.length = 32 := size'
    apply List.ext_getElem?
    intro q
    rw [List.getElem?_take]
    split
    · next lt =>
      rw [List.getElem?_drop]
      unfold Apply.replaced form
      dsimp only
      rw [Apply.edited,Apply.edited,Apply.edited_length]
      simp only [long,Apply.little_length,Apply.codes,List.length_map,List.length_cons,List.length_nil]
      by_cases number : 3 ≤ q
      · rw [ite_eq_left (by omega)]; revert q; decide +kernel
      · rw [ite_eq_right (by omega),ite_eq_left (by omega)]; revert q; decide +kernel
    · rw [List.getElem?_eq_none (by simp; omega)]
  apply List.ext_getElem?
  intro q
  by_cases lt : q < 32
  case neg => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [after,SectionProgram.loaded]; omega)]
  by_cases a : 5 ≤ q ∧ q < 9
  · rw [read first a.1 a.2]; revert q; decide +kernel
  by_cases b : 9 ≤ q ∧ q < 16
  · rw [read second b.1 b.2]; revert q; decide +kernel
  by_cases c : 16 ≤ q ∧ q < 23
  · rw [read third c.1 c.2]; revert q; decide +kernel
  rw [rest q (by
    unfold effects
    rw [part]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Steps.Outside]
    omega)]
  revert q; decide +kernel

/-- **Bald's loop leaves the bytes of the file, and the claim accepts the section.** -/
theorem section_right (I : Bool) : ∃ (c : Case) (u : Slice Std.U8), File.open c.bytes (some (0,0)) = .ok c.file ∧
    run false false I lookups bald () section_ relas 0#usize 3#usize = ok (.Ok false,(),u) ∧ u.val = after ∧ c.holds 0 0x4000b0 = true := by
  obtain ⟨f,opened,own,facts⟩ := SectionProgram.opens
  have there_ := SectionProgram.there own facts
  have apart : (effects I).Pairwise fun a b => Steps.Apart a.part b.part := by
    unfold effects
    rw [part]
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,false_implies,implies_true,List.Pairwise.nil,and_true]
    refine ⟨⟨fun q => ?_,fun q => ?_⟩,fun q => ?_⟩ <;> unfold Steps.Outside <;> dsimp only <;> omega
  obtain ⟨u,run,size,holds,rest,right⟩ := (all I).right apart section_ (by unfold Apply.Roomy; rw [was]; simp [before]; scalar_tac) was
  have is := left size holds rest
  have long : u.val.length = 32 := size
  have bytes : ∀ q (h : q < u.val.length), Relr.Elf.bytes (SectionProgram.case f).bytes (176+q) = u.val[q].val := by
    intro q h
    rw [there_.bytes q ((h.trans_eq long).trans_eq (by decide : 32 = SectionProgram.loaded.length))]
    have same : ∀ q (h : q < 32), some (SectionProgram.loaded[q]'h) = (after[q]?).map (·.val) := by decide +kernel
    have := same q (by omega)
    rw [← is,List.getElem?_eq_getElem h] at this
    exact Option.some.inj this
  have near : (SectionProgram.case f).near 0x4000b0 u.val.length = some 176 := by rw [long]; exact there_.placed.near
  have data : ∀ q (h : q < before.length), Relr.Elf.bytes SectionProgram.code.data q = before[q].val := by decide +kernel
  have constant : ∀ k m, 0 < m → k+m ≤ 32 → (SectionProgram.case f).constant (0x4000b0+k) m 5 = true := fun k m some_ fits => FileRows.constant_part there_.constant some_ fits
  have right := right (SectionProgram.case f) 0 0x4000b0 176 none (fun _ => false)
  rw [SectionProgram.data f] at right
  refine ⟨SectionProgram.case f,u,by rw [show (SectionProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,
    right rfl rfl data there_.placed bytes ?_ (fun _ => rfl) ?_ (by rw [there_.writes]; simp)⟩
  · intro n lt mark
    have none_ : ∀ n < 3, (SectionProgram.code.relocs[n]!.code == 20 || [34,45].contains SectionProgram.code.relocs[n]!.code) = false := by decide +kernel
    have := none_ n lt
    unfold SectionMeans.anchors at mark
    simp only [Bool.or_eq_false_iff] at this
    rw [this.1,this.2] at mark
    exact absurd mark (by simp)
  have src : bald.src.val = before := was
  intro e mem
  unfold effects at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have field := holds _ (List.mem_cons_self ..)
    refine Steps.word_right (x := call) (lead := 0) field rfl rfl (by decide) (by decide) rfl rfl rfl rfl (by decide +kernel) data nofun (fun _ => ⟨by decide,?_⟩) near bytes (.inr ?_) _
    · exact SectionProgram.reaches_f f there_.kind
    · have := constant 5 4 (by decide) (by decide)
      unfold Case.constant at this
      simp only [Bool.and_eq_true] at this
      exact this.2
  · have field := holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine Steps.got_right (Sym := 0x4000b0) (.inr (.inr (.inl rfl))) rfl (by decide) (by decide) (fun q _ => by rw [src]) field (fun s size => ?_) ?_ near bytes (by rw [part]; exact constant 9 7 (by decide) (by decide)) _
    · refine { code := rfl, addend := rfl, offset := rfl, same := rfl, small := by decide, room := by rw [size]; decide, place := place .., symbol := by simp [Apply.Is,Apply.input], data := ?_ }
      intro k le far v is
      have old_ : GotWritten.old load k = Got.Forms.back before 12 k := by unfold GotWritten.old; rw [show load.src.val = before from was]; rfl
      rw [show GotWritten.old (Apply.input bald _ 42#u32 1#u32 12#usize _ _) k = GotWritten.old load k from rfl,old_] at is
      have all : ∀ k ≤ 6, Got.Forms.back before 12 k = some (Relr.Elf.bytes SectionProgram.code.data (12-k)) := by decide +kernel
      exact Option.some.inj ((all k le).symm.trans is)
    · have op : GotWritten.old load 2 = some 0x8b := by unfold GotWritten.old; rw [show load.src.val = before from was]; decide +kernel
      exact { still := fun _ => there_.kind, moves := nofun, loads := fun _ => SectionProgram.stands_f f 0 true, calls := fun ff => absurd (op.symm.trans ff) (by decide)
              nop := ⟨rfl,rfl⟩, map := nofun, legacy := nofun, low := fun _ => by decide }
  · have field := holds _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    refine Steps.thread_changed field (by decide) near bytes (constant 16 7 (by decide) (by decide)) rfl (by decide) (fun s t _ size same run code => ?_) _
    obtain ⟨t',run',_,right⟩ := thread_right I size same
    cases ParseRun.same (run.symm.trans run')
    obtain ⟨a,access,ok_,change,joined,plain⟩ := right (SectionProgram.case f) _ _ ⟨code,there_.more⟩ rfl there_.owns
    exact ⟨a,access,ok_,change,joined,.inl plain⟩

#print axioms section_right
end SectionExample
