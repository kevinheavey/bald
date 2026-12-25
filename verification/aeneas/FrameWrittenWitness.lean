import FrameParse
import FrameWrittenRun

/-! The hypotheses of `FrameWrittenRun` can hold together: here is a link for which `write_run` writes a header and a frame description. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open FrameFields (Stored)
namespace FrameWrittenWitness

/-- The crates that `bald-output-eh-record` calls. What no hypothesis is about fails. -/
inductive Modeled

instance : Foreign Modeled := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

/-- The inverse of `FrameFields.up` for the kinds of x86-64. -/
def down : bald_output_eh_record.bald_output_eh_reloc.EhReloc → _root_.bald_output_eh_reloc.EhReloc
  | .Abs64 => .Abs64
  | .Pc64 => .Pc64
  | .Unsigned32 => .Unsigned32
  | .Abs32S => .Abs32S
  | .Abs16 => .Abs16
  | _ => .Pc32

/-- The relocation of the section: at 32, `R_X86_64_PC32` against the symbol 1. -/
def row : bald_elf_abi.Rela := ⟨32#u64,0x100000002#u64,0#i64⟩

def rows : Slice bald_elf_abi.Rela := .from [row] (by scalar_tac)

instance : Calls Modeled where
  function0 _ x := ok x
  function1 := by intros; exact fail .panic
  function2 := by intros; exact fail .panic
  function3 := by intros; exact fail .panic
  function4 := by intros; exact fail .panic
  function5 := _root_.bald_eh_frame_pc_begin.decode_pc_begin_in
  function6 := by intros; exact fail .panic
  function7 _ _ _ := ok ()
  function8 := fail .panic
  function9 := fail .panic
  function10 := fail .panic
  function11 := fail .panic
  function12 := by intros; exact fail .panic
  function13 := by intros; exact fail .panic
  function14 := by intros; exact fail .panic
  function15 clear r i records w first last base out := do
    let (q,w',out') ← _root_.bald_eh_frame_runs.fill clear ⟨r.count,r.span⟩ ⟨i.render,i.clear⟩ records w first last base out
    ok (FrameRender.fault q,w',out')
  function16 i c rows start stop := do
    let (p,c') ← _root_.bald_eh_frame_runs.relocs.Cursor.take (FrameRender.table i) ⟨c.next,c.end⟩ rows start stop
    ok (p,⟨c'.next,c'.end⟩)
  function17 be i w first last input encoding out := _root_.bald_eh_frame_runs.stores.relocate be (FrameRender.rows i) w first last input encoding out
  function18 be out back := _root_.bald_eh_frame_runs.stores.link be out back
  function19 := by intros; exact fail .panic
  function20 := by intros; exact fail .panic
  function21 := by intros; exact fail .panic
  function22 := by intros; exact fail .panic
  function23 := by intros; exact fail .panic
  function24 := by intros; exact fail .panic
  function25 := by intros; exact fail .panic
  function26 := by intros; exact fail .panic
  function27 obj _ := ok (.Ok obj.data)
  function28 _ _ := ok (.Ok (.Full rows))
  function29 _ := ok true
  function30 := by intros; exact fail .panic
  function31 k at_ s a p z := do
    let r ← (down k).store at_ s a p z
    ok (r.map FrameRender.got)
  function32 := _root_.bald_output_eh_reloc.position
  function33 := _root_.bald_output_eh_reloc.cie_pointer
  function34 := by intros; exact fail .panic
  function35 := fail .panic
  function36 _ _ _ := ok false
  function37 _ _ _ value addend := ok (.Ok (value,addend))
  function38 := by intros; exact fail .panic
  function39 := by intros; exact fail .panic
  function40 := by intros; exact fail .panic
  function41 := by intros; exact fail .panic

theorem linked : Stored Modeled where
  relocate _ _ _ _ _ _ _ _ := rfl
  link _ _ _ := rfl
  take _ _ _ _ _ := rfl
  position _ _ _ _ := rfl
  store _ _ _ _ := rfl
  cie_pointer _ _ := rfl
  decode _ _ _ _ _ := rfl
  fill _ _ _ _ _ _ _ _ _ := rfl
  arc _ _ := rfl
  far _ _ _ := ⟨_,rfl⟩
  stored t k h := by
    unfold FrameFields.kinds at h
    split at h <;> cases h <;> exact fun _ _ _ _ => rfl

/-- The section that a compiler writes for one function: a header with `zR` and one frame description. -/
def data : Slice Std.U8 := .from
  [0x14#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0x7a#u8,0x52#u8,0#u8,1#u8,0x78#u8,0x10#u8,1#u8,0x1b#u8,0x0c#u8,7#u8,8#u8,0x90#u8,1#u8,0#u8,0#u8,
   0x14#u8,0#u8,0#u8,0#u8,0x1c#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0x10#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)

/-- The file: its section 1 has the code, with the section symbol 1, and its section 2 is `.eh_frame`. -/
def object : bald_input_types.ObjectFile :=
  let head : bald_elf_abi.Shdr := ⟨0#u32,1#u32,6#u64,0#u64,64#u64,48#u64,0#u32,0#u32,8#u64,0#u64⟩
  let words : Slice Std.U32 := .from [] (by simp)
  { «name» := toStr "a.o", cache_record := none, data := data, e_machine := 62#u16, elf32 := false, big_endian := false, e_flags := 0#u32, origin := (),
    name_flags := (), section_features := (), common_storage := none, has_deplibs := false, attributes_section := none,
    sections := .from [head,head,head] (by scalar_tac), shstrtab := .from [] (by simp),
    symbols := .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨0#u32,3#u8,0#u8,1#u16,0#u64,0#u64⟩] (by scalar_tac), strtab := .from [] (by simp), shndx_ext := words,
    first_global := 2#usize, relas := (), lazy_relas := .from [] (by simp), storage := (), alloc_rela_count := 1#usize, comdat_groups := .from [] (by simp),
    comdat_order := .from [] (by simp), comdat_offsets := Array.repeat 17#usize 0#u32, comdat_bytes := words, gsym_meta := .from [] (by simp),
    sec_name_lens := .from [] (by simp), sec_class := .from [] (by simp), copied_bytes := 0#u64, section_sizes := (), merge_bytes := 0#u64,
    versioned_globals := false, symbol_features := (), has_merge_symbol := false, may_have_link_order := false, unknown_alloc_type := false,
    nonalloc_relocations := false, link_order_sections := words, version_codes := words, place_hints := words, decompressed := none }

/-- No symbol is global. -/
def names : bald_resolve_types.Resolution :=
  { lld_symbol_ranks := .new _, lazy_definitions := .new _, lazy_default_versions := .new _, name_hash_keys := (), globals := .new _, values := (),
    file_globals := .new _, shards := ⟨.new _,none⟩, start_stop_defined := .new _, start_stop_renamed := .new _, linker_aliases := .new _, defsym_aliases := .new _,
    has_common := false, mixed_tls := false, undefined := .new _, undefined_tail := 0#usize, positional_history := .new _, strong_dynamic_references := .new _,
    absolute_assigned := .new _, fixed_assigned := .new _, moving_absolute_assigned := .new _, script_symbols := .new _, dso_name_globals := .new _,
    rejected_symbols := (), active_script_provides := .Resolved, script_locals := ⟨[]⟩, inherited_version_nodes := none, original_script_defs := ⟨[]⟩,
    discarded_dynamic_sizes := ⟨[]⟩, excluded_visibility := none, gc_parents := none, gc_dead_globals := .new _, undefined_assigned := .new _,
    script_sections := none, cross_ref_sections := none, debug_unwraps := .new _ }

def files : Slice bald_input_types.ObjectFile := .from [object] (by scalar_tac)

def at_ : bald_input_types.InputSectionId := ⟨0#u32,2#u32⟩

def cie : bald_layout_script_types.Frag := ⟨at_,0#u32,24#u32,0#u64,.Cie 0#u32⟩
def fde : bald_layout_script_types.Frag := ⟨at_,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩
def frags : Slice bald_layout_script_types.Frag := .from [cie,fde] (by scalar_tac)

/-- `.eh_frame` at 0x2000. -/
def output : bald_layout_merge_types.OutputSection :=
  { «name» := .from [] (by simp), flags := 2#u64, sh_type := 1#u32, script_command := none, align := 8#u64, size := 48#u64, entsize := 0#u64, addr := 0x2000#u64, lma := (),
    offset := (), rank := 0#u16, mbind_node := 0#u16, inputs := (), script_name_primary := false, backend_metadata := (), script_input_policy := () }

def frames : bald_layout_script_types.EhFrames :=
  ⟨0#u32,3#u8,(.from [cie,fde] (by scalar_tac) : alloc.vec.Vec _),48#u64,1#usize,0#u64,.new _,false,.All,none,none,.Gnu,false,false⟩

/-- The code is at 0x1000. -/
def layout : EhLayout :=
  { arch := .X86_64, lld := false, outsecs := .from [output] (by scalar_tac), sections := some ⟨0#u32,some 0#u32⟩, eh := frames, deletions := (),
    values := .from [.from [0#u64,0x1000#u64] (by scalar_tac)] (by scalar_tac), symbol_flags := .from [.from [0#u8,0#u8] (by scalar_tac)] (by scalar_tac),
    placements := .from [] (by simp), merge := .from [] (by simp), global_flags := .from [] (by simp), resolution := names, got := (), got_addr := 0#u64, pic := false }

def context : FragContext := ⟨files,layout,output,false⟩

def input : InputFrames := ⟨at_,object,data,.Borrowed (.Full rows),.from [0#u64,0x1000#u64] (by scalar_tac),.from [0#u8,0#u8] (by scalar_tac)⟩

theorem numbers : row.r_info.val/2^32 = 1 ∧ row.r_info.val%2^32 = 2 ∧ row.r_offset.val = 32 := ⟨by decide,by decide,rfl⟩

theorem opens : FrameWriter.Opened (σ := Modeled) context input := by
  refine ⟨?_,?_⟩
  · have file : Slice.index_usize files (UScalar.cast .Usize 0#u32) = ok object := by simp [files,Slice.index_usize]
    have values : Slice.index_usize layout.values (UScalar.cast .Usize 0#u32) = ok input.values := by simp [layout,input,Slice.index_usize]
    have flags : Slice.index_usize layout.symbol_flags (UScalar.cast .Usize 0#u32) = ok input.symbol_flags := by simp [layout,input,Slice.index_usize]
    have relas : bald_input_types.ObjectFile.relas_for (σ := Modeled) object (UScalar.cast .Usize 2#u32) = ok (.Ok (.Full rows)) := rfl
    have bytes : bald_input_types.ObjectFile.section_bytes (σ := Modeled) object (UScalar.cast .Usize 2#u32) = ok (.Ok data) := rfl
    have none_ : ∃ r, core.slice.Slice.binary_search bald_input_types.InputSectionId.Insts.CoreCmpOrd (alloc.vec.Vec.deref layout.eh.unsorted) at_ = ok (.Err r) := by
      have empty : (alloc.vec.Vec.deref layout.eh.unsorted).val = [] := rfl
      unfold core.slice.Slice.binary_search core.slice.Slice.binary_search_by core.slice.Slice.binary_search_by.search
      simp [empty]
    obtain ⟨r,none_⟩ := none_
    unfold FragContext.open
    simp only [context,input,bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,bald_input_types.InputSectionId.impl.section,
      bald_input_types.SectionId.index,bind_ok,at_] at *
    simp only [file,values,flags,none_,bind_ok,core.result.Result.is_ok,Bool.false_eq_true,ite_false,relas,bytes,core.result.Result.Insts.CoreOpsTry.branch]
  · have one : FrameWriter.offsets (σ := Modeled) input = [32#u64] := by
      simp [FrameWriter.offsets,FrameWriter.relas,input,FrameTake.held,rows,row]
    rw [one]; exact List.pairwise_singleton _ _

theorem static : FrameWriter.Static (σ := Modeled) context := ⟨rfl,rfl,rfl⟩

def raw0 : Slice Std.U8 := .from (data.val.take 24) (by simp [data]; scalar_tac)
def raw1 : Slice Std.U8 := .from (data.val.drop 24) (by simp [data]; scalar_tac)

theorem here0 : FrameWriter.Here (σ := Modeled) false context cie input raw0 0x2000#u64 :=
  ⟨rfl,rfl,opens,by decide,by decide,by rfl,by rfl,by rfl⟩

theorem here1 : FrameWriter.Here (σ := Modeled) false context fde input raw1 0x2018#u64 :=
  ⟨rfl,rfl,opens,by decide,by decide,by rfl,by rfl,by rfl⟩

/-- The relocation stores the distance to the code. -/
def what : FrameFields.Plan := fun i => if i = 0 then some (.Pc32,8#usize,0x1000#u64,0#i64) else none

theorem rows_ {frag : bald_layout_script_types.Frag} {i : Nat} {y : bald_elf_abi.Rela} (h : FrameWritten.Row (σ := Modeled) input frag i y) :
    i = 0 ∧ y = row ∧ frag.in_off.val ≤ 32 ∧ 32 < frag.in_off.val+frag.len.val := by
  obtain ⟨a,b,c⟩ := h
  have held : FrameTake.held (FrameWriter.relas (σ := Modeled) input) = [row] := by simp [FrameWriter.relas,input,FrameTake.held,rows]
  rw [held] at a
  match i with
  | 0 => cases Option.some.inj a; exact ⟨rfl,rfl,b,c⟩
  | n+1 => simp at a

theorem none0 {i : Nat} {y : bald_elf_abi.Rela} : ¬FrameWritten.Row (σ := Modeled) input cie i y := fun h => by
  obtain ⟨_,_,_,b⟩ := rows_ h
  exact absurd b (by decide)

theorem shows0 : FrameWrittenRun.Shows (σ := Modeled) context frags true 0 24 (FrameWritten.Wrote input cie 0x2000#u64 what (fun _ => False) raw0.val) [] :=
  FrameWrittenRun.cie_shows linked static rfl here0 rfl (by decide) (fun _ _ _ h => absurd h none0) fun _ _ _ _ _ h => absurd h none0

theorem sym_exact (r : bald_elf_abi.Rela) : ∃ s, bald_elf_abi.Rela.sym r = ok s ∧ s.val = r.r_info.val/2^32 := by
  have wide : r.r_info.val < 2^64 := r.r_info.hBounds
  have high : (⟨r.r_info.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64).val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨run,is⟩ := FrameParse.thin64 (v := ⟨r.r_info.bv >>> (32#i32 : Std.I32).toNat⟩) (by rw [high]; omega)
  refine ⟨_,?_,is.trans high⟩
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro
    (Straight.shr r.r_info _ (show 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < UScalarTy.U64.numBits by decide))
    (Straight.shrU64 r.r_info _ (show 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < 64 by decide))) @pure_
  simp only [bald_elf_abi.Rela.sym,both,bind_ok,run,core.result.Result.expect]

theorem kind_exact (r : bald_elf_abi.Rela) : ∃ k, bald_elf_abi.Rela.rtype r = ok k ∧ k.val = r.r_info.val%2^32 := by
  have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
    change r.r_info.val &&& (2^32-1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  obtain ⟨run,is⟩ := FrameParse.thin64 (v := r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX) (by rw [low]; omega)
  refine ⟨_,?_,is.trans low⟩
  simp only [bald_elf_abi.Rela.rtype,lift,bind_ok,run,core.result.Result.expect]

theorem planned1 (record : Std.Usize) : FrameWritten.Planned (σ := Modeled) context record fde input raw1 0x2018#u64 what := by
  intro i y h
  obtain ⟨rfl,rfl,_⟩ := rows_ h
  obtain ⟨n1,n2,_⟩ := numbers
  obtain ⟨n,named,is⟩ := sym_exact row
  obtain rfl : n = 1#u32 := UScalar.eq_of_val_eq (is.trans n1)
  obtain ⟨k,kind,is⟩ := kind_exact row
  obtain rfl : k = 2#u32 := UScalar.eq_of_val_eq (is.trans n2)
  refine ⟨⟨2#u32,kind,rfl⟩,fun _ => .inl rfl,⟨rfl,by simp [FrameFields.width,FrameWriter.fields,raw1,data]⟩,⟨1#u32,0x1000#u64,0#u8,0#u32,named,rfl,rfl,rfl,?_,fun _ => rfl,rfl⟩⟩
  simp [bald_input_types.SymbolValue.get,lift]

theorem shows1 : FrameWrittenRun.Shows (σ := Modeled) context frags true 1 24 (FrameWritten.Described input fde 0x2018#u64 what 28#u32 raw1.val) [(0x1000#u64,0x2018#u64)] := by
  have just (i : Nat) (y : bald_elf_abi.Rela) (h : FrameWritten.Row (σ := Modeled) input fde i y) (k : _root_.bald_output_eh_reloc.EhReloc) (a : Std.Usize) (b : Std.U64) (d : Std.I64)
      (is : what i = some (k,a,b,d)) : k = .Pc32 ∧ a = 8#usize := by
    obtain ⟨rfl,_⟩ := rows_ h
    cases is; exact ⟨rfl,rfl⟩
  have code : FrameWritten.Row (σ := Modeled) input fde 0 row := ⟨rfl,by decide,by decide⟩
  have length : raw1.val.length = 24 := by simp [raw1,data]
  have reads := FrameWritten.reads_code (σ := Modeled) (back := 28#u32) (raw := raw1.val) (place := 0x2018#u64) code (what := what) rfl (by decide) (by rw [length]; decide)
    (fun i y h k a b d is => by obtain ⟨rfl,rfl⟩ := just i y h k a b d is; exact .inl (by simp [FrameFields.width])) (start := 0x1000#u64) (by decide)
  have size : Stub.unsigned ((raw1.val.drop 12).take 4) = 16 := by decide +kernel
  rw [size] at reads
  obtain ⟨back,points,is⟩ := FrameField.points_back 0x2018#u64 0x2000#u64 0x2000#u64 24 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain rfl : back = 28#u32 := UScalar.eq_of_val_eq is
  have shows_ := FrameWrittenRun.fde_shows linked static (collect := true) (i := 1) (frags := frags) rfl here1 rfl (g := cie) rfl planned1
    (fun i j x y lt h h' => by have := (rows_ h).1; have := (rows_ h').1; omega)
    (fun i y h k a b d is => by obtain ⟨_,rfl⟩ := just i y h k a b d is; simp) (cieAddr := 0x2000#u64) (by decide) points (by decide) (n := 4) (by rfl) (by decide) reads
  exact shows_

/-- **All hypotheses of `written` hold for this link.** So if the writer returns no error, both records are in the output, and the table gets one row. -/
theorem witness (clear : Bool) (out : Slice Std.U8) (size : out.val.length = 48) :
    ∃ r out', write_run (σ := Modeled) false clear false context frags 0#usize 0#usize out = ok (r,out') ∧ out'.val.length = 48 ∧
      ∀ w, r = .Ok w → w.fdes.val = [(0x1000#u64,0x2018#u64)] ∧
        FrameWritten.Wrote (σ := Modeled) input cie 0x2000#u64 what (fun _ => False) raw0.val (out'.val.take 24) ∧
        FrameWritten.Described (σ := Modeled) input fde 0x2018#u64 what 28#u32 raw1.val ((out'.val.drop 24).take 24) := by
  let S (i : Nat) : List Std.U8 → Prop := if i = 0 then FrameWritten.Wrote (σ := Modeled) input cie 0x2000#u64 what (fun _ => False) raw0.val
    else FrameWritten.Described (σ := Modeled) input fde 0x2018#u64 what 28#u32 raw1.val
  let new (i : Nat) : List (Std.U64 × Std.U64) := if i = 0 then [] else [(0x1000#u64,0x2018#u64)]
  have two {P : Nat → bald_layout_script_types.Frag → Prop} (a : P 0 cie) (b : P 1 fde) : ∀ (i : Nat) f, frags.val[i]? = some f → P i f := by
    intro i f h
    match i with
    | 0 => cases h; exact a
    | 1 => cases h; exact b
    | n+2 => simp [frags] at h
  obtain ⟨r,out',run,len,_,done_⟩ := FrameWrittenRun.written linked.toLinked context rfl frags clear S new (wrong := fun _ => True) (two shows0 shows1) (size := 48) (by decide) 0#usize out
    (two (by simp) (by simp)) (by rw [size]; scalar_tac) (two (by rw [size]; decide) (by rw [size]; decide))
  refine ⟨r,out',run,len.trans size,fun w yes => ?_⟩
  obtain ⟨a,b,_⟩ := done_ w yes
  exact ⟨a,b 0 cie rfl,b 1 fde rfl⟩

#print axioms witness
end FrameWrittenWitness
