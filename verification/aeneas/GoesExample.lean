import SectionExample

/-! The assumptions about symbols without an address of their own hold together, in a program with a loader: `call puts` goes to the entry of the PLT at 0x1030, and a word gets the address
of `puts` from the loader, so Bald leaves it zero. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace GoesExample
open SystemLink FieldsExample

/-- Foreign values without content, except for the entry of the PLT. No section lost bytes. -/
inductive Bare
-- Lean takes the first instance that it finds, for any model.
local instance (priority := high) : Foreign Bare := by constructor <;> exact Unit
local instance (priority := high) : ForeignCalls Bare := by
  constructor
  foreign_fn bald_layout_placement.Deletions.is_empty => fun _ => ok true
  foreign_fn bald_output_apply_routing.weak_call_plt => fun _ _ _ _ _ t => ok (if t = 4#u32 then some 0x1030#i64 else none)
  foreign_fn bald_output_apply_routing.forced_import_field => fun _ _ _ _ _ _ => ok false
  all_goals intros; exact fail .panic

/-- `call puts@PLT` at 0x1000, and at 0x1008 a word for the address. -/
def before : List Std.U8 := [0xe8#u8,0#u8,0#u8,0#u8,0#u8,0x90#u8,0x90#u8,0x90#u8, 0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
noncomputable def object : bald_input_types.ObjectFile := {(by fill : bald_input_types.ObjectFile) with first_global := 1#usize, elf32 := false}
noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Bare) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Bare)) with
  arch := .X86_64, shared := false, pie := false, lld := false, unapplied := none}

/-- `puts` is symbol 1, and has no value. -/
noncomputable def bald : Section (σ := Bare) := {(by fill : Section (σ := Bare)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x1000#u64}
  obj := object, layout := layout, src := .from before (by simp [before]; scalar_tac), base := 0#usize, values := .from [0#u64,0#u64] (by scalar_tac), symbol_flags := .from [0#u8,0#u8] (by scalar_tac)
  shared_dyn := none, branch_routes := none, weak_calls := true, unallocated := false, tls_offsets := false, debug := none, deletions := none, jump_flip := none, direct_words := false}

def rows : List bald_elf_abi.Rela := [⟨1#u64,0x100000004#u64,(-4)#i64⟩,⟨8#u64,0x100000001#u64,0#i64⟩]
def relas : bald_reloc_records.Relocations := .Full (.from rows (by simp [rows]; scalar_tac))

theorem imported {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize} (known : Apply.Record bald r t 1#u32 k) (kind : t ≠ bald_elf_types.R_X86_64_NONE) :
    Apply.Imported false SectionExample.lookups () bald r t 1#u32 k (if t = 4#u32 then 0x1030#i64 else 0#i64) r.r_addend := by
  have one : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := SectionExample.number_one
  have values : bald.values.val = [0#u64,0#u64] := Slice.from_val _ _
  have flags : bald.symbol_flags.val = [0#u8,0#u8] := Slice.from_val _ _
  have a : Slice.index_usize bald.values 1#usize = ok 0#u64 := by simp [Slice.index_usize,values]
  have b : Slice.index_usize bald.symbol_flags 1#usize = ok 0#u8 := by simp [Slice.index_usize,flags]
  have none_ : ∀ m : Std.U8, (0#u8 &&& m != 0#u8) = false := fun m => by simp
  exact { known with
    kind := kind, count := by rw [values]; decide, live := .inl rfl, own := rfl
    value := by simp only [bald_output_apply_merge.symbol_value,bald_input_types.SymbolId.index,one,a,b,none_,lift,uncurry,bald_input_types.SymbolValue.get,bind_ok,bind_tc_ok,ite_false,Bool.false_eq_true]
    flag := ⟨0#u8,by rw [flags]; rfl,by simp⟩, forced := rfl
    tls := by simp only [row.Section.tls_offset,show bald.tls_offsets = false from rfl,ite_false,Bool.false_eq_true]
    calls := by
      have late : ¬(1#usize : Std.Usize) < bald.obj.first_global := by simp [bald,object]
      rw [show bald.weak_calls = true from rfl,ite_eq_left rfl]
      simp only [row.Section.weak_call,bald_input_types.SymbolId.index,one,late,ite_false,bind_ok,bind_tc_ok]
      rw [show bald_output_apply_routing.weak_call_plt bald.obj bald.resolution bald.layout bald.job 1#u32 t = ok (if t = 4#u32 then some 0x1030#i64 else none) from rfl,bind_ok]
      split <;> rfl
    addend := by simp only [row.Section.moved_addend,show bald_layout_placement.Deletions.is_empty bald.layout.deletions = ok true from rfl,bind_ok,bind_tc_ok,ite_true,ite_self]
    unedited := .inr ⟨.inl rfl,.inl rfl⟩ }

theorem row_at (i : Std.Usize) (h : i.val < 2) : bald_reloc_records.Relocations.at relas i = ok (rows[i.val]'h) := by
  have there : (Slice.from rows (by simp [rows]; scalar_tac)).val = rows := Slice.from_val _ _
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) (.from rows (by simp [rows]; scalar_tac)) i = ok (some (rows[i.val]'h)) := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get,there,rows,h]
  simp only [bald_reloc_records.Relocations.at,relas,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,bind_ok,bind_tc_ok]
  rfl

def there : SystemLink.Meaning := ⟨0x1030,0x1030,0,fun _ => 0,0,0,0,0⟩
def call : Apply.Known := ⟨⟨1#u64,0x100000004#u64,(-4)#i64⟩,4#u32,1#u32,1#usize,0x1030#i64,(-4)#i64,there,0x1001,.whole .branch 4 .signed⟩

theorem same : bald.values.val.length = bald.symbol_flags.val.length := by simp [bald,Slice.from_val]

theorem call_step (I : Bool) : Steps.Step false false I SectionExample.lookups bald relas before 0#usize 1#usize () () ⟨0,false,(1,4),Steps.Field call 0 before⟩ := by
  have first : Apply.Record bald call.rela call.type call.symbol call.offset := SectionExample.record_of rfl (by decide) (by decide)
  have symbol : Apply.At (0x1030#i64 : Std.I64) there.symbol := by simp [Apply.At,Apply.Is,there]
  exact Steps.goes_step (x := call) 0 (row_at 0#usize (by decide)) same rfl ((imported first (by simp [call,bald_elf_types.R_X86_64_NONE])).taken (by simp [call,bald_elf_types.R_X86_64_64,bald_elf_types.R_X86_64_32]))
    (fun s _ _ => Apply.fixed_finds s _ there ⟨rfl,rfl,rfl,rfl,rfl,rfl,by change ¬(0x1030#i64 : Std.I64) = 0#i64; decide,Apply.named_symbol ..⟩ symbol rfl (by simp [Apply.At,Apply.Is,Apply.input,bald,layout,there]) (by decide))
    (SectionExample.place_of rfl ..) (by decide +kernel) rfl (by decide) (by decide)

theorem word_step (I : Bool) : Steps.Step false false I SectionExample.lookups bald relas before 1#usize 2#usize () () ⟨1,false,(8,8),fun _ => True⟩ := by
  have second : Apply.Record bald ⟨8#u64,0x100000001#u64,0#i64⟩ bald_elf_types.R_X86_64_64 1#u32 8#usize := SectionExample.record_of rfl (by decide +kernel) (by decide)
  exact Steps.pointer_step (row_at 1#usize (by decide)) same ((imported second (by simp [bald_elf_types.R_X86_64_64,bald_elf_types.R_X86_64_NONE])).taken (fun _ => by simp [bald_elf_types.R_X86_64_64])) ⟨false,by
    simp only [bald_output_apply_types.RelocationLayout.applied_symbolic_word,show bald.layout.unapplied = none from rfl,core.option.Option.is_some_and,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]⟩ rfl (by decide)

/-- **The loop takes both records**: the call gets the distance to the entry of the PLT, and the word any number. -/
theorem both_taken (I : Bool) : Steps.All false false I SectionExample.lookups bald relas 2#usize before () 2 0#usize 0 ()
    [⟨0,false,(1,4),Steps.Field call 0 before⟩,⟨1,false,(8,8),fun _ => True⟩] ∧ Steps.word call = [0x2b#u8,0#u8,0#u8,0#u8] :=
  ⟨.step (by decide) (call_step I) (.step (by decide) (word_step I) (.done (by decide))),by decide +kernel⟩

#print axioms both_taken
end GoesExample
