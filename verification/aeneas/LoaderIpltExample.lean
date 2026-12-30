import LoaderIfunc
import LoaderIpltRows

/-! A file of 160 zeros with room for four relocations from 16 on. The last two are those of two indirect functions. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_relocs
open LinkBytes (bytes)
namespace LoaderIpltExample

-- Which foreign types and functions there are depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

def slice {T : Type} (l : List T) (h : l.length ≤ 256 := by decide) : Slice T := Slice.from l (by scalar_tac)

/-- The bytes of a number. -/
def spelled (v : Std.U64) : List Std.U8 := (core.num.U64.to_le_bytes v).val
def row (r : bald_elf_abi.Rela) : List Std.U8 := spelled r.r_offset ++ spelled r.r_info ++ spelled ⟨r.r_addend.bv⟩
theorem row_long (r : bald_elf_abi.Rela) : (row r).length = 24 := by simp [row,spelled]

open Classical in
/-- `bytes_of` gives the bytes of a relocation, and nothing else is called. -/
noncomputable instance : Calls Unit := by
  constructor
  all_goals first
    | exact fun {T} _ x => if h : T = bald_elf_abi.Rela then ok (.from (row (h ▸ x)) (by rw [row_long]; scalar_tac)) else fail .panic
    | intros; exact fail .panic

theorem casts : LoaderIplt.Casts Unit := by
  intro r
  have value (v : Std.U64) : Stub.unsigned (spelled v) = v.val := LeFields.value64 v
  have long (v : Std.U64) : (spelled v).length = 8 := by simp [spelled]
  have all : (Slice.from (row r) (by rw [row_long]; scalar_tac)).val = spelled r.r_offset ++ (spelled r.r_info ++ spelled ⟨r.r_addend.bv⟩) := by
    rw [Slice.from_val,row,List.append_assoc]
  refine ⟨.from (row r) (by rw [row_long]; scalar_tac),dite_eq_left rfl,by rw [Slice.from_val]; exact row_long r,?_,?_,?_⟩ <;> rw [all,LoaderIplt.word,Stub.field]
  · rw [List.drop_zero,List.take_append_of_le_length (by rw [long]),List.take_of_length_le (by rw [long]),value]
  · rw [List.drop_append_of_le_length (by rw [long]),List.drop_eq_nil_of_le (by rw [long]),List.nil_append,List.take_append_of_le_length (by rw [long]),
      List.take_of_length_le (by rw [long]),value]
  · rw [show 16 = (spelled r.r_offset).length+8 by rw [long],List.drop_length_add_append,List.drop_append_of_le_length (by rw [long]),List.drop_eq_nil_of_le (by rw [long]),List.nil_append,
      List.take_of_length_le (by rw [long]),value]
    show r.r_addend.bv.toNat = (r.r_addend.bv.toInt % 2^64).toNat
    have small : r.r_addend.bv.toNat < 2^64 := r.r_addend.bv.isLt
    have e : r.r_addend.bv.toInt % ((2^64 : Nat) : Int) = r.r_addend.bv.toNat := by
      rw [BitVec.toInt_eq_toNat_bmod]
      exact Int.bmod_emod.trans (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast small))
    exact (congrArg Int.toNat e).symm

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

/-- `.rela.plt`, and the words of the stubs. -/
def plt : bald_layout_merge_types.OutputSection := { (by blank : bald_layout_merge_types.OutputSection) with offset := 16#u64, sh_type := 4#u32 }
def igot_ : bald_layout_merge_types.OutputSection := { (by blank : bald_layout_merge_types.OutputSection) with addr := 0x5000#u64 }
def functions : bald_layout_types.IfuncSections := { (by blank : bald_layout_types.IfuncSections) with igot := 1#u32 }
/-- Two indirect functions, whose resolvers are at 0x1100 and 0x1200. -/
def layout : bald_output_dyn_records.context.RelocationLayout (σ := Unit) :=
  { (by blank : bald_output_dyn_records.context.RelocationLayout (σ := Unit)) with
    arch := .X86_64, outsecs := slice [plt,igot_], iplt_resolvers := slice [0x1100#u64,0x1200#u64], ifunc_sections := some functions }
/-- One function has an entry in the PLT, and one variable a descriptor. -/
def dynamic : bald_output_dyn_records.context.RelocationInfo (σ := Unit) :=
  { (by blank : bald_output_dyn_records.context.RelocationInfo (σ := Unit)) with
    rela_plt_sec := some 0#u32, plt_symbol_count := 1#usize, tlsdesc := some { (by blank : bald_tlsdesc_types.Layout) with count := 1#u64 } }
def out : bald_parallel_write.image.ImageMut := ⟨{ (by blank : bald_parallel_write.SharedMut Std.U8) with ptr := slice (List.replicate 160 0#u8) (by simp) }⟩

/-- The third and the fourth relocation are for the words at 0x5000 and 0x5008. -/
theorem chosen : ∃ out', write_iplt out layout dynamic = ok (.Ok (),out') ∧ FileRows.row (bytes out'.bytes.ptr.val) 64 = some ⟨0x5000,37,0,0x1100⟩ ∧
    FileRows.row (bytes out'.bytes.ptr.val) 88 = some ⟨0x5008,37,0,0x1200⟩ := by
  have resolvers : layout.iplt_resolvers.val = [0x1100#u64,0x1200#u64] := Slice.from_val _ _
  have sections : layout.outsecs.val = [plt,igot_] := Slice.from_val _ _
  have long : out.bytes.ptr.val.length = 160 := by rw [show out.bytes.ptr.val = List.replicate 160 0#u8 from Slice.from_val _ _]; rfl
  have start : LoaderIplt.before dynamic = 2 := rfl
  obtain ⟨out',run,rows⟩ := LoaderIplt.written (layout := layout) (dynamic := dynamic) (out := out) (p := 0#u32) (f := functions) (rela := plt) (igot_ := igot_) casts rfl rfl rfl rfl rfl
    (by rw [sections]; rfl) (by decide) (by rw [sections]; rfl) (by rw [start,resolvers,long]; decide) (by rw [resolvers]; decide)
  have room : plt.offset.val+24*LoaderIplt.before dynamic+24*layout.iplt_resolvers.val.length ≤ out.bytes.ptr.val.length := by rw [start,resolvers,long]; decide
  have one := LoaderIplt.listed rows room (k := 0) (r := 0x1100#u64) (by rw [resolvers]; rfl)
  have two := LoaderIplt.listed rows room (k := 1) (r := 0x1200#u64) (by rw [resolvers]; rfl)
  rw [start] at one two
  exact ⟨out',run,one,two⟩

/-- With the relocations in `.rela.dyn`, this function changes nothing. -/
theorem other : ∃ out', write_iplt out { layout with ifunc_sections := some { functions with in_rela_dyn := true } } dynamic = ok (.Ok (),out') ∧ out'.bytes.ptr = out.bytes.ptr :=
  LoaderIplt.kept (.inr (.inr (.inr ⟨_,rfl,.inl rfl⟩)))

def files : Slice (bald_input_types.ObjectFile (σ := Unit)) := slice []

/-- `.rela.dyn` gets them from the place 40 on, and the next relocation can start at 88. -/
theorem moved : ∃ out' next, write_ifunc_records out files { layout with ifunc_sections := some { functions with in_rela_dyn := true } } (slice []) 40#usize = ok (.Ok (),out',next) ∧ next.val = 88 ∧
    FileRows.row (bytes out'.bytes.ptr.val) 40 = some ⟨0x5000,37,0,0x1100⟩ ∧ FileRows.row (bytes out'.bytes.ptr.val) 64 = some ⟨0x5008,37,0,0x1200⟩ := by
  have resolvers : layout.iplt_resolvers.val = [0x1100#u64,0x1200#u64] := Slice.from_val _ _
  have sections : layout.outsecs.val = [plt,igot_] := Slice.from_val _ _
  have long : out.bytes.ptr.val.length = 160 := by rw [show out.bytes.ptr.val = List.replicate 160 0#u8 from Slice.from_val _ _]; rfl
  have room : (40#usize : Std.Usize).val+24*layout.iplt_resolvers.val.length ≤ out.bytes.ptr.val.length := by rw [resolvers,long]; decide
  obtain ⟨out',next,run,end_,rows⟩ := LoaderIfunc.written_dyn (layout := { layout with ifunc_sections := some { functions with in_rela_dyn := true } }) (out := out) (files := files) (imports := slice [])
    (igot_ := igot_) casts rfl rfl rfl (by show layout.outsecs.val[1]? = _; rw [sections]; rfl) 40#usize room (by show _+8*layout.iplt_resolvers.val.length ≤ _; rw [resolvers]; decide)
  have end_ : next.val = 40+24*layout.iplt_resolvers.val.length := end_
  exact ⟨out',next,run,by rw [end_,resolvers]; rfl,LoaderIplt.listed rows room (k := 0) (r := 0x1100#u64) (by show layout.iplt_resolvers.val[0]? = _; rw [resolvers]; rfl),
    LoaderIplt.listed rows room (k := 1) (r := 0x1200#u64) (by show layout.iplt_resolvers.val[1]? = _; rw [resolvers]; rfl)⟩

/-- `write_iplt` has written them already. -/
theorem stays : ∃ out', write_ifunc_records out files layout (slice []) 40#usize = ok (.Ok (),out',40#usize) ∧ out'.bytes.ptr = out.bytes.ptr :=
  LoaderIfunc.kept_dyn rfl _ (.inr (.inr ⟨_,rfl,rfl⟩))

#print axioms moved
#print axioms stays
#print axioms chosen
#print axioms other
end LoaderIpltExample
