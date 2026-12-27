import DriverStaticRowsAdapter

/-! Exercise two nonempty output rows, then perturb the ordered indices,
version counts and PLT numbering independently. -/
namespace DriverStaticRows.Controls
open Aeneas Aeneas.Std Result bald_output_section_headers
open bald_output_section_links (SectionNumbering)

private def text : SectionNames.Section :=
  { «name» := .from [46#u8,116#u8,101#u8,120#u8,116#u8] (by scalar_tac),
    flags := 6#u64, sh_type := 1#u32, script_command := none, align := 16#u64,
    size := 8#u64, entsize := 0#u64, addr := 0x401000#u64, lma := 0x401000#u64,
    offset := 4096#u64, rank := 0#u16, mbind_node := 0#u16, inputs := 0#u8,
    script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

private def data : SectionNames.Section :=
  { text with
    «name» := .from [46#u8,100#u8,97#u8,116#u8,97#u8] (by scalar_tac),
    flags := 3#u64, addr := 0x402000#u64, lma := 0x402000#u64, offset := 8192#u64 }

def pair : TailLayout :=
  { arch := .X86_64, lld := false, dynamic_tables := none, plt_relocations := none,
    outsecs := .from [text,data] (by scalar_tac), order := .from [0#u32,1#u32] (by scalar_tac),
    emit_relocs := Slice.new _, link_order_targets := Slice.new _,
    verneed_count := 0#usize, verdef_count := 0#usize }

theorem inhabited : pair.order.val.length = 2 ∧ Static pair ∧ Ordered pair ∧
    SectionRows.Returns Bound pair := by
  have st : Static pair := ⟨rfl,rfl,by decide,by decide⟩
  have ord : Ordered pair := by
    constructor
    · intro i hi
      change i ∈ [0#u32,1#u32] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl <;> decide
    · decide
  exact ⟨rfl,st,ord,returns st ord rfl⟩

private def inspect (l : TailLayout) : Option (Nat × Nat × Nat) :=
  match (Raw.dynamic_links l ⟨Slice.len l.order,3#u32,4#u32⟩).match with
  | .ok (.Ok d) => some (d.dynsym.val,d.verneed_count.val,d.verdef_count.val)
  | _ => none

#guard inspect pair == some (0,0,0)
#guard inspect {pair with verdef_count := 4294967295#usize} == some (0,0,4294967295)
#guard (inspect {pair with verdef_count := ⟨BitVec.ofNat _ 4294967296⟩}).isNone
#guard (inspect {pair with verneed_count := ⟨BitVec.ofNat _ 4294967296⟩}).isNone
#guard (inspect {pair with order := .from [0#u32,2#u32] (by scalar_tac)}).isNone

-- Name fallback uses the position plus one, not the output ID.
private def symbols := {data with
  «name» := Slice.from [46#u8,100#u8,121#u8,110#u8,115#u8,121#u8,109#u8] (by scalar_tac)}
#guard inspect {pair with outsecs := .from [text,symbols] (by scalar_tac)} == some (2,0,0)
#guard inspect {pair with
  outsecs := .from [text,symbols] (by scalar_tac),
  order := .from [1#u32,0#u32] (by scalar_tac)} == some (1,0,0)

/-- A rejected numbering.output call refutes the original quantifier
over arbitrary DynamicLinks, even on this static pair. -/
theorem rejected {n : SectionNumbering} {i : Std.Usize} {e : Error}
    (bad : bald_output_section_links.SectionNumbering.output n i = fail e) :
    ¬ @SectionRows.Returns Direct direct pair := by
  intro h
  let d : DynamicLinks := ⟨n,0#u32,0#u32,some (1#u32,2#u32),0#u32,0#u32⟩
  obtain ⟨r,run⟩ := @SectionRows.Returns.relations Direct direct pair h d i {text with sh_type := 4#u32}
  change Raw.relations pair d i {text with sh_type := 4#u32} = ok r at run
  have word : bald_elf_types.Arch.word_size pair.arch = ok 8#u64 := by
    simp [pair,bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit]
  simp [Raw.relations,d,word,bad] at run
  change fail e = ok r at run
  simp at run

set_option linter.unusedSimpArgs false in
/-- The checked build rejects an invented zero-sized numbering. The
release build omits the debug assertion and numbers this index as one. -/
theorem zeroCount :
    let n : SectionNumbering := ⟨0#usize,1#u32,2#u32⟩
    let r := bald_output_section_links.SectionNumbering.output n 0#usize
    (r = fail .assertionFailure ∧ ¬ @SectionRows.Returns Direct direct pair) ∨
      r = ok 1#u32 := by
  intro n r
  have one : Std.U32.wrapping_add (UScalar.cast .U32 0#usize) 1#u32 = 1#u32 := by
    obtain ⟨z,_,eq,val⟩ := Straight.plus32 (UScalar.cast .U32 0#usize) 1#u32 (by scalar_tac)
    rw [eq]
    apply UScalar.eq_of_val_eq
    simp [val,UScalar.cast_val_eq]
  have mode : r = fail .assertionFailure ∨ r = ok 1#u32 := by
    simp [r,n,bald_output_section_links.SectionNumbering.output,massert,lift,one]
  exact mode.imp_left fun bad => ⟨bad,rejected bad⟩

private def rows (strip : Bool) : Option (List Nat) :=
  match (do
    let names ← section_names pair.outsecs pair.order (!strip)
    let plan ← SectionNames.headers names 8240#u64 (if strip then 0#u64 else 1#u64) false
    @bald_output_section_headers.headers Direct direct pair plan
      ⟨8200#u64,24#u64,8224#u64,16#u64,1#u32⟩).match with
  | .ok (.Ok v) => some (v.val.map fun h => h.sh_type.val)
  | _ => none

#guard rows true == some [0,1,1,3]
#guard rows false == some [0,1,1,2,3,3]

-- Exercise the separate .stabstr search. A name match alone is
-- insufficient when the candidate is not a string table.
private def stabLinks (kind : Std.U32) : Option (Nat × Nat) :=
  let stab := {text with
    «name» := Slice.from [46#u8,115#u8,116#u8,97#u8,98#u8] (by scalar_tac)}
  let strs := {data with
    «name» := Slice.from [46#u8,115#u8,116#u8,97#u8,98#u8,115#u8,116#u8,114#u8] (by scalar_tac)
    sh_type := kind}
  let l := {pair with outsecs := Slice.from [stab,strs] (by scalar_tac)}
  match (Raw.dynamic_links l ⟨Slice.len l.order,3#u32,4#u32⟩).match with
  | .ok (.Ok d) =>
    match (Raw.relations l d 0#usize stab).match with
    | .ok (link,_,width) => some (link.val,width.val)
    | _ => none
  | _ => none

#guard stabLinks 3#u32 == some (2,12)
#guard stabLinks 1#u32 == some (0,0)

#print axioms inhabited
#print axioms rejected
#print axioms zeroCount
end DriverStaticRows.Controls
