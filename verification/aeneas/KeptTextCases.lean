import SectionHints

/-! Text sections with and without a part that keeps its own output. -/
open Aeneas Aeneas.Std Result
open bald_section_hints
namespace KeptTextCases

def obj : Str := Slice.from [97#u8] (by scalar_tac)

/-- `base`, a dot and a part. -/
def base (large : Bool) (part : List Std.U8) : List Std.U8 :=
  (if large then [46#u8,108#u8,116#u8,101#u8,120#u8,116#u8] else [46#u8,116#u8,101#u8,120#u8,116#u8]) ++ 46#u8 :: part

def hot : List Std.U8 := [104#u8,111#u8,116#u8]
def unknown : List Std.U8 := [117#u8,110#u8,107#u8,110#u8,111#u8,119#u8,110#u8]
def splitted : List Std.U8 := [115#u8,112#u8,108#u8,105#u8,116#u8]
def other : List Std.U8 := [104#u8,111#u8,116#u8,45#u8]

def naming : bald_layout_bin_names.OrphanNaming :=
  { merge_sections := true, keep_text_prefix := true, replacing_script := false, lld := true, shared := false, relocatable := false, scriptless := true }

/-- The output of a name, or none if naming fails. -/
def named (large : Bool) (part : List Std.U8) (h : (base large part).length ≤ Usize.max := by simp only [base,hot,unknown,splitted,other,List.cons_append,List.nil_append,List.length_cons,List.length_nil,ite_true,ite_false,Bool.false_eq_true]; scalar_tac) : Option (List Nat) :=
  match (bald_layout_bin_names.default_orphan_name obj 62#u16 (Slice.from (base large part) h) naming).match with
  | .ok s => some (s.val.map (·.val))
  | _ => none

def header (flags : Std.U64) : bald_elf_abi.Shdr :=
  { sh_name := 0#u32, sh_type := 1#u32, sh_flags := flags, sh_addr := 0#u64, sh_offset := 0#u64, sh_size := 0#u64,
    sh_link := 0#u32, sh_info := 0#u32, sh_addralign := 0#u64, sh_entsize := 0#u64 }

def hinted (large : Bool) (part : List Std.U8) (flags : Std.U64) (h : (base large part).length ≤ Usize.max := by simp only [base,hot,unknown,splitted,other,List.cons_append,List.nil_append,List.length_cons,List.length_nil,ite_true,ite_false,Bool.false_eq_true]; scalar_tac) : Option Nat :=
  match (hint (header flags) (Slice.from (base large part) h) 62#u16 obj true).match with
  | .ok w => some w.val
  | _ => none

def KeptStem := named false hot
def KeptPlace := named false splitted
def KeptThird := named false unknown
def KeptBoundary := named false other
def LargeStem := named true hot
def LargeBase := named true other
def HintKept := hinted false hot 6#u64
def HintPlace := hinted true other 6#u64
def HintAlloc := hinted true other 6#u64
def HintTls := hinted true other 1030#u64

end KeptTextCases
