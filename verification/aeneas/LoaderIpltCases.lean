import OutputDynRelocs

/-! A file of 160 zeros. `.rela.plt` is at 16, with a relocation for a PLT entry and one for a TLS descriptor before those of two indirect functions, whose words are at 0x5000. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_relocs
namespace LoaderIpltCases

-- Which foreign types and functions there are depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

def slice {T : Type} (l : List T) (h : l.length ≤ 256 := by decide) : Slice T := Slice.from l (by scalar_tac)

/-- A relocation is 24 sevens here, which shows where it goes. `IpltSlotsCases` has its numbers. -/
instance : Calls Unit := by
  constructor
  all_goals first
    | exact fun _ _ => ok (slice (List.replicate 24 7#u8))
    | intros; exact fail .panic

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

/-- How often the bytes of the file occur one after the other. -/
def runs (layout : bald_output_dyn_records.context.RelocationLayout (σ := Unit)) : Option (List (Nat × Nat)) := match (write_iplt out layout dynamic).match with
  | .ok (.Ok (),out) => some (out.bytes.ptr.val.foldr (fun b l => match l with | (c,n) :: l => if c = b.val then (c,n+1) :: l else (b.val,1) :: (c,n) :: l | [] => [(b.val,1)]) [])
  | _ => none

/-- The relocation for the descriptor comes first. -/
def LoaderIpltTail := runs layout
/-- The second follows the first. -/
def LoaderIpltNext := runs layout
/-- Another table has the relocations. -/
def LoaderIpltOther := runs { layout with ifunc_sections := some { functions with in_rela_dyn := true } }

/-- The same for `.rela.dyn`, where 40 bytes are taken. -/
def moved (own : Bool) : Option (List (Nat × Nat)) := match (write_ifunc_records out (slice []) { layout with ifunc_sections := some { functions with in_rela_dyn := own } } (slice []) 40#usize).match with
  | .ok (.Ok (),out,_) => some (out.bytes.ptr.val.foldr (fun b l => match l with | (c,n) :: l => if c = b.val then (c,n+1) :: l else (b.val,1) :: (c,n) :: l | [] => [(b.val,1)]) [])
  | _ => none
/-- Two relocations. -/
def LoaderIfuncAll := moved true
/-- The table of the PLT has them. -/
def LoaderIfuncOwn := moved false

/-! The relocations by name: two GOT words, a copy, one that repeats it, and two more names of the variable, of which the second needs a copy of its own. -/
open bald_got_key bald_layout_types in
def named : Option (List (Nat × Nat)) :=
  let word (g : Std.U32) : GotEntry := .Addr (.Global g)
  let copy (duplicate : Bool) : CopyRelocation := { (by blank : CopyRelocation) with global := 2#u32, duplicate, address := 0x6000#u64 }
  let second (own : Bool) : CopyAlias := { (by blank : CopyAlias) with index := 4#u32, copy_record := own }
  let layout := { layout with got := { layout.got with offsets := ⟨[(word 0#u32,0#u64),(word 1#u32,8#u64)]⟩ } }
  let dynamic := { dynamic with glob_dat := slice [0#u32,1#u32], copies := slice [copy false,copy true], copy_aliases := slice [second false,second true], dynsym_map := .Dense (.from [1#u32,2#u32,3#u32] (by scalar_tac)) }
  match (write_imports_and_ifuncs out (by blank) layout dynamic 16#usize).match with
  | .ok (.Ok (),out,_) => some (out.bytes.ptr.val.foldr (fun b l => match l with | (c,n) :: l => if c = b.val then (c,n+1) :: l else (b.val,1) :: (c,n) :: l | [] => [(b.val,1)]) [])
  | _ => none
/-- Both words. -/
def LoaderImportsWord := named
/-- One copy. -/
def LoaderImportsTwice := named
/-- One more name. -/
def LoaderImportsAlias := named
/-- The type of a copy, below the number of its symbol. -/
def LoaderImportsKind : Option Nat := match (write_imports_and_ifuncs.closure_2.Insts.CoreOpsFunctionFnPairU64U64Rela.call (σ := Unit) .X86_64 (0x6000#u64,3#u64)).match with
  | .ok r => some (r.r_info.val%2^32)
  | _ => none

/-- The packed table, from 16 on, with room for `n` words: an address, a bitmap, and 1 for each word that is left. -/
def packed (n : Std.U64) : Option (List (Nat × Nat)) :=
  let table : bald_layout_merge_types.OutputSection := { plt with sh_type := 19#u32, size := n }
  let layout := { layout with outsecs := slice [table] (by simp) }
  match (write_relr { out with bytes := { out.bytes with len := 160#usize } } layout { dynamic with relr_dyn_sec := some 0#u32 } (some (slice [0x4000#u64,3#u64]))).match with
  | .ok (.Ok (),out) => some (out.bytes.ptr.val.foldr (fun b l => match l with | (c,n) :: l => if c = b.val then (c,n+1) :: l else (b.val,1) :: (c,n) :: l | [] => [(b.val,1)]) [])
  | _ => none
/-- The word behind the last one. -/
def LoaderPackedPad := packed 24#u64
/-- The words follow each other. -/
def LoaderPackedNext := packed 16#u64
/-- A full table. -/
def LoaderPackedRoom := packed 16#u64
end LoaderIpltCases
