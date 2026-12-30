import LoaderImports
import LoaderIpltExample
import LoaderRead

/-! A program that uses a function `f` and a variable `v` of a library, in the file of `LoaderIpltExample`. The word for `f` is at 0x4008 and the copy of `v` at 0x6000. The library has a second
name for `v`, which is as large as the variable. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_relocs bald_got_key bald_layout_types
open LinkBytes (bytes)
open LoaderIpltExample (slice out casts)
open LoaderImports LoaderWrites RelaTable
namespace LoaderImportsExample
-- The proofs are for both overflow modes.
set_option linter.unusedSimpArgs false

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

/-- `f` is name 0, and `v` names 1 and 2. The second entry only repeats the copy. -/
def v : CopyRelocation := { (by blank : CopyRelocation) with global := 1#u32, address := 0x6000#u64 }
def again : CopyRelocation := { v with global := 2#u32, duplicate := true }
def other : CopyAlias := { (by blank : CopyAlias) with index := 4#u32, copy_record := true }
def layout : bald_output_dyn_records.context.RelocationLayout (σ := Unit) :=
  { LoaderIpltExample.layout with got_addr := 0x4000#u64, got := { LoaderIpltExample.layout.got with offsets := ⟨[(.Addr (.Global 0#u32),8#u64)]⟩ } }
def dynamic : bald_output_dyn_records.context.RelocationInfo (σ := Unit) :=
  { LoaderIpltExample.dynamic with glob_dat := slice [0#u32], copies := slice [v,again], copy_aliases := slice [other], dynsym_map := .Dense (.from [3#u32,2#u32,0#u32] (by scalar_tac)) }

/-- `f` has row 3 of the dynamic symbols, and `v` row 2. -/
def tables : Tables := ⟨fun _ => 8#u64,fun g => if g = 0#u32 then 3#u32 else 2#u32⟩

theorem globs : dynamic.glob_dat.val = [0#u32] := Slice.from_val _ _
theorem copies : dynamic.copies.val = [v,again] := Slice.from_val _ _
theorem aliases : dynamic.copy_aliases.val = [other] := Slice.from_val _ _

theorem known : Known tables layout dynamic where
  plain := rfl
  slot g mem := by
    rw [globs,List.mem_singleton] at mem
    subst mem
    simp [layout,tables,bald_got_types.GotTable.get,core.option.Option.as_ref,core.option.Option.and_then,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,
      GotEntry.Insts.CoreCmpPartialEqGotEntry.eq,LoaderIpltExample.layout,core.borrow.Borrow.Blanket.borrow,GotTarget.Insts.CoreCmpPartialEqGotTarget.eq,
      Discriminant.read_discriminant,GotEntry.read_discriminant,GotTarget.read_discriminant,bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]
  symbol g mem := by
    have : g = 0#u32 ∨ g = 1#u32 := by
      rw [globs,copies] at mem
      rcases mem with mem | ⟨c,mem,own,rfl⟩
      · exact .inl (List.mem_singleton.mp mem)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl
        · exact .inr rfl
        · cases own
    rcases this with rfl | rfl <;> simp [dynamic,tables,DynsymMap.index,bald_input_types.GlobalId.index,alloc.vec.Vec.index_usize,bald_input_types.DynamicSymbolId.get]
  place c mem own := by
    rw [copies] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · decide
    · cases own
  copy a mem _ := by
    rw [aliases,List.mem_singleton] at mem
    subst mem
    rw [copies]
    decide
  room g _ := by change 0x4000+8 < 2^64; decide

theorem all : rows tables layout dynamic = [⟨0x4008,6,3,0⟩,⟨0x6000,5,2,0⟩,⟨0x6000,5,4,0⟩] := by
  unfold rows
  rw [globs,copies,aliases]
  decide

/-- **The file then has `R_X86_64_GLOB_DAT` for the word of `f`, and `R_X86_64_COPY` for each name of `v`.** -/
theorem imported : ∃ out' next, write_imports_and_ifuncs out (by blank) layout dynamic 16#usize = ok (.Ok (),out',next) ∧ next.val = 88 ∧
    FileRows.row (bytes out'.bytes.ptr.val) 16 = some ⟨0x4008,6,3,0⟩ ∧ FileRows.row (bytes out'.bytes.ptr.val) 40 = some ⟨0x6000,5,2,0⟩ ∧
    FileRows.row (bytes out'.bytes.ptr.val) 64 = some ⟨0x6000,5,4,0⟩ := by
  have long : out.bytes.ptr.val.length = 160 := by rw [show out.bytes.ptr.val = List.replicate 160 0#u8 from Slice.from_val _ _]; rfl
  have room : (16#usize : Std.Usize).val+24*(rows tables layout dynamic).length ≤ out.bytes.ptr.val.length := by rw [all,long]; decide
  obtain ⟨out',next,run,end_,held⟩ := by_name casts rfl known out 16#usize room
  have read {k : Nat} {r : Row} (at_ : (rows tables layout dynamic)[k]? = some r) (kind : 0 < r.kind ∧ r.kind < 2^32) := LoaderRead.reads held room at_ kind
  rw [all] at read end_
  exact ⟨out',next,run,end_,read (k := 0) rfl (by decide),read (k := 1) rfl (by decide),read (k := 2) rfl (by decide)⟩

#print axioms imported
end LoaderImportsExample
