import SystemObjects
import SystemObjectsLink
import SystemNamesExample
import SharedObjects

/-! `ReadAll.winners` for two real object files, whose bytes are in `LinkShared`. The first one has `_start` and the COMMON symbol `c`, and the second one has `f`. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk.SystemObjectsExample
open SymbolStepCases (list file reports)
open SystemNamesExample (shardTable lawful Shown notes)
open SystemLink (Entered)
open SystemObjectsLink (info1 info2)
set_option maxRecDepth 100000

def head (flags : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,0#u32,flags,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩
def none_ : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩
def heads : Slice bald_elf_abi.Shdr := list [head 0#u64,head 6#u64,head 3#u64,head 3#u64,head 0#u64,head 0#u64]

/-- The files as the walk gets them. -/
def one : bald_input_types.ObjectFile (σ := Unit) := { file 1#u32 none_ with
  sections := heads, symbols := list [none_,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩,⟨8#u32,17#u8,0#u8,65522#u16,8#u64,8#u64⟩], shndx_ext := list [] }
def two : bald_input_types.ObjectFile (σ := Unit) := { file 2#u32 none_ with
  sections := heads, symbols := list [none_,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩], shndx_ext := list [] }

def inputs : Inputs (σ := Unit) := ⟨list [one,two],list [none,none],⟨false,false⟩⟩
def infos (a : Nat) : Relr.Elf.Objects.FileInfo := if a = 0 then info1 else info2

/-- `_start` has the number 0, `c` 1 and `f` 2. -/
def on : Contents where
  span f := if f = 0 then (0,2) else if f = 1 then (0,1) else (0,0)
  at_ f a := if f = 0 then (if a = 0 then ⟨1#usize,0#u32,false⟩ else ⟨2#usize,1#u32,false⟩) else ⟨1#usize,2#u32,false⟩
  leaves _ := false
def spans (f : Std.Usize) : Std.Usize × Std.Usize := if f.val = 0 then (0#usize,2#usize) else if f.val = 1 then (0#usize,1#usize) else (0#usize,0#usize)

private theorem files_ : inputs.files.val = [one,two] := Slice.from_val _ _
private theorem masks (a : Nat) : maskOf inputs a = none := by
  unfold maskOf
  have : inputs.discarded.val = [none,none] := Slice.from_val _ _
  rw [this]
  match a with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rfl

private theorem at_file {a : Nat} {v} (h : inputs.files.val[a]? = some v) : a = 0 ∧ v = one ∨ a = 1 ∧ v = two := by
  rw [files_] at h
  match a with
  | 0 => exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  | 1 => exact .inr ⟨rfl,(Option.some.inj h).symm⟩
  | n+2 => cases h

private theorem rows1 {i : Nat} {s} (h : info1.symbols[i]? = some s) (glob : s.binding ≠ 0) : s.sect = 1 ∨ s.sect = 0x10000fff2 := by
  have lt := (Array.getElem?_eq_some_iff.mp h).1
  change i < 3 at lt
  interval_cases i <;> cases Option.some.inj h
  · exact absurd rfl glob
  · exact .inl rfl
  · exact .inr rfl
private theorem rows2 {i : Nat} {s} (h : info2.symbols[i]? = some s) (glob : s.binding ≠ 0) : s.sect = 1 := by
  have lt := (Array.getElem?_eq_some_iff.mp h).1
  change i < 2 at lt
  interval_cases i <;> cases Option.some.inj h
  · exact absurd rfl glob
  · rfl

theorem both1 {l : Std.HashSet Nat} (lost : ∀ n, l.contains n = false) : ReadBoth one SharedObjects.one LinkShared.first info1 SystemObjectsLink.one none false l where
  carried := ⟨by simp [SharedObjects.one,SharedObjects.object,SharedObjects.symbols_one,one,list,sym,none_,SharedObjects.null],rfl⟩
  flags := by simp [SharedObjects.one,SharedObjects.object,SharedObjects.headers_one,one,heads,list,head]
  reads := by
    cases SharedObjects.both_read with
    | cons h _ => exact (h _ SystemObjectsLink.read1).toReadsTables
  read := ⟨_,SystemExample.read_a⟩
  x86 := rfl
  few := by decide
  ordered := by decide
  unversioned i lt _ := by
    change i < 3 at lt
    interval_cases i
    · change "".splitOn "@" = [""]; cbv
    · change "_start".splitOn "@" = ["_start"]; cbv
    · change "c".splitOn "@" = ["c"]; cbv
  long i x k at_ wide ext := by simp [one,list] at ext
  excluded _ i s at_ glob c there := by
    rcases rows1 at_ glob with e | e <;> rw [e] at there
    · cases Option.some.inj there; rfl
    · exact absurd (Array.getElem?_eq_some_iff.mp there).1 (by decide)
  masked _ _ := lost _

theorem both2 {l : Std.HashSet Nat} (lost : ∀ n, l.contains n = false) : ReadBoth two SharedObjects.two LinkShared.second info2 SystemObjectsLink.two none false l where
  carried := ⟨by simp [SharedObjects.two,SharedObjects.object,SharedObjects.symbols_two,two,list,sym,none_,SharedObjects.null],rfl⟩
  flags := by simp [SharedObjects.two,SharedObjects.object,SharedObjects.headers_two,two,heads,list,head]
  reads := by
    cases SharedObjects.both_read with
    | cons _ h => cases h with
      | cons h _ => exact (h _ SystemObjectsLink.read2).toReadsTables
  read := ⟨_,SystemExample.read_b⟩
  x86 := rfl
  few := by decide
  ordered := by decide
  unversioned i lt _ := by
    change i < 2 at lt
    interval_cases i
    · change "".splitOn "@" = [""]; cbv
    · change "f".splitOn "@" = ["f"]; cbv
  long i x k at_ wide ext := by simp [two,list] at ext
  excluded _ i s at_ glob c there := by
    rw [rows2 at_ glob] at there; cases Option.some.inj there; rfl
  masked _ _ := lost _

private theorem count : inputs.files.val.length = 2 := by rw [files_]; rfl

theorem all {x y : SystemLink.ObjectFile} {l m : Std.HashSet Nat} (left : ∀ n, l.contains n = false) (right : ∀ n, m.contains n = false) :
    ReadAll Unit inputs on infos [.object SystemObjectsLink.one x l,.object SystemObjectsLink.two y m] id where
  few := by rw [count]; decide
  object a v file := by
    rcases at_file file with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,_,_,_,rfl,by rw [masks]; exact both1 left⟩
    · exact ⟨_,_,_,_,_,rfl,by rw [masks]; exact both2 right⟩
  once _ _ _ _ e := e
  every p f _ _ at_ := by
    rw [count]
    exact ⟨p,(List.getElem?_eq_some_iff.mp at_).1,rfl⟩

/-- Every name of the link is in this shard. -/
theorem occurs : Occurs inputs on infos (fun _ => 0) 0 where
  sizes a v file := by
    rcases at_file file with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change one.symbols.val.length = 3; simp [one,list]
    · change two.symbols.val.length = 2; simp [two,list]
  bytes a i s lt at_ := by
    rw [count] at lt
    interval_cases a
    · have li := (Array.getElem?_eq_some_iff.mp at_).1
      change i < 3 at li
      interval_cases i <;> cases Option.some.inj at_ <;> decide
    · have li := (Array.getElem?_eq_some_iff.mp at_).1
      change i < 2 at li
      interval_cases i <;> cases Option.some.inj at_ <;> decide
  listed a lt := by
    rw [count] at lt
    interval_cases a <;> decide
  numbers := by
    rw [count]
    decide

private theorem self_one : bald_input_origin.Origin.loaded_before one.origin one.origin = ok false := by
  forward [one, file, bald_input_origin.Origin.loaded_before, bald_input_origin.Origin.load_order, bald_input_origin.Origin.impl.extraction_order, U32.rMax, Usize.rMax]
private theorem self_two : bald_input_origin.Origin.loaded_before two.origin two.origin = ok false := by
  forward [two, file, bald_input_origin.Origin.loaded_before, bald_input_origin.Origin.load_order, bald_input_origin.Origin.impl.extraction_order, U32.rMax, Usize.rMax]
private theorem later : bald_input_origin.Origin.loaded_before two.origin one.origin = ok false := by
  forward [one, two, file, bald_input_origin.Origin.loaded_before, bald_input_origin.Origin.load_order, bald_input_origin.Origin.impl.extraction_order, U32.rMax, Usize.rMax]

theorem ranked (nm : Nat) : Ranked inputs on nm id := by
  refine ⟨fun f m => ?_,fun a b x y lt fx fy _ => ?_⟩
  · rw [files_] at m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,self_one⟩
    · cases List.mem_singleton.mp m; exact ⟨_,self_two⟩
  · rcases at_file fx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases at_file fy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · omega
    · exact later
    · omega
    · omega

private theorem binding1 : (16#u8 >>> 4#i32 : Result Std.U8) = ok 1#u8 := rfl
private theorem binding1' : (17#u8 >>> 4#i32 : Result Std.U8) = ok 1#u8 := rfl

theorem runs : ∃ out, walk_shard (shardTable on spans) reports inputs (fun _ => none) (list []) notes [] = ok out := by
  refine ⟨?_,?_⟩
  rotate_left
  · forward [walk_shard, walk_shard_loop, walk_shard_loop.body, inputs, list, shardTable, spans, one, two, none_, head, heads, on, file, bald_elf_types.SHN_UNDEF, bald_elf_types.SHN_XINDEX,
      bald_elf_types.SHN_LORESERVE, bald_elf_abi.SHN_COMMON, bald_elf_abi.SHN_UNDEF, bald_elf_types.STB_WEAK, bald_elf_types.STB_GNU_UNIQUE, bald_elf_types.STT_TLS, bald_elf_types.STT_NOTYPE,
      notes, SymbolStepCases.fresh, reports, bald_resolve_types.RANK_UNDEF, bald_resolve_types.RANK_WEAK, bald_resolve_types.RANK_COMMON, bald_resolve_types.RANK_STRONG, bald_resolve_types.UniqueState.SELECTED, bald_resolve_types.UniqueState.NONE, U32.rMax, Usize.rMax, binding1, binding1']
    exact rfl

private theorem small (f a : Nat) : (on.at_ f a).symbol.val < 2^32 := by
  unfold on
  dsimp only
  repeat' split
  all_goals decide

/-- The names in the order of their numbers. -/
def names : List (Nat × Nat) := [(0,0),(0,1),(1,0)]

theorem quiet {x y : SystemLink.ObjectFile} {l m : Std.HashSet Nat} (n : String) :
    SystemLink.Quiet (SystemLink.definitions SystemObjectsLink.request.base [.object SystemObjectsLink.one x l,.object SystemObjectsLink.two y m] n) := by
  have object (f : SystemLink.ObjectFile) (lost : Std.HashSet Nat) : ∀ o ∈ (f.summary lost).offers, o.claim.quiet = true := by
    intro o mo
    obtain ⟨i,_,_,_,_,_,_,claim⟩ := ((f.summary_exact lost).1 o).mp mo
    rw [claim]; unfold SystemLink.InputSymbol.claim; split <;> rfl
  rintro ⟨i,o⟩ mem
  obtain ⟨s,at_,mo,_⟩ := CoreLink.mem_offersOf.mp mem
  match i with
  | 0 => cases at_; cases Array.mem_toList_iff.mpr mo
  | 1 => cases at_; exact object _ _ o mo
  | 2 => cases at_; exact object _ _ o mo
  | n+3 => cases at_

/-- For `_start`, the two readers agree on the first
object and the walk sees the same definitions in both files. -/
theorem start_files : ∃ x y l m,
    SameObject one none false SystemObjectsLink.one l ∧
    SameFiles inputs on (nameAt on (0,0)) (CoreLink.ofLetters (spelling infos on (0,0)))
      [.object SystemObjectsLink.one x l,.object SystemObjectsLink.two y m] id := by
  obtain ⟨x,y,l,m,_,left,right⟩ := SystemObjectsLink.history
  have here : (0,0) ∈ places on inputs.files.val.length := by rw [count]; decide
  exact ⟨x,y,l,m,(both1 left).same,(all left right).files occurs here⟩

/-- **`ReadAll.winners` for this link.** Bald's table has for each of the names `_start`, `c` and `f` what the Lean linker picked, which `owners` lists. -/
theorem agrees_files : ∃ out ids, walk_shard (shardTable on spans) reports inputs (fun _ => none) (list []) notes [] = ok out ∧ Heard reports [] ids out.2.2.2 ∧
    ∀ p ∈ names, nameAt on p ∉ ids ∧ ∃ g ch, out.1 (nameAt on p) = some g ∧ Holds g ch ∧
      WalkLeaves SystemObjectsLink.chosen id (SystemObjectsLink.chosen.owner (CoreLink.ofLetters (spelling infos on p))) ch := by
  obtain ⟨out,ran⟩ := runs
  obtain ⟨x,y,l,m,history,left,right⟩ := SystemObjectsLink.history
  have sorted := SystemObjectsLink.sorted x l y m
  obtain ⟨ids,heard,each⟩ := (all left right).winners occurs ranked
    (lawful (on := on) (spans := spans) (fun f => by unfold spans on; dsimp only; split <;> [rfl; (split <;> rfl)]) (fun _ => rfl) small)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun lld => by cases lld) (Inv := fun _ _ _ => True) trivial (fun _ => rfl) ran sorted
  refine ⟨out,ids,ran,heard,fun p mem => ?_⟩
  have here : p ∈ places on inputs.files.val.length := by
    rw [count]
    revert p; decide
  obtain ⟨report,rest⟩ := each p here
  have single := history.one_strong sorted SystemObjectsLink.settings (n := CoreLink.ofLetters (spelling infos on p)) fun o mo => by cases Array.mem_toList_iff.mpr mo
  exact ⟨fun twice => absurd (report.mp twice).2 (by omega),rest _ _ history SystemObjectsLink.settings (.inl (quiet _))⟩

theorem spelled : (names.map fun p => CoreLink.ofLetters (spelling infos on p)) = ["_start","c","f"] := by cbv

#print axioms agrees_files
end bald_resolve_walk.SystemObjectsExample
