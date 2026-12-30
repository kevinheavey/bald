import SystemNames
import SystemNamesLink
import SymbolStepCases
import RunForward

/-! `system_names` for a small link. Bald has the objects in the order of the command, and the Lean linker loaded the second one first, with a library after it. Both objects define `f` and
`w`, have COMMON storage `c`, and have a copy of the COMDAT group with `h`. The first one uses `p` of the library. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk.SystemNamesExample
open SymbolStepCases (list file reports)
open bald_input_types (ObjectFile)
open bald_resolve_types (Global)
open SystemLink (Entered)

/-! ## A table for all names of a shard -/

abbrev Shown := Nat → Option (Global (σ := Unit))

/-- It holds the globals by the numbers of their names. -/
def shardTable (on : Contents) (spans : Std.Usize → Std.Usize × Std.Usize) : Table (σ := Unit) Shown where
  enter t f := ok (spans f,t)
  excludes _ _ := ok false
  number t f a := ok (on.at_ f.val a.val,t)
  global t _ _ id := ok ((t (show Std.U32 from id).val).getD SymbolStepCases.fresh,fun g => Function.update t (show Std.U32 from id).val (some g))

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem lawful {on : Contents} {spans} (spanned : ∀ f, ((spans f).1.val,(spans f).2.val) = on.span f.val) (leaves : ∀ f, on.leaves f = false) (small : ∀ f a, (on.at_ f a).symbol.val < 2^32) :
    LawfulFor (fun _ _ _ => True) (shardTable on spans) on (fun t => t) fun _ _ _ => True where
  enter t _ _ f r t' _ ran := by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same ran); exact ⟨spanned f,rfl,trivial⟩
  excludes t _ f b _ ran := (same ran).symm.trans (leaves _).symm
  number t _ f a o t' _ _ ran := by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same ran); exact ⟨rfl,small _ _,rfl,trivial⟩
  global t _ f a g back _ _ ran := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same ran)
    refine ⟨?_,fun g' _ _ => ⟨trivial,rfl⟩⟩
    cases h : t (show Std.U32 from (on.at_ f.val a.val).id).val with
    | some g => exact .inl rfl
    | none => exact .inr ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩

/-! ## The objects -/

def sym (info : Std.U8) (sect : Std.U16) (value size : Std.U64) : bald_elf_abi.Sym := ⟨1#u32,info,0#u8,sect,value,size⟩
def none_ := sym 0#u8 0#u16 0#u64 0#u64

def one : ObjectFile (σ := Unit) := { file 2#u32 none_ with
  symbols := list [none_,sym 0x22#u8 1#u16 0#u64 1#u64,sym 0x22#u8 1#u16 1#u64 1#u64,sym 0x11#u8 0xfff2#u16 4#u64 4#u64,sym 0x12#u8 0#u16 0#u64 0#u64,sym 0x12#u8 2#u16 0#u64 1#u64] }
def two : ObjectFile (σ := Unit) := { file 1#u32 none_ with
  symbols := list [none_,sym 0x12#u8 1#u16 0#u64 1#u64,sym 0x22#u8 1#u16 1#u64 1#u64,sym 0x11#u8 0xfff2#u16 16#u64 8#u64,sym 0x12#u8 2#u16 0#u64 1#u64] }

/-- Bald dropped section 2 of the first object with its copy of the group. -/
def lostOne : alloc.vec.Vec Bool := ⟨list [false,false,true]⟩
def inputs : Inputs (σ := Unit) := ⟨list [one,two],list [some lostOne,none],⟨false,false⟩⟩

/-- The names `f`, `w`, `c`, `p` and `h` have the numbers 0 to 4. -/
def on : Contents where
  span f := if f = 0 then (0,5) else if f = 1 then (0,4) else (0,0)
  at_ f a := if f = 0 then (if a < 5 then [⟨1#usize,0#u32,false⟩,⟨2#usize,1#u32,false⟩,⟨3#usize,2#u32,false⟩,⟨4#usize,3#u32,false⟩,⟨5#usize,4#u32,false⟩].getD a ⟨0#usize,9#u32,false⟩ else ⟨0#usize,9#u32,false⟩)
    else [⟨1#usize,0#u32,false⟩,⟨2#usize,1#u32,false⟩,⟨3#usize,2#u32,false⟩,⟨4#usize,4#u32,false⟩].getD a ⟨0#usize,9#u32,false⟩
  leaves _ := false
def spans (f : Std.Usize) : Std.Usize × Std.Usize := if f.val = 0 then (0#usize,5#usize) else if f.val = 1 then (0#usize,4#usize) else (0#usize,0#usize)

def notes : ShardNotes := ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩

private theorem binding2 : (34#u8 >>> 4#i32 : Result Std.U8) = ok 2#u8 := rfl
private theorem binding1 : (17#u8 >>> 4#i32 : Result Std.U8) = ok 1#u8 := rfl
private theorem binding1'' : (18#u8 >>> 4#i32 : Result Std.U8) = ok 1#u8 := rfl

private theorem first_file {h} : core.num.checked_add_UScalar (RunForward.num .U32 0 h) 3#u32 = some 3#u32 := rfl

theorem runs : ∃ out, walk_shard (shardTable on spans) reports inputs (fun _ => none) (list []) notes [] = ok out := by
  refine ⟨?_,?_⟩
  rotate_left
  · forward [walk_shard, walk_shard_loop, walk_shard_loop.body, inputs, list, shardTable, spans, one, two, none_, sym, on, file, bald_elf_types.SHN_UNDEF, bald_elf_types.SHN_XINDEX,
      bald_elf_types.SHN_LORESERVE, bald_elf_abi.SHN_COMMON, bald_elf_abi.SHN_UNDEF, bald_elf_types.STB_WEAK, bald_elf_types.STB_GNU_UNIQUE, bald_elf_types.STT_TLS, bald_elf_types.STT_NOTYPE,
      notes, SymbolStepCases.fresh, reports, lostOne, bald_resolve_types.RANK_UNDEF, bald_resolve_types.RANK_WEAK, bald_resolve_types.RANK_COMMON, bald_resolve_types.RANK_STRONG, bald_resolve_types.UniqueState.SELECTED, bald_resolve_types.UniqueState.NONE, U32.rMax, Usize.rMax, bald_resolve_types.StrongReference.FILE_BASE, first_file, binding1, binding2, binding1'']
    exact rfl

/-! ## Both linkers have the same objects -/

/-- Where the Lean linker has Bald's files. The library is number 1. -/
def entry (a : Nat) : Nat := if a = 0 then 2 else 0

private theorem at_file {a : Nat} {v} (h : inputs.files.val[a]? = some v) : a = 0 ∧ v = one ∨ a = 1 ∧ v = two := by
  have : inputs.files.val = [one,two] := Slice.from_val _ _
  rw [this] at h
  match a with
  | 0 => exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  | 1 => exact .inr ⟨rfl,(Option.some.inj h).symm⟩
  | n+2 => cases h

private theorem count : inputs.files.val.length = 2 := by
  have : inputs.files.val = [one,two] := Slice.from_val _ _
  rw [this]; rfl

private theorem symbols_one : one.symbols.val = [none_,sym 0x22#u8 1#u16 0#u64 1#u64,sym 0x22#u8 1#u16 1#u64 1#u64,sym 0x11#u8 0xfff2#u16 4#u64 4#u64,sym 0x12#u8 0#u16 0#u64 0#u64,
    sym 0x12#u8 2#u16 0#u64 1#u64] := Slice.from_val _ _
private theorem symbols_two : two.symbols.val = [none_,sym 0x12#u8 1#u16 0#u64 1#u64,sym 0x22#u8 1#u16 1#u64 1#u64,sym 0x11#u8 0xfff2#u16 16#u64 8#u64,sym 0x12#u8 2#u16 0#u64 1#u64] :=
  Slice.from_val _ _

private theorem mask_one : maskOf inputs 0 = some (list [false,false,true]) := by
  unfold maskOf
  have : inputs.discarded.val = [some lostOne,none] := Slice.from_val _ _
  rw [this]; rfl
private theorem mask_two : maskOf inputs 1 = none := by
  unfold maskOf
  have : inputs.discarded.val = [some lostOne,none] := Slice.from_val _ _
  rw [this]; rfl

theorem same_one {m : Std.HashSet Nat} (lost : ∀ n, m.contains n = (n == 2)) : SameObject one (maskOf inputs 0) (on.leaves 0) SystemNamesLink.one m := by
  refine ⟨by rw [symbols_one]; rfl,fun i x at_ pos _ => ?_⟩
  rw [symbols_one] at at_
  rw [mask_one]
  have marks : (list [false,false,true]).val = [false,false,true] := Slice.from_val _ _
  match i with
  | 0 => exact absurd rfl pos
  | 1 | 2 =>
    cases Option.some.inj at_
    refine ⟨rfl,rfl,rfl,by decide,by decide,fun _ => ?_⟩
    simp [SystemLink.ObjectFile.loses,SystemNamesLink.one,bald_resolve_walk.lost,sectionOf,symbols_one,sym,lost,marks,on]
    rfl
  | 5 =>
    cases Option.some.inj at_
    refine ⟨rfl,rfl,rfl,by decide,by decide,fun _ => ?_⟩
    simp [SystemLink.ObjectFile.loses,SystemNamesLink.one,bald_resolve_walk.lost,sectionOf,symbols_one,sym,lost,marks,on]
  | 3 | 4 =>
    cases Option.some.inj at_
    refine ⟨rfl,rfl,rfl,by decide,by decide,fun _ => ?_⟩
    simp [SystemLink.ObjectFile.loses,SystemNamesLink.one,bald_resolve_walk.lost,sectionOf,symbols_one,sym]
  | n+6 => cases at_

theorem same_two {m : Std.HashSet Nat} (lost : ∀ n, m.contains n = false) : SameObject two (maskOf inputs 1) (on.leaves 1) SystemNamesLink.two m := by
  refine ⟨by rw [symbols_two]; rfl,fun i x at_ pos _ => ?_⟩
  rw [symbols_two] at at_
  rw [mask_two]
  match i with
  | 0 => exact absurd rfl pos
  | 1 | 2 | 4 =>
    cases Option.some.inj at_
    refine ⟨rfl,rfl,rfl,by decide,by decide,fun _ => ?_⟩
    simp [SystemLink.ObjectFile.loses,SystemNamesLink.two,bald_resolve_walk.lost,sectionOf,symbols_two,sym,lost,on]
    rfl
  | 3 =>
    cases Option.some.inj at_
    refine ⟨rfl,rfl,rfl,by decide,by decide,fun _ => ?_⟩
    simp [SystemLink.ObjectFile.loses,SystemNamesLink.two,bald_resolve_walk.lost,sectionOf,symbols_two,sym,on]
  | n+5 => cases at_

/-- The names with their numbers. -/
def names : List String := ["f","w","c","p","h"]

private theorem spoken : (names.map fun n => (List.range' 1 5).filter (SystemNamesLink.one.speaks n)) = [[1],[2],[3],[4],[5]] ∧
    (names.map fun n => (List.range' 1 4).filter (SystemNamesLink.two.speaks n)) = [[1],[2],[3],[],[4]] := by
  constructor <;> cbv

private theorem files_at : inputs.files.val[0]? = some one ∧ inputs.files.val[1]? = some two := by
  have : inputs.files.val = [one,two] := Slice.from_val _ _
  rw [this]; exact ⟨rfl,rfl⟩

private theorem visits {nm : Nat} (lt : nm < 5) : visited inputs on nm 0 = [look one (maskOf inputs 0) (on.leaves 0) 0 (nm+1)] ∧
    visited inputs on nm 1 = if nm = 3 then [] else [look two (maskOf inputs 1) (on.leaves 1) 1 (min (nm+1) 4)] := by
  obtain ⟨a,b⟩ := files_at
  unfold visited
  interval_cases nm
  all_goals
    simp [spots,on,nameAt,row,look,a,b,symbols_one,symbols_two,List.range',List.filter]

theorem same_files {l m : Std.HashSet Nat} {x y : SystemLink.ObjectFile} (left : ∀ n, l.contains n = false) (right : ∀ n, m.contains n = (n == 2)) {nm : Nat} {n : String}
    (named : names[nm]? = some n) : SameFiles inputs on nm n
      [.object SystemNamesLink.two x l,.shared SystemNamesLink.library (SystemNamesLink.library.summary {}),.object SystemNamesLink.one y m] entry := by
  have lt : nm < 5 := (List.getElem?_eq_some_iff.mp named).1
  obtain ⟨v1,v2⟩ := visits lt
  obtain ⟨s1,s2⟩ := spoken
  have t1 := congrArg (·[nm]?) s1
  have t2 := congrArg (·[nm]?) s2
  simp only [List.getElem?_map,named,Option.map_some] at t1 t2
  refine ⟨by rw [count]; decide,fun a v file => ?_,fun a b la lb e => ?_,fun p f tidy lost at_ => ?_⟩
  · rcases at_file file with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨_,_,_,rfl,by decide,same_one right,?_⟩
      rw [v1]
      have e : (List.range' 1 5).filter (SystemNamesLink.one.speaks n) = [nm+1] := by interval_cases nm <;> exact Option.some.inj t1
      change _ = ((List.range' 1 5).filter _).map _
      rw [e]; rfl
    · refine ⟨_,_,_,rfl,by decide,same_two left,?_⟩
      rw [v2]
      have e : (List.range' 1 4).filter (SystemNamesLink.two.speaks n) = if nm = 3 then [] else [min (nm+1) 4] := by interval_cases nm <;> exact Option.some.inj t2
      change _ = ((List.range' 1 4).filter _).map _
      rw [e]; split <;> rfl
  · rw [count] at la lb
    interval_cases a <;> interval_cases b <;> first | rfl | cases e
  · rw [count]
    match p with
    | 0 => exact ⟨1,by decide,rfl⟩
    | 1 => cases at_
    | 2 => exact ⟨0,by decide,rfl⟩
    | n+3 => cases at_

private theorem self_one : bald_input_origin.Origin.loaded_before one.origin one.origin = ok false := by
  forward [one, file, bald_input_origin.Origin.loaded_before, bald_input_origin.Origin.load_order, bald_input_origin.Origin.impl.extraction_order, U32.rMax, Usize.rMax]
private theorem self_two : bald_input_origin.Origin.loaded_before two.origin two.origin = ok false := by
  forward [two, file, bald_input_origin.Origin.loaded_before, bald_input_origin.Origin.load_order, bald_input_origin.Origin.impl.extraction_order, U32.rMax, Usize.rMax]
private theorem later : bald_input_origin.Origin.loaded_before two.origin one.origin = ok true := by
  forward [one, two, file, bald_input_origin.Origin.loaded_before, bald_input_origin.Origin.load_order, bald_input_origin.Origin.impl.extraction_order, U32.rMax, Usize.rMax]

/-- The second object was loaded first. -/
theorem ranked (nm : Nat) : Ranked inputs on nm entry := by
  refine ⟨fun f m => ?_,fun a b x y lt fx fy _ => ?_⟩
  · have : inputs.files.val = [one,two] := Slice.from_val _ _
    rw [this] at m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,self_one⟩
    · cases List.mem_singleton.mp m; exact ⟨_,self_two⟩
  · rcases at_file fx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases at_file fy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · omega
    · exact later
    · omega
    · omega

private theorem place_of {nm : Nat} (lt : nm < 5) : (0,nm) ∈ places on inputs.files.val.length ∧ nameAt on (0,nm) = nm := by
  rw [count]
  interval_cases nm <;> exact ⟨by decide,rfl⟩

private theorem small (f a : Nat) : (on.at_ f a).symbol.val < 2^32 := by
  unfold on
  dsimp only
  split
  · split
    · interval_cases a <;> decide
    · decide
  · match a with
    | 0 | 1 | 2 | 3 => decide
    | n+4 => rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp)]; decide

theorem powers {nm : Nat} (lt : nm < 5) : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm, o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k := by
  intro o m tentative
  rw [by_file,count] at m
  obtain ⟨v1,v2⟩ := visits lt
  have : o ∈ visited inputs on nm 0 ∨ o ∈ visited inputs on nm 1 := by simpa [List.range,List.range.loop] using m
  rw [v1,v2] at this
  simp only [Visit.tentative,Bool.and_eq_true,beq_iff_eq] at tentative
  have shared := tentative.2
  rcases this with m | m
  · cases List.mem_singleton.mp m
    interval_cases nm <;> simp [look,symbols_one,sym,none_] at shared
    exact ⟨2,by decide,by simp [look,symbols_one,sym]⟩
  · split at m
    · cases m
    · cases List.mem_singleton.mp m
      interval_cases nm <;> simp [look,symbols_two,sym,none_] at shared
      exact ⟨4,by decide,by simp [look,symbols_two,sym]⟩

/-- The library's definitions are functions, which change no storage. -/
theorem quiet {l m : Std.HashSet Nat} {x y : SystemLink.ObjectFile} (n : String) : SystemLink.Quiet (SystemLink.definitions SystemNamesLink.request.base
    [.object SystemNamesLink.two x l,.shared SystemNamesLink.library (SystemNamesLink.library.summary {}),.object SystemNamesLink.one y m] n) := by
  have object (f : SystemLink.ObjectFile) (lost : Std.HashSet Nat) : ∀ o ∈ (f.summary lost).offers, o.claim.quiet = true := by
    intro o mo
    obtain ⟨i,_,_,_,_,_,_,claim⟩ := ((f.summary_exact lost).1 o).mp mo
    rw [claim]; unfold SystemLink.InputSymbol.claim; split <;> rfl
  rintro ⟨i,o⟩ mem
  obtain ⟨s,at_,mo,_⟩ := CoreLink.mem_offersOf.mp mem
  match i with
  | 0 => cases at_; cases Array.mem_toList_iff.mpr mo
  | 1 => cases at_; exact object _ _ o mo
  | 2 =>
    cases at_
    obtain ⟨j,hj,_,_,claim,_⟩ := ((SystemNamesLink.library.summary_exact {}).1 o).mp mo
    rw [claim]
    simp only [List.mem_range'_1] at hj
    have : j < 2 := by have : SystemNamesLink.library.symbols.size = 2 := rfl; omega
    interval_cases j <;> rfl
  | 3 => cases at_; exact object _ _ o mo
  | n+4 => cases at_

/-- **`system_names` for this link.** Bald reports nothing, and its table has for each of the names `f`, `w`, `c`, `p` and `h` what the Lean linker picked, which `owners` lists. -/
theorem agrees : ∃ out ids, walk_shard (shardTable on spans) reports inputs (fun _ => none) (list []) notes [] = ok out ∧ Heard reports [] ids out.2.2.2 ∧
    ∀ nm n, names[nm]? = some n → nm ∉ ids ∧ ∃ g ch, out.1 nm = some g ∧ Holds g ch ∧ WalkLeaves SystemNamesLink.chosen entry (SystemNamesLink.chosen.owner n) ch := by
  obtain ⟨out,ran⟩ := runs
  obtain ⟨x,y,l,m,history,left,right⟩ := SystemNamesLink.history
  obtain ⟨ids,heard,all⟩ := system_names (lawful (on := on) (spans := spans) (fun f => by unfold spans on; dsimp only; split <;> [rfl; (split <;> rfl)]) (fun _ => rfl)
      small)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun lld => by cases lld) (Inv := fun _ _ _ => True) trivial (fun _ => rfl) ran (SystemNamesLink.sorted x y l m)
    (by rw [count]; decide)
  refine ⟨out,ids,ran,heard,fun nm n named => ?_⟩
  have lt : nm < 5 := (List.getElem?_eq_some_iff.mp named).1
  obtain ⟨here,is⟩ := place_of lt
  have one_ := all _ here n entry
  rw [is] at one_
  obtain ⟨report,rest⟩ := one_ (same_files left right named) (ranked nm) (powers lt)
  have single := history.one_strong (SystemNamesLink.sorted x y l m) SystemNamesLink.settings (n := n) fun o mo => by cases Array.mem_toList_iff.mpr mo
  refine ⟨fun twice => absurd (report.mp twice).2 (by omega),rest _ _ history SystemNamesLink.settings (.inl (quiet n))⟩

#print axioms agrees
end bald_resolve_walk.SystemNamesExample
