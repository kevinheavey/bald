import WholeMerged
import MergedProgram
import StaysExample
import SectionExample

/-! `Steps.program_section` for the code of `MergedProgram`, whose fields are for merged strings. Bald's lookups remember the last symbol, so its state changes from turn to turn. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace MergedExample
open SystemLink SystemLink.Meaning FieldsExample
open SectionExample (Bare speaks)

def before : List Std.U8 := MergedProgram.text.map Apply.byte
def section_ : Slice Std.U8 := .from before (by simp [before,MergedProgram.text]; scalar_tac)
theorem was : section_.val = before := Slice.from_val _ _
theorem long : before.length = 24 := by decide

noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Bare) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Bare)) with
  arch := .X86_64, shared := false, pie := false, lld := false, unapplied := none}
def flags : List Std.U8 := [0#u8,bald_input_types.symbol_flags.MERGE,bald_input_types.symbol_flags.MERGE]
noncomputable def bald : Section (σ := Bare) := {(by fill : Section (σ := Bare)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x4000b0#u64}
  layout := layout, src := section_, base := 0#usize, values := .from [0#u64,0#u64,0#u64] (by simp; scalar_tac), symbol_flags := .from flags (by simp [flags]; scalar_tac)
  shared_dyn := none, branch_routes := none, weak_calls := false, unallocated := false, tls_offsets := false, debug := none, deletions := none, jump_flip := none, direct_words := false}

/-- The lookups remember the last symbol. "yo" is at 0x4000c8, and "hi" at 0x4000cb. The symbol of "yo" gets its address and then the addend. That of the section gets the string at the addend. -/
def lookups : Lookups (Option Std.Usize) where
  merges last n := ok (decide (last = some n))
  merged _ n a := ok (.Ok (if n = 1#usize then 0x4000c4#u64 else if a = 0#i64 then 0x4000cb#u64 else 0x4000c8#u64),some n)
  twin := fun _ _ _ => fail .panic

def rows : List bald_elf_abi.Rela := [⟨3#u64,0x100000002#u64,(-4)#i64⟩,⟨8#u64,0x20000000a#u64,0#i64⟩,⟨16#u64,0x200000001#u64,3#i64⟩]
def relas : bald_reloc_records.Relocations := .Full (.from rows (by simp [rows]; scalar_tac))

theorem table (i : Std.Usize) (r) (at_ : rows[i.val]? = some r) : bald_reloc_records.Relocations.at relas i = ok r := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) (.from rows (by simp [rows]; scalar_tac)) i = ok (some r) := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get]
    rw [Slice.getElem?_Usize_eq,Slice.from_val,at_]
  simp only [bald_reloc_records.Relocations.at,relas,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,bind_ok,bind_tc_ok]
  rfl

theorem steady : Apply.Steady bald where
  shared := rfl
  gnu := rfl
  whole := rfl
  preempted := rfl
  routes := rfl
  tls := rfl
  live := rfl
  kept := rfl
  flip := rfl
  guard := by simp [bald,Slice.from_val,flags]

theorem marked {n : Std.U32} (which : n = 1#u32 ∨ n = 2#u32) (a : Std.I64) (w : Std.U64) (is : (if (UScalar.cast .Usize n : Std.Usize) = 1#usize then 0x4000c4#u64 else if a = 0#i64 then 0x4000cb#u64 else 0x4000c8#u64) = w) :
    Steps.Fragmented lookups (fun _ => True) bald n a w where
  flag := ⟨bald_input_types.symbol_flags.MERGE,by rw [show bald.symbol_flags.val = flags from Slice.from_val _ _]; rcases which with rfl | rfl <;> rfl,by decide +kernel⟩
  own := fun l _ => by
    by_cases same : l = some (UScalar.cast .Usize n)
    · exact .inl (by simp [lookups,same])
    refine .inr ⟨by simp [lookups,same],fun M => ⟨0#u64,?_⟩⟩
    have value : Slice.index_usize bald.values (UScalar.cast .Usize n) = ok 0#u64 := by
      have there : bald.values.val[n.val]? = some 0#u64 := by rw [show bald.values.val = [0#u64,0#u64,0#u64] from Slice.from_val _ _]; rcases which with rfl | rfl <;> rfl
      simp [Slice.index_usize,Apply.number,there]
    have flag : Slice.index_usize bald.symbol_flags (UScalar.cast .Usize n) = ok bald_input_types.symbol_flags.MERGE := by
      refine Apply.fetch _ _ _ ?_
      rw [Apply.number,show bald.symbol_flags.val = flags from Slice.from_val _ _]
      rcases which with rfl | rfl <;> rfl
    have on_ : (bald_input_types.symbol_flags.MERGE &&& bald_input_types.symbol_flags.MERGE != 0#u8) = true := by decide +kernel
    have off_ : (bald_input_types.symbol_flags.MERGE &&& bald_input_types.symbol_flags.DEFERRED != 0#u8) = false := by decide +kernel
    cases M <;> simp only [bald_output_apply_merge.symbol_value,bald_input_types.SymbolId.index,value,flag,on_,off_,lift,uncurry,bald_input_types.SymbolValue.get,bald_input_types.SymbolValue.ZERO,
      bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
  found := fun _ _ => ⟨_,trivial,by rw [← is]; rfl⟩

theorem one : (UScalar.cast .Usize (1#u32 : Std.U32) : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by simp)
theorem two : (UScalar.cast .Usize (2#u32 : Std.U32) : Std.Usize) ≠ 1#usize := fun e => by have := congrArg UScalar.val e; simp at this

theorem yo : Steps.Fragment lookups (fun _ => True) bald before.length ⟨3#u64,0x100000002#u64,(-4)#i64⟩ 2#u32 1#u32 3#usize 0x4000c4#u64 (.whole .relative 4 .signed) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,marked (.inl rfl) _ _ (by rw [ite_eq_left one]),by rw [show bald.values.val = [0#u64,0#u64,0#u64] from Slice.from_val _ _]; decide,Steps.fragment_finds steady _ _ _ (by decide) (by decide) (fun _ => ⟨rfl,rfl⟩),
    fun e => absurd e (by decide),by decide +kernel⟩
theorem hi : Steps.Fragment lookups (fun _ => True) bald before.length ⟨8#u64,0x20000000a#u64,0#i64⟩ 10#u32 2#u32 8#usize 0x4000cb#u64 (.whole .address 4 .unsigned) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,marked (.inr rfl) _ _ (by rw [ite_eq_right two]; rfl),by rw [show bald.values.val = [0#u64,0#u64,0#u64] from Slice.from_val _ _]; decide,Steps.fragment_finds steady _ _ _ (by decide) (by decide) (fun _ => ⟨rfl,rfl⟩),
    fun _ => ⟨rfl,rfl⟩,by decide +kernel⟩
theorem word : Steps.Fragment lookups (fun _ => True) bald before.length ⟨16#u64,0x200000001#u64,3#i64⟩ 1#u32 2#u32 16#usize 0x4000c8#u64 (.whole .address 8 .wrap) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,marked (.inr rfl) _ _ (by rw [ite_eq_right two]; rfl),by rw [show bald.values.val = [0#u64,0#u64,0#u64] from Slice.from_val _ _]; decide,Steps.fragment_finds steady _ _ _ (by decide) (by decide) (fun _ => ⟨rfl,rfl⟩),
    fun e => absurd e (by decide),by decide +kernel⟩

noncomputable def effect : Nat → Steps.Effect
  | 0 => Steps.Fragment.effect bald before 0 ⟨3#u64,0x100000002#u64,(-4)#i64⟩ 2#u32 1#u32 3#usize 0x4000c4#u64 (.whole .relative 4 .signed)
  | 1 => Steps.Fragment.effect bald before 1 ⟨8#u64,0x20000000a#u64,0#i64⟩ 10#u32 2#u32 8#usize 0x4000cb#u64 (.whole .address 4 .unsigned)
  | _ => Steps.Fragment.effect bald before 2 ⟨16#u64,0x200000001#u64,3#i64⟩ 1#u32 2#u32 16#usize 0x4000c8#u64 (.whole .address 8 .wrap)

theorem ranks : Steps.rank rows 0 = 0 ∧ Steps.rank rows 1 = 1 ∧ Steps.rank rows 2 = 2 := by decide +kernel

variable (M D I : Bool)

/-- The assumptions of `Steps.Fragment.handled` hold together, and those of `Steps.Fragment.decided`. -/
theorem merged_handled : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 0 ⟨3#u64,0x100000002#u64,(-4)#i64⟩ (effect 0) := by
  have := yo.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 0) steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks.1] at this; exact this
theorem merged_decided : Steps.Decided M D lookups bald relas before (fun _ => True) rows 1 rows[1] (Steps.Fragment.effect bald before (Steps.rank rows 1) ⟨8#u64,0x20000000a#u64,0#i64⟩ 10#u32 2#u32 8#usize 0x4000cb#u64 (.whole .address 4 .unsigned)) :=
  hi.decided speaks steady.toWhole rfl (by decide) rfl fun i is => table i _ (by rw [is]; rfl)

theorem each (j : Nat) (r) (at_ : rows[j]? = some r) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows j r (effect j) := by
  match j with
  | 0 => cases at_; exact merged_handled M D I
  | 1 =>
    cases at_
    have := hi.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 1) steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks.2.1] at this; exact this
  | 2 =>
    cases at_
    have := word.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 2) steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks.2.2] at this; exact this
  | j + 3 => simp [rows] at at_

theorem parts (j : Nat) (lt : j < 3) : (effect j).part = [(3,4),(8,4),(16,8)][j]! := by
  match j with
  | 0 | 1 | 2 => rfl
  | j + 3 => omega

theorem alone (j : Nat) (lt : j < 3) : Steps.behind rows effect j = false := by
  match j with
  | 0 | 1 | 2 => rfl
  | j + 3 => omega

theorem symbols : ∀ r ∈ rows, (Steps.row r).symbol = 1 ∧ r.r_addend = (-4)#i64 ∧ (Steps.row r).code = 2 ∨ (Steps.row r).symbol = 2 ∧ r.r_addend = 0#i64 ∧ (Steps.row r).code = 10 ∨
    (Steps.row r).symbol = 2 ∧ r.r_addend = 3#i64 ∧ (Steps.row r).code = 1 ∧ (Steps.row r).offset = 16 := by decide +kernel

/-- **The loop writes this section, and the claim accepts it** in the file of `MergedProgram`. -/
theorem merged_right : ∃ (c : Case) (l : Option Std.Usize) (u : Slice Std.U8), File.open c.bytes (some (0,0)) = .ok c.file ∧
    run M D I lookups bald none section_ relas 0#usize 3#usize = ok (.Ok false,l,u) ∧ u.val.map (·.val) = MergedProgram.loaded ∧ c.holds 0 0x4000b0 = true := by
  obtain ⟨f,opened,own,facts⟩ := MergedProgram.opens
  have there_ := MergedProgram.there own facts
  obtain ⟨l',u,_,run,size,fields,rest,right⟩ := Steps.program_section (ready := trivial) (M := M) (D := D) (I := I) (look := lookups) (Ready := fun _ => True) (l := none) (rs := rows) (first := 0#usize) (stop := 3#usize) rfl rfl table (fun j r at_ _ => .inr (each M D I j r at_))
    (fun j j' r r' a b _ _ _ _ ne q => by
      have la : j < 3 := (List.getElem?_eq_some_iff.mp a).1
      have lb : j' < 3 := (List.getElem?_eq_some_iff.mp b).1
      rw [parts j la,parts j' lb]
      unfold Steps.Outside
      match j,j' with
      | 0,0 | 1,1 | 2,2 => exact absurd rfl ne
      | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]; omega
      | j + 3,_ => omega
      | _,j' + 3 => omega) section_ (by unfold Apply.Roomy; rw [was,long]; scalar_tac) was
  have e (j : Nat) (r) (at_ : rows[j]? = some r) (some_ : Steps.loud r = true) : (effect j).holds u.val := fields j r at_ some_ (alone j (List.getElem?_eq_some_iff.mp at_).1)
  have w0 : ((u.val.drop 3).take 4).map (·.val) = [0x11,0,0,0] := (congrArg _ (e 0 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have w1 : ((u.val.drop 8).take 4).map (·.val) = [0xcb,0,0x40,0] := (congrArg _ (e 1 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have w2 : ((u.val.drop 16).take 8).map (·.val) = [0xc8,0,0x40,0,0,0,0,0] := (congrArg _ (e 2 _ rfl (by decide)).2.1).trans (by decide +kernel)
  have wide : u.val.length = 24 := size.trans long
  have is : u.val.map (·.val) = MergedProgram.loaded := by
    apply List.ext_getElem?
    intro q
    rw [List.getElem?_map]
    by_cases lt : q < 24
    case neg => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [MergedProgram.loaded]; omega)]; rfl
    by_cases a : 3 ≤ q ∧ q < 7
    · rw [StaysExample.read w0 a.1 a.2]; revert q; decide +kernel
    by_cases b : 8 ≤ q ∧ q < 12
    · rw [StaysExample.read w1 b.1 b.2]; clear a; revert q; decide +kernel
    by_cases c : 16 ≤ q ∧ q < 24
    · rw [StaysExample.read w2 c.1 c.2]; clear a b; revert q; decide +kernel
    rw [rest q fun j r at_ _ _ => by
      have lj : j < 3 := (List.getElem?_eq_some_iff.mp at_).1
      rw [parts j lj]
      unfold Steps.Outside
      match j with
      | 0 | 1 | 2 => simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]; omega
      | j + 3 => omega]
    have same : ∀ q < 24, q < 3 ∨ q = 7 ∨ 12 ≤ q ∧ q < 16 → (before[q]?).map (·.val) = MergedProgram.loaded[q]? := by decide +kernel
    exact same q lt (by omega)
  have is' := MergedProgram.data f
  -- Each symbol of the records is in the merged section.
  have gone {n : Std.U32} {w : Std.U64} (h : Steps.Valued lookups (fun _ => True) bald n w) {r : bald_elf_abi.Rela} (mem : r ∈ rows) (num : (Steps.row r).symbol = n.val) : False := by
    obtain ⟨f,flag,merge,_⟩ := h.flag
    rw [show bald.symbol_flags.val = flags from Slice.from_val _ _,← num] at flag
    rcases symbols r mem with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] at flag <;> cases flag <;> exact absurd merge (by decide +kernel)
  have borrowed {n : Std.U32} {w : Std.U64} (h : Steps.Library lookups (fun _ => True) bald n w) {r : bald_elf_abi.Rela} (mem : r ∈ rows) (num : (Steps.row r).symbol = n.val) : False := by
    obtain ⟨f,flag,merge,_⟩ := h.flag
    rw [show bald.symbol_flags.val = flags from Slice.from_val _ _,← num] at flag
    rcases symbols r mem with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] at flag <;> cases flag <;> exact absurd merge (by decide +kernel)
  have names : ∀ n < 3, MergedProgram.program.link.name (MergedProgram.program.link.key 0 n) ≠ Case.moduleBase := by decide +kernel
  have quiet : ¬∃ r ∈ rows, Case.threadCode (Steps.row r).code = true := by decide +kernel
  refine ⟨MergedProgram.case f,l',u,by rw [show (MergedProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,right (MergedProgram.case f) (fun _ => false) 0 176
    { rows := by rw [is']; decide +kernel, size := by rw [is']; rfl, data := fun q h => ?_, placed := by rw [is']; exact there_.placed, same := size, bytes := fun q h => ?_, fixed := ⟨fun _ => ⟨rfl,rfl⟩,fun _ => there_.kind⟩, shared := rfl, machine := there_.machine
      entries := by rw [there_.entries]; simp, writes := by rw [there_.writes]; simp, pointers := fun r mem one _ => ?_, fragments := fun r mem n w num frag => ?_
      moves := fun _ _ _ => there_.moves _, calls := fun r mem four => absurd (⟨r,mem,four⟩ : ∃ r ∈ rows, (Steps.row r).code = 4) (by decide +kernel), constant := fun which => absurd which (by decide +kernel)
      here := fun n w valued ⟨r,mem,_,_,num,_⟩ _ => (gone valued mem num).elim
      thread := fun ⟨_,_,_,_,r,mem,used,_⟩ => absurd ⟨r,mem,used⟩ quiet, inside := fun n w _ _ ⟨r,mem,used,_⟩ => absurd ⟨r,mem,used⟩ quiet
      block := fun n w valued is => absurd is (names n.val (by
        have := (List.getElem?_eq_some_iff.mp valued.value).1
        rwa [show bald.values.val = [0#u64,0#u64,0#u64] from Slice.from_val _ _] at this))
      words := fun n a _ ⟨r,mem,_,used⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [9,41,42,43].contains (Steps.row r).code = true) (by decide +kernel), threads := fun n a _ ⟨r,mem,_,used⟩ => absurd ⟨r,mem,used⟩ quiet
      filled := fun _ _ _ _ ⟨_,no,_⟩ => absurd no (by decide), sent := fun no => absurd no (by decide)
      entry := fun n a library _ ⟨r,mem,_,num⟩ => (borrowed library mem num).elim, named := fun n a library ⟨r,mem,_,num⟩ => (borrowed library mem num).elim
      together := fun r mem used => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [34,35,45].contains (Steps.row r).code = true) (by decide +kernel), call := fun j r r' at_ two => absurd (⟨r,List.mem_of_getElem? at_,two⟩ : ∃ r ∈ rows, Steps.pairs (Steps.row r).code = true) (by decide +kernel)
      within := fun used => absurd used (by decide +kernel) }⟩
  · have all : ∀ q < 24, some (Relr.Elf.bytes MergedProgram.code.data q) = (before[q]?).map (·.val) := by decide +kernel
    have := all q (h.trans_eq long)
    rw [List.getElem?_eq_getElem h] at this
    rw [is']; exact Option.some.inj this
  · rw [there_.bytes q ((h.trans_eq wide).trans_eq (by decide : 24 = MergedProgram.loaded.length))]
    simp only [← is,List.getElem_map]
  · rcases symbols r mem with ⟨_,_,e⟩ | ⟨_,_,e⟩ | ⟨e,a,_,o⟩
    · rw [e] at one; cases one
    · rw [e] at one; cases one
    · rw [e,o,show (Steps.row r).addend = r.r_addend.val from rfl,a]; exact there_.word
  · obtain ⟨_,_,found⟩ := frag.found none trivial
    have at_ : (if (UScalar.cast .Usize n : Std.Usize) = 1#usize then 0x4000c4#u64 else if r.r_addend = 0#i64 then 0x4000cb#u64 else 0x4000c8#u64) = w := by
      have := ParseRun.same found
      simpa using congrArg (fun x : core.result.Result Std.U64 anyhow.Error × Option Std.Usize => match x.1 with | .Ok w => w | .Err _ => 0#u64) this
    rcases symbols r mem with ⟨e,a,code⟩ | ⟨e,a,code⟩ | ⟨e,a,code,_⟩
    · obtain rfl : n = 1#u32 := UScalar.eq_of_val_eq (num.symm.trans e)
      rw [ite_eq_left one] at at_
      subst at_
      refine ⟨fun no => (by rw [code] at no; cases no),fun _ => ?_⟩
      have at_ : (Steps.row r).offset = 3 := by
        have all : ∀ r ∈ rows, (Steps.row r).code = 2 → (Steps.row r).offset = 3 := by decide +kernel
        exact all r mem code
      unfold FieldMeans.Reaches
      rw [is',at_,show (Steps.row r).addend = r.r_addend.val from rfl,a,ite_eq_right (by decide +kernel)]
      exact ⟨there_.moves _,by rw [e]; exact there_.yo _⟩
    · obtain rfl : n = 2#u32 := UScalar.eq_of_val_eq (num.symm.trans e)
      rw [ite_eq_right two,a] at at_
      subst at_
      refine ⟨fun _ => ?_,fun no => (by rw [code] at no; cases no)⟩
      rw [show (Steps.row r).addend = r.r_addend.val from rfl,a]; exact there_.hi
    · exact ⟨fun no => (by rw [code] at no; cases no),fun no => (by rw [code] at no; cases no)⟩

#print axioms merged_handled
#print axioms merged_decided
#print axioms merged_right
end MergedExample
