import WholeKinds
import MovedProgram
import FieldsExample
import ForeignFields

/-! `Steps.program_section` for the data of `MovedProgram`, which the loader can move: a word with an address, which the loader changes, and a distance. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace MovedExample
open SystemLink SystemLink.Meaning FieldsExample

/-- Foreign values without content. No section lost bytes. -/
inductive Loose
local instance (priority := high) : Foreign Loose := by constructor <;> exact Unit
local instance (priority := high) : ForeignCalls Loose := by
  constructor
  foreign_fn bald_layout_placement.Deletions.is_empty => fun _ => ok true
  all_goals intros; exact fail .panic

def before : List Std.U8 := List.replicate 16 0#u8
def section_ : Slice Std.U8 := .from before (by simp [before]; scalar_tac)
theorem was : section_.val = before := Slice.from_val _ _
theorem long : before.length = 16 := by decide

noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Loose) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Loose)) with
  arch := .X86_64, shared := false, pie := true, lld := false, unapplied := none}
def values : List Std.U64 := [0#u64,0xe8#u64]
noncomputable def bald : Section (σ := Loose) := {(by fill : Section (σ := Loose)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x1198#u64}
  layout := layout, src := section_, base := 0#usize, values := .from values (by simp [values]; scalar_tac), symbol_flags := .from [0#u8,0#u8] (by simp; scalar_tac), first_edit := 0xffffffffffffffff#u64
  shared_dyn := none, branch_routes := none, weak_calls := false, unallocated := false, tls_offsets := false, debug := none, deletions := none, jump_flip := none, direct_words := false}
def lookups : Lookups Unit := {merges := fun _ _ => ok false, merged := fun _ _ _ => fail .panic, twin := fun _ _ _ => fail .panic}

def rows : List bald_elf_abi.Rela := [⟨0#u64,0x100000001#u64,0#i64⟩,⟨8#u64,0x100000002#u64,0#i64⟩]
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
  guard := by simp [bald,Slice.from_val,values]

theorem known_f : Steps.Valued lookups (fun _ => True) bald 1#u32 0xe8#u64 where
  value := by rw [show bald.values.val = values from Slice.from_val _ _]; rfl
  flag := ⟨0#u8,by rw [show bald.symbol_flags.val = [0#u8,0#u8] from Slice.from_val _ _]; rfl,by decide +kernel,by decide +kernel⟩
  own := fun _ _ => rfl
  empty := fun e => absurd e (by decide)

theorem word : Steps.Pointer lookups (fun _ => True) bald before.length ⟨0#u64,0x100000001#u64,0#i64⟩ 1#u32 0#usize 0xe8#u64 false :=
  ⟨by decide,by decide,by decide,.own known_f,.inl (.inl rfl),by
    simp only [bald_output_apply_types.RelocationLayout.applied_symbolic_word,show bald.layout.unapplied = none from rfl,core.option.Option.is_some_and,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]⟩
theorem far : Steps.Plainfield lookups (fun _ => True) bald before.length ⟨8#u64,0x100000002#u64,0#i64⟩ 2#u32 1#u32 8#usize 0xe8#u64 (.whole .relative 4 .signed) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,known_f,fun which => absurd which (by decide),fun _ => by decide,by decide +kernel⟩

noncomputable def effect : Nat → Steps.Effect
  | 0 => Steps.Pointer.effect bald before 0 ⟨0#u64,0x100000001#u64,0#i64⟩ 1#u32 0#usize 0xe8#u64 false
  | _ => Steps.Plainfield.effect bald before 1 ⟨8#u64,0x100000002#u64,0#i64⟩ 2#u32 1#u32 8#usize 0xe8#u64 (.whole .relative 4 .signed)

theorem part_0 : (effect 0).part = (0,8) := rfl
theorem part_1 : (effect 1).part = (8,4) := rfl
theorem ranks : Steps.rank rows 0 = 0 ∧ Steps.rank rows 1 = 1 := by decide +kernel

/-- The assumptions of `Steps.Pointer.handled` hold together. -/
theorem word_handled (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 0 ⟨0#u64,0x100000001#u64,0#i64⟩ (effect 0) := by
  have := word.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 0) steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks.1] at this; exact this

theorem each (M D I : Bool) (j : Nat) (r) (at_ : rows[j]? = some r) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows j r (effect j) := by
  match j with
  | 0 => cases at_; exact word_handled M D I
  | 1 =>
    cases at_
    have := far.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 1) steady rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks.2] at this; exact this
  | j + 2 => simp [rows] at at_

theorem apart : ∀ j j' r r', rows[j]? = some r → rows[j']? = some r' → Steps.loud r = true → Steps.loud r' = true → Steps.behind rows effect j = false → Steps.behind rows effect j' = false → j ≠ j' → Steps.Apart (effect j).part (effect j').part := by
  intro j j' r r' a b _ _ _ _ ne q
  have la : j < 2 := (List.getElem?_eq_some_iff.mp a).1
  have lb : j' < 2 := (List.getElem?_eq_some_iff.mp b).1
  match j,j' with
  | 0,0 | 1,1 => exact absurd rfl ne
  | 0,1 => rw [part_0,part_1]; unfold Steps.Outside; dsimp only; omega
  | 1,0 => rw [part_0,part_1]; unfold Steps.Outside; dsimp only; omega
  | j + 2,_ => omega
  | _,j' + 2 => omega

theorem symbols : ∀ r ∈ rows, (Steps.row r).symbol = 1 := by decide +kernel

/-- **The loop writes this section, and the claim accepts it** in the file of `MovedProgram`. -/
theorem moved_right (M D I : Bool) : ∃ (c : Case) (u : Slice Std.U8), File.open c.bytes none = .ok c.file ∧
    run M D I lookups bald () section_ relas 0#usize 2#usize = ok (.Ok false,(),u) ∧ u.val.map (·.val) = MovedProgram.loaded ∧ c.holds 0 0x1198 = true := by
  obtain ⟨f,opened,own,facts⟩ := MovedProgram.opens
  have there_ := MovedProgram.there own facts
  obtain ⟨_,u,_,run,size,fields,rest,right⟩ := Steps.program_section (ready := trivial) (M := M) (D := D) (I := I) (look := lookups) (l := ()) (rs := rows) (first := 0#usize) (stop := 2#usize) rfl rfl table (fun j r at_ _ => .inr (each M D I j r at_)) apart section_
    (by unfold Apply.Roomy; rw [was,long]; scalar_tac) was
  have w1 : ((u.val.drop 0).take 8).map (·.val) = [0xe8,0,0,0,0,0,0,0] := (congrArg _ (fields 0 _ rfl (by decide) (by decide) rfl).2.1).trans (by decide +kernel)
  have w2 : ((u.val.drop 8).take 4).map (·.val) = [0x48,0xef,0xff,0xff] := (congrArg _ (fields 1 _ rfl (by decide) (by decide +kernel)).2.1).trans (by decide +kernel)
  have wide : u.val.length = 16 := size.trans long
  have read : ∀ {w : List Nat} {a n : Nat}, ((u.val.drop a).take n).map (·.val) = w → ∀ {q : Nat}, a ≤ q → q < a+n → (u.val[q]?).map (·.val) = w[q-a]? := by
    intro w a n is q low high
    rw [← is,List.getElem?_map,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
    rw [show a+(q-a) = q by omega]
  have is : u.val.map (·.val) = MovedProgram.loaded := by
    apply List.ext_getElem?
    intro q
    rw [List.getElem?_map]
    by_cases lt : q < 16
    case neg => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [MovedProgram.loaded]; omega)]; rfl
    by_cases a : q < 8
    · rw [read w1 (Nat.zero_le _) (by omega)]; revert q; decide +kernel
    by_cases b : q < 12
    · rw [read w2 (by omega) (by omega)]
      have all : ∀ q < 12, ¬q < 8 → ([0x48,0xef,0xff,0xff] : List Nat)[q-8]? = MovedProgram.loaded[q]? := by decide +kernel
      exact all q b a
    rw [rest q fun j r at_ _ _ => by
      have lj : j < 2 := (List.getElem?_eq_some_iff.mp at_).1
      match j with
      | 0 | 1 => simp only [part_0,part_1,Steps.Outside]; omega
      | j + 2 => omega]
    have same : ∀ q < 16, 12 ≤ q → (before[q]?).map (·.val) = MovedProgram.loaded[q]? := by decide +kernel
    exact same q lt (by omega)
  have here := MovedProgram.here f
  have is' := MovedProgram.data f
  have called : MovedProgram.program.link.name (MovedProgram.program.link.key 0 1) ≠ Case.moduleBase := by decide +kernel
  have moving : ¬(MovedProgram.case f).view.kind = 2 := by rw [there_.kind]; decide
  have filled : Steps.Filled (MovedProgram.case f) 0 ⟨0#u64,0x100000001#u64,0#i64⟩ := ⟨by decide,fun h => moving h.1⟩
  refine ⟨MovedProgram.case f,u,by rw [show (MovedProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,right (MovedProgram.case f) (fun _ => false) 0 0x198
    { rows := by rw [is']; decide +kernel, size := by rw [is']; rfl, data := fun q h => ?_, placed := by rw [is']; exact there_.placed, same := size, bytes := fun q h => ?_, machine := there_.machine
      fixed := ⟨fun two => absurd two moving,fun no => absurd no (by decide)⟩, shared := rfl
      entries := fun e mem => ?_, writes := fun w mem => ?_, pointers := fun r mem one => ?_, moves := fun r mem _ => ?_, calls := fun r mem four => absurd (⟨r,mem,four⟩ : ∃ r ∈ rows, (Steps.row r).code = 4) (by decide +kernel)
      constant := fun which => absurd which (by decide +kernel), here := fun n w valued used _ => ?_
      thread := fun h => (by obtain ⟨_,_,_,_,r,mem,used,_⟩ := h; exact absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)), inside := fun n w _ _ ⟨r,mem,used,_⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)
      block := fun n w valued is => ?_, words := fun n a _ ⟨r,mem,_,used⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [9,41,42,43].contains (Steps.row r).code = true) (by decide +kernel)
      threads := fun n a _ ⟨r,mem,_,used⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)
      fragments := fun _ _ _ _ _ frag => absurd (frag.found () trivial).choose_spec.2 (by simp [lookups])
      filled := fun _ _ _ _ ⟨_,no,_⟩ => absurd no (by decide), sent := fun no => absurd no (by decide)
      entry := fun n a library some_ _ => absurd (library.none rfl) some_, named := fun n a _ ⟨r,mem,used,_⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)
      together := fun r mem used => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [34,35,45].contains (Steps.row r).code = true) (by decide +kernel), call := fun j r r' at_ two => absurd (⟨r,List.mem_of_getElem? at_,two⟩ : ∃ r ∈ rows, Steps.pairs (Steps.row r).code = true) (by decide +kernel), within := fun used => absurd used (by decide +kernel) }⟩
  · have all : ∀ q < 16, some (Relr.Elf.bytes MovedProgram.table.data q) = (before[q]?).map (·.val) := by decide +kernel
    have := all q (h.trans_eq long)
    rw [List.getElem?_eq_getElem h] at this
    rw [is']; exact Option.some.inj this
  · rw [there_.bytes q ((h.trans_eq wide).trans_eq (by decide : 16 = MovedProgram.loaded.length))]
    simp only [← is,List.getElem_map]
  · rw [there_.writes,List.mem_singleton] at mem
    exact .inr (.inr ⟨0,_,rfl,filled,by rw [mem]; rfl,by rw [mem]⟩)
  · rw [there_.entries,List.mem_singleton] at mem
    exact .inr (.inr ⟨0,_,rfl,filled,by rw [mem]; rfl⟩)
  · have only_ : ∀ r ∈ rows, (Steps.row r).code = 1 → (Steps.row r).offset = 0 ∧ (Steps.row r).addend = 0 := by decide +kernel
    obtain ⟨offset,addend⟩ := only_ r mem one
    rw [symbols r mem,offset,addend]
    exact fun _ => FieldPlaces.points (site := 0x1198) (addend := 0) here (by decide) (.inr ⟨there_.word,.inl ⟨0,2,0,MovedProgram.place_f⟩⟩)
  · obtain ⟨r,mem,_,_,symbol,_⟩ := used
    have num : n.val = 1 := symbol.symm.trans (symbols r mem)
    have value := valued.value
    rw [show bald.values.val = values from Slice.from_val _ _,num] at value
    cases value
    rw [num]; exact here
  · rw [symbols r mem]; exact FieldPlaces.mobile_inside MovedProgram.place_f
  · have value := valued.value
    rw [show bald.values.val = values from Slice.from_val _ _] at value
    match h : n.val with
    | 0 => rw [h] at is; exact absurd is (show MovedProgram.program.link.name (MovedProgram.program.link.key 0 0) ≠ Case.moduleBase by decide +kernel)
    | 1 => rw [h] at is; exact absurd is called
    | k + 2 => rw [h] at value; simp [values] at value

#print axioms word_handled
#print axioms moved_right
end MovedExample
