import WholeStops
import PlainProgram
import FieldsExample
import ForeignFields

/-! `Steps.program_section` for the code of `PlainProgram`: a call, a distance, a number and a word, with a record of type 0 between them. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace StaticExample
open SystemLink SystemLink.Meaning FieldsExample

/-- Foreign values without content. Errors have a text. No section lost bytes, and nothing is wrong with the record of type 0. -/
inductive Still
local instance (priority := high) : Foreign Still := by constructor <;> exact Unit
local instance (priority := high) : ForeignCalls Still := by
  constructor
  foreign_fn bald_layout_placement.Deletions.is_empty => fun _ => ok true
  foreign_fn bald_reloc_recovery.preflight.none => fun _ _ _ _ => ok (.Ok ())
  foreign_fn bald_output_apply_x86_64_errors.located_reloc_err => fun _ _ _ _ _ _ => ok ()
  foreign_fn bald_output_apply_errors.reloc_err => fun _ _ _ _ => ok ()
  all_goals intros; exact fail .panic

theorem speaks : Apply.Speaks Still := ⟨fun _ _ _ _ _ _ => ⟨(),rfl⟩,fun _ _ _ _ => ⟨(),rfl⟩⟩

def before : List Std.U8 := PlainProgram.text.map Apply.byte
def section_ : Slice Std.U8 := .from before (by simp [before,PlainProgram.text]; scalar_tac)
theorem was : section_.val = before := Slice.from_val _ _

noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Still) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Still)) with
  arch := .X86_64, shared := false, pie := false, lld := false, unapplied := none}
/-- The addresses of the symbols. -/
def values : List Std.U64 := [0#u64,0x4000b0#u64,0x4000d0#u64]
noncomputable def bald : Section (σ := Still) := {(by fill : Section (σ := Still)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x4000b0#u64}
  layout := layout, src := section_, base := 0#usize, values := .from values (by simp [values]; scalar_tac), symbol_flags := .from [0#u8,0#u8,0#u8] (by simp; scalar_tac), first_edit := 0xffffffffffffffff#u64
  shared_dyn := none, branch_routes := none, weak_calls := false, unallocated := false, tls_offsets := false, debug := none, deletions := none, jump_flip := none, direct_words := false}
def lookups : Lookups Unit := {merges := fun _ _ => ok false, merged := fun _ _ _ => fail .panic, twin := fun _ _ _ => fail .panic}

def rows : List bald_elf_abi.Rela := [⟨5#u64,0x100000004#u64,(-4)#i64⟩,⟨0#u64,0#u64,0#i64⟩,⟨12#u64,0x200000002#u64,(-4)#i64⟩,⟨17#u64,0x20000000a#u64,0#i64⟩,⟨24#u64,0x100000001#u64,0#i64⟩]
def relas : bald_reloc_records.Relocations := .Full (.from rows (by simp [rows]; scalar_tac))

theorem table (i : Std.Usize) (r) (at_ : rows[i.val]? = some r) : bald_reloc_records.Relocations.at relas i = ok r := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) (.from rows (by simp [rows]; scalar_tac)) i = ok (some r) := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get]
    rw [Slice.getElem?_Usize_eq,Slice.from_val,at_]
  simp only [bald_reloc_records.Relocations.at,relas,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,bind_ok,bind_tc_ok]
  rfl

theorem settled : Apply.Settled bald where
  shared := rfl
  pie := rfl
  gnu := rfl
  unapplied := rfl
  whole := rfl
  preempted := rfl
  routes := rfl
  weak := rfl
  tls := rfl
  live := rfl
  kept := rfl
  flip := rfl
  guard := by simp [bald,Slice.from_val,values]

theorem symbol {n : Std.U32} {w : Std.U64} (value : values[n.val]? = some w) (some_ : w ≠ 0#u64) (low : n.val < 3) : Steps.Valued lookups (fun _ => True) bald n w where
  value := by rw [show bald.values.val = values from Slice.from_val _ _]; exact value
  flag := by
    refine ⟨0#u8,?_,by decide +kernel,by decide +kernel⟩
    rw [show bald.symbol_flags.val = [0#u8,0#u8,0#u8] from Slice.from_val _ _]
    have : ∀ k < 3, ([0#u8,0#u8,0#u8] : List Std.U8)[k]? = some 0#u8 := by decide
    exact this _ low
  own := fun _ _ => rfl
  empty := fun e => absurd e some_

/-- The four fields. -/
theorem call : Steps.Plainfield lookups (fun _ => True) bald before.length ⟨5#u64,0x100000004#u64,(-4)#i64⟩ 4#u32 1#u32 5#usize 0x4000b0#u64 (.whole .branch 4 .signed) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,symbol rfl (by decide) (by decide),fun _ => ⟨rfl,rfl⟩,fun _ => by decide,by decide +kernel⟩
theorem far : Steps.Plainfield lookups (fun _ => True) bald before.length ⟨12#u64,0x200000002#u64,(-4)#i64⟩ 2#u32 2#u32 12#usize 0x4000d0#u64 (.whole .relative 4 .signed) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,symbol rfl (by decide) (by decide),fun _ => ⟨rfl,rfl⟩,fun _ => by decide,by decide +kernel⟩
theorem number : Steps.Plainfield lookups (fun _ => True) bald before.length ⟨17#u64,0x20000000a#u64,0#i64⟩ 10#u32 2#u32 17#usize 0x4000d0#u64 (.whole .address 4 .unsigned) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,symbol rfl (by decide) (by decide),fun _ => ⟨rfl,rfl⟩,fun _ => by decide,by decide +kernel⟩

theorem word : Steps.Plainfield lookups (fun _ => True) bald before.length ⟨24#u64,0x100000001#u64,0#i64⟩ 1#u32 1#u32 24#usize 0x4000b0#u64 (.whole .address 8 .wrap) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,symbol rfl (by decide) (by decide),fun _ => ⟨rfl,rfl⟩,fun _ => by decide,by decide +kernel⟩

/-- The effects of the records. The second one has none. -/
noncomputable def effect : Nat → Steps.Effect
  | 0 => Steps.Plainfield.effect bald before 0 ⟨5#u64,0x100000004#u64,(-4)#i64⟩ 4#u32 1#u32 5#usize 0x4000b0#u64 (.whole .branch 4 .signed)
  | 2 => Steps.Plainfield.effect bald before 1 ⟨12#u64,0x200000002#u64,(-4)#i64⟩ 2#u32 2#u32 12#usize 0x4000d0#u64 (.whole .relative 4 .signed)
  | 3 => Steps.Plainfield.effect bald before 2 ⟨17#u64,0x20000000a#u64,0#i64⟩ 10#u32 2#u32 17#usize 0x4000d0#u64 (.whole .address 4 .unsigned)
  | 4 => Steps.Plainfield.effect bald before 3 ⟨24#u64,0x100000001#u64,0#i64⟩ 1#u32 1#u32 24#usize 0x4000b0#u64 (.whole .address 8 .wrap)
  | _ => ⟨0,false,(0,0),fun _ => True⟩

theorem ranks : Steps.rank rows 0 = 0 ∧ Steps.rank rows 2 = 1 ∧ Steps.rank rows 3 = 2 ∧ Steps.rank rows 4 = 3 := by decide +kernel

theorem call_handled (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 0 ⟨5#u64,0x100000004#u64,(-4)#i64⟩ (effect 0) := by
  have := call.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 0) settled.steady rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks.1] at this; exact this

theorem each (M D I : Bool) (j : Nat) (r) (at_ : rows[j]? = some r) (_ : Steps.behind rows effect j = false) : Apply.Quiet bald r before.length ∧ Steps.loud r = false ∨ Steps.Handled M D I lookups bald relas before (fun _ => True) rows j r (effect j) := by
  match j with
  | 0 => cases at_; exact .inr (call_handled M D I)
  | 1 =>
    cases at_
    have record : Apply.Record bald ⟨0#u64,0#u64,0#i64⟩ 0#u32 0#u32 0#usize := Steps.record_of rfl (by decide) (by decide)
    refine .inl ⟨⟨record.type.trans (by simp [bald_elf_types.R_X86_64_NONE]),⟨0#u32,record.symbol,.inr rfl⟩,?_,.inl (by decide)⟩,by decide⟩
    rw [record.offset]; decide
  | 2 =>
    cases at_
    have := far.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 2) settled.steady rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks.2.1] at this; exact .inr this
  | 3 =>
    cases at_
    have := number.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 3) settled.steady rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks.2.2.1] at this; exact .inr this
  | 4 =>
    cases at_
    have := word.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 4) settled.steady rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks.2.2.2] at this; exact .inr this
  | j + 5 => simp [rows] at at_

/-- Bytes in a part of a section, by their numbers. -/
theorem read {l : List Std.U8} {w : List Nat} {a n : Nat} (is : ((l.drop a).take n).map (·.val) = w) {q : Nat} (low : a ≤ q) (high : q < a+n) : (l[q]?).map (·.val) = w[q-a]? := by
  rw [← is,List.getElem?_map,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  congr 2; omega

theorem spans (j : Nat) (lt : j < 5) : (effect j).part = [(5,4),(0,0),(12,4),(17,4),(24,8)][j]! := by
  match j with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | j + 5 => omega

theorem calls_four : ∀ r ∈ rows, (Steps.row r).code = 4 → (Steps.row r).addend = -4 := by decide +kernel

theorem words_f : ∀ r ∈ rows, (Steps.row r).code = 1 → (Steps.row r).symbol = 1 := by decide +kernel
theorem names : ∀ n < 3, PlainProgram.program.link.name (PlainProgram.program.link.key 0 n) ≠ Case.moduleBase := by decide +kernel
theorem valued_low {n : Std.U32} {w : Std.U64} (h : Steps.Valued lookups (fun _ => True) bald n w) : n.val < 3 := by
  have value := h.value
  rw [show bald.values.val = values from Slice.from_val _ _] at value
  exact (List.getElem?_eq_some_iff.mp value).1

/-- **The loop writes this section, and the claim accepts it** in the file of `PlainProgram`. -/
theorem code_right (M D I : Bool) : ∃ (c : Case) (u : Slice Std.U8), File.open c.bytes (some (0,0)) = .ok c.file ∧
    run M D I lookups bald () section_ relas 0#usize 5#usize = ok (.Ok false,(),u) ∧ u.val.map (·.val) = PlainProgram.loaded ∧ c.holds 0 0x4000b0 = true := by
  obtain ⟨f,opened,own,facts⟩ := PlainProgram.opens
  have there_ := PlainProgram.there own facts
  have small : before.length = 32 := by decide
  have apart : ∀ j j' r r', rows[j]? = some r → rows[j']? = some r' → Steps.loud r = true → Steps.loud r' = true → Steps.behind rows effect j = false → Steps.behind rows effect j' = false → j ≠ j' → Steps.Apart (effect j).part (effect j').part := by
    intro j j' r r' a b _ _ _ _ ne q
    have la : j < 5 := (List.getElem?_eq_some_iff.mp a).1
    have lb : j' < 5 := (List.getElem?_eq_some_iff.mp b).1
    rw [spans j la,spans j' lb]
    unfold Steps.Outside
    match j,j' with
    | 0,0 | 1,1 | 2,2 | 3,3 | 4,4 => exact absurd rfl ne
    | 0,1 | 0,2 | 0,3 | 1,0 | 1,2 | 1,3 | 2,0 | 2,1 | 2,3 | 3,0 | 3,1 | 3,2 | 0,4 | 1,4 | 2,4 | 3,4 | 4,0 | 4,1 | 4,2 | 4,3 => simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]; omega
    | j + 5,_ => omega
    | _,j' + 5 => omega
  obtain ⟨_,u,_,run,size,fields,rest,right⟩ := Steps.program_section (ready := trivial) (M := M) (D := D) (I := I) (look := lookups) (l := ()) (rs := rows) (first := 0#usize) (stop := 5#usize) rfl rfl table (each M D I) apart section_
    (by unfold Apply.Roomy; rw [was,small]; scalar_tac) was
  have w1 : ((u.val.drop 5).take 4).map (·.val) = [0xf7,0xff,0xff,0xff] := (congrArg _ (fields 0 _ rfl (by decide) (by decide)).2.1).trans (by decide +kernel)
  have w2 : ((u.val.drop 12).take 4).map (·.val) = [16,0,0,0] := (congrArg _ (fields 2 _ rfl (by decide) (by decide)).2.1).trans (by decide +kernel)
  have w3 : ((u.val.drop 17).take 4).map (·.val) = [0xd0,0,0x40,0] := (congrArg _ (fields 3 _ rfl (by decide) (by decide)).2.1).trans (by decide +kernel)
  have w4 : ((u.val.drop 24).take 8).map (·.val) = [0xb0,0,0x40,0,0,0,0,0] := (congrArg _ (fields 4 _ rfl (by decide) (by decide)).2.1).trans (by decide +kernel)
  have long : u.val.length = 32 := size.trans small
  have is : u.val.map (·.val) = PlainProgram.loaded := by
    apply List.ext_getElem?
    intro q
    rw [List.getElem?_map]
    by_cases lt : q < 32
    case neg => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [PlainProgram.loaded]; omega)]; rfl
    by_cases a : 5 ≤ q ∧ q < 9
    · rw [read w1 a.1 a.2]; revert q; decide +kernel
    by_cases b : 12 ≤ q ∧ q < 16
    · rw [read w2 b.1 b.2]; clear a; revert q; decide +kernel
    by_cases c : 17 ≤ q ∧ q < 21
    · rw [read w3 c.1 c.2]; clear a b; revert q; decide +kernel
    by_cases d : 24 ≤ q ∧ q < 32
    · rw [read w4 d.1 d.2]; clear a b c; revert q; decide +kernel
    rw [rest q fun j r at_ _ _ => by
      have lj : j < 5 := (List.getElem?_eq_some_iff.mp at_).1
      rw [spans j lj]
      unfold Steps.Outside
      match j with
      | 0 | 2 | 3 | 4 => simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]; omega
      | 1 => exact .inr (Nat.zero_le _)
      | j + 5 => omega]
    have same : ∀ q < 32, q < 5 ∨ 9 ≤ q ∧ q < 12 ∨ q = 16 ∨ 21 ≤ q ∧ q < 24 → (before[q]?).map (·.val) = PlainProgram.loaded[q]? := by decide +kernel
    exact same q lt (by omega)
  refine ⟨PlainProgram.case f,u,by rw [show (PlainProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,?_⟩
  have holds := right (PlainProgram.case f) (fun _ => false) 0 176
  have is' := PlainProgram.data f
  refine holds { rows := by rw [is']; decide +kernel, size := by rw [is']; rfl, data := fun q h => ?_, placed := by rw [is']; exact there_.placed, same := size, bytes := fun q h => ?_, fixed := ⟨fun _ => ⟨rfl,rfl⟩,fun _ => there_.kind⟩, shared := rfl, machine := there_.machine
                 entries := by rw [there_.entries]; simp, writes := by rw [there_.writes]; simp, pointers := fun r mem one other => ?_,
                 moves := fun _ _ _ => FieldPlaces.mobile there_.kind, calls := fun r mem four => ⟨.inl (FieldPlaces.mobile there_.kind),fun _ _ _ _ => calls_four r mem four⟩, constant := fun which => absurd which (by decide +kernel), here := fun n w valued used _ => ?_
                 thread := fun h => (by obtain ⟨_,_,_,_,r,mem,used,_⟩ := h; exact absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)), inside := fun n w _ _ ⟨r,mem,used,_⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)
                 block := fun n w valued is => absurd is (names n.val (valued_low valued)), words := fun n a _ ⟨r,mem,_,used⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [9,41,42,43].contains (Steps.row r).code = true) (by decide +kernel), threads := fun n a _ ⟨r,mem,_,used⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)
                 fragments := fun _ _ _ _ _ frag => absurd (frag.found () trivial).choose_spec.2 (by simp [lookups])
                 filled := fun _ _ _ _ ⟨_,no,_⟩ => absurd no (by decide), sent := fun no => absurd no (by decide)
                 entry := fun n a library some_ _ => absurd (library.none rfl) some_, named := fun n a _ ⟨r,mem,used,_⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)
                 together := fun r mem used => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [34,35,45].contains (Steps.row r).code = true) (by decide +kernel), call := fun j r r' at_ two => absurd (⟨r,List.mem_of_getElem? at_,two⟩ : ∃ r ∈ rows, Steps.pairs (Steps.row r).code = true) (by decide +kernel)
                 within := fun used => absurd used (by decide +kernel) }
  · have all : ∀ q < 32, some (Relr.Elf.bytes PlainProgram.code.data q) = (before[q]?).map (·.val) := by decide +kernel
    have := all q (h.trans_eq small)
    rw [List.getElem?_eq_getElem h] at this
    rw [is']; exact Option.some.inj this
  · rw [there_.bytes q ((h.trans_eq long).trans_eq (by decide : 32 = PlainProgram.loaded.length))]
    simp only [← is,List.getElem_map]
  · exfalso
    have symbol := words_f r mem one
    rcases other with filled | ⟨n,a,num,library | frag⟩
    · exact filled.2 ⟨there_.kind,by rw [symbol]; exact ⟨_,(PlainProgram.here f).1⟩⟩
    · have value := library.value
      rw [show bald.values.val = values from Slice.from_val _ _,← num,symbol] at value
      cases value
    · exact absurd (frag.found () trivial).choose_spec.2 (by simp [lookups])
  · have value := valued.value
    rw [show bald.values.val = values from Slice.from_val _ _] at value
    obtain ⟨one,two⟩ := PlainProgram.here f
    match h : n.val with
    | 0 => rw [h] at value; cases value; exact absurd (⟨_,used.choose_spec.1,used.choose_spec.2.1,used.choose_spec.2.2.2.1.trans h⟩ : ∃ r ∈ rows, Steps.loud r = true ∧ (Steps.row r).symbol = 0) (by decide +kernel)
    | 1 => rw [h] at value; cases value; exact one
    | 2 => rw [h] at value; cases value; exact two
    | k + 3 => rw [h] at value; simp [values] at value

/-- The assumptions for fields whose value may not fit hold together, too. -/
theorem call_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 0 rows[0] (Steps.Plainfield.effect bald before (Steps.rank rows 0) ⟨5#u64,0x100000004#u64,(-4)#i64⟩ 4#u32 1#u32 5#usize 0x4000b0#u64 (.whole .branch 4 .signed)) :=
  call.decided speaks settled.steady rfl (by decide) rfl fun i is => table i _ (by rw [is]; rfl)

#print axioms call_handled
#print axioms code_right
#print axioms call_decided
end StaticExample
