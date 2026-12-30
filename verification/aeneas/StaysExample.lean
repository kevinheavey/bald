import WholeStops
import KeptProgram
import FieldsExample
import ForeignFields

/-! `Steps.program_section` for the code of `KeptProgram`, which was linked without relaxation: two loads keep their words of the GOT, and the weak function `g`, whose address one of them is for, is missing. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace StaysExample
open SystemLink SystemLink.Meaning FieldsExample

/-- Foreign values without content. Errors have a text. No section lost bytes, no field waits for an import, and the GOT has the words of its two names one after the other. -/
inductive Tabled
local instance (priority := high) : Foreign Tabled := by constructor <;> exact Unit
local instance (priority := high) : ForeignCalls Tabled := by
  constructor
  foreign_fn bald_layout_placement.Deletions.is_empty => fun _ => ok true
  foreign_fn bald_output_apply_routing.forced_import_field => fun _ _ _ _ _ _ => ok false
  foreign_fn bald_got_types.GotTable.global_addr_offset => fun _ g _ => ok (some (if (g : Std.U32) = 0#u32 then 0#u64 else 8#u64))
  foreign_fn bald_output_apply_x86_64_errors.located_reloc_err => fun _ _ _ _ _ _ => ok ()
  foreign_fn bald_output_apply_errors.reloc_err => fun _ _ _ _ => ok ()
  all_goals intros; exact fail .panic

theorem speaks : Apply.Speaks Tabled := ⟨fun _ _ _ _ _ _ => ⟨(),rfl⟩,fun _ _ _ _ => ⟨(),rfl⟩⟩

def before : List Std.U8 := KeptProgram.text.map Apply.byte
def section_ : Slice Std.U8 := .from before (by simp [before,KeptProgram.text]; scalar_tac)
theorem was : section_.val = before := Slice.from_val _ _
theorem long : before.length = 32 := by decide

/-- `f` and `g` are the first two names of the program. -/
def numbers : List bald_input_types.GlobalId := [(0#u32 : Std.U32),(1#u32 : Std.U32)]
noncomputable def object : bald_input_types.ObjectFile := {(by fill : bald_input_types.ObjectFile) with symbols := .from [by fill,by fill,by fill] (by simp; scalar_tac), first_global := 1#usize, elf32 := false}
noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Tabled) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Tabled)) with
  arch := .X86_64, shared := false, pie := false, lld := false, unapplied := none, dynamic := none, x86_relax := false, got_addr := 0x4000d0#u64}
def values : List Std.U64 := [0#u64,0x4000b0#u64,0#u64]
noncomputable def resolution : bald_resolve_types.Resolution (σ := Tabled) :=
  {(by fill : bald_resolve_types.Resolution (σ := Tabled)) with file_globals := .from [.from numbers (by simp [numbers]; scalar_tac)] (by simp; scalar_tac)}
noncomputable def bald : Section (σ := Tabled) := {(by fill : Section (σ := Tabled)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x4000b0#u64, «section» := {(by fill : bald_input_types.InputSectionId) with file := (0#u32 : Std.U32)}}
  obj := object, resolution := resolution, layout := layout, src := section_, base := 0#usize, values := .from values (by simp [values]; scalar_tac), symbol_flags := .from [0#u8,0#u8,0#u8] (by simp; scalar_tac)
  shared_dyn := none, branch_routes := none, weak_calls := false, unallocated := false, tls_offsets := false, debug := none, deletions := none, jump_flip := none, direct_words := false}
def lookups : Lookups Unit := {merges := fun _ _ => ok false, merged := fun _ _ _ => fail .panic, twin := fun _ _ _ => fail .panic}

def rows : List bald_elf_abi.Rela := [⟨7#u64,0x10000002a#u64,(-4)#i64⟩,⟨14#u64,0x20000002a#u64,(-4)#i64⟩,⟨19#u64,0x200000004#u64,(-4)#i64⟩]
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

theorem flag {n : Std.U32} (low : n.val < 3) : bald.symbol_flags.val[n.val]? = some 0#u8 := by
  rw [show bald.symbol_flags.val = [0#u8,0#u8,0#u8] from Slice.from_val _ _]
  have : ∀ k < 3, ([0#u8,0#u8,0#u8] : List Std.U8)[k]? = some 0#u8 := by decide
  exact this _ low

theorem number_zero : (UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by simp)

/-- The names that the only file uses. -/
theorem files : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_input_types.GlobalId)) resolution.file_globals 0#usize = ok (Slice.from numbers (by simp [numbers]; scalar_tac)) := by
  simp [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize,resolution]
  rfl

theorem known_f : Steps.Valued lookups (fun _ => True) bald 1#u32 0x4000b0#u64 where
  value := by rw [show bald.values.val = values from Slice.from_val _ _]; rfl
  flag := ⟨0#u8,flag (by decide),by decide +kernel,by decide +kernel⟩
  own := fun _ _ => rfl
  empty := fun e => absurd e (by decide)

/-- Bald's table has no address for `g`, and nobody expects one. -/
theorem missing_g : Steps.Valued lookups (fun _ => True) bald 2#u32 0#u64 where
  value := by rw [show bald.values.val = values from Slice.from_val _ _]; rfl
  flag := ⟨0#u8,flag (by decide),by decide +kernel,by decide +kernel⟩
  own := fun _ _ => rfl
  empty := fun _ => {
    flag := ⟨0#u8,flag (by decide),by decide +kernel⟩, forced := fun _ => rfl, weak := fun _ => rfl
    call := by
      have first : Usize.checked_sub (UScalar.cast .Usize (2#u32 : Std.U32)) object.first_global = some 1#usize := by
        have := Usize.checked_sub_bv_spec (UScalar.cast .Usize (2#u32 : Std.U32)) object.first_global
        cases e : Usize.checked_sub (UScalar.cast .Usize (2#u32 : Std.U32)) object.first_global with
        | none => rw [e] at this; simp [object] at this
        | some z =>
          rw [e] at this
          congr 1
          apply UScalar.eq_of_val_eq
          have := this.2.1
          simp [object] at this ⊢; omega
      have got_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId) (Slice.from numbers (by simp [numbers]; scalar_tac)) 1#usize = ok (some (1#u32 : Std.U32)) := by
        simp [core.slice.Slice.get,core.slice.index.Usize.get,Slice.from_val,numbers]
      simp only [bald_output_apply_routing.plt_address,bald,first,lift,core.option.Try.branch,bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,number_zero,files,got_,
        show layout.dynamic = none from rfl,core.option.Option.as_ref,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok] }

variable {n : Std.U32} {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize} {v b : Std.I64}

/-- Bald looks the word up by the symbol's number. -/
theorem target_is {target : bald_input_types.InputSymbolId} (h : Apply.Named (Apply.input bald r t n k v b) target) : target.file = (0#u32 : Std.U32) ∧ target.sym = n := by
  obtain ⟨file,sym,part,small,new⟩ := h
  cases ParseRun.same new
  have at_ : ok (0#u32 : Std.U32) = ok file := part
  exact ⟨(ParseRun.same at_).symm,Steps.symbol_back small⟩

theorem offset_is (which : n = 1#u32 ∨ n = 2#u32) : bald_output_apply_routing.got_addr_offset object resolution layout ⟨(0#u32 : Std.U32),n⟩ = ok (.Ok (if n = 1#u32 then 0#u64 else 8#u64)) := by
  have go {m : Std.Usize} (is : (UScalar.cast .Usize n : Std.Usize) = m) {q : Std.Usize} (before_ : q.val+1 = m.val) {g : bald_input_types.GlobalId}
      (read : Slice.index_usize (Slice.from numbers (by simp [numbers]; scalar_tac)) q = ok g) {o : Std.U64} (word : bald_got_types.GotTable.global_addr_offset layout.got g layout.got_addr_off_global = ok (some o)) :
      bald_output_apply_routing.got_addr_offset object resolution layout ⟨(0#u32 : Std.U32),n⟩ = ok (.Ok o) := by
    obtain ⟨q',less,less_w,is_q⟩ := Straight.minusSize m 1#usize (by change 1 ≤ m.val; omega)
    obtain rfl : q' = q := UScalar.eq_of_val_eq (by have : q'.val = m.val-1 := is_q; omega)
    have enough : (m ≥ 1#usize) = True := by simp only [eq_iff_iff,iff_true]; change 1 ≤ m.val; omega
    simp only [bald_output_apply_routing.got_addr_offset,bald_input_types.SymbolId.index,bald_input_types.FileId.index,is,show object.first_global = 1#usize from rfl,enough,number_zero,files,lift,less,less_w,read,word,bind_ok,bind_tc_ok,ite_true]
  rcases which with rfl | rfl
  · exact go (q := 0#usize) (UScalar.eq_of_val_eq (by simp) : _ = 1#usize) (by simp) (g := (0#u32 : Std.U32)) (by simp [Slice.index_usize,Slice.from_val,numbers]) rfl
  · exact go (q := 1#usize) (UScalar.eq_of_val_eq (by simp) : _ = 2#usize) (by simp) (g := (1#u32 : Std.U32)) (by simp [Slice.index_usize,Slice.from_val,numbers]) rfl

/-- The word for the symbol is behind those of the names before it. -/
theorem slot (which : n = 1#u32 ∨ n = 2#u32) (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (v b : Std.I64) : Apply.Slotted (Apply.input bald r t n k v b) (0x4000c8+8*n.val) := by
  obtain ⟨target,named⟩ := Apply.named_symbol (S := bald) r t n k v b
  obtain ⟨file,sym⟩ := target_is named
  refine ⟨target,if n = 1#u32 then 0#u64 else 8#u64,named,?_,?_⟩
  · rw [show target = ⟨(0#u32 : Std.U32),n⟩ by cases target; cases file; cases sym; rfl]; exact offset_is which
  · rcases which with rfl | rfl <;> exact Apply.Is.unsigned _

theorem slot_only {a : Nat} (which : n = 1#u32 ∨ n = 2#u32) (h : Steps.Word bald n a) : a = 0x4000c8+8*n.val := by
  obtain ⟨small,r,t,k,v,b,target,q,named,found,at_⟩ := h
  obtain ⟨file,sym⟩ := target_is named
  rw [show target = ⟨(0#u32 : Std.U32),n⟩ by cases target; cases file; cases sym; rfl] at found
  have := (offset_is which).symm.trans found
  cases ParseRun.same this
  have two : (BitVec.ofInt 64 ((0x4000c8+8*n.val : Nat) : Int)) = BitVec.ofInt 64 (a : Int) := by
    rw [← show _ = BitVec.ofInt 64 (a : Int) from at_]
    rcases which with rfl | rfl <;> rfl
  have := congrArg BitVec.toNat two
  simp only [BitVec.toNat_ofInt] at this
  have : n.val ≤ 2 := by rcases which with rfl | rfl <;> decide
  omega

/-- No instruction changes in such a link. -/
theorem stays (low : n.val < 3) (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) (v b : Std.I64) (s : Slice Std.U8) : Apply.Relaxed s (Apply.input bald r t n k v b) false s := by
  have symbol : ∃ y, Slice.index_usize object.symbols (UScalar.cast .Usize n) = ok y := by
    refine ⟨object.symbols.val[n.val]'(by simp [object]; exact low),?_⟩
    simp only [Slice.index_usize]
    rw [show object.symbols[(UScalar.cast .Usize n : Std.Usize)]? = object.symbols.val[(UScalar.cast .Usize n : Std.Usize).val]? from rfl,Apply.number,List.getElem?_eq_getElem]
  obtain ⟨y,read⟩ := symbol
  refine ⟨none,.Slot,false,rfl,?_,rfl,rfl⟩
  simp only [got.got_use,Apply.input,bald,read,show layout.x86_relax = false from rfl,bind_ok,bind_tc_ok,ite_false,Bool.false_eq_true]

theorem load_f : Steps.Kept lookups (fun _ => True) bald before ⟨7#u64,0x10000002a#u64,(-4)#i64⟩ 42#u32 1#u32 7#usize 0x4000b0#u64 0x4000d0 true where
  info := by decide
  offset := by decide
  kind := .inr (.inr (.inl rfl))
  start := by decide
  room := by decide
  symbol := .own known_f
  small := by decide
  word := slot (.inl rfl) ..
  stays := fun s _ _ => stays (by decide) ..
  fits := by decide +kernel
theorem load_g : Steps.Kept lookups (fun _ => True) bald before ⟨14#u64,0x20000002a#u64,(-4)#i64⟩ 42#u32 2#u32 14#usize 0#u64 0x4000d8 true where
  info := by decide
  offset := by decide
  kind := .inr (.inr (.inl rfl))
  start := by decide
  room := by decide
  symbol := .own missing_g
  small := by decide
  word := slot (.inr rfl) ..
  stays := fun s _ _ => stays (by decide) ..
  fits := by decide +kernel
theorem call_g : Steps.Plainfield lookups (fun _ => True) bald before.length ⟨19#u64,0x200000004#u64,(-4)#i64⟩ 4#u32 2#u32 19#usize 0#u64 (.whole .branch 4 .signed) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,missing_g,fun _ => ⟨rfl,rfl⟩,fun e => absurd e (by decide),by decide +kernel⟩

noncomputable def effect : Nat → Steps.Effect
  | 0 => Steps.Kept.effect bald before 0 ⟨7#u64,0x10000002a#u64,(-4)#i64⟩ 42#u32 1#u32 7#usize 0x4000b0#u64 0x4000d0
  | 1 => Steps.Kept.effect bald before 1 ⟨14#u64,0x20000002a#u64,(-4)#i64⟩ 42#u32 2#u32 14#usize 0#u64 0x4000d8
  | _ => Steps.Plainfield.effect bald before 2 ⟨19#u64,0x200000004#u64,(-4)#i64⟩ 4#u32 2#u32 19#usize 0#u64 (.whole .branch 4 .signed)

theorem ranks : Steps.rank rows 0 = 0 ∧ Steps.rank rows 1 = 1 ∧ Steps.rank rows 2 = 2 := by decide +kernel

/-- The assumptions of `Steps.Kept.handled` hold together. -/
theorem load_handled (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 0 ⟨7#u64,0x10000002a#u64,(-4)#i64⟩ (effect 0) := by
  have := load_f.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 0) settled.steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks.1] at this; exact this

theorem each (M D I : Bool) (j : Nat) (r) (at_ : rows[j]? = some r) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows j r (effect j) := by
  match j with
  | 0 => cases at_; exact load_handled M D I
  | 1 =>
    cases at_
    have := load_g.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 1) settled.steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks.2.1] at this; exact this
  | 2 =>
    cases at_
    have := call_g.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 2) settled.steady rfl rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks.2.2] at this; exact this
  | j + 3 => simp [rows] at at_

theorem parts (j : Nat) (lt : j < 3) : (effect j).part = [(5,6),(12,6),(19,4)][j]! := by
  match j with
  | 0 | 1 | 2 => rfl
  | j + 3 => omega

/-- Bytes in a part of a section, by their numbers. -/
theorem read {l : List Std.U8} {w : List Nat} {a n : Nat} (is : ((l.drop a).take n).map (·.val) = w) {q : Nat} (low : a ≤ q) (high : q < a+n) : (l[q]?).map (·.val) = w[q-a]? := by
  rw [← is,List.getElem?_map,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  congr 2; omega

theorem calls_four : ∀ r ∈ rows, (Steps.row r).code = 4 → (Steps.row r).addend = -4 := by decide +kernel

theorem names : ∀ n < 3, KeptProgram.program.link.name (KeptProgram.program.link.key 0 n) ≠ Case.moduleBase := by decide +kernel

/-- **The loop writes this section, and the claim accepts it** in the file of `KeptProgram`. -/
theorem stays_right (M D I : Bool) : ∃ (c : Case) (u : Slice Std.U8), File.open c.bytes (some (0,0)) = .ok c.file ∧
    run M D I lookups bald () section_ relas 0#usize 3#usize = ok (.Ok false,(),u) ∧ u.val.map (·.val) = KeptProgram.loaded ∧ c.holds 0 0x4000b0 = true := by
  obtain ⟨f,opened,own,facts⟩ := KeptProgram.opens
  have there_ := KeptProgram.there own facts
  have apart : ∀ j j' r r', rows[j]? = some r → rows[j']? = some r' → Steps.loud r = true → Steps.loud r' = true → Steps.behind rows effect j = false → Steps.behind rows effect j' = false → j ≠ j' → Steps.Apart (effect j).part (effect j').part := by
    intro j j' r r' a b _ _ _ _ ne q
    have la : j < 3 := (List.getElem?_eq_some_iff.mp a).1
    have lb : j' < 3 := (List.getElem?_eq_some_iff.mp b).1
    rw [parts j la,parts j' lb]
    unfold Steps.Outside
    match j,j' with
    | 0,0 | 1,1 | 2,2 => exact absurd rfl ne
    | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]; omega
    | j + 3,_ => omega
    | _,j' + 3 => omega
  obtain ⟨_,u,_,run,size,fields,rest,right⟩ := Steps.program_section (ready := trivial) (M := M) (D := D) (I := I) (look := lookups) (l := ()) (rs := rows) (first := 0#usize) (stop := 3#usize) rfl rfl table (fun j r at_ _ => .inr (each M D I j r at_)) apart section_
    (by unfold Apply.Roomy; rw [was,long]; scalar_tac) was
  have e1 := fields 0 _ rfl (by decide) (by decide)
  have e2 := fields 1 _ rfl (by decide) (by decide +kernel)
  have w1 : ((u.val.drop 7).take 4).map (·.val) = [21,0,0,0] := (congrArg _ e1.2.1).trans (by decide +kernel)
  have w2 : ((u.val.drop 14).take 4).map (·.val) = [22,0,0,0] := (congrArg _ e2.2.1).trans (by decide +kernel)
  have w3 : ((u.val.drop 19).take 4).map (·.val) = [0x39,0xff,0xbf,0xff] := (congrArg _ (fields 2 _ rfl (by decide) (by decide +kernel)).2.1).trans (by decide +kernel)
  have wide : u.val.length = 32 := size.trans long
  have is : u.val.map (·.val) = KeptProgram.loaded := by
    apply List.ext_getElem?
    intro q
    rw [List.getElem?_map]
    by_cases lt : q < 32
    case neg => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [KeptProgram.loaded]; omega)]; rfl
    have same : ∀ q < 32, q < 7 ∨ 11 ≤ q ∧ q < 14 ∨ q = 18 ∨ 23 ≤ q → (before[q]?).map (·.val) = KeptProgram.loaded[q]? := by decide +kernel
    by_cases a : 7 ≤ q ∧ q < 11
    · rw [read w1 a.1 a.2]; revert q; decide +kernel
    by_cases b : 14 ≤ q ∧ q < 18
    · rw [read w2 b.1 b.2]; clear a; revert q; decide +kernel
    by_cases c : 19 ≤ q ∧ q < 23
    · rw [read w3 c.1 c.2]; clear a b; revert q; decide +kernel
    by_cases d : 5 ≤ q ∧ q < 7
    · rw [e1.2.2 q (by change 7-2 ≤ q; omega) d.2]; exact same q lt (by omega)
    by_cases e : 12 ≤ q ∧ q < 14
    · rw [e2.2.2 q (by change 14-2 ≤ q; omega) e.2]; exact same q lt (by omega)
    rw [rest q fun j r at_ _ _ => by
      have lj : j < 3 := (List.getElem?_eq_some_iff.mp at_).1
      rw [parts j lj]
      unfold Steps.Outside
      match j with
      | 0 | 1 | 2 => simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]; omega
      | j + 3 => omega]
    exact same q lt (by omega)
  obtain ⟨here_f,here_g⟩ := KeptProgram.here f
  have is' := KeptProgram.data f
  refine ⟨KeptProgram.case f,u,by rw [show (KeptProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,right (KeptProgram.case f) (fun _ => false) 0 176
    { rows := by rw [is']; decide +kernel, size := by rw [is']; rfl, data := fun q h => ?_, placed := by rw [is']; exact there_.placed, same := size, bytes := fun q h => ?_, fixed := ⟨fun _ => ⟨rfl,rfl⟩,fun _ => there_.kind⟩, shared := rfl, machine := there_.machine
      entries := by rw [there_.entries]; simp, writes := by rw [there_.writes]; simp, pointers := fun r mem filled _ => absurd (⟨r,mem,filled⟩ : ∃ r ∈ rows, (Steps.row r).code = 1) (by decide +kernel),
      moves := fun _ _ _ => FieldPlaces.mobile there_.kind, calls := fun r mem four => ⟨.inl (FieldPlaces.mobile there_.kind),fun _ _ _ _ => calls_four r mem four⟩, constant := fun _ => there_.constant, here := fun n w valued used _ => ?_
      thread := fun h => (by obtain ⟨_,_,_,_,r,mem,used,_⟩ := h; exact absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)), inside := fun n w _ _ ⟨r,mem,used,_⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)
      block := fun n w valued is => absurd is (names n.val ?_), words := fun n a word used => ?_, threads := fun n a _ ⟨r,mem,_,used⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)
      fragments := fun _ _ _ _ _ frag => absurd (frag.found () trivial).choose_spec.2 (by simp [lookups])
      filled := fun _ _ _ _ ⟨_,no,_⟩ => absurd no (by decide), sent := fun no => absurd no (by decide)
      entry := fun n a library some_ _ => absurd (library.none rfl) some_, named := fun n a _ ⟨r,mem,used,_⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, Case.threadCode (Steps.row r).code = true) (by decide +kernel)
      together := fun r mem used => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [34,35,45].contains (Steps.row r).code = true) (by decide +kernel), call := fun j r r' at_ two => absurd (⟨r,List.mem_of_getElem? at_,two⟩ : ∃ r ∈ rows, Steps.pairs (Steps.row r).code = true) (by decide +kernel)
      within := fun used => absurd used (by decide +kernel) }⟩
  · have all : ∀ q < 32, some (Relr.Elf.bytes KeptProgram.code.data q) = (before[q]?).map (·.val) := by decide +kernel
    have := all q (h.trans_eq long)
    rw [List.getElem?_eq_getElem h] at this
    rw [is']; exact Option.some.inj this
  · rw [there_.bytes q ((h.trans_eq wide).trans_eq (by decide : 32 = KeptProgram.loaded.length))]
    simp only [← is,List.getElem_map]
  · have value := valued.value
    rw [show bald.values.val = values from Slice.from_val _ _] at value
    match h : n.val with
    | 0 => exact absurd (⟨_,used.choose_spec.1,used.choose_spec.2.1,used.choose_spec.2.2.2.1.trans h⟩ : ∃ r ∈ rows, Steps.loud r = true ∧ (Steps.row r).symbol = 0) (by decide +kernel)
    | 1 => rw [h] at value; cases value; exact here_f
    | 2 => rw [h] at value; cases value; exact here_g
    | k + 3 => rw [h] at value; simp [values] at value
  · have value := valued.value
    rw [show bald.values.val = values from Slice.from_val _ _] at value
    exact (List.getElem?_eq_some_iff.mp value).1
  · have symbols : ∀ r ∈ rows, (Steps.row r).symbol = 1 ∨ (Steps.row r).symbol = 2 := by decide +kernel
    obtain ⟨r,mem,symbol,_⟩ := used
    obtain ⟨one,two⟩ := there_.words
    rcases symbols r mem with e | e <;> rw [e] at symbol
    · obtain rfl : n = 1#u32 := UScalar.eq_of_val_eq symbol.symm
      rw [slot_only (.inl rfl) word]
      exact FieldPlaces.points here_f (by decide) (.inl ⟨one,there_.still _ _,there_.kind⟩)
    · obtain rfl : n = 2#u32 := UScalar.eq_of_val_eq symbol.symm
      rw [slot_only (.inr rfl) word]
      exact FieldPlaces.points here_g (by decide) (.inl ⟨two,there_.still _ _,there_.kind⟩)

/-- The assumptions for fields whose value may not fit hold together, too. -/
theorem load_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 0 rows[0] (Steps.Kept.effect bald before (Steps.rank rows 0) ⟨7#u64,0x10000002a#u64,(-4)#i64⟩ 42#u32 1#u32 7#usize 0x4000b0#u64 0x4000d0) :=
  load_f.decided speaks settled.steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)

#print axioms load_handled
#print axioms stays_right
#print axioms load_decided
end StaysExample
