import WholeStops
import SectionExample

/-! `Steps.program_section` for the code of `SectionProgram`, whose three relocations are a call, a use of the GOT that Bald makes direct, and a load of an offset from the thread pointer.
`SectionExample` has the tables. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace KindsExample
open SystemLink SystemLink.Meaning SectionExample

theorem valued {n : Std.U32} {w : Std.U64} (which : n.val = 1 ∧ w = 0x4000b0#u64 ∨ n.val = 2 ∧ w = 0x4000d0#u64) : Steps.Valued lookups (fun _ => True) bald n w := by
  rcases which with ⟨num,rfl⟩ | ⟨num,rfl⟩
  · exact ⟨by rw [old_values,num]; rfl,⟨0#u8,by rw [old_flags,num]; rfl,by decide +kernel,by decide +kernel⟩,fun _ _ => rfl,fun e => absurd e (by decide)⟩
  · exact ⟨by rw [old_values,num]; rfl,⟨bald_input_types.symbol_flags.TLS,by rw [old_flags,num]; rfl,by decide +kernel,by decide +kernel⟩,fun _ _ => rfl,fun e => absurd e (by decide)⟩

theorem src : bald.src.val = before := was

theorem jump : Steps.Plainfield lookups (fun _ => True) bald before.length ⟨5#u64,0x100000004#u64,(-4)#i64⟩ 4#u32 1#u32 5#usize 0x4000b0#u64 (.whole .branch 4 .signed) true :=
  ⟨by decide,by decide,by decide,rfl,by decide,valued (.inl ⟨rfl,rfl⟩),fun _ => ⟨rfl,rfl⟩,fun _ => by decide,by decide +kernel⟩

theorem address : Steps.Direct lookups (fun _ => True) bald before ⟨12#u64,0x10000002a#u64,(-4)#i64⟩ 42#u32 1#u32 12#usize 0x4000b0#u64 where
  info := by decide
  offset := by decide
  kind := .inr (.inr (.inl rfl))
  start := by decide
  room := by decide
  symbol := valued (.inl ⟨rfl,rfl⟩)
  done := by
    obtain ⟨t,done,_⟩ := load_moved (s := section_) (by rw [was]; decide) (fun q _ _ => by rw [was])
    exact ⟨t,done⟩
  nop := ⟨rfl,rfl⟩
  map := nofun
  legacy := nofun
  low := fun _ => by decide

theorem distance : Steps.Offset lookups (fun _ => True) bald before ⟨19#u64,0x200000016#u64,(-4)#i64⟩ 22#u32 2#u32 19#usize 0x4000d0#u64 form true where
  info := by decide
  offset := by decide
  room := by decide
  kind := .inl rfl
  addend := rfl
  form := by decide +kernel
  start := by decide
  more := by decide
  symbol := .own (valued (.inr ⟨rfl,rfl⟩))
  valued := valued (.inr ⟨rfl,rfl⟩)
  some_ := by decide
  wide := rfl
  bound := (thread_local section_).bound
  exec := rfl
  fits := by decide

/-- The records in the table. -/
theorem table (i : Std.Usize) (r) (at_ : rows[i.val]? = some r) : bald_reloc_records.Relocations.at relas i = ok r := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  rw [row i lt,is]

noncomputable def effect (I : Bool) : Nat → Steps.Effect
  | 0 => Steps.Plainfield.effect bald before 0 ⟨5#u64,0x100000004#u64,(-4)#i64⟩ 4#u32 1#u32 5#usize 0x4000b0#u64 (.whole .branch 4 .signed)
  | 1 => Steps.Direct.effect bald before 1 ⟨12#u64,0x10000002a#u64,(-4)#i64⟩ 42#u32 1#u32 12#usize 0x4000b0#u64
  | _ => Steps.Offset.effect I bald before 2 ⟨19#u64,0x200000016#u64,(-4)#i64⟩ 22#u32 2#u32 19#usize 0x4000d0#u64 form

theorem ranks : Steps.rank rows 0 = 0 ∧ Steps.rank rows 1 = 1 ∧ Steps.rank rows 2 = 2 := by decide +kernel

theorem jump_handled (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 0 ⟨5#u64,0x100000004#u64,(-4)#i64⟩ (effect I 0) := by
  have := jump.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 0) settled.steady rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks.1] at this; exact this

/-- The assumptions of `Steps.Direct.handled` hold together. -/
theorem address_handled (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 1 ⟨12#u64,0x10000002a#u64,(-4)#i64⟩ (effect I 1) := by
  have := address.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 1) settled.steady.toWhole rfl src rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks.2.1] at this; exact this

/-- The assumptions of `Steps.Offset.handled` hold together. -/
theorem distance_handled (M D I : Bool) : Steps.Handled M D I lookups bald relas before (fun _ => True) rows 2 ⟨19#u64,0x200000016#u64,(-4)#i64⟩ (effect I 2) := by
  have := distance.handled (M := M) (D := D) (I := I) (relas := relas) (rs := rows) (j := 2) settled.steady rfl src rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks.2.2] at this; exact this

theorem parts (I : Bool) (j : Nat) (lt : j < 3) : (effect I j).part = [(5,4),(9,7),(16,7)][j]! := by
  match j with
  | 0 => rfl
  | 1 => exact part
  | 2 => rfl
  | j + 3 => omega

theorem calls_four : ∀ r ∈ rows, (Steps.row r).code = 4 → (Steps.row r).addend = -4 := by decide +kernel

theorem names : ∀ n < 3, SectionProgram.program.link.name (SectionProgram.program.link.key 0 n) ≠ Case.moduleBase := by decide +kernel
theorem valued_low {n : Std.U32} {w : Std.U64} (h : Steps.Valued lookups (fun _ => True) bald n w) : n.val < 3 := by
  have value := h.value
  rw [old_values] at value
  exact (List.getElem?_eq_some_iff.mp value).1

theorem list_symbols : ∀ r ∈ rows, Steps.loud r = true ∧ (Steps.row r).symbol < 3 := by decide +kernel

/-- No symbol of the object is one of a library. -/
theorem own_symbol {n : Std.U32} (low : n.val < 3) {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize} {v b : Std.I64} : tls.imported (Apply.input bald r t n k v b) = ok false := by
  have none_ : Usize.checked_sub (Apply.input bald r t n k v b).sym_idx (Apply.input bald r t n k v b).obj.first_global = none := by
    have := Usize.checked_sub_bv_spec (Apply.input bald r t n k v b).sym_idx (Apply.input bald r t n k v b).obj.first_global
    cases e : Usize.checked_sub (Apply.input bald r t n k v b).sym_idx (Apply.input bald r t n k v b).obj.first_global with
    | none => rfl
    | some z =>
      rw [e] at this
      exact absurd this.1 (by
        have := Apply.number n
        simp [Apply.input,bald,object,this]; omega)
  unfold tls.imported
  simp only [ApplyInput.global_flags,ApplyInput.global,none_,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok]
  rfl

/-- The program has no GOT. -/
theorem no_word (n : Std.U32) (a : Nat) (used : ∃ r ∈ rows, (Steps.row r).symbol = n.val ∧ [9,41,42,43].contains (Steps.row r).code = true) : ¬Steps.Word bald n a := by
  have one : ∀ r ∈ rows, [9,41,42,43].contains (Steps.row r).code = true → (Steps.row r).symbol = 1 := by decide +kernel
  obtain ⟨r,mem,symbol,which⟩ := used
  have num : n = 1#u32 := UScalar.eq_of_val_eq (symbol.symm.trans (one r mem which))
  subst num
  rintro ⟨_,r,t,k,v,b,target,slot,⟨file,sym,_,small,new⟩,found,_⟩
  have number_ : (UScalar.cast .Usize (1#u32 : Std.U32) : Std.Usize) = 1#usize := number_one
  cases ParseRun.same new
  have is : (sym : Std.U32).val = 1 := by rw [Steps.symbol_back small]; rfl
  have cast_ : (UScalar.cast .Usize (sym : Std.U32) : Std.Usize) = 1#usize := UScalar.eq_of_val_eq ((Apply.number _).trans is)
  simp [bald_output_apply_routing.got_addr_offset,bald_input_types.SymbolId.index,cast_,Apply.input,bald,object,layout,bald_output_apply_routing.ifunc_address_slot,ForeignCalls.function6] at found

/-- **The loop writes this section, and the claim accepts it** in the file of `SectionProgram`. -/
theorem kinds_right (M D I : Bool) : ∃ (c : Case) (u : Slice Std.U8), File.open c.bytes (some (0,0)) = .ok c.file ∧
    run M D I lookups bald () section_ relas 0#usize 3#usize = ok (.Ok false,(),u) ∧ u.val = after ∧ c.holds 0 0x4000b0 = true := by
  obtain ⟨f,opened,own,facts⟩ := SectionProgram.opens
  have there_ := SectionProgram.there own facts
  have apart : ∀ j j' r r', rows[j]? = some r → rows[j']? = some r' → Steps.loud r = true → Steps.loud r' = true → Steps.behind rows (effect I) j = false → Steps.behind rows (effect I) j' = false → j ≠ j' → Steps.Apart (effect I j).part (effect I j').part := by
    intro j j' r r' a b _ _ _ _ ne q
    have la : j < 3 := (List.getElem?_eq_some_iff.mp a).1
    have lb : j' < 3 := (List.getElem?_eq_some_iff.mp b).1
    rw [parts I j la,parts I j' lb]
    unfold Steps.Outside
    match j,j' with
    | 0,0 | 1,1 | 2,2 => exact absurd rfl ne
    | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]; omega
    | j + 3,_ => omega
    | _,j' + 3 => omega
  obtain ⟨_,u,_,run,size,fields,rest,right⟩ := Steps.program_section (ready := trivial) (M := M) (D := D) (I := I) (look := lookups) (S := bald) (l := ()) (rs := rows) (effect := effect I) (first := 0#usize) (stop := 3#usize) rfl rfl table
    (fun j r at_ _ => .inr (match j with
      | 0 => by cases at_; exact jump_handled M D I
      | 1 => by cases at_; exact address_handled M D I
      | 2 => by cases at_; exact distance_handled M D I
      | j + 3 => by simp [rows] at at_)) apart section_ (by unfold Apply.Roomy; rw [was]; simp [before]; scalar_tac) was
  have is : u.val = after := left (I := I) size (by
      intro e mem
      unfold effects at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact fields 0 _ rfl (by decide) rfl
      · exact fields 1 _ rfl (by decide) rfl
      · exact fields 2 _ rfl (by decide) rfl)
    fun q out => rest q fun j r at_ _ _ => by
      have lj : j < 3 := (List.getElem?_eq_some_iff.mp at_).1
      match j with
      | 0 => exact out _ (List.mem_cons_self ..)
      | 1 => exact out _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      | 2 => exact out _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      | j + 3 => omega
  have long : u.val.length = 32 := size
  have is' := SectionProgram.data f
  refine ⟨SectionProgram.case f,u,by rw [show (SectionProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,right (SectionProgram.case f) (fun _ => false) 0 176
    { rows := by rw [is']; decide +kernel, size := by rw [is']; rfl, data := fun q h => ?_, placed := by rw [is']; exact there_.placed, same := size, bytes := fun q h => ?_, fixed := ⟨fun _ => ⟨rfl,rfl⟩,fun _ => there_.kind⟩, shared := rfl
      machine := there_.machine, entries := by rw [there_.entries]; simp, writes := by rw [there_.writes]; simp, pointers := fun r mem filled _ => absurd (⟨r,mem,filled⟩ : ∃ r ∈ rows, (Steps.row r).code = 1) (by decide +kernel),
      moves := fun _ _ _ => FieldPlaces.mobile there_.kind, calls := fun r mem four => ⟨.inl (FieldPlaces.mobile there_.kind),fun _ _ _ _ => calls_four r mem four⟩, constant := fun _ => there_.constant, here := fun n w valued used _ => ?_
      thread := fun _ => ⟨by rw [there_.thread]; rfl,by unfold Case.block; rw [there_.thread]; rfl,by unfold Case.block; rw [there_.thread]; rfl⟩, inside := fun n w _ _ ⟨r,mem,used,_,_,_,num⟩ _ => ⟨0,2,0,?_⟩
      block := fun n w valued is => absurd is (names n.val (valued_low valued)), words := fun n a word used => absurd word (no_word n a used), threads := fun n a ⟨_,_,_,_,_,_,_,_,_,imported,_⟩ ⟨r,mem,num,used⟩ => imported.elim (fun imported => absurd ((own_symbol (by have := (list_symbols r mem).2; omega)).symm.trans imported) (by simp)) fun no => absurd no (by decide)
      fragments := fun _ _ _ _ _ frag => absurd (frag.found () trivial).choose_spec.2 (by simp [lookups])
      filled := fun _ _ _ _ ⟨_,no,_⟩ => absurd no (by decide), sent := fun no => absurd no (by decide)
      entry := fun n a library some_ _ => absurd (library.none rfl) some_, named := fun n a _ ⟨r,mem,_,num⟩ => names n.val (by have := (list_symbols r mem).2; omega)
      together := fun r mem used => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [34,35,45].contains (Steps.row r).code = true) (by decide +kernel), call := fun j r r' at_ two => absurd (⟨r,List.mem_of_getElem? at_,two⟩ : ∃ r ∈ rows, Steps.pairs (Steps.row r).code = true) (by decide +kernel)
      within := fun used => absurd used (by decide +kernel) }⟩
  · have all : ∀ q (h : q < before.length), Relr.Elf.bytes SectionProgram.code.data q = before[q].val := by decide +kernel
    rw [is']; exact all q h
  · rw [there_.bytes q ((h.trans_eq long).trans_eq (by decide : 32 = SectionProgram.loaded.length))]
    have same : ∀ q (h : q < 32), some (SectionProgram.loaded[q]'h) = (after[q]?).map (·.val) := by decide +kernel
    have := same q (by omega)
    rw [← is,List.getElem?_eq_getElem h] at this
    exact Option.some.inj this
  · have value := valued.value
    rw [old_values] at value
    obtain ⟨one,two⟩ := SectionProgram.here f
    match h : n.val with
    | 0 => rw [h] at value; cases value; exact absurd (⟨_,used.choose_spec.1,used.choose_spec.2.1,used.choose_spec.2.2.2.1.trans h⟩ : ∃ r ∈ rows, Steps.loud r = true ∧ (Steps.row r).symbol = 0) (by decide +kernel)
    | 1 => rw [h] at value; cases value; exact one
    | 2 => rw [h] at value; cases value; exact two
    | k + 3 => rw [h] at value; simp [values] at value
  · have symbol : ∀ r ∈ rows, Case.threadCode (Steps.row r).code = true → (Steps.row r).symbol = 2 := by decide +kernel
    rw [← num,symbol r mem used]
    exact SectionProgram.place_x

/-- The assumptions for fields whose value may not fit hold together, too. -/
theorem distance_decided (M D : Bool) : Steps.Decided M D lookups bald relas before (fun _ => True) rows 2 rows[2] (Steps.Offset.effect false bald before (Steps.rank rows 2) ⟨19#u64,0x200000016#u64,(-4)#i64⟩ 22#u32 2#u32 19#usize 0x4000d0#u64 form) :=
  distance.decided SectionExample.speaks settled.steady rfl src rfl fun i is => table i _ (by rw [is]; rfl)

#print axioms address_handled
#print axioms distance_handled
#print axioms kinds_right
#print axioms distance_decided
end KindsExample
