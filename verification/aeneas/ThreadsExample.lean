import WholeStops
import AccessExample

/-! `Steps.program_section` for the code of `AccessProgram`, which has all accesses to thread-local variables that need more than a load: by calls, by an offset in the block, and by descriptors.
`AccessExample` has the tables. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace ThreadsExample
open SystemLink SystemLink.Meaning FieldsExample AccessExample LinkReference.TlsLower
open SectionExample (Bare lookups)

theorem valued {n : Std.U32} {w : Std.U64} (which : n.val = 2 ∧ w = 0x4000f0#u64 ∨ n.val = 3 ∧ w = 0x4000f8#u64) : Steps.Valued lookups (fun _ => True) bald n w := by
  have old_values : bald.values.val = values := Slice.from_val _ _
  have old_flags : bald.symbol_flags.val = flags := Slice.from_val _ _
  rcases which with ⟨num,rfl⟩ | ⟨num,rfl⟩ <;>
    exact ⟨by rw [old_values,num]; rfl,⟨bald_input_types.symbol_flags.TLS,by rw [old_flags,num]; rfl,by decide +kernel,by decide +kernel⟩,fun _ _ => rfl,fun e => absurd e (by decide)⟩

theorem near_x (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) : Steps.Near lookups (fun _ => True) bald r t 2#u32 k 0x4000f0#u64 true := ⟨valued (.inl ⟨rfl,rfl⟩),by decide,own r t k _,by decide,no_slot ..⟩
theorem near_base (r : bald_elf_abi.Rela) (t : Std.U32) (k : Std.Usize) : Steps.Near lookups (fun _ => True) bald r t 3#u32 k 0x4000f8#u64 true := ⟨valued (.inr ⟨rfl,rfl⟩),by decide,own r t k _,by decide,no_slot ..⟩

theorem general : Steps.General lookups (fun _ => True) bald before rows 0 ⟨8#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 8#usize 0x4000f0#u64 smaller ⟨8,[2,4],2^64-4⟩ true :=
  { near_x _ _ _ with info := by decide, offset := by decide, room := by decide, symbol := .own <| valued (.inl ⟨rfl,rfl⟩), wide := rfl, kind := rfl, form := by decide +kernel, start := by decide, inside := by decide, more := by decide
                      call := ⟨_,rfl,by decide,by decide⟩ }
theorem block : Steps.Block lookups (fun _ => True) bald before rows 2 ⟨23#u64,0x200000014#u64,(-4)#i64⟩ 20#u32 2#u32 23#usize 0x4000f0#u64 whole ⟨5,[2,4],2^64-4⟩ :=
  { info := by decide, offset := by decide, room := by decide, symbol := .own <| valued (.inl ⟨rfl,rfl⟩), wide := rfl, kind := rfl, form := by decide +kernel, inside := by decide, more := by decide, call := ⟨_,rfl,by decide,by decide⟩ }
theorem within : Steps.Within lookups (fun _ => True) bald before ⟨35#u64,0x200000015#u64,0#i64⟩ 21#u32 2#u32 35#usize 0x4000f0#u64 (.whole .templateOffset 4 .signed) true :=
  { info := by decide, offset := by decide, kind := .inr rfl, is := rfl, room := by decide, symbol := valued (.inl ⟨rfl,rfl⟩), some_ := by decide, base := ⟨_,block_start,Apply.Is.unsigned _⟩, fits := by decide +kernel }
theorem descriptor : Steps.Descriptor lookups (fun _ => True) bald before ⟨42#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 2#u32 42#usize 0x4000f0#u64 number true :=
  { near_x _ _ _ with info := by decide, offset := by decide, room := by decide, symbol := .own <| valued (.inl ⟨rfl,rfl⟩), wide := rfl, kind := .inl rfl, addend := rfl, form := by decide +kernel, start := by decide, more := by decide }
theorem through : Steps.Through lookups (fun _ => True) bald before ⟨46#u64,0x200000023#u64,0#i64⟩ 35#u32 2#u32 46#usize 0x4000f0#u64 :=
  { info := by decide, offset := by decide, room := by decide, symbol := .own <| valued (.inl ⟨rfl,rfl⟩), wide := rfl, kind := rfl, gone := .inl rfl, call := by decide }
theorem descriptor_base : Steps.Descriptor lookups (fun _ => True) bald before ⟨51#u64,0x300000022#u64,(-4)#i64⟩ 34#u32 3#u32 51#usize 0x4000f8#u64 number true :=
  { near_base _ _ _ with info := by decide, offset := by decide, room := by decide, symbol := .own <| valued (.inr ⟨rfl,rfl⟩), wide := rfl, kind := .inl rfl, addend := rfl, form := by decide +kernel, start := by decide, more := by decide }
theorem through_base : Steps.Through lookups (fun _ => True) bald before ⟨55#u64,0x300000023#u64,0#i64⟩ 35#u32 3#u32 55#usize 0x4000f8#u64 :=
  { info := by decide, offset := by decide, room := by decide, symbol := .own <| valued (.inr ⟨rfl,rfl⟩), wide := rfl, kind := rfl, gone := .inl rfl, call := by decide }

/-- The records in the table. -/
theorem table (i : Std.Usize) (r) (at_ : rows[i.val]? = some r) : bald_reloc_records.Relocations.at relas i = ok r := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  rw [row i lt,is]

theorem src : bald.src.val = before := was

/-- The effects of the records. The calls behind the first two accesses have none. -/
def effect (I : Bool) : Nat → Steps.Effect
  | 0 => ⟨0,true,(4,16),Pair I⟩
  | 2 => ⟨2,true,(20,12),Module I⟩
  | 4 => ⟨4,false,(35,4),Steps.Field offset 0 before⟩
  | 5 => ⟨5,false,(39,7),Address I⟩
  | 6 => ⟨6,false,(46,2),Called I⟩
  | 7 => ⟨7,false,(48,7),Base I⟩
  | 8 => ⟨8,false,(55,2),Last I⟩
  | _ => ⟨0,false,(0,0),fun _ => True⟩

theorem calls_four : ∀ r ∈ rows, (Steps.row r).code = 4 → (Steps.row r).addend = -4 := by decide +kernel

theorem list_symbols : ∀ r ∈ rows, (Steps.row r).symbol < 4 := by decide +kernel
theorem ranks : ∀ j < 9, Steps.rank rows j = j := by decide +kernel

variable (D I : Bool)

/-- The assumptions of the theorems in `WholeThreads` hold together. -/
theorem general_handled : Steps.Handled false D I lookups bald relas before (fun _ => True) rows 0 ⟨8#u64,0x200000013#u64,(-4)#i64⟩ (effect I 0) := by
  have := general.handled (M := false) (D := D) (I := I) (relas := relas) settled.steady rfl src rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 0 (by decide)] at this; exact this
theorem block_handled : Steps.Handled false D I lookups bald relas before (fun _ => True) rows 2 ⟨23#u64,0x200000014#u64,(-4)#i64⟩ (effect I 2) := by
  have := block.handled (M := false) (D := D) (I := I) (relas := relas) settled.steady rfl src rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 2 (by decide)] at this; exact this
theorem within_handled : Steps.Handled false D I lookups bald relas before (fun _ => True) rows 4 ⟨35#u64,0x200000015#u64,0#i64⟩ (effect I 4) := by
  have := within.handled (M := false) (D := D) (I := I) (relas := relas) (rs := rows) (j := 4) settled.steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 4 (by decide)] at this; exact this
theorem descriptor_handled : Steps.Handled false D I lookups bald relas before (fun _ => True) rows 5 ⟨42#u64,0x200000022#u64,(-4)#i64⟩ (effect I 5) := by
  have := descriptor.handled (M := false) (D := D) (I := I) (relas := relas) (rs := rows) (j := 5) settled.steady rfl src rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 5 (by decide)] at this; exact this
theorem through_handled : Steps.Handled false D I lookups bald relas before (fun _ => True) rows 6 ⟨46#u64,0x200000023#u64,0#i64⟩ (effect I 6) := by
  have := through.handled (M := false) (D := D) (I := I) (relas := relas) (rs := rows) (j := 6) settled.steady.toWhole rfl src rfl fun i is => table i _ (by rw [is]; rfl)
  rw [ranks 6 (by decide)] at this; exact this

theorem each (j : Nat) (r) (at_ : rows[j]? = some r) (alone : Steps.behind rows (effect I) j = false) : Apply.Quiet bald r before.length ∧ Steps.loud r = false ∨ Steps.Handled false D I lookups bald relas before (fun _ => True) rows j r (effect I j) := by
  match j with
  | 0 => cases at_; exact .inr (general_handled D I)
  | 1 => exact (Bool.false_ne_true (alone.symm.trans rfl)).elim
  | 2 => cases at_; exact .inr (block_handled D I)
  | 3 => exact (Bool.false_ne_true (alone.symm.trans rfl)).elim
  | 4 => cases at_; exact .inr (within_handled D I)
  | 5 => cases at_; exact .inr (descriptor_handled D I)
  | 6 => cases at_; exact .inr (through_handled D I)
  | 7 =>
    cases at_
    have := descriptor_base.handled (M := false) (D := D) (I := I) (relas := relas) (rs := rows) (j := 7) settled.steady rfl src rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks 7 (by decide)] at this; exact .inr this
  | 8 =>
    cases at_
    have := through_base.handled (M := false) (D := D) (I := I) (relas := relas) (rs := rows) (j := 8) settled.steady.toWhole rfl src rfl fun i is => table i _ (by rw [is]; rfl)
    rw [ranks 8 (by decide)] at this; exact .inr this
  | j + 9 => simp [rows] at at_

theorem parts (j : Nat) (lt : j < 9) : (effect I j).part = [(4,16),(0,0),(20,12),(0,0),(35,4),(39,7),(46,2),(48,7),(55,2)][j]! := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | j + 9 => omega

theorem apart : ∀ j < 9, ∀ j' < 9, j ≠ j' → ∀ a b : Nat × Nat, a = [(4,16),(0,0),(20,12),(0,0),(35,4),(39,7),(46,2),(48,7),(55,2)][j]! → b = [(4,16),(0,0),(20,12),(0,0),(35,4),(39,7),(46,2),(48,7),(55,2)][j']! →
    a.1+a.2 ≤ b.1 ∨ b.1+b.2 ≤ a.1 := by
  have all : ∀ j < 9, ∀ j' < 9, j ≠ j' → (let a := [(4,16),(0,0),(20,12),(0,0),(35,4),(39,7),(46,2),(48,7),(55,2)][j]!; let b := [(4,16),(0,0),(20,12),(0,0),(35,4),(39,7),(46,2),(48,7),(55,2)][j']!; a.1+a.2 ≤ b.1 ∨ b.1+b.2 ≤ a.1) := by
    decide +kernel
  rintro j lt j' lt' ne _ _ rfl rfl
  exact all j lt j' lt' ne

/-- **The loop writes this section, and the claim accepts it** in the file of `AccessProgram`. -/
theorem threads_right : ∃ (c : Case) (u : Slice Std.U8), File.open c.bytes (some (0,0)) = .ok c.file ∧
    run false D I lookups bald () section_ relas 0#usize 9#usize = ok (.Ok false,(),u) ∧ u.val.map (·.val) = AccessProgram.loaded ∧ c.holds 0 0x4000b0 = true := by
  obtain ⟨f,opened,own,facts⟩ := AccessProgram.opens
  have there_ := AccessProgram.there own facts
  obtain ⟨_,u,_,run,size,fields,rest,right⟩ := Steps.program_section (ready := trivial) (M := false) (D := D) (I := I) (look := lookups) (S := bald) (l := ()) (rs := rows) (effect := effect I) (first := 0#usize) (stop := 9#usize) rfl rfl table
    (each D I) (fun j j' r r' a b _ _ _ _ ne q => by
      have la : j < 9 := (List.getElem?_eq_some_iff.mp a).1
      have lb : j' < 9 := (List.getElem?_eq_some_iff.mp b).1
      have := apart j la j' lb ne _ _ (parts I j la) (parts I j' lb)
      unfold Steps.Outside; omega) section_ (by unfold Apply.Roomy; rw [was,long]; scalar_tac) was
  have is : u.val.map (·.val) = AccessProgram.loaded := left (I := I) (size.trans long) (by
      intro e mem
      unfold effects at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fields 0 _ rfl (by decide) rfl
      · exact fields 2 _ rfl (by decide) rfl
      · exact fields 4 _ rfl (by decide) rfl
      · exact fields 5 _ rfl (by decide) rfl
      · exact fields 6 _ rfl (by decide) rfl
      · exact fields 7 _ rfl (by decide) rfl
      · exact fields 8 _ rfl (by decide) rfl)
    fun q out => rest q fun j r at_ _ alone => by
      have lj : j < 9 := (List.getElem?_eq_some_iff.mp at_).1
      match j with
      | 1 => exact (Bool.false_ne_true (alone.symm.trans rfl)).elim
      | 3 => exact (Bool.false_ne_true (alone.symm.trans rfl)).elim
      | 0 => exact out ⟨0,true,(4,16),Pair I⟩ (by simp [effects])
      | 2 => exact out ⟨2,true,(20,12),Module I⟩ (by simp [effects])
      | 4 => exact out ⟨4,false,(35,4),Steps.Field offset 0 before⟩ (by simp [effects])
      | 5 => exact out ⟨5,false,(39,7),Address I⟩ (by simp [effects])
      | 6 => exact out ⟨6,false,(46,2),Called I⟩ (by simp [effects])
      | 7 => exact out ⟨7,false,(48,7),Base I⟩ (by simp [effects])
      | 8 => exact out ⟨8,false,(55,2),Last I⟩ (by simp [effects])
      | j + 9 => omega
  have wide : u.val.length = 64 := size.trans long
  have is' := AccessProgram.data f
  have numbered {n : Std.U32} {w : Std.U64} (h : Steps.Valued lookups (fun _ => True) bald n w) : n.val = 0 ∨ n.val = 1 ∧ w = 0x4000b0#u64 ∨ n.val = 2 ∧ w = 0x4000f0#u64 ∨ n.val = 3 ∧ w = 0x4000f8#u64 := by
    have value := h.value
    rw [show bald.values.val = values from Slice.from_val _ _] at value
    match e : n.val with
    | 0 => rw [e] at value; cases value; exact .inl rfl
    | 1 => rw [e] at value; cases value; exact .inr (.inl ⟨rfl,rfl⟩)
    | 2 => rw [e] at value; cases value; exact .inr (.inr (.inl ⟨rfl,rfl⟩))
    | 3 => rw [e] at value; cases value; exact .inr (.inr (.inr ⟨rfl,rfl⟩))
    | k + 4 => rw [e] at value; simp [values] at value
  obtain ⟨name_f,name_x,name_base⟩ := there_.named
  obtain ⟨here_f,here_x⟩ := AccessProgram.here f
  refine ⟨AccessProgram.case f,u,by rw [show (AccessProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,is,right (AccessProgram.case f) (fun _ => false) 0 176
    { rows := by rw [is']; decide +kernel, size := by rw [is']; rfl, data := fun q h => ?_, placed := by rw [is']; exact there_.placed, same := size, bytes := fun q h => ?_, fixed := ⟨fun _ => ⟨rfl,rfl⟩,fun _ => there_.kind⟩, shared := rfl
      machine := there_.machine, entries := by rw [there_.entries]; simp, writes := by rw [there_.writes]; simp, pointers := fun r mem filled _ => absurd (⟨r,mem,filled⟩ : ∃ r ∈ rows, (Steps.row r).code = 1) (by decide +kernel),
      moves := fun _ _ _ => FieldPlaces.mobile there_.kind, calls := fun r mem four => ⟨.inl (FieldPlaces.mobile there_.kind),fun _ _ _ _ => calls_four r mem four⟩, constant := fun _ => there_.constant, here := fun n w valued used other => ?_
      thread := fun _ => ⟨by rw [there_.template]; rfl,by unfold Case.block; rw [there_.template]; rfl,by unfold Case.block; rw [there_.template]; rfl⟩, inside := fun n w _ _ ⟨r,mem,thread,_,_,_,num⟩ other => ⟨0,2,0,?_⟩, block := fun n w valued named => ?_
      words := fun n a _ ⟨r,mem,_,used⟩ => absurd (⟨r,mem,used⟩ : ∃ r ∈ rows, [9,41,42,43].contains (Steps.row r).code = true) (by decide +kernel), threads := fun n a ⟨_,_,_,_,_,_,_,_,_,imported,_⟩ ⟨r,mem,num,used⟩ => imported.elim (fun imported => absurd ((AccessExample.own _ _ _ _ (by have := list_symbols r mem; omega)).symm.trans imported) (by simp)) fun no => absurd no (by decide)
      fragments := fun _ _ _ _ _ frag => absurd (frag.found () trivial).choose_spec.2 (by simp [lookups])
      filled := fun _ _ _ _ ⟨_,no,_⟩ => absurd no (by decide), sent := fun no => absurd no (by decide)
      entry := fun n a library some_ _ => absurd (library.none rfl) some_, named := fun n a library ⟨r,mem,used,num⟩ => ?_
      together := fun _ _ _ b ⟨_,_,_,_,_,_,_,_,is⟩ => is.symm
      call := fun j r r' at_ two next => ?_, within := fun _ => by rw [is']; exact ⟨rfl,2,by decide,rfl⟩ }⟩
  · have all : ∀ q < 64, some (Relr.Elf.bytes AccessProgram.code.data q) = (before[q]?).map (·.val) := by decide +kernel
    have := all q (h.trans_eq long)
    rw [List.getElem?_eq_getElem h] at this
    rw [is']; exact Option.some.inj this
  · rw [there_.bytes q ((h.trans_eq wide).trans_eq (by decide : 64 = AccessProgram.loaded.length))]
    simp only [← is,List.getElem_map]
  · rcases numbered valued with num | ⟨num,rfl⟩ | ⟨num,rfl⟩ | ⟨num,rfl⟩ <;> rw [num] at other ⊢
    · exact absurd (⟨_,used.choose_spec.1,used.choose_spec.2.1,used.choose_spec.2.2.2.1.trans num⟩ : ∃ r ∈ rows, Steps.loud r = true ∧ (Steps.row r).symbol = 0) (by decide +kernel)
    · exact here_f
    · exact here_x
    · exact absurd name_base other
  · have symbol : ∀ r ∈ rows, Case.threadCode (Steps.row r).code = true → (Steps.row r).symbol = 2 ∨ (Steps.row r).symbol = 3 := by decide +kernel
    rw [← num] at other ⊢
    rcases symbol r mem thread with e | e <;> rw [e] at other ⊢
    · exact AccessProgram.place_x
    · exact absurd name_base other
  · rcases numbered valued with num | ⟨num,rfl⟩ | ⟨num,rfl⟩ | ⟨num,rfl⟩ <;> rw [num] at named ⊢
    · exact absurd named (show AccessProgram.program.link.name (AccessProgram.program.link.key 0 0) ≠ Case.moduleBase by decide +kernel)
    · exact absurd (name_f.symm.trans named) (by decide)
    · exact absurd (name_x.symm.trans named) (by decide)
    · exact ⟨rfl,by decide +kernel⟩
  · -- Bald has an address for each symbol of such an access.
    have symbol : ∀ r ∈ rows, Case.threadCode (Steps.row r).code = true → (Steps.row r).symbol = 2 ∨ (Steps.row r).symbol = 3 := by decide +kernel
    have value := library.value
    rw [show bald.values.val = values from Slice.from_val _ _] at value
    rcases symbol r mem used with e | e <;> rw [← num,e] at value <;> cases value
  · have callee : ∀ j < 9, ∀ r ∈ rows[j]?, Steps.pairs (Steps.row r).code = true → ∀ r' ∈ rows[j+1]?, (Steps.row r').symbol = 1 := by decide +kernel
    have := callee j (List.getElem?_eq_some_iff.mp at_).1 r at_ two r' next
    rw [this]; exact name_f

/-- The assumptions for fields whose value may not fit hold together, too. -/
theorem general_decided (D : Bool) : Steps.Decided false D lookups bald relas before (fun _ => True) rows 0 rows[0] (Steps.General.effect false bald before (Steps.rank rows 0) ⟨8#u64,0x200000013#u64,(-4)#i64⟩ 19#u32 2#u32 8#usize 0x4000f0#u64 smaller) :=
  general.decided SectionExample.speaks settled.steady rfl src rfl fun i is => table i _ (by rw [is]; rfl)
theorem within_decided (D : Bool) : Steps.Decided false D lookups bald relas before (fun _ => True) rows 4 rows[4] (Steps.Plainfield.effect bald before (Steps.rank rows 4) ⟨35#u64,0x200000015#u64,0#i64⟩ 21#u32 2#u32 35#usize 0x4000f0#u64 (.whole .templateOffset 4 .signed)) :=
  within.decided SectionExample.speaks settled.steady.toWhole rfl rfl fun i is => table i _ (by rw [is]; rfl)
theorem descriptor_decided (D : Bool) : Steps.Decided false D lookups bald relas before (fun _ => True) rows 5 rows[5] (Steps.Descriptor.effect false bald before (Steps.rank rows 5) ⟨42#u64,0x200000022#u64,(-4)#i64⟩ 34#u32 2#u32 42#usize 0x4000f0#u64 number) :=
  descriptor.decided SectionExample.speaks settled.steady rfl src rfl fun i is => table i _ (by rw [is]; rfl)

#print axioms general_handled
#print axioms block_handled
#print axioms within_handled
#print axioms descriptor_handled
#print axioms through_handled
#print axioms threads_right
#print axioms general_decided
#print axioms within_decided
#print axioms descriptor_decided
end ThreadsExample
