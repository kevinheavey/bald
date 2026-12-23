import ElfStackPolicy
import LoopRounds
import Straight

/-! GNU ld's executable-stack decision, which rests on the notes of all regular inputs. -/
open Aeneas Aeneas.Std Result
open bald_elf_stack_policy
namespace StackPolicy
variable {σ : Type} [Foreign σ]

/-- `m` is the last position of a missing note. -/
def LastMissing (ns : List Note) (m : Nat) : Prop := ns[m]? = some .Missing ∧ ∀ j, m < j → ns[j]? ≠ some .Missing

open Classical in
/-- The decision from the notes in link order. Files that take no part say nothing. -/
def Decides (ns : List Note) (implied : Bool) (size : Std.U64) (v : Verdict) : Prop :=
  if .Executable ∈ ns then v = .Executable none
  else if .Plain ∉ ns ∧ size = 0#u64 then v = .Absent
  else if implied = true ∧ .Missing ∈ ns then ∃ m, v = .Executable (some m) ∧ LastMissing ns m.val
  else v = .NonExecutable

/-- What is known after some of the files, none of which had an executable note. -/
private structure Seen (ns : List Note) (implied plain : Bool) (missing : Option Std.Usize) : Prop where
  quiet : .Executable ∉ ns
  plain : plain = true ↔ .Plain ∈ ns
  missing : match missing with
    | some m => implied = true ∧ LastMissing ns m.val
    | none => implied = true → .Missing ∉ ns

private theorem last_snoc {ns : List Note} {m : Nat} {n : Note} (h : LastMissing ns m) (other : n ≠ .Missing) :
    LastMissing (ns ++ [n]) m := by
  have inside : m < ns.length := by
    by_contra out; have := h.1; rw [List.getElem?_eq_none (by omega)] at this; simp at this
  refine ⟨by rw [List.getElem?_append_left inside]; exact h.1,fun j hj => ?_⟩
  by_cases a : j < ns.length
  · rw [List.getElem?_append_left a]; exact h.2 j hj
  · rw [List.getElem?_append_right (by omega)]
    cases e : j - ns.length <;> simp [other]

private theorem last_here (ns : List Note) : LastMissing (ns ++ [.Missing]) ns.length :=
  ⟨by simp,fun j hj => by rw [List.getElem?_eq_none (by simp; omega)]; simp⟩

/-- The verdict follows GNU ld's rule for any files. The reported file is the last one that takes part without a note, and
only if that made the stack executable. -/
theorem verdict_exact {I : Type} (it : core.iter.traits.iterator.Iterator I Note) (i : I) (ns : List Note) (yields : it.Yields i ns)
    (start : it.enumerate i = ok ⟨i,0#usize⟩) (room : ns.length ≤ Std.Usize.max) (implied : Bool) (size : Std.U64) :
    ∃ v, verdict it i implied size = ok v ∧ Decides ns implied size v := by
  unfold verdict verdict_loop
  simp only [start,bind_ok]
  suffices walk : ∀ (rest before : List Note) (i : I) (at_ : Std.Usize) (plain : Bool) (missing : Option Std.Usize), it.Yields i rest →
      at_.val = before.length → (before ++ rest).length ≤ Std.Usize.max → Seen before implied plain missing →
      ∃ v, loop (fun (iter,plain,missing) => verdict_loop.body it implied size iter plain missing) (⟨i,at_⟩,plain,missing) = ok v ∧
        Decides (before ++ rest) implied size v by
    exact walk ns [] i 0#usize false none yields rfl (by simpa using room) ⟨by simp,by simp,by simp⟩
  clear yields start room
  intro rest
  induction rest with
  | nil =>
    intro before i at_ plain missing yields _ _ seen
    cases yields with
    | @nil _ j stop =>
      rw [List.append_nil]
      have next : core.iter.adapters.enumerate.IteratorEnumerate.next it ⟨i,at_⟩ = ok (none,⟨j,at_⟩) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,stop]
      have settled (v : Verdict) (one : verdict_loop.body it implied size ⟨i,at_⟩ plain missing = ok (.done v))
          (two : Decides before implied size v) : ∃ v, loop (fun (iter,plain,missing) => verdict_loop.body it implied size iter plain missing)
            (⟨i,at_⟩,plain,missing) = ok v ∧ Decides before implied size v := ⟨v,LoopRounds.last one,two⟩
      have warned : ∀ m : Std.Usize, missing = some m → implied = true ∧ .Missing ∈ before ∧ LastMissing before m.val := by
        rintro m rfl
        exact ⟨seen.missing.1,List.mem_of_getElem? seen.missing.2.1,seen.missing.2⟩
      by_cases absent : plain = false ∧ size = 0#u64
      · refine settled .Absent (by simp [verdict_loop.body,next,absent]) ?_
        have none_ : .Plain ∉ before := fun h => by simpa [absent.1] using seen.plain.mpr h
        simp [Decides,seen.quiet,none_,absent.2]
      · have header : ¬ (.Plain ∉ before ∧ size = 0#u64) := fun h => absent ⟨by
          cases e : plain with | false => rfl | true => exact absurd (seen.plain.mp e) h.1,h.2⟩
        cases missing with
        | some m =>
          obtain ⟨on,mem,last⟩ := warned m rfl
          refine settled (.Executable (some m)) ?_ ?_
          · cases plain <;> simp_all [verdict_loop.body]
          · simp only [Decides,seen.quiet,header,on,mem,and_self,ite_true,ite_false]
            exact ⟨m,rfl,last⟩
        | none =>
          refine settled .NonExecutable ?_ ?_
          · cases plain <;> simp_all [verdict_loop.body]
          · have none_ : ¬ (implied = true ∧ .Missing ∈ before) := fun h => seen.missing h.1 h.2
            simp only [Decides,seen.quiet,header,none_,ite_false]
  | cons n rest ih =>
    intro before i at_ plain missing yields here room seen
    cases yields with
    | @cons _ j _ _ step tail =>
      have longer : (before ++ [n] ++ rest).length ≤ Std.Usize.max := by simpa using room
      simp only [List.length_append,List.length_cons] at room
      obtain ⟨at',plus,_,is⟩ := Straight.plusSize at_ 1#usize (by simp; omega)
      have next : core.iter.adapters.enumerate.IteratorEnumerate.next it ⟨i,at_⟩ = ok (some (at_,n),⟨j,at'⟩) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,plus]
      have go (plain' : Bool) (missing' : Option Std.Usize)
          (one : verdict_loop.body it implied size ⟨i,at_⟩ plain missing = ok (.cont (⟨j,at'⟩,plain',missing')))
          (seen' : Seen (before ++ [n]) implied plain' missing') :
          ∃ v, loop (fun (iter,plain,missing) => verdict_loop.body it implied size iter plain missing) (⟨i,at_⟩,plain,missing) = ok v ∧
            Decides (before ++ n :: rest) implied size v := by
        obtain ⟨v,run,decided⟩ := ih (before ++ [n]) j at' plain' missing' tail (by rw [is,here]; simp) longer seen'
        exact ⟨v,(LoopRounds.more one).trans run,by simpa using decided⟩
      cases n with
      | Executable =>
        exact ⟨.Executable none,LoopRounds.last (by simp [verdict_loop.body,next]),by simp [Decides]⟩
      | Plain =>
        refine go true missing (by simp [verdict_loop.body,next]) ⟨by simp [seen.quiet],by simp,?_⟩
        have m := seen.missing
        cases missing with
        | none => simpa using m
        | some m' => exact ⟨m.1,last_snoc m.2 (by simp)⟩
      | Excluded =>
        refine go plain missing (by simp [verdict_loop.body,next]) ⟨by simp [seen.quiet],by simp [seen.plain],?_⟩
        have m := seen.missing
        cases missing with
        | none => simpa using m
        | some m' => exact ⟨m.1,last_snoc m.2 (by simp)⟩
      | Missing =>
        cases implied with
        | true =>
          refine go plain (some at_) (by simp [verdict_loop.body,next]) ⟨by simp [seen.quiet],by simp [seen.plain],rfl,?_⟩
          rw [here]; exact last_here before
        | false =>
          refine go plain missing (by simp [verdict_loop.body,next]) ⟨by simp [seen.quiet],by simp [seen.plain],?_⟩
          have m := seen.missing
          cases missing with
          | none => simp
          | some m' => simpa using m.1

/-- The machines whose files need no note: AArch64, RISC-V, LoongArch, PowerPC64, ARC (both), IA-64, TILEPro, TILE-Gx,
Nios II, CRIS, PRU and KVX. -/
def exempt : List Nat := [183,243,258,21,93,195,50,188,191,113,76,144,256]

theorem default_exact (machine : Std.U16) : default_execstack machine = ok (decide (machine.val ∉ exempt)) := by
  unfold default_execstack core.slice.Slice.contains
  have words : (Array.to_slice NO_DEFAULT_EXECSTACK).val =
      [183#u16,243#u16,258#u16,21#u16,93#u16,195#u16,50#u16,188#u16,191#u16,113#u16,76#u16,144#u16,256#u16] := by
    simp [NO_DEFAULT_EXECSTACK,bald_elf_types.EM_AARCH64,bald_elf_types.EM_RISCV,bald_elf_types.EM_LOONGARCH,bald_elf_types.EM_PPC64]
  simp only [lift,bind_ok,words]
  have any (xs : List Std.U16) : List.anyM (core.cmp.PartialEqU16.eq machine) xs = ok (decide (machine.val ∈ xs.map (·.val))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.anyM,ih]
      by_cases e : machine = x
      · subst e; simp; rfl
      · have : machine.val ≠ x.val := fun h => e (UScalar.eq_of_val_eq h)
        simp [e,this]
  rw [any]
  simp [exempt]

/-- A file takes part if it is neither COMMON storage, a `--just-symbols` file nor the linker's holder of a COMDAT group,
and has a section of its own: one that is not empty, a symbol table, its index table, a string table or relocations. -/
def TakesPart (file : bald_input_types.ObjectFile) : Prop :=
  file.common_storage = none ∧ (file.section_features : Std.U16).bv.getLsbD 14 = false ∧
    ¬ (file.e_machine = 0#u16 ∧ file.comdat_groups.val ≠ []) ∧ ∃ s ∈ file.sections.val, s.sh_type.val ∉ [0,2,3,4,9,18]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open Classical in
/-- What a file says, from the note that the reader recorded in bits 8 and 9. -/
theorem note_exact (file : bald_input_types.ObjectFile) : note file = ok (
    if ¬ TakesPart file then .Excluded
    else if (file.section_features : Std.U16).bv.getLsbD 8 = false then .Missing
    else if (file.section_features : Std.U16).bv.getLsbD 9 then .Executable else .Plain) := by
  have bit (w : Std.U16) (k : Nat) (hk : k < 16) (m : Std.U16) (is : m.bv = 1#16 <<< k) : ((w &&& m) != 0#u16) = w.bv.getLsbD k := by
    have same : w &&& m = 0#u16 ↔ w.bv &&& m.bv = 0#16 := by
      rw [UScalar.eq_equiv_bv_eq]; rfl
    have one : w.bv &&& 1#16 <<< k = 0#16 ↔ w.bv.getLsbD k = false := by
      rw [show (1#16 <<< k : BitVec 16) = BitVec.twoPow 16 k by simp [BitVec.twoPow],BitVec.and_twoPow]
      cases w.bv.getLsbD k
      · simp
      · simp only [ite_true,Bool.true_eq_false,iff_false]
        intro h
        have at_ : (BitVec.twoPow 16 k).getLsbD k = true := by rw [BitVec.getLsbD_twoPow]; simp [hk]
        rw [h] at at_
        simp at at_
    rw [is] at same
    cases e : w.bv.getLsbD k
    · simpa using same.mpr (one.mpr e)
    · have : ¬ w &&& m = 0#u16 := fun h => by simpa [e] using one.mp (same.mp h)
      simpa using this
  have used : contributes file = ok (decide (TakesPart file)) := by
    unfold contributes
    have kinds : ∀ s : bald_elf_abi.Shdr, contributes.closure.Insts.CoreOpsFunctionFnMutTupleShared1ShdrBool.call_mut () s =
        ok (decide (s.sh_type.val ∉ [0,2,3,4,9,18]),()) := by
      intro s
      unfold contributes.closure.Insts.CoreOpsFunctionFnMutTupleShared1ShdrBool.call_mut
      generalize s.sh_type = t
      split
      iterate 6 simp only [bind_ok]; rfl
      rename_i _ a b c d e f
      have no (n : Std.U32) (h : t ≠ n) : t.val ≠ n.val := fun e => h (UScalar.eq_of_val_eq e)
      have := no 0#u32 a; have := no 2#u32 b; have := no 3#u32 c
      have := no 9#u32 d; have := no 4#u32 e; have := no 18#u32 f
      simp_all
    obtain ⟨j,ask,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice file.sections 0).any
      contributes.closure.Insts.CoreOpsFunctionFnMutTupleShared1ShdrBool () (fun s => decide (s.sh_type.val ∉ [0,2,3,4,9,18]))
      (fun s _ => kinds s)
    have symbols : file.section_features.just_symbols = ok ((file.section_features : Std.U16).bv.getLsbD 14) := by
      unfold bald_section_class.features.SectionFeatures.just_symbols
      first | rw [Straight.shl _ _ (by decide)] | rw [Straight.shlU16 _ _ (by decide)]
      simp only [lift,bind_ok]
      exact congrArg ok (bit _ 14 (by decide) _ rfl)
    have groups : core.slice.Slice.is_empty file.comdat_groups = ok (decide (file.comdat_groups.val = [])) := by
      simp [core.slice.Slice.is_empty]
    have sections : (file.sections.val.any fun s => decide (s.sh_type.val ∉ [0,2,3,4,9,18])) =
        decide (∃ s ∈ file.sections.val, s.sh_type.val ∉ [0,2,3,4,9,18]) := by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true,decide_eq_true_eq]
    simp only [core.slice.iter.IteratorSliceIter.any,core.slice.Slice.iter,groups,symbols,ask,bind_ok]
    rw [List.drop_zero,sections]
    unfold TakesPart
    by_cases own : ∃ s ∈ file.sections.val, s.sh_type.val ∉ [0,2,3,4,9,18] <;> cases c : file.common_storage <;>
      cases just : (file.section_features : Std.U16).bv.getLsbD 14 <;> by_cases m : file.e_machine = 0#u16 <;>
      by_cases g : file.comdat_groups.val = [] <;> simp only [core.option.Option.is_none,m,own] <;> simp [g]
  have said : file.section_features.stack_note = ok (if (file.section_features : Std.U16).bv.getLsbD 8 = false then none
      else some ((file.section_features : Std.U16).bv.getLsbD 9)) := by
    unfold bald_section_class.features.SectionFeatures.stack_note
    simp only [bald_section_class.features.STACK_NOTE,bald_section_class.features.STACK_EXEC]
    first
      | rw [Straight.shl _ _ (by decide),Straight.shl _ _ (by decide)]
      | rw [Straight.shlU16 _ _ (by decide),Straight.shlU16 _ _ (by decide)]
    simp only [lift,bind_ok]
    refine (congrArg₂ core.bool.Bool.then_some (bit file.section_features 8 (by decide) _ rfl) (bit file.section_features 9 (by decide) _ rfl)).trans ?_
    cases (file.section_features : Std.U16).bv.getLsbD 8 <;> simp [core.bool.Bool.then_some]
  unfold bald_elf_stack_policy.note
  simp only [used,said,bind_ok]
  by_cases part : TakesPart file
  · cases (file.section_features : Std.U16).bv.getLsbD 8 <;> cases (file.section_features : Std.U16).bv.getLsbD 9 <;> simp [part]
  · simp [part]

#print axioms verdict_exact
#print axioms default_exact
#print axioms note_exact
end StackPolicy
