import LayoutDynGot
import AllPaths
import Straight
import ParseRun
/-! The section of the GOT is as large as its table, and the loader gets the records that the thread-local words need. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_got AllPaths
set_option linter.unusedSimpArgs false
-- The sum is checked or wraps, depending on the overflow checks.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace GotSizes
open bald_got_key (GotEntry GotTarget)
open bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [Foreign σ]

/-- One output section got size `n`, flags `f` and an alignment of at least `a`. All others stay. -/
def Sized (before after : List OutputSection) (k : Nat) (n a f : Std.U64) : Prop :=
  ∃ old new, before[k]? = some old ∧ after = before.set k new ∧ new.size = n ∧ new.align = core.cmp.impls.OrdU64.max old.align a ∧ new.flags = old.flags ||| f ∧ new.name = old.name

/-- The flags of a section that the program can write. -/
theorem allocated : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rfl
theorem writable : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rfl

private theorem changed (v : alloc.vec.Vec OutputSection) (k : OutputSectionId) {x put}
    (run : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut v k = ok (x,put)) :
    v.val[k.val]? = some x ∧ ∀ y, (put y).val = v.val.set k.val y := by
  have wide : (UScalar.cast .Usize k : Std.Usize).val = k.val := by simp
  unfold alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut at run
  simp only [OutputSectionId.index,bind_ok] at run
  by_cases inside : k.val < v.val.length
  · obtain ⟨⟨y,back⟩,write,now,rfl⟩ := Straight.result (Slice.index_mut_usize_spec v.slice (UScalar.cast .Usize k) (by rw [wide]; exact inside))
    simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut,write] at run
    replace run := (bind_tc_ok _ _).symm.trans run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa [pure] using run)
    refine ⟨?_,fun z => ?_⟩
    · rw [List.getElem?_eq_getElem inside,now]
      simp only [wide]
      rfl
    · show (v.slice.set (UScalar.cast .Usize k) z).val = _
      rw [Slice.set_val_eq,wide]
      rfl
  · have out : Slice.index_mut_usize v.slice (UScalar.cast .Usize k) = fail .arrayOutOfBounds := by
      unfold Slice.index_mut_usize Slice.index_usize
      rw [Slice.getElem?_Usize_eq,wide,List.getElem?_eq_none (by simp at inside ⊢; exact inside)]
      simp
    simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut,out] at run
    obtain ⟨_,no,_⟩ := ParseRun.bind_ok.1 run
    exact (ParseRun.failed no).elim

section
variable [ForeignCalls σ]

/-- `.got` gets the size and the alignment that the table of the GOT asks for, and no other section changes. Without words there is a
section only if somebody asks for it. -/
theorem got_section (outsecs : bald_layout_script_types.OutSecs) (got : bald_got_types.GotTable) (r : bald_resolve_types.Resolution) (wants : Bool × Bool) (force : Bool) :
    Every (configure_got_section outsecs got r wants force) fun out =>
      (out.1 = none → out.2 = outsecs ∧ got.entries.val = []) ∧
      ∀ k, out.1 = some k → ∃ dot o1, bald_layout_script_types.OutSecs.get_payload_sec outsecs dot 3#u64 1#u32 = ok (k,o1) ∧ dot.val = [46#u8,103#u8,111#u8,116#u8] ∧
        Sized o1.secs.val out.2.secs.val k.val got.size got.word 3#u64 := by
  obtain ⟨base,x86⟩ := wants
  unfold configure_got_section
  simp only [allocated,writable,uncurry,bind_ok]
  refine Every.step fun toc _ => Every.step fun b hb => ?_
  have tail (dot : Slice Std.U8) (dot_ : dot.val = [46#u8,103#u8,111#u8,116#u8]) : Every (do
      let (index, outsecs1) ← bald_layout_script_types.OutSecs.get_payload_sec outsecs dot 3#u64 bald_elf_types.SHT_PROGBITS
      let (sec, back) ← alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut outsecs1.secs index
      let i2 ← lift (sec.flags ||| 3#u64)
      let i3 ← if sec.sh_type = bald_elf_types.SHT_NOBITS then ok bald_elf_types.SHT_PROGBITS else ok sec.sh_type
      let i4 ← if x86 = true then if (got.size != 0#u64) = true then ok got.word else ok sec.entsize else ok sec.entsize
      let new ← OutputSection.set_generated_alignment { sec with flags := i2, sh_type := i3, size := got.size, entsize := i4 } got.word
      ok (some index, { outsecs1 with secs := back new })) fun out => (out.1 = none → out.2 = outsecs ∧ got.entries.val = []) ∧
      ∀ k, out.1 = some k → ∃ dot o1, bald_layout_script_types.OutSecs.get_payload_sec outsecs dot 3#u64 1#u32 = ok (k,o1) ∧ dot.val = [46#u8,103#u8,111#u8,116#u8] ∧
        Sized o1.secs.val out.2.secs.val k.val got.size got.word 3#u64 := by
    refine Every.step fun ⟨k,o1⟩ get => Every.step fun ⟨sec,back⟩ write => Every.known rfl (Every.step fun i3 _ => Every.step fun i4 _ => Every.step fun new made => Every.value ⟨by simp,?_⟩)
    rintro _ ⟨⟩
    obtain ⟨here,put⟩ := changed _ _ write
    unfold OutputSection.set_generated_alignment at made
    simp only [lift,bind_ok] at made
    cases e : bald_output_section_bits.BackendMetadata.generated got.word (decide (got.size = 0#u64)) <;> rw [e] at made <;> simp at made
    exact ⟨dot,o1,by simpa [bald_elf_types.SHT_PROGBITS] using get,dot_,sec,new,here,put new,by rw [← made],by rw [← made],by rw [← made],by rw [← made]⟩
  refine Every.either (fun x => ?_) fun _ => Every.known rfl (Every.known rfl (tail _ rfl))
  refine Every.step fun s _ => Every.step fun o _ => Every.either (fun _ => ?_) fun _ => Every.known rfl (Every.known rfl (tail _ rfl))
  refine Every.either (fun _ => Every.known rfl (Every.known rfl (tail _ rfl))) fun _ => Every.either (fun _ => Every.known rfl (Every.known rfl (tail _ rfl))) fun _ => Every.value ⟨fun _ => ⟨rfl,?_⟩,by simp⟩
  subst x
  simpa [alloc.vec.Vec.is_empty] using hb
end

/-- How many records of the loader a word of the GOT needs apart from those for addresses. `far` has the names of words with an addend. -/
def records (far : GotEntry → GotTarget) (shared loader : Bool) (named : GotTarget → Bool) : GotEntry → Nat
  | .Addr _ | .AddrAt .. | .AuthAddr _ => 0
  | .TpOff t | .NegTpOff t => (named t || shared).toNat
  | .TpOffAt a b => (named (far (.TpOffAt a b)) || shared).toNat
  | .TlsIndex t => if named t then 2 else loader.toNat
  | .TlsLdIndex => loader.toNat
  | .TlsDesc _ | .AuthTlsDesc _ => 1
  | .DtpOff t => (named t).toNat
  | .DtpOffAt a b => (named (far (.DtpOffAt a b))).toNat

theorem sumU64 {I : Type} {it : core.iter.traits.iterator.Iterator I Std.U64} {i : I} {xs : List Std.U64} (h : it.Yields i xs) (fits : (xs.map UScalar.val).sum < 2^64) :
    ∃ r : Std.U64, core.iter.traits.iterator.Iterator.sum.default it core.iter.traits.accum.checked.SumU64 i = ok r ∧
      core.iter.traits.iterator.Iterator.sum.default it core.iter.traits.accum.wrapping.SumU64 i = ok r ∧ r.val = (xs.map UScalar.val).sum := by
  obtain ⟨r,run,value⟩ := h.checkedSum 0#u64 (by rw [UScalar.max_U64_eq]; have : (0#u64 : Std.U64).val = 0 := rfl; omega)
  obtain ⟨w,wrapped,low⟩ := h.wrappingSum 0#u64
  have zero : (0#u64 : Std.U64).val = 0 := rfl
  rw [zero,Nat.zero_add] at value
  have same : w = r := UScalar.eq_of_val_eq (by rw [value,← Nat.mod_eq_of_lt fits]; rw [low,zero,Nat.zero_add,UScalar.size_def]; rfl)
  exact ⟨r,run,same ▸ wrapped,value⟩

/-- `count_tls_relocations` counts them word by word. -/
theorem thread_records {F : Type} (inst : core.ops.function.Fn F GotTarget Bool) (got : bald_got_types.GotTable) (shared loader : Bool) (uses : F) (named : GotTarget → Bool)
    (call : ∀ t, inst.call uses t = ok (named t)) (few : got.entries.val.length < 2^62)
    (far : GotEntry → GotTarget)
    (whole : ∀ e ∈ got.entries.val, ∀ a b, (e.1 = .TpOffAt a b → ∃ n, bald_got_types.GotTable.tpoff_entry got e.1 = ok (some (far e.1,n))) ∧
      (e.1 = .DtpOffAt a b → ∃ n, bald_got_types.GotTable.dtpoff_entry got e.1 = ok (some (far e.1,n))))
    (filed : bald_got_types.GotTable.only_indexed_addresses got = ok true → ∀ e ∈ got.entries.val, ∃ t, e.1 = .Addr t) :
    Every (count_tls_relocations inst got shared loader uses) fun n => n.val = (got.entries.val.map fun e => records far shared loader named e.1).sum := by
  unfold count_tls_relocations
  refine Every.step fun b hb => Every.either (fun x => Every.value ?_) fun _ => ?_
  · subst x
    have all := filed hb
    rw [List.sum_eq_zero]
    · rfl
    · intro n mem
      obtain ⟨e,in_,rfl⟩ := List.mem_map.1 mem
      obtain ⟨t,is⟩ := all e in_
      rw [is]; rfl
  · have one : ∀ e ∈ got.entries.val, ∃ n : Std.U64, (count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64 inst).call_mut (uses,shared,got,loader) e = ok (n,(uses,shared,got,loader)) ∧
        n.val = records far shared loader named e.1 := by
      rintro ⟨e,at_⟩ mem
      have far_ := whole _ mem
      cases e
      case TpOffAt a b =>
        obtain ⟨n,is⟩ := (far_ a b).1 rfl
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records] at is ⊢
        cases shared <;> cases x : named (far (.TpOffAt a b)) <;> simp [is,core.option.Option.expect,call,x,core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      case DtpOffAt a b =>
        obtain ⟨n,is⟩ := (far_ a b).2 rfl
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records] at is ⊢
        cases x : named (far (.DtpOffAt a b)) <;> simp [is,core.option.Option.is_some_and,count_tls_relocations.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairGotTargetI64Bool.call_once,call,x,core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      case DtpOff t =>
        have is : bald_got_types.GotTable.dtpoff_entry got (.DtpOff t) = ok (some (t,0#i64)) := rfl
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records]
        cases x : named t <;> simp [is,core.option.Option.is_some_and,count_tls_relocations.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairGotTargetI64Bool.call_once,call,x,core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      case TpOff t | NegTpOff t | TlsIndex t =>
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records]
        cases shared <;> cases loader <;> cases x : named t <;> simp [call,x,core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      case TlsLdIndex =>
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records]
        cases loader <;> simp [core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      all_goals exact ⟨_,rfl,rfl⟩
    choose! g hg using one
    have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref got.entries) 0).map
      (count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64 inst) (uses,shared,got,loader) g (fun e mem => (hg e (by simpa [alloc.vec.Vec.deref] using mem)).1)
    rw [List.drop_zero] at yields
    have small : ∀ e, records far shared loader named e ≤ 2 := by
      intro e
      cases e <;> simp only [records] <;> (try split) <;> first | omega | exact (Bool.toNat_le _).trans (by omega)
    have total : ((got.entries.val.map g).map UScalar.val).sum = (got.entries.val.map fun e => records far shared loader named e.1).sum := by
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left fun e mem => (hg e mem).2)
    have fits : (got.entries.val.map fun e => records far shared loader named e.1).sum ≤ got.entries.val.length * 2 := by
      generalize got.entries.val = l
      induction l with
      | nil => simp
      | cons e l ih =>
        have := small e.1
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        omega
    have same : (alloc.vec.Vec.deref got.entries).val = got.entries.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
    rw [same] at yields
    obtain ⟨n,checked,wrapping,value⟩ := sumU64 yields (by rw [total]; omega)
    refine Every.known rfl (Every.known rfl fun m run => ?_)
    have : m = n := ParseRun.same (run.symm.trans (by first | exact checked | exact wrapping))
    rw [this,value,total]

#print axioms got_section
#print axioms thread_records
end GotSizes
