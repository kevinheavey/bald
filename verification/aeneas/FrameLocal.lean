import FrameRecord

/-! A section with one unrelocated CIE and one local PC per FDE. The PC check
also establishes that the input rows are already ordered. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open ScanRows ScanFrames CieSymbols FrameRecord
namespace FrameLocal
set_option linter.unusedSimpArgs false
variable {R : Type}

private theorem limit (r : bald_eh_frame_read.Record) (fits : r.offset.val + r.bytes.val.length ≤ Std.Usize.max) :
    ∃ n, r.end = ok n ∧ n.val = r.offset.val + r.bytes.val.length := by
  obtain ⟨z,add,wadd,is⟩ := Straight.plusSize r.offset (Slice.len r.bytes) (by simpa using fits)
  exact ⟨z,by simp only [bald_eh_frame_read.Record.end,add,wadd,lift],by simpa using is⟩

private theorem next_empty {rs : List bald_elf_abi.Rela} {i low : Nat}
    (inside : i ≤ rs.length) (after : ∀ r ∈ rs.drop i, low ≤ r.r_offset.val) : Next rs i i low := by
  refine ⟨le_rfl,inside,fun _ _ h j => by omega,?_⟩
  intro r at_
  obtain ⟨ok_,eq⟩ := List.getElem?_eq_some_iff.mp at_
  rw [← eq]
  exact after _ (by rw [List.drop_eq_getElem_cons ok_]; exact List.mem_cons_self)

private theorem next_one {rs : List bald_elf_abi.Rela} {i high : Nat} {r : bald_elf_abi.Rela}
    (at_ : rs[i]? = some r) (below : r.r_offset.val < high)
    (after : ∀ r ∈ rs.drop (i+1), high ≤ r.r_offset.val) : Next rs i (i+1) high := by
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp at_
  refine ⟨by omega,inside,?_,(next_empty inside after).above⟩
  intro j x lo hi got
  obtain rfl : j = i := by omega
  rw [at_] at got
  exact Option.some.inj got ▸ below

private theorem step (row : Row R) (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs)
    (count : Nat) (global : Std.Usize) {records : List bald_eh_frame_read.Record} {t : Option Std.Usize}
    {it : bald_eh_frame_read.Records} (listed : Listed it records t) :
    ∀ (i : Std.Usize) (low : Std.U64) (bounds result : Std.U32 × Std.U64), Forward records → i.val ≤ rs.length →
      local_pc_run_loop row it rows global low bounds i = ok (some result) →
      t = none ∧ Walk count global.val rs i.val [] records [] rs.length ∧
        (∀ r ∈ rs.drop i.val, low.val ≤ r.r_offset.val) ∧ (rs.drop i.val).Pairwise fun a b => a.r_offset.val ≤ b.r_offset.val := by
  induction listed with
  | @record it it' r records t next listed ih =>
    intro i low bounds result forward inside run
    have size : (Slice.len rows).val = rs.length := by simp [all.length_eq]
    obtain ⟨fits,room⟩ := forward.2 r List.mem_cons_self
    obtain ⟨stop,ends,high⟩ := limit r fits
    obtain ⟨field,add,wrap,fieldAt⟩ := Straight.plusSize r.id_offset 4#usize (by simpa using room)
    have fieldAt : field.val = r.id_offset.val + 4 := by simpa using fieldAt
    unfold local_pc_run_loop at run
    rcases ScanFrames.round run with ⟨⟨it2,low2,bounds2,i2⟩,body,rest⟩ | body
    all_goals
      simp only [local_pc_run_loop.body,UScalar.lt_equiv,size,next,bind_ok,uncurry,core.option.Option.is_some,Option.isSome,ite_true,Bool.false_eq_true,ite_false] at body
      split at body
      case isFalse => cases ok_injective body
      rename_i more
      obtain ⟨x,indexed_,body⟩ := ScanFrames.split body
      obtain ⟨a,at_,reads⟩ := row_at row all (indexed indexed_)
      obtain ⟨s,sym,is⟩ := sym_exact a
      obtain ⟨up,plus,wplus,value⟩ := next_ i (by have := rows.property; rw [all.length_eq] at this; omega)
      simp only [reads,bald_eh_frame_read.Record.is_fde,bald_eh_frame_read.Record.impl.id_offset,bind_ok,add,wrap,lift,
        ends,sym,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,plus,wplus,bne_iff_ne] at body
      repeat' first | split at body | (solve | cases ok_injective body)
    · obtain ⟨before,far,here,pc,fde⟩ := And.intro ‹¬ global.val ≤ (UScalar.cast .Usize s : Std.Usize).val›
        (And.intro ‹¬ (UScalar.cast .U64 stop : Std.U64).val ≤ a.r_offset.val›
        (And.intro ‹¬ a.r_offset.val < low.val› (And.intro ‹¬ a.r_offset ≠ UScalar.cast .U64 field› ‹r.id ≠ 0#u64›)))
      obtain ⟨_,_,body⟩ := ScanFrames.split body
      have eq := ControlFlow.cont.inj (ok_injective body)
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      have tail : Forward records := ⟨(List.pairwise_cons.mp forward.1).2,fun b m => forward.2 b (List.mem_cons_of_mem _ m)⟩
      have cast : (UScalar.cast .U64 stop : Std.U64).val = stop.val := by simp
      obtain ⟨t,walk,after,sorted⟩ := ih _ _ _ _ tail (by omega) rest
      rw [value,cast,high] at after
      rw [value] at walk sorted
      have pc : a.r_offset.val = r.id_offset.val + 4 := by rw [not_not.mp pc]; simpa using fieldAt
      have fde : r.id.val ≠ 0 := fun h => fde (UScalar.eq_of_val_eq h)
      have bound : a.r_offset.val < r.offset.val + r.bytes.val.length := by omega
      have local_ : symbolOf a < global.val := by rw [← is]; simpa using Nat.lt_of_not_ge before
      have list : rs.drop i.val = a :: rs.drop (i.val+1) := by
        obtain ⟨ok_,eq⟩ := List.getElem?_eq_some_iff.mp at_
        rw [List.drop_eq_getElem_cons ok_,eq]
      have later : ∀ b ∈ rs.drop (i.val+1), a.r_offset.val ≤ b.r_offset.val := fun b m => Nat.le_trans bound.le (after b m)
      refine ⟨t,?_,?_,by rw [list]; exact List.pairwise_cons.mpr ⟨later,sorted⟩⟩
      · have open_ : Next rs i.val i.val (fields r) := by
          refine next_empty inside ?_
          rw [fields,ite_eq_right fde,← pc,list]
          exact List.forall_mem_cons.mpr ⟨le_rfl,later⟩
        have run_ := Walk.fde fde open_ (next_one at_ bound after) walk
        have none_ : ((owner r).map (find [])).getD [] = [] := by cases owner r <;> simp [find]
        simpa [none_,words_,at_,local_] using run_
      · rw [list]
        exact List.forall_mem_cons.mpr ⟨by omega,fun b m => Nat.le_trans (by omega) (later b m)⟩
    · obtain ⟨_,_,body⟩ := ScanFrames.split body
      cases ok_injective body
  | @stop it it' o next | @bad it it' e next =>
    intro i low bounds result _ inside run
    have size : (Slice.len rows).val = rs.length := by simp [all.length_eq]
    unfold local_pc_run_loop at run
    rcases ScanFrames.round run with ⟨x,body,_⟩ | body
    all_goals
      simp only [local_pc_run_loop.body,UScalar.lt_equiv,size,next,bind_ok,uncurry,core.option.Option.is_some,Option.isSome,ite_true,Bool.false_eq_true,ite_false] at body
      split at body <;> cases ok_injective body
  | @done it it' next =>
    intro i low bounds result _ inside run
    have size : (Slice.len rows).val = rs.length := by simp [all.length_eq]
    unfold local_pc_run_loop at run
    rcases ScanFrames.round run with ⟨x,body,_⟩ | body
    all_goals
      simp only [local_pc_run_loop.body,UScalar.lt_equiv,size,next,bind_ok,uncurry,core.option.Option.is_some,Option.isSome,ite_true,Bool.false_eq_true,ite_false] at body
      split at body <;> try (solve | cases ok_injective body)
    have last : i.val = rs.length := by omega
    rw [last,List.drop_length]
    exact ⟨rfl,.nil,by simp,by simp⟩

/-- Returning bounds implies the rows already follow record order, all the
input is accounted for and the ordinary scan would emit no words. -/
theorem local_run_exact (row : Row R) (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs)
    (count : Nat) (global : Std.Usize) {records : List bald_eh_frame_read.Record} {t : Option Std.Usize}
    {it : bald_eh_frame_read.Records} (listed : Listed it records t) (forward : Forward records) {result}
    (run : local_pc_run row it rows global = ok (some result)) :
    t = none ∧ Walk count global.val rs 0 [] records [] rs.length ∧ rs.Pairwise fun a b => a.r_offset.val ≤ b.r_offset.val := by
  cases listed with
  | @record _ it' cie tail t' next listed =>
    obtain ⟨fits,_⟩ := forward.2 cie List.mem_cons_self
    obtain ⟨stop,ends,high⟩ := limit cie fits
    simp only [local_pc_run,next,bind_ok,uncurry,bald_eh_frame_read.Record.is_cie,ends,lift,beq_iff_eq] at run
    split at run
    case isFalse => cases ok_injective run
    rename_i id
    have zero : cie.id.val = 0 := by rw [of_decide_eq_true id]; rfl
    have more : Forward tail := ⟨(List.pairwise_cons.mp forward.1).2,fun b m => forward.2 b (List.mem_cons_of_mem _ m)⟩
    obtain ⟨last,walk,after,sorted⟩ := step row rows rs all count global listed _ _ _ _ more (by simp) run
    have after : ∀ a ∈ rs.drop 0, cie.offset.val + cie.bytes.val.length ≤ a.r_offset.val := by simpa [high] using after
    refine ⟨last,.cie zero (next_empty (by simp) ?_) (next_empty (by simp) after) ?_ walk,by simpa using sorted⟩
    · intro a m
      rw [fields,ite_eq_left zero]
      exact le_trans (Nat.le_add_right _ _) (after _ m)
    · intro m
      simp [own,symbols,find]
  | stop next | bad next | done next =>
    simp only [local_pc_run,next,bind_ok,uncurry] at run
    cases ok_injective run

#print axioms local_run_exact
end FrameLocal
