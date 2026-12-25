import SlotCalls
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! The GOT slot of an access in a shared library to a thread-local variable of its own. The linker cannot rewrite it, since the place of the library's
block is known at load time only. -/
namespace Scan.Slots
open Scan.Forms Scan.Static
open bald_got_key (GotEntry GotTarget)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `s` is a relocation of a shared library whose symbol `t` no other module takes over. -/
structure Held (m : X86) (s : Full) (t : GotTarget) : Prop where
  target : Full.got_target s = ok t
  free : Full.interposable s = ok none
  shared : s.cx.shared = true
  /-- No other file makes accesses to it initial-exec. -/
  own : m.options.initial_exec = none

/-- The slot of each access to a thread-local variable in a shared library, and of a reference through the GOT that the linker leaves as it is. -/
def ownSlot (t : GotTarget) (n : Nat) : GotEntry :=
  if n ∈ kept then .Addr t else if n ∈ offsets then .TpOff t else if n ∈ descriptors then .TlsDesc t else if n = 19 then .TlsIndex t else .TlsLdIndex

variable {m : X86} {s : Full} {t : GotTarget}

theorem own_thread (l : Held m s t) (thread : Scan.Static.Local s.cx.obj s.si) (text : X86Section) (a : Demands) (room : a.got.val.length < Std.Usize.max)
    (type_ : s.rtype.val ∈ offsets ++ 19 :: 20 :: descriptors) :
    ∃ v, v.val = a.got.val ++ [ownSlot t s.rtype.val] ∧ X86.record_got_need m s text a = ok (.Ok 0#usize,{a with got := v}) := by
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.got (ownSlot t s.rtype.val) (by scalar_tac))
  refine ⟨v,by simpa using is,?_⟩
  have other (n : Std.U32) (no : s.rtype = n → False) (v : s.rtype.val = n.val) : False := no (UScalar.eq_of_val_eq v)
  have need : X86.scan_tls_need m s text a = ok (.Ok (some 0#usize),{a with got := v}) := by
    unfold X86.scan_tls_need
    simp only [Full.shared,l.free,l.shared,l.own,l.target,Scan.Static.thread_local s (fun _ => thread),core.option.Option.is_some_and,core.option.Option.is_some,
      Option.isSome_none,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    split
    all_goals first
      | (rename_i h
         have no : s.rtype.val ∉ offsets ++ 19 :: 20 :: descriptors := by rw [h]; decide
         exact absurd type_ no)
      | (rename_i h
         have e : ownSlot t s.rtype.val = .TpOff t := by rw [h]; rfl
         rw [e] at push
         simp only [push,bind_ok,bind_tc_ok,ite_true,ite_self,ite_false,Bool.true_eq_false,Bool.false_eq_true])
      | (rename_i h
         have lib := l.shared
         first
         | (have e : ownSlot t s.rtype.val = .TlsIndex t := by rw [h]; rfl
            rw [e] at push
            simp only [lib,massert,ite_true,push,bind_ok,bind_tc_ok])
         | (have e : ownSlot t s.rtype.val = .TlsLdIndex := by rw [h]; rfl
            rw [e] at push
            simp only [lib,massert,ite_true,push,bind_ok,bind_tc_ok])
         | (have e : ownSlot t s.rtype.val = .TlsDesc t := by rw [h]; rfl
            rw [e] at push
            simp only [lib,push,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]))
      | skip
    simp only [offsets,descriptors,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with v | v | v | v | v | v | v | v | v | v
    · exact (other 22#u32 (by assumption) v).elim
    · exact (other 44#u32 (by assumption) v).elim
    · exact (other 47#u32 (by assumption) v).elim
    · exact (other 50#u32 (by assumption) v).elim
    · exact (other 19#u32 (by assumption) v).elim
    · exact (other 20#u32 (by assumption) v).elim
    · exact (other 34#u32 (by assumption) v).elim
    · exact (other 45#u32 (by assumption) v).elim
    · exact (other 48#u32 (by assumption) v).elim
    · exact (other 51#u32 (by assumption) v).elim
  unfold X86.record_got_need
  split
  case h_30 =>
    refine (Straight.pass need _).trans ?_
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
  all_goals (rename_i h; revert type_; rw [h]; exact fun x => absurd x (by decide))

theorem own_address (target : Full.got_target s = ok t) (text : X86Section) (a : Demands) (room : a.got.val.length < Std.Usize.max) (type_ : s.rtype.val ∈ kept) :
    ∃ v, v.val = a.got.val ++ [ownSlot t s.rtype.val] ∧ X86.record_got_need m s text a = ok (.Ok 0#usize,{a with got := v}) := by
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.got (GotEntry.Addr t) (by scalar_tac))
  refine ⟨v,by simp only [ownSlot,type_,ite_true]; simpa using is,?_⟩
  simp only [kept,List.mem_cons,List.not_mem_nil,or_false] at type_
  unfold X86.record_got_need
  rcases type_ with h | h | h | h
  · rw [show s.rtype = 3#u32 from UScalar.eq_of_val_eq h]; simp only [target,push,bind_ok,bind_tc_ok]; rfl
  · rw [show s.rtype = 27#u32 from UScalar.eq_of_val_eq h]; simp only [target,push,bind_ok,bind_tc_ok]; rfl
  · rw [show s.rtype = 28#u32 from UScalar.eq_of_val_eq h]; simp only [target,push,bind_ok,bind_tc_ok]; rfl
  · rw [show s.rtype = 30#u32 from UScalar.eq_of_val_eq h]; simp only [target,push,bind_ok,bind_tc_ok]; rfl

/-- The full path asks for the slot alone. -/
theorem own_full (free : Full.interposable s = ok none) (text : X86Section) (a : Demands) (id : bald_input_types.SectionRelocationId)
    (type_ : s.rtype.val ∈ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors) : X86.full m s text a id = X86.record_got_need m s text a := by
  have no (n : Std.U32) (h : n.val ∉ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors) : s.rtype ≠ n := fun e => h (e ▸ type_)
  have shared : Full.shared s = ok s.cx.shared := rfl
  have reject : X86.reject_pie_absolute m s = ok (.Ok false) := by
    unfold X86.reject_pie_absolute
    split
    · split
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl
  have leaves : X86.leaves_image m s = ok false := by
    unfold X86.leaves_image
    split
    · split
      all_goals first
        | (rename_i h; exact absurd h (no _ (by decide)))
        | simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl
  have weak : Full.settled_weak s text.executable = ok false := by
    unfold Full.settled_weak
    simp only [shared,bind_ok,bind_tc_ok,GF_UNDEFINED_WEAK,show (1#u8 <<< 5#i32 : Result Std.U8) = ok 32#u8 by rw [Straight.shl _ _ (by decide)]; rfl,lift]
    repeat' split
    all_goals first
      | rfl
      | (rename_i h; exact absurd h (no _ (by decide)))
  have pc : ¬s.rtype = bald_elf_types.R_X86_64_PC64 := no _ (by simp only [bald_elf_types.R_X86_64_PC64]; decide)
  unfold X86.full
  simp only [shared,reject,leaves,weak,free,pc,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,Bool.false_eq_true,
    ite_false,ite_true,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
  split
  · split
    · rename_i h; exact absurd h (no _ (by decide))
    · rename_i h; exact absurd h (no _ (by decide))
    · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  · rfl

#print axioms own_address
#print axioms own_thread
#print axioms own_full
end Scan.Slots
