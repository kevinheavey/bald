import ScanAccess
import SystemLinkScan
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
/-! The GOT slot that an x86-64 relocation asks for if the loader binds its symbol. -/
namespace Scan.Slots
open bald_got_key (GotEntry GotTarget)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The linker leaves this global to the loader and may not take the way through the slot out of the code. -/
structure Loaded (m : X86) (s : Full) (g : bald_input_types.GlobalId) : Prop where
  symbol : s.gidx = some g
  bound : Full.interposable s = ok (some g)
  fixed : s.flags &&& 2#u8 = 0#u8
  read : s.si.val < s.cx.obj.symbols.val.length
  /-- No other file makes accesses to it initial-exec. -/
  own : m.options.initial_exec = none

/-- The types with a slot for an address. The linker can change the code of those in `relaxed`. -/
def kept : List Nat := [3,27,28,30]
def relaxed : List Nat := [9,41,42,43,46,49]

variable {m : X86} {s : Full} {g : bald_input_types.GlobalId}

theorem Loaded.target (l : Loaded m s g) : Full.got_target s = ok (.Global g) := by
  obtain ⟨u,ru,_⟩ := Scan.Static.symbol s.rela
  simp only [Full.got_target,ru,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,target_of,l.symbol,
    GotTarget.global,bind_ok,bind_tc_ok]

theorem Loaded.stays (l : Loaded m s g) (x : bald_elf_abi.Sym) (pic ifuncs : Bool) : gotpcrel_relaxable (some s.flags) x pic ifuncs = ok false := by
  simp only [gotpcrel_relaxable,GF_RELAXABLE,show (1#u8 <<< 1#i32 : Result Std.U8) = ok 2#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
    l.fixed,lift,bind_ok,bind_tc_ok]
  rfl

/-- Every reference through the GOT to such a symbol asks for the slot with its address. -/
theorem address_slot (l : Loaded m s g) (text : X86Section) (a : Demands) (room : a.got.val.length < Std.Usize.max)
    (type_ : s.rtype.val ∈ kept ++ relaxed) : ∃ v, v.val = a.got.val ++ [.Addr (.Global g)] ∧
      X86.record_got_need m s text a = ok (.Ok 0#usize,{a with got := v, relaxable_got := a.relaxable_got || decide (s.rtype.val ∈ relaxed)}) := by
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.got (GotEntry.Addr (.Global g)) (by scalar_tac))
  refine ⟨v,by simpa using is,?_⟩
  obtain ⟨x,rx⟩ : ∃ x, Slice.index_usize s.cx.obj.symbols s.si = ok x := ⟨s.cx.obj.symbols.val[s.si.val]'l.read,by simp [Slice.index_usize,l.read]⟩
  obtain ⟨p,rp⟩ : ∃ p, (if m.options.pie = true then ok true else Full.shared s : Result Bool) = ok p := by
    split
    · exact ⟨_,rfl⟩
    · exact ⟨s.cx.shared,rfl⟩
  have other (n : Std.U32) (no : s.rtype = n → False) (v : s.rtype.val = n.val) : False := no (UScalar.eq_of_val_eq v)
  unfold X86.record_got_need
  split
  all_goals first
    | (rename_i h
       have no : s.rtype.val ∉ kept ++ relaxed := by rw [h]; decide
       exact absurd type_ no)
    | (rename_i h
       have e : decide (s.rtype.val ∈ relaxed) = false := by rw [h]; decide
       simp only [e,l.target,push,bind_ok,bind_tc_ok,Bool.or_false])
    | (rename_i h
       have e : decide (s.rtype.val ∈ relaxed) = true := by rw [h]; decide
       simp only [e,l.symbol,core.option.Option.is_some,Option.isSome_some,core.option.Option.map,
         X86.record_got_need.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8.call_once,rx,rp,l.stays,l.target,push,
         bald_x86_got_relax.GotUse.Insts.CoreCmpPartialEqGotUse.eq,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true,Bool.or_true]
       simp only [ite_true,decide_true,bind_ok,bind_tc_ok])
    | skip
  simp only [kept,relaxed,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_
  rcases type_ with v | v | v | v | v | v | v | v | v | v
  · exact (other 3#u32 (by assumption) v).elim
  · exact (other 27#u32 (by assumption) v).elim
  · exact (other 28#u32 (by assumption) v).elim
  · exact (other 30#u32 (by assumption) v).elim
  · exact (other 9#u32 (by assumption) v).elim
  · exact (other 41#u32 (by assumption) v).elim
  · exact (other 42#u32 (by assumption) v).elim
  · exact (other 43#u32 (by assumption) v).elim
  · exact (other 46#u32 (by assumption) v).elim
  · exact (other 49#u32 (by assumption) v).elim

/-- The types that load an offset from the thread pointer, and those that call for the address: with the module and offset, with a
descriptor, and with the module alone. -/
def offsets : List Nat := [22,44,47,50]
def descriptors : List Nat := [34,45,48,51]

/-- The slot of each access to a thread-local variable that the linker leaves as it is. -/
def threadSlot (g : bald_input_types.GlobalId) (t : Nat) : GotEntry :=
  if t ∈ offsets then .TpOff (.Global g) else if t ∈ descriptors then .TlsDesc (.Global g) else if t = 19 then .TlsIndex (.Global g) else .TlsLdIndex

/-- An access to a thread-local variable that the loader binds asks for its slot. Outside shared libraries this is about the offset from the
thread pointer, since the linker rewrites the other accesses. -/
theorem thread_slot (l : Loaded m s g) (thread : Scan.Static.Local s.cx.obj s.si) (text : X86Section) (a : Demands) (room : a.got.val.length < Std.Usize.max)
    (type_ : s.rtype.val ∈ offsets ∨ s.cx.shared = true ∧ s.rtype.val ∈ 19 :: 20 :: descriptors) :
    ∃ v, v.val = a.got.val ++ [threadSlot g s.rtype.val] ∧ X86.record_got_need m s text a = ok (.Ok 0#usize,{a with got := v}) := by
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.got (threadSlot g s.rtype.val) (by scalar_tac))
  refine ⟨v,by simpa using is,?_⟩
  have all_ : s.rtype.val ∈ offsets ++ 19 :: 20 :: descriptors := by
    rcases type_ with h | ⟨_,h⟩
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
  have other (n : Std.U32) (no : s.rtype = n → False) (v : s.rtype.val = n.val) : False := no (UScalar.eq_of_val_eq v)
  have need : X86.scan_tls_need m s text a = ok (.Ok (some 0#usize),{a with got := v}) := by
    unfold X86.scan_tls_need
    simp only [Full.shared,l.bound,l.own,l.target,Scan.Static.thread_local s (fun _ => thread),core.option.Option.is_some_and,core.option.Option.is_some,
      Option.isSome_some,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    split
    all_goals first
      | (rename_i h
         have no : s.rtype.val ∉ offsets ++ 19 :: 20 :: descriptors := by rw [h]; decide
         exact absurd all_ no)
      | (rename_i h
         have e : threadSlot g s.rtype.val = .TpOff (.Global g) := by rw [h]; rfl
         rw [e] at push
         simp only [push,bind_ok,bind_tc_ok,ite_true,ite_self])
      | (rename_i h
         have lib : s.cx.shared = true := by
           rcases type_ with x | x
           · rw [h] at x; exact absurd x (by decide)
           · exact x.1
         first
         | (have e : threadSlot g s.rtype.val = .TlsIndex (.Global g) := by rw [h]; rfl
            rw [e] at push
            simp only [lib,massert,ite_true,push,bind_ok,bind_tc_ok])
         | (have e : threadSlot g s.rtype.val = .TlsLdIndex := by rw [h]; rfl
            rw [e] at push
            simp only [lib,massert,ite_true,push,bind_ok,bind_tc_ok])
         | (have e : threadSlot g s.rtype.val = .TlsDesc (.Global g) := by rw [h]; rfl
            rw [e] at push
            simp only [lib,push,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]))
      | skip
    simp only [offsets,descriptors,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at all_
    rcases all_ with v | v | v | v | v | v | v | v | v | v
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
  all_goals (rename_i h; revert all_; rw [h]; exact fun x => absurd x (by decide))

/-- The kind of a slot, as the reference names it. -/
def slotKind : GotEntry → Option SystemLink.Slot
  | .Addr _ => some .address | .TpOff _ => some .threadOffset | .TlsDesc _ => some .descriptor | .TlsIndex _ => some .general
  | .TlsLdIndex => some .module | _ => none

/-- The reference gives each type the same kind of slot. -/
theorem same_slot (g : bald_input_types.GlobalId) :
    (∀ t ∈ kept ++ relaxed, (SystemLink.X86.rule t).bind (·.value.slot) = slotKind (.Addr (.Global g))) ∧
      ∀ t ∈ offsets ++ 19 :: 20 :: descriptors, (SystemLink.X86.rule t).bind (·.value.slot) = slotKind (threadSlot g t) := by
  constructor
  · simp only [slotKind]; decide
  · intro t h
    simp only [offsets,descriptors,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

#print axioms address_slot
#print axioms thread_slot
#print axioms same_slot
end Scan.Slots
