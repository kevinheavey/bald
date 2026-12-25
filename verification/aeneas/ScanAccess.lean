import ScanFull
import ScanEvex
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! The accesses to a thread-local variable that need no call. -/
namespace Scan.Static
open Scan.Forms
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The accesses that Bald takes on their own and whose symbol has to be thread-local. -/
def alone : List Nat := [22,34,44,45,50]

/-- The reference rewrites the access at this row alone. -/
def Single (l : List Nat) (x : LinkCrel.Record) : Prop :=
  x.code = 35 ∧ (l.drop x.offset).take 2 = [0xff,0x10] ∨ x.addend = minusFour ∧ x.offset + 4 ≤ l.length ∧
    ((x.code = 22 ∧ (ieForm (before l x.offset 3)).isSome) ∨ (x.code = 34 ∧ (descForm (before l x.offset 3)).isSome) ∨
      (x.code = 44 ∧ (apxForm 0x8b (before l x.offset 4)).isSome) ∨ (x.code = 45 ∧ (apxForm 0x8d (before l x.offset 4)).isSome) ∨
      (x.code = 50 ∧ (evexForm (before l x.offset 6)).isSome))

/-- This symbol belongs to a thread-local variable or another file, or to a thread-local section. -/
def Local (obj : bald_input_types.ObjectFile) (n : Std.Usize) : Prop := ∀ s, obj.symbols.val[n.val]? = some s →
  s.st_info &&& 15#u8 = 6#u8 ∨ s.st_shndx = 0#u16 ∨ ∃ k h, bald_input_types.ObjectFile.sym_real_section obj n = ok (some k) ∧
    obj.sections.val[k.val]? = some h ∧ h.sh_flags &&& 1024#u64 ≠ 0#u64

/-- Bald looks at the symbol of no R_X86_64_TLSDESC_CALL. -/
theorem thread_local (s : Full) (own : s.rtype.val ≠ 35 → Local s.cx.obj s.si) : require_tls_symbol s = ok (.Ok ()) := by
  unfold require_tls_symbol
  have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym) s.cx.obj.symbols s.si =
      ok s.cx.obj.symbols.val[s.si.val]? := rfl
  split
  swap
  · rfl
  split
  swap
  · rfl
  rename_i call
  replace own := own fun no => by
    exact bne_iff_ne.mp call (UScalar.eq_of_val_eq (by rw [no]; simp only [bald_elf_types.R_X86_64_TLSDESC_CALL]; rfl))
  rw [found]
  simp only [bind_ok,bind_tc_ok]
  cases is : s.cx.obj.symbols.val[s.si.val]? with
  | none => rfl
  | some x =>
    simp only [bald_elf_abi.Sym.sym_type,bald_elf_abi.Sym.is_undef,bind_ok,bind_tc_ok,bald_elf_types.STT_TLS,bald_elf_abi.SHN_UNDEF]
    rcases own x is with h | h | ⟨k,h,real,sec,flag⟩
    · simp [h]
    · simp only [h,decide_true,ite_true,ite_self]
    · split
      swap
      · rfl
      split
      · rfl
      have cast : (UScalar.cast .Usize k : Std.Usize).val = k.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by have := k.hBounds; have : k.val < 2^32 := this; scalar_tac)
      have shdr : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr) s.cx.obj.sections
          (UScalar.cast .Usize k) = ok (some h) := by
        change ok (s.cx.obj.sections.val[(UScalar.cast .Usize k : Std.Usize).val]?) = _
        rw [cast,sec]
      unfold non_tls_target
      simp only [real,bind_ok,bind_tc_ok,core.option.Option.is_some_and,bald_input_types.SectionId.index,shdr,
        non_tls_target.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once,
        non_tls_target.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared4ShdrBool.call_once,bald_elf_types.SHF_TLS,
        show (1#u64 <<< 10#i32 : Result Std.U64) = ok 1024#u64 by rw [Straight.shl _ _ (by decide)]; rfl,lift,
        bne_iff_ne,ne_eq,flag,not_false_eq_true,decide_true,ite_true]

theorem starts (x w : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 x w = ok (decide (w.val <+: x.val)) := by
  rw [core.slice.Slice.starts_with_u8]
  congr 1
  rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_eq,List.prefix_iff_eq_take,List.prefix_iff_eq_take,
    List.length_map,← List.map_take]
  exact ⟨fun h => List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) h,fun h => congrArg _ h⟩

theorem four (r : bald_elf_abi.Rela) (h : (row r).addend = minusFour) : r.r_addend = (-4)#i64 := by
  have : r.r_addend.bv.toNat = 2^64-4 := h
  have : r.r_addend.bv = (-4)#i64.bv := BitVec.eq_of_toNat_eq this
  exact (IScalar.eq_equiv_bv_eq _ _).mpr this

/-- In a static link Bald records no demand for an access that the reference rewrites. -/
theorem access (self : X86) (first_ : self.options.initial_exec = none) (s : Full) (text : X86Section)
    (out : bald_reloc_scan_loop.demands.Demands) (shared : s.cx.shared = false) (wide : s.cx.obj.elf32 = false)
    (even : s.flags.val % 2 = 0) (same : s.rtype.val = (row s.rela).code) (own : s.rtype.val ≠ 35 → Local s.cx.obj s.si)
    (inside : (row s.rela).offset ≤ text.bytes.val.length) (room : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (single : Single (nats text.bytes) (row s.rela)) :
    X86.record_got_need self s text out = ok (.Ok 0#usize,out) := by
  suffices need : X86.scan_tls_need self s text out = ok (.Ok (some 0#usize),out) by
    have kind : s.rtype.val ∈ accesses := by
      rw [same]
      rcases single with ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩ <;> rw [h] <;> decide
    unfold X86.record_got_need
    split
    case h_30 => 
      refine (Straight.pass need _).trans ?_
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    all_goals (rename_i h; revert kind; rw [h]; exact fun kind => absurd kind (by decide))
  have none_ := interposable s even
  have thread := thread_local s own
  unfold X86.scan_tls_need
  simp only [Full.shared,shared,none_,thread,first_,core.option.Option.is_some_and,core.option.Option.is_some,Option.isSome_none,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
  unfold Single at single
  rw [← same] at single
  have legal : s.rtype.val ∈ accesses := by
    rcases single with ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩ <;> rw [h] <;> decide
  simp only [show (row s.rela).offset = s.rela.r_offset.val from rfl] at single
  split
  case h_1 | h_2 =>
    rename_i h
    have v := congrArg (·.val) h
    first | replace v : s.rtype.val = 22 := v | replace v : s.rtype.val = 44 := v
    rw [v] at single
    have g := gottpoff_exact s.rtype text.bytes s.rela.r_offset inside room
    have some_ : (ie s.rtype.val (nats text.bytes) s.rela.r_offset.val).isSome := by
      obtain ⟨_,fits,form⟩ := single.resolve_left (fun x => absurd x.1 (by decide))
      have fits : s.rela.r_offset.val + 4 ≤ (nats text.bytes).length := fits
      rw [v]
      simp only [ie,fits,ite_true]
      simpa using form
    simp only [g,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,Option.isSome_map,some_,ite_true]
  case h_3 =>
    rename_i h
    have v : s.rtype.val = 50 := congrArg (·.val) h
    rw [v] at single
    obtain ⟨addend,fits,form⟩ := single.resolve_left (fun x => absurd x.1 (by decide))
    obtain ⟨o,run,is⟩ := evex_exact text.bytes s.rela.r_offset s.rela.r_addend inside room
    have some_ : o.isSome := by
      rw [is]
      have a := four s.rela addend
      have b : s.rela.r_offset.val + 4 ≤ text.bytes.val.length := by rw [← size]; exact fits
      simpa [a,b] using form
    simp only [run,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,some_,ite_true]
  case h_7 =>
    rename_i h
    have v : s.rtype.val = 34 := congrArg (·.val) h
    rw [v] at single
    obtain ⟨_,fits,form⟩ := single.resolve_left (fun x => absurd x.1 (by decide))
    have apx : decide (s.rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) = false := by
      rw [h]; simp only [bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC]; decide
    have some_ : desc false (nats text.bytes) s.rela.r_offset.val = true := by
      have form : (descForm (before (nats text.bytes) s.rela.r_offset.val 3)).isSome := by simpa using form
      simp only [desc,form,Bool.false_eq_true,ite_false,Bool.and_true,decide_eq_true_eq]
      exact fits
    simp only [apx,wide,tlsdesc_exact text.bytes s.rela.r_offset false inside room,some_,bind_ok,bind_tc_ok,
      Bool.false_eq_true,ite_false,ite_true]
  case h_8 =>
    rename_i h
    have v : s.rtype.val = 45 := congrArg (·.val) h
    rw [v] at single
    obtain ⟨_,fits,form⟩ := single.resolve_left (fun x => absurd x.1 (by decide))
    have apx : decide (s.rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) = true := by
      rw [h]; simp only [bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC]; decide
    have some_ : desc true (nats text.bytes) s.rela.r_offset.val = true := by
      have form : (apxForm 0x8d (before (nats text.bytes) s.rela.r_offset.val 4)).isSome := by simpa using form
      simp only [desc,form,ite_true,Bool.and_true,decide_eq_true_eq]
      exact fits
    simp only [apx,wide,tlsdesc_exact text.bytes s.rela.r_offset true inside room,some_,bind_ok,bind_tc_ok,
      Bool.false_eq_true,ite_false,ite_true]
  case h_11 =>
    rename_i h
    have v : s.rtype.val = 35 := congrArg (·.val) h
    rw [v] at single
    have seq : ((nats text.bytes).drop s.rela.r_offset.val).take 2 = [0xff,0x10] := by
      rcases single with ⟨_,h⟩ | ⟨_,_,h⟩
      · exact h
      · simp at h
    obtain ⟨off,cast,at_⟩ := offset_exact text.bytes s.rela.r_offset inside
    have cut : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) text.bytes ⟨off⟩ =
        ok (some (text.bytes.drop off)) := ite_eq_left (by change off.val ≤ _; rw [at_]; exact inside)
    have pre : ([255#u8,16#u8] : List Std.U8) <+: text.bytes.val.drop off.val := by
      rw [List.prefix_iff_eq_take]
      have one : Function.Injective (fun x : Std.U8 => x.val) := fun _ _ => UScalar.eq_of_val_eq
      apply List.map_injective_iff.mpr one
      rw [at_,List.map_take,List.map_drop]
      exact seq.symm
    have begins : core.slice.Slice.starts_with core.cmp.PartialEqU8 (text.bytes.drop off)
        (Array.to_slice (Array.make 2#usize [255#u8,16#u8])) = ok true := by
      rw [starts]
      exact congrArg ok (decide_eq_true (by simpa [Slice.drop,Array.make,Array.to_slice] using pre))
    rw [cast]
    simp only [bind_ok,bind_tc_ok,cut,core.option.Option.unwrap_or_default,lift,begins,ite_true,Bool.false_eq_true,ite_false]
  case h_12 =>
    simp only [accesses,List.mem_cons,List.not_mem_nil,or_false] at legal
    have of (n : Std.U32) (no : s.rtype = n → False) (v : s.rtype.val = n.val) : False := no (UScalar.eq_of_val_eq v)
    rcases legal with v | v | v | v | v | v
    · exact (of 22#u32 (by assumption) v).elim
    · exact (of 34#u32 (by assumption) v).elim
    · exact (of 35#u32 (by assumption) v).elim
    · exact (of 44#u32 (by assumption) v).elim
    · exact (of 45#u32 (by assumption) v).elim
    · exact (of 50#u32 (by assumption) v).elim
  all_goals
    rename_i h
    revert legal
    rw [h]
    exact fun legal => absurd legal (by decide)

#print axioms access
end Scan.Static
