import ScanSite
import ScanClasses
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
/-! Every relocation that the reference accepts in a static link: its class,
and what the scan does with it. -/
namespace Scan.Static
open Scan.Forms bald_reloc_scan_loop
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The class that the table gives to a type it knows. -/
theorem known (self : X86) (obj : bald_input_types.ObjectFile) (r : bald_elf_abi.Rela)
    (odd : Scan.Classes.look self.classes (row r).code % 2 = 1) : ∃ c : Std.U8, X86.class_of self obj r = ok (.Ok c) ∧
      c.val = Scan.Classes.look self.classes (row r).code := by
  obtain ⟨t,rt,vt⟩ := code r
  have cast : (UScalar.cast .Usize t : Std.Usize).val = (row r).code := by
    rw [UScalar.cast_val_eq,← vt]
    exact Nat.mod_eq_of_lt (by have := t.hBounds; have : t.val < 2^32 := this; scalar_tac)
  have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) (Array.to_slice self.classes)
      (UScalar.cast .Usize t) = ok self.classes.val[(row r).code]? := by
    have : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) (Array.to_slice self.classes)
      (UScalar.cast .Usize t) = ok (Array.to_slice self.classes).val[(UScalar.cast .Usize t : Std.Usize).val]? := rfl
    rw [this,cast]
    simp [Array.to_slice]
  refine ⟨(self.classes.val[(row r).code]?).getD 0#u8,?_,rfl⟩
  have bit : ¬((self.classes.val[(row r).code]?).getD 0#u8 &&& 1#u8) = 0#u8 := by
    intro h
    have := congrArg (·.val) h
    simp only [UScalar.val_and] at this
    have low := Nat.and_two_pow_sub_one_eq_mod ((self.classes.val[(row r).code]?).getD 0#u8).val 1
    have : ((self.classes.val[(row r).code]?).getD 0#u8).val % 2 = 0 := low.symm.trans this
    unfold Scan.Classes.look at odd
    omega
  have one : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_KNOWN = ok 1#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_KNOWN]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold X86.class_of
  simp only [rt,found,one,lift,bind_ok,bind_tc_ok,core.option.Option.copied]
  have : core.option.Option.unwrap_or self.classes.val[(row r).code]? 0#u8 = (self.classes.val[(row r).code]?).getD 0#u8 := by
    cases self.classes.val[(row r).code]? <;> rfl
  rw [this]
  exact ite_eq_right bit

/-- The types without a slot that a static link can have. -/
def plain : List Nat := [0,1,2,4,10,11,12,13,14,15,17,18,21,23,24,25,26,29,31,32,33]

/-- The reference reads the field of this type as it is, or rewrites the access alone or with the next row. -/
def Accepted (l : List Nat) (obj : bald_input_types.ObjectFile) (x : LinkCrel.Record) (next : Option bald_elf_abi.Rela) : Prop :=
  x.code ∈ plain ∨ Single l x ∨ ∃ y, next = some y ∧ Call l obj x (row y)

theorem type_bits (symbols : Bool) (c : Std.U8) (n : Nat)
    (is : c.val = Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ symbols then 128 else 0) :
    (n ∈ plain → c &&& 12#u8 = 0#u8) ∧ (n ∈ 19 :: 20 :: accesses → c &&& 12#u8 ≠ 0#u8) := by
  constructor
  · rw [masked,is]
    have : ∀ n ∈ plain, ∀ s : Bool, (Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ s then 128 else 0) &&& 12 = 0 := by decide
    exact fun h => this n h symbols
  · rw [ne_eq,masked,is]
    have : ∀ n ∈ 19 :: 20 :: accesses, ∀ s : Bool,
        ¬(Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ s then 128 else 0) &&& 12 = 0 := by decide
    exact fun h => this n h symbols

theorem odds (symbols : Bool) (n : Nat) (h : n ∈ plain ++ 19 :: 20 :: accesses) :
    (Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ symbols then 128 else 0) % 2 = 1 := by
  have : ∀ n ∈ plain ++ 19 :: 20 :: accesses, ∀ s : Bool,
      (Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ s then 128 else 0) % 2 = 1 := by decide
  exact this n h symbols

/-- In a static link with fixed addresses, Bald accepts each relocation that
the reference accepts, and asks for no GOT slot. The demands stay as they are,
apart from what a call to a hidden symbol notes, which keeps `keep`. -/
theorem no_slot (self : X86) (first_ : self.options.initial_exec = none) (symbols absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false false symbols false absolute = ok self.classes)
    (s : Site) (text : X86Section) (a : demands.Demands) (program : Program s.cx) (home : Home s.cx (row s.rela).symbol) (pic : s.cx.common.pic = false)
    (keep : demands.Demands → Prop) (kept : keep a) (quiet : ∃ b, demands.Demands.local_call a s = ok b ∧ keep b)
    (small : s.shndx.val < 2^32 ∧ s.index.val < 2^32) (more : s.index.val + 1 ≤ Std.Usize.max)
    (next : Option bald_elf_abi.Rela)
    (after : ∀ i : Std.Usize, i.val = s.index.val + 1 → bald_reloc_records.Relocations.get s.relas i = ok next)
    (own : (row s.rela).code ∉ plain → ∀ n : Std.Usize, n.val = (row s.rela).symbol → Local s.cx.obj n)
    (inside : (row s.rela).offset ≤ text.bytes.val.length) (room : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (accepted : Accepted (nats text.bytes) s.cx.obj (row s.rela) next) :
    ∃ c n b, X86.class_of self s.cx.obj s.rela = ok (.Ok c) ∧ X86.site self c s text a = ok (.Ok n,b) ∧ keep b ∧
      (n.val = 0 ∧ ((row s.rela).code ∈ plain ∨ Single (nats text.bytes) (row s.rela)) ∨
        n.val = 1 ∧ (∃ y, next = some y ∧ Call (nats text.bytes) s.cx.obj (row s.rela) (row y)) ∧ c &&& 12#u8 ≠ 0#u8) := by
  obtain ⟨table_,built,looks⟩ := Scan.Classes.static_class symbols absolute
  have : table_ = self.classes := by rw [built] at table; simpa using table
  subst this
  have legal : (row s.rela).code ∈ plain ++ 19 :: 20 :: accesses := by
    rcases accepted with h | h | ⟨_,_,_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩
    · exact List.mem_append_left _ h
    · rcases h with ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩ <;> rw [h] <;> decide
    · rw [h]; decide
    · rw [h]; decide
  obtain ⟨c,run,is⟩ := known self s.cx.obj s.rela (by rw [looks]; exact odds symbols _ legal)
  rw [looks] at is
  obtain ⟨low,high⟩ := type_bits symbols c _ is
  obtain ⟨b,noted,same⟩ : ∃ b, Noted c s a b ∧ keep b := by
    unfold Noted
    obtain ⟨b,note,same⟩ := quiet
    split
    · exact ⟨b,note,same⟩
    · exact ⟨a,rfl,kept⟩
  rcases accepted with h | h | ⟨y,rfl,h⟩
  · exact ⟨c,_,b,run,ordinary self c s text a b program home (no_weak s text pic) noted (low h),same,.inl ⟨rfl,.inl h⟩⟩
  · refine ⟨c,_,b,run,tls_access self first_ c s text a b program home (no_weak s text pic) noted (high ?_) small (own ?_) inside room h,same,.inl ⟨rfl,.inr h⟩⟩
    all_goals rcases h with ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩ <;> rw [h] <;> decide
  · have access : c &&& 12#u8 ≠ 0#u8 := high (by obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := h <;> rw [h] <;> decide)
    exact ⟨c,_,b,run,tls_call self c s text a b program home (no_weak s text pic) noted access small more y after inside room h,same,.inr ⟨rfl,⟨y,rfl,h⟩,access⟩⟩

#print axioms no_slot
end Scan.Static
