import CoffDecode

/-! Bald and the Lean linker read the same file header. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open Stub (field unsigned)
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords CoffSymbols
namespace CoffHeader
set_option linter.unusedSimpArgs false

private theorem same_bytes (l : List Std.U8) (m : List UInt8) (k : List Std.U8) (is : m = k.map LinkBytes.raw) :
    ((bytes l).toList == m) = (k.map UScalar.val == l.map UScalar.val) := by
  subst is
  have raw_inj : Function.Injective LinkBytes.raw := fun a b h => by
    have := congrArg UInt8.toNat h
    exact UScalar.eq_of_val_eq (by simpa [LinkBytes.raw] using this)
  have val_inj : Function.Injective (UScalar.val : Std.U8 → Nat) := fun a b h => UScalar.eq_of_val_eq h
  have : (bytes l).toList = l.map LinkBytes.raw := by rw [ByteArray.toList_eq_data]; simp [bytes]
  rw [this]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,(List.map_injective_iff.mpr raw_inj).eq_iff,(List.map_injective_iff.mpr val_inj).eq_iff]
  exact eq_comm

/-- **A file is a big object for Bald exactly if it is for the Lean linker.** -/
theorem big_exact (data : Slice Std.U8) : bald_coff_archive.is_bigobj data = ok (PeLink.isBig (bytes data.val)) := by
  have head (l : List Std.U8) (n : Std.Usize) (a : Std.Array Std.U8 n) (m : List UInt8) (is : m = a.val.map LinkBytes.raw) (p : Nat) (enough : p+n.val ≤ l.length) :
      (((bytes l).extract p (p+n.val)).toList == m) = (a.val.map UScalar.val == (field l p n.val).map UScalar.val) := by
    rw [LinkFields.bytes_extract,same_bytes _ _ _ is]
  have short (l : List Std.U8) (p n : Nat) (m : List UInt8) (len : m.length = n) (some_ : 0 < n) (less : l.length < p+n) : (((bytes l).extract p (p+n)).toList == m) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg List.length e
    rw [LinkFields.bytes_extract,ByteArray.toList_eq_data] at this
    simp [bytes,field] at this
    omega
  have first : core.slice.Slice.starts_with core.cmp.PartialEqU8 data (Array.make 4#usize [0#u8,0#u8,255#u8,255#u8]).to_slice =
      ok (PeLink.anonymous (bytes data.val)) := by
    unfold core.slice.Slice.starts_with PeLink.anonymous
    have len : (Array.make 4#usize [0#u8,0#u8,255#u8,255#u8]).to_slice.length = 4 := by simp
    by_cases enough : 4 ≤ data.val.length
    · rw [ite_eq_left (by rw [len]; exact enough),core.slice.cmp.PartialEqSlice.eq_u8]
      have := head data.val 4#usize (Array.make 4#usize [0#u8,0#u8,255#u8,255#u8]) [0,0,0xff,0xff] (by rfl) 0 (by simpa using enough)
      simp only [UScalar.ofNatCore_val_eq,Nat.zero_add] at this
      rw [this]
      simp [field]
    · rw [ite_eq_right (by rw [len]; exact enough)]
      rw [show (4 : Nat) = 0+4 from rfl,short data.val 0 4 _ rfl (by decide) (by omega)]
  unfold bald_coff_archive.is_bigobj PeLink.isBig
  simp only [lift,first,bind_ok,bind_tc_ok]
  cases PeLink.anonymous (bytes data.val) with
  | false => rfl
  | true =>
    simp only [ite_true,Bool.true_and,core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
    by_cases enough : 28 ≤ data.val.length
    · rw [ite_eq_left (show (12#usize : Std.Usize) ≤ 28#usize ∧ (28#usize : Std.Usize) ≤ data.length from ⟨by decide,by simpa using enough⟩)]
      have := head data.val 16#usize (Array.make 16#usize [199#u8,161#u8,186#u8,209#u8,238#u8,186#u8,169#u8,75#u8,175#u8,32#u8,250#u8,246#u8,106#u8,164#u8,220#u8,184#u8])
        PeLink.bigClass (by rfl) 12 (by simpa using enough)
      simp only [UScalar.ofNatCore_val_eq] at this
      change _ = ok (((bytes data.val).extract 12 (12+16)).toList == PeLink.bigClass)
      rw [this]
      simp only [bind_ok,bind_tc_ok,core.option.PartialEqOption.eq,core.cmp.PartialEqShared,core.cmp.impls.PartialEqShared.eq,Slice.Insts.CoreCmpPartialEqSlice,
        core.slice.cmp.PartialEqSlice.eq_u8]
      congr 1
      rw [Bool.beq_comm]
      simp [field,List.slice]
    · rw [ite_eq_right fun no => enough (by simpa using no.2)]
      rw [show (28 : Nat) = 12+16 from rfl,short data.val 12 16 _ rfl (by decide) (by omega)]
      simp [core.option.PartialEqOption.eq]

/-! ### Fields -/

theorem back {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | _ => simp_all

/-- Such a run ends with an error. -/
local macro "dead" h:ident : tactic => `(tactic| (exfalso; (repeat (obtain ⟨_,_,$h⟩ := back $h)); (simp at $h:ident)))

/-- What Bald has of the file header, and where the section headers start. -/
structure Same (h : PeLink.Header) (o : bald_coff_types.ObjectHeader) (first : Std.Usize) (f : SymbolFormat) : Prop where
  machine : (if o.machine.val = 0 then .ok none else some <$> PeLink.machineOf o.machine.val) = Except.ok (ε := String) h.machine
  sections : o.number_of_sections.val = h.sections
  table : o.pointer_to_symbol_table.val = h.table
  rows : o.number_of_symbols.val = h.rows
  first_ : first.val = h.first
  format : f = if h.width = 20 then .BigObj else .Regular
  width : h.width = 18 ∨ h.width = 20

/-- The fields that the Lean linker reads. -/
theorem lean_parts {b : ByteArray} {h : PeLink.Header} (lean : PeLink.header b = .ok h) :
    (∃ word, CoreLink.field b (if PeLink.isBig b then 6 else 0) 2 = .ok word ∧ (if word = 0 then .ok none else some <$> PeLink.machineOf word) = Except.ok (ε := String) h.machine) ∧
    (if PeLink.isBig b then CoreLink.field b 44 4 = .ok h.sections ∧ h.first = 56 ∧ CoreLink.field b 48 4 = .ok h.table ∧ CoreLink.field b 52 4 = .ok h.rows ∧ h.width = 20
      else CoreLink.field b 2 2 = .ok h.sections ∧ (∃ n, CoreLink.field b 16 2 = .ok n ∧ h.first = 20+n) ∧ CoreLink.field b 8 4 = .ok h.table ∧
        CoreLink.field b 12 4 = .ok h.rows ∧ h.width = 18) ∧
    h.first+40*h.sections ≤ b.size ∧ (h.rows = 0 ∨ h.first+40*h.sections ≤ h.table) ∧ h.table+h.rows*h.width ≤ b.size := by
  unfold PeLink.header at lean
  dsimp only at lean
  obtain ⟨word,hw,lean⟩ := CoreLink.bind_ok.mp lean
  split at lean <;> rename_i zero <;> obtain ⟨machine,hm,lean⟩ := CoreLink.bind_ok.mp lean <;>
    (have hm : (if word = 0 then .ok none else some <$> PeLink.machineOf word) = Except.ok (ε := String) machine := by
      simp only [beq_iff_eq] at zero
      simp only [zero,ite_true,ite_false]
      exact hm) <;>
    split at lean <;> rename_i big
  all_goals simp only [big,ite_true,ite_false,Bool.false_eq_true] at hw ⊢
  · obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f3,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨g,made,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c3,lean⟩ := CoreLink.bind_ok.mp lean
    cases made; cases lean
    have c1 := CoreLink.require_ok.mp c1
    have c2 := CoreLink.require_ok.mp c2
    have c3 := CoreLink.require_ok.mp c3
    simp only [decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at c1 c2 c3
    exact ⟨⟨word,hw,hm⟩,⟨f1,rfl,f2,f3,rfl⟩,c1,c2,c3⟩
  · obtain ⟨_,f1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨n,f2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f3,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f4,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨g,made,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c3,lean⟩ := CoreLink.bind_ok.mp lean
    cases made; cases lean
    have c1 := CoreLink.require_ok.mp c1
    have c2 := CoreLink.require_ok.mp c2
    have c3 := CoreLink.require_ok.mp c3
    simp only [decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at c1 c2 c3
    exact ⟨⟨word,hw,hm⟩,⟨f1,⟨n,f2,rfl⟩,f3,f4,rfl⟩,c1,c2,c3⟩
  · obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f3,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨g,made,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c3,lean⟩ := CoreLink.bind_ok.mp lean
    cases made; cases lean
    have c1 := CoreLink.require_ok.mp c1
    have c2 := CoreLink.require_ok.mp c2
    have c3 := CoreLink.require_ok.mp c3
    simp only [decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at c1 c2 c3
    exact ⟨⟨word,hw,hm⟩,⟨f1,rfl,f2,f3,rfl⟩,c1,c2,c3⟩
  · obtain ⟨_,f1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨n,f2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f3,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,f4,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨g,made,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨_,c3,lean⟩ := CoreLink.bind_ok.mp lean
    cases made; cases lean
    have c1 := CoreLink.require_ok.mp c1
    have c2 := CoreLink.require_ok.mp c2
    have c3 := CoreLink.require_ok.mp c3
    simp only [decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at c1 c2 c3
    exact ⟨⟨word,hw,hm⟩,⟨f1,⟨n,f2,rfl⟩,f3,f4,rfl⟩,c1,c2,c3⟩

theorem header_exact {name_ : Str} {data : Slice Std.U8} {o : bald_coff_types.ObjectHeader} {first : Std.Usize} {f : SymbolFormat} {h : PeLink.Header}
    (run : object_header_at name_ data = ok (.Ok (o,first,f))) (lean : PeLink.header (bytes data.val) = .ok h) : Same h o first f := by
  obtain ⟨⟨word,hw,hm⟩,parts,_⟩ := lean_parts lean
  unfold object_header_at at run
  simp only [big_exact,lift,bind_ok,bind_tc_ok] at run
  split at run
  · dead run
  rename_i enough
  obtain ⟨zeros,_,run⟩ := back run
  split at run
  · dead run
  cases big : PeLink.isBig (bytes data.val) with
  | true =>
    rw [big] at run hw parts
    simp only [ite_true] at run hw parts
    obtain ⟨f1,first_,f2,f3,width⟩ := parts
    have room := (PeLink.field_ok f3).1
    rw [LinkBytes.bytes_size] at room
    obtain ⟨r,found,rb⟩ := record_at (N := 56#usize) data 0#usize (by simpa using room)
    have rb : r.bytes.val = field data.val 0 (56#usize : Std.Usize).val := rb
    obtain ⟨v4,r4,_⟩ := u16_at rb 4#usize (by decide) (by decide)
    obtain ⟨v6,r6,a6⟩ := u16_at rb 6#usize (by decide) (by decide)
    obtain ⟨v44,r44,a44⟩ := u32_at rb 44#usize (by decide) (by decide)
    obtain ⟨v8,r8,_⟩ := u32_at rb 8#usize (by decide) (by decide)
    obtain ⟨v48,r48,a48⟩ := u32_at rb 48#usize (by decide) (by decide)
    obtain ⟨v52,r52,a52⟩ := u32_at rb 52#usize (by decide) (by decide)
    simp only [UScalar.ofNatCore_val_eq,Nat.zero_add] at a6 a44 a48 a52
    simp only [found,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,r4,r6,r44,r8,r48,r52,bind_ok,bind_tc_ok] at run
    have same : Same h ⟨v6,v44,v8,v48,v52,0#u16,0#u16⟩ 56#usize .BigObj := {
      machine := by show (if v6.val = 0 then _ else some <$> PeLink.machineOf v6.val) = _; rw [a6,← (PeLink.field_ok hw).2]; exact hm
      sections := a44.trans (PeLink.field_ok f1).2.symm, table := a48.trans (PeLink.field_ok f2).2.symm, rows := a52.trans (PeLink.field_ok f3).2.symm
      first_ := first_.symm, format := by rw [width]; rfl, width := .inr width }
    split at run
    · dead run
    split at run
    · obtain ⟨_,_,run⟩ := back run
      split at run
      · simp at run; obtain ⟨rfl,rfl,rfl⟩ := run; exact same
      · dead run
    · simp at run; obtain ⟨rfl,rfl,rfl⟩ := run; exact same
  | false =>
    rw [big] at run hw parts
    simp only [Bool.false_eq_true,ite_false] at run hw parts
    obtain ⟨f1,⟨n,f16,first_⟩,f2,f3,width⟩ := parts
    have room : 20 ≤ data.val.length := by
      have : object_header_at.SIZE.val = 20 := by simp [object_header_at.SIZE]
      rw [UScalar.lt_equiv,this] at enough
      simpa using enough
    obtain ⟨r,found,rb⟩ := record_at (N := 20#usize) data 0#usize (by simpa using room)
    have rb : r.bytes.val = field data.val 0 (20#usize : Std.Usize).val := rb
    obtain ⟨v0,r0,a0⟩ := u16_at rb 0#usize (by decide) (by decide)
    obtain ⟨v2,r2,a2⟩ := u16_at rb 2#usize (by decide) (by decide)
    obtain ⟨v4,r4,_⟩ := u32_at rb 4#usize (by decide) (by decide)
    obtain ⟨v8,r8,a8⟩ := u32_at rb 8#usize (by decide) (by decide)
    obtain ⟨v12,r12,a12⟩ := u32_at rb 12#usize (by decide) (by decide)
    obtain ⟨v16,r16,a16⟩ := u16_at rb 16#usize (by decide) (by decide)
    obtain ⟨v18,r18,_⟩ := u16_at rb 18#usize (by decide) (by decide)
    simp only [UScalar.ofNatCore_val_eq,Nat.zero_add] at a0 a2 a8 a12 a16
    obtain ⟨at_,p1,p2,av⟩ := Straight.plusSize object_header_at.SIZE (core.convert.num.FromUsizeU16.from v16) (by
      have := v16.bv.isLt; have : v16.val < 2^16 := this; simp [object_header_at.SIZE]; scalar_tac)
    simp only [found,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,r0,r2,r4,r8,r12,r16,r18,p1,p2,
      core.convert.IntoFrom.into,core.convert.FromU32U16,bind_ok,bind_tc_ok] at run
    have same : Same h ⟨v0,core.convert.num.FromU32U16.from v2,v4,v8,v12,v16,v18⟩ at_ .Regular := {
      machine := by show (if v0.val = 0 then _ else some <$> PeLink.machineOf v0.val) = _; rw [a0,← (PeLink.field_ok hw).2]; exact hm
      sections := by show (core.convert.num.FromU32U16.from v2).val = _; rw [(PeLink.field_ok f1).2,← a2]; simp
      table := a8.trans (PeLink.field_ok f2).2.symm, rows := a12.trans (PeLink.field_ok f3).2.symm
      first_ := by rw [av,first_,(PeLink.field_ok f16).2,← a16]; simp [object_header_at.SIZE]
      format := by rw [width]; rfl
      width := .inl width }
    obtain ⟨foreign,_,run⟩ := back run
    cases foreign with
    | true =>
      simp only [ite_true] at run
      obtain ⟨_,_,run⟩ := back run
      obtain ⟨_,_,run⟩ := back run
      obtain ⟨_,_,run⟩ := back run
      obtain ⟨_,_,run⟩ := back run
      obtain ⟨_,_,run⟩ := back run
      obtain ⟨_,_,run⟩ := back run
      split at run
      · dead run
      · simp at run
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      split at run
      · obtain ⟨_,_,run⟩ := back run
        split at run
        · simp at run; obtain ⟨rfl,rfl,rfl⟩ := run; exact same
        · dead run
      · simp at run; obtain ⟨rfl,rfl,rfl⟩ := run; exact same

#print axioms big_exact
#print axioms header_exact
end CoffHeader
