import CoffNamed
import CoffTable

/-! The first auxiliary record of a symbol, and what it says of a weak one. -/
open Aeneas Aeneas.Std Result bald_coff
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords CoffTable
namespace CoffWeak
set_option linter.unusedSimpArgs false

/-- `Symbols::get` of a place in the table. -/
theorem get_exact {s : bald_coff_index.symbols.Symbols} {n : Nat} (len : ∃ l, bald_coff_index.symbols.Symbols.len s = ok l ∧ l.val = n) {i : Std.Usize} (lt : i.val < n)
    {t : bald_coff_types.Symbol} (at_ : bald_coff_index.symbols.Symbols.at s i = ok t) : bald_coff_index.symbols.Symbols.get s i = ok (some t) := by
  obtain ⟨l,run,lv⟩ := len
  unfold bald_coff_index.symbols.Symbols.get
  have : i < l := by rw [UScalar.lt_equiv,lv]; exact lt
  simp only [run,this,decide_true,bind_ok,bind_tc_ok,core.bool.Bool.then,ite_true,
    bald_coff_index.symbols.Symbols.get.closure.Insts.CoreOpsFunctionFnOnceTupleSymbol,
    bald_coff_index.symbols.Symbols.get.closure.Insts.CoreOpsFunctionFnOnceTupleSymbol.call_once,uncurry_apply_pair,at_]

/-- The bytes after a symbol, if it has auxiliary records. -/
theorem first_exact {data : Slice Std.U8} {h : PeLink.Header} {obj : CoffObject} (width : h.width = 18 ∨ h.width = 20)
    (format : obj.symbol_format = if h.width = 20 then .BigObj else .Regular) (raw : obj.symbol_records.val = Stub.field data.val h.table (h.rows*h.width))
    (room : h.table+h.rows*h.width ≤ data.val.length) (low : h.rows*h.width < 2^32)
    (i : Std.Usize) {t : bald_coff_types.Symbol} (at_ : bald_coff_index.symbols.Symbols.get obj.symbols i = ok (some t)) (some_ : t.aux_count.val ≠ 0) (fits : i.val+1 < h.rows) :
    ∃ x, CoffObject.first_aux_record obj i = ok (some x) ∧ x.val.length = h.width ∧ ∀ k < h.width, x.val[k]? = data.val[h.row (i.val+1)+k]? := by
  have record : (UScalar.cast .Usize (Aeneas.Std.Discriminant.read_discriminant obj.symbol_format) : Std.Usize).val = h.width := by
    rw [format]
    rcases width with w | w <;> rw [w] <;> simp [SymbolFormat.read_discriminant,Discriminant.read_discriminant]
  generalize hw : (UScalar.cast .Usize (Aeneas.Std.Discriminant.read_discriminant obj.symbol_format) : Std.Usize) = w at record
  have some_ : ¬ t.aux_count = 0#u8 := fun e => some_ (by rw [e]; rfl)
  have next : (i.val+1)*h.width+h.width ≤ h.rows*h.width := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have big : 2^32 ≤ Std.Usize.max+1 := by scalar_tac
  have pos : h.rows ≤ h.rows*h.width := Nat.le_mul_of_pos_right _ (by omega)
  have add_ (a b : Std.Usize) (le : a.val+b.val ≤ Std.Usize.max) : ∃ c, Usize.checked_add a b = some c ∧ c.val = a.val+b.val := by
    have spec := Usize.checked_add_bv_spec a b
    cases e : Usize.checked_add a b with
    | none => rw [e] at spec; simp at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
  have mul_ (a b : Std.Usize) (le : a.val*b.val ≤ Std.Usize.max) : ∃ c, Usize.checked_mul a b = some c ∧ c.val = a.val*b.val := by
    have spec := Usize.checked_mul_bv_spec a b
    cases e : Usize.checked_mul a b with
    | none => rw [e] at spec; simp at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
  obtain ⟨a,ha,av⟩ := add_ i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at av
  obtain ⟨p,hp,pv⟩ := mul_ a w (by rw [av,record]; omega)
  obtain ⟨q,hq,qv⟩ := add_ p w (by rw [pv,av,record]; omega)
  rw [pv,av,record] at qv
  rw [av,record] at pv
  have len : obj.symbol_records.val.length = h.rows*h.width := by rw [raw,Stub.field,List.length_take,List.length_drop]; omega
  obtain ⟨r,run,rv⟩ := Stub.middle obj.symbol_records p q (by omega) (by rw [len]; omega)
  have le : p ≤ q ∧ q ≤ obj.symbol_records.length := ⟨show p.val ≤ q.val by omega,show q.val ≤ obj.symbol_records.val.length by rw [len]; omega⟩
  have got : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) obj.symbol_records ⟨p,q⟩ = ok (some r) := by
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.index,le.1,le.2,and_self,ite_true] at run
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,le.1,le.2,and_self,ite_true]
    rw [show Slice.from _ _ = r by simpa using run]
  refine ⟨r,?_,by rw [rv,List.length_take,List.length_drop,len]; omega,fun k lt => ?_⟩
  · unfold CoffObject.first_aux_record
    simp only [at_,core.option.Try.branch,some_,ite_false,lift,ha,hw,hp,hq,got,bind_ok,bind_tc_ok]
  · rw [rv,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop,raw,Stub.field,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop]
    congr 1
    rw [pv,PeLink.Header.row]; omega

/-- **What Bald reads of a weak symbol:** the row that stands for it if nothing defines the name, and where to look before. -/
theorem weak_exact {data : Slice Std.U8} {h : PeLink.Header} {obj : CoffObject} (width : h.width = 18 ∨ h.width = 20)
    (format : obj.symbol_format = if h.width = 20 then .BigObj else .Regular) (raw : obj.symbol_records.val = Stub.field data.val h.table (h.rows*h.width))
    (room : h.table+h.rows*h.width ≤ data.val.length) (low : h.rows*h.width < 2^32)
    (i : bald_coff_types.SymbolId) {t : bald_coff_types.Symbol} (lt : i.val < h.rows) (len : ∃ l, bald_coff_index.symbols.Symbols.len obj.symbols = ok l ∧ l.val = h.rows)
    (at_ : ∀ j : Std.Usize, j.val = i.val → bald_coff_index.symbols.Symbols.at obj.symbols j = ok t) :
    (t.storage_class.val ≠ 105 → CoffObject.weak_external obj i = ok none) ∧
    (t.storage_class.val = 105 → t.aux_count.val ≠ 0 → i.val+1 < h.rows → ∃ a b, CoffObject.weak_external obj i = ok (some (a,b)) ∧
      a.val = number (bytes data.val) (h.row (i.val+1)) 4 ∧ b.val = number (bytes data.val) (h.row (i.val+1)+4) 4) := by
  have iv : (UScalar.cast .Usize i : Std.Usize).val = i.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  have got : bald_coff_index.symbols.Symbols.get obj.symbols (UScalar.cast .Usize i) = ok (some t) :=
    get_exact len (iv ▸ lt) (at_ _ iv)
  constructor
  · intro no
    have no : (t.storage_class != bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL) = true := by
      rw [bne_iff_ne]; intro e; exact no (by rw [e]; simp [bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL])
    simp only [CoffObject.weak_external,bald_coff_types.SymbolId.index,got,core.option.Try.branch,no,ite_true,bind_ok,bind_tc_ok]
  · intro yes some_ fits
    have yes : (t.storage_class != bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL) = false := by
      rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [yes]; simp [bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL])
    obtain ⟨x,run,xl,xs⟩ := first_exact width format raw room low _ got some_ (by rw [iv]; exact fits)
    rw [iv] at xs
    have at_byte (k : Std.Usize) (lt : k.val < h.width) : ∃ y, Slice.index_usize x k = ok y ∧ data.val[h.row (i.val+1)+k.val]? = some y := by
      obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec x k (show k.val < x.val.length by omega))
      exact ⟨y,run,by rw [← xs _ lt,is]; exact List.getElem?_eq_getElem _⟩
    obtain ⟨x0,r0,e0⟩ := at_byte 0#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨x1,r1,e1⟩ := at_byte 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨x2,r2,e2⟩ := at_byte 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨x3,r3,e3⟩ := at_byte 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨x4,r4,e4⟩ := at_byte 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨x5,r5,e5⟩ := at_byte 5#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨x6,r6,e6⟩ := at_byte 6#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨x7,r7,e7⟩ := at_byte 7#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e0 e1 e2 e3 e4 e5 e6 e7
    refine ⟨_,_,by simp only [CoffObject.weak_external,bald_coff_types.SymbolId.index,got,core.option.Try.branch,yes,Bool.false_eq_true,ite_false,run,
      r0,r1,r2,r3,r4,r5,r6,r7,lift,bald_coff_types.SymbolId.from_u32,bind_ok,bind_tc_ok],number4 e0 e1 e2 e3,number4 e4 e5 e6 e7⟩

#print axioms weak_exact
#print axioms first_exact
end CoffWeak
