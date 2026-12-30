import CoffReads
import CoffCases
import Evaluate

/-! `object_exact` for the object of CoffCases: a section with a long name, contents and a relocation, a function with an auxiliary record, and a symbol that declares a section. -/
open Aeneas Aeneas.Std Result bald_coff CoffCases
open LinkBytes (bytes)
namespace CoffObjectExample
set_option maxRecDepth 100000

def data : Slice Std.U8 := .from wholeBytes (by rw [show wholeBytes.length = 143 by decide +kernel]; scalar_tac)

run_def headers : ParsedHeaders.read "a" data
run_def symbols : ParsedHeaders.decode_symbols headers

/-- Rust's `parse` of the only digit in the long name. -/
def four : Str := .from [52#u8] (by simp; scalar_tac)
private theorem digit : core.num.FromStrUsize.from_str four = ok (.Ok 4#usize) := by
  have wide : (4 : Nat) < 2^UScalarTy.Usize.numBits := by rcases System.Platform.numBits_eq with h | h <;> simp [h]
  unfold core.num.FromStrUsize.from_str core.num.decimal.unsigned
  rw [show core.num.decimal.split false (four.val.map UScalar.val) = .Ok (false,[52]) by rfl]
  simp only [core.num.decimal.scan,show core.num.radix.digit 52 = 4 by decide,Nat.zero_mul,Nat.zero_add]
  rw [ite_eq_left (by decide),ite_eq_right (show ¬ 2^UScalarTy.Usize.numBits-1 < 4 by omega)]
  dsimp only
  refine congrArg (fun x => ok (core.result.Result.Ok x)) (UScalar.eq_of_val_eq ?_)
  change (BitVec.ofNat UScalarTy.Usize.numBits 4).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt wide]; rfl

run_def table : good symbols.1
run_def object : ParsedHeaders.finish symbols.2 table using digit

/-- What the Lean linker reads in the same bytes. -/
private theorem read : ∃ o, PeLink.readObject "a" (bytes data.val) = .ok o := by
  rw [show data.val = wholeBytes from Slice.from_val ..]
  have : (match PeLink.readObject "a" (bytes wholeBytes) with | .ok _ => true | .error _ => false) = true := by decide +kernel
  cases h : PeLink.readObject "a" (bytes wholeBytes) with
  | ok o => exact ⟨o,rfl⟩
  | error e => rw [h] at this; cases this

/-- **`CoffReads.object_exact` of this object.** -/
theorem both : ∃ o h rows old new, PeLink.readObject "a" (bytes data.val) = .ok o ∧ CoffReads.Object data object o h rows old new := by
  obtain ⟨o,lean⟩ := read
  obtain ⟨h,rows,old,new,all⟩ := CoffReads.object_exact (by rw [show data.val = wholeBytes from Slice.from_val ..]; decide +kernel) headers_run symbols_run object_run lean
  exact ⟨o,h,rows,old,new,lean,all⟩

run_def listed : CoffObject.symbol_index object

/-- The index that `Symbols::index` makes of its symbols, since one of them declares a section. The only external symbol is in row 0. -/
theorem second_index : object.symbols.index = none ∧ listed.externals.val.map (·.index.val) = [0] ∧
    ∃ (h : PeLink.Header) (rows : _root_.Array PeLink.Row), CoffIndex.Lists (CoffLoop.named data h) rows.toList (CoffTable.shown listed) := by
  obtain ⟨_,h,rows,_,_,_,all⟩ := both
  exact ⟨rfl,by decide +kernel,h,rows,all.index _ listed_run⟩

run_def again : CoffObject.comdat_definitions object

/-- The definitions that Bald looks for again, since parsing leaves none. -/
theorem second_definitions : object.symbols.comdats = none ∧ ∃ (h : PeLink.Header) (rows : _root_.Array PeLink.Row) (flag : Nat → Bool),
    again.val.map CoffComdats.seen = CoffGroups.entries data h flag rows.toList := by
  obtain ⟨_,h,rows,_,_,_,all⟩ := both
  exact ⟨rfl,h,rows,_,all.again _ again_run⟩

run_def feature : CoffObject.features object

/-- Its names, and that it has no `@feat.00`. -/
theorem named : feature = 0#u32 ∧ ∃ (o : PeLink.ObjectFile) (rows : _root_.Array PeLink.Row), feature.val = o.features ∧ ∀ r ∈ rows, ∀ i : Std.Usize, i.val = r.place →
    ∃ t v, object.symbols.at i = ok t ∧ CoffObject.symbol_name object t = ok v ∧ r.name = CoffNames.text v.val := by
  obtain ⟨o,_,rows,_,_,_,all⟩ := both
  exact ⟨by decide +kernel,o,rows,all.features _ feature_run,all.names⟩

#print axioms both
#print axioms second_index
#print axioms second_definitions
#print axioms named
end CoffObjectExample
