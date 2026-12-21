import LinkBindingRefines
import LinkSelectionCommon

/-! Exact effects of both generated selectors when a tentative object
is involved. A displacement callback can fail, and the optional
section cache can be shorter than the symbol table. -/
open Aeneas Aeneas.Std Result
open bald_resolve_binding bald_resolve_binding.bald_resolve_types
open bald_resolve_binding.bald_input_types bald_resolve_binding.bald_arithmetic
namespace LinkBinding.Common
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Sections := Slice Std.U32
abbrev Report := Displaced → Result Unit

def word (n : Nat) : Std.U64 := ⟨BitVec.ofNat _ n⟩

theorem value {n : Nat} (small : n < 2^64) : (word n).val = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem rounded {a : Nat} (divides : a ∣ 2^46) :
    Pow2Alignment.round_up_saturating (word a) = ok (word a) := by
  have small := (Nat.le_of_dvd (by decide : 0 < 2^46) divides).trans_lt (by decide : 2^46 < 2^64)
  apply LinkReference.Selection.round
  rw [value small]
  exact divides

private theorem max_zero_left (x : Std.U64) :
    core.cmp.impls.OrdU64.max ⟨0#64⟩ x = x := by
  apply UScalar.eq_of_val_eq
  rw [core.cmp.impls.OrdU64.max_val]
  exact Nat.zero_max _

theorem greater {x y : Nat} (a : x < 2^64) (b : y < 2^64) :
    core.cmp.impls.OrdU64.max (word x) (word y) = word (max x y) := by
  apply UScalar.eq_of_val_eq
  rw [core.cmp.impls.OrdU64.max_val,value a,value b,value (by omega)]

def install (g : Global) (size align : Std.U64) (kind : Std.U8) : Global :=
  { g with
    «def» := .Common size align
    rank := 2#u8
    undef_type := (g.undef_type &&& 240#u8) ||| (kind &&& 15#u8) }

def run (g : Global) (size : Std.U64) (align : Nat) (kind : Std.U8)
    (s : Sections) (i : Std.Usize) (report : Report) :=
  select_common_with_sections (BuiltinFnOnce ..) g size (word align) kind s i report

variable {g : Global} {align : Nat} (size : Std.U64) (kind : Std.U8) (s : Sections)
  (i : Std.Usize) (report : Report)

private theorem update (xs : List Std.U32) (n : Nat) :
    xs.set_opt n none = xs ∧ xs.set_opt n (some 0#u32) = xs.set n 0#u32 := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => cases n <;> simp [List.set_opt,ih]

private theorem reset :
    s.set_opt i (some 0#u32) = s.set i 0#u32 ∧
    (s.val[i.val]? = none → s.set_opt i none = s.set i 0#u32) := by
  constructor
  · apply Slice.ext
    simp [(update _ _).2]
  · intro absent
    simp at absent
    apply Slice.ext
    simp [List.set_eq_of_length_le absent,(update _ _).1]

/-- The wrapper implements the requested update on every return path.
The callback can fail before the selector returns a clear flag. -/
theorem cached (g : Global) (align : Nat) :
    run g size align kind s i report = (do
      let (clear,g') ← select_common (BuiltinFnOnce ..) g size (word align) kind report
      ok (g',if clear then s.set i 0#u32 else s)) := by
  unfold run select_common_with_sections
  congr 1
  funext pair
  obtain ⟨clear,next⟩ := pair
  cases clear with
  | false => rfl
  | true =>
    have someSlot := (reset s i).1
    simp [UScalar.ofNatCore] at someSlot
    cases hx : s.val[i.val]? <;>
      simp [core.slice.Slice.get_mut,core.slice.index.Usize.get_mut,hx,someSlot,(reset s i).2,
        UScalar.ofNatCore]

theorem strong (rank : g.rank = 3#u8) :
    run g size align kind s i report = ok (g,s) := by
  simp [cached,select_common,rank,UScalar.ofNatCore]

theorem selected (rank : g.rank = 1#u8) (uniq : g.unique = UniqueState.SELECTED) :
    run g size align kind s i report = ok (g,s) := by
  simp [cached,select_common,rank,UScalar.ofNatCore,uniq,UniqueState.Insts.CoreCmpPartialEqUniqueState.eq]

theorem merge {old prior : Std.U64} (rank : g.rank = 2#u8)
    (was : g.def = .Common old prior) (valid : align ∣ 2^46) :
    run g size align kind s i report =
      ok ({g with «def» := .Common (core.cmp.impls.OrdU64.max old size) (core.cmp.impls.OrdU64.max prior (word align))},s) := by
  simp [cached,select_common,rank,UScalar.ofNatCore,was,merge_common,rounded valid,Pow2Alignment.get,lift]

open Displaced.previous.closure.Insts

theorem weak {old : InputSymbolId} (rank : g.rank = 1#u8)
    (ordinary : g.unique = 0#u8) (was : g.def = .Section old) (valid : align ∣ 2^46) :
    run g size align kind s i report = (do
      let _ ← report (.WeakDefinition old.file)
      ok (install g size (word align) kind,s.set i 0#u32)) := by
  simp [cached,select_common,rank,UScalar.ofNatCore,ordinary,UniqueState.Insts.CoreCmpPartialEqUniqueState.eq,
    UniqueState.SELECTED,Displaced.previous,was,Definition.section,
    CoreOpsFunctionFnOnceTupleInputSymbolIdDisplaced.call_once,
    core.option.Option.map,BuiltinFnOnce,merge_common,rounded valid,Pow2Alignment.get,max_zero_left,
    Global.set_unresolved_type,install,RANK_COMMON,lift]

theorem undef {ref : Option StrongReference} (rank : g.rank = 0#u8)
    (was : g.strong_ref = ok ref) (valid : align ∣ 2^46) :
    run g size align kind s i report = (do
      let _ ← match ref with
        | some (.File file) => report (.Demand file)
        | _ => ok ()
      ok (install g size (word align) kind,s.set i 0#u32)) := by
  match ref with
  | none | some .Forced | some .Expression | some (.File _) =>
    simp [cached,select_common,rank,UScalar.ofNatCore,Displaced.previous,was,BuiltinFnOnce,
      merge_common,rounded valid,Pow2Alignment.get,max_zero_left,
      Global.set_unresolved_type,install,RANK_COMMON,lift]

theorem ordinary (source : InputSymbolId) (weak lld allow extracted : Bool)
    (load : InputSymbolId → Result Bool) (rank : g.rank = 2#u8) (plain : g.unique = 0#u8) :
    bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) g source
      (if weak then 2#u8 else 1#u8) ⟨lld,allow⟩ extracted load report =
        (if weak then ok (none,g)
        else do
          let _ ← report .CommonDefinition
          ok (none,{g with «def» := .Section source, rank := 3#u8, unique := 0#u8})) := by
  cases g
  simp only at rank plain
  subst_vars
  cases weak <;> simp +decide [bald_resolve_binding.select,UScalar.ofNatCore,RANK_WEAK,RANK_STRONG,
    RANK_COMMON,RANK_UNDEF,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
    UniqueState.NONE,UniqueState.SELECTED,UniqueState.Insts.CoreCmpPartialEqUniqueState.eq,
    UniqueState.is_lost,Displaced.previous,BuiltinFnOnce]

end LinkBinding.Common
