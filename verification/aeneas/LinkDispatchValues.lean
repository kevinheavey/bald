import SiteValue.Funs

/-! Both variants of the production relocation loop read the same
ordinary symbol value. A merge-first job skips the value read when
the flag says to use a merge fragment. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_merge bald_output_apply_merge.bald_input_types
namespace LinkReference.Dispatch.Values
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {values : Slice SymbolValue} {flags : Slice Std.U8} {n : Std.U32}
  {v : Std.U64} {f : Std.U8}

theorem mergeFlag (f : Std.U8) : (f &&& 1#u8 != 0#u8) = (f.val &&& 1 != 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv]

theorem read (first : Bool) (o : ObjectFile)
    (address : values.val[n.val]? = some v)
    (found : flags.val[n.val]? = some f)
    (resolved : f.val &&& 8 = 0) :
    symbol_value first o values flags n = ok (.Ok
      (if first && f.val &&& 1 != 0 then 0#u64 else v, f.val &&& 1 != 0)) := by
  cases first <;> cases merge : (f.val &&& 1 != 0) <;>
    simp at merge <;>
    simp [symbol_value,SymbolId.impl.index,Slice.index_usize,
      SymbolValue.impl.get,SymbolValue.impl.ZERO,symbol_flags.MERGE,symbol_flags.DEFERRED,
      address,found,resolved,mergeFlag,merge,lift,UScalar.eq_equiv]

theorem ordinary (first : Bool) (o : ObjectFile)
    (address : values.val[n.val]? = some v)
    (found : flags.val[n.val]? = some f)
    (resolved : f.val &&& 8 = 0) (plain : f.val &&& 1 = 0) :
    symbol_value first o values flags n = ok (.Ok (v,false)) := by
  simp [read first o address found resolved,plain]

theorem absent (o : ObjectFile) (none : values.val[n.val]? = Option.none) :
    symbol_value false o values flags n = fail .arrayOutOfBounds := by
  simp [symbol_value,SymbolId.impl.index,Slice.index_usize,none]

theorem merged (o : ObjectFile) (vs : Slice SymbolValue)
    (found : flags.val[n.val]? = some f)
    (resolved : f.val &&& 8 = 0) (merge : f.val &&& 1 ≠ 0) :
    symbol_value true o vs flags n = ok (.Ok (0#u64,true)) := by
  have one : f.val % 2 = 1 := by simp at merge; exact merge
  simp [symbol_value,SymbolId.impl.index,Slice.index_usize,found,lift,mergeFlag,
    SymbolValue.impl.get,SymbolValue.impl.ZERO,symbol_flags.MERGE,symbol_flags.DEFERRED,
    UScalar.eq_equiv,resolved,one]

end LinkReference.Dispatch.Values
