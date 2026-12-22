import PatchCache.Funs
import LinkDecisionAdmission

/-! The same flag byte selects output comparison or a hash and controls
whether this row takes up space in the serialized size and hash tables. -/
namespace LinkPatch.Builder.Cache
open Aeneas Aeneas.Std Result PatchCache PatchCache.bald_input_fingerprint

def mode (flag : Nat) : SectionCheck :=
  if flag &&& 56 = 8 then .Output
  else if flag &&& 56 = 16 then .Ignored
  else if flag &&& 56 = 32 then .Aggregate
  else .Hashed

def translate : SectionCheck → PatchPolicy.bald_input_fingerprint.SectionCheck
  | .Output => .Output
  | .Ignored => .Ignored
  | .Aggregate => .Aggregate
  | .Hashed => .Hashed

theorem widened (s : Std.U32) : (UScalar.cast .Usize s).val = s.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  scalar_tac

theorem reads (p : PatchBlobView) (s : Std.U32) :
    PatchBlobView.impl.check p s =
      ok (mode ((p.flags.val[s.val]?.map UScalar.val).getD 0)) := by
  have bits : CHECK_BITS = 56#u8 := by unfold CHECK_BITS; decide
  simp only [PatchBlobView.impl.check,bald_input_types.SectionId.impl.index,
    core.slice.Slice.get,core.slice.index.Usize.get,
    bind_ok,core.option.Option.map,
    PatchBlobView.check.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U8U8.call_once,bits,
    core.ops.bit.BitAndSharedU8.bitand]
  have atId : p.flags[UScalar.cast .Usize s]? = p.flags.val[s.val]? := by
    change p.flags.val[(UScalar.cast .Usize s).val]? = _
    rw [widened]
  rw [atId]
  cases p.flags.val[s.val]? with
  | none => simp [mode]
  | some x =>
    simp
    have masked : x.val &&& 56 = (x &&& 56#u8).val := by rfl
    generalize x &&& 56#u8 = v at *
    have eight : (8#uscalar : Std.U8).val = 8 := rfl
    have sixteen : (16#uscalar : Std.U8).val = 16 := rfl
    have thirtyTwo : (32#uscalar : Std.U8).val = 32 := rfl
    split <;> simp_all [mode,UScalar.eq_equiv]

end LinkPatch.Builder.Cache
#print axioms LinkPatch.Builder.Cache.reads
