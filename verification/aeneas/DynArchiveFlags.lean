import Growing
import DynArchiveMir

/-! The two flag updates used by a GNU archive pass. The result includes
both the new byte and the signal that the undefined list grew. -/
open Aeneas Aeneas.Std Result bald_resolve_group_growing
namespace Relr.Dynamic.Archive.Extracted
set_option maxHeartbeats 3000000

def ref : Reference → Mir.Ref
  | .Strong => .strong
  | .Common => .common
  | .Weak => .weak

theorem definition (flags : Std.U8) (weak : Bool) :
    (do let f ← note_definition flags weak
        ok (f.val,false)) = ok (Mir.define flags.val weak) := by
  cases weak <;>
    simp only [note_definition, lift, bind_ok] <;>
    simp [DEFINED, COMMON, WEAK_DEFINED, UScalar.eq_equiv, Mir.define]
  · rfl
  · split <;> simp_all

theorem reference (flags : Std.U8) (k : Reference) :
    (do let (grew,f) ← note_reference flags k
        ok (f.val,grew)) = ok (Mir.note flags.val (ref k)) := by
  cases k <;>
    simp only [note_reference, lift, bind_ok] <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Reference.Insts.CoreCmpPartialEqReference.eq, Discriminant.read_discriminant,
      Reference.read_discriminant, DEFINED, COMMON, SEEN, WEAK_ONLY, WEAK_DEFINED,
      UScalar.eq_equiv, ref, Mir.note]
  all_goals
    have m : (⟨239#8⟩ : Std.U8).val = 239 := rfl
    have n : (⟨251#8⟩ : Std.U8).val = 251 := rfl
    by_cases d : flags.val &&& 2 = 0 <;> simp [d, m]
  all_goals
    by_cases w : flags.val &&& 16 = 0 <;> simp [w,m,n]
  all_goals split_ifs <;> simp_all

#print axioms definition
#print axioms reference

end Relr.Dynamic.Archive.Extracted
