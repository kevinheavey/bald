import InputOrigin

/-! The two writes performed by eager_unit_at, on arbitrary prior words.
The high bit records a native name. Only the other bits hold a length. -/
open Aeneas Aeneas.Std Result bald_input_origin
namespace DriverEagerOrigin

theorem archive_exact (o : Origin) (n : Std.U32) :
    o.with_archive_name_len n =
      if n < 2147483648#u32 then
        ok ⟨n ||| (o.archive_name_len &&& 2147483648#u32),o.rank,o.extraction_order⟩
      else fail .assertionFailure := by
  unfold Origin.with_archive_name_len massert
  split <;> simp [lift]

theorem rank_exact (o : Origin) (r : Std.U32) :
    o.with_rank r = ok ⟨o.archive_name_len,r,o.extraction_order⟩ := by
  rfl

theorem length_exact (o : Origin) :
    Origin.impl.archive_name_len o = ok (o.archive_name_len &&& 2147483647#u32) := by
  rfl

#print axioms archive_exact
#print axioms rank_exact
#print axioms length_exact

end DriverEagerOrigin
