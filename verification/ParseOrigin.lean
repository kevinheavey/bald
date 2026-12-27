import ParseOriginMir

/-!
Run python3 verification/parse_origin.py. The generated module projects
object_file and the eager caller onto the origin and carries all other
object fields as a payload. Failure, a plugin claim and the missing Some
case cannot yield an object. Native registration is an input from storage.

This is the origin before archive preparation assigns load order. A physical
header offset is an argument of eager_unit_at, but only its LTO arm uses it.
-/
namespace ParseOrigin

/-- Independent encoding of the identity supplied at expansion. -/
def supplied (native : Bool) (bytes rank : Word) : Origin :=
  ⟨if native then bytes ||| 0x80000000 else bytes, rank, 0⟩

variable {α : Type}

/-- Both the exact result and the success domain of eager object tagging.
In particular, the parser cannot supply an old rank or extraction flag. -/
theorem eager_exact (result : Option α) (native : Bool) (bytes rank : Word) :
    eager result native bytes rank =
      if bytes < 0x80000000 then
        result.map (fun x => (x, supplied native bytes rank))
      else none := by
  cases result <;> cases native <;>
    simp [eager, objectFile, initial, withNative, withArchive, withRank, supplied] <;>
    split <;> simp_all

theorem direct_exact (result : Option α) (native : Bool) (rank : Word) :
    direct result native rank = result.map (fun x => (x, supplied native 0 rank)) := by
  rw [direct, eager_exact, ite_eq_left (by decide)]

theorem direct_origin {result : Option α} {native : Bool} {rank : Word} {u : α × Origin}
    (ran : direct result native rank = some u) :
    u.2 = supplied native 0 rank := by
  rw [direct_exact] at ran
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
  rfl

/-- The archive length bound follows from success, even at the native bit. -/
theorem member_origin {result : Option α} {native : Bool} {bytes rank : Word} {u : α × Origin}
    (ran : eager result native bytes rank = some u) :
    bytes < 0x80000000 ∧ result = some u.1 ∧ u.2 = supplied native bytes rank := by
  rw [eager_exact] at ran
  split at ran
  · obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact ⟨by assumption, h, rfl⟩
  · contradiction

/-- A reader of the packed field gets the supplied byte count back,
including when the storage side table registered a native name. -/
theorem member_length {result : Option α} {native : Bool} {bytes rank : Word} {u : α × Origin}
    (ran : eager result native bytes rank = some u) : archiveNameLen u.2 = bytes := by
  obtain ⟨bound, _, tag⟩ := member_origin ran
  have low : bytes &&& 0x7fffffff = bytes := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 31) (x := bytes.toNat) bound
  rw [tag]
  cases native <;> simp [archiveNameLen, supplied, BitVec.and_or_distrib_right] <;> exact low

/-- The prefix read from a successful eager member is the full byte length
of the path passed to expand, with neither u32 truncation nor a lost top bit. -/
theorem archive_origin {result : Option α} {native : Bool} {path : String} {rank : Word}
    {u : α × Origin} (ran : archiveMember result native path rank = some u) :
    (archiveNameLen u.2).toNat = path.utf8ByteSize ∧
      u.2 = supplied native (BitVec.ofNat 32 path.utf8ByteSize) rank := by
  unfold archiveMember at ran
  split at ran
  · refine ⟨?_, (member_origin ran).2.2⟩
    rw [member_length ran, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by assumption)]
  · contradiction

end ParseOrigin
