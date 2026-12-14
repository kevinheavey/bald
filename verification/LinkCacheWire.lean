import LinkCacheWireMir

/-! Linux retained-copy metadata, independent of the original output's
cache identity. The reader below specifies the order of all five words. -/
namespace LinkCacheWire

def fields (m : Metadata) : List Nat :=
  [m.size, m.mtime_ns, m.inode, m.device, m.ctime_ns]

theorem stamp_length (m : Metadata) : (stamp m).length = 40 := by
  rw [stamp, Relr.byteSize]
  rfl

theorem round_trip (m : Metadata) : Relr.readWords 8 false 5 (stamp m) = fields m := by
  have fit : ∀ x ∈ fields m, x < 256 ^ 8 := by
    simp only [fields, List.forall_mem_cons]
    exact ⟨m.size.isLt, m.mtime_ns.isLt, m.inode.isLt, m.device.isLt, m.ctime_ns.isLt, by simp⟩
  exact Relr.readSerialized 8 false (fields m) fit

theorem stamp_injective (old now : Metadata) : stamp old = stamp now ↔ old = now := by
  constructor
  · intro same
    have eq : fields old = fields now := by rw [← round_trip, same, round_trip]
    cases old
    cases now
    simp [fields, Fin.val_inj] at eq
    simp [eq]
  · rintro rfl
    rfl

/-- Includes read failures, non-regular files, trailing bytes, short reads
and arbitrary substitutions. The whole saved file has to be canonical. -/
theorem intact_exact (stat : Option Metadata) (regular : Bool) (saved : Option (List Nat)) :
    intact stat regular saved = true ↔
      ∃ m, stat = some m ∧ regular = true ∧ saved = some (stamp m) := by
  cases stat <;> cases regular <;> cases saved <;> simp [intact, Option.filter]

/-- The old copy's stamp survives exactly when every metadata word agrees. -/
theorem reuse_exact (old now : Metadata) :
    intact (some now) true (some (stamp old)) = true ↔ old = now := by
  simp [intact_exact, stamp_injective]

end LinkCacheWire
