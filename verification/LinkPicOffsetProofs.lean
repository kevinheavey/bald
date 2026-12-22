import LinkPicAuditProofs
import LinkPicAuditPieProofs

/-! A GOT may lie below the ABI base. The observed slot address
comes from adding the signed or wide field to the runtime base.
The location does not depend on whether any other key is adjacent. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkPlan LinkLayout Relr.Elf

variable {j : Job} {b : ByteArray} {x : Placement} {relax pack stripped : Bool}
  {p : Part} {a : Site}

theorem offset_read (valid : Valid (image j b x relax)) (live : p ∈ j.parts)
    (site : a ∈ p.block.sites) (kept : Use.mk a [] ∈ uses j relax p)
    (offset : a.kind = .signed32 ∨ a.kind = .abs64) (bias : Nat) :
    let f := lowered j x p (uses j relax p) a
    ((bias : Int) + x.table.address + LinkLayout.loaded (image j b x relax) f) % modulus =
      ((bias : Int) + (x.slot a.key).address + a.addend) % modulus := by
  have mem : lowered j x p (uses j relax p) a ∈ (image j b x relax).fields :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,live,List.mem_map_of_mem site⟩)
  have yes := (keeps_iff ..).mpr kept
  have form : offsetKind a.kind := by
    rcases offset with h | h <;> simp [offsetKind,h]
  dsimp only
  rw [loaded_ok valid mem]
  simp only [lowered,yes,form,Bool.and_self,ite_true,indirect,difference]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  unfold modulus
  omega

/-- In a static PIE the offset remains invariant. The slot it identifies
still holds the winner after applying all relative actions in any order. -/
theorem pie_offset (ok : pie j b relax pack stripped = .ok x)
    (live : p ∈ j.parts) (site : a ∈ p.block.sites) (kept : Use.mk a [] ∈ uses j relax p)
    (offset : a.kind = .signed32 ∨ a.kind = .abs64) {e : Parsed} (parsed : Relr.Elf.parse b = .ok e)
    (bias : Nat) (ops : List Relr.Mixed.Action) (perm : ops.Perm e.ops) :
    let f := lowered j x p (uses j relax p) a
    ((bias : Int) + x.table.address + LinkLayout.loaded (image j b x relax) f) % modulus =
      ((bias : Int) + (x.slot a.key).address + a.addend) % modulus ∧
    LoadedPointer b e bias ops (x.slot a.key).address (symbolValue j x.layout a.key) (moving j a.key) := by
  have member := (key_iff j relax a.key).mpr ⟨p,live,⟨a,[]⟩,kept,rfl,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,valid⟩ := (pie_loaded ok).1
  exact ⟨offset_read valid live site kept offset bias,pie_slot ok member parsed bias ops perm⟩

end LinkReference.Pic.Audit
