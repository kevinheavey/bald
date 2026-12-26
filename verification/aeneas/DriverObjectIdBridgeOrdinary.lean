import DriverObjectIdBridgeRows
import ObjectModel

/-! Instantiate the parser's existing foreign-call model. The transparent
cast returns the original slice, including on nonempty inputs. This is a
statement about ObjectModel, not a proof of bytemuck's implementation. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_input_parse.DriverObjectIdBridge
open bald_input_types (SectionId)
open Relr.Elf.Objects (readInfoAs)

theorem member_cast (s : Slice Std.U32) :
    bytemuck.cast_slice (σ := Sample.World) (bytemuck.no_uninit.NoUninit.Blanket U32.Insts.BytemuckPodPod)
      (bytemuck.anybitpattern.AnyBitPattern.Blanket SectionId.Insts.BytemuckPodPod) s = ok s := by
  obtain ⟨t,cast⟩ := Sample.quiet.cast_ids s
  have injective : Function.Injective (List.map (fun x : Std.U32 => x.val)) :=
    List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)
  have eq : t = s := Slice.ext _ _ (injective (Sample.ids s t cast))
  rwa [eq] at cast

/-- Ordinary, standalone object with no supplied name rows. Each member
of each matched group in the carried object indexes the same section as
the reference. The shard order field of Indexed is separate. -/
theorem ordinary (wide : System.Platform.numBits = 64)
    {τ : Type} [bald_output_apply_types.Foreign τ] {u : BaldStage.Parsed τ}
    {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := Sample.World) storage = ok false)
    (keyless : options.cache_key = none) (unscanned : options.prehashed_globals = none)
    (size : (bytes d.val).size < 2^32)
    (run : object_file (σ := Sample.World) par storage nm d options = ok (.Ok (some a)))
    (same_ : Carried a u.file) (carried : u.file.gsym_meta.val = a.gsym_meta.val.map nameRow)
    (groups : u.file.comdat_groups.val = a.comdat_groups.val.map groupRow)
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) :
    ∃ keys, KeysOf (σ := Sample.World) storage keys ∧ (∀ n, (lookOf keys).route n < 16) ∧
      List.Forall₂ (fun m s => m.len.val = s.name.length ∧ m.c.val = (lookOf keys).hash s.name ∧
        m.h.val % 16 = (lookOf keys).route s.name) u.file.gsym_meta.val (f.symbols.toList.drop u.file.first_global.val) ∧
      List.Forall₂ (fun g s => BaldStage.SameGroup (lookOf keys) (bytes d.val) f g s ∧
        ∀ id ∈ g.members.val, 1 ≤ id.val ∧ id.val < f.sections.size ∧ AtSection a.sections f id.val id)
        u.file.comdat_groups.val (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) := by
  obtain ⟨keys,hash,metas,paired⟩ := object_rows (u := u) wide Sample.layouts Sample.ids gnu validation
    (CacheHolds.keyless keyless) (ScanHolds.unscanned unscanned) size run same_ carried groups read
  have valid := (object_sections Sample.layouts gnu validation Sample.ids size run read).2.2
  refine ⟨keys,hash,fun _ => Nat.mod_lt _ (by decide : 0 < 16),metas,?_⟩
  rw [List.forall₂_iff_get] at paired ⊢
  refine ⟨paired.1,fun j left right => ⟨paired.2 j left right,?_⟩⟩
  have mem := List.get_mem u.file.comdat_groups.val (⟨j,left⟩ : Fin _)
  generalize u.file.comdat_groups.val.get ⟨j,left⟩ = g at mem ⊢
  rw [groups] at mem
  obtain ⟨original,in_,rfl⟩ := List.mem_map.mp mem
  exact valid original in_

#print axioms member_cast
#print axioms ordinary
end bald_input_parse.DriverObjectIdBridge
