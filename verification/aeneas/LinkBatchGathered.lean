import LinkBatchWidths
import LinkBatchKindWriters
import LinkBatchLld

/-! The complete table consumed by both writers is built from the
selected objects, including unused globals. No labels, marked bytes,
shard offsets, owner table or global IDs are supplied by the caller. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure GatheredImage (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (select : SelectorFn) (r : Request) (j : Job) (l : Layout) (out : ByteArray) : Prop where
  scan : scanOccurrences d n r j = ok (occurrenceLabels d n r j)
  marking : ∀ order : List Nat, order.Perm (Keys.touched (occurrenceLabels d n r j)) →
    ∀ xs, Keys.Marks order (List.replicate n.val 0#u8) xs ↔
      xs = (Keys.joinedBytes n (occurrenceLabels d n r j)).val
  contents : (Keys.sequence 0 ((workers d n ns r j).map Keys.Work.shard)).Perm
    (occurrenceLabels d n r j).dedup
  scanned : ScannedImage (workers d n ns r j) emptyBases (d.route n) select r j l out
  writes : ∃ total bs t, Keys.FromRanges (Keys.joinedBytes n (occurrenceLabels d n r j))
      (occurrenceLabels d n r j) ns emptyBases total bs t ∧
    Keys.Allocated ((workers d n ns r j).map Keys.Work.shard) total bs t ∧
    total.val = (spellings r j).dedup.length ∧
    WritesFrom (workers d n ns r j) (labelsFor (d.route n) r) select r j l out total bs t

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {l : Layout} {out : ByteArray}

theorem ScannedImage.gathered {select : SelectorFn} (ready : prepare r = .ok j)
    (host : InCore r) (data : NameTable d n ns r j)
    (physical : ScannedImage (workers d n ns r j) emptyBases (d.route n) select r j l out) :
    GatheredImage d n ns select r j l out := by
  have mem := host.inMemory
  obtain ⟨scan,read⟩ := scan_occurrences ready mem data.fresh
  have order := List.Perm.refl (Keys.touched (occurrenceLabels d n r j))
  have run := Keys.joined_bytes read order
  refine ⟨scan,?_,Keys.live read order run data.homes,physical,?_⟩
  · intro is perm xs
    rw [Keys.frozen read perm,Keys.joinedBytes,Slice.from_val]
  · obtain ⟨total,bs,t,produced,alloc,writes⟩ := physical.numbered
    have len : (Keys.joinedBytes n (occurrenceLabels d n r j)).val.length = Keys.extent ns*64 := by
      rw [run.effect.1,List.length_replicate,data.aligned]
    exact ⟨total,bs,t,(Keys.from_ranges len ..).mpr produced,alloc,
      alloc.count.trans (data.unique_count ready mem),writes⟩

theorem gathered_image (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) :
    GatheredImage d n ns (withMasks mode r (nativeDefinitions r)) r j l out :=
  (physical_scanned mode ready image host small (data.partition ready host.inMemory)
    (data.registered ready host.inMemory)).gathered ready host data

theorem lld_gathered (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (plain : ∀ k, OrdinaryName j k) :
    GatheredImage d n ns (lld mode r) r j l out :=
  (lld_scanned mode ready image host small (data.partition ready host.inMemory)
    (data.registered ready host.inMemory) plain).gathered ready host data

theorem link_gathered (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 →
      ∀ d n ns, NameTable d n ns r j →
      GatheredImage d n ns (withMasks mode r (nativeDefinitions r)) r j (layout j) out) := by
  obtain ⟨j,ready,file⟩ := linked ok
  exact ⟨j,ready,fun small _ _ _ data => gathered_image mode ready file host small data⟩

theorem audit_gathered (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : auditImage j out = .ok l) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) :
    GatheredImage d n ns (withMasks mode r (nativeDefinitions r)) r j l out :=
  gathered_image mode ready ((auditImage_iff ..).mp ok).2 host small data

theorem stripped_gathered (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : Stripped.audit j out = .ok l) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) :
    GatheredImage d n ns (withMasks mode r (nativeDefinitions r)) r j l out :=
  gathered_image mode ready ((Stripped.audit_iff ..).mp ok).2 host small data

end LinkReference.Batch
