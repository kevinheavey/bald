import LinkReadyFields

/-! For one fresh image, resolve once for each ID in the joined
table. The same entries supply the observations of both writers
across all origins and all initialized output sections. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

def TargetTables (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (flags : InputRow → Std.U32) (choose : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (out : ByteArray) (total : Std.U32) (ps : List NamePart) :=
  let ws := workers d n ns r j
  let ss := ws.map Keys.Work.shard
  ∃ fs, ∃ counts : Slice Keys.ShardCounts, ∃ bs, ∃ t : Keys.Table,
    packedRanges (Keys.joinedBytes n (occurrenceLabels d n r j)) fs ns = ok counts.val ∧
    KeyPrefix.global_bases counts emptyBases = ok (some total,bs) ∧
    Keys.join counts.val bs.val = ok (t.bases.val,t.words.val) ∧
    Publications d n r j flags fs ss counts.val total bs t ∧
    NameParts d n r j flags fs ss bs t ps ∧
    readNames ps = ok (joinedNames ps) ∧
    ((joinedNames ps).map spellingOf).Perm (spellings r j).dedup ∧
    total.val = (spellings r j).dedup.length ∧
    (∀ addr, readTargets ps choose r j l addr = ok (nameTargets ps choose r j l addr) ∧
      (nameTargets ps choose r j l addr).length = total.val ∧
      Supplies ps ss (d.route n) choose r j l addr) ∧
    WritesFrom ws (labelsFor (d.route n) r) choose r j l out total bs t

def TargetImage (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (flags : InputRow → Std.U32) (choose : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (out : ByteArray) :=
  ∃ total ps, TargetTables d n ns flags choose r j l out total ps

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {choose : SelectorFn} {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32}

theorem GatheredImage.targets (img : GatheredImage d n ns choose r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j)
    (checked : LengthsChecked d flags r j) (fits : FitsShards d r j)
    (fixed : StableTarget choose j l) : TargetImage d n ns flags choose r j l out := by
  obtain ⟨fs,counts,total,bs,t,run,bases,table,pub,init,count,writes⟩ :=
    img.initialized ready host data checked fits
  obtain ⟨ps,parts⟩ := init.parts pub.directory
  refine ⟨total,ps,fs,counts,bs,t,run,bases,table,pub,parts,(parts.read pub.directory).1,
    parts.exact_names pub.directory,count,?_,writes⟩
  intro addr
  obtain ⟨eval,size⟩ := parts.targets pub.directory choose l addr
  exact ⟨eval,size,parts.supplies pub.directory ready fixed img.scanned addr⟩

theorem physical_targets (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j) (fits : FitsShards d r j) :
    TargetImage d n ns flags (withMasks mode r (nativeDefinitions r)) r j l out :=
  (gathered_image mode ready image host small data).targets ready host.inMemory data checked fits
    (StableTarget.physical mode ready image host.inMemory)

theorem lld_targets (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j) (fits : FitsShards d r j)
    (plain : ∀ k, OrdinaryName j k) : TargetImage d n ns flags (lld mode r) r j l out :=
  (lld_gathered mode ready image host small data plain).targets ready host.inMemory data checked fits
    (StableTarget.lld mode ready image host plain)

theorem link_targets (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 →
      ∀ d n ns flags, NameTable d n ns r j → LengthsChecked d flags r j → FitsShards d r j →
      TargetImage d n ns flags (withMasks mode r (nativeDefinitions r)) r j (layout j) out) := by
  obtain ⟨j,ready,image⟩ := linked ok
  exact ⟨j,ready,fun small _ _ _ _ => physical_targets mode ready image host small⟩

end LinkReference.Batch
