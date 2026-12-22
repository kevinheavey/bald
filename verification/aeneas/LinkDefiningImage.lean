import LinkDefiningReader

/-! Connect the full physical SIZE reader with the global IDs and
name regions used in the two writer views for a fresh link. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open Direct.bald_input_types
namespace LinkReference.Batch
open Defining
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def SizeImage (strict : Bool) (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (flags : InputRow → Std.U32) (choose : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (out : ByteArray) :=
  let ss := (workers d n ns r j).map Keys.Work.shard
  ∃ total ps, TargetTables d n ns flags choose r j l out total ps ∧
    ∀ addr seed base, ∃ fs res, Reader strict r j addr ps ss (d.route n) total seed base fs res

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {choose : SelectorFn} {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32}
    {strict : Bool}

theorem TargetImage.sizes (h : TargetImage d n ns flags choose r j l out)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (plain : strict → ∀ k, OrdinaryName j k) :
    SizeImage strict d n ns flags choose r j l out := by
  obtain ⟨total,ps,writers⟩ := h
  refine ⟨total,ps,writers,?_⟩
  obtain ⟨_,_,_,_,_,_,_,pub,parts,_⟩ := writers
  exact reader ready image.2.resolved host fits parts pub.directory plain

theorem physical_sizes (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) :
    SizeImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j l out :=
  (physical_targets mode ready image host small data checked fits).sizes ready image
    host.inMemory files (by simp)

theorem lld_sizes (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) (plain : ∀ k, OrdinaryName j k) :
    SizeImage true d n ns flags (lld mode r) r j l out :=
  (lld_targets mode ready image host small data checked fits plain).sizes ready image
    host.inMemory files (fun _ => plain)

theorem link_sizes (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 → FitsFiles j →
      ∀ d n ns flags, NameTable d n ns r j → LengthsChecked d flags r j → FitsShards d r j →
      SizeImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j (layout j) out) := by
  obtain ⟨j,ready,image⟩ := linked ok
  exact ⟨j,ready,fun small files _ _ _ _ data checked fits =>
    physical_sizes mode ready image host small data checked fits files⟩

end LinkReference.Batch
