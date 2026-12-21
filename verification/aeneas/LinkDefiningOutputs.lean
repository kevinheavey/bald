import LinkDefiningWriters
import LinkDefiningImage

/-! A single physical file table and resolution serve the fresh
writer across all sections. Its output equals the repair writer's
output and the loaded bytes of the reference or audited file. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
namespace LinkReference.Batch
open Defining
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

def SharedImage (strict : Bool) (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (flags : InputRow → Std.U32) (choose : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (out : ByteArray) :=
  let ss := (workers d n ns r j).map Keys.Work.shard
  ∃ total ps, TargetTables d n ns flags choose r j l out total ps ∧
    ∀ addr seed base, ∃ fs res,
      Reader strict r j addr ps ss (d.route n) total seed base fs res ∧
      StaticFlags res (plainFlags res) ∧
      Writes ss (d.route n) choose r j l out fs res

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {choose : SelectorFn} {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32}
    {strict : Bool}

theorem SizeImage.shared (h : SizeImage strict d n ns flags choose r j l out)
    (ready : prepare r = .ok j) (image : Implements j l out)
    (host : Binding.InMemory r) (fits : FitsFiles j) :
    SharedImage strict d n ns flags choose r j l out := by
  obtain ⟨total,ps,targets,read⟩ := h
  refine ⟨total,ps,targets,?_⟩
  obtain ⟨_,_,_,_,_,_,_,pub,_,_,_,_,_,written⟩ := targets
  intro addr seed base
  obtain ⟨fs,res,reader⟩ := read addr seed base
  exact ⟨fs,res,reader,plain_flags res,
    reader.writes ready image host fits pub.directory written⟩

theorem physical_sections (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) :
    SharedImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j l out :=
  (physical_sizes mode ready image host small data checked fits files).shared
    ready image host.inMemory files

theorem lld_sections (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) (plain : ∀ k, OrdinaryName j k) :
    SharedImage true d n ns flags (lld mode r) r j l out :=
  (lld_sizes mode ready image host small data checked fits files plain).shared
    ready image host.inMemory files

theorem link_sections (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 → FitsFiles j →
      ∀ d n ns flags, NameTable d n ns r j → LengthsChecked d flags r j → FitsShards d r j →
      SharedImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j (layout j) out) := by
  obtain ⟨j,ready,image⟩ := linked ok
  exact ⟨j,ready,fun small files _ _ _ _ data checked fits =>
    physical_sections mode ready image host small data checked fits files⟩

theorem audit_sections (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : auditImage j out = .ok l) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) :
    SharedImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j l out :=
  physical_sections mode ready ((auditImage_iff ..).mp ok).2 host small data checked fits files

theorem stripped_sections (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : Stripped.audit j out = .ok l) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) :
    SharedImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j l out :=
  physical_sections mode ready ((Stripped.audit_iff ..).mp ok).2 host small data checked fits files

end LinkReference.Batch
