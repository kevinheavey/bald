import LinkEagerWriters

/-! Combine one shared SIZE resolution with one shared eager
context across all output sections. The repair path still uses
the per-file observations of those same destinations. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
namespace LinkReference.Batch
open Defining
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

def EagerImage (strict : Bool) (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (flags : InputRow → Std.U32) (choose : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (out : ByteArray) :=
  let ss := (workers d n ns r j).map Keys.Work.shard
  ∃ total ps, TargetTables d n ns flags choose r j l out total ps ∧
    ∀ addr seed base, ∃ fs res,
      Reader strict r j addr ps ss (d.route n) total seed base fs res ∧
      StaticFlags res (plainFlags res) ∧
      ∀ b place, ∃ c, Eager.Tables b place fs res ps choose r j l addr c ∧
        Eager.Writes choose r j l out seed fs res b c

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {choose : SelectorFn} {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32}
    {strict : Bool}

theorem SharedImage.eager (h : SharedImage strict d n ns flags choose r j l out)
    (ready : prepare r = .ok j) (image : Implements j l out)
    (host : Binding.InMemory r) (fits : FitsFiles j)
    (null : ∀ g, choose j l g none false = ok (.resolved Binding.nullTarget)) :
    EagerImage strict d n ns flags choose r j l out := by
  obtain ⟨total,ps,targets,read⟩ := h
  refine ⟨total,ps,targets,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,assigned,_⟩ := targets
  intro addr seed base
  obtain ⟨fs,res,reader,static,runs⟩ := read addr seed base
  refine ⟨fs,res,reader,static,?_⟩
  obtain ⟨eval,len,values⟩ := assigned addr
  intro b place
  obtain ⟨c,tables⟩ := Eager.tables (res := res) ready host fits reader.files reader.bindings
    eval len b place
  exact ⟨c,tables,tables.writes ready image fits reader.files null values runs⟩

theorem physical_eager (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) :
    EagerImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j l out :=
  (physical_sections mode ready image host small data checked fits files).eager
    ready image host.inMemory files (fun _ => rfl)

theorem lld_eager (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) (plain : ∀ k, OrdinaryName j k) :
    EagerImage true d n ns flags (lld mode r) r j l out :=
  (lld_sections mode ready image host small data checked fits files plain).eager
    ready image host.inMemory files (fun _ => rfl)

theorem link_eager (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 → FitsFiles j →
      ∀ d n ns flags, NameTable d n ns r j → LengthsChecked d flags r j → FitsShards d r j →
      EagerImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j (layout j) out) := by
  obtain ⟨j,ready,image⟩ := linked ok
  exact ⟨j,ready,fun small files _ _ _ _ data checked fits =>
    physical_eager mode ready image host small data checked fits files⟩

theorem audit_eager (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : auditImage j out = .ok l) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) :
    EagerImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j l out :=
  physical_eager mode ready ((auditImage_iff ..).mp ok).2 host small data checked fits files

theorem stripped_eager (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : Stripped.audit j out = .ok l) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) :
    EagerImage false d n ns flags (withMasks mode r (nativeDefinitions r)) r j l out :=
  physical_eager mode ready ((Stripped.audit_iff ..).mp ok).2 host small data checked fits files

end LinkReference.Batch
