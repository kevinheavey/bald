import LinkEagerInstall
import LinkEagerPhysical

/-! A fresh static link with one resolution. The eager context is
built from that very array of globals. No per-name selector replay
is needed in the construction of the values vector. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
namespace LinkReference.Batch
open Defining
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def BoundImage (strict : Bool) (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (flags : InputRow → Std.U32) (mode : GlobalValue.Mode) (r : Request) (j : Job)
    (l : Layout) (out : ByteArray) :=
  let ss := (workers d n ns r j).map Keys.Work.shard
  let choose := Eager.selector strict mode r
  ∃ total ps, TargetTables d n ns flags choose r j l out total ps ∧
    ∀ addr seed base, ∃ fs res,
      Reader strict r j addr ps ss (d.route n) total seed base fs res ∧
      StaticFlags res (plainFlags res) ∧
      ∀ b place, ∃ c, Eager.fromResolution mode r j l ps fs res b place = ok c ∧
        Eager.Tables b place fs res ps choose r j l addr c ∧
        Eager.Writes choose r j l out seed fs res b c

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32} {strict : Bool}
    {mode : GlobalValue.Mode}

theorem EagerImage.bound
    (h : EagerImage strict d n ns flags (Eager.selector strict mode r) r j l out) :
    BoundImage strict d n ns flags mode r j l out := by
  obtain ⟨total,ps,targets,read⟩ := h
  refine ⟨total,ps,targets,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,names,_,_,assigned,_⟩ := targets
  intro addr seed base
  obtain ⟨fs,res,reader,static,build⟩ := read addr seed base
  refine ⟨fs,res,reader,static,?_⟩
  obtain ⟨eval,len,_⟩ := assigned addr
  intro b place
  obtain ⟨c,tables,writes⟩ := build b place
  exact ⟨c,(Eager.reuse mode l reader.bindings names eval len b place).trans tables.run,tables,writes⟩

theorem link_bound (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ (FitsFiles j → ∀ d n ns flags, NameTable d n ns r j →
      LengthsChecked d flags r j → FitsShards d r j →
      BoundImage false d n ns flags mode r j (layout j) out) := by
  obtain ⟨j,ready,build⟩ := link_selected mode ok host
  exact ⟨j,ready,fun files _ _ _ _ data checked fits =>
    (build files _ _ _ _ data checked fits).bound⟩

end LinkReference.Batch
