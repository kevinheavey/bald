import LinkEagerBound
import LinkEagerDiscard
import LinkEagerShared
import LinkWorkerPlan
import LinkResolverCaller

/-! Use the output plan to construct every placement row in the
eager context of a fresh image. The same resolution supplies the
file IDs, physical SIZE reads and all initialized writers. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
namespace LinkReference.Batch
open Defining
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def PlacedImage (strict : Bool) (d : NameData) (n : Std.Usize) (ns : Keys.Widths)
    (flags : InputRow → Std.U32) (mode : GlobalValue.Mode) (r : Request) (j : Job)
    (out : ByteArray) :=
  let l := layout j
  let ss := (workers d n ns r j).map Keys.Work.shard
  let choose := Eager.selector strict mode r
  ∃ total ps, TargetTables d n ns flags choose r j l out total ps ∧
    ∃ t, SlotPlan d n r j flags ss total ps t ∧
    ∀ addr seed base, ∃ fs res,
      Reader strict r j addr ps ss (d.route n) total seed base fs res ∧
      (∀ schedule, schedule.Perm (slotWrites ps) →
        runSlots d n r j t schedule = ok res.file_globals.slice) ∧
      StaticFlags res (plainFlags res) ∧
      let place := Eager.forFiles j fs
      ∀ b, ∃ c, Eager.fromResolution mode r j l ps fs res b place = ok c ∧
        Eager.Concurrent mode r j l ps fs res b place c ∧
        Eager.Invoked mode r j l ps fs res b place c ∧
        Resolver.Invoked mode r j l ps fs res b place c ∧
        Eager.Tables b place fs res ps choose r j l addr c ∧
        Eager.Directory r j c ∧ Eager.Writes choose r j l out seed fs res b c ∧
        Eager.WritesWith (LocalValue.shared c j) choose r j l out seed fs res b c

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {out : ByteArray} {flags : InputRow → Std.U32} {strict : Bool}
    {mode : GlobalValue.Mode}

theorem BoundImage.placed (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (host : Binding.InMemory r) (files : FitsFiles j)
    (h : BoundImage strict d n ns flags mode r j (layout j) out) :
    PlacedImage strict d n ns flags mode r j out := by
  obtain ⟨total,ps,targets,read⟩ := h
  obtain ⟨t,plan⟩ := targets.slots ready
  refine ⟨total,ps,targets,t,plan,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,names,_,totalLen,_⟩ := targets
  intro addr seed base
  obtain ⟨fs,res,reader,static,build⟩ := read addr seed base
  refine ⟨fs,res,reader,plan.vectors reader.slots,static,?_⟩
  intro _ b
  obtain ⟨c,run,tables,writes⟩ := build b (Eager.forFiles j fs)
  have len := tables.count
  rw [tables.values,List.length_map,nameTargets,List.length_map] at len
  have parallel := Eager.parallel_context names len run
  have count := reader.bindings.count.trans totalLen
  exact ⟨c,run,parallel,parallel.invoked count,
    Resolver.invoked ready image host files reader.bindings names len count run,
    tables,tables.directory ready image reader.files,writes,
    writes.shared tables ready image files reader.files (fun _ => rfl)⟩

theorem link_placed (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ (FitsFiles j → ∀ d n ns flags, NameTable d n ns r j →
      LengthsChecked d flags r j → FitsShards d r j →
      PlacedImage false d n ns flags mode r j out) := by
  obtain ⟨j,ready,image⟩ := linked ok
  exact ⟨j,ready,fun files _ _ _ _ data checked fits =>
    (selected_eager mode ready image host data checked fits files (strict := false)
      (by simp)).bound.placed ready image host.inMemory files⟩

end LinkReference.Batch
