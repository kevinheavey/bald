import DriverPcLast
import DriverPcToPlacedOrder
import DriverPcToPlacedSettings

/-! One address assignment for the very vector and order from the
marked return. Neither the header policy nor the later traversal
filter can choose a different ordinary route result. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcToPlaced
open LoadStage DriverPcWritable DriverPcHosts DriverPcPlaced
open DriverAddressPass DriverAddressPass.Route

open DriverPcFinalBin (Returned At)
open DriverPcRetention (Feed closure caller)
open HeaderHandover (Layout)
open bald_layout_assign_addresses (AssignedAddresses)

variable {σ : Type} [bald_output_header_layout.Foreign σ]
    {x : Layout (σ := σ)} {seed : BaldStage.Addresses}
    {before : Slice Step.Section} {ids : alloc.vec.Vec OrderCalls.Given.Id}
    {xs ys : Slice Step.Section} {after : Slice LoadBody.Id} {v : alloc.vec.Vec Seg.Segment}
    {n : Std.Usize} {o : bald_layout_default_addresses.Options} {a : bald_layout_default_addresses.Addresses}
    {s : Scans} {last : Slice FinishPages.Segment} {r r' : AssignedAddresses (σ := Unit)}

/-- The same installed ordinary call returns a unique record. -/
theorem sameRoute {u p u' p'}
    (d : Delivered x seed u p before ids xs ys after v n o a s last r)
    (e : Delivered x seed u' p' before ids xs ys after v n o a s last r') : r = r' := by
  obtain ⟨_,_,left⟩ := d.1
  obtain ⟨_,_,right⟩ := e.1
  have eq := (Prod.mk.inj (DefaultStage.inj (left.symm.trans right))).1
  exact core.result.Result.Ok.inj (Option.some.inj eq)

/-- Use the entire marked storage. The older unmarked permutation
hypothesis of placed would lose script_name_primary. -/
theorem shared {out rows} (run : Run PC.program out rows)
    (arr : Arranged (vector out) ids xs)
    (pass : Pass PC.program (site ids.slice) xs ys Actual.ordered after v n o a s last)
    (x : Layout (σ := σ)) (seed : BaldStage.Addresses) :
    ∃ r, ∀ still protect, Delivered x seed still protect (vector out) ids xs ys after v n o a s last r := by
  obtain ⟨len,rank,_⟩ := rankedInput run arr
  obtain ⟨r,d⟩ := deliver x seed false true len actualNames rank pass
  refine ⟨r,fun still protect => ?_⟩
  obtain ⟨r',e⟩ := deliver x seed still protect len actualNames rank pass
  rw [sameRoute d e]
  exact e

/-- This is an output of the seam. The address call, placement
provenance and post-drop scan all share one existential scope. -/
def Placed (b : Returned) (x : Layout (σ := σ)) (seed : BaldStage.Addresses)
    (feed : Feed) (data : BaldStage.Addresses) : Prop :=
  Run PC.program b.outsecs b.placements ∧ DriverPcLast.Ready b ∧
  DriverPcRetentionFed.Fed b.placements ∧
  ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a scan last after s final r,
    Arranged (vector b.outsecs) ids xs ∧
    xs.val = (vector b.outsecs).val.map (ranked false) ∧ xs.val = Actual.ordered ∧
    ids.val = [0#u32,1#u32,2#u32] ∧
    Pass PC.program (site ids.slice) xs ys Actual.ordered ids.slice v n o a scan last ∧
    (∃ z, ys.val[2]? = some z ∧ z.size = 0#u64 ∧ OutputNames.bytes z.name = LinkReserved.ascii ".bss") ∧
    bald_layout_segment_numbers.drop_empty (closure ys (caller none none))
      (over numberedSection ys) ids feed = ok after ∧ after.val = [0#u32,1#u32] ∧
    Pass PC.program (site ids.slice) xs ys Actual.ordered after.slice v n o a s final ∧
    data = placedAt seed o ys a a.file.val ∧ data.headers = 288 ∧ data.finish = a.file.val ∧
    LayoutStage.Sited ((vector b.outsecs).val.map staged) data ∧ LayoutStage.Alone data ∧
    ∀ still protect, Delivered x seed still protect (vector b.outsecs) ids xs ys after.slice v n o a s final r

theorem returned {b : Returned} (run : Run PC.program b.outsecs b.placements)
    (ready : DriverPcLast.Ready b) (x : Layout (σ := σ)) (seed : BaldStage.Addresses) (feed : Feed) :
    ∃ data, Placed b x seed feed data := by
  have keep := ready
  obtain ⟨_,_,_,_,_,_,_,_,ids,xs,ys,v,n,o,a,scan,last,arr,p⟩ := ready
  obtain ⟨_,rank,order⟩ := rankedInput run arr
  obtain ⟨exactIds,fed,zero,after,s,final,dropEq,short,pass⟩ := filtered run arr p feed
  obtain ⟨r,done⟩ := shared run arr pass x seed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sited,alone,_⟩ := done false true
  have headers : o.headers.val = 288 := by rw [pass.reserve,pass.count,pass.apart]; rfl
  exact ⟨_,run,keep,fed,ids,xs,ys,v,n,o,a,scan,last,after,s,final,r,arr,rank,order,exactIds,p,
    zero,dropEq,short,pass,rfl,headers,rfl,sited,alone,done⟩

theorem onMarked {out rows} (run : Run PC.program out rows) {call : Option DriverPcMetadata.Exit}
    (exit : call = some (.marked out rows [] DriverPcMetadata.absent))
    (x : Layout (σ := σ)) (seed : BaldStage.Addresses) (feed : Feed) :
    ∃ b data, call.bind (DriverPcLast.resume DriverPcMetadata.site true false) = some b ∧
      b.outsecs = out ∧ b.placements = rows ∧
      DriverPcLast.Tail out rows [] DriverPcMetadata.absent true true false b ∧
      Placed b x seed feed data := by
  obtain ⟨b,res,_,outEq,rowEq,tail,ready⟩ := DriverPcLast.onMarked run exit
  obtain ⟨data,placed⟩ := returned (by rw [outEq,rowEq]; exact run) ready x seed feed
  exact ⟨b,data,res,outEq,rowEq,tail,placed⟩

#print axioms sameRoute
#print axioms shared
#print axioms returned
#print axioms onMarked
end DriverPcToPlaced
