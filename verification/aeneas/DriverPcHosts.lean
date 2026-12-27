import DriverPcHostsVector
import DriverPcHostsGeometry
import DriverPcHostsSizes
import DriverPcHostsDrop
import DriverPcWritableHeaders

/-! From the projected input of the serial GNU assignment closure to
the ordinary address pass. The serial classifier/dispatcher, intermediate
driver field copies and the caller's named bit are outside these extracts. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
namespace DriverPcHosts
open LoadStage DriverPcWritable
open scoped DriverAddressPass.Route

/-- Scan and renumber using the order that drop_empty actually returned.
The assignment and its input order do not change. -/
theorem finish {p i xs ys ss before v n o a scan last}
    (pass : Pass p i xs ys ss before v n o a scan last) (after : Slice LoadBody.Id)
    (sub : ∃ keep : LoadBody.Id → Bool, after.val = i.order.val.filter keep) :
    ∃ s final, Pass p i xs ys ss after v n o a s final := by
  have h : DriverAddressPass.Input xs i.order after ss :=
    ⟨pass.input.simple,pass.input.row,sub,pass.input.small⟩
  obtain ⟨s,scanned,_⟩ := DriverAddressPass.scans h.simple h.row pass.flags after
  obtain ⟨keep,filtered⟩ := sub
  obtain ⟨moved,final,e,r,_⟩ := LayoutHanded.segments_on keep a.segments.slice i.order after
    h.once filtered h.small 4096#u64 false (.inr rfl)
  exact ⟨s,final,pass.batch,h,pass.built,pass.first,pass.group,pass.groups,pass.mapped,
    pass.count,pass.bound,pass.apart,pass.reserve,pass.image,pass.asked,pass.placed,pass.shape,
    pass.flags,pass.calls.permission,pass.calls.options,pass.placed.run,scanned,moved,e,r⟩

/-- Parameterize over the actual retention callback. For GNU scriptless
.bss this is the named bit. With no emitted relocs, copies or special
empty-section retention, the caller gives false. -/
def Covered (seed : BaldStage.Addresses) (out : bald_layout_bin_serial.bald_layout_script_types.OutSecs) : Prop :=
  ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a,
    bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks (over OrderCalls.given (vector out))
      (LayoutExample.link false) 62#u16 false () = ok (ids,over OrderCalls.given xs) ∧
    ids.val.map (fun id => (ys.val[LoadBody.number id]?).map (·.size)) = [some 9#u64,some 2#u64,some 0#u64] ∧
    (∀ {F : Type} (inst : core.ops.function.Fn F LoadBody.Id Bool) (kept : F) (b : Bool),
      (∀ id, ids.val[2]? = some id → inst.call kept id = ok b) →
      ∃ after scan last, bald_layout_segment_numbers.drop_empty inst (over numberedSection ys) ids kept = ok after ∧
        after.val = (if b then ids.val else ids.val.take 2) ∧
        Pass PC.program (site ids.slice) xs ys Actual.ordered after.slice v n o a scan last) ∧
    (∃ after scan last, bald_layout_segment_numbers.drop_empty unkept (over numberedSection ys) ids () = ok after ∧
      after.val = ids.val.take 2 ∧ after.val.length = 2 ∧
      Pass PC.program (site ids.slice) xs ys Actual.ordered after.slice v n o a scan last) ∧
    n.val = 2 ∧ n.val ≤ ids.val.length ∧ o.relro = true ∧ a.relro.size = 0#u64 ∧
    ∃ finish ≤ a.file.val, ∃ ts start, let data := placedAt seed o ys a finish
      LayoutStage.Sited (xs.val.map staged) data ∧ LayoutStage.Alone data ∧
      DefaultStage.Covers ids.slice ts data ∧ Laid (Actual.ordered.map staged) (ts.map staged) data start ∧
      ∀ g ∈ data.segments, DriverRoutePages.Safe g

theorem Run.pc_coverage {out rows} (run : Run PC.program out rows) (seed : BaldStage.Addresses) :
    Covered seed out := by
  obtain ⟨ids,xs,ys,v,n,o,a,_,_,sorted,pass⟩ := Actual.pass (before := vector out)
    (List.Perm.of_eq (projected run).1)
  have sz : ids.val.map (fun id => (ys.val[LoadBody.number id]?).map (·.size)) =
      [some 9#u64,some 2#u64,some 0#u64] := sizes pass
  refine ⟨ids,xs,ys,v,n,o,a,sorted,sz,?_,?_,pass.count,pass.bound,
    pass.asked.trans request.2.2.2.2.2.1,pass.placed.empty,
    pass.placed.coverage pass.batch pass.image pass.group seed⟩
  · intro F inst kept b test
    obtain ⟨after,e,h,sub⟩ := dropWith ys ids sz inst kept b test
    obtain ⟨s,f,p⟩ := finish pass after.slice sub
    exact ⟨after,s,f,e,h,p⟩
  · obtain ⟨after,e,h,sub⟩ := drop ys ids sz
    obtain ⟨s,f,p⟩ := finish pass after.slice sub
    have length : ids.val.length = 3 := by simpa using congrArg List.length sz
    exact ⟨after,s,f,e,h,by rw [h,List.length_take,length]; rfl,p⟩

/-- The data payload is not a field of OutputSection. Relate each
source byte to the position assigned to its contribution, before copying. -/
def DataRows (rows : List (Slice bald_layout_bin_serial.bald_layout_placement.Placement)) : Prop :=
  ∀ file index offset byte, (file,index,offset,byte) ∈
      [(0,3,0#u64,5),(1,2,1#u64,6)] →
    (file,index,".data",1,3,1,1,[byte]) ∈ contributions PC.program ∧
    ∃ table row, rows[file]? = some table ∧ table.val[index]? = some row ∧
      SerialRows.Says row 1#u32 offset

theorem Run.bytes {out rows} (r : Run PC.program out rows) : DataRows rows := by
  have at_ := r.exact.2.2.2
  intro file index offset byte m
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨by rw [original]; decide,at_ 0 left rfl 3#usize data 1#u32 0#u64 (by simp [left])⟩
  · exact ⟨by rw [original]; decide,at_ 1 right rfl 2#usize data 1#u32 1#u64 (by simp [right])⟩

/-- No lookup outcomes, section permutation or successful assignment
are hypotheses. The same host vector serves every call downstream. -/
theorem pc_hosts (seed : BaldStage.Addresses) :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    Geometry.ReadsAll PC.first left ∧ Geometry.ReadsAll LinkShared.second right ∧
    (∀ (obj : Str) (crt : Str → Aeneas.Std.Result Bool) (a : SystemLink.Atom), a ∈ PC.program.atoms.toList →
      ∀ n, OutputNames.bytes n = LinkReserved.ascii a.data.name →
      letI := nameCalls crt
      bald_layout_bin_names.default_orphan_name obj 62#u16 n naming = ok n ∧
        OrphanNames.Titled n (LinkReserved.ascii a.data.name)) ∧
    ∃ out rows, Run PC.program out rows ∧ Tables out rows ∧ DataRows rows ∧
      List.Forall₂ Corresponds (vector out).val (hosts PC.program) ∧
      (vector out).val = (hosts PC.program).map primary ∧ Covered seed out := by
  obtain ⟨out,rows,r,_,t⟩ := serial
  exact ⟨request.1,request.2.1,request.2.2.1,Geometry.headers.1,Geometry.headers.2,
    retained,out,rows,r,t,r.bytes,
    (projected r).2.1,(projected r).1,r.pc_coverage seed⟩

#print axioms Run.bytes
#print axioms finish
#print axioms Run.pc_coverage
#print axioms pc_hosts
end DriverPcHosts
