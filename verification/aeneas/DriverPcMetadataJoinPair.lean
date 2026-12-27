import DriverPcMetadataJoin

/-! One witness across both boundaries, with the file and section
indices shared by the ELF, name lookup and placement observations. -/
open Aeneas Aeneas.Std bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
namespace DriverPcMetadataJoin
open DriverPcHosts DriverPcCombine DriverPcMetadata DriverPcMetadataStorage OutputLookup
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {out : OutSecs} {rows : Rows}

def Sources (o : OutSecs) (ps : Rows) : Prop :=
  ∀ file path b es, (file,path,b,es) ∈
      [(0,"a.o",PC.first,left),(1,"b.o",LinkShared.second,right)] →
    PC.files.read path = some b ∧ Geometry.allocIndices b = es.map (·.1.val) ∧
    ∀ n x i off, (n,some (x,i,off)) ∈ es →
      Geometry.Reads b n x ∧ (bound o x.called).map (·.val) = some i.val ∧
      ∃ arena p, ps[file]? = some arena ∧ arena.val[n.val]? = some p ∧ SerialRows.Says p i off

theorem sources (r : Run PC.program out rows) : Sources out rows := by
  have hits : ∀ e ∈ left ++ right,
      (e.2.map fun z => finalRows.findIdx? (named z.1.called) = some z.2.1.val).getD False := by
    simp only [left,right,List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true,Option.map_some,Option.getD_some]
    decide +kernel
  intro file path b es part
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at part
  have facts : PC.files.read path = some b ∧ Geometry.allocIndices b = es.map (·.1.val) ∧
      Geometry.ReadsAll b es ∧ [left,right][file]? = some es ∧ es ⊆ left ++ right := by
    rcases part with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨rawFiles.1,Geometry.allocated.1,Geometry.headers.1,rfl,List.subset_append_left ..⟩
    · exact ⟨rawFiles.2.1,Geometry.allocated.2.1,Geometry.headers.2,rfl,List.subset_append_right ..⟩
  obtain ⟨read,alloc,headers,atFile,sub⟩ := facts
  refine ⟨read,alloc,?_⟩
  intro n x i off pos
  refine ⟨headers _ pos,?_,r.exact.2.2.2 file es atFile n x i off pos⟩
  rw [r.exact.1.table.first,r.exact.1.secs]
  exact hits _ (sub pos)

/-- No existing prescan is required. The same witness also covers
both sizes of the empty prescan and both force_common settings. -/
theorem pc_join :
    DriverGnuDomain.Domain PC.files args ∧
    DriverGnuDomain.inv.select args = .ok (⟨.bfd,false⟩,args) ∧
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    PC.program.options.script = none ∧ pcMerge = [] ∧ pcCommon = false ∧
    machines = [62,62] ∧ matchesAny [".note.gnu.property"] = [] ∧
    matchesAny [".riscv.attributes",".ARM.attributes",".gnu.attributes"] = [] ∧
    ∃ o ps, Run PC.program o ps ∧ Sources o ps ∧ ps.map (·.val) = arenas ∧
      State o finalRows ∧ Tables o ps ∧ DataRows ps ∧
      ∀ pre force,
        let call := run o ps o.secs.val.length pre force pcMerge pcCommon []
        call = some (emptyResult o ps 3) ∧
        call.bind resume = some (.marked o ps [] absent) ∧
        call.bind marked = some (emptyResult o ps 3,[],absent) := by
  obtain ⟨domain,profile,cmd,job,program,_,_,_,_,_,_,o,ps,r,_⟩ := pc_pair
  exact ⟨domain,profile,cmd,job,program,scriptless,pc_inputs.1,pc_inputs.2,
    rawFiles.2.2.1,noInputs.1,noInputs.2.1,o,ps,r,sources r,both r,r.exact.1,r.exact.2,
    r.bytes,through r⟩

/-- Flip only the selected Small payload's fragment flag. Its true
value must survive mark. Reject both flag loss and a bogus hosted
entry for the actual writable data host. -/
theorem flagAndHost (r : Run PC.program out rows) :
    let changed := {emptyResult out rows 3 with many_merge_frags := true}
    let call := bin_finish out rows out.secs.val.length
      (some (false,{emptyDedup 16 with many_merge_frags := true})) false pcMerge pcCommon []
    call = some changed ∧ call.bind marked = some (changed,[],absent) ∧
    call.bind marked ≠ some (emptyResult out rows 3,[],absent) ∧
    (bound out (literal ".data")).map (·.val) = some 1 ∧
    call.bind resume ≠ some (.marked out rows [1#u32] absent) := by
  intro changed call
  have ret : call = some changed := by
    unfold call
    rw [pc_inputs.1,pc_inputs.2,r.exact.1.secs]
    rfl
  obtain ⟨_,_,_,_,_,_,_,a,b⟩ := onReturn r ret
  simp only [ret,Option.bind,b,a]
  refine ⟨trivial,trivial,?_,(lookups r).2.1,?_⟩
  · intro h
    have flag : true = false := congrArg (fun t => t.1.many_merge_frags) (Option.some.inj h)
    cases flag
  · intro h
    cases h

#print axioms sources
#print axioms pc_join
#print axioms flagAndHost
end DriverPcMetadataJoin
