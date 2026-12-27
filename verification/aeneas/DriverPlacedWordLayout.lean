import DriverPlacedWordHost
import DriverPlacedWordJoin

/-! Both serial tables and both output vectors are retained. The
pre-assignment sections are the actual serial projection while the
address record and the copy job use the post-assignment vector. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPlacedWord
open LoadStage DriverPcPlaced DriverPcWritable DriverPcHosts
open scoped DriverAddressPass.Route
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

abbrev TablesList := List (Slice bald_layout_bin_serial.bald_layout_placement.Placement)

def placements (rows : TablesList) (f n : Nat) : Option SharedTypes.bald_layout_placement.Placement :=
  (rows[f]?).bind fun table => (table.val[n]?).map fun p => ⟨p.out_sec,p.offset⟩

def sections (seed : BaldStage.Sections) (out : bald_layout_bin_serial.bald_layout_script_types.OutSecs)
    (rows : TablesList) : BaldStage.Sections :=
  {seed with outputs := (vector out).val.map staged, placements := placements rows}

theorem pair {out rows} (tabs : Tables out rows) (seed : BaldStage.Sections) :
    Pair (sections seed out rows) := by
  have get (f : Nat) es (e : [left,right][f]? = some es) size off
      (m : (1#usize,some (text size,0#u32,off)) ∈ es) :
      placements rows f 1 = some (spot off) := by
    obtain ⟨table,p,atF,atP,code,offset⟩ := tabs.2.2 f es e _ _ _ _ m
    have sec : p.out_sec = 0xffffffff#u32 := UScalar.eq_of_val_eq (by simpa using code)
    change table.val[1]? = some p at atP
    simp only [placements,atF,Option.bind_some,atP,Option.map_some,sec,offset,spot]
  exact ⟨get 0 left rfl 8#u64 0#u64 (by simp [left]),get 1 right rfl 1#u64 8#u64 (by simp [right])⟩

variable {σ β : Type} [bald_output_header_layout.Foreign σ] [bald_output_content_validate.Foreign β]

def Returned (x : HeaderHandover.Layout (σ := σ)) (seed : BaldStage.Addresses)
    (initial : BaldStage.Sections) (still protect : Bool)
    (s : BaldStage.Sections) (data : BaldStage.Addresses) : Prop :=
  ∃ out rows ids xs ys after v n o a scan last r,
    Run PC.program out rows ∧ Tables out rows ∧
    (vector out).val = (hosts PC.program).map primary ∧ s = sections initial out rows ∧
    Arranged (vector out) ids xs ∧ xs.val = (vector out).val.map (ranked false) ∧
    Pass PC.program (site ids.slice) xs ys Actual.ordered after v n o a scan last ∧
    Delivered x seed still protect (vector out) ids xs ys after v n o a scan last r ∧
    data = placedAt seed o ys a a.file.val ∧
    (finish x ys after r scan last protect).image.file_data_end.val = data.finish

structure Frame (x : HeaderHandover.Layout (σ := σ)) (seed : BaldStage.Addresses)
    (initial : BaldStage.Sections) (still protect : Bool)
    (s : BaldStage.Sections) (data : BaldStage.Addresses)
    (t : Host) (job : DriverAppliedWord.CopySite β) : Prop where
  returned : Returned x seed initial still protect s data
  table : Pair s
  location : Located data t job
  headers : data.headers = 288 ∧ data.headers ≤ t.offset.val

theorem gnu (x : HeaderHandover.Layout (σ := σ)) (seed : BaldStage.Addresses)
    (initial : BaldStage.Sections) (still protect : Bool)
    (blank : DriverProductionApplyTables.Copy.Output (σ := β)) :
    ∃ s data t job, Frame x seed initial still protect s data t job := by
  obtain ⟨_,_,_,out,rows,ids,xs,ys,v,n,o,a,run,tabs,_,eq,arr,rank,_,_,after,scan,last,r,
    _,_,_,pass,delivery⟩ := serialPlaced x seed still protect
  have first : (vector out).val[0]? = some Actual.code := by rw [eq,concrete]; rfl
  obtain ⟨extent,t,h,head⟩ := assigned pass delivery rank first rfl rfl rfl
  have reserve : o.headers.val = 288 := by rw [pass.reserve,pass.count,pass.apart]; rfl
  obtain ⟨job,loc⟩ := h.locate blank
  exact ⟨_,_,t,job,⟨out,rows,ids,xs,ys,after.slice,v,n,o,a,scan,last,r,run,tabs,eq,rfl,arr,
    rank,pass,delivery,rfl,extent⟩,pair tabs initial,loc,reserve,head⟩

/-- The older unmarked storage projection admits the same bounds.
This does not equate the two returned vectors or their file offsets. -/
theorem legacy (x : HeaderHandover.Layout (σ := σ)) (seed : BaldStage.Addresses)
    (still protect : Bool) (keep : LoadBody.Id → Bool)
    (blank : DriverProductionApplyTables.Copy.Output (σ := β)) :
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys after v n o a scan last r t, ∃ (job : DriverAppliedWord.CopySite β),
      Pass PC.program (site ids.slice) xs ys DriverPcWritable.ordered after v n o a scan last ∧
      Delivered x seed still protect raw ids xs ys after v n o a scan last r ∧
      Located (placedAt seed o ys a a.file.val) t job := by
  obtain ⟨_,_,_,ids,xs,ys,after,v,n,o,a,scan,last,r,_,rank,_,pass,delivery⟩ :=
    placed x seed still protect exampleHosts keep
  obtain ⟨_,t,h,_⟩ := assigned pass delivery rank (first := DriverPcWritable.code) rfl rfl rfl rfl
  obtain ⟨job,loc⟩ := h.locate blank
  exact ⟨ids,xs,ys,after,v,n,o,a,scan,last,r,t,job,pass,delivery,loc⟩

#print axioms pair
#print axioms gnu
#print axioms legacy
end DriverPlacedWord
