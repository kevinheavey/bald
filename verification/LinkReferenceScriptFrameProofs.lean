import LinkReferenceScriptRuntimeProofs
import LinkReferenceUnwindProofs

/-! Certify that the separately placed index covers exactly the PC ranges
from the selected FDEs. Physical input order does not decide search order. -/
namespace LinkReference.Runtime
open LinkObjects LinkPlan Relr.Elf Packing

namespace ScriptFrames

theorem selected {r : Frames.Record} {ps : List Part} {rs : List Frames.Record} :
    r ∈ retain ps rs ↔ r ∈ rs ∧ ∃ p ∈ ps, p.block.id = r.code := by
  simp [retain,List.mem_filter,List.any_eq_true]

theorem literal {p : Part} {b : ByteArray} {start i : Nat} (hi : i < p.size) :
    (block b start p).sites[i]? =
      some ⟨p.block.id,i,.literal,none,bytes b (start+i),false⟩ := by
  rw [block,List.getElem?_map,List.getElem?_range hi]
  rfl

theorem rendered {os : List OutputSection} {l : Layout} {rs : List Frames.Record} {d : Data}
    (active : rs ≠ []) (ok : render os l rs = .ok d) :
    d.ranges = (rs.filterMap (Frames.retain l)).map Frames.Live.span ∧
    d.ranges.length = rs.length ∧
    ∃ h, index os = some h ∧ complete h := by
  unfold render at ok
  rw [ite_eq_right (by simpa using active)] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i h picked
  obtain ⟨_,shape,ok⟩ := bind_read ok
  obtain ⟨_,count,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,(List.length_map ..).trans (eq_of_beq (checked count)),
    h,picked,((Bool.and_eq_true ..).mp (checked shape)).2⟩

end ScriptFrames

namespace Scripted

variable {j : Job} {rs : List Frames.Record} {src : String} {x : Image} {b : ByteArray}

theorem frame_header (ready : place j src rs = .ok x) (active : rs ≠ [])
    (encoded : x.encode = some b) :
    x.ranges = (rs.filterMap (Frames.retain x.placement)).map Frames.Live.span ∧
    x.ranges.length = rs.length ∧
    ∃ h, ScriptFrames.program h ∈ loads b ∧ ScriptFrames.complete h ∧
      h.placed.group.requested = some h.placed.addr := by
  obtain ⟨p,_,valid,data,render,rfl⟩ := accepted ready
  obtain ⟨ranges,count,h,idx,complete⟩ := ScriptFrames.rendered active render
  have m := List.mem_of_find?_eq_some idx
  refine ⟨ranges,count,h,?_,complete,(valid.2.2.1 _ m).1⟩
  simp [headers encoded,programs,idx]

/-- A lookup uses the actual placed PC and the original code-relative
addend of a retained record, including when the index precedes the CIE. -/
theorem search {r : Request} (made : prepare r = .ok x) (ok : link r = .ok b)
    (ready : place j src rs = .ok x) (active : rs ≠ []) :
    ∃ t, Unwind.output b true = .ok t ∧ ∀ pc,
      (∃ row, Unwind.search t.index pc = some row) ↔
      ∃ f ∈ rs, ∃ base, x.placement.find? (fun a => a.id == f.code) = some base ∧
        Unwind.Contains ⟨base.address+f.addend,f.len⟩ pc := by
  have encoded : x.encode = some b := by
    have result := ok
    simp only [link,made,Bind.bind,Except.bind] at result
    split at result <;> try contradiction
    rename_i data wrote
    obtain ⟨_,_,result⟩ := bind_read result
    cases result
    exact wrote
  obtain ⟨ranges,count,_⟩ := frame_header ready active encoded
  obtain ⟨t,read,_,_,covers⟩ := Frames.lookup made ok (by
    intro empty
    rw [empty,List.length_nil] at count
    exact active (List.length_eq_zero_iff.mp count.symm))
  refine ⟨t,read,fun pc => ?_⟩
  constructor
  · rintro ⟨row,hit⟩
    obtain ⟨m,covered⟩ := (covers pc row.span).mp ⟨row,hit,rfl⟩
    rw [ranges] at m
    obtain ⟨live,existsLive,span⟩ := List.mem_map.mp m
    obtain ⟨f,mem,base,found,rfl⟩ := (Frames.retained ..).mp existsLive
    rw [← span] at covered
    exact ⟨f,mem,base,found,covered⟩
  · rintro ⟨f,mem,base,found,contains⟩
    let live : Frames.Live := ⟨⟨base.address+f.addend,f.len⟩,f.instructions⟩
    have m : live ∈ rs.filterMap (Frames.retain x.placement) :=
      (Frames.retained ..).mpr ⟨f,mem,base,found,rfl⟩
    obtain ⟨row,hit,_⟩ := (covers pc live.span).mpr
      ⟨by rw [ranges]; exact List.mem_map_of_mem m,contains⟩
    exact ⟨row,hit⟩

end Scripted
end LinkReference.Runtime
