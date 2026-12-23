import LinkReferenceOverlayAudit
import LinkReferenceLoad

/-! A successful link accounts for all the live inputs, publishes the
program table of the ROM arrangement and relocates at the execution
address. Neither construction nor external replay treats the overlapping
virtual ranges as an ordinary Linux process map. -/
namespace LinkReference.Overlay
open LinkObjects LinkPlan Relr.Elf
open Packing (Region Group)
open Relr.Dynamic.Region (member total endV)

variable {xs : List Spec} {j : Job} {b : ByteArray} {rs : List Region}

private theorem output_order (ps disk gs) :
    (outputs (allocate ps disk gs)).map (·.placed.group) = gs := by
  have each (g : Group) (d : Nat) :
      (region ps g d).outputs.map (·.placed.group) = [g] := by
    have same : (region ps g d).run = first g := by
      unfold region
      split
      · unfold ScriptPhdr.adjusted
        dsimp only
        split <;> rfl
      rfl
    rw [Packing.Region.outputs,List.map_map]
    change ((region ps g d).sections.map Packing.Placed.group) = _
    rw [Packing.Region.sections,Packing.arranged,same]
    rfl
  induction gs generalizing disk with
  | nil => rfl
  | cons g gs ih =>
    rw [allocate,outputs,List.flatMap_cons,List.map_append,each]
    exact congrArg (g :: ·) (ih _)

theorem arranged {candidate : Option ByteArray}
    (ok : arrange xs j candidate = .ok rs) :
    Valid xs j rs ∧ ((slots rs).map Slot.part).Perm j.parts ∧
    ∃ (src : String) (size : Nat) (p : Packing.Plan j.parts), j.options.script = some src ∧
      Packing.ScriptLayout.replay src j size = some p ∧
      (outputs rs).map (·.placed.group) = p.groups := by
  unfold arrange at ok
  split at ok <;> try contradiction
  rename_i src source
  split at ok <;> try contradiction
  rename_i size hsize
  split at ok <;> try contradiction
  rename_i p replay
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,valid,ok⟩ := bind_read ok
  cases ok
  refine ⟨of_decide_eq_true (checked valid),?_,src,size,p,source,replay,output_order ..⟩
  rw [slots,member_parts,output_order]
  exact p.perm

/-- The ith member is loaded from the initial LMA plus the aggregate
size of all earlier members. Its end fits the common RAM window. -/
theorem member_location {spec : Spec} (valid : Valid xs j rs) (selected : spec ∈ xs)
    {pre post : List Region} {r h : Region} (head : (window spec rs).head? = some h)
    (sequence : window spec rs = pre ++ r :: post) :
    r.addr = h.addr ∧ r.physical = h.physical + total (pre.map length) ∧
    r.stop ≤ endV h.addr ((window spec rs).map length) := by
  obtain ⟨_,_,layout⟩ := (valid.1 spec selected).1
  specialize layout h head
  rw [sequence,List.map_append,List.map_cons,List.map_append,List.map_cons] at layout
  have ⟨row,peak,_⟩ := member h.addr h.physical (pre.map length) (post.map length) (length r)
  rw [← layout,List.length_map,List.getElem?_append_right (by simp),List.length_map,
      Nat.sub_self,List.getElem?_cons_zero] at row
  have ⟨v,_,p⟩ := Relr.Dynamic.Place.Row.mk.inj (Option.some.inj row)
  refine ⟨v,p,?_⟩
  rw [sequence,List.map_append,List.map_cons]
  unfold length at peak ⊢
  omega

theorem linked {machine flags : Nat} {x : Runtime.Image} (ready : prepare xs j machine flags = .ok x) (file : x.encode = some b) :
    ∃ rs, Valid xs j rs ∧ ((slots rs).map Slot.part).Perm j.parts ∧
      loads b = programs rs ∧ ValidAt j.source (placement j rs) b := by
  obtain ⟨rs,placed,ok⟩ := bind_read ready
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  have shape := arranged placed
  obtain ⟨disk,fields⟩ := Runtime.Image.correct file
  refine ⟨rs,shape.1,shape.2.1,?_,fields⟩
  let t := tables j rs
  apply read_programs (osabi := t.osabi) (entryPoint := target (placement j rs) j.start)
    (off := t.shoff) (count := t.count) (machine := machine) (flags := flags)
  intro c m
  exact disk.2 c (List.mem_append_left _ m)

/-- Each byte of a shared member has the same offset within the
segment's file, execution and load ranges. -/
theorem shared_byte {p : Program} {r : Region} (inside : Included p r)
    {i : Nat} (bound : i < r.load.filesz) :
    ∃ k < p.segment.filesz, r.file+i = p.segment.offset+k ∧
      r.addr+i = p.segment.vaddr+k ∧ r.physical+i = p.physical+k := by
  obtain ⟨lo,_,_,disk,rom,hi,_⟩ := inside
  exact ⟨r.addr-p.segment.vaddr+i,by omega,by omega,by omega,by omega⟩

theorem audited {stripped : Bool} {machine flags : Nat} (ok : audit xs j b stripped machine flags = .ok ()) :
    ∃ rs, Valid xs j rs ∧ ((slots rs).map Slot.part).Perm j.parts ∧
      (∃ legacy, Headers legacy rs b stripped machine ∧
        ∀ r ∈ rs, r.file % (reported legacy r).align = r.addr % (reported legacy r).align ∧
          ∃ p ∈ loads b, p = reported legacy r ∨
            (Joined legacy p (contributors rs p) ∧ Included p r)) ∧
      Contents j rs b stripped machine flags ∧ ValidAt j.source (placement j rs) b := by
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨rs,placed,ok⟩ := bind_read ok
  obtain ⟨_,read,ok⟩ := bind_read ok
  have shape := arranged placed
  have content : Contents j rs b stripped machine flags := of_decide_eq_true (checked read)
  refine ⟨rs,shape.1,shape.2.1,?_,content,(validateAt_iff ..).mp (checked ok)⟩
  have mode : ∃ legacy, Headers legacy rs b stripped machine := by
    rcases content.2.2.2.2.2.2.2.1 with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨legacy,headers⟩ := mode
  refine ⟨legacy,headers,?_⟩
  intro r m
  obtain ⟨_,aligned,count⟩ := headers.1.1 r m
  obtain ⟨p,hit⟩ := List.length_pos_iff_exists_mem.mp (show 0 <
    ((loads b).filter fun p => claims p r).length by omega)
  obtain ⟨mem,claim⟩ := List.mem_filter.mp hit
  have owns : r ∈ contributors rs p := List.mem_filter.mpr ⟨m,claim⟩
  refine ⟨aligned,p,mem,?_⟩
  rcases headers.1.2 p mem with desc | stack
  · rcases desc with single | joined
    · exact .inl (single.2 _ owns).eq
    · exact .inr ⟨joined,joined.2.2.2.2.2.2.2.2 _ owns⟩
  simp [claims,stack.1] at claim

end LinkReference.Overlay
