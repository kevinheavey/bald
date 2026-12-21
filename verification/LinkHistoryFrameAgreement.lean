import LinkHistoryFrameImage

namespace LinkHistoryFrames
open LinkObjects LinkObjects.Unwind LinkReference LinkPlan Relr.Elf

structure Agreement (p : Arch.InputPlan) (file : ByteArray) (s : Snapshot) : Prop where
  linked : p.link = .ok s.fresh
  planned : p.finish = .ok s.job
  loaded : Arch.Loaded p.arch s.job (layout s.job) s.fresh
  part : s.job.parts.filter (·.name == LinkReserved.ascii ".eh_frame") = [s.frame]
  mapped : Mapping s.job s.bases file p.arch.machine
  flags : number file 48 4 = p.arch.flags
  aligned : entry file % p.arch.ialign = 0
  text : ∀ x ∈ s.job.parts, x.block.id ≠ s.frame.block.id →
    SameText s.job s.bases file s.fresh x
  physical : directory p.arch.machine file = .ok s.native
  reference : scan p.arch.machine s.fresh (tableAt (layout s.job) s.frame) false = .ok s.records
  live : ∀ e ∈ s.native.entries, Covers s.job s.bases s.frame.block.id e
  selected : ∀ e ∈ s.records, Covers s.job (layout s.job) s.frame.block.id e
  same : (s.native.entries.map (view (entry s.fresh))).Perm
    (s.records.map (view (entry file)))

variable {p : Arch.InputPlan} {file : ByteArray} {s : Snapshot}

theorem sound (ok : compare p file = .ok s) : Agreement p file s := by
  obtain ⟨fresh,built,more⟩ := bind_read ok
  obtain ⟨j,done,more⟩ := bind_read more
  obtain ⟨_,finish,_,_,_,load⟩ := Arch.linked built
  cases Except.ok.inj (finish.symm.trans done)
  split at more
  · rename_i q picked
    obtain ⟨_,read,more⟩ := bind_read more
    obtain ⟨_,scanRef,more⟩ := bind_read more
    obtain ⟨_,_,more⟩ := bind_read more
    obtain ⟨_,geo,more⟩ := bind_read more
    obtain ⟨_,code,more⟩ := bind_read more
    obtain ⟨_,live,more⟩ := bind_read more
    obtain ⟨_,selected,more⟩ := bind_read more
    obtain ⟨_,programs,last⟩ := bind_read more
    cases last
    obtain ⟨mapped,flags,aligned,_⟩ := of_decide_eq_true (LinkObjects.checked geo)
    exact ⟨built,done,load,picked,mapped,flags,aligned,
      of_decide_eq_true (LinkObjects.checked code),read,scanRef,
      of_decide_eq_true (LinkObjects.checked live),of_decide_eq_true (LinkObjects.checked selected),
      of_decide_eq_true (LinkObjects.checked programs)⟩
  · contradiction

/-- A lookup reaches a real, non-retired record. Its CIE format and
complete CFA program match a live record of the fresh link at the
corresponding instruction. This includes gaps and both endpoints. -/
theorem Agreement.lookup (h : Agreement p file s) (pc ref : Nat)
    (same : pc + entry s.fresh = ref + entry file) (fmt : Arch.Frame.Format) (prog : List Nat) :
    (∃ e ∈ s.native.entries, search s.native.index pc = some e.row ∧
      e.format = fmt ∧ e.instructions = prog) ↔
    ∃ f ∈ s.records, Contains f.row.span ref ∧ f.format = fmt ∧ f.instructions = prog := by
  obtain ⟨_,all,order⟩ := directory_checked h.physical
  constructor
  · rintro ⟨e,mem,found,rfl,rfl⟩
    have inside := ((search_exact order pc e.row).mp found).2
    obtain ⟨f,m,eq⟩ := List.mem_map.mp (h.same.mem_iff.mp (List.mem_map_of_mem mem))
    obtain ⟨addr,len,kind,program⟩ : f.row.span.start + entry file =
        e.row.span.start + entry s.fresh ∧ f.row.span.size = e.row.span.size ∧
        f.format = e.format ∧ f.instructions = e.instructions := by simpa [view] using eq
    exact ⟨f,m,by unfold Contains at *; omega,kind,program⟩
  · rintro ⟨f,m,inside,rfl,rfl⟩
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp (h.same.mem_iff.mpr (List.mem_map_of_mem m))
    obtain ⟨addr,len,kind,program⟩ : e.row.span.start + entry s.fresh =
        f.row.span.start + entry file ∧ e.row.span.size = f.row.span.size ∧
        e.format = f.format ∧ e.instructions = f.instructions := by simpa [view] using eq
    refine ⟨e,mem,(search_exact order pc _).mpr ⟨all.mem_iff.mpr (List.mem_map_of_mem mem),?_⟩,
      kind,program⟩
    unfold Contains at *
    omega

end LinkHistoryFrames
