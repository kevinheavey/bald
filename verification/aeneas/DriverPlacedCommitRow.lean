import DriverPlacedWord
import DriverCommittedFieldRead

/-! The actual row replaces the fixed Section and lookup in the original
committed-field example. All offsets below refer to the serial host. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverAppliedWord DriverPlacedWord DriverCommittedField DriverProductionPublish
open LinkRoutes DriverJobJoin DriverSharedDispatch
namespace DriverPlacedCommit

variable {δ β σ L : Type} [bald_output_header_layout.Foreign δ]
  [bald_output_content_validate.Foreign β] [Foreign σ] [ForeignCalls σ]
  {header : HeaderHandover.Layout (σ := δ)} {seed initial still protect}
  {s : BaldStage.Sections} {a : BaldStage.Addresses} {t : Host} {site : CopySite β}
  {look : Lookups L} {l : L} {S : Section (σ := σ)} {w : Std.U64} {u : Slice Std.U8}

theorem placement (frame : Frame header seed initial still protect s a t site) :
    LayoutStage.Sited s.outputs a ∧ LayoutStage.Alone a ∧
    t.flags = 6#u64 := by
  obtain ⟨out,rows,ids,xs,ys,after,v,n,o,address,scan,last,r,_,_,eq,rfl,_,_,_,delivery,rfl,_⟩ :=
    frame.returned
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sites,alone,_⟩ := delivery
  have first : (DriverPcHosts.vector out).val[0]? = some DriverPcHosts.Actual.code := by
    rw [eq,DriverPcWritable.concrete]; rfl
  exact ⟨sites,alone,(sites.same.2 0 (LoadStage.staged DriverPcHosts.Actual.code) t
    (by rw [List.getElem?_map,first]; rfl) frame.location.text.found).1⟩

/-- The rest of the input thread may write the one-byte definition
or any other file-backed allocated section. One share alone is allowed. -/
def Remaining (a : BaldStage.Addresses) (t : Host) (rest : Stores) : Prop :=
  ∀ z ∈ rest, z.1 = t.offset.val + 8 ∨ ∃ k, k ≠ 0 ∧ BaldStage.Zone a k z.1

def content (t : Host) (u : Slice Std.U8) (rest : Stores) : Content :=
  ⟨input t u ++ rest,[]⟩

theorem zones (frame : Frame header seed initial still protect s a t site)
    (h : Emitted a t site look l S w u) {rest : Stores} (other : Remaining a t rest) :
    (∀ z ∈ (content t u rest).inputs, a.headers ≤ z.1 ∧ z.1 < a.finish) ∧
    (∀ z ∈ rest, z.1 < t.offset.val ∨ t.offset.val + 8 ≤ z.1) := by
  obtain ⟨sites,_,flags⟩ := placement frame
  have text := frame.location.text
  have size := text.size
  have inText (i : Nat) (lo : t.offset.val ≤ i) (hi : i < t.offset.val + 9) :
      BaldStage.Zone a 0 i :=
    ⟨t,text.found,by rw [text.kind]; decide,by rw [flags]; decide,lo,by omega⟩
  constructor
  · intro z mz
    have zone : ∃ k, BaldStage.Zone a k z.1 := by
      rcases List.mem_append.mp mz with m|m
      · obtain ⟨lo,hi⟩ := interval (p := t.offset.val) h.written.stores z m
        change z.1 < t.offset.val + 8 at hi
        exact ⟨0,inText _ lo (by omega)⟩
      · rcases other z m with e|⟨k,_,here⟩
        · exact ⟨0,inText _ (by omega) (by omega)⟩
        · exact ⟨k,here⟩
    obtain ⟨k,here⟩ := zone
    obtain ⟨lo,hi,_⟩ := sites.files k _ here
    exact ⟨lo,hi⟩
  · intro z mz
    rcases other z mz with e|⟨k,ne,here⟩
    · exact .inr e.ge
    by_contra! inside
    exact (sites.files 0 _ (inText _ inside.1 (by omega))).2.2 k ne here

theorem backing (h : Emitted a t site look l S w u) {rest tables headers : Stores}
    {n : Nat} (room : a.finish ≤ n)
    (away : ∀ z ∈ rest, z.1 < t.offset.val ∨ t.offset.val + 8 ≤ z.1)
    (apart : Apart (stages (content t u rest) [] tables headers))
    (bounds : DriverFreshZeros.Bounded n (stages (content t u rest) [] tables headers))
    {ts log b} (exec : DriverAppliedJobs.applyJobs (queue (content t u rest) [] tables headers)
      (zeros n) ts = some (log,b)) :
    published (queue (content t u rest) [] tables headers) (zeros n) = .ok b.data.toList ∧
    published (stages (content t u rest) [] tables headers) (zeros n) = .ok b.data.toList ∧
    Field t.offset.val b := by
  have size : (zeros n).size = n := Array.size_replicate
  have fits : t.offset.val + 8 ≤ n := by
    have := h.location.text.file
    have := h.location.text.size
    omega
  obtain ⟨five,six,read⟩ := survives (p := t.offset.val) (before := []) (later := rest)
    h.written.stores rfl (by rw [size]; exact fits) away apart (by rw [size]; exact bounds) exec
  have full : b.size = n := by
    rw [(DriverAppliedJobs.barrier exec).2.1,visible_eq,DriverExtent.write_size,size]
  have eq : u.val = bytes.val.setSlice! 3 (Apply.little 4 1) := by
    rw [h.written.bytes,h.ends.2.2.2]; rfl
  have len : u.val.length = 8 := h.written.stores.size
  have byte (k : Nat) (lt : k < 8) :
      Relr.Elf.bytes b (t.offset.val+k) = (bytes.val.setSlice! 3 (Apply.little 4 1))[k].val := by
    rw [read k (by omega)]
    simp only [eq]
    rfl
  have bs : Relr.Store.read (Relr.Elf.bytes b) (t.offset.val+3) 4 = [1,0,0,0] := by
    change [Relr.Elf.bytes b (t.offset.val+3),Relr.Elf.bytes b (t.offset.val+4),
      Relr.Elf.bytes b (t.offset.val+5),Relr.Elf.bytes b (t.offset.val+6)] = _
    rw [byte 3 (by decide),byte 4 (by decide),byte 5 (by decide),byte 6 (by decide)]
    rfl
  exact ⟨five,six,by rw [full]; exact fits,bs,by rw [Relr.Elf.number,bs]; rfl⟩

#print axioms placement
#print axioms zones
#print axioms backing
end DriverPlacedCommit
