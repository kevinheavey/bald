import DriverPcPatchSerial
import DriverCommittedFieldRead

/-! The two premises of DriverCommittedField.committed that concern the
selected PC32 share. Keep the actual serial emission and the expanded
copy/edit trace distinct, including when reasoning about schedules. -/
namespace DriverPcPatch
open LinkRoutes DriverJobJoin DriverProductionPublish DriverSharedDispatch DriverCommittedField
open DriverProductionDeferred (Part)
open DriverFieldTransfer.Controls Aeneas.Std Aeneas.Std.Result bald_output_apply_x86_64_section

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The fixed row premise in DriverCommittedField.committed. -/
abbrev Canonical (u : Slice U8) : Prop :=
  row.Section.row false false false lookup sec () false src record = ok (.Ok false,(),false,u)

variable {α L : Type} [Foreign α] [ForeignCalls α] {q : Part α L}
  {r : bald_elf_abi.Rela} {n : U32} {w : U64} {p : Nat}

/-- Only the input bytes, RELA geometry and relative placement are fixed.
There is no fixed output file offset, virtual address or symbol index. -/
structure Caller (q : Part α L) (r : bald_elf_abi.Rela) (n : U32) (w : U64) (p : Nat) : Prop
    extends Site q r n w where
  source : q.src = src
  copied : q.dst = q.src
  whole : q.base = 0#usize
  placedAt : q.job.output.start.val = p
  atThree : r.r_offset.val = 3
  addend : r.r_addend.val = -4
  target : w.val = q.job.addr.val + 8

/-- Supply ran and the local part of trace to committed. The row in its
signature uses a fixed lookup. Identify its result by the complete slice
equation, after running the production section with its own cache. -/
theorem premises (h : Caller q r n w p) :
    ∃ u ws, q.execute = ok (.Ok false,q.state,u) ∧ observe q = ok (some ws) ∧
      Canonical u ∧
      ws = contribution p src (fieldPiece 3 u) ∧
      ∀ b : ByteArray, p+8 ≤ b.size →
        write b (DriverSerialCaller.emit q (LinkBytes.bytes u.val)) = write b ws := by
  obtain ⟨S,u,_,job,base,run,exec,observed⟩ := runShare h.toSite
  have zero : q.base.val = 0 := by rw [h.whole]; rfl
  have diff : DriverFieldTransfer.delta w.val r.r_addend.val (q.job.addr.val + r.r_offset.val) = 1 := by
    rw [DriverFieldTransfer.delta,h.addend,h.target,h.atThree]
    omega
  have idx : (DriverFieldTransfer.localOff r q.base).val = 3 := by
    have := h.hi
    have := h.room
    rw [DriverFieldTransfer.offset _ _ h.lo (by omega),h.atThree,zero]
  have result : u.val = resultBytes := by
    rw [run.bytes,job,base,idx,h.copied,h.source,diff]
    rfl
  have atFile : position q = p := by rw [position,h.placedAt,zero,Nat.add_zero]
  rw [atFile,h.copied,h.source,idx] at observed
  obtain ⟨v,ran,bytes,_⟩ := (DriverFieldTransfer.Controls.live false false).2
  have same : v = u := (Slice.eq_iff _ _).mpr (bytes.trans result.symm)
  subst v
  refine ⟨u,_,exec,observed,ran,rfl,?_⟩
  intro b room
  have writes := run.writes
  rw [base,idx,h.copied,h.source] at writes
  unfold DriverSerialCaller.emit
  rw [h.placedAt,zero,Nat.add_zero]
  exact sameWrite writes room

variable {one : Content} {before later frames tables headers : Stores} {plan : DriverWriters.Plan}

/-- The caller only enumerates the selected job. A successful loop,
a row equation and the bytes in the contribution are all conclusions. -/
theorem trace (h : Caller q r n w p)
    (enumerated : ∀ ws, observe q = ok (some ws) → one.inputs = before ++ ws ++ later) :
    ∃ u, q.execute = ok (.Ok false,q.state,u) ∧
      Canonical u ∧
      one.inputs = before ++ contribution p src (fieldPiece 3 u) ++ later := by
  obtain ⟨u,ws,exec,observed,ran,rfl,_⟩ := premises h
  exact ⟨u,exec,ran,enumerated _ observed⟩

theorem publishedField (h : Caller q r n w p)
    (enumerated : ∀ ws, observe q = ok (some ws) → one.inputs = before ++ ws ++ later)
    (facts : plan.Facts (DriverWriters.groups one [] frames tables headers))
    (fits : p+8 ≤ plan.size) (away : ∀ z ∈ later, z.1 < p ∨ p+8 ≤ z.1)
    {ts es b} (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers)
      (zeros plan.size) ts = some (es,b)) :
    published (queue one frames tables headers) (zeros plan.size) = .ok b.data.toList ∧
    published (stages one frames tables headers) (zeros plan.size) = .ok b.data.toList ∧
    Field p b := by
  obtain ⟨_,_,ran,stores⟩ := trace h enumerated
  have size : (zeros plan.size).size = plan.size := Array.size_replicate
  obtain ⟨apart,bounds⟩ := permissions facts size
  rw [size] at bounds
  exact readback ran stores fits away apart bounds exec

/-- Read the same field directly from the serial caller's shorter store
list. The schedule here is for that list, with no expansion of ticks. -/
theorem serialField (h : Caller q r n w p)
    (enumerated : ∀ u, q.execute = ok (.Ok false,q.state,u) →
      one.inputs = before ++ DriverSerialCaller.emit q (LinkBytes.bytes u.val) ++ later)
    (facts : plan.Facts (DriverWriters.groups one [] frames tables headers))
    (fits : p+8 ≤ plan.size) (away : ∀ z ∈ later, z.1 < p ∨ p+8 ≤ z.1)
    {ts es b} (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers)
      (zeros plan.size) ts = some (es,b)) :
    published (queue one frames tables headers) (zeros plan.size) = .ok b.data.toList ∧
    published (stages one frames tables headers) (zeros plan.size) = .ok b.data.toList ∧
    Field p b := by
  obtain ⟨u,_,ran,_,canonical,_⟩ := premises h
  have result := (rowStores canonical).2
  have stores : one.inputs = before ++ contribution p u [] ++ later := by
    have start : q.job.output.start.val + q.base.val = p := by
      rw [h.placedAt,h.whole]; rfl
    simpa only [DriverSerialCaller.emit,start,contribution,edits,DriverWriters.stores,
      List.map_nil,List.flatMap_nil,shift,List.append_nil] using enumerated u ran
  have size : (zeros plan.size).size = plan.size := Array.size_replicate
  have len : u.val.length = 8 := by rw [result]; rfl
  obtain ⟨apart,bounds⟩ := permissions facts size
  obtain ⟨five,six,read⟩ := survives (Apply.Stores.none u) stores
    (by rwa [size,len]) (by rwa [len]) apart bounds exec
  have full : b.size = plan.size := by
    rw [(DriverAppliedJobs.barrier exec).2.1,visible_eq,DriverExtent.write_size,size]
  rw [result] at read
  have bytes : Relr.Store.read (Relr.Elf.bytes b) (p+3) 4 = [1,0,0,0] := by
    change [Relr.Elf.bytes b (p+3),Relr.Elf.bytes b (p+4),
      Relr.Elf.bytes b (p+5),Relr.Elf.bytes b (p+6)] = _
    rw [read 3 (by decide),read 4 (by decide),read 5 (by decide),read 6 (by decide)]
    rfl
  exact ⟨five,six,by rwa [full],bytes,by rw [Relr.Elf.number,bytes]; rfl⟩

#print axioms premises
#print axioms trace
#print axioms publishedField
#print axioms serialField
end DriverPcPatch
