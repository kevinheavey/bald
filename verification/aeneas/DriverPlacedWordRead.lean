import DriverPlacedWordImage

/-! File recovery at the location calculated from the real host.
The following byte belongs to the provider, outside this copy. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverAppliedWord DriverProductionApplyTables DriverProductionPublish
open LinkRoutes DriverJobJoin DriverSharedDispatch FieldsWritten SystemLink SystemLink.Meaning
namespace DriverPlacedWord

def bytes : Slice Std.U8 :=
  .from [72#u8,141#u8,5#u8,0#u8,0#u8,0#u8,0#u8,195#u8] (by simp; scalar_tac)

def row : bald_elf_abi.Rela := ⟨3#u64,0x200000002#u64,(-4)#i64⟩

def rel : Reloc := {offset := 3, code := 2, symbol := 2, addend := -4}

variable {β σ L : Type} [bald_output_content_validate.Foreign β] [Foreign σ] [ForeignCalls σ]
    {a : BaldStage.Addresses} {t : Host} {site : CopySite β}
    {S : Section (σ := σ)} {w : Std.U64} {u : Slice Std.U8} {look : Lookups L} {l : L}

structure Emitted (a : BaldStage.Addresses) (t : Host) (site : CopySite β)
    (look : Lookups L) (l : L) (S : Section (σ := σ)) (w : Std.U64) (u : Slice Std.U8) : Prop where
  location : Located a t site
  same : S.job = Copy.job site.job
  target : w.val = t.addr.val + 8
  written : Written look l S row 2#u32 w bytes u

theorem Emitted.ends (h : Emitted a t site look l S w u) :
    S.job.addr = t.addr ∧ S.job.output.start.val = t.offset.val ∧
    S.job.output.start.val + bytes.val.length ≤ a.finish ∧
    displacement S row w = 1 := by
  have base : S.job.addr = t.addr := by rw [h.same]; exact h.location.jobAddr
  have file : S.job.output.start.val = t.offset.val := by rw [h.same]; exact h.location.jobFile
  refine ⟨base,file,?_,?_⟩
  · have size := h.location.text.size
    have inside := h.location.text.file
    change S.job.output.start.val + 8 ≤ _
    omega
  · rw [displacement,DriverFieldTransfer.delta,h.target,base]
    change (↑(t.addr.val+8) : Int) + (-4) - ↑(t.addr.val+3) = 1
    omega

def input (t : Host) (u : Slice Std.U8) :=
  contribution t.offset.val bytes (fieldPiece 3 u)

/-- No assumption on c.near, the contents of the field, or the
reference's chosen section offsets. -/
theorem Emitted.read (h : Emitted a t site look l S w u)
    {c : Case} (visible : Visible a c) {initial : ByteArray} (fits : a.finish ≤ initial.size)
    {one : Content} {before rest unwind tail front : Stores}
    {ts : List (Option Nat)} {log : List Event}
    (trace : one.inputs = before ++ input t u ++ rest)
    (away : ∀ z ∈ rest, z.1 < t.offset.val ∨ t.offset.val + 8 ≤ z.1)
    (apart : Apart (stages one unwind tail front))
    (bounds : DriverFreshZeros.Bounded initial.size (stages one unwind tail front))
    (run : DriverAppliedJobs.applyJobs (queue one unwind tail front) initial ts = some (log,c.bytes)) :
    Stored c t.addr.val u.val ∧ c.number (t.addr.val+3) 4 = some 1 ∧
    ∀ (part : Contribution), FieldMeans.Reaches c 0 part rel (t.addr.val+8) →
      c.file.still (t.addr.val+3) 4 = true →
      c.field t.addr.val 0 part rel DriverFieldTransfer.pc = some (3,4) := by
  obtain ⟨base,file,room,dist⟩ := h.ends
  have pub := h.written.readback c initial one before rest unwind tail front ts log
    (by rw [file]; exact trace) (room.trans fits) (by rw [file]; exact away)
    apart bounds run (by rw [base,file]; exact h.location.text.near visible)
  rw [base,dist] at pub
  refine ⟨pub.1,pub.2.1,?_⟩
  intro part reaches still
  rw [← h.target] at reaches
  exact pub.2.2 0 part reaches still

/-- A live scheduler execution with the assigned file start and
the four little-endian bytes. No completion premise is required. -/
theorem Emitted.schedule (h : Emitted a t site look l S w u)
    (initial : ByteArray) (fits : a.finish ≤ initial.size) :
    let one : Content := ⟨input t u,[]⟩
    ∃ ts log out, DriverAppliedJobs.applyJobs (queue one [] [] []) initial ts = some (log,out) ∧
      published (stages one [] [] []) initial = .ok out.data.toList ∧
      [3,4,5,6].map (fun k => Relr.Elf.bytes out (t.offset.val+k)) = [1,0,0,0] := by
  obtain ⟨_,file,room,dist⟩ := h.ends
  obtain ⟨ts,log,out,run,_,done,read⟩ := h.written.possible initial (room.trans fits)
  rw [file] at run done read
  refine ⟨ts,log,out,run,done,?_⟩
  have size : u.val.length = 8 := h.written.stores.size
  have byte (i : Nat) (lt : i < 8) :
      Relr.Elf.bytes out (t.offset.val+i) =
        (bytes.val.setSlice! 3 (Apply.little 4 1))[i].val := by
    rw [read i (by omega)]
    have eq : u.val = bytes.val.setSlice! 3 (Apply.little 4 1) := by
      rw [h.written.bytes,dist]; rfl
    simp only [eq]
    rfl
  simp only [List.map_cons,List.map_nil]
  rw [byte 3 (by decide),byte 4 (by decide),byte 5 (by decide),byte 6 (by decide)]
  rfl

#print axioms Emitted.ends
#print axioms Emitted.read
#print axioms Emitted.schedule
end DriverPlacedWord
