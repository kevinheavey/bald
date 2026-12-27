import DriverProductionPublishField
import DriverProductionApplyTables

/-! The translated row and the scheduler consume a single whole-section
copy. File position and virtual place come from different fields of Job. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open bald_output_apply_x86_64_section.bald_output_apply_x86_64
open DriverFieldTransfer DriverProductionPublish FieldsWritten SystemLink SystemLink.Meaning
open LinkRoutes DriverJobJoin DriverSharedDispatch

namespace DriverAppliedWord

variable {σ L : Type} [Foreign σ] [ForeignCalls σ] {S : Section (σ := σ)}
    {r : bald_elf_abi.Rela} {look : Lookups L} {l : L} {n : Std.U32} {w : Std.U64}
    {src u : Slice Std.U8}

def displacement (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (w : Std.U64) : Int :=
  delta w.val r.r_addend.val (S.job.addr.val + r.r_offset.val)

/-- The publication interface at this job's actual file offset. -/
def Published (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (n : Std.U32) (w : Std.U64)
    (src u : Slice Std.U8) : Prop :=
  let p := S.job.output.start.val
  let k := r.r_offset.val
  let b := S.job.addr.val
  ∀ (c : Case) (old : ByteArray) (one : Content) (before rest unwind tail front : Stores)
    (ts : List (Option Nat)) (log : List Event),
    one.inputs = before ++ contribution p src (fieldPiece k u) ++ rest →
    p + src.val.length ≤ old.size →
    (∀ z ∈ rest, z.1 < p ∨ p + src.val.length ≤ z.1) →
    Apart (stages one unwind tail front) →
    DriverFreshZeros.Bounded old.size (stages one unwind tail front) →
    DriverAppliedJobs.applyJobs (queue one unwind tail front) old ts = some (log,c.bytes) →
    c.near b src.val.length = some p →
    Stored c b u.val ∧
    c.number (b+k) 4 = some (CoreLink.Patch.word 4 (displacement S r w)) ∧
    ∀ (file : Nat) (part : Contribution),
      let rel : Reloc := {offset := k, code := 2, symbol := n.val, addend := r.r_addend.val}
      FieldMeans.Reaches c file part rel w.val → c.file.still (b+k) 4 = true →
      c.field b file part rel pc = some (k,4)

/-- The GNU allocated path starts with discarded false. INSPECT comes
from the same layout used by the constructor. -/
structure Written (look : Lookups L) (l : L) (S : Section (σ := σ)) (r : bald_elf_abi.Rela)
    (n : Std.U32) (w : Std.U64) (src u : Slice Std.U8) : Prop where
  settled : Apply.Settled S
  plain : Apply.Plainly look l S n w
  whole : S.base = 0#usize
  decoded : r.rtype = ok 2#u32 ∧ r.sym = ok n
  reach : -2^31 ≤ displacement S r w ∧ displacement S r w < 2^31
  direct : row.Section.direct S src r = ok (false,src)
  rowRun : row.Section.row false false S.layout.report_errors.isSome look S l false src r =
    ok (.Ok false,l,false,u)
  fits : row.fits src (localOff r S.base) 4#usize = ok true
  field : bald_output_apply_util.field_fits src (localOff r S.base) 2#u32 = ok true
  applied : apply S.layout.report_errors.isSome src
    (Apply.input S r 2#u32 n (localOff r S.base) (UScalar.hcast .I64 w) r.r_addend) = ok (.Ok false,u)
  bytes : u.val = src.val.setSlice! r.r_offset.val
    (Apply.little 4 (CoreLink.Patch.word 4 (displacement S r w)))
  stores : Apply.Stores src (fieldPiece r.r_offset.val u) u
  readback : Published S r n w src u

theorem write (settled : Apply.Settled S) (plain : Apply.Plainly look l S n w)
    (whole : S.base = 0#usize) (decoded : r.rtype = ok 2#u32 ∧ r.sym = ok n)
    (room : r.r_offset.val + 4 ≤ src.val.length) (alloc : src.val.length ≤ Std.Usize.max / 2)
    (reach : -2^31 ≤ displacement S r w ∧ displacement S r w < 2^31) :
    ∃ u, Written look l S r n w src u := by
  have z : S.base.val = 0 := by rw [whole]; rfl
  have lo : S.base.val ≤ r.r_offset.val := by omega
  have hi : S.base.val + src.val.length < UScalar.size .Usize := by
    have lt := src.property
    rw [z, Nat.zero_add,UScalar.size_def]
    scalar_tac
  have inside : r.r_offset.val + 4 ≤ S.base.val + src.val.length := by omega
  have localEq : (localOff r S.base).val = r.r_offset.val := by
    rw [offset r _ lo (by omega),z,Nat.sub_zero]
  let I := S.layout.report_errors.isSome
  obtain ⟨v,slow,run,fits,field,applied,_,_⟩ :=
    transfer false false I false src settled plain decoded.1 decoded.2 lo hi inside alloc reach
  obtain ⟨u,run',patch,writes,pub⟩ :=
    pc32 false false I false src settled plain decoded.1 decoded.2 lo hi inside alloc reach
  have eq : v = u := by simpa only [ok.injEq,Prod.mk.injEq,true_and] using run.symm.trans run'
  subst v
  rw [localEq] at patch writes pub
  rw [z,Nat.add_zero] at pub
  exact ⟨u,settled,plain,whole,decoded,reach,slow,run,fits,field,applied,patch,writes,
    fun c => pub c S.job.output.start.val⟩

/-- No scheduler existence premise is needed for a standalone job. -/
theorem Written.possible (h : Written look l S r n w src u)
    (initial : ByteArray) (fits : S.job.output.start.val + src.val.length ≤ initial.size) :
    let p := S.job.output.start.val
    let one : Content := ⟨contribution p src (fieldPiece r.r_offset.val u),[]⟩
    ∃ ts log file, DriverAppliedJobs.applyJobs (queue one [] [] []) initial ts =
      some (log,file) ∧ history 1 log = [none] ∧
      published (stages one [] [] []) initial = .ok file.data.toList ∧
      ∀ i (hi : i < u.val.length), Relr.Elf.bytes file (p+i) = u.val[i].val :=
  DriverProductionPublish.possible h.stores fits

#print axioms write
#print axioms Written.possible

end DriverAppliedWord
