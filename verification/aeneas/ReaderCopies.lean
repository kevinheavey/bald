import FrameRecord
import EhFrameRecords

/-! The reader of `.eh_frame` is translated twice: with section GC and by itself. Both do the same. -/
open Aeneas Aeneas.Std Result
namespace ReaderCopies
set_option linter.unusedSimpArgs false

abbrev Here := bald_gc_mark.bald_eh_frame_read.Records
abbrev There := bald_eh_frame_read.Records

def to_ (r : Here) : There := ⟨r.bytes,r.offset,r.failed,r.big⟩
def back (r : There) : Here := ⟨r.bytes,r.offset,r.failed,r.big⟩
def format : bald_eh_frame_read.Format → bald_gc_mark.bald_eh_frame_read.Format
  | .Dwarf32 => .Dwarf32
  | .Dwarf64 => .Dwarf64
def kind : bald_eh_frame_read.ErrorKind → bald_gc_mark.bald_eh_frame_read.ErrorKind
  | .TruncatedLength => .TruncatedLength
  | .TruncatedExtendedLength => .TruncatedExtendedLength
  | .ReservedInitialLength v => .ReservedInitialLength v
  | .RecordTooShort v z => .RecordTooShort v z
  | .RecordOverrun v => .RecordOverrun v
def item : core.result.Result bald_eh_frame_read.Entry bald_eh_frame_read.Error → core.result.Result bald_gc_mark.bald_eh_frame_read.Entry bald_gc_mark.bald_eh_frame_read.Error
  | .Ok (.Terminator o) => .Ok (.Terminator o)
  | .Ok (.Record r) => .Ok (.Record ⟨r.offset,r.bytes,r.id,format r.format,r.id_offset⟩)
  | .Err e => .Err ⟨e.offset,kind e.kind⟩

theorem word32 (r : Here) (at_) : bald_gc_mark.bald_eh_frame_read.Records.u32 r at_ = bald_eh_frame_read.Records.u32 (to_ r) at_ := by
  rfl
theorem word64 (r : Here) (at_) : bald_gc_mark.bald_eh_frame_read.Records.u64 r at_ = bald_eh_frame_read.Records.u64 (to_ r) at_ := by
  rfl

/-- The answer of the other copy. -/
def answer (x : Option (core.result.Result bald_eh_frame_read.Entry bald_eh_frame_read.Error) × There) :
    Result (Option (core.result.Result bald_gc_mark.bald_eh_frame_read.Entry bald_gc_mark.bald_eh_frame_read.Error) × Here) := ok (x.1.map item,back x.2)

private theorem step {α β γ : Type} {m : Result α} {f : α → Result γ} {g : α → Result β} {k : β → Result γ} (h : ∀ x, f x = (g x >>= k)) :
    (m >>= f) = ((m >>= g) >>= k) := by
  rw [bind_assoc]; exact congrArg (m >>= ·) (funext h)

private theorem both {α β γ δ : Type} {m : Result α} {f : α → Result β} {g : α → Result γ}
    {k : β → Result δ} {l : γ → Result δ} (h : ∀ x, (f x >>= k) = (g x >>= l)) :
    ((m >>= f) >>= k) = ((m >>= g) >>= l) := by
  rw [bind_assoc,bind_assoc]
  exact congrArg (m >>= ·) (funext h)

private def record (r : bald_eh_frame_read.Record) : bald_gc_mark.bald_eh_frame_read.Record :=
  ⟨r.offset,r.bytes,r.id,format r.format,r.id_offset⟩

/-- On the direct path the readers agree both on whether the header
was ordinary and on the complete record when it was. -/
private theorem ordinary_same (r : Here) :
    bald_gc_mark.bald_eh_frame_read.Records.ordinary r =
      (bald_eh_frame_read.Records.ordinary (to_ r) >>= fun o => ok (o.map record)) := by
  unfold bald_gc_mark.bald_eh_frame_read.Records.ordinary bald_eh_frame_read.Records.ordinary
  obtain ⟨bytes,offset,failed,big⟩ := r
  dsimp only [to_]
  repeat' first
    | refine step fun x => ?_
    | (split <;> (try simp only [*,ite_true,ite_false,Bool.false_eq_true]))
  all_goals simp [record,format,core.option.FromResidual.from_residual]
  all_goals split <;> first | simp [bind_ok] | contradiction

private theorem general_same (r : Here) : bald_gc_mark.bald_eh_frame_read.Records.general r =
    (bald_eh_frame_read.Records.general (to_ r) >>= answer) := by
  unfold bald_gc_mark.bald_eh_frame_read.Records.general
    bald_eh_frame_read.Records.general
  obtain ⟨bytes,offset,failed,big⟩ := r
  dsimp only [to_]
  simp only [bald_gc_mark.bald_eh_frame_read.Records.fail,bald_eh_frame_read.Records.fail,bind_ok]
  repeat' first
    | (refine step fun (x : Bool × core.slice.iter.Iter Std.U8) => ?_; obtain ⟨b,_⟩ := x; cases b)
    | refine step fun x => ?_
    | (split <;> (try simp only [*,ite_true,ite_false,Bool.false_eq_true]))
  all_goals simp [answer,item,kind,back,format]

theorem next_same (r : Here) : bald_gc_mark.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next r =
    (bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (to_ r) >>= answer) := by
  unfold bald_gc_mark.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next
    bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next
  rw [ordinary_same]
  simp only [show (to_ r).failed = r.failed from rfl, show (to_ r).offset = r.offset from rfl,
    show (to_ r).bytes = r.bytes from rfl]
  split
  · simp [answer,back,to_]
  split
  · simp [answer,back,to_]
  refine both fun o => ?_
  cases o with
  | none => simpa only [Option.map,bind_tc_ok,bind_ok] using general_same r
  | some rec_ =>
    simp only [Option.map,bind_tc_ok,bind_ok]
    refine step fun x => ?_
    simp [answer,back,to_,item,record]

#print axioms next_same
end ReaderCopies
