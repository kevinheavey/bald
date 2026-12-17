import RelrRewrite
import RelrStoreCore

/-! Apply the shared byte-store model between calls. The caller protects
the ELF header and program header array. Dynamic rows, implicit addends
and the table itself may all change. -/
open Aeneas Aeneas.Std
namespace Relr.Extracted.Replay
open Edit Reader

abbrev Bytes := Slice Std.U8

def protectedByte (f : ReaderSpec.File) (p : Nat) : Prop :=
  p < 64 ∨ (ReaderSpec.field f 32 8 ≤ p ∧
    p < ReaderSpec.field f 32 8 + ReaderSpec.field f 56 2 * 56)

def writes (q : Queue) : List Store.Write := q.map fun (p, bs) => ⟨p, bs⟩

def Allowed (s : Bytes) (q : Queue) : Prop :=
  ∀ w ∈ writes q, w.offset + w.bytes.length ≤ s.val.length ∧
    ∀ p, protectedByte (file s) p → p < w.offset ∨ w.offset + w.bytes.length ≤ p

def save (s : Bytes) (q : Queue) : Bytes :=
  let f := Store.queue (file s) (writes q)
  Slice.from (List.ofFn fun i : Fin s.val.length => scalar (ty := .U8) (f i.val))
    (by simp)

@[simp] theorem savedLength (s : Bytes) (q : Queue) : (save s q).val.length = s.val.length := by
  simp [save]

private theorem unchanged (f : Store.File) (p : Nat) (ws : List Store.Write)
    (away : ∀ w ∈ ws, p < w.offset ∨ w.offset + w.bytes.length ≤ p) :
    Store.queue f ws p = f p := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp away
    rw [show Store.queue f (w :: ws) = Store.queue (Store.applyWrite f w) ws by rfl, ih _ rest]
    unfold Store.applyWrite
    split
    · rw [List.getElem?_eq_none (by omega)]
      rfl
    · rfl

theorem savedByte (s : Bytes) (q : Queue) (h : Allowed s q) (p : Nat)
    (hp : protectedByte (file s) p) (lt : p < s.val.length) :
    (save s q).val[p]'(by simpa) = s.val[p] := by
  have eq := unchanged (file s) p (writes q) fun w hw => (h w hw).2 p hp
  simp only [save, Slice.from_val, List.getElem_ofFn, eq]
  simp [Reader.file, lt, asScalar]

open ReaderSpec in
theorem preserved (s : Bytes) (q : Queue) (ok : Safe s.val.length (file s)) (h : Allowed s q) :
    Safe (save s q).val.length (file (save s q)) := by
  have array := ok.array
  have header := ok.header
  have equal (p : Nat) (hp : protectedByte (file s) p) :
      file (save s q) p = file s p := by
    have lt : p < s.val.length := by unfold protectedByte at hp; omega
    simp [Reader.file, lt, savedByte s q h p hp lt]
  have fields (p n : Nat) (fit : ∀ i < n, protectedByte (file s) (p + i)) :
      ReaderSpec.field (file (save s q)) p n = ReaderSpec.field (file s) p n := by
    unfold ReaderSpec.field ReaderSpec.read
    congr 1
    exact List.map_congr_left fun i hi => equal _ (fit _ (List.mem_range.mp hi))
  have off := fields 32 8 (by intros; left; omega)
  have num := fields 56 2 (by intros; left; omega)
  have same : headers (file (save s q)) = headers (file s) := by
    unfold headers
    rw [off, num]
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp hi
    unfold ReaderSpec.segment
    simp only [Mapping.Segment.mk.injEq]
    refine ⟨fields _ _ ?_, fields _ _ ?_, fields _ _ ?_, fields _ _ ?_, fields _ _ ?_⟩
    all_goals intros; right; constructor <;> omega
  rw [savedLength]
  exact ⟨ok.small, header, by rw [off, num]; exact array,
    by rw [same]; exact ok.loads, by rw [same]; exact ok.dynamic⟩

end Relr.Extracted.Replay
