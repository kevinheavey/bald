import SystemLinkUnwindProofs
import LinkReferenceDynamicPltCfa

/-! Unwinding out of the PLT. GNU ld and Bald describe their PLT to unwinders, for a signal or a debugger
that stops there. This holds for the file of any linker, at any load address and after any first calls. -/
namespace SystemLink.Unwinding
open Relr.Elf LinkReference.Frames
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call)
open Cfa (Words)
open LinkReference.Dynamic.Compare.Unwind (pltRulesFor pltRules pltCodeFor pltExpression pltProgram splitProgram pltRow splitRow)

variable {x : Image} {m : Atoms x} {b : ByteArray}

/-- How entries of the PLT change the stack. -/
inductive PltKind where
  /-- Entries that push a number and jump to the first one, which pushes one more word. With ENDBR64 at the
  start of each entry, the push ends after 9 bytes, and otherwise after 11. -/
  | late (marked : Bool)
  /-- Entries that only jump. -/
  | plain
  deriving DecidableEq, Repr

/-- The instructions of the record. -/
def PltKind.rules : PltKind → Option (List Cfa.Op)
  | .late marked => Cfa.program (pltRulesFor marked)
  | .plain => some []

/-- The unwinder finds a record for this part of the PLT. -/
structure PltAt (s : Sight m b) (kind : PltKind) (code span : Nat) (w : Where) : Prop where
  hit : s.table.size ≠ 0 ∧ Unwind.lookup s.table code = (code,w.at_)
  alone : ∀ row ∈ s.table, row.1 ≤ code ∨ code+span ≤ row.1
  record : s.Still w.at_ (4+w.len) w.p
  size : number b w.p 4 = w.len ∧ 17 ≤ 4+w.len
  back : w.cie+number b (w.p+4) 4 = w.at_+4
  names : s.Leads (w.at_+8) code
  extent : number b (w.p+12) 4 = span ∧ number b (w.p+16) 1 = 0
  program : Cfa.decode (read (bytes b) (w.p+17) (4+w.len-17)) = kind.rules
  whole : kind = .plain ∨ code % 16 = 0 ∧ 16 ≤ span
  header : s.Still w.cie (4+w.clen) w.q
  /-- Version 1 with the augmentation `zR`: code in bytes, data in words, and distances of 32 bits. -/
  start : number b w.q 4 = w.clen ∧ 17 ≤ 4+w.clen ∧ read (bytes b) (w.q+4) 13 = [0,0,0,0,1,0x7a,0x52,0,1,0x78,16,1,0x1b]
  opening : Cfa.decode (read (bytes b) (w.q+17) (4+w.clen-17)) = some [.define 7 8,.save 16 (.slot (-8))]

variable {s : Sight m b} {l : View.Loader} {history : List Call} {kind : PltKind} {code span : Nat} {w : Where}

namespace PltAt

theorem lookup (h : PltAt s kind code span w) {off : Nat} (inside : off < span) :
    Unwind.lookup s.table (code+off) = (code,w.at_) := by
  rw [← h.hit.2]
  exact Unwind.lookup_spec s.sorted h.hit.1 (by rw [h.hit.2]) (by omega) fun row mem => by
    rcases h.alone row mem with h | h
    · exact .inl h
    · exact .inr (by omega)

/-- In memory the record names this code, and its header has the usual start. -/
theorem loadedHead (h : PltAt s kind code span w) :
    let mem := s.mem l history
    Relr.Dynamic.PltX86.rip (l.bias+(w.at_+8)) (peek 4 mem (w.at_+8)) = l.bias+code ∧ w.cie+peek 4 mem (w.at_+4) = w.at_+4 ∧
      read mem (w.cie+4) 13 = [0,0,0,0,1,0x7a,0x52,0,1,0x78,16,1,0x1b] ∧
      loadedOps mem w.cie 17 = some [.define 7 8,.save 16 (.slot (-8))] := by
  have big := h.size.2
  have top := h.start.2.1
  refine ⟨h.names.loaded,?_,?_,?_⟩
  · rw [h.record.word (i := 4) (by omega)]
    exact h.back
  · rw [h.header.part (by omega)]
    exact h.start.2.2
  · have size : peek 4 (s.mem l history) w.cie = w.clen := (h.header.word (i := 0) (by omega)).trans h.start.1
    unfold loadedOps
    rw [size,h.header.part (by omega)]
    exact h.opening

private theorem loaded (h : PltAt s kind code span w) (off : Nat) :
    loadedRule (s.mem l history) w.at_ 17 off = kind.rules.bind fun ops => Cfa.lookup ops span off := by
  have big := h.size.2
  have size : peek 4 (s.mem l history) w.at_ = w.len := (h.record.word (i := 0) (by omega)).trans h.size.1
  unfold loadedRule loadedOps
  rw [size,h.record.part (by omega),h.record.word (i := 12) (by omega),h.extent.1,h.program]

private theorem simple {regs mem : Words} {sp pc offset : Nat} (rsp : regs 7 = some sp)
    (room : 8 ≤ offset) (stack : sp+offset < 2^64) (saved : mem (sp+offset-8) = some pc) :
    ({Cfa.initial with offset := offset} : Cfa.Row).caller regs mem = some (sp+offset,pc) := by
  have cfa : ({Cfa.initial with offset := offset} : Cfa.Row).cfa regs mem = some (sp+offset) := by
    have lo : 0 ≤ (sp : Int)+offset := by omega
    have hi : (sp : Int)+offset < 2^64 := by omega
    have eq : ((sp : Int)+offset).toNat = sp+offset := by omega
    have shift : Cfa.shifted sp offset = some (sp+offset) := by
      simp only [Cfa.shifted,guard,lo,hi,and_self,ite_true,eq]
      rfl
    rw [Cfa.Row.cfa]
    simp only [Cfa.initial,rsp,bind,Option.bind]
    exact shift
  exact Cfa.return_slot (r := {Cfa.initial with offset := offset}) rfl cfa (by omega) saved

/-- In an entry that waits for its first call, the caller is one word up the stack before the push and
two after it. The unwinder reads the address in the entry to tell which. -/
theorem late_caller {marked : Bool} (h : PltAt s (.late marked) code span w) {off : Nat} (entry : 16 ≤ off) (inside : off < span)
    {sp pc : Nat} (regs mem : Words) (rsp : regs 7 = some sp) (ip : regs 16 = some (l.bias+code+off)) (stack : sp+16 < 2^64)
    (small : l.bias+code+off < 2^64) (pages : l.bias%16 = 0) :
    let cut := if marked then 9 else 11
    mem (sp + if off%16 ≥ cut then 8 else 0) = some pc →
    Unwind.lookup s.table (code+off) = (code,w.at_) ∧
      (loadedRule (s.mem l history) w.at_ 17 off).bind (·.caller regs mem) = some (sp + if off%16 ≥ cut then 16 else 8,pc) := by
  intro cut saved
  refine ⟨h.lookup inside,?_⟩
  have aligned : code%16 = 0 := (h.whole.resolve_left (by simp)).1
  have row : loadedRule (s.mem l history) w.at_ 17 off = some {Cfa.initial with offset := 24, frame := some (pltCodeFor cut)} := by
    rw [h.loaded]
    cases marked
    · exact pltRow entry inside
    · exact splitRow entry inside
  have cfa := pltExpression cut (by unfold cut; split <;> decide) ⟨regs,mem,none⟩ rfl rsp ip stack small
  rw [show (l.bias+code+off)%16 = off%16 by omega] at cfa
  rw [row,Option.bind_some]
  apply Cfa.return_slot (r := {Cfa.initial with offset := 24, frame := some (pltCodeFor cut)}) rfl cfa
  · split <;> omega
  · rw [show sp + (if off%16 ≥ cut then 16 else 8) - 8 = sp + (if off%16 ≥ cut then 8 else 0) by split <;> omega]
    exact saved

/-- In the first entry the number is already on the stack, and after six bytes the second word is too. -/
theorem first_caller {marked : Bool} (h : PltAt s (.late marked) code span w) {off sp pc : Nat} (inside : off < 16)
    (regs mem : Words) (rsp : regs 7 = some sp) (stack : sp+24 < 2^64) (saved : mem (sp + if 6 ≤ off then 16 else 8) = some pc) :
    Unwind.lookup s.table (code+off) = (code,w.at_) ∧
      (loadedRule (s.mem l history) w.at_ 17 off).bind (·.caller regs mem) = some (sp + if 6 ≤ off then 24 else 16,pc) := by
  have room : 16 ≤ span := (h.whole.resolve_left (by simp)).2
  refine ⟨h.lookup (by omega),?_⟩
  have row : loadedRule (s.mem l history) w.at_ 17 off = some {Cfa.initial with offset := if 6 ≤ off then 24 else 16} := by
    rw [h.loaded]
    have lt : off < span := by omega
    cases marked
    · show (Cfa.program pltRules).bind _ = _
      rw [pltProgram]
      by_cases c : 6 ≤ off <;>
        simp [Cfa.initial,Cfa.lookup,guard,Cfa.interpret,Cfa.step,Cfa.State.find,Cfa.State.rows,Nat.not_le.mpr inside,room,lt,c]
    · exact LinkReference.Dynamic.Compare.Unwind.headerRow inside room
  rw [row,Option.bind_some]
  by_cases c : 6 ≤ off
  · simp only [c,ite_true] at saved ⊢
    exact simple (offset := 24) rsp (by decide) stack (by rwa [show sp+24-8 = sp+16 by omega])
  · simp only [c,ite_false] at saved ⊢
    exact simple (offset := 16) rsp (by decide) (by omega) (by rwa [show sp+16-8 = sp+8 by omega])

/-- An entry that only jumps leaves the stack as it was. -/
theorem plain_caller (h : PltAt s .plain code span w) {off sp pc : Nat} (inside : off < span)
    (regs mem : Words) (rsp : regs 7 = some sp) (stack : sp+8 < 2^64) (saved : mem sp = some pc) :
    Unwind.lookup s.table (code+off) = (code,w.at_) ∧
      (loadedRule (s.mem l history) w.at_ 17 off).bind (·.caller regs mem) = some (sp+8,pc) := by
  refine ⟨h.lookup inside,?_⟩
  have row : loadedRule (s.mem l history) w.at_ 17 off = some Cfa.initial := by
    rw [h.loaded]
    simp [PltKind.rules,Cfa.lookup,guard,Cfa.interpret,Cfa.State.find,Cfa.State.rows,Cfa.initial,inside]
  rw [row,Option.bind_some]
  exact simple (offset := 8) rsp (by decide) stack (by simpa using saved)

end PltAt

/-! ## The check -/

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) := CoreLink.need p what

/-- Check the record of this row of the table. -/
def pltAt (s : Sight m b) (row : Unwind.Row) : Result (Σ' k n w, PltAt s k row.1 n w) := do
  let some p := s.view.offset b row.2 17 | throw "missing PLT frame"
  let cie := row.2+4-number b (p+4) 4
  let some q := s.view.offset b cie 17 | throw "missing PLT frame header"
  let w : Where := ⟨row.2,cie,number b p 4,number b q 4,p,q⟩
  let n := number b (p+12) 4
  let ops := Cfa.decode (read (bytes b) (p+17) (4+w.len-17))
  let kind := if ops == some [] then PltKind.plain else .late (ops == Cfa.program (pltRulesFor true))
  let hit ← need _ "missing PLT frame"
  let alone ← need (Compare.alone s.table row.1 n = true) "another frame starts in the PLT"
  let record ← need _ "the PLT frame can change"
  let size ← need _ "different PLT frame size"
  let back ← need _ "different PLT frame header pointer"
  let names ← need _ "the PLT frame names other code"
  let extent ← need _ "unsupported PLT frame"
  let program ← need _ "different rules for the PLT"
  let whole ← need _ "unaligned PLT"
  let header ← need _ "the PLT frame header can change"
  let start ← need _ "different PLT frame header"
  let opening ← need _ "different start of the PLT frame"
  return ⟨kind,n,w,hit.down,Compare.alone_spec s.sorted (by rw [hit.down.2]) alone.down,record.down,size.down,back.down,names.down,extent.down,
    program.down,whole.down,header.down,start.down,opening.down⟩

/-- Every record for code of the linker's own describes a PLT. -/
def pltFrames (s : Sight m b) : Result (List (Σ' row k n w, PltAt s k row n w)) :=
  (s.table.toList.filter fun r => Generated s r.1).mapM fun r => do
    let ⟨k,n,w,h⟩ ← pltAt s r
    return ⟨r.1,k,n,w,h⟩

end SystemLink.Unwinding
