import LinkReferenceDynamicRuntimeRangeProofs
import LinkReferenceDynamicRuntimeUnwind

/-! A covered call reaches the selected symbolic relocation in each
loaded program. A direct local field reaches the corresponding code
offset even after moving the input function. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Runtime (Call Record)
open Relr.Dynamic.PltX86 (rip)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {vs : List Visit}
  {v : Visit} {m : Correspondence} {r : CallSite}

def Reaches (t : Schedule s) (history : List Call) (bias : Nat) (p : Position) (r : CallSite) :=
  ∃ i slot, Symbol x s.obj r.sym i ∧
    follow (t.mem history) bias (p.pc r.offset) r.indirect = bias+slot ∧
    (Record.mk slot 7 i 0 true ∈ s.rows ∨ Record.mk slot 6 i 0 false ∈ s.rows)

theorem follows {ref : Bool} (edges : Edges s ref vs) (member : v ∈ vs) (call : r ∈ calls x)
    (hit : covers v.caller.label r.offset 4 = true)
    (t : Schedule s) (history : List Call) (bias : Nat) : Reaches t history bias v.caller r := by
  obtain ⟨sym,path⟩ := (edges v member).1 r call hit
  exact ⟨_,_,sym,branch t history bias path⟩

theorem sameRequest (p : Program x b) (live : m ∈ p.ranges.hits) (call : r ∈ calls x)
    (hit : covers m.first.caller.label r.offset 4 = true) (l : Schedule p.left)
    (z : Schedule p.right) (lc rc : List Call) (lb rb : Nat) :
    Reaches l lc lb m.first.caller r ∧ Reaches z rc rb m.second.caller r := by
  refine ⟨follows p.first (List.mem_map_of_mem live) call hit l lc lb,
    follows p.second (List.mem_map_of_mem live) call ?_ z rc rb⟩
  rw [← (p.ranges.equal m live).1]
  exact hit

theorem localField {ref : Bool} (edges : Edges s ref vs) (member : v ∈ vs)
    (caller : Caller s ref v.caller) {a : Direct} (field : a ∈ codeFields x)
    (hit : covers v.caller.label a.offset 4 = true)
    (t : Schedule s) (history : List Call) (bias : Nat) :
    let q := v.caller.pc a.offset
    let k := ((a.value : Int)+a.addend+4).toNat
    ∃ w, Destination s ref vs k w ∧ covers w.label k 1 = true ∧
      rip (bias+(q+4)) (peek 4 (t.mem history) q) = bias+w.pc k := by
  obtain ⟨_,w,_,hw,inside,target⟩ := (edges v member).2.1 a field hit
  have stable := caller.1.2.2.2.1.2.2.2.2
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact ⟨w,hw,inside,relative t history bias stable
    (by unfold Position.pc; omega) (by unfold Position.pc; omega) target⟩

/-- In particular, CMPQ imm8 addresses the guard relative to the
end of the immediate, one byte after the four-byte displacement. -/
theorem guardWord {ref : Bool} (edges : Edges s ref vs) (member : v ∈ vs)
    {a : Access} (field : a ∈ weakSites x)
    (hit : covers v.caller.label a.offset 4 = true)
    (t : Schedule s) (history : List Call) (bias : Nat) :
    let q := v.caller.pc a.offset
    let op := a.operand
    let slot := guardedSlot s.obj q a
    let mem := t.mem history
    Relr.Store.read mem (q-op.opcode.length) op.opcode.length = op.opcode ∧
    Relr.Store.read mem (q+4) op.trailing.length = op.trailing ∧
    rip (bias+(q+op.width)) (peek 4 mem q) = bias+slot ∧
    ∃ i imp, x.job.imports[a.sym-1]? = some imp ∧ imp ∈ x.job.weakImports ∧
      Optional s.obj i imp ∧ Record.mk slot 6 i 0 false ∈ s.rows := by
  obtain ⟨_,lo,code,pre,post,rel,imp,h,weak,found,row⟩ := (edges v member).2.2 a field hit
  have stable := code.2.2.2.2
  dsimp only [GotOperand.width] at stable
  exact ⟨(preserved t history stable (Nat.le_refl _) (by omega)).trans pre,
    (preserved t history stable (by omega) (by omega)).trans post,
    address t history bias stable (by omega) (by omega) rel,
    _,imp,h,weak,found,row⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
