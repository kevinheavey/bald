import LinkReferenceDynamicRuntimeCallbacks

/-! Both calls reach the selected glibc slot after relocating the image
at any load bias. Ordinary binding, TLS writes and lazy calls can be
interleaved subject to their physical destinations and widths. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.PltX86 (rip displacement)
open Relr.Dynamic.Runtime (Call Record)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {ref : Bool}

theorem source (s : Scan x b) : s.obj.src = x.job.root b := TlsUse.imageSource s.physical

theorem preserved (t : Schedule s) (calls : List Call) {p n q k : Nat}
    (h : Stable s.obj s.rows p n) (start : p ≤ q) (stop : q+k ≤ p+n) :
    read (t.mem calls) q k = read (initial s.obj) q k := by
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  apply Relr.Dynamic.Runtime.preserved
  intro c hc
  have site := List.mem_map_of_mem (f := fun c : Relr.Dynamic.Runtime.Cell => (c.site,c.size)) hc
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp (t.widths.mem_iff.mp site)
  have away := h r hr
  simp only [Prod.mk.injEq] at eq
  omega

theorem relative (t : Schedule s) (calls : List Call) (bias : Nat) {p n q v : Nat}
    (h : Stable s.obj s.rows p n) (start : p ≤ q) (stop : q+4 ≤ p+n)
    (target : Target s.obj q v) :
    rip (bias+(q+4)) (peek 4 (t.mem calls) q) = bias+v := by
  have changed : peek 4 (t.mem calls) q = peek 4 (initial s.obj) q :=
    congrArg Relr.value (preserved t calls h start stop)
  rw [changed,target.2]
  exact displacement target.1 bias

def follow (mem : File) (bias p : Nat) (indirect : Bool) :=
  let q := rip (bias+(p+4)) (peek 4 mem p)
  if indirect then q else
    let jump := TlsCompare.opcode mem (q-bias)
    rip (bias+(jump+2+4)) (peek 4 mem (jump+2))

theorem branch (t : Schedule s) (calls : List Call) (bias : Nat)
    {p slot i : Nat} {indirect : Bool} (ok : Branch s.obj s.rows p indirect slot i) :
    follow (t.mem calls) bias p indirect = bias+slot ∧
    (Record.mk slot 7 i 0 true ∈ s.rows ∨ Record.mk slot 6 i 0 false ∈ s.rows) := by
  obtain ⟨code,ok⟩ := ok
  split at ok
  · rename_i hi
    exact ⟨by simpa only [follow,hi,ite_true] using
      relative t calls bias code.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _) ok.1, Or.inr ok.2⟩
  · rename_i hi
    obtain ⟨a,stub,_,z,slot⟩ := ok
    refine ⟨?_,slot⟩
    have first := relative t calls bias code.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _) a
    have lo := TlsCompare.begins (initial s.obj) (dest s.obj p)
    have kept : TlsCompare.opcode (t.mem calls) (dest s.obj p) =
        TlsCompare.opcode (initial s.obj) (dest s.obj p) := by
      unfold TlsCompare.opcode
      rw [show peek 4 (t.mem calls) (dest s.obj p) = peek 4 (initial s.obj) (dest s.obj p) from
        congrArg Relr.value (preserved t calls stub.2.2.2.2 (Nat.le_refl _) (by omega))]
    simp only [follow,hi,Bool.false_eq_true,ite_false,first,Nat.add_sub_cancel_left,kept]
    exact relative t calls bias stub.2.2.2.2 (by omega) (by omega) z

theorem invokes (t : Schedule s) (calls : List Call) (bias : Nat) {e : Entry}
    (valid : e.Valid x s.obj s.rows ref) :
    read (t.mem calls) e.start Libc.prologue.length = Libc.prologue ∧
    rip (bias+(e.start+Libc.mainPC))
      (peek 4 (t.mem calls) (e.start+Libc.prologue.length)) = bias+e.main.address ∧
    follow (t.mem calls) bias e.field e.indirect = bias+e.slot ∧
    (Record.mk e.slot 7 e.index 0 true ∈ s.rows ∨ Record.mk e.slot 6 e.index 0 false ∈ s.rows) ∧
    Imported s.obj e.index Libc.start := by
  obtain ⟨_,_,code,pre,_,_,target,_,_,jump,imp⟩ := valid
  have main := relative t calls bias code.2.2.2.2 (q := e.start+Libc.prologue.length)
    (by omega) (by unfold Libc.mainPC; omega) target
  have head := preserved t calls code.2.2.2.2 (Nat.le_refl e.start) (k := Libc.prologue.length)
    (by unfold Libc.mainPC; omega)
  obtain ⟨slot,row⟩ := branch t calls bias jump
  exact ⟨head.trans pre,by simpa only [Libc.mainPC,Nat.add_assoc] using main,slot,row,imp⟩

theorem entry (a : Pair x b) (pie : x.job.startup.isSome = true) :
    ∃ l r : Entry, l.Valid x a.left.obj a.left.rows true ∧
      r.Valid x a.right.obj a.right.rows false ∧
      l.main.label = r.main.label := by
  have hl := a.leanStart
  have hr := a.otherStart
  simp only [Started,pie,ite_true] at hl hr
  obtain ⟨l,vl⟩ := hl
  obtain ⟨r,vr⟩ := hr
  exact ⟨l,r,vl,vr,(List.cons.inj (vl.2.2.2.2.2.1.symm.trans vr.2.2.2.2.2.1)).1⟩

end LinkReference.Dynamic.RuntimeCompare
