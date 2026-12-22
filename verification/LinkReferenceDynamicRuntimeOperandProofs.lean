import LinkReferenceDynamicRuntimeBindingProofs
import LinkReferenceDynamicRuntimeLoad
import LinkReferenceDynamicRuntimeCatalogProofs

/-! Follow the loaded instruction to the exact symbol index used by
the ordinary search. Carry the subobject addend through an independent
COPY placement, including any immediate following the displacement. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Call Record)
open Relr.Dynamic.PltX86 (rip)
open Relr.Store (read)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {ref : Bool} {p : Position}
  {a : Import} {r : Access} {c : CopySlot} {d : Direct}

theorem requested (use : (r,a) ∈ gotUses x) : Request.mk a none ∈ requests x := by
  obtain ⟨q,_,ok⟩ := List.mem_filterMap.mp use
  cases hi : x.job.imports[q.sym-1]? with
  | none => simp [hi] at ok
  | some imp =>
    simp [hi,guard] at ok
    split at ok
    · rename_i fit
      simp at ok
      rw [← ok.2]
      exact List.mem_append_left _
        (List.mem_map_of_mem (f := fun i => Request.mk i none)
          (List.mem_filter.mpr ⟨List.mem_of_getElem? hi,fit.2⟩))
    · contradiction

theorem gotField (t : Schedule s) (history : List Call) (bias : Nat)
    (caller : Caller s ref p) (use : (r,a) ∈ gotUses x)
    (hit : covers p.label r.offset 4 = true) :
    let q := p.pc r.offset
    let m := t.mem history
    let op := r.operand
    let k := slot s.obj p r
    read m (q-op.opcode.length) op.opcode.length = op.opcode ∧
    read m (q+4) op.trailing.length = op.trailing ∧
    rip (bias+(q+op.width)) (peek 4 m q) = bias+k ∧
    Record.mk k 6 (index s.obj a) 0 false ∈ s.rows := by
  obtain ⟨_,_,_,lo,code,pre,post,rel,row⟩ := caller.2.2.2.2.1 _ use hit
  have stable := code.2.2.2.2
  dsimp only [GotOperand.width] at stable
  exact ⟨(preserved t history stable (Nat.le_refl _) (by omega)).trans pre,
    (preserved t history stable (by omega) (by omega)).trans post,
    Unwind.address t history bias stable (by omega) (by omega) rel,row⟩

theorem copyField (t : Schedule s) (history : List Call) (bias : Nat)
    (caller : Caller s ref p) (use : (d,c) ∈ copyUses x)
    (hit : covers p.label d.offset 4 = true) :
    let i := index s.obj c.source
    let q := p.pc d.offset
    ∃ sym ∈ s.obj.raw[i]?, Record.mk sym.value 5 i 0 false ∈ s.rows ∧
      ∀ n : Nat, 0 ≤ d.addend+4+n →
        rip (bias+(q+4+n)) (peek 4 (t.mem history) q) =
          bias+sym.value+(d.addend+4+n).toNat := by
  obtain ⟨_,code,sym,found,row,lo,target⟩ := caller.2.2.2.2.2 _ use hit
  refine ⟨sym,found,row,?_⟩
  intro n hn
  have addr := relative t history (bias+n) code.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _) target
  rw [Nat.add_right_comm bias n] at addr
  dsimp only at addr lo ⊢
  rw [← Nat.add_assoc,addr]
  omega

variable {libs : List Mixed.Image} {w : Row} {cs : List Runtime.Cell}

/-- The word read through this operand is the winning provider
address even after unrelated TLS writes and lazy calls. -/
theorem gotWord (t : Schedule s) (history : List Call) (bias : Nat)
    (caller : Caller s ref p) (use : (r,a) ∈ gotUses x)
    (hit : covers p.label r.offset 4 = true)
    (choice : Chosen s libs ⟨a,none⟩ w)
    (assigned : Assigned s libs t.cells) (safe : Runtime.valid t.cells) :
    let q := p.pc r.offset
    let m := t.mem history
    let target := rip (bias+(q+r.operand.width)) (peek 4 m q)
    read m (target-bias) 8 = Runtime.word w.sym.addr := by
  obtain ⟨_,_,addr,row⟩ := gotField t history bias caller use hit
  obtain ⟨_,_,_,_,_,writes,_⟩ := choice
  have act := writes _ row rfl
  simp at act
  obtain ⟨cell,hc,eq⟩ := assigned _ (requested use) _ row rfl
  have found := Option.some.inj (eq.symm.trans act)
  subst cell
  have installed := Runtime.effect safe (TlsCompare.initial s.obj) history _ hc
  dsimp only
  rw [addr,Nat.add_sub_cancel_left]
  simpa only [Runtime.content,Runtime.Cell.size,Runtime.width,Schedule.mem] using installed

theorem bothGot (p : Comparison x b) {l z : Position} (use : (r,a) ∈ gotUses x)
    (lc : Caller p.left true l) (rc : Caller p.right false z)
    (lh : covers l.label r.offset 4 = true) (rh : covers z.label r.offset 4 = true)
    (xs ys : List Call) (lb rb : Nat) :
    ∃ f g, Copies.key f = a ∧ Copies.key g = a ∧
      let m := p.leftRun.mem xs
      let n := p.rightRun.mem ys
      let hit := fun (b q : Nat) (t : Relr.Store.File) =>
        rip (b+(q+r.operand.width)) (peek 4 t q) - b
      read m (hit lb (l.pc r.offset) m) 8 = Runtime.word f.sym.addr ∧
      read n (hit rb (z.pc r.offset) n) 8 = Runtime.word g.sym.addr := by
  obtain ⟨f,g,lw,rw,_⟩ := sameLookup p.application (requested use)
  exact ⟨f,g,lw.2.1,rw.2.1,
    gotWord p.leftRun.toSchedule xs lb lc use lh lw p.installed.1 p.leftRun.safe,
    gotWord p.rightRun.toSchedule ys rb rc use rh rw p.installed.2 p.rightRun.safe⟩

/-- Use the relocated provider view for COPY. The surrounding schedule
can also contain other libraries' writes in the full address space. -/
theorem copiedBytes (req : Request.mk c.source (some c) ∈ requests x)
    (choice : Copied s libs c w) (assigned : Assigned s libs cs)
    {all : List Runtime.Cell} (sub : cs ⊆ all) (safe : Runtime.valid all)
    (m : Relr.Store.File) (history : List Call) :
    ∃ dst, Record.mk dst 5 (index s.obj c.source) 0 false ∈ s.rows ∧
      read (Runtime.loaded m all history) dst c.size =
        read (Runtime.relocated m all) w.sym.addr c.size := by
  obtain ⟨⟨_,_,d,found,_,writes,_⟩,size,v,actual,cap,_,row,_⟩ := choice
  have eq := Option.some.inj (found.symm.trans actual)
  subst d
  have act := writes _ row rfl
  simp [cap,size] at act
  obtain ⟨cell,hc,cellEq⟩ := assigned _ req _ row rfl
  have installed := Option.some.inj (cellEq.symm.trans act)
  subst cell
  refine ⟨v.sym.addr,row,?_⟩
  simpa only [Runtime.Cell.size,Runtime.content,Nat.min_self] using
    Runtime.effect safe m history _ (sub hc)

end LinkReference.Dynamic.RuntimeCompare.Application
