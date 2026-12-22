import LinkReferenceDynamicRuntimeDataProofs

/-! The registration argument, an explicit copy of the handle, and
the word at the handle itself all give the same rebased address. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Runtime (Call)
open Relr.Dynamic.PltX86 (rip)
open Relr.Store (read)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {ref : Bool} {vs : List Visit}
  {n bias : Nat} {resolve : Import → Nat} {f : Position} {r : FixedAccess}

theorem handleWords (ok : Registered s ref vs) (present : n ∈ x.handle)
    (u : Schedule s) (history : List Call) (bind : Bindings s (u.mem history) bias resolve) :
    ∃ q ∈ (position x s.obj s.syms ref (handleLabel n)).toOption,
      peek 8 (u.mem history) q.address = bias+q.address ∧
      (∀ a ∈ registrations x n, ∃ l ∈ x.labels, l.label = a.source ∧ l.offset = a.offset ∧
        ∃ p ∈ (position x s.obj s.syms ref l).toOption,
          p.address ≠ q.address ∧ peek 8 (u.mem history) p.address = bias+q.address) ∧
      ∀ d ∈ x.job.direct, Batch.Handle.selects n d = true →
        ∀ v ∈ vs, Caller s ref v.caller → covers v.caller.label d.offset 4 = true →
          let pc := v.caller.pc d.offset
          rip (bias+(pc+4)) (peek 4 (u.mem history) pc) = bias+q.address := by
  obtain ⟨q,atQ,priv,fields,uses⟩ := ok n present
  refine ⟨q,atQ,bind.relative priv.2.2.2.2,?_,?_⟩
  · intro a mem
    obtain ⟨l,live,_,src,off,_,p,atP,other,_,_,row⟩ := fields a mem
    exact ⟨l,live,src,off,p,atP,other,bind.relative row⟩
  · intro d member selects v seen caller inside
    have h := uses d member selects v seen inside
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at inside
    exact relative u history bias caller.1.2.2.2.1.2.2.2.2
      (by unfold Position.pc; omega) (by unfold Position.pc; omega) h

theorem handleAccess (present : n ∈ x.handle) (anchor : r.anchor = ⟨Batch.Handle.label,n⟩) :
    anchors x r = [handleLabel n] := by
  simp [anchors,pointsToHandle,anchor,Option.mem_def.mp present]

theorem handleLoad (present : n ∈ x.handle) (anchor : r.anchor = ⟨Batch.Handle.label,n⟩)
    (caller : Caller s ref f) (site : r ∈ fixedCode x)
    {rex modrm : Nat} (op : r.operand = .load rex modrm)
    (hit : covers f.label (extent r).1 ((extent r).2-(extent r).1) = true)
    (u : Schedule s) (history : List Call) (bind : Bindings s (u.mem history) bias resolve) :
    ∃ q ∈ (position x s.obj s.syms ref (handleLabel n)).toOption,
      loadAddress (u.mem history) bias (f.pc r.offset) rex modrm = some (bias+q.address) := by
  obtain ⟨l,atL,q,atQ,_,_,addr⟩ := fixedAddress u history bind caller site op hit
  rw [handleAccess present anchor,List.mem_singleton] at atL
  subst l
  exact ⟨q,atQ,addr⟩

theorem handleCompare (present : n ∈ x.handle) (anchor : r.anchor = ⟨Batch.Handle.label,n⟩)
    (caller : Caller s ref f) (site : r ∈ fixedCode x)
    {rex modrm : Nat} (op : r.operand = .compare rex modrm)
    (hit : covers f.label (extent r).1 ((extent r).2-(extent r).1) = true)
    (u : Schedule s) (history : List Call) (bind : Bindings s (u.mem history) bias resolve) :
    let pc := f.pc r.offset
    let mem := u.mem history
    read mem (pc-3) 3 = [rex,0x3b,modrm] ∧
    ∃ q ∈ (position x s.obj s.syms ref (handleLabel n)).toOption,
      peek 8 mem (rip (bias+(pc+4)) (peek 4 mem pc)-bias) = bias+q.address := by
  obtain ⟨width,l,atL,q,atQ,_,_,path⟩ := caller.2.2.1 r site hit
  rw [handleAccess present anchor,List.mem_singleton] at atL
  subst l
  simp only [extent,op,GotOperand.opcode,List.length_cons,List.length_nil,
    covers,Bool.and_eq_true,decide_eq_true_eq,Relaxed,or_false] at hit width path
  have stable := caller.1.2.2.2.1.2.2.2.2
  obtain ⟨bytes,target,row⟩ := path
  have code := preserved u history stable (q := f.pc r.offset-3) (k := 3)
    (by unfold Position.pc; omega) (by unfold Position.pc; omega)
  have addr := relative u history bias stable
    (by unfold Position.pc; omega) (by unfold Position.pc; omega) target
  refine ⟨code.trans bytes,q,atQ,?_⟩
  rw [addr,Nat.add_sub_cancel_left,bind.relative row]

end LinkReference.Dynamic.RuntimeCompare.Unwind
