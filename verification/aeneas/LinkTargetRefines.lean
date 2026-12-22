import LinkTargetWrite

/-! A live field in a constructed or audited executable. Use the translated
target lookup directly. No target table or postcondition on the Rust
resolver is supplied by the caller. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkResolve LinkLayout LinkObjects
open LinkRepair.Extracted LinkReference.Extracted

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem encode {op : Operand} {ds : List Defn} {value : Defn → Nat} {weak : Bool}
    {w : Relr.Store.Write} (stored : op.relocate ds value weak = .resolved (some w)) :
    op.encode (((spec ds).winner.map value).getD 0) = some w := by
  rw [Operand.relocate] at stored
  split at stored
  · contradiction
  cases h : (spec ds).winner with
  | none =>
    rw [h] at stored
    cases weak <;> simp_all
  | some d => simpa [h] using stored

def Stores (b : ByteArray) (l : Layout) (a : Site) (q : Query) (s : Sym) (u : Use) : Prop :=
  ∃ (i : Std.Usize) (bytes : List Nat) (t : Target) (out : Buffer),
    i.val = a.offset ∧ q.run s = ok (.Ok t) ∧
    execute q s u = ok (.ok (.Ok none,out)) ∧
    Dispatch.Applied u.kind u.buffer i u.base u.offset (exportTarget t) u.addend out ∧
    bytes.length = a.kind.form.width ∧
    memory b ((atId l a.owner).address + a.offset) bytes.length = bytes.map some ∧
    out.val.map UScalar.val = (u.buffer.val.take a.offset).map UScalar.val ++ bytes ++
      (u.buffer.val.drop (a.offset + bytes.length)).map UScalar.val

def SiteAgrees (b : ByteArray) (l : Layout) (winner : Option Defn)
    (a : Site) (part : Part) : Prop :=
  ∀ (q : Query) (s : Sym) (u : Use), Source q s l winner →
    4 ≤ a.kind.form.width → u.operand = operand l part.size a → u.context.pie = false →
    (u.kind = .size32 → u.context.lld = false) →
    u.buffer.val.length + 8 ≤ Std.Usize.max →
    Stores b l a q s u

def Agrees (j : Job) (l : Layout) (b : ByteArray) : Prop :=
  ∀ a k, a ∈ sites j.source (oracle j.source.input) → a.key = some k →
    ∃ part ∈ j.parts, part.block.id = a.owner ∧
      SiteAgrees b l (lookup j.source.input k) a part

theorem image_agrees {j : Job} {l : Layout} {b : ByteArray} (ok : Implements j l b)
    (scope : Supported j) : Agrees j l b := by
  obtain ⟨os,trace,_⟩ := (accepted_exact _).mp ((valid_exact _).mpr ok.2.resolved)
  intro a k active named
  obtain ⟨ordinary,part,m,id,fit,w,store,_,width,read⟩ :=
    relocation ok scope trace ((active_iff trace a).mp active) named
  refine ⟨part,m,id,?_⟩
  intro q s u src sizeOk args fixed mode small
  have kind : u.kind = a.kind := congrArg Operand.kind args
  have off : u.offset.val = a.offset := congrArg Operand.offset args
  have host : u.offset.val ≤ Std.Usize.max := by
    apply Nat.le_trans _ u.buffer.length_ineq
    change u.operand.offset ≤ u.operand.size
    rw [args]
    exact Nat.le_trans (Nat.le_add_right ..) fit
  obtain ⟨i,_,idx⟩ := castPos u.offset host
  have field := encode store
  rw [← ordered_eq (i := j.source.input) trace,← args,← kind] at field
  rw [lookup_oracle] at src
  obtain ⟨t,out,run,applied,fresh,frame⟩ := write_both src u
    (by rw [kind];exact ⟨ordinary,sizeOk⟩) fixed mode i idx small field
  rw [idx,off] at frame
  exact ⟨i,w.bytes,t,out,idx.trans off,run,applied,fresh,width,read,frame⟩

theorem link_agrees {q : Request} {b : ByteArray} (ok : link q = .ok b) :
    ∃ j, prepare q = .ok j ∧ Agrees j (layout j) b := by
  obtain ⟨j,h,cert⟩ := linked ok
  exact ⟨j,h,image_agrees cert (supported h)⟩

theorem audit_agrees {q : Request} {j : Job} {b : ByteArray} {l : Layout}
    (read : prepare q = .ok j) (ok : auditImage j b = .ok l) : Agrees j l b :=
  image_agrees ((auditImage_iff ..).mp ok).2 (supported read)

end LinkReference.Binding
