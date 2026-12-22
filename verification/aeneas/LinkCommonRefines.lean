import LinkCommonTarget

/-! End-to-end statement for a live field of a constructed or audited
image. Both writers consume the result of the raw Rust binding fold. -/
open Aeneas Aeneas.Std Result LinkLayout LinkPlan LinkObjects LinkResolve
open LinkRepair.Extracted LinkBinding.Common bald_elf_replace_reloc
namespace LinkReference.Stream
open Extracted Selector
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Agrees (j : Job) (l : Layout) (b : ByteArray) : Prop :=
  let ds := unmasked j.source.input
  ∀ a k, a ∈ sites j.source (oracle j.source.input) → a.key = some k →
    ∃ part ∈ j.parts, part.block.id = a.owner ∧
      ∀ (p : Inputs) (slot : Std.Usize) (s : Sections) (u : Use),
        4 ≤ a.kind.form.width → u.operand = operand l part.size a → u.context.pie = false →
        (u.kind = .size32 → u.context.lld = false) →
        u.buffer.val.length + 8 ≤ Std.Usize.max → Table p u.target u.kind l ds k →
        ∃ (i : Std.Usize) (bytes : List Nat) (t : Target) (out : Buffer),
          i.val = a.offset ∧
          pick p slot s (rows ds k) u.target a.weakUndef (storageBase l k) = ok (.resolved t) ∧
          bald_elf_replace_reloc.apply u.buffer u.base u.exec (code u.kind,u.offset,u.addend)
            t u.context = ok (.Ok none,out) ∧
          Dispatch.Applied u.kind u.buffer i u.base u.offset t u.addend out ∧
          bytes.length = a.kind.form.width ∧
          memory b ((atId l a.owner).address + a.offset) bytes.length = bytes.map some ∧
          out.val.map UScalar.val = (u.buffer.val.take a.offset).map UScalar.val ++ bytes ++
            (u.buffer.val.drop (a.offset + bytes.length)).map UScalar.val

theorem image_agrees {r : Request} {j : Job} {l : Layout} {b : ByteArray}
    (ready : prepare r = .ok j) (file : Implements j l b) : Agrees j l b := by
  intro a k live named
  have trace := (select_exact j.source.input _).mp rfl
  obtain ⟨ordinary,part,m,id,fit,w,store,_,width,read⟩ :=
    relocation file (supported ready) trace ((active_iff trace a).mp live) named
  refine ⟨part,m,id,?_⟩
  intro p slot s u sizeOk args fixed mode small table
  have kind : u.kind = a.kind := congrArg Operand.kind args
  have off : u.offset.val = a.offset := congrArg Operand.offset args
  have host : u.offset.val ≤ Std.Usize.max := by
    apply Nat.le_trans _ u.buffer.length_ineq
    change u.operand.offset ≤ u.operand.size
    rw [args]
    exact Nat.le_trans (Nat.le_add_right ..) fit
  obtain ⟨i,_,idx⟩ := castPos u.offset host
  obtain ⟨t,run,weak,plain,value⟩ := picked ready file live named p slot s u.target u.kind table
  have field := Binding.encode store
  rw [← ordered_eq (i := j.source.input) trace,← args,← kind] at field
  have encoded : u.operand.encode (operandValue u.kind t).val = some w := by
    rw [value]
    exact field
  obtain ⟨out,repair,fresh,frame⟩ :=
    Fresh.write_target t (fun h => (weak h).1) plain u (by rw [kind]; exact ⟨ordinary,sizeOk⟩) fixed mode i idx small encoded
  rw [idx,off] at frame
  exact ⟨i,w.bytes,t,out,idx.trans off,run,repair,fresh,width,read,frame⟩

theorem link_agrees {q : Request} {b : ByteArray} (ok : link q = .ok b) :
    ∃ j, prepare q = .ok j ∧ Agrees j (layout j) b := by
  obtain ⟨j,h,cert⟩ := linked ok
  exact ⟨j,h,image_agrees h cert⟩

theorem audit_agrees {q : Request} {j : Job} {b : ByteArray} {l : Layout}
    (read : prepare q = .ok j) (ok : auditImage j b = .ok l) : Agrees j l b :=
  image_agrees read ((auditImage_iff ..).mp ok).2

end LinkReference.Stream
