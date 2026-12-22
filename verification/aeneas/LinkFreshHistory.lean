import LinkFreshRefines
import LinkHistoryOperands

/-! For each checked native publication, the two translated Rust writers
produce the physical field at *each* placement from a single extraction
order. A retained public entry changes only the winning target's address.
The queue also accounts for every byte that the writer can observe. -/
open Aeneas Aeneas.Std Result
open LinkLayout LinkResolve LinkRepair.Extracted LinkReference LinkReference.Extracted
open LinkObjects LinkPlan
namespace LinkHistoryNative

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Project an ordinary static call of the two Rust writers. The section
is any covering buffer. No premise on the old bytes, chosen winner or
contents of the returned buffer. -/
def Evaluated (j : Job) (l : Layout) (b : ByteArray) (via : Option Forward.Thunk)
    (os : List Object) (a : Site) (key : Nat) :=
  let f := installed j l via a
  ∀ (p : LinkReference.Extracted.Inputs) (u : Use),
    4 ≤ a.kind.form.width → u.operand = operand l u.buffer.val.length a →
    a.offset + a.kind.form.width ≤ u.buffer.val.length →
    u.context.pie = false → (u.kind = .size32 → u.context.lld = false) →
    u.buffer.val.length + 8 ≤ Std.Usize.max →
    (∀ d ∈ ordered os key, let t := u.target (p.symbol d)
      t.weak_undefined = false ∧ t.import = none ∧
        (operandValue u.kind t).val = destination l a via d) →
    ∃ (i : Std.Usize) (out : Buffer),
      i.val = a.offset ∧
      (∀ env n, Fresh.execute env n p (ordered os key) u a.weakUndef i =
        ok (.resolved (some out))) ∧
      LinkReference.Extracted.execute p (ordered os key) u a.weakUndef =
        ok (.resolved (.Ok none,out)) ∧
      f.file = (atId l a.owner).file + a.offset ∧
      out.val.map UScalar.val = (u.buffer.val.take a.offset).map UScalar.val ++
        Relr.Store.read (Relr.Elf.bytes b) f.file f.width ++
        (u.buffer.val.drop (a.offset + a.kind.form.width)).map UScalar.val

theorem Encoded.evaluated {j l b via os a key} (h : Encoded j l b via os a key) :
    Evaluated j l b via os a key := by
  intro p u sizeOk args fit fixed mode small table
  obtain ⟨ordinary,holds,offset,width,all⟩ := h
  have kind : u.kind = a.kind := congrArg Operand.kind args
  have off : u.offset.val = a.offset := congrArg Operand.offset args
  have host : u.offset.val ≤ Std.Usize.max := by omega
  obtain ⟨i,_,idx⟩ := castPos u.offset host
  have store := all _ fit
  rw [← args] at store
  obtain ⟨out,fresh,repair,frame⟩ :=
    Fresh.same_buffer p (ordered os key) u (destination l a via) a.weakUndef
      (by rw [kind]; exact ⟨ordinary,sizeOk⟩) fixed mode i idx small table store
  rw [idx,off,width] at frame
  refine ⟨i,out,idx.trans off,fresh,repair,offset,?_⟩
  rw [holds]
  exact frame

variable {last v r record k p notes cache side file}
  (c : Publication last v r record k p notes cache side file)

/-- Even the predecessor and pre-store queue are those of this
publication. A null hit is the empty queue. The two placements and
the supplied input buffers need not have any common address. -/
theorem Publication.translated (fast : k.warm) :
    ∃ old ws os via, last = some old ∧
      Relr.Elf.bytes file = Relr.Store.queue (Relr.Elf.bytes (LinkDelta.resize old file.size)) ws ∧
      c.job.source.input.extraction os ∧ Admissible os ∧
      (via = none ∧ c.seen = .published file ∨
        ∃ w, via = some w ∧ c.seen = .forwarded file ∧
          Forward.Checked c.job c.actual.layout file w) ∧
      ∀ a key, Active c.job.source os a → a.key = some key →
        Supplies (Relr.Elf.bytes (LinkDelta.resize old file.size)) ws
          (installed c.job c.actual.layout via a) ∧
        Evaluated c.job c.actual.layout file via os a key ∧
        Evaluated c.job c.reference.layout c.fresh none os a key := by
  obtain ⟨old,ws,prior,_,_,image⟩ := c.writes.fast fast
  obtain ⟨os,via,trace,legal,route,sites⟩ := c.operands
  refine ⟨old,ws,os,via,prior,image,trace,legal,route,?_⟩
  intro a key active named
  obtain ⟨actual,fresh⟩ := sites a key active named
  refine ⟨?_,actual.evaluated,fresh.evaluated⟩
  rw [supplies_iff,← image]
  exact actual.2.1

/-- A sequence of ordinary repairs may change inputs, layout,
predecessor and cache between requests. The resulting executable
still has the translated binding and loaded-byte property. -/
theorem ordinary {s : LinkDelta.State Cache} {q : Request} {extra}
    {u : LinkDelta.Update s}
    (ok : LinkDelta.Static.link s ⟨q,.ordinary,extra⟩ = .ok u) :
    u.patch.run s.input = some u.file ∧
      ∃ j, prepare q = .ok j ∧ Fresh.Agrees j (layout j) u.file :=
  ⟨u.wrote,Fresh.link_agrees (LinkDelta.Static.published ok).1⟩

end LinkHistoryNative

#print axioms LinkHistoryNative.Encoded.evaluated
#print axioms LinkHistoryNative.Publication.translated
#print axioms LinkHistoryNative.ordinary
