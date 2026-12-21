import LinkReferenceFrameAudit
import LinkReferenceScriptFrameProofs

/-! Lookup in an independently linked static executable. Compare
code-relative PCs in the two images, including when two FDEs describe
different subranges of a single selected input section. -/
namespace LinkReference.Frames.Audit
open LinkObjects LinkObjects.Unwind LinkPlan Relr.Mapping

variable {x : Input} {b d : ByteArray} {r : Request} {f : Frames.Record}

/-- The replay uses the candidate's own ELF header count. Every
requested address in the recovered plan agrees with the observed
load, TLS template, frame stream or PT_GNU_EH_FRAME address. -/
theorem scripted (c : Certificate x b) {src : String}
    (source : x.reserved.options.script = some src) :
    ∃ plan, Packing.ScriptLayout.replay src (Script.measured x.reserved c.regions)
        (Packing.ScriptLayout.tableSize b) = some plan ∧
      ∀ g ∈ plan.groups, ∀ a ∈ g.requested,
        ∀ z ∈ Packing.place a g.parts g.padding,
          Script.address c.regions c.layout z.part = z.addr := by
  obtain ⟨_,somePlan,checks⟩ := c.script src source
  obtain ⟨plan,ok⟩ := Option.isSome_iff_exists.mp somePlan
  exact ⟨plan,ok,fun g mem => (checks plan ok g mem).2⟩

theorem code (c : Certificate x b) (live : f ∈ x.records) :
    let pos := atId c.layout f.code
    ∃ h ∈ loads b, h.segment.kind = 1 ∧ h.flags = 5 ∧
      h.segment.vaddr ≤ pos.address+f.addend ∧
      pos.address+f.addend+f.len ≤ h.segment.vaddr+h.segment.filesz ∧
      mapRange (segments b) b.size (pos.address+f.addend) f.len = some (pos.file+f.addend) := by
  obtain ⟨p,member,id,exe,backed,positive,fit⟩ := c.extents f live
  obtain ⟨h,mem,kind,flags,lo,span,_⟩ := c.implements.1.2.2.2.2 p member
  simp only [id,backed,Bool.false_eq_true,ite_false] at lo span
  intro pos
  refine ⟨h,mem,kind,flags.trans exe,?_,?_,?_⟩
  · unfold pos
    omega
  · unfold pos
    omega
  · apply (certified_iff (mapped c.implements.1)).mpr
    refine ⟨h.segment,List.mem_map_of_mem mem,kind,?_,?_,?_,?_⟩
    all_goals simp only [pos,translate]
    all_goals omega

/-- No live FDE is missing. In particular a PC outside all retained
source extents cannot hit a stale table entry. -/
theorem coverage (c : Certificate x b) (pc : Nat) (s : Span) :
    (∃ row, search c.tables.index pc = some row ∧ row.span = s) ↔
      (∃ f ∈ x.raw, (∃ p ∈ x.job.parts, p.block.id = f.code) ∧
        (placed c.layout f).span = s) ∧ Contains s pc := by
  rw [c.correct.1.coverage]
  simp only [List.map_map,List.mem_map,Function.comp_apply,Input.records,
    Runtime.ScriptFrames.selected,and_assoc]

theorem program (c : Certificate x b) (live : f ∈ x.records) {i : Nat} (inside : i < f.len) :
    let s := (placed c.layout f).span
    ∃ row, search c.tables.index (s.start+i) = some row ∧ row.span = s ∧
      Stream.Matches b f.instructions row := by
  intro s
  obtain ⟨row,member,eq,prog⟩ := c.correct.2 (placed c.layout f) (List.mem_map_of_mem live)
  refine ⟨row,(c.correct.1.index_exact ..).mpr ⟨member,?_⟩,eq,prog⟩
  rw [eq]
  simp only [Contains,s,placed]
  omega

/-- From a single request, take the entry-relative PC of a live input
record at any offset. Both independently read indexes select the same
input range and the same complete CFA program at their own FDE addresses.
The compared bytes include instructions after the last PC advance,
modulo four NOPs in the all-zero leaf form. -/
theorem agreement (left : Accepted r b) (right : Accepted r d)
    (live : f ∈ left.input.records) {i : Nat} (inside : i < f.len) :
    let l := (placed left.verified.layout f).span
    let m := (placed right.verified.layout f).span
    ∃ a z, search left.verified.tables.index (l.start+i) = some a ∧
      search right.verified.tables.index (m.start+i) = some z ∧
      a.span = l ∧ z.span = m ∧
      memory b (a.fde+16) (Stream.required f.instructions).length =
        (Stream.required f.instructions).map some ∧
      memory d (z.fde+16) (Stream.required f.instructions).length =
        (Stream.required f.instructions).map some := by
  have same := Except.ok.inj (left.ready.symm.trans right.ready)
  obtain ⟨a,hit,span,prog,_⟩ := program left.verified live inside
  obtain ⟨z,other,extent,bytes,_⟩ := program right.verified (same ▸ live) inside
  exact ⟨a,z,hit,other,span,extent,prog,bytes⟩

end LinkReference.Frames.Audit
