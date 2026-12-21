import LinkReferenceCfaProofs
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

/-- Compare complete programs fetched independently at the physical
FDE addresses. An accepted difference can only be four alignment NOPs
and has to preserve the decoded instructions. -/
theorem agreement (left : Accepted r b) (right : Accepted r d)
    (live : f ∈ left.input.records) {i : Nat} (inside : i < f.len) :
    let l := (placed left.verified.layout f).span
    let m := (placed right.verified.layout f).span
    ∃ a z p q, search left.verified.tables.index (l.start+i) = some a ∧
      search right.verified.tables.index (m.start+i) = some z ∧
      a.span = l ∧ z.span = m ∧
      Stream.instructions b a = some p ∧ Stream.instructions d z = some q ∧
      Stream.Preserved f.instructions p ∧ Stream.Preserved f.instructions q := by
  have same := Except.ok.inj (left.ready.symm.trans right.ready)
  obtain ⟨a,hit,span,h,prog⟩ := program left.verified live inside
  obtain ⟨z,other,extent,k,bytes⟩ := program right.verified (same ▸ live) inside
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp k
  exact ⟨a,z,p,q,hit,other,span,extent,hp,hq,prog p hp,bytes q hq⟩

theorem rules (c : Certificate x b) (live : f ∈ x.records) {i : Nat} (inside : i < f.len) :
    let pc := (placed c.layout f).span.start+i
    Stream.rules b c.tables.index pc =
      (Cfa.program f.instructions).bind (fun ops => Cfa.lookup ops f.len i) := by
  obtain ⟨r,hit,span,h,m⟩ := program c live inside
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
  have equal : Cfa.program p = Cfa.program f.instructions := by
    rcases m p hp with rfl | ⟨_,_,same⟩
    · rfl
    exact same
  simp [Stream.rules,hit,hp,equal,span]
  rfl

/-- A successfully interpreted source program yields a rule at every
offset. The loaded program selects the very same last location change. -/
theorem rule_at (c : Certificate x b) (live : f ∈ x.records) {i : Nat} (inside : i < f.len)
    {ops : List Cfa.Op} {s : Cfa.State} (parsed : Cfa.program f.instructions = some ops)
    (run : Cfa.interpret ops f.len = some s) :
    ∃ x ∈ s.rows, Stream.rules b c.tables.index ((placed c.layout f).span.start+i) = some x.2 ∧
      x.1 ≤ i ∧ ∀ y ∈ s.rows, y.1 ≤ i → y.1 ≤ x.1 := by
  rw [rules c live inside,parsed]
  exact Cfa.selected run inside

/-- The caller's stack pointer and return PC recovered from the two
images agree for any common register and stack snapshot. This applies
at arbitrary byte offsets inside any live source range. -/
theorem caller (left : Accepted r b) (right : Accepted r d)
    (live : f ∈ left.input.records) {i : Nat} (inside : i < f.len)
    (regs stack : Cfa.Words) :
    let l := (placed left.verified.layout f).span
    let m := (placed right.verified.layout f).span
    (Stream.rules b left.verified.tables.index (l.start+i)).bind (·.caller regs stack) =
      (Stream.rules d right.verified.tables.index (m.start+i)).bind (·.caller regs stack) := by
  have same := Except.ok.inj (left.ready.symm.trans right.ready)
  dsimp only
  rw [rules left.verified live inside,rules right.verified (same ▸ live) inside]

end LinkReference.Frames.Audit
