import LinkEvaluate

/-! The conditions of a layout as Boolean functions, for `cbv`. Their own `Decidable` instances are too deep for it. -/
namespace LinkEvaluate
open LinkReference LinkObjects LinkPlan

def viaBool {p : Prop} (b : Bool) (h : b = true ↔ p) : Decidable p := match b, h with | true, h => .isTrue (h.mp rfl) | false, h => .isFalse fun x => Bool.noConfusion (h.mpr x)
def safeB (h : Program) : Bool := h.flags == 6 || h.segment.filesz == 0 || h.segment.filesz == h.segment.memsz || (h.segment.vaddr + h.segment.filesz) % page == 0
theorem safeB_iff (h : Program) : safeB h = true ↔ h.SafeTail := by simp [safeB,Program.SafeTail,or_assoc]
@[cbv_eval] theorem e1 (h : Program) : instDecidableSafeTail h = viaBool (safeB h) (safeB_iff h) := Subsingleton.elim _ _
def fitB (j : Job) : Bool := decide (56 * phCount j ≤ 65536) && (regions j).all fun r => safeB r.program
theorem fitB_iff (j : Job) : fitB j = true ↔ ProgramFit j := by simp only [fitB,ProgramFit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,safeB_iff]
@[cbv_eval] theorem e2 (j : Job) : instDecidableProgramFit j = viaBool (fitB j) (fitB_iff j) := Subsingleton.elim _ _
def fillB (j : Job) : Bool := ((outputs j).all fun o => o.placed.group.fills.all fun x => decide (ScriptFill.Inside o x)) &&
  ((ScriptFill.data (outputs j)).isEmpty || (Cell.ready (fileEnd j) (beginAt j) (ScriptFill.padding (outputs j) (slots j)) &&
    (ScriptFill.padding (outputs j) (slots j)).all fun c => (slots j).all fun s => decide (s.fileStop ≤ c.pos ∨ c.stop ≤ s.file)))
theorem fillB_iff (j : Job) : fillB j = true ↔ ScriptFill.Ready j := by
  simp only [fillB,ScriptFill.Ready,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
  cases (ScriptFill.data (outputs j)).isEmpty <;> simp
@[cbv_eval] theorem e0 (j : Job) : ScriptFill.instDecidableReady j = viaBool (fillB j) (fillB_iff j) := Subsingleton.elim _ _
def scriptB (j : Job) : Bool := (Packing.proposed j).isSome && ((outputs j).all fun s => s.placed.group.requested.all fun a => s.placed.addr == a) && fillB j
theorem scriptB_iff (j : Job) : scriptB j = true ↔ ScriptFit j := by
  simp only [scriptB,ScriptFit,Bool.and_eq_true,List.all_eq_true,fillB_iff,Option.all_eq_true,beq_iff_eq,and_assoc,Option.mem_def]
@[cbv_eval] theorem e3 (j : Job) : instDecidableScriptFit j = viaBool (scriptB j) (scriptB_iff j) := Subsingleton.elim _ _
def suppB (j : Job) : Bool := decide (endAt j < 2^47) && ((fitB j && (outputTables j).encodable && scriptB j) &&
  ((j.parts.any fun p => p.block.id == j.start.sectionId && (partPermissions p == 5 && (!p.zeroFill && decide (j.start.value < p.size)))) &&
  ((j.parts.all fun p => (partPermissions p == 4 || partPermissions p == 5 || partPermissions p == 6) && maxAlignment % max 1 p.alignment == 0) &&
  (decide ((directory j).size ≤ Relr.Mapping.limit) && containedSites j))))
theorem suppB_iff (j : Job) : suppB j = true ↔ Supported j := by
  have c : containedSites j = true ↔ Contained j := by exact containedSites_iff j
  simp only [suppB,Supported,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,fitB_iff,scriptB_iff,beq_iff_eq,decide_eq_true_eq,c,Bool.not_eq_true',and_assoc,or_assoc,Nat.dvd_iff_mod_eq_zero]
@[cbv_eval] theorem e4 (j : Job) : instDecidableSupported j = viaBool (suppB j) (suppB_iff j) := Subsingleton.elim _ _
@[cbv_eval] theorem p1 (h : Program) : h.SafeTail = (safeB h = true) := propext (safeB_iff h).symm
@[cbv_eval] theorem p2 (j : Job) : ProgramFit j = (fitB j = true) := propext (fitB_iff j).symm
@[cbv_eval] theorem p0 (j : Job) : ScriptFill.Ready j = (fillB j = true) := propext (fillB_iff j).symm
@[cbv_eval] theorem p3 (j : Job) : ScriptFit j = (scriptB j = true) := propext (scriptB_iff j).symm
@[cbv_eval] theorem p4 (j : Job) : Supported j = (suppB j = true) := propext (suppB_iff j).symm

end LinkEvaluate
