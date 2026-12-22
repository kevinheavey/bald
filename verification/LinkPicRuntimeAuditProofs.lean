import LinkPicRuntimeAudit
import LinkPicLoadProofs

/-! What an accepted external image means at run time. Its own startup
code applies the relative relocations, in any order. Every used GOT slot
then holds its target's address, or the offset from the thread pointer
for a TLS variable, and every pointer in data has its loaded value. -/
namespace LinkReference.Pic.Audit.External
open LinkObjects LinkLayout LinkPlan LinkResolve Relr.Elf

variable {src : Runtime.ScriptFrames.Input} {b : ByteArray} {relax pie pack : Bool}

/-- The strict reader accepts the acting directory. Every declared word
and every spare word has its stated value under any bias and schedule. -/
theorem loaded (a : Accepted src b relax true pack) :
    ∃ fs c more e, relativeWords a.input.all a.placement relax pack = .ok fs ∧
      acting b = .ok c ∧ (∀ f ∈ more, Spare a.input a.placement b relax f.site) ∧
      Relr.Elf.parse c = .ok e ∧
      ∀ bias ops, ops.Perm e.ops → Relr.Mixed.Exact 8 bias (field c e) (merge fs more) ops := by
  obtain ⟨fs,c,more,words,rows,spare,valid⟩ := a.relative rfl
  cases parsed : Relr.Elf.parse c with
  | error => simp [verifyRelative,parsed] at valid
  | ok e => exact ⟨fs,c,more,e,words,rows,spare,parsed,relative_correct valid parsed⟩

theorem declared {fs more : Manifest} {f : Relr.Mixed.Field} (mem : f ∈ fs) : f ∈ merge fs more := by
  unfold merge
  split
  · exact mem
  · rw [List.mem_mergeSort]
    exact List.mem_append_left _ mem

/-- The manifest has a word for every used slot, so `loaded` covers it. -/
theorem slot_declared {j : Job} {x : Placement} {fs : Manifest}
    (words : relativeWords j x relax pack = .ok fs) {k : Key} (used : k ∈ gotKeys j relax) :
    slotWord j x pack k ∈ fs := by
  obtain ⟨_,_,last⟩ := bind_read words
  simp only [pure,Except.pure,Except.ok.injEq] at last
  subst fs
  rw [List.mem_mergeSort]
  exact List.mem_append_right _ (List.mem_map_of_mem used)

/-- The bytes of each used slot, before relocation. -/
theorem slot_field (a : Accepted src b relax pie pack) {k : Key} (used : k ∈ gotKeys a.input.all relax) :
    pointer a.input.all a.placement.layout (a.placement.slot k) [] k ∈
      (image a.input.all b a.placement relax).fields ∧
    Valid (image a.input.all b a.placement relax) :=
  ⟨List.mem_append_right _ (List.mem_map_of_mem
    (f := fun k => pointer a.input.all a.placement.layout (a.placement.slot k) [] k) used),
    a.verified.fields⟩

/-- A spare action changes no byte of a contribution. -/
theorem spare_apart {v : View} {x : Placement} {site i n : Nat} (spare : Spare v x b relax site)
    {p : Part} (mem : p ∈ v.all.parts) (inside : i < p.size) (byte : n < 8) :
    site+n ≠ (atId x.layout p.block.id).address+i := by
  have h := spare.2.1 p mem
  dsimp only at h
  omega

/-- A static PIE keeps every GOT load as the input or the ordinary
relaxation has it. Only a fixed image has the direct alternative. -/
theorem pie_reads (a : Accepted src b relax true pack) : a.input = view src a.template :=
  a.reads.resolve_right fun h => Bool.noConfusion h.1

end LinkReference.Pic.Audit.External
