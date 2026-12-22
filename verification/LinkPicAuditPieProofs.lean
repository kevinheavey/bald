import LinkPicScriptAudit
import LinkPicLoadProofs

/-! The same loaded-pointer property as the reference PIE, for each
individually recovered slot in another producer's placement. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkLayout Relr.Elf

variable {j : Job} {b : ByteArray} {x : Placement} {relax pack stripped : Bool}

theorem pie_loaded (ok : pie j b relax pack stripped = .ok x) :
    PieMapping j b x relax ∧
      ∃ fs e, relativeWords j x relax pack = .ok fs ∧ Relr.Elf.parse b = .ok e ∧
        ∀ bias ops, ops.Perm e.ops → Relr.Mixed.Exact 8 bias (field b e) fs ops := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨l,_,more⟩ := bind_read more
  obtain ⟨base,_,more⟩ := bind_read more
  obtain ⟨_,mapped,more⟩ := bind_read more
  obtain ⟨fs,spec,more⟩ := bind_read more
  obtain ⟨_,cert,same⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq] at same
  subst x
  have valid := checked cert
  refine ⟨of_decide_eq_true (checked mapped),?_⟩
  cases parsed : Relr.Elf.parse b with
  | error => simp [verifyRelative,parsed] at valid
  | ok e => exact ⟨fs,e,spec,rfl,relative_correct valid parsed⟩

theorem pie_script (ok : pie j b relax pack stripped = .ok x) : ScriptMapping j b x relax :=
  (pie_loaded ok).1.2.2.2.1.2

/-- A scripted external audit must recover a complete placement for
the tables selected by the script. Section headers are optional. -/
theorem pie_tables {src : String} (script : j.options.script = some src)
    (ok : pie j b relax pack stripped = .ok x) :
    ∃ empty rows, Tables.read j b x relax src empty = .ok rows ∧ Tables.Placed j b x rows := by
  have h := pie_script ok
  unfold ScriptMapping at h
  rw [script] at h
  obtain ⟨empty,_,rows,read,done⟩ := h
  refine ⟨empty,rows,?_,done⟩
  cases e : Tables.read j b x relax src empty with
  | error _ => simp [e,Except.toOption] at read
  | ok _ => simpa [e,Except.toOption] using read

theorem pie_slot (ok : pie j b relax pack stripped = .ok x) {k : Key}
    (member : k ∈ gotKeys j relax) {e : Parsed} (parsed : Relr.Elf.parse b = .ok e)
    (bias : Nat) (ops : List Relr.Mixed.Action) (order : ops.Perm e.ops) :
    LoadedPointer b e bias ops (x.slot k).address (symbolValue j x.layout k) (moving j k) := by
  obtain ⟨mapped,fs,observed,spec,same,exactLoad⟩ := pie_loaded ok
  have eq := Except.ok.inj (same.symm.trans parsed)
  subst observed
  obtain ⟨_,_,_,_,_,_,_,_,valid⟩ := mapped
  have ptr : pointer j x.layout (x.slot k) [] k ∈ (image j b x relax).fields :=
    List.mem_append_right _ (List.mem_map_of_mem (f := fun k => pointer j x.layout (x.slot k) [] k) member)
  have declared : slotWord j x pack k ∈ fs := by
    obtain ⟨_,_,last⟩ := bind_read spec
    simp only [pure,Except.pure,Except.ok.injEq] at last
    subst fs
    rw [List.mem_mergeSort]
    exact List.mem_append_right _ (List.mem_map_of_mem member)
  have h := loaded_pointer valid ptr rfl rfl declared (exactLoad bias ops order)
  simpa only [pointer,List.idxOf_nil,Nat.mul_zero,Nat.add_zero] using h

/-- Both audit routes require their own request and relaxation mode.
The reference route checks the generated entry and relocation code.
The external route checks the observed placement and relative words. -/
theorem scripted_checked {opt : LinkOptions} {lower : LinkOptions → ResultOf Request}
    {opts : Options} {b : ByteArray} {stripped : Bool} {r : Request}
    (ok : scripted opt lower opts b stripped = .ok r) :
    (∃ selected, Pic.scripted opt none lower opts = .ok (r,selected) ∧
      bootstrap selected r b stripped) ∨
    (∃ selected j x, Pic.scripted opt (some (Packing.ScriptLayout.tableSize b)) lower opts =
      .ok (r,selected) ∧ input r = .ok j ∧ pie j b selected.relax selected.pack stripped = .ok x) := by
  unfold scripted at ok
  split at ok
  split at ok
  split at ok
  · simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst r
    left
    exact ⟨_,by assumption,by assumption⟩
  all_goals
    obtain ⟨⟨r',selected⟩,request,rest⟩ := bind_read ok
    obtain ⟨j,read,rest⟩ := bind_read rest
    obtain ⟨x,layout,done⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq] at done
    subst r
    exact .inr ⟨selected,j,x,request,read,layout⟩

end LinkReference.Pic.Audit
