import LinkReferenceScriptPhdrRuntimeAudit
import LinkReferenceScriptPhdrProofs

/-! Read the declared runtime views out of the emitted bytes. Link,
check and repair validate the same lowering, including synthetic rows. -/
namespace LinkReference.ScriptPhdr.Metadata
open LinkObjects LinkPlan Relr.Dynamic Relr.Elf LinkReference.Runtime
set_option maxRecDepth 4096

variable {s : Spec} {x : ScriptFrames.Input} {b : ByteArray} {im : Image}

theorem unbacked {xs : List Span} {p : Program} {t : Span}
    (mem : t ∈ xs) (zero : t.output.nobits) (gap : p.segment.vaddr + p.segment.filesz ≤ t.output.pos.v) :
    (padded xs p).segment.vaddr + (padded xs p).segment.filesz ≤ t.output.pos.v := by
  simp only [padded,Id.run,pure]
  split
  · split
    · rename_i ok
      have bound := ok.2.2.2.2 t mem zero (Nat.le_trans (Nat.le_add_right ..) gap)
      dsimp only
      omega
    · exact gap
  · exact gap

theorem prepared (ok : prepare s x = .ok im) :
    ∃ src p frames, x.job.options.script = some src ∧
      Packing.ScriptLayout.plan src x.job (Packing.ScriptLayout.auxiliary x.job.parts) = some p ∧
      Views (s.locate p) x.job (outputs (s.locate p) p.groups) ∧
      ScriptFrames.render (outputs (s.locate p) p.groups) (Scripted.layoutAt x.job (outputs (s.locate p) p.groups))
        x.records = .ok frames ∧ im = image (s.locate p) x.job p.groups frames := by
  unfold prepare at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok <;> try contradiction
  rename_i src source
  split at ok <;> try contradiction
  rename_i p plan
  obtain ⟨_,validated,ok⟩ := bind_read ok
  obtain ⟨frames,render,ok⟩ := bind_read ok
  obtain ⟨_,_,out⟩ := bind_read ok
  cases out
  exact ⟨src,p,frames,source,plan,of_decide_eq_true ((Bool.and_eq_true ..).mp (checked validated)).2,render,rfl⟩

theorem readback {j : Job} {gs : List Packing.Group} {frames : ScriptFrames.Data}
    (ok : (image s j gs frames).dir.Present b) : loads b = rows s (outputs s gs) := by
  let os := outputs s gs
  let t := Scripted.tablesAt j os (size s.decls) (endOf s (allocatedFor s gs))
  apply read_programs (osabi := t.osabi) (entryPoint := target (Scripted.layoutAt j os) j.start)
    (off := t.shoff) (count := t.allocated.length+4) (machine := 62) (flags := 0)
  exact fun c m => ok.2 c (List.mem_append_left _ (List.mem_append_left _ m))

theorem link_checked (ok : link s x = .ok b) : check s x b := by
  unfold link at ok
  obtain ⟨im,ready,ok⟩ := bind_read ok
  split at ok
  · rename_i out encoded
    obtain ⟨_,safe,ok⟩ := bind_read ok
    cases ok
    rw [check,ready]
    exact (Bool.and_eq_true ..).mpr ⟨Image.roundTrip encoded,checked safe⟩
  · contradiction

theorem published (ok : check s x b) :
    ∃ im os src p, x.job.options.script = some src ∧
      Packing.ScriptLayout.plan src x.job (Packing.ScriptLayout.auxiliary x.job.parts) = some p ∧
      prepare s x = .ok im ∧ Mapping x.job im.placement b ∧
      ValidAt im.source im.placement b ∧ Frames.check im.ranges b ∧
      Scripted.ValidAt x.job os ∧ Assigned (s.locate p) (spans (s.locate p) os) ∧ loads b = rows (s.locate p) os ∧
      (loads b).filter (·.segment.kind == 7) = (Scripted.header os).toList.map Scripted.tlsProgram ∧
      (loads b).filter (·.segment.kind == indexKind) =
        (ScriptFrames.index os).toList.map ScriptFrames.program := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i im ready
  obtain ⟨_,p,frames,src,plan,⟨layout,tags,tls,index⟩,_,rfl⟩ := prepared ready
  obtain ⟨done,good⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨present,fields⟩ := (Bool.and_eq_true ..).mp done
  obtain ⟨mapped,verified⟩ := (Bool.and_eq_true ..).mp good
  have headers := readback (of_decide_eq_true present)
  exact ⟨_,_,_,p,src,plan,ready,of_decide_eq_true mapped,(validateAt_iff ..).mp fields,verified,
    layout,tags,headers,by rw [headers]; exact tls,by rw [headers]; exact index⟩

/-- An external image needs both the independent runtime certificate
and a valid declared table for the measured script. -/
theorem audited {r : Request} {stripped : Bool} (ok : audit s r b stripped = .ok ()) :
    ∃ (c : Frames.Audit.Accepted r b) (u : Spec) (xs : List Span),
      recover s (Frames.Audit.Script.measured c.input.reserved c.verified.regions) b = .ok (u,xs) ∧
      u.decls = s.decls ∧ Assigned u xs ∧ (matchesTable u xs b ∨ matchesTable u (xs.map omitTbss) b) := by
  unfold audit at ok
  obtain ⟨c,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨⟨u,xs⟩,found,ok⟩ := bind_read ok
  obtain ⟨_,assigned,last⟩ := bind_read ok
  exact ⟨c,u,xs,found,(recovered found).1,of_decide_eq_true (checked assigned),
    (Bool.or_eq_true ..).mp (checked last)⟩

end LinkReference.ScriptPhdr.Metadata
