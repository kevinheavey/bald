import LinkGuardDynamic

/-! A failed comparison has no effect on the prior providers. A native
success has a checked view of its own file and of a fresh link using
those providers. The alternative result has the exact fresh bytes. -/
namespace LinkGuardDynamic
open LinkDelta.Dynamic LinkReference.Dynamic
open LinkObjects.Observed (Produced)

variable {fs : Files} {b ref : ByteArray} {c : Command} {e : Proposal}

theorem View.linked (v : View fs b c ref) :
    rebuild fs c.edit = .ok ref := by
  cases v with
  | ordinary ready _ ok =>
    rw [Command.edit,Request.fresh_link,ready]
    exact ok.fresh
  | tls ready linked _ =>
    simp only [Command.edit,rebuild,LinkDelta.Dynamic.fresh,ready]
    exact linked

theorem accepted (hit : attempt fs e = .ok b) :
    Produced (fs e.dst) e.kind e.plan b ∧ ∃ ref, Nonempty (View fs b e.command ref) := by
  obtain ⟨file,made,rest⟩ := LinkObjects.bind_read hit
  obtain ⟨⟨ref,v⟩,_,done⟩ := LinkObjects.bind_read rest
  cases done
  exact ⟨LinkObjects.Observed.produced made,ref,⟨v⟩⟩

inductive Step (fs : Files) (e : Proposal) : Except String Image → Except String ByteArray → Prop where
  | refused (msg) : Step fs e (.error msg) (.error msg)
  | native {file fresh} (wrote : Produced (fs e.dst) e.kind e.plan file)
      (verified : View fs file e.command fresh) : Step fs e (.ok ⟨file,none⟩) (.ok fresh)
  | recovered {why} (miss : attempt fs e = .error why) (u : LinkDelta.Update (old fs e.command.edit))
      (wrote : update fs e.command.edit = .ok u) :
      Step fs e (.ok ⟨u.file,some (why,u.patch)⟩) (.ok u.file)

theorem correct (fs : Files) (e : Proposal) :
    Step fs e (repair fs e) (rebuild fs e.command.edit) := by
  rw [repair]
  cases h : attempt fs e with
  | ok file =>
    obtain ⟨made,_,⟨v⟩⟩ := accepted h
    rw [v.linked]
    exact .native made v
  | error why =>
    rw [← writers]
    unfold incremental LinkDelta.result
    cases made : update fs e.command.edit with
    | error msg => exact .refused msg
    | ok u => exact .recovered h u made

theorem error_iff {msg : String} :
    repair fs e = .error msg ↔ rebuild fs e.command.edit = .error msg := by
  have rel := correct fs e
  generalize repair fs e = a at rel ⊢
  generalize rebuild fs e.command.edit = b at rel ⊢
  cases rel <;> simp

/-- Includes exact rollback on a refusal and preservation of every
other destination on either kind of successful update. -/
theorem unrelated (fs : Files) (e : Proposal) (i : Nat) (other : i ≠ e.dst) :
    next fs e (repair fs e) i = fs i := by
  cases repair fs e <;> simp [next,Except.map,publish,install,other]

theorem refused {msg} (err : rebuild fs e.command.edit = .error msg) :
    next fs e (repair fs e) = fs := by
  rw [error_iff.mpr err]
  rfl

theorem recovered {why p} (ran : repair fs e = .ok ⟨b,some (why,p)⟩) :
    attempt fs e = .error why ∧ p.run ((fs e.dst).getD ByteArray.empty) = some b ∧
    rebuild fs e.command.edit = .ok b ∧
    ∃ t, e.command.edit.prepare fs = .ok t ∧ t.layout.build = some b ∧
      (∃ a, t.check b = .ok a) ∧
      (p.writes = [] ↔ b = LinkDelta.resize (old fs e.command.edit).input t.layout.size) := by
  have rel := correct fs e
  rw [ran] at rel
  generalize eq : rebuild fs e.command.edit = a at rel
  cases rel with
  | recovered miss u wrote =>
    obtain ⟨v,updated,_,_,built⟩ := installed fs e.command.edit eq
    cases Except.ok.inj (updated.symm.trans wrote)
    exact ⟨miss,u.wrote,rfl,built⟩

end LinkGuardDynamic
