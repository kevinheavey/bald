import DriverNoInterpreter
import LinkReferenceSystemOrigin

/-! Follow a static job through settings, input-dependent option changes,
name resolution and collection, up to the selection used by Means. -/
namespace DriverNoInterpreter
open SystemLink SystemLink.Meaning LinkReference.System
open CoreLink (Snapshot Files bind_ok)

variable {j : LinkReference.Command.Job} {disk : Files} {o : Options} {inputs : List Input}

set_option maxHeartbeats 1200000 in
theorem settings_static {m text} (kind : j.kind = .executable)
    (ok : (settings j m text : Snapshot _).run disk = .ok o) : o.static = true := by
  unfold settings at ok
  extract_lets -underBinder at ok
  rename_i scriptText start
  generalize scriptText = raw at ok
  split at ok
  all_goals
    obtain ⟨_,_,ok⟩ := snap_ok.mp ok
    unfold start at ok
    iterate 7
      extract_lets -underBinder at ok
      rename_i next
      split at ok
      · obtain ⟨_,failed,_⟩ := snap_ok.mp ok
        cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
      unfold next at ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := snap_ok.mp ok
    dsimp only at ok
    iterate 2
      split at ok
      · obtain ⟨_,failed,_⟩ := snap_ok.mp ok
        cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
    cases Except.ok.inj ok
    simp [Options.static,kind]

private theorem pulled (static : o.static = true) {next}
    (ok : pulling j o inputs = .ok next) : next.static = true := by
  unfold pulling at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  split at ok
  · cases ok; exact static
  · cases ok
    split <;> exact static

private theorem exported (static : o.static = true) {next}
    (ok : exporting j o inputs = .ok next) : next.static = true := by
  unfold exporting at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact static
  · cases ok; exact static

private theorem opened_static {src} (kind : j.kind = .executable)
    (ok : (opened j : Snapshot _).run disk = .ok (src,o,inputs)) : o.static = true := by
  unfold opened at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,set,ok⟩ := snap_ok.mp ok
  have static := settings_static (by unfold yielding; split <;> exact kind) set
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  split at ok
  · obtain ⟨_,failed,_⟩ := snap_ok.mp ok
    cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,edit,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  obtain ⟨_,pull,edited⟩ := bind_ok.mp (lift_ok.mp edit)
  exact exported (pulled static pull) edited

/-- Resolution can drop an interpreter, but cannot introduce one. -/
private theorem settled {fate index} (static : o.static = true)
    (ok : settleNames o inputs = .ok (fate,index)) : fate.options.static = true := by
  have loader (r : Resolved) : o.loader r = o.interp := by
    have none_ := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp static).2
    simp [Options.loader,none_]
  unfold settleNames at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  simp only [loader]
  unfold Fate.make
  split
  · simp only [Id.run_bind]
    split <;> exact static
  · exact static

theorem program_static {p : Selection} (kind : j.kind = .executable)
    (ok : (program j : Snapshot _).run disk = .ok p) : p.options.static = true := by
  unfold program at ok
  obtain ⟨⟨_,_,_⟩,first,ok⟩ := snap_ok.mp ok
  obtain ⟨_,info,ok⟩ := bind_ok.mp (lift_ok.mp ok)
  obtain ⟨⟨_,_⟩,names,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨last,_⟩,trimmed,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨_,kept⟩ := (trim_exact trimmed).2
  change last.options.static = true
  rw [kept.options]
  refine settled ?_ names
  have static := opened_static kind first
  unfold informed at info
  dsimp only at info
  split at info <;> obtain ⟨_,_,info⟩ := bind_ok.mp info <;> cases info <;>
    exact static

theorem program_launch {p : Selection} {b range f} (extra : List Section) (w : Places)
    (kind : j.kind = .executable) (chosen : (program j : Snapshot _).run disk = .ok p)
    (read : File.open b range = .ok f) (exec : Relr.Elf.number b 16 2 = 2) (absent : NoInterp b) :
    Launch ⟨p.grown extra,w,f⟩ :=
  launch (program_static (p := p) kind chosen) read exec absent

end DriverNoInterpreter
