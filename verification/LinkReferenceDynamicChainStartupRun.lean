import LinkReferenceDynamicChainEffects

/-! Every terminating run consumes the exact startup sequence. Loader
events are separate from application calls and cannot be supplied by a
decoded instruction. -/
namespace LinkReference.Dynamic.Compare.Chain.Startup
open Relr.Dynamic Relr.Elf

variable {src : Source} {files : List Source} {g : Loaded src files} {m : View g}
  {c : Cpu g} {change : Change g}

def phases (pending : List (Launch g)) :=
  pending.flatMap fun a => [Phase.enter a.key, Phase.leave]

def remaining (c : Cpu g) :=
  (if c.resume.isSome then [Phase.leave] else []) ++ phases c.pending

def Progress (c : Cpu g) : Change g → Prop
  | .halt _ => remaining c = []
  | .more es t => remaining c = es.filterMap Event.phase ++ remaining t

private theorem ordinaryProgress {bytes} (ready : c.resume = none → c.pending = [])
    (ok : regular m c bytes = .ok change) : Progress c change := by
  unfold regular at ok
  obtain ⟨a,_,ok⟩ := Dir.bound ok
  cases a with
  | halt n =>
    obtain ⟨_,test,done⟩ := Dir.bound ok
    cases done
    unfold need at test
    split at test <;> try contradiction
    rename_i h
    have main := Option.isNone_iff_eq_none.mp h
    simp [Progress,remaining,main,ready main,phases]
  | more xs t =>
    obtain ⟨_,test,done⟩ := Dir.bound ok
    cases done
    unfold need at test
    split at test <;> try contradiction
    rename_i h
    simp [Progress,remaining,List.isEmpty_iff.mp h]

theorem executeProgress (ok : execute m c = .ok change) : Progress c change := by
  unfold execute at ok
  cases active : c.resume with
  | none =>
    cases pending : c.pending with
    | nil =>
      simp only [active,pending,Option.isNone_none,ite_true] at ok
      obtain ⟨_,_,ok⟩ := Dir.bound ok
      exact ordinaryProgress (fun _ => pending) ok
    | cons a rest =>
      simp only [active,pending,Option.isNone_none,ite_true] at ok
      cases ok
      simp [Progress,remaining,active,pending,Event.phase,phases]
  | some root =>
    simp only [active,Option.isNone_some,Bool.false_eq_true,ite_false] at ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    split at ok
    · obtain ⟨_,_,done⟩ := Dir.bound ok
      cases done
      simp [Progress,remaining,active,Event.phase]
    exact ordinaryProgress (by simp [active]) ok

theorem stepProgress (ok : step m c = .ok change) : Progress c change := by
  unfold step at ok
  obtain ⟨a,exec,ok⟩ := Dir.bound ok
  have progress := executeProgress exec
  cases a with
  | halt => cases ok; exact progress
  | more =>
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    exact progress

/-- The first instruction of a callback starts at the selected physical
target with the application's complete write history and no inherited
register values or private frames. -/
theorem dispatch {a : Launch g} {rest} (idle : c.resume = none) (ready : c.pending = a::rest)
    (h : History g) :
    step (live g h) c = .ok (.more [.startup (.enter a.key)]
      {frame := ⟨a.area,a.pc,0⟩,pending := rest,resume := some c.frame,
       labels := c.labels,heap := c.heap}) := by
  simp [step,execute,idle,ready,bind,Except.bind,pure,Except.pure,updates,Event.edits,commit]

theorem consumed {es n} (ran : Run g c es n) :
    es.filterMap Event.phase = remaining c := by
  induction ran with
  | halt last => exact (stepProgress (last (fun _ => []))).symm
  | next one _ ih =>
    rw [List.filterMap_append,ih]
    exact (stepProgress (one (fun _ => []))).symm

end LinkReference.Dynamic.Compare.Chain.Startup
