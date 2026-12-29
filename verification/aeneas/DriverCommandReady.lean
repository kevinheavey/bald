import DriverCommandReadyDefaults
import DriverProductionCommandFinish
import DriverAfterOptions

/-! Connect the original command driver to the canonical GNU call.
Only the intervening parse_options return is outside these fragments.
Show the continuation for either value of its cross-driver write.
The inactive native tokens and cursor of the command witness need not
be the empty vector and zero used by the production invocation. -/
namespace LinkReference.Equivalence.DriverCommandReady
open Aeneas Aeneas.Std Result bald_args
open DriverGnuDomain DriverProductionCommand CommandOptions
open DriverCommandReadyFront
open DriverOptionsFinish (PS Roots written finishOptions)
open DriverAfterOptions (before)
open BaldStageCommand (First parts settings)
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable {σ ε : Type} [Foreign σ] {disk : CoreLink.Files}
  {strip : Bool} {paths : List String} {line : Slice Str}
  {s t : PS σ} {n : Usize} {b : Bald σ}

/-- Expose the gap at the parser return without using the unverified
parse_options caller. The flag is invisible to both settings projections. -/
def reply (t : PS σ) (flag : Bool) : PS σ :=
  {t with common.cross_driver_options := flag}

def finalState (t : PS σ) (flag : Bool) := written (reply t flag)

private theorem settle (front : FrontCalls σ)
    (requests : ∃ names, t.elf_link.reports = reports names)
    (hidden : t.common.args.no_warnings = false) (fatal : t.common.args.fatal_warnings = false)
    (starts : t.elf_layout.args.control.short_segment_starts.val = [none,none,none])
    (exports : t.elf_dynamic.exports = alloc.vec.Vec.new _) :
    frontWith front t = some ([],.ok t) := by
  obtain ⟨names,eq⟩ := requests
  have unchanged : settleReports { reports names with traced := alloc.vec.Vec.new _ }
      t.diagnostics.args = t.diagnostics.args := by simp [settleReports,reports]
  simp only [frontWith,eq,hidden,fatal,unchanged]
  simp [reports,DriverCommandReadyFront.sections,starts,finishFront,exports]
  change {t with elf_link.reports := reports names, elf_dynamic.exports := alloc.vec.Vec.new _} = t
  rw [← eq,← exports]

variable (front : FrontCalls σ) (roots : Roots) (error : PS σ → Bool → Bool → Str → ε)

/-- Match the actual non-input writes, including the choice of -s, on
the two calls. The different native fields stay in their own states. -/
theorem reconcile {w} (domain : Domain disk (argv strip paths))
    (first : First s w)
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (read : BaldStageCommand.ReadAll line s w b)
    (ran : bald_args_plain.words.start s (before σ) line = ok (n,t)) :
    frontWith front t = some ([],.ok t) ∧
    ∀ flag, let final := finalState t flag
      DriverAfterOptions.linked (reply t flag) 0 = ok (.call (reply t flag) false true) ∧
      finishOptions roots error (reply t flag) false true = ok (.Ok (),final) ∧
      CommandEnd.Ready final b ∧
      CommandAsked.asked (parts final) = CommandAsked.asked b := by
  obtain ⟨_,u,other,_,rfl⟩ := read
  have start : First s (before σ) := ⟨first.fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ld := (BaldStageCommand.starts start (k := 0) (m := 0)
    ⟨by scalar_tac,by scalar_tac⟩).1.elf
  obtain ⟨_,_,sections,targets,called,startup,events,dirs⟩ := noScript start ran
  obtain ⟨_,left⟩ := shape domain start texts ran
  obtain ⟨_,right⟩ := shape domain first texts other
  have invoked : DriverProductionCommand.invoke s line = ok (n,t) := by
    simp only [DriverProductionCommand.invoke,(selected domain).2,bind_ok]
    exact ran
  have kept : Defaults t ∧ t.common.mode = .Gnu (.Executable false) ∧
      t.macho.ld64_syntax = false ∧ t.macho.output_option = none := by
    have old := defaults first
    have i := congrArg Bald.input left
    have m := congrArg Bald.macho left
    have c := congrArg Bald.common left
    have l := congrArg Bald.link left
    have y := congrArg Bald.layout left
    have d := congrArg Bald.dynamic left
    have o := congrArg Bald.optimization left
    dsimp only [parts] at i m c l y d o
    constructor
    · constructor
      · rw [l]; cases strip <;> exact old.requests
      · rw [c]; cases strip <;> exact old.hidden
      · rw [c]; cases strip <;> exact old.fatal
      · rw [y]; cases strip <;> exact old.starts
      · rw [c]; cases strip <;> exact old.thumb
      · rw [c]; cases strip <;> exact old.power
      · rw [o]; cases strip <;> exact old.metal
      · rw [o]; cases strip <;> exact old.format
      · rw [y]; cases strip <;> exact old.fragment
      · rw [d]; cases strip <;> exact old.exprs
      · rw [d]; cases strip <;> exact old.ordered
      · rw [d]; cases strip <;> exact old.aliases
      · rw [d]; cases strip <;> exact old.exports
      · rw [d]; cases strip <;> exact old.explicit
      · rw [m]; cases strip <;> exact old.roots
      · rw [i]; cases strip <;> exact old.dirs
      · rw [y]; cases strip <;> exact old.build
    · rw [c,m]; cases strip <;> exact ⟨rfl,ld.1,ld.2.1⟩
  obtain ⟨k,mode,syntaxOff,output⟩ := kept
  refine ⟨settle front k.requests k.hidden k.fatal k.starts k.exports,?_⟩
  intro flag
  have ordinary : DriverOptionsFinish.Ordinary (reply t flag) := ⟨k.roots,syntaxOff,output,k.dirs⟩
  have r : CommandEnd.Ready (finalState t flag) (parts t) := by
    have empty : (parts t).dynamic.exports.val = [] := congrArg (·.val) k.exports
    refine ⟨⟨⟨_,mode⟩,k.thumb,k.power,k.metal,k.fragment,k.exprs,k.ordered,k.aliases,k.format,
      sections,dirs,called,startup,events⟩,targets,?_,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · constructor <;> rfl
    · rw [empty]; simp; rfl
    · rw [CommandAsked.lists,empty]; exact k.explicit
  refine ⟨(DriverAfterOptions.direct domain first.fresh texts invoked (s := reply t flag) rfl).2.2.2,
    DriverOptionsFinish.success roots error false true ordinary mode,?_⟩
  have same : CommandAsked.asked (parts (finalState t flag)) = CommandAsked.asked (parts t) := rfl
  rw [same,right,left]
  rw [left] at r
  cases strip <;>
    exact ⟨⟨r.simple,r.targets,{r.kept with },r.z,r.reports,r.undefined,r.values,r.explicit,
      r.build,r.mode,r.soname,r.entry,r.init,r.paths,r.base,r.fatal,r.hidden⟩,rfl⟩

/-- Start the production reader and the command comparison on the same
slice. Preserve the original driver and its search and script semantics. -/
theorem handoff (d : CommandClaim.Driver σ) (domain : Domain disk (argv strip paths))
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths)) :
    ∃ b n t, CommandClaim.Took d disk (argv strip paths) b [] ∧
      Carries (scanned strip paths) b ∧
      bald_args_plain.words.start d.first (before σ) line = ok (n,t) ∧ n.val = line.val.length ∧
      frontWith front t = some ([],.ok t) ∧
      ∀ flag, let final := finalState t flag
        DriverAfterOptions.linked (reply t flag) 0 = ok (.call (reply t flag) false true) ∧
        finishOptions roots error (reply t flag) false true = ok (.Ok (),final) ∧
        CommandEnd.Ready final b ∧
        CommandAsked.read d disk (argv strip paths) = some (CommandAsked.asked (parts final)) ∧
        CommandAsked.asked (parts final) = CommandAsked.asked b ∧
        settings (parts final) (argv strip paths) = projected strip paths := by
  have start : First d.first (before σ) := ⟨d.start.fresh,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,⟨n,t,ran,full,rfl⟩,c⟩ := consume domain texts start
  obtain ⟨b,taken,carried,seen,_⟩ := DriverProductionCommand.read d domain
  obtain ⟨_,_,expanded,words,read⟩ := taken.read
  have plain := congrArg (fun x : CoreLink.Snapshot (List String) => x.run disk)
    (expandPlain .gnu 15 (responseFree domain))
  cases expanded.symm.trans plain
  cases Slice.eq_iff _ _ |>.mpr (CommandClaim.line_unique words texts)
  obtain ⟨settled,after⟩ := reconcile front roots error domain d.start texts read ran
  refine ⟨b,n,t,taken,carried,ran,full,settled,fun flag => ?_⟩
  obtain ⟨edge,done,ready,same⟩ := after flag
  exact ⟨edge,done,ready,by rw [same]; exact seen,same,projection (b := parts t) c⟩

#print axioms handoff
#print axioms reconcile
end LinkReference.Equivalence.DriverCommandReady
