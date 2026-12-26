import LinkReferenceInvocation
import LinkReferenceCommand

/-! The same ELF command for the reference, the system claim and its checks. Select the
personality before parsing even the first option, without inserting an option into Job.given. -/
namespace LinkReference.Invocation
open CoreLink (Disk)
open Command

/-- Job.given records canonical names in command order, including -( and -). An option
operand that looks like a bracket does not count. GNU accepts nesting. -/
private def nested : Bool → List String → Bool
  | _,[] => false
  | inside,"--start-group"::xs => inside || nested true xs
  | _,"--end-group"::xs => nested false xs
  | inside,_::xs => nested inside xs

def interpret [Disk m] (inv : Invocation) (args : List String) : m State :=
  match inv with
  | .gnu => Command.interpret args
  | .driver _ => do
    let (profile,rest) ← Disk.lift (inv.select args)
    let words ← CoreLink.Command.expand profile.style 16 rest
    let initial := if profile.lld then
      (defaults.options fun o => {o with flavor := some .lld, archiveMode := .lazy}).loading ({· with strictVersions := true})
      else defaults
    let s ← Disk.lift (parse initial words >>= State.finish)
    if s.job.given.contains "--flavor" then Disk.fail "--flavor must be the first option and may only be specified once"
    if profile.lld && nested false s.job.given then Disk.fail "nested --start-group"
    absent s.separate
    return s

/-- The original specialization excludes LLD even if selected within a reference command.
For a raw invocation the selected program fixes the semantics. -/
def agrees (inv : Invocation) (args : List String) (j : Job) : Bool :=
  match inv with
  | .gnu => j.options.flavor != some .lld
  | .driver _ => (inv.select args).toOption.any fun (p,_) => j.options.flavor == some (if p.lld then .lld else .gnu)

abbrev Matches (inv : Invocation) (args : List String) (j : Job) : Prop :=
  match inv with
  | .gnu => j.options.flavor ≠ some .lld
  | .driver _ => inv.agrees args j = true

theorem matches_iff (inv : Invocation) (args : List String) (j : Job) :
    inv.Matches args j ↔ inv.agrees args j = true := by
  cases inv with
  | gnu => simp [Matches,agrees]
  | driver => exact Iff.rfl

def link [Disk m] (inv : Invocation) (args : List String) : m ByteArray := do
  let j ← (← inv.interpret args).job.retained
  let p ← j.prepare
  return (← Disk.lift (p.build fixedBytes)).file

/-- Select a driver for a checker. Old calls with no program name keep their GNU interpretation. -/
def checker : List String → Invocation × List String
  | "--driver" :: name :: rest => (.driver name,rest)
  | args => (.gnu,args)

end LinkReference.Invocation
