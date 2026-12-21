import LinkInvocation
import LinkReferenceAgreement
import LinkReferenceRuntimeImage

/-! Compare a publication with a fresh executable built from the captured
command. The reference gets the original archive, never the certificate's
member list, cache, placement or output. The history command requests
--eh-frame-hdr. Read both physical unwind indexes against the same live
input ranges, using each file's own recovered placement. -/
namespace LinkHistoryReference
open LinkObjects LinkPlan LinkLayout LinkReference LinkResolve Relr.Elf

def request (v : Invocation) : ResultOf Request := do
  let cmd ← LinkConfig.parse v.args
  let regular ← cmd.regular.mapM v.file
  let archives ← cmd.archive.toList.mapM v.file
  let setting ← cmd.resolve (← cmd.script.mapM v.file)
  return {regular, archives := archives.map Archive.regular, gc := cmd.gc, options := .legacy setting}

def fresh (v : Invocation) : ResultOf ByteArray := do
  Runtime.link (← request v)

def comparePublication (v : Invocation) (objects : List ByteArray) (j : Job)
    (out : Output) : ResultOf ByteArray := do
  let b ← fresh v
  let ref ← audit j [] b
  need (observations out == observations ref) "publication differs from fresh Lean link"
  Unwind.audit objects j ref.layout b true
  return b

def refusal (v : Invocation) : ResultOf Unit := do
  let r ← request v
  match Runtime.link r with
  | .error "unresolved symbol or duplicate definition" => .ok ()
  | .error reason => .error s!"unexpected Lean refusal: {reason}"
  | .ok _ => .error "fresh Lean link succeeded on rejected revision"

/-- The failure must come from resolution. A parse error or failed
layout cannot justify keeping the previous executable. -/
theorem rejected {record : Record} {a : Attempt} {c next : Cache}
    {before after : ByteArray} (decoded : record.decode = .ok a)
    (seen : record.seen = .rejected before after)
    (accepted : accept c a = .ok (next,none))
    (pass : refusal record.invocation = .ok ()) :
    before = after ∧ ∃ r, request record.invocation = .ok r ∧
      Runtime.link r = .error "unresolved symbol or duplicate definition" := by
  have cert := accept_sound accepted
  obtain ⟨_,_,rest⟩ := bind_read decoded
  obtain ⟨_,_,eq⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq] at eq
  subst a
  simp only [Certified,seen] at cert
  obtain ⟨r,h,err⟩ := bind_read pass
  refine ⟨cert.1,r,h,?_⟩
  split at err <;> first | assumption | contradiction

/-- In the forwarded case the public fields in the file, not just the
logical direct reconstruction, must agree with the fresh executable. -/
def Physical (j : Job) (seen : Seen) (out ref : Output) : Prop :=
  match seen with
  | .published b => out.image.bytes = bytes b ∧ out.image.size = b.size
  | .forwarded b => ∃ w, Forward.Checked j out.layout b w ∧
      (Forward.usesOf j).map (fun a => observe (Forward.physical j out.layout b w)
        (Forward.field j out.layout w a)) = observations ref
  | .rejected .. => False

theorem publication {record : Record} {a : Attempt} {c next : Cache} {j : Job}
    {out : Output} {b : ByteArray}
    (decoded : record.decode = .ok a)
    (accepted : accept c a = .ok (next,some (j,out)))
    (pass : comparePublication record.invocation (a.source.regular ++ a.source.archive) j out = .ok b) :
    ∃ cmd r ref, cmd.argv = record.invocation.args ∧
      record.invocation.inputs cmd = .ok a.source ∧ a.source.read = .ok j ∧
      request record.invocation = .ok r ∧ Runtime.link r = .ok b ∧ Runtime.check r b ∧
      placements j b = .ok ref.layout ∧ ref.image.bytes = bytes b ∧
      ref.image.size = b.size ∧
      Unwind.Certified (a.source.regular ++ a.source.archive) j ref.layout b true ∧
      Agree j.source out ref ∧ Physical j a.seen out ref := by
  obtain ⟨cmd,parsedCmd,rest⟩ := bind_read decoded
  obtain ⟨inputs,readInputs,eq⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq] at eq
  subst a
  obtain ⟨file,built,rest⟩ := bind_read pass
  obtain ⟨ref,checkedFile,rest⟩ := bind_read rest
  obtain ⟨_,_,rest⟩ := bind_read rest
  obtain ⟨_,frames,eq⟩ := bind_read rest
  change Except.ok (ε := String) file = .ok b at eq
  cases eq
  obtain ⟨r,parsed,linked⟩ := bind_read built
  obtain ⟨place,data,size,correct⟩ := audited checkedFile
  refine ⟨cmd,r,ref,LinkConfig.parse_exact parsedCmd,readInputs,?_⟩
  suffices inputs.read = .ok j ∧ Agree j.source out ref ∧ Physical j record.seen out ref from
    ⟨this.1,parsed,linked,Runtime.link_correct linked,place,data,size,Unwind.audit_sound frames,this.2⟩
  unfold accept at accepted
  dsimp only at accepted
  cases h : record.seen <;> rw [h] at accepted
  · obtain ⟨job,readJob,rest⟩ := bind_read accepted
    obtain ⟨o,ok,eq⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq,Option.some.injEq] at eq
    obtain ⟨_,rfl,rfl⟩ := eq
    obtain ⟨_,fileBytes,fileSize,cert⟩ := audited ok
    exact ⟨readJob,agree cert correct,fileBytes,fileSize⟩
  · obtain ⟨job,readJob,rest⟩ := bind_read accepted
    obtain ⟨o,ok,eq⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq,Option.some.injEq] at eq
    obtain ⟨_,rfl,rfl⟩ := eq
    obtain ⟨_,_,cert,w,physical⟩ := forward_sound ok
    exact ⟨readJob,agree cert correct,w,physical,physical.observations_eq correct⟩
  · obtain ⟨⟨_,_,_⟩,_,rest⟩ := bind_read accepted
    obtain ⟨_,_,eq⟩ := bind_read rest
    simp [pure,Except.pure] at eq

def callTarget (seen : Seen) (f : Field) : Option Int :=
  match seen with
  | .published b => some (destination ⟨b.size,[],bytes b⟩ f)
  | .forwarded b => (Forward.publicAddress b f).bind (Forward.followEntry b)
  | .rejected .. => none

def Reaches (j : Job) (seen : Seen) (out ref : Output) (site : Site) (d : Defn) : Prop :=
  callTarget seen (Forward.directField j out.layout site) = some (target out.layout d : Int) ∧
  destination ref.image (Forward.directField j ref.layout site) = target ref.layout d

/-- Read the caller in each physical file, following a retained entry
only in Bald. This also works for a weak winner before the edit. -/
theorem reaches {j : Job} {seen : Seen} {out ref : Output} {os : List Object}
    {site : Site} {defn : Defn}
    (same : Agree j.source out ref) (physical : Physical j seen out ref)
    (selected : j.source.input.extraction os) (live : Active j.source os site)
    (name : site.key = some Forward.name) (kind : site.kind = .plt32) (add : site.addend = -4)
    (chosen : Chosen (ordered os Forward.name) defn) :
    Reaches j seen out ref site defn := by
  have provided : ordered os Forward.name ≠ [] := by
    intro empty
    rw [empty,← winner_exact] at chosen
    contradiction
  obtain ⟨d,_,unique,warm,cold⟩ := same.targets os selected site _ live name (.inr provided)
  have eq := unique defn chosen
  subst d
  refine ⟨?_,cold.2.1 (.inr kind) add⟩
  cases seen with
  | rejected => contradiction
  | published b =>
    have call := warm.2.1 (.inr kind) add
    simp only [Physical] at physical
    unfold destination at call
    rw [physical.1] at call
    exact congrArg some call
  | forwarded b =>
    obtain ⟨w,checkedEntry,_⟩ := physical
    obtain ⟨winner,hit⟩ := checkedEntry.targets selected ((active_iff selected site).mpr live) name
    rw [unique _ winner] at hit
    exact hit

/-- The same live PLT32 use across an edit that appends a strong
definition to weak candidates. Every row returning the old winner
must miss, even if the caller and retained entry stay in place. -/
theorem promotion {old new : Job} {before after : Seen} {warm cold repaired fresh : Output}
    {os ns : List Object} {site : Site} {tail rest : List Defn} {original replacement : Defn}
    (first : Agree old.source warm cold) (prev : Physical old before warm cold)
    (second : Agree new.source repaired fresh) (next : Physical new after repaired fresh)
    (selected : old.source.input.extraction os) (edited : new.source.input.extraction ns)
    (live : Active old.source os site) (still : Active new.source ns site)
    (name : site.key = some Forward.name) (kind : site.kind = .plt32) (add : site.addend = -4)
    (head : ordered os Forward.name = original :: tail)
    (weak : ∀ d ∈ ordered os Forward.name, d.weak = true)
    (order : ordered ns Forward.name = ordered os Forward.name ++ replacement :: rest)
    (strong : replacement.weak = false) :
    Reaches old before warm cold site original ∧
    Reaches new after repaired fresh site replacement ∧
    ∀ row : Row, row.result = some original → usable new.source.input Forward.name row = false := by
  have chosen : Chosen (ordered ns Forward.name) replacement :=
    .inl ⟨strong,_,rest,order,fun d m => by simp [weak d m]⟩
  refine ⟨reaches first prev selected live name kind add (.inr ⟨weak,tail,head⟩),
    reaches second next edited still name kind add chosen,?_⟩
  intro row hit
  apply invalidate
  rw [hit, (lookup_ordered edited _ _).mpr chosen]
  intro eq
  have was := weak original (by simp [head])
  rw [Option.some.inj eq,strong] at was
  contradiction

end LinkHistoryReference
