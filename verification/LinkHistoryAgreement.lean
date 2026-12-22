import LinkHistoryNative

/-! Compose the pre-store execution, observed producer and commit,
physical ELF validation and fresh runtime link for the same command.
The post-commit snapshot is never an operand of a fast producer. -/
namespace LinkHistoryNative
open LinkPlan LinkObjects LinkReference LinkObjects.Production Relr.Elf
open LinkObjects.Observed (Kind Plan Matches Produced)
open LinkHistoryReference (Physical Command)

structure Publication (last : Option ByteArray) (v : Invocation) (r : LinkInputs.Report)
    (record : Observed.Record) (k : Kind) (p : Plan) (notes : List String)
    (cache side file : ByteArray) where
  job : Job
  seen : Seen
  actual : Output
  fresh : ByteArray
  reference : Output
  cmd : LinkConfig.Command
  request : Request
  parsed : LinkConfig.parse v.args = .ok cmd
  captured : v.inputs cmd = .ok r.source
  input : r.source.read = .ok job
  matched : Matches record k v r job.source.input
  branch : k.calls.answer = LinkDispatch.policy k.calls.lazyAttempt k.calls.replacement
    k.calls.verdict k.calls.mapResult
  trace : .publish ∈ k.calls.complete ∧ .rollback ∉ k.calls.runtime ∧
    k.calls.commit = [.publish,.ok,.clear,.success]
  writes : Produced last k p file
  current : seen = .published file ∨ seen = .forwarded file
  deps : dependencies v notes = .ok ()
  placement : Placement.Certified v job actual.layout file cache side
  frames : Unwind.Certified (r.source.regular ++ r.source.archive) job actual.layout file
  readRequest : LinkHistoryReference.request v = .ok request
  linked : Runtime.link request = .ok fresh
  valid : Runtime.check request fresh
  placed : placements job fresh = .ok reference.layout
  bytesEq : reference.image.bytes = bytes fresh
  sizeEq : reference.image.size = fresh.size
  compact : Unwind.Certified (r.source.regular ++ r.source.archive) job reference.layout fresh true
  agreement : Agree job.source actual reference
  physical : Physical job seen actual reference
  policy : ∀ (st : State) (extra : Cache),
    let rev : Revision := ⟨job.source,actual.layout,file.size,actual.layout,file.size,
      record.route != "full",extra⟩
    let next := LinkComdat.stepMir st rev
    next.1 = (if record.route == "full" then .full else .patch) ∧
    Agree job.source next.2.out reference ∧
    ∀ row ∈ next.2.cache, usable job.source.input row.key row

/-- In particular one can start the independent incremental ELF writer
from these very same prior bytes, with a completely unrelated cache. -/
theorem Publication.repair {last v r record k p notes cache side file}
    (c : Publication last v r record k p notes cache side file) (rows extra : Cache) :
    let s : LinkDelta.State Cache := ⟨last,rows⟩
    ∃ u, LinkHistoryReference.repair s ⟨v,extra⟩ = .ok u ∧ u.file = c.fresh ∧
      u.patch.run s.input = some c.fresh := by
  apply LinkDelta.success LinkHistoryReference.exact_repair
  simp only [LinkHistoryReference.fresh,c.readRequest,Bind.bind,Except.bind,c.linked]

private theorem physical {v : Invocation} {a : Driver.Approval v} {e : Evidence}
    (c : Checked a e) {ref : Output} (ok : Correct c.job.source ref) :
    ∃ x seen, (seen = Seen.published a.file ∨ seen = Seen.forwarded a.file) ∧
      x.layout = c.proposal ∧ Agree c.job.source x ref ∧ Physical c.job seen x ref := by
  rcases c.file.1 with direct | forward
  · obtain ⟨j,o,_,read,pl,data,size,cert,_⟩ := direct
    have eq : c.job = j := Except.ok.inj (c.read.symm.trans read)
    subst j
    exact ⟨o,.published a.file,.inl rfl,Except.ok.inj (pl.symm.trans c.placed),
      agree cert ok,data,size⟩
  · obtain ⟨j,o,w,read,pl,_,cert,via,_⟩ := forward
    have eq : c.job = j := Except.ok.inj (c.read.symm.trans read)
    subst j
    exact ⟨o,.forwarded a.file,.inr rfl,Except.ok.inj (pl.symm.trans c.placed),
      agree cert ok,w,via,via.observations_eq ok⟩

def Compared (last : Option ByteArray) (s : Sample) (k : Kind) : Prop :=
  match s.outcome with
  | .published p notes cache side file =>
    Nonempty (Publication last s.invocation s.report s.record k p notes cache side file)
  | .rejected before after =>
    last = some before ∧ before = after ∧
    .rollback ∈ k.calls.runtime ∧ .abandon ∈ k.calls.runtime ∧
    (∃ i parts, decode s.report.source.regular s.report.source.archive s.report.source.setting =
      .ok (i,parts) ∧ ¬ LinkResolve.Sound i) ∧
    ∃ request, LinkHistoryReference.request s.invocation = .ok request ∧
      Runtime.link request = .error "unresolved symbol or duplicate definition"

theorem Verified.compared {last : Option ByteArray} {s : Sample} {k : Kind}
    (h : Verified last s k) : Compared last s k := by
  cases h with
  | @publication v r record p notes cache side k a c fresh matched ok made cmp =>
    obtain ⟨b,built,rest⟩ := bind_read cmp
    obtain ⟨ref,audit,rest⟩ := bind_read rest
    obtain ⟨_,frames,_⟩ := bind_read rest
    obtain ⟨req,decoded,linked⟩ := bind_read built
    obtain ⟨placed,data,size,valid⟩ := audited audit
    obtain ⟨out,seen,current,same,agreement,actual⟩ := physical c valid
    obtain ⟨cmd,parsed,_,_,_,_,captured⟩ := LinkInputs.exact_source c.inputs
    have done : k.calls.runtime.getLast? = some .success := by
      cases k <;> first | rfl | contradiction
    obtain ⟨call,noRollback,_,pub,_,commit⟩ := k.calls.success done
    refine ⟨⟨c.job,seen,out,b,ref,cmd,req,parsed,captured,c.read,matched,
      (k.calls.producer call).1,⟨pub,noRollback,commit⟩,made,current,c.deps,
      by rw [same]; exact c.metadata,by rw [same]; exact c.file.2,decoded,linked,
      Runtime.link_correct linked,placed,data,size,Unwind.audit_sound frames,agreement,actual,?_⟩⟩
    intro st extra
    rw [same]
    obtain ⟨_,_,_,route,correct,usable,_⟩ := Observed.success c matched ok st extra
    exact ⟨route,agree correct valid,usable⟩
  | rejection matched route inputs parsed kept prev denied =>
    obtain ⟨_,_,rb,ab,same,invalid⟩ := Observed.refusal matched route inputs parsed kept
    obtain ⟨req,read,err⟩ := bind_read denied
    refine ⟨prev,same,rb,ab,⟨_,_,parsed,invalid⟩,req,read,?_⟩
    split at err <;> first | assumption | contradiction

theorem every_edit {initial final : Option ByteArray} {pre post : List Sample} {s : Sample}
    (ok : replay initial (pre ++ s :: post) = .ok final) :
    ∃ k, Compared (pre.foldl advance initial) s k := by
  obtain ⟨k,h⟩ := at_edit ok
  exact ⟨k,h.compared⟩

end LinkHistoryNative
