import LinkReferenceRefinement
import LinkHistoryFootprint

/-! Relate the bytes in the two files to the *operands* used by the
translated Rust writers. A retained jump changes the address that calls
of its winning definition use. All other targets use their own layout. -/
namespace LinkHistoryNative
open LinkPlan LinkLayout LinkResolve LinkObjects LinkReference Relr.Elf Relr.Store

def destination (l : Layout) (a : Site) (via : Option Forward.Thunk) (d : Defn) :=
  match via with
  | some w => if (a.key = some Forward.name ∧ a.kind = Kind.plt32) ∧ w.winner = d then w.addr else targetFor l a.kind d
  | none => targetFor l a.kind d

def installed (j : Job) (l : Layout) (via : Option Forward.Thunk) (a : Site) :=
  match via with
  | some w => Forward.field j l w a
  | none => Forward.directField j l a

structure Validated (j : Job) (o : Output) (b : ByteArray) (via : Option Forward.Thunk) : Prop where
  correct : Correct j.source o
  jump : ∀ w, via = some w → Forward.Checked j o.layout b w
  fields : ∀ a ∈ Forward.usesOf j, let f := installed j o.layout via a
    f.fits b.size ∧ Holds (bytes b) f

variable {j : Job} {o : Output} {b : ByteArray} {via : Option Forward.Thunk}
  {a : Site} {key : Nat} {os : List Object}

theorem direct (ok : Correct j.source o) (data : o.image.bytes = bytes b)
    (size : o.image.size = b.size) : Validated j o b none := by
  refine ⟨ok,by simp,?_⟩
  intro x mem
  rw [← data,← size]
  exact ⟨ok.valid.1.1 _ (ok.field mem),ok.valid.2 _ (ok.field mem)⟩

theorem forwarded {w} (ok : Correct j.source o) (checked : Forward.Checked j o.layout b w) :
    Validated j o b (some w) := by
  refine ⟨ok,by intro t e; cases e; exact checked,?_⟩
  intro x mem
  have field := Forward.member o.layout b w mem
  exact ⟨checked.1.1.1 _ field,checked.1.2 _ field⟩

private theorem field_eq (h : Validated j o b via) (named : a.key = some key) (n : Nat) :
    (operand o.layout n a).field
      (((oracle j.source.input key).map (destination o.layout a via)).getD 0) =
      installed j o.layout via a := by
  cases via with
  | none =>
    simp [operand,Operand.field,installed,Forward.directField,place,named]
    rfl
  | some w =>
    have win := (h.jump w rfl).2.1
    by_cases useTarget : key = Forward.name ∧ a.kind = Kind.plt32
    · obtain ⟨rfl,call⟩ := useTarget
      simp [operand,Operand.field,installed,Forward.field,Forward.directField,place,named,call,win,destination]
    · have addr : destination o.layout a (some w) = targetFor o.layout a.kind := by
        funext d
        simp only [destination,named,Option.some.injEq,useTarget,false_and,ite_false]
      simp [operand,Operand.field,installed,Forward.field,Forward.directField,place,named,useTarget,addr]

/-- The caller can supply any section buffer covering this operand.
The value comes from the ordered input definitions, including the weak
undefined case, independently of the contents of that buffer. -/
def Encoded (j : Job) (l : Layout) (b : ByteArray) (via : Option Forward.Thunk)
    (os : List Object) (a : Site) (key : Nat) :=
  let f := installed j l via a
  a.kind ≠ .literal ∧ Holds (bytes b) f ∧
  f.write.offset = (atId l a.owner).file + a.offset ∧ f.write.bytes.length = a.kind.form.width ∧
  ∀ n, a.offset + a.kind.form.width ≤ n →
    (operand l n a).relocate (ordered os key) (destination l a via) a.weakUndef =
      .resolved (some f.write)

theorem Validated.encoded (h : Validated j o b via) (trace : j.source.input.extraction os)
    (active : Active j.source os a) (named : a.key = some key) :
    Encoded j o.layout b via os a key := by
  have live := (active_iff trace a).mpr active
  obtain ⟨ordinary,weak⟩ := live_binding h.correct live named
  obtain ⟨fits,holds⟩ := h.fields a live
  have field := field_eq h named 0
  have kind : (installed j o.layout via a).kind = a.kind := congrArg Field.kind field.symm
  refine ⟨ordinary,holds,?_,?_,?_⟩
  · rw [← field]; rfl
  · rw [Field.length,← field]; rfl
  intro n enough
  let value := ((oracle j.source.input key).map (destination o.layout a via)).getD 0
  have unique : (spec (candidates j.source.input key)).collision = false := by
    have few := h.correct.resolved.1 key
    simp only [spec,decide_eq_false_iff_not]
    omega
  have encoded : (operand o.layout n a).encode value = some (installed j o.layout via a).write := by
    have admit := ((Bool.and_eq_true _ _).mp fits).2
    rw [kind] at admit
    simp only [Operand.encode,show (operand o.layout n a).field value = _ from field_eq h named n]
    change (if a.kind.form.admit _ && decide (a.offset + (installed j o.layout via a).width ≤ n)
      then _ else _) = _
    simp [admit,Field.width,kind,enough]
  have win : (spec (candidates j.source.input key)).winner = oracle j.source.input key := rfl
  rw [Operand.relocate,← ordered_eq (i := j.source.input) trace,unique,win]
  cases found : oracle j.source.input key with
  | none =>
    simp only [value,found,Option.map_none,Option.getD_none] at encoded
    simp [weak found,encoded]
  | some d =>
    simp only [value,found,Option.map_some,Option.getD_some] at encoded
    simp [encoded]

variable {last v r record k p notes cache side file}
  (c : Publication last v r record k p notes cache side file)

/-- Use one effective object order for every relocation of the Rust
publication and the fresh executable, even across different layouts. -/
theorem Publication.operands :
    ∃ os via, c.job.source.input.extraction os ∧ Admissible os ∧
      (via = none ∧ c.seen = .published file ∨
        ∃ w, via = some w ∧ c.seen = .forwarded file ∧
          Forward.Checked c.job c.actual.layout file w) ∧
      ∀ x key, Active c.job.source os x → x.key = some key →
        Encoded c.job c.actual.layout file via os x key ∧
        Encoded c.job c.reference.layout c.fresh none os x key := by
  obtain ⟨os,trace,legal⟩ :=
    (accepted_exact _).mp ((valid_exact _).mpr c.agreement.first.resolved)
  have fresh := direct (j := c.job) c.agreement.second c.bytesEq c.sizeEq
  have physical := c.physical
  rcases c.current with pub | retained
  · rw [pub] at physical
    obtain ⟨data,size⟩ := physical
    have actual := direct (j := c.job) c.agreement.first data size
    exact ⟨os,none,trace,legal,.inl ⟨rfl,pub⟩,fun _ _ live named =>
      ⟨actual.encoded trace live named,fresh.encoded trace live named⟩⟩
  · rw [retained] at physical
    obtain ⟨w,checked,_⟩ := physical
    have actual := forwarded c.agreement.first checked
    exact ⟨os,some w,trace,legal,.inr ⟨w,rfl,retained,checked⟩,fun _ _ live named =>
      ⟨actual.encoded trace live named,fresh.encoded trace live named⟩⟩

end LinkHistoryNative
