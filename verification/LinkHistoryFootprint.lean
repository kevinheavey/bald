import LinkHistoryAgreement

/-! Relate each individual byte of a current physical field to the
production pre-store requests. A change in destination alone need
not induce a store if the displacement is still the same. Conversely,
a stale byte at the new offset needs a specific final store there. -/
namespace LinkHistoryNative
open LinkPlan LinkLayout LinkObjects Relr.Store Relr.Elf

variable {last v r record k p notes cache side file}
  (c : Publication last v r record k p notes cache side file)

def Publication.Fields (fs : List Field) :=
  (c.seen = .published file ∧ fs = plan c.job.source c.actual.layout (oracle c.job.source.input)) ∨
  (c.seen = .forwarded file ∧ ∃ t, Forward.Checked c.job c.actual.layout file t ∧
    fs = (Forward.physical c.job c.actual.layout file t).fields)

theorem Publication.fields :
    ∃ fs, c.Fields fs ∧ Valid ⟨file.size,fs,bytes file⟩ := by
  have h := c.physical
  rcases c.current with direct | via
  · rw [direct] at h
    obtain ⟨data,size⟩ := h
    refine ⟨c.actual.image.fields,.inl ⟨direct,c.agreement.first.fields⟩,?_⟩
    rw [← data,← size]
    exact c.agreement.first.valid
  · rw [via] at h
    obtain ⟨t,checked,_⟩ := h
    exact ⟨_,.inr ⟨via,t,checked,rfl⟩,checked.1⟩

def Supplies (before : Relr.Store.File) (ws : List Write) (f : Field) : Prop :=
  ∀ (i : Nat) (bound : i < f.write.bytes.length),
    match (events (f.file+i) ws).getLast? with
    | some x => x = f.write.bytes[i]
    | none => before (f.file+i) = f.write.bytes[i]

theorem supplies_iff (before : Relr.Store.File) (ws : List Write) (f : Field) :
    Supplies before ws f ↔ Holds (queue before ws) f := by
  have eq : ∀ i (bound : i < f.write.bytes.length),
      (match (events (f.file+i) ws).getLast? with
       | some x => x = f.write.bytes[i]
       | none => before (f.file+i) = f.write.bytes[i]) ↔
      queue before ws (f.file+i) = f.write.bytes[i] := by
    intro i bound
    rw [last_byte]
    cases (events (f.file+i) ws).getLast? <;> rfl
  constructor
  · intro h
    apply List.ext_getElem (by rw [read_length,Field.length])
    intro i hi bound
    rw [read_at]
    exact (eq _ bound).mp (h _ bound)
  · intro h i bound
    apply (eq _ bound).mpr
    have value := congrArg (fun xs : List Nat => xs[i]?) h
    rw [List.getElem?_eq_getElem (by rw [read_length]; simpa using bound),
      List.getElem?_eq_getElem bound,read_at] at value
    exact Option.some.inj value

/-- Includes literals, retained jump opcode and displacement, and
redirected uses. No Rust-to-Lean match of write boundaries, field
ordering or counts is required. A null hit must satisfy all fields
from the preceding bytes with an empty queue. -/
theorem Publication.stores (fast : k.warm) :
    ∃ old ws fs, last = some old ∧ c.Fields fs ∧
      ((k = .nullHit ∧ ws = [] ∧ file = old) ∨
       (∃ data, p = .patch old data ∧ LinkPatch.program data old.size = .ok ws) ∨
       (∃ data, p = .replace (LinkDelta.resize old file.size) data ∧
         LinkStores.decode data file.size = .ok ws)) ∧
      bytes file = queue (bytes (LinkDelta.resize old file.size)) ws ∧
      ∀ f ∈ fs, Supplies (bytes (LinkDelta.resize old file.size)) ws f := by
  obtain ⟨old,ws,h,which,_,bytesEq⟩ := c.writes.fast fast
  obtain ⟨fs,fields,ok⟩ := c.fields
  refine ⟨old,ws,fs,h,fields,?_,bytesEq,?_⟩
  · rcases which with ⟨_,hit,empty,e⟩ | ⟨data,ops,_,program,_⟩ | ⟨data,ops,_,program⟩
    · exact .inl ⟨hit,empty,e.symm⟩
    · exact .inr (.inl ⟨data,ops,program⟩)
    · exact .inr (.inr ⟨data,ops,program⟩)
  intro f m
  rw [supplies_iff,← bytesEq]
  exact ok.2 f m

end LinkHistoryNative
