import MachoLinkBald
import MachoLinkRelocCovers

/-! What a relocation needs to know of a symbol, in Bald's records.

The claim finds a symbol's address through the piece that defines it. Bald has a table for each kind of name (`Sense`) and one for places. `resolve_sense`
says that both agree, and `chosen_fits` that the cells and stubs which Bald gives out are what the claim lets a field use. -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning

/-- The definition is a thread-local descriptor. -/
def describes (l : Link) : Home → Bool
  | .inside f k _ => ((l.files[f]?).bind (·.sections[k]?)).any (·.type == 0x13)
  | _ => false

/-- What the claim resolves a referent to. -/
theorem resolve_is {l : Link} {im : Image} {base : Nat} {c : Choice} {r : Referent} {via} {d : Reloc.Resolved} (known : l.resolve im base c r via = some d) :
    d.coalesced = l.shared r via ∧ d.stub = c.stub.map Int.ofNat ∧ d.slot = c.slot.map Int.ofNat ∧ d.thread = c.thread.map Int.ofNat ∧
    match l.job.resolved.home r with
    | .missing => False
    | .outside p => d.home = .outside ∧ d.descriptor = p.threadLocal
    | .absolute v => d.home = .constant v ∧ d.descriptor = false
    | .header => d.home = .image base ∧ d.descriptor = false
    | h => ∃ i offset b, l.pieces.of l.job.resolved h = some (i,offset) ∧ im.at i = some b ∧ d.home = .image (b+offset : Nat) ∧
        d.descriptor = describes l h := by
  unfold Link.resolve at known
  cases e : l.job.resolved.home r with
  | missing => rw [e] at known; cases known
  | outside p => rw [e] at known; cases known; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | absolute v => rw [e] at known; cases known; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | header => rw [e] at known; cases known; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | _ =>
    rw [e] at known
    simp only [Option.bind_eq_bind] at known
    obtain ⟨q,of_,rest⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨a,spot,made⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨b,there,is⟩ := Option.map_eq_some_iff.mp (show (im.at q.1).map (·+q.2) = some a from spot)
    cases made
    exact ⟨rfl,rfl,rfl,rfl,q.1,q.2,b,of_,there,by rw [is],rfl⟩

/-- The cells and the stub that Bald gives out for a name or a local symbol. -/
def Assigned.choice (a : Assigned) (k : Key) : Choice where
  slot := a.slot k
  thread := a.thread k
  stub := match k with | .name n => a.stub n | .own .. => none
  -- An alias has cells and a stub of its own.
  renamed := true

/-- **Cells.** They are what the claim lets a field use. Only a call of a definition that dyld may replace needs a stub. -/
theorem choice_fits {a : Assigned} {x : Selected} {l : Link} {s : Seen} {im : Image} (written : a.Written x l s im) {k : Key} {r : Referent}
    (is : k.Is x l r) {call : Bool} (asks : call = true → l.shared r (k.via l) = true → ∃ n, k = .name n ∧ (a.stub n).isSome = true) :
    Link.Choice.Fits l s im r (k.via l) call (a.choice k) where
  slot c mem := written.slots k r c mem is
  thread c mem := written.threads k r c mem is
  stub c mem := by
    cases k with
    | name n => cases is; exact written.stubs n c mem
    | own o k => cases mem
  asks calls shares := by
    obtain ⟨n,rfl,has⟩ := asks calls shares
    exact has

/-- The key of a symbol, by the row that Bald has for it. -/
def key (s : Symbol) (o row : Nat) : Key := if s.external then .name s.name else .own o row

theorem key_is {x : Selected} {l : Link} {f o i row : Nat} {p : ObjectFile} {s : Symbol} (object : x.object f = some o) (file : l.files[f]? = some p)
    (symbol : p.symbols[i]? = some s) (same : x.row o row = some i) (plain : ∀ t, s.location ≠ .alias t) :
    (key s o row).Is x l (l.job.resolved.referent f i) := by
  have file' : l.job.resolved.files[f]? = some p := file
  have refers : l.job.resolved.referent f i = if s.external then l.job.resolved.named s.name else .own f i := by
    unfold Resolved.referent
    simp only [file',Option.bind_some,symbol]
  unfold key
  rw [refers]
  split
  · rfl
  · exact ⟨f,i,object,same,rfl⟩

#print axioms resolve_is
#print axioms choice_fits
#print axioms key_is

end MachoLink.Bald
