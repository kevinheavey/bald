import DriverPairEqualityAudit
import DriverNoExcuseAccept
import DriverFinishComplete

/-! Necessary observations on the GNU two-object command. The audited
file is existential in Shows. The finish relation separately specifies
which bytes of that image every returned file must retain. -/
namespace LinkReference.Equivalence.DriverPairEquality
open SystemLink SystemLink.Meaning Relr DriverPositiveExample
open DriverRouteEvidence.Witness (args stateOf)
open DriverGnuDomain (inv Domain)
open DriverAuditExcused (pair)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Read the target without any placement witness or output section names.
Also return the two file offsets, to distinguish copies at other offsets. -/
def probe (b : ByteArray) : Option (Nat × Nat × Nat) := do
  let loads := (LinkFinish.programs b).map segment
  let s := Elf.number b 24 8
  let p ← Mapping.mapRange loads b.size s 8
  let t := ((s : Int)+7+disp b (p+3)).toNat
  let q ← Mapping.mapRange loads b.size t 1
  return (p,t,q)

variable {w : SystemLink.Meaning.Places} {f : File} {s t p q : Nat} {out : ByteArray}

theorem Text.probe_eq (h : Text w f s t p q) (read : File.open f.bytes w.startup = .ok f) :
    probe f.bytes = some (p,t,q) := by
  have src := h.mapCaller
  have dst := h.mapCallee
  unfold View.offset at src dst
  rw [(readers read).2.2] at src dst
  simp only [probe,h.entry,src,Option.bind_eq_bind,Option.bind_some,h.effective,
    Int.toNat_natCast,dst]
  rfl

/-- Either ordering is possible in the distance calculation. The nearest
backward target needs -8, the nearest forward target needs +1. -/
theorem Text.bounds (h : Text w f s t p q) :
    let d := disp f.bytes (p+3)
    (-2147483648 ≤ d ∧ d ≤ -8 ∧ t+1 ≤ s) ∨ (1 ≤ d ∧ d ≤ 2147483647 ∧ s+8 ≤ t) := by
  have := range f.bytes (p+3)
  have := h.separated
  have := h.effective
  dsimp only
  omega

theorem Text.noStale (h : Text w f s t p q) :
    Elf.number f.bytes (p+3) 4 ≠ Elf.number PC.first 67 4 := by
  intro same
  have zero : disp f.bytes (p+3) = 0 := by
    unfold disp
    rw [same,PC.patched.1]
    rfl
  have := h.bounds
  dsimp only at this
  omega

private theorem disp_eq {b b' : ByteArray} {i j : Nat} :
    disp b i = disp b' j ↔ Elf.number b i 4 = Elf.number b' j 4 := by
  have lo : Elf.number b i 4 < 4294967296 := View.number_small b i 4
  have hi : Elf.number b' j 4 < 4294967296 := View.number_small b' j 4
  unfold disp Case.signed
  split <;> split <;> omega

/-- A different displacement needs exactly the corresponding change
in the relative placement. Moving both sections equally preserves it. -/
theorem Text.compare (h : Text w f s t p q)
    {w' f' s' t' p' q'} (h' : Text w' f' s' t' p' q') :
    Elf.number f.bytes (p+3) 4 = Elf.number f'.bytes (p'+3) 4 ↔ t+s' = t'+s := by
  rw [← disp_eq]
  have := h.effective
  have := h'.effective
  omega

theorem Text.inMemory (h : Text w f s t p q) (read : File.open f.bytes w.startup = .ok f)
    (l : View.Loader) (history : List Dynamic.Runtime.Call) :
    (l.bias : Int)+s+7+Case.signed 4
      (Elf.peek 4 (f.view.memory f.bytes l history) (l.bias+(s+3))) = (l.bias : Int)+t := by
  rw [loaded (machine read) h.mapField h.quiet]
  have := h.effective
  omega

/-- The same equation in returned bytes when the field is outside the
two finish exceptions. The exact byte criterion is fixedNumber_iff. -/
theorem Text.finished (h : Text w f s t p q) (read : File.open f.bytes w.startup = .ok f)
    (ext : LinkFinish.Extends f.bytes out) (safe : Protected f.bytes (p+3) 4) :
    (s : Int)+7+disp out (p+3) = t ∧
    Elf.number out (p+3) 4 ≠ Elf.number PC.first 67 4 := by
  unfold disp
  rw [fixedNumber read h.mapField ext safe]
  exact ⟨h.effective,h.noStale⟩

/-- Sharp for the existing finish relation, which does not require
the new file to pass a second audit. This quantifies over extensions
of one audited witness, not over writes of the Rust implementation. -/
theorem Text.allFinishes (h : Text w f s t p q) (read : File.open f.bytes w.startup = .ok f) :
    (∀ b, LinkFinish.Extends f.bytes b → (s : Int)+7+disp b (p+3) = t) ↔
      Protected f.bytes (p+3) 4 := by
  rw [fixedNumber_iff read h.mapField]
  apply forall_congr'
  intro b
  rw [← disp_eq,← h.effective]
  constructor
  · exact fun same ext => Int.add_left_cancel (same ext)
  · exact fun same ext => congrArg _ (same ext)

/-- The caller is fixed by e_entry. The second object's text must be
the distinct executable RET reached from there, even if other copies exist. -/
def Exposes (out : ByteArray) : Prop :=
  ∃ (w : SystemLink.Meaning.Places) (f : File) (s t p q : Nat), File.open f.bytes w.startup = .ok f ∧ LinkFinish.Extends f.bytes out ∧
    Text w f s t p q ∧ probe f.bytes = some (p,t,q) ∧
    Elf.number f.bytes (p+3) 4 ≠ Elf.number PC.first 67 4 ∧
    (Protected f.bytes (p+3) 4 → (s : Int)+7+disp out (p+3) = t)

theorem audited {b : ByteArray} (h : Means PC.program b) :
    ∃ (w : SystemLink.Meaning.Places) (f : File) (s t p q : Nat),
      File.open f.bytes w.startup = .ok f ∧ f.bytes = b ∧ Text w f s t p q := by
  obtain ⟨extra,w,f,allowed,read,all⟩ := h
  obtain rfl := Selection.allows_nil allowed (by kernel_rfl)
  have bytes := File.open_bytes read
  rw [← bytes] at read
  rw [show PC.program.grown [] = PC.case.program from congrArg Case.program PC.case_is] at all
  obtain ⟨s,t,p,q,text⟩ := layout read all
  exact ⟨w,f,s,t,p,q,read,bytes,text⟩

/-- An observable rejection test independent of the audit witnesses.
Pointing to the caller's own RET fails even though the byte is right.
Another copy is not excluded merely for being at a different address. -/
theorem necessary {b : ByteArray} (h : Means PC.program b) :
    ∃ p t q, probe b = some (p,t,q) ∧
      (p+8 ≤ q ∨ q+1 ≤ p) ∧ Elf.bytes b q = 195 ∧
      Elf.number b (p+3) 4 ≠ 0 ∧ (Elf.number b 24 8 : Int)+7+disp b (p+3) = t := by
  obtain ⟨w,f,s,t,p,q,read,rfl,text⟩ := audited h
  refine ⟨p,t,q,text.probe_eq read,Mapping.mapRange_disjoint f.read.layout
    text.mapCaller text.mapCallee text.separated,text.returns.2,?_,?_⟩
  · rw [← PC.patched.1]
    exact text.noStale
  · rw [text.entry]
    exact text.effective

theorem shows (h : Shows PC.program out) : Exposes out := by
  obtain ⟨b,ext,right⟩ := h
  obtain ⟨w,f,s,t,p,q,read,bytes,text⟩ := audited right.means
  rw [← bytes] at ext
  exact ⟨w,f,s,t,p,q,read,ext,text,text.probe_eq read,text.noStale,
    fun safe => (text.finished read ext safe).1⟩

variable {d : CoreLink.Files} {bald : Linker}

/-- The domain claim forces a result on every extension of the two
raw files, with no assumption about the driver's layout or stages. -/
theorem onDomain (claim : SystemEquivalentIfFor inv Domain bald) (same : pair.Within d) :
    ∃ out, bald d args = some out ∧ Exposes out := by
  obtain ⟨out,answer,right⟩ := DriverNoExcuseAccept.onDomain claim same
  exact ⟨out,answer,shows right⟩

/-- The acceptance theorem applies even on the minimal snapshot.
Restrict the reference's universal claim to the raw GNU domain. -/
theorem inhabited :
    SystemEquivalentIfFor inv Domain (referenceFor inv) ∧ Domain pair args ∧
    ∃ out, referenceFor inv pair args = some out ∧ Exposes out := by
  have claim := reference_system_for inv
  have restricted : SystemEquivalentIfFor inv Domain (referenceFor inv) :=
    ⟨fun d a p _ => claim.accepts d a p trivial,
     fun d a _ => claim.refuses d a trivial,
     fun d a p x y _ => claim.agrees d a p x y trivial⟩
  have self : pair.Within pair := fun _ h => ⟨h,rfl,rfl⟩
  exact ⟨restricted,DriverNoExcuseAccept.member self,onDomain restricted self⟩

/-- Other raw commands, including response files, can use the same
implication once their own front end establishes the same job. -/
theorem replay {i : Invocation} {raw : List String} {on}
    (claim : SystemEquivalentIfFor i on bald) (member : on d raw) (same : pair.Within d)
    (expanded : (i.expand raw : CoreLink.Snapshot _).run d = .ok args)
    (parsed : (i.interpret raw : CoreLink.Snapshot _).run d = .ok stateOf)
    (job : i.Matches raw stateOf.job) :
    ∃ out, bald d raw = some out ∧ Exposes out := by
  obtain ⟨ask,ref,no⟩ := DriverAuditExcused.replay same expanded parsed job
  have ok := (claim.accepts d raw PC.program member ask (by rw [ref]; rfl)).resolve_right no
  obtain ⟨out,answer⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨out,answer,shows (claim.agrees _ _ _ _ _ member ask ref answer).2⟩

/-- Nonvacuity for the real reference and the fixed-layout driver
model. Only this example specializes to displacement one. -/
theorem witnessed :
    Domain PC.files args ∧ referenceFor inv PC.files args = some PC.own ∧
    DriverFinishComplete.replay.link PC.files args = some PC.own ∧
    Exposes PC.own ∧ Elf.number PC.first 67 4 = 0 ∧ Elf.number PC.own 4099 4 = 1 := by
  obtain ⟨domain,_,ref,link,right,_⟩ := DriverLatePair.replay
  obtain ⟨_,_,_,_,f,read,_,_,before,after⟩ := DriverFinishComplete.reached
  rw [File.open_bytes read] at after
  exact ⟨domain,ref,(driven_link _ _ _).trans link,shows right,before,after⟩

/-- The reference image satisfies the protection criterion, so every
allowed finish of that image preserves the patch. -/
theorem concrete :
    probe PC.own = some (4096,0x401008,4104) ∧ Protected PC.own 4099 4 ∧
    ∀ b, LinkFinish.Extends PC.own b → Elf.number b 4099 4 = 1 := by
  rw [← PC.file_is]
  have read := PC.opensFile
  have entry := PC.entryAgreement.2.2.2.1
  have one := witnessed.2.2.2.2.2
  rw [← PC.file_is] at entry one
  have src : PC.opened.view.offset PC.file 0x401000 8 = some 4096 := by
    change PC.case.near 0x401000 8 = _
    rw [PC.near_eq]; kernel_rfl
  have dst : PC.opened.view.offset PC.file 0x401008 1 = some 4104 := by
    change PC.case.near 0x401008 1 = _
    rw [PC.near_eq]; kernel_rfl
  have field : PC.opened.view.offset PC.file 0x401003 4 = some 4099 :=
    Mapping.mapRange_subrange PC.opened.read.layout src 3 4 (by decide) (by decide)
  have safe : Protected PC.file 4099 4 := by
    obtain ⟨x,opened,no⟩ := DriverStaticOpenFinish.Example.noDescriptor
    intro y hy i hi
    cases Except.ok.inj (hy.symm.trans opened)
    constructor
    · simp only [LinkFinish.directoryField,Elf.Format.tableField,Elf.Format.header,
        (readers read).2.1]
      omega
    · simp [no]
  refine ⟨?_,safe,fun b ext => (fixedNumber read field ext safe).trans one⟩
  unfold View.offset at src dst
  rw [(readers read).2.2] at src dst
  simp only [probe,entry,src,Option.bind_eq_bind,Option.bind_some]
  have hit : (((0x401000 : Nat) : Int)+7+disp PC.file (4096+3)).toNat = 0x401008 := by
    unfold disp
    rw [show 4096+3 = 4099 by decide,one]
    rfl
  rw [hit,dst]
  rfl

#print axioms concrete
#print axioms Text.compare
#print axioms Text.inMemory
#print axioms Text.finished
#print axioms Text.allFinishes
#print axioms necessary
#print axioms shows
#print axioms onDomain
#print axioms inhabited
#print axioms replay
#print axioms witnessed
end LinkReference.Equivalence.DriverPairEquality
