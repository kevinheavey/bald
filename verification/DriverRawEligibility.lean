import DriverProductionGuards

/-! Raw input eligibility for stripped static GNU commands. The two
padding tests are the standalone spelling of BaldStage.Unmarked in
aeneas/BaldStages. ReaderFile uses this conjunction directly. No directory
decode, archive walk, symbol lookup or object parse is assumed here. -/
namespace LinkReference.Equivalence.DriverRawEligibility
open CoreLink (Files Snapshot Disk)
open DriverGnuDomain DriverGuardBound DriverDomainOpen
open Relr.Elf (bytes number)

def Unmarked (b : ByteArray) : Prop := bytes b 14 ≠ 2 ∧ bytes b 15 ≠ 1

/-- Only the named operands matter. Nonzero padding other than the two
conversion marks is admissible. Keep the published Domain unchanged. -/
structure Ordinary (fs : Files) (ps : List String) : Prop where
  domain : Domain fs (argv true ps)
  padding : ∀ p ∈ ps, ∀ b, fs.read p = some b → Unmarked b

structure Guards (b : ByteArray) : Prop where
  regularFile : regular b = true
  unmarked : Unmarked b
  headerRoom : 64 < b.size
  machineRoom : 20 ≤ b.size
  machine : number b 18 2 = 62
  small : b.size ≤ 1048576
  indexed : b.size < 2^32
  notHuge : b.size < 2^32 - 1

variable {fs disk : Files} {ps : List String} {p : String} {b : ByteArray}

theorem guards (reg : regular b = true) (pad : Unmarked b) : Guards b := by
  have facts := reg
  simp only [regular,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at facts
  obtain ⟨_,small,_,head,_,_,_,_,base,room,index,_⟩ := facts
  simp only [header,Bool.and_eq_true,and_assoc,beq_iff_eq] at head
  obtain ⟨_,_,_,_,_,_,machine,_⟩ := head
  exact ⟨reg,pad,by omega,by omega,machine,small,by omega,by omega⟩

/-- Keep the edit result fallible, including the original diagnostic. -/
theorem Ordinary.file (h : Ordinary fs ps) (hp : p ∈ ps) :
    let a := bytesAt fs p
    p.utf8ByteSize ≤ 255 ∧ fs.read p = some a ∧
    (Disk.read p : Snapshot _).run fs = .ok a ∧ Guards a ∧
    ∀ r mode, (System.openInput r (.file p mode) : Snapshot _).run fs =
      (SystemLink.Finish.edit r.finish r.options p false a).map SystemLink.Input.object := by
  have d := directOfDomain h.domain p hp
  have name := d.1
  simp only [path,Bool.and_eq_true,decide_eq_true_eq] at name
  obtain ⟨a,read,found,reg⟩ := d.read
  have eq : bytesAt fs p = a := by rw [bytesAt,found]; rfl
  dsimp only
  rw [eq]
  exact ⟨name.1.1.1,found,read,guards reg (h.padding p hp a found),
    fun r mode => dispatch r mode read reg⟩

def images (fs : Files) (ps : List String) := ps.map (bytesAt fs)

/-- The same index in argv, the interpreted input list, the source
arguments and the raw images. Equal paths still occupy separate slots. -/
theorem Ordinary.occurrence (h : Ordinary fs ps) (i : Nat) (hi : i < ps.length) :
    let a := bytesAt fs ps[i]
    (argv true ps)[6+i]? = some ps[i] ∧
    (command ps).inputs[i]? = some (DriverStripParity.item ps[i]) ∧
    (arguments (DriverDirectLibPair.entries ps))[i]? =
      some (.file ps[i] DriverStripParity.flags) ∧
    (images fs ps)[i]? = some a ∧ fs.read ps[i] = some a ∧
    (Disk.read ps[i] : Snapshot _).run fs = .ok a ∧ Guards a := by
  obtain ⟨_,found,read,ok,_⟩ := h.file (List.getElem_mem hi)
  refine ⟨?_,?_,?_,?_,found,read,ok⟩
  · change (["-static","-s","-z","noexecstack","-o","out"] ++ ps)[6+i]? = _
    rw [List.getElem?_append_right (by simp)]
    simp [List.getElem?_eq_getElem hi]
  · change (ps.map DriverStripParity.item)[i]? = _
    simp [List.getElem?_eq_getElem hi]
  · simp [arguments,DriverDirectLibPair.entries,List.getElem?_eq_getElem hi]
  · simp [images,List.getElem?_eq_getElem hi]

theorem Ordinary.all (h : Ordinary fs ps) :
    (images fs ps).length = ps.length ∧
    ∀ a ∈ images fs ps, (bytes a 14 ≠ 2 ∧ bytes a 15 ≠ 1) ∧ a.size < 2^32 := by
  refine ⟨List.length_map _,?_⟩
  intro a ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  have ok := (h.file hq).2.2.2.1
  exact ⟨ok.unmarked,ok.indexed⟩

/-- Read all occurrences without deduplication. The eager classifier
still gets to fail on any of these bytes. -/
theorem Ordinary.batch (h : Ordinary fs ps) (s : DriverFreshExits.State) :
    ps.mapM fs.read = some (images fs ps) ∧
    DriverFreshExits.inputs fs s (command ps) =
      (images fs ps |>.mapM DriverFreshExits.eager).map
        (fun raw => DriverFreshExits.population raw s.libraries s.copies) := by
  have found : ∀ q ∈ ps, fs.read q = some (bytesAt fs q) := fun _ mem => (h.file mem).2.1
  unfold DriverFreshExits.inputs
  rw [operands]
  suffices ps.mapM fs.read = some (images fs ps) ∧
      (ps.mapM fun q => (fs.read q).bind DriverFreshExits.eager) =
        (images fs ps).mapM DriverFreshExits.eager by
    refine ⟨this.1,?_⟩
    simp only [Option.bind_some,Option.bind_eq_bind,this.2]
    cases (images fs ps).mapM DriverFreshExits.eager <;> rfl
  clear h
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨reads,classified⟩ := ih (fun x hx => found x (.tail _ hx))
    rw [show images fs (q :: qs) = bytesAt fs q :: images fs qs from rfl]
    simp only [List.mapM_cons,found q List.mem_cons_self,reads,classified]
    exact ⟨rfl,rfl⟩

/-- The real command and batch, up to and including its first possible
edit failure. No hypothesis about the returned list. -/
theorem Ordinary.intake (h : Ordinary fs ps) :
    HandsFor inv fs (argv true ps) (command ps) ∧
    (command ps).inputs.mapM DriverFreshExits.operand = some ps ∧
    ∃ src, ((command ps).read : Snapshot _).run fs = .ok (src,none) ∧
      src.files = arguments (DriverDirectLibPair.entries ps) ∧
      ∀ r, (System.openInputs r src.files : Snapshot _).run fs =
        (ps.mapM (edit fs r)).map (List.map SystemLink.Input.object) := by
  obtain ⟨hand,src,_,read,named,_⟩ := DriverGuardBound.reference h.domain
  refine ⟨hand,operands ps,src,read,named,fun r => ?_⟩
  have eq : (DriverDirectLibPair.entries ps).map Prod.fst = ps := by
    simp [DriverDirectLibPair.entries,Function.comp_def]
  rw [named,openInputs r (by rw [eq]; exact directOfDomain h.domain),eq]

/-- Arbitrary extra disk contents and canonical names are invisible to
these guards. Only the operand lookups must remain known and unchanged. -/
def Agrees (fs disk : Files) (ps : List String) : Prop :=
  ∀ p ∈ ps, disk.known p = true ∧ disk.read p = fs.read p

theorem Ordinary.extend (h : Ordinary fs ps) (same : Agrees fs disk ps) :
    Ordinary disk ps ∧ images disk ps = images fs ps := by
  have shape := h.domain
  obtain ⟨strip,qs,eq,ne,few,_⟩ := shape
  have e : ps = qs := by cases strip <;> simp [argv] at eq <;> exact eq
  subst qs
  refine ⟨⟨⟨true,ps,rfl,ne,few,?_⟩,?_⟩,?_⟩
  · intro q hq
    obtain ⟨pathOk,plain,_,a,read,reg⟩ := directOfDomain h.domain q hq
    obtain ⟨known,agree⟩ := same q hq
    exact ⟨pathOk,plain,known,a,agree.trans read,reg⟩
  · intro q hq a read
    exact h.padding q hq a ((same q hq).2.symm.trans read)
  · exact List.map_congr_left fun q hq => by rw [bytesAt,bytesAt,(same q hq).2]

#print axioms guards
#print axioms Ordinary.file
#print axioms Ordinary.occurrence
#print axioms Ordinary.all
#print axioms Ordinary.batch
#print axioms Ordinary.intake
#print axioms Ordinary.extend
end LinkReference.Equivalence.DriverRawEligibility
