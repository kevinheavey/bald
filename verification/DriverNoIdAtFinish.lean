import DriverNoBuildId
import DriverNotePrepared

/-! Connect the argument contract to the layout-indexed request. The system
claim covers default layouts, so a script discard belongs at the earlier
layout boundary. On a covered link only a surviving fixed ID needs any
facts about the writer's directory. -/
namespace DriverNoIdAtFinish
open LinkReference LinkReference.Equivalence SystemLink.Stages
open DriverNoBuildId DriverIdentifyCall DriverNotePrepared

/-- Before the NOBITS check, discard removes the metadata itself. -/
theorem absent (s : Settings) (table) (place : Nat → Fixed) :
    metadata s table place = none ↔ s.buildId = none ∨ discarded table = true := by
  unfold metadata
  cases s.buildId <;> cases discarded table <;> simp [Option.filter_some]

private theorem plain {o inputs fate index}
    (ok : SystemLink.settleNames o inputs = .ok (fate,index))
    (noScript : fate.options.script = none) : fate.table = none := by
  unfold SystemLink.settleNames at ok
  obtain ⟨⟨_,script⟩,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  cases script with
  | none => rfl
  | some script =>
    unfold SystemLink.Fate.make at noScript
    simp only [Id.run_bind] at noScript
    split at noScript <;> contradiction

/-- Follow the same job through both reads of opened, name resolution
and the possible second gather after dead library removal. -/
theorem selected {inv files args p read sized s}
    (parser : Settings.ClaimFor inv read sized) (fits : sized files args)
    (asks : AsksSystemFor inv files args p) (ran : read files args = some s) :
    s.buildId = p.options.buildId ∧
      ∃ j, HandsFor inv files args j ∧ p.options.buildId = j.finish.buildId.map (·.size) := by
  obtain ⟨hands,opened,program,covers,_⟩ := asks
  unfold System.program at program
  obtain ⟨⟨_,_,_⟩,again,program⟩ := System.snap_ok.mp program
  cases opened.symm.trans again
  obtain ⟨own,informed,program⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp program)
  obtain ⟨⟨fate,index⟩,ok,program⟩ := CoreLink.bind_ok.mp program
  obtain ⟨⟨last,atoms⟩,trim,program⟩ := CoreLink.bind_ok.mp program
  cases program
  obtain ⟨_,_,trimmed⟩ := SystemLink.trim_exact trim
  simp only [SystemLink.Meaning.Covers,Bool.and_eq_true,beq_iff_eq] at covers
  have machine : own.machine = .x86 := by
    rw [← covers.1,trimmed.options]
    exact (SystemLink.settled_options ok).1.symm
  have noScript : fate.options.script = none := by
    rw [← trimmed.options]
    exact Option.isNone_iff_eq_none.mp covers.2
  have same : last.options.buildId = own.buildId := by
    rw [trimmed.options,settled ok,plain ok noScript]
    cases own.buildId <;> rfl
  have agree := parser.sound files args own _ s fits
    ⟨_,_,_,_,hands,opened,informed,rfl,machine⟩ ran
  refine ⟨Eq.trans ?_ same.symm,_,hands,same.trans (parsed opened informed)⟩
  cases inv with
  | gnu => exact width agree
  | driver => exact width agree.2

/-- The layout facts for a verbatim ID, indexed by the selected width.
The directory determines the offset. No identity lookup is assumed. -/
structure Emitted (b : ByteArray) (w : Nat) (f : Fixed) : Prop where
  backed : f.nobits = false
  width : f.note.payload.size = w
  small : w < 256^4
  first : f.note.ownStart = 0
  directory : ∃ len k, Directory b len ∧ 0 < k ∧ k < elf64.sectionCount b ∧
    (entry b k).flags &&& 2 ≠ 0 ∧ spelling b k (len k) = LinkEdit.ascii LinkFinish.idName ∧
    Unique b len k ∧ (entry b k).kind = 7 ∧ (entry b k).start = f.note.offset ∧
    (entry b k).size = (LinkFinish.idNote w).size ∧
    Relr.Store.read (Relr.Elf.bytes b) (entry b k).start 8 =
      ((LinkFinish.idNote w).data.toList.take 8).map UInt8.toNat

theorem Emitted.prepared {b w f} (h : Emitted b w f) :
    DriverFinish.Prepared b (some f.note) := by
  obtain ⟨_,_,d,pos,lt,a,n,u,k,off,size,head⟩ := h.directory
  have prep := fromNote d pos lt a n u k f.note.payload (by rw [h.width]; exact h.small)
    (by rw [h.width]; exact size) (by rw [h.width]; exact head)
  rw [off,← h.first] at prep
  exact prep

private theorem atWidth {b} {place : Nat → Fixed} (w : Option Nat) {bytes : Nat → ByteArray}
    (live : ∀ n, w = some n → (place n).note.payload = bytes n ∧ Emitted b n (place n)) :
    w.map bytes = (request (w.map place)).map DriverFinish.Note.payload ∧
    DriverFinish.Prepared b (request (w.map place)) := by
  cases w with
  | none => exact ⟨rfl,True.intro⟩
  | some n =>
    obtain ⟨payload,h⟩ := live n rfl
    have req : request (some (place n)) = some (place n).note := by
      simp [request,Option.filter_some,h.backed]
    simp only [Option.map_some,req,payload]
    exact ⟨True.intro,h.prepared⟩

/-- Before restricting to Covers, a discarded note needs no directory
facts even if the parser selected a nonempty fixed ID. -/
theorem atLayout {s : Settings} {own f inputs fate index b} {place : Nat → Fixed}
    {bytes : Nat → ByteArray} (agree : s.Agrees own f)
    (ok : SystemLink.settleNames own inputs = .ok (fate,index))
    (live : ∀ n, fate.options.buildId = some n →
      (place n).note.payload = bytes n ∧ Emitted b n (place n)) :
    fate.options.buildId.map bytes =
      (request (metadata s fate.table place)).map DriverFinish.Note.payload ∧
    DriverFinish.Prepared b (request (metadata s fate.table place)) := by
  rw [layout agree ok]
  exact atWidth _ live

variable {i : Between} (c : LinkRoutes.Calls i.types)
  (m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses))
  (options : i.Settings → Settings)
  (place : i.Settings → (i.Sections × i.Addresses) → Nat → Fixed)
  (bytes : i.Settings → Nat → ByteArray)
  {read sized} (parser : Settings.ClaimFor m.invocation read sized)
  (source : ∀ files args p extra kept x, Chose m files args p extra kept x →
    sized files args ∧ read files args = some (options x.settings))

def payload {α : Type} (options : α → Settings) (bytes : α → Nat → ByteArray) (s : α) := (options s).buildId.map (bytes s)

/-- The writer obligation is conditional on a request in the selected
program, independent of the settings filter and the identify call. -/
def WritesNotes : Prop :=
  ∀ files args p extra kept x t l b,
    Ready (driven (install c (payload options bytes))) m files args p extra kept x t l →
    (driven (install c (payload options bytes))).write x t l = some b →
    ∀ n, p.options.buildId = some n →
      (place x.settings l n).note.payload = bytes x.settings n ∧ Emitted b n (place x.settings l n)

include parser source in
/-- One driver can handle both disabled and fixed IDs. Only the selected
program's requests (including some 0) require a section witness. -/
theorem inputs (emit : WritesNotes c m options place bytes) :
    FinishInputs (fun s l _ => request (metadata (options s) none (place s l)))
      (install c (payload options bytes)) m := by
  apply DriverIdentifyCall.inputs c m _ (fun s l => metadata (options s) none (place s l))
  intro files args p extra kept x t l b ready written
  obtain ⟨fits,ran⟩ := source _ _ _ _ _ _ ready.chose
  have same := (selected parser fits ready.chose.linked.2.1 ran).1
  unfold payload metadata
  rw [same]
  have kept : p.options.buildId.filter (fun _ => !discarded none) = p.options.buildId := by
    cases p.options.buildId <;> rfl
  rw [kept]
  exact atWidth _ (emit _ _ _ _ _ _ _ _ _ ready written)

include parser source in
/-- For a command with no ID the settings-driven call is unchanged even
with arbitrary layout projections. No assumption about metadata, NOBITS,
directory contents, or the success of the final call. -/
theorem noId (table : i.Sections × i.Addresses → Option SystemLink.Scripted.Table)
    (off : ∀ files args j, m.on files args → HandsFor m.invocation files args j → j.finish.buildId = none) :
    FinishInputs (fun s l _ => request (metadata (options s) (table l) (place s l)))
      (install c (payload options bytes)) m := by
  apply DriverIdentifyCall.inputs c m _ (fun s l => metadata (options s) (table l) (place s l))
  intro files args p extra kept x t l b ready _
  obtain ⟨fits,ran⟩ := source _ _ _ _ _ _ ready.chose
  obtain ⟨same,j,hands,parsedId⟩ := selected parser fits ready.chose.linked.2.1 ran
  rw [off _ _ _ ready.chose.linked.1 hands] at parsedId
  have disabled := same.trans (show p.options.buildId = none from parsedId)
  unfold payload
  rw [(absent ..).mpr (.inl disabled),disabled]
  exact ⟨rfl,True.intro⟩

include parser source in
/-- Completes.finish for default layouts. No writer premise for no-ID
commands, including when the same driver handles fixed IDs elsewhere. -/
theorem finish (emit : WritesNotes c m options place bytes) :
    let s := driven (install c (payload options bytes))
    ∀ files args p extra kept x t l b, Ready s m files args p extra kept x t l →
      s.write x t l = some b → ∃ out, s.finish x l b = some out ∧ LinkFinish.Extends b out :=
  driver_finish (inputs c m options place bytes parser source emit)

#print axioms absent
#print axioms selected
#print axioms Emitted.prepared
#print axioms atLayout
#print axioms inputs
#print axioms noId
#print axioms finish
end DriverNoIdAtFinish
