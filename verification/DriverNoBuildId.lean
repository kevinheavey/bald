import ArgumentStage
import DriverIdentifyCall

/-! From the parsed build-ID width to the last call of a static ELF link.
The script acts on the linker's own note. Only after this choice does
bald-output inspect the section's is_nobits bit. The placement function
is arbitrary, including its choice of bytes and offsets. -/
namespace DriverNoBuildId
open LinkReference LinkReference.Equivalence
open CoreLink (Snapshot Files)
open SystemLink (Options Fate)
open SystemLink.Stages (Settings)
open DriverIdentifyCall (Fixed request call install)

variable {files : Files} {j : Command.Job} {o own : Options} {s : Settings}
  {f : LinkFinish.Options} {inputs : List SystemLink.Input} {fate : Fate}
  {index : Std.HashMap String Nat}

/-- Project just the identity check from the parser contract. -/
theorem width (agree : s.Agrees own f) : s.buildId = own.buildId := by
  apply eq_of_beq
  exact agree ("build ID",s.buildId == own.buildId) (by
    unfold Settings.conditions
    repeat first | exact List.Mem.head _ | apply List.Mem.tail)

/-- Skip a check only on a successful path through the reference. -/
private theorem passed {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Unit → Snapshot α} {x : Snapshot α} {y : α}
    (h : (if c then (CoreLink.Disk.fail e : Snapshot Unit) >>= k else x).run files = .ok y) :
    x.run files = .ok y := by
  split at h
  · cases h
  · exact h

private theorem settings {machine text}
    (ok : (System.settings j machine text : Snapshot _).run files = .ok o) :
    o.buildId = j.finish.buildId.map (·.size) := by
  unfold System.settings at ok
  dsimp only at ok
  split at ok <;> obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  all_goals
    have ok := passed (passed (passed (passed (passed (passed (passed ok))))))
    obtain ⟨⟨_,_⟩,_,ok⟩ := System.snap_ok.mp ok
    have ok := passed (passed ok)
    cases ok
    rfl

private theorem pulled {after : Options} (ok : System.pulling j o inputs = .ok after) :
    after.buildId = o.buildId := by
  unfold System.pulling at ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  split at ok
  · cases ok; rfl
  · cases ok; split <;> rfl

private theorem exported {after : Options} (ok : System.exporting j o inputs = .ok after) :
    after.buildId = o.buildId := by
  unfold System.exporting at ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  split at ok
  · obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok; rfl
  · cases ok; rfl

/-- Even with a placement script, version exports and undefined globs,
the width before script selection comes from the final parsed option. -/
theorem parsed {src}
    (opened : (System.opened j : Snapshot _).run files = .ok (src,o,inputs))
    (informed : System.informed j o inputs = .ok own) :
    own.buildId = j.finish.buildId.map (·.size) := by
  have same : own.buildId = o.buildId := by
    unfold System.informed at informed
    dsimp only at informed
    split at informed <;> obtain ⟨_,_,informed⟩ := CoreLink.bind_ok.mp informed <;> cases informed <;> rfl
  rw [same]
  unfold System.opened at opened
  obtain ⟨⟨_,_⟩,_,ok⟩ := System.snap_ok.mp opened
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,made,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp (passed ok)
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,last,ok⟩ := System.snap_ok.mp ok
  cases ok
  obtain ⟨_,pull,export_⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp last)
  exact (exported export_).trans ((pulled pull).trans ((settings made).trans (by
    unfold System.yielding
    split <;> rfl)))

def discarded (table : Option SystemLink.Scripted.Table) : Bool :=
  table.any fun t => t.discards t.linker ".note.gnu.build-id"

/-- bald-layout-bin filters the option before allocating a metadata section. -/
def metadata (s : Settings) (table : Option SystemLink.Scripted.Table) (place : Nat → Fixed) :=
  (s.buildId.filter fun _ => !discarded table).map place

private theorem filterWidth (w : Option Nat) (gone : Bool) :
    (if gone then none else w) = w.filter (fun _ => !gone) := by
  cases gone <;> cases w <;> rfl

theorem settled (ok : SystemLink.settleNames own inputs = .ok (fate,index)) :
    fate.options.buildId = own.buildId.filter (fun _ => !discarded fate.table) := by
  unfold SystemLink.settleNames at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  unfold Fate.make
  split
  · simp only [Id.run_bind]
    split <;> exact filterWidth _ _
  · exact filterWidth own.buildId false

/-- This identifies the metadata before the separate NOBITS filter. -/
theorem layout (agree : s.Agrees own f)
    (ok : SystemLink.settleNames own inputs = .ok (fate,index)) (place : Nat → Fixed) :
    metadata s fate.table place = fate.options.buildId.map place := by
  rw [metadata,width agree,settled ok]

/-- Exact suppression criterion. A file-backed, surviving request cannot
be classified as disabled, even when the selected width is zero. -/
theorem filtered (s : Settings) (table) (place : Nat → Fixed) :
    request (metadata s table place) = none ↔
      s.buildId = none ∨ discarded table = true ∨ s.buildId.any (fun n => (place n).nobits) = true := by
  unfold metadata
  cases s.buildId with
  | none => simp [request]
  | some n =>
    cases discarded table <;> cases hn : (place n).nobits <;>
      simp [request,Option.filter_some,hn]

/-- Both the settings-only call and the layout-indexed finish specification
return the original bytes, including when the image cannot be read. -/
theorem unchanged {info : Option Fixed} (off : request info = none) (b : ByteArray) :
    call ((request info).map DriverFinish.Note.payload) b = some b ∧
    DriverFinish.identify (request info) b = some b ∧ LinkFinish.Extends b b := by
  rw [off]
  exact ⟨rfl,rfl,.inl rfl⟩

/-- Keep the original byte array as the output witness. -/
def Unchanged (info : Option Fixed) (b : ByteArray) : Prop :=
  request info = none ∧ call ((request info).map DriverFinish.Note.payload) b = some b ∧
    DriverFinish.identify (request info) b = some b ∧ LinkFinish.Extends b b

theorem finish {src} (place : Nat → Fixed) (b : ByteArray)
    (opened : (System.opened j : Snapshot _).run files = .ok (src,o,inputs))
    (informed : System.informed j o inputs = .ok own)
    (agree : s.Agrees own j.finish)
    (ok : SystemLink.settleNames own inputs = .ok (fate,index))
    (off : j.finish.buildId = none ∨ discarded fate.table = true ∨
      fate.options.buildId.any (fun n => (place n).nobits) = true) :
    Unchanged (metadata s fate.table place) b := by
  suffices h : request (metadata s fate.table place) = none from ⟨h,unchanged h b⟩
  apply (filtered ..).mpr
  rw [width agree]
  rcases off with disabled | gone | nobits
  · exact .inl (by rw [parsed opened informed,disabled]; rfl)
  · exact .inr (.inl gone)
  · rw [settled ok] at nobits
    cases h : discarded fate.table
    · rw [h,← filterWidth] at nobits
      exact .inr (.inr nobits)
    · exact .inr (.inl rfl)

/-- Specialize the argument-stage contract to the same invocation, files
and inputs as the layout. No restriction to a particular option spelling. -/
theorem fromParser {inv : Invocation} {args src read sized}
    (parser : Settings.ClaimFor inv read sized) (fits : sized files args)
    (hands : HandsFor inv files args j) (ran : read files args = some s)
    (opened : (System.opened j : Snapshot _).run files = .ok (src,o,inputs))
    (informed : System.informed j o inputs = .ok own) (machine : own.machine = .x86)
    (ok : SystemLink.settleNames own inputs = .ok (fate,index))
    (place : Nat → Fixed) (b : ByteArray)
    (off : j.finish.buildId = none ∨ discarded fate.table = true ∨
      fate.options.buildId.any (fun n => (place n).nobits) = true) :
    Unchanged (metadata s fate.table place) b := by
  have agree := parser.sound files args own j.finish s fits
    ⟨j,src,o,inputs,hands,opened,informed,rfl,machine⟩ ran
  apply finish place b opened informed _ ok off
  cases inv with
  | gnu => exact agree
  | driver => exact agree.2

/-- On a domain where every reachable write suppresses the note, the
settings-only implementation needs no offset or script table. Retain the
actual filtered metadata in FinishInputs, even for NOBITS sections. -/
theorem finishInputs {i : Between} (c : LinkRoutes.Calls i.types)
    (m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses))
    (options : i.Settings → Settings)
    (table : i.Sections × i.Addresses → Option SystemLink.Scripted.Table)
    (place : i.Sections × i.Addresses → Nat → Fixed)
    (source : ∀ files args p extra kept x t l b,
      Ready (driven (install c (fun _ => none))) m files args p extra kept x t l →
      (driven (install c (fun _ => none))).write x t l = some b →
      let s := options x.settings
      s.buildId = none ∨ discarded (table l) = true ∨ s.buildId.any (fun n => (place l n).nobits) = true) :
    FinishInputs (fun s l _ => request (metadata (options s) (table l) (place l)))
      (install c (fun _ => none)) m := by
  intro files args p extra kept x t l b ready written
  have off := (filtered (options x.settings) (table l) (place l)).mpr
    (source files args p extra kept x t l b ready written)
  dsimp only
  rw [off]
  exact ⟨rfl,True.intro⟩

#print axioms finishInputs
#print axioms fromParser
#print axioms finish
#print axioms layout
#print axioms filtered
end DriverNoBuildId
