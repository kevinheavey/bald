import DriverWriterAbsentRoute

/-! bald-output/src/lib.rs, write_parallel closure 10. The invocation
reads a single returned layout. The caller still owns entry, slicing,
ImageMut::new, content_side (including its writes on Err) and the
implementation of RelAddends::default. No assumption about any callback
result is needed. The bytes here precede the caller's apply_noting. -/
open Aeneas Aeneas.Std LoadStage HeaderHandover
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace LinkReference.Equivalence.DriverWriterAbsent
open DriverProductionSlots DriverProductionObserve.WriterShortcut
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {σ τ δ α Par Image E A : Type}
  [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ]
  [bald_layout_ifunc_aliases.Foreign τ] [bald_output_header_layout.Foreign δ]
  {p : BaldStage.Program σ} {jobs : Jobs σ} {flags : Slice Std.U8}
  {files : DriverNoIPLT.Files (τ := τ)} {o : DriverNoIPLT.Origins (τ := τ)}
  {out : OutSecs} {ps : Places} {stage : BaldStage.Sections} {order : Slice LoadBody.Id}
  {ys : Slice Step.Section} {x y : Layout (σ := δ)} {a : Options α}

/-- The callback environment at this program, section assignment and
captured layout. The type parameters include the actual addends type. -/
def invoke (p : BaldStage.Program σ) (stage : BaldStage.Sections) (y : Layout (σ := δ))
    (serial : Bool) (par : Par)
    (atSite : BaldStage.Program σ → BaldStage.Sections → Layout (σ := δ) → CallsAt Par Image E A) :=
  DriverProductionObserve.WriterShortcut.Invocation.mk (fields y) serial (atSite p stage y) par

def Direct {D F S : Type} (v : DriverProductionObserve.WriterShortcut.Invocation D F S Par Image E A) (z : ByteArray) : Prop :=
  v.run z = some (shortcut,.returned (((v.side z).1,.ok (v.calls.default18 ())), (v.side z).2)) ∧
  v.skipped z = some [] ∧
  (v.pair z).map status = some ((v.side z).1.map fun _ => (v.side z).2) ∧
  ∀ e, (v.side z).1 = .error e →
    (v.pair z).map status = some (.error e) ∧
    ((v.pair z).bind fun r => (status r).toOption) = none

theorem short {D F S : Type} {v : DriverProductionObserve.WriterShortcut.Invocation D F S Par Image E A}
    (h : Absent v.fields) (z : ByteArray) : Direct v z := by
  refine ⟨returned h z,skipped_eq h z,contentOnly h z,?_⟩
  intro e err
  obtain ⟨bad,stop,_⟩ := refusal h z e err
  exact ⟨bad,stop⟩

variable (site : Site p jobs flags files out ps stage order ys x)
include site

/-- For the already delivered writer layout the fourth field is
exactly the remaining guard obligation. -/
theorem remaining (go : Reached p jobs flags files o out a x y) :
    Absent (fields y) ↔ y.synthetic.eh_sec = none := by
  obtain ⟨info,ifunc,interp⟩ := (guard site go).1
  exact ⟨fun h => h.eh,fun eh => ⟨info,ifunc,interp,eh⟩⟩

theorem write_sections (go : Reached p jobs flags files o out a x y)
    {ids : Ids} (attached : ids = (none,none)) (copy : y.synthetic.eh_sec = ids.1)
    (serial : Bool) (par : Par)
    (atSite : BaldStage.Program σ → BaldStage.Sections → Layout (σ := δ) → CallsAt Par Image E A)
    (z : ByteArray) :
    let v := invoke p stage y serial par atSite
    Absent v.fields ∧ Direct v z := by
  intro v
  have absent : Absent v.fields := (guard site go).1.absent attached copy
  exact ⟨absent,short absent z⟩

/-- Construct the successful calls, with the same layout for every
content result, either scheduling mode and the pending frame copy.
DriverProductionFramesWriter.direct supplies the attachment equality. -/
theorem original (o : DriverNoIPLT.Origins (τ := τ)) (a : Options α) :
    ∃ y, Reached p jobs flags files o out a x y ∧ Three y ∧
      y.sections.order.val = order.val ∧ y.sections.outsecs.val = ys.val.map DriverAddressPass.output ∧
      ∀ (ids : Ids), ids = (none,none) → x.synthetic.eh_sec = ids.1 →
        ∀ (serial : Bool) (par : Par)
          (atSite : BaldStage.Program σ → BaldStage.Sections → Layout (σ := δ) → CallsAt Par Image E A)
          (z : ByteArray),
          let v := invoke p stage y serial par atSite
          Absent v.fields ∧ Direct v z := by
  obtain ⟨y,go,three,sections,frame⟩ := production site o a
  refine ⟨y,go,three,by rw [sections,site.addressOrder],by rw [sections,site.sections],?_⟩
  intro ids attached copy
  exact write_sections site go attached (frame.trans copy)

omit site in
theorem frameJoin (y : Layout (σ := δ)) (id : From.Id) (present : y.synthetic.eh_sec = some id)
    (serial : Bool) (par : Par) (calls : CallsAt Par Image E A) (z : ByteArray) :
    ¬ Absent (fields y) ∧
    (execute (fields y) serial calls par z).map Prod.snd =
      some (if serial then .serialWith else .parJoin) := by
  have ne : (fields y).eh_sec ≠ none := by rw [fields]; simp [present]
  exact ⟨fun h => ne h.eh,otherArm _ _ _ _ _ (.inr (.inr (.inr ne)))⟩

#print axioms short
#print axioms remaining
#print axioms write_sections
#print axioms original
#print axioms frameJoin
end LinkReference.Equivalence.DriverWriterAbsent
