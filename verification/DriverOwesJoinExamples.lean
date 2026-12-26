import DriverOwesJoinStatic
import DriverPositiveExampleControls

/-! Two ld.bfd commands in the Lean model. The pipeline writes with Image.write,
before the reference's meaning check. No condition is read from reference success. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference CoreLink LinkEvaluate SystemLink.Meaning SystemLink.Stages DriverOwesJoin
open DriverRouteEvidence.Witness (args j1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- The fixed job's finish settings are shared by both inputs. -/
noncomputable def stages : Pipeline Selection SystemLink.Plan SystemLink.Image where
  select fs argv := do
    let state ← (go (Invocation.interpret (.driver "ld.bfd") argv) fs).toOption
    (go (System.program state.job) fs).toOption
  scan x := (SystemLink.Plan.scan x.options x.link x.atoms).toOption
  place _ t := (SystemLink.Image.build t).toOption
  write _ _ l := l.write.toOption
  finish _ l b := ((SystemLink.Finish.stage j1.finish l).run Command.fixedBytes b).toOption.map (·.file)

theorem selectAsked {fs argv p} (ask : AsksSystemFor (.driver "ld.bfd") fs argv p) :
    stages.select fs argv = some p := by
  obtain ⟨⟨_,_,parse,_,_,_,_⟩,_,chosen,_,_⟩ := ask
  simp only [stages,go_is,parse,Except.toOption,Option.bind_eq_bind,Option.bind_some,chosen]

noncomputable def meanings (fs : Files) (p : Selection) (v : SystemLink.View) (b : ByteArray) :
    Meanings Selection SystemLink.Plan SystemLink.Image where
  invocation := .driver "ld.bfd"
  on disk argv := disk = fs ∧ argv = args
  knows x q keep := x = p ∧ q = x.grown [] ∧ keep = fun _ => true
  slots _ := {}
  changes _ _ _ := false
  places _ l := ofLayout l p v b

/-- A successful scan and placement determine the written bytes, even for
an arbitrary Ready witness and an arbitrary allowed growth list. -/
theorem replay {fs p v b t l w f}
    (scan : stages.scan p = some t) (place : stages.place p t = some l)
    (write : stages.write p t l = some b) (where_ : ofLayout l p v b = w)
    (read : File.open b w.startup = .ok f)
    (facts : DriverOwesJoin.Static ⟨p.grown [],w,f⟩) :
    ∀ stage, Owes stages (meanings fs p v b) stage := by
  apply ofWrite
  intro disk argv q extra keep x t' l' b' ready written
  obtain ⟨rfl,same,_⟩ := ready.chose.knows
  have ht := Option.some.inj (ready.scanned.symm.trans scan)
  subst t'
  have hl := Option.some.inj (ready.placed.symm.trans place)
  subst l'
  have hb := Option.some.inj (written.symm.trans write)
  subst b'
  simp only [meanings,where_,same]
  exact ⟨f,read,facts.five read⟩

private theorem returned {α ε : Type} {r : Except ε α} {x : α} (h : r = .ok x) :
    r.toOption = some x := by rw [h]; rfl

private theorem writeOf {p t} {l : SystemLink.Image} {b} (h : l.write = .ok b) :
    stages.write p t l = some b := returned h

private theorem result {files : Files} {program : Selection} {plan : SystemLink.Plan}
    {image : SystemLink.Image} {own : ByteArray} {view : SystemLink.View} {opened : File}
    {places : SystemLink.Meaning.Places}
    (selectedForJoin : stages.select files args = some program)
    (scanForJoin : stages.scan program = some plan)
    (placeForJoin : stages.place program plan = some image)
    (writeForJoin : stages.write program plan image = some own)
    (layout_same : ofLayout image program view own = places)
    (opens_own : File.open own places.startup = .ok opened)
    (runs : ∃ y, (SystemLink.Finish.stage j1.finish image).run Command.fixedBytes own = .ok y ∧ y.file = own)
    (readyForJoin : Ready stages (meanings files program view own) files args program [] (fun _ => true) program plan image)
    (joined : ∀ stage, Owes stages (meanings files program view own) stage) :
    stages.link files args = some own ∧ Means program own := by
  obtain ⟨y,run,same⟩ := runs
  constructor
  · simp [Pipeline.link,selectedForJoin,scanForJoin,placeForJoin,writeForJoin]
    change ((SystemLink.Finish.stage j1.finish image).run Command.fixedBytes own).toOption.map _ = _
    rw [run]; exact congrArg some same
  · have read : File.open own ((meanings files program view own).places plan image).startup = .ok opened := by
      change File.open own (ofLayout image program view own).startup = _
      rw [layout_same]; exact opens_own
    exact ⟨[],_,opened,rfl,read,delivered fun stage =>
      joined stage files args program [] _ program plan image own opened readyForJoin writeForJoin
        (File.open_bytes read) read⟩

both_examples
noncomputable def model := meanings files program view own

theorem selectedForJoin : stages.select files args = some program := selectAsked bfd.1

theorem scanForJoin : stages.scan program = some plan :=
  returned plans

theorem placeForJoin : stages.place program plan = some image :=
  returned builds

theorem writeForJoin : stages.write program plan image = some own :=
  writeOf writes

theorem readyForJoin : Ready stages model files args program [] (fun _ => true) program plan image := by
  refine ⟨⟨⟨⟨rfl,rfl⟩,bfd.1,?_⟩,rfl,rfl,rfl,rfl⟩,scanForJoin,?_,placeForJoin⟩
  · change (referenceFor (.driver "ld.bfd") files args).isSome = true
    rw [bfd.2.1]; rfl
  · apply Slots.enough_of_lacking
    have eq := congrArg Case.program case_is
    change program.grown [] = case.program at eq
    rw [eq]
    change Slots.lacking case.program {} (fun _ _ => false) (fun _ => true) = []
    cbv

theorem staticForJoin : DriverOwesJoin.Static case := by
  refine ⟨⟨ok_listed,ok_apart,ok_required,ok_enters,ok_ranges,ok_walked,ok_headers,ok_stepped,ok_pages⟩,
    ⟨?_,?_,?_,?_,?_,emptyArrays ?_⟩,?_,
    ⟨ok_sections,ok_routines,ok_edges,ok_slots,ok_featured,ok_resolvers,ok_guarded⟩,
    ?_,?_,?_,?_⟩
  all_goals first | decide_cbv | (refine ⟨(case.places.startup.getD (0,0)).1,?_⟩; decide_cbv)

theorem joined : ∀ stage, Owes stages model stage := by
  apply replay scanForJoin placeForJoin writeForJoin layout_same opens_own
  rw [case_is]
  exact staticForJoin

theorem nonvacuous : stages.link files args = some own ∧ Means program own :=
  result selectedForJoin scanForJoin placeForJoin writeForJoin layout_same opens_own runs readyForJoin joined

#print axioms joined
#print axioms nonvacuous
end_examples

private theorem badSections {c : Case} (bad : c.sections = false) : ¬ Delivers .contents c := by
  intro h
  have good := h ("sections",c.sections) (by simp [Case.conditions])
    (by change owner "sections" = .contents; decide)
  exact Bool.false_ne_true (bad.symm.trans good)

private theorem badEntry {c : Case} (bad : c.enters = false) : ¬ Delivers .layout c := by
  intro h
  have good := h ("entry point",c.enters) (by simp [Case.conditions])
    (by change owner "entry point" = .layout; decide)
  exact Bool.false_ne_true (bad.symm.trans good)

/-- Both writes open, but the return-only file cannot supply the PC32 instruction. -/
theorem wrongFile : ¬ Delivers .contents { PC.case with file := Original.opened } := by
  apply badSections
  decide_cbv

/-- The correct file still needs its own placement. Drop all the bases. -/
theorem missingBases :
    ¬ Delivers .layout { PC.case with places := { PC.places with base := {} } } := by
  apply badEntry
  decide_cbv

#print axioms missingBases
#print axioms wrongFile
end LinkReference.Equivalence.DriverPositiveExample
