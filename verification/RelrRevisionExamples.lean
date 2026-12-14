import RelrRevisionLoader
import RelrPlannerSources

/-!
These inputs are actual linked files and ET_REL revisions. Only the
starting image goes to the source planner. All later images are used as
independent checks on its output, never as inputs to the patch generator.
-/
open Relr Relr.Elf Relr.Revision

private def readPairs : List String → IO (List (ByteArray × List ByteArray))
  | [] => pure []
  | path::dir::rest => do
    let os ← ["entry","north","east","south","west"].mapM fun name =>
      IO.FS.readBinFile (System.FilePath.mk dir / (name ++ ".o"))
    return (← IO.FS.readBinFile path, os) :: (← readPairs rest)
  | _ => throw (IO.userError "expected linked files paired with object directories")

private def workers (i : Nat) (ws : List Store.Write) : FileHistory.Schedule ws :=
  let s := FileHistory.defaultSchedule (1+i%13) ws
  {s with workers := s.workers.reverse, parallel := s.workers.reverse_perm.trans s.parallel}

private def exercise (b : ByteArray) (inputs : List ByteArray) (s : Start)
    (jobs : List Job) (refs : List (ByteArray × List ByteArray)) (delta : Bool)
    (objects := false) : IO Unit := do
  let select : Choice := if objects then Planner.byObject b inputs s jobs
    else fun _ => if delta then .delta else .full
  let program := build b s.layout select 0 s.plan jobs
  let projected := forecast b s.layout s.plan jobs
  let log := reports projected
  unless program.events.length == 10 && program.edits.length == 9 && reports program.events == log &&
      log.map Dual.Report.ok == [true,false,true,false,true,true,true,true,true] do
    throw (IO.userError s!"wrong source timeline {repr log}")
  unless log[1]? == some (.leftRefused .tooLarge) && log[3]? == some .rightRefused do
    throw (IO.userError "wrong refusal reasons")
  let incoming := program.edits.map fun edit =>
    match edit.request.cmd with
    | .patch _ rows _ _ => rows.length
    | _ => 0
  let expected := if objects then [2,6,6,8,8,0,2,6,8] else
    if delta then [1,6,6,8,8,0,2,3,4] else List.replicate 9 9
  unless incoming == expected do
    throw (IO.userError s!"unexpected incoming records {incoming}")
  let mut file := b
  let mut tick := 0
  let mut r := s.binding inputs
  for event in program.events.filter Option.isSome do
    let some (next,report) := event | throw (IO.userError "unexpected empty event")
    let some edit := program.edits[tick]? | throw (IO.userError "missing edit")
    let some (after,actual) := Cold.arrayStep s.layout.relr.fields
        (delta != (tick % 2 == 0)) workers tick file edit
      | throw (IO.userError s!"restart failed at {tick}")
    unless actual == report do throw (IO.userError "actual report differs")
    if !actual.ok then
      unless after.data == file.data do throw (IO.userError "refusal changed bytes")
    else
      r := next
    file := after
    let .ok parsed := Elf.parse file | throw (IO.userError "updated ELF rejected")
    let some (fresh,source) := refs[tick]? | throw (IO.userError "missing reference")
    let .ok v := Raw.inspect fresh source true | throw (IO.userError "fresh reference rejected")
    let .ok prediction := Raw.prediction r.inputs | throw (IO.userError "live prediction failed")
    let bias := 2^64 - tick - 1
    let seen := replay file parsed r.anchor bias parsed.ops.reverse r.sites
    unless seen == prediction && seen == replay fresh v.image v.anchor (tick+11) v.image.ops (v.fields.map Mixed.Field.site) do
      throw (IO.userError s!"divergent source observations after attempt {tick}")
    tick := tick + 1
  unless tick == 9 do throw (IO.userError "short trace")
  -- Compare a stop after every job to uninterrupted execution.
  let some (whole, actual) := execute b inputs jobs select
      (fun i _ => delta != (i % 2 == 0)) (fun _ => FileHistory.defaultSchedule 4096)
    | throw (IO.userError "whole history rejected")
  unless whole.data == file.data && actual == log do
    throw (IO.userError "restarted and uninterrupted executions differ")
  let invalid := (jobs.drop 1).take 2 ++ (jobs.drop 4).take 1
  let some (failed, rejected) := execute b inputs invalid
      select (fun _ _ => true) workers
    | throw (IO.userError "refusal sequence rejected")
  unless failed.data == b.data && rejected.map Dual.Report.ok == [false,false] do
    throw (IO.userError "failed history changed the original bytes")

def main (args : List String) : IO Unit := do
  let (b,inputs)::rest ← readPairs args | throw (IO.userError "missing initial file")
  let some s := start b inputs | throw (IO.userError "invalid starting checkpoint")
  unless headers b s.layout do throw (IO.userError "unsafe headers")
  let some l := s.view.image.relr | throw (IO.userError "missing RELR")
  let some t := s.view.image.other | throw (IO.userError "missing RELA")
  let a::c::f::more := rest | throw (IO.userError "short history")
  let job := fun os => Job.mk os l.address l.size t.address t.size
  let jobs := [job a.2, {job c.2 with relrCapacity := 0}, job [], job c.2,
    {job f.2 with relaCapacity := t.size - 1}, job f.2] ++ more.map (fun pair => job pair.2)
  for delta in [false,true] do
    exercise b inputs s jobs ([a,a,c,c,f] ++ more) delta
  exercise b inputs s jobs ([a,a,c,c,f] ++ more) false true
  -- Claim that the changed first contribution is unchanged. No ranges or
  -- new records may be silently omitted even on otherwise valid inputs.
  let some initial := propose b s.layout s.plan (job a.2) | throw (IO.userError "no first job")
  let .ok actual := Planner.changed (s.binding inputs) (job a.2) initial
    | throw (IO.userError "missing initial objects")
  let stale := actual.map (fun o => {o with old := {o.old with present := true}, fields := []})
  unless Planner.certify actual s.plan initial.request &&
      !Planner.certify stale s.plan initial.request &&
      !Planner.certify (actual ++ actual) s.plan initial.request do
    throw (IO.userError "invalid stale or duplicated contribution check")
  let fallback := build b s.layout (fun _ => .objects stale) 0 s.plan [job a.2]
  let [e] := fallback.edits | throw (IO.userError "missing fallback")
  let .patch _ full _ _ := e.request.cmd | throw (IO.userError "unexpected fallback")
  unless full.length == 9 do throw (IO.userError "did not replace all rows")
  let some (last,log) := relink b inputs (rest.map Prod.snd)
    | throw (IO.userError "source-only execution failed")
  unless log.length == 7 && log.all (fun result => result.any Dual.Report.ok) do
    throw (IO.userError "unexpected source-only refusals")
  let some (_,latest) := rest.getLast? | throw (IO.userError "missing latest revision")
  let .ok _ := Raw.inspect last latest true | throw (IO.userError "final raw re-audit failed")
  IO.println "Checked full, object and delta plans across eight source versions, failed edits and fresh links"
