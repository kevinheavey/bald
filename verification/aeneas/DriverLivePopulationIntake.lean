import DriverLivePopulationResult
import DriverLoadedObjectsIntake
import DriverPositiveExampleInput

/-! Restore object and file-index coverage at the native expanded group.
The worker equation keeps the actual occurrence and disk bytes together.
The command, front end and expanded driver continuation remain separate. -/
namespace DriverLivePopulation
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std
open DriverLoadedObjects (View)
open LinkReference.Equivalence
open DriverProductionObserve
open DriverProductionRoot (Front Inputs Raw)
open DriverFreshExits (argv)
open DriverEagerPopulation (Prepared)
open LinkReference.Equivalence.DriverPositiveExample

variable {T : LinkRoutes.Types} {σ ε G R D L : Type}
  [bald_input_materialize.Foreign σ] [bald_input_materialize.Calls σ]
  (v : View σ T.Object) (par : G → bald_par.Par) (storage : G → Storage σ)
  (n : Names) (flags : DriverQuietReports.Flags)
  (r : Native T ε G (Prepared T.Object) R D L) (raw : G → Inputs T.Object) (unsupported : ε)

noncomputable def sites :=
  LinkReference.Equivalence.DriverLoadedObjects.sites v par storage (fun _ => .Executable) r raw
    (fun g => quiet v (par g) (storage g) n flags) unsupported

variable {flags} {front : Front T} {x : T.Settings} {fs : CoreLink.Files}

theorem loaded (wide : System.Platform.numBits = 64) (silent : DriverQuietReports.Quiet flags)
    (g : G) (direct : Direct v ((raw g).map Raw.object)) (small : (raw g).length ≤ U32.max) :
    let s := sites v par storage n flags r raw unsupported
    ∃ p, s.load g = .ok p ∧ s.objects p = (raw g).map Raw.object ∧
      p.fileIndices = List.range (raw g).length :=
  LinkReference.Equivalence.DriverLoadedObjects.loaded v par storage (fun _ => .Executable) r raw
    (fun i => quiet v (par i) (storage i) n flags) unsupported wide g
      (normal v _ _ n silent direct (by simpa using small))

noncomputable def intake (wide : System.Platform.numBits = 64) (silent : DriverQuietReports.Quiet flags)
    (run : r.run fs argv = (r.expand fs argv).bind r.expanded)
    (workers : (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups front fs x).mapM id).map (x,·))
    (expanded : ∀ g, r.expand fs argv = .ok g →
      r.expanded g = ((sites v par storage n flags r raw unsupported).load g).bind r.finish)
    (direct : ∀ g, r.expand fs argv = .ok g → Direct v ((raw g).map Raw.object)) :
    Intake (sites v par storage n flags r raw unsupported) front fs x := by
  apply LinkReference.Equivalence.DriverLoadedObjects.intake v par storage (fun _ => .Executable) r raw
    (fun i => quiet v (par i) (storage i) n flags) unsupported wide run workers expanded
  intro g reached
  apply normal v _ _ n silent (direct g reached)
  rw [serialGroups,reached] at workers
  cases made : DriverProductionRoot.expand front fs x paths with
  | none => rw [made] at workers; cases workers
  | some us =>
    rw [made] at workers
    have same : raw g = us := congrArg Prod.snd (Option.some.inj workers)
    rw [List.length_map,same,(DriverProductionRoot.expand_iff.mp made).1]
    exact show 2 ≤ U32.max by scalar_tac

/-- Observe the same byte buffer as BaldStage.bytesOf. -/
def buffer {α : Type} (v : View σ α) (a : α) : ByteArray :=
  ⟨((v.file a).data.val.map fun b => b.val.toUInt8).toArray⟩

/-- The same two PC32 reads, in operand order, at both object cuts.
No assumption on load, the selected mask, report success or indices. -/
theorem reached (tail : LinkRoutes.Calls T) (wide : System.Platform.numBits = 64)
    (silent : DriverQuietReports.Quiet flags)
    (reads : Reads front PC.files x (buffer v))
    (origins : ∀ i (h : i < paths.length) d u, PC.files.read paths[i] = some d →
      front.eager x i paths[i] d = some u →
      (∃ fit : paths[i].toByteArray.size ≤ U32.max, (v.file u).name = toStr paths[i] fit) ∧
      ((v.file u).origin.archive_name_len.val = 0 ∨
       (v.file u).origin.archive_name_len.val = 2147483648))
    (workers : (r.expand PC.files argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups front PC.files x).mapM id).map (x,·)) :
    let s := sites v par storage n flags r raw unsupported
    ∃ g p a b, s.expand PC.files argv = .ok g ∧ r.settings g = x ∧
      raw g = [⟨"a.o",PC.first,a⟩,⟨"b.o",LinkShared.second,b⟩] ∧
      buffer v a = PC.first ∧ buffer v b = LinkShared.second ∧
      (v.file a).name = toStr "a.o" ∧ (v.file b).name = toStr "b.o" ∧
      s.load g = .ok p ∧ s.objects p = [a,b] ∧ p.fileIndices = [0,1] ∧
      LinkRoutes.Ideal.objects (DriverProductionRoot.calls front tail) PC.files argv =
        some (s.objects p) := by
  obtain ⟨a,first,left⟩ := reads.eager 0 (by decide) PC.first rfl
  obtain ⟨b,second,right⟩ := reads.eager 1 (by decide) LinkShared.second rfl
  obtain ⟨⟨_,name₀⟩,direct₀⟩ := origins 0 (by decide) PC.first a rfl first
  obtain ⟨⟨_,name₁⟩,direct₁⟩ := origins 1 (by decide) LinkShared.second b rfl second
  have made : DriverProductionRoot.expand front PC.files x paths =
      some [⟨"a.o",PC.first,a⟩,⟨"b.o",LinkShared.second,b⟩] := by
    refine DriverProductionRoot.expand_iff.mpr ⟨rfl,?_⟩
    rintro (_ | _ | i) h
    · exact ⟨PC.first,a,rfl,first,rfl⟩
    · exact ⟨LinkShared.second,b,rfl,second,rfl⟩
    · simp [paths] at h
  rw [serialGroups,made] at workers
  cases hit : r.expand PC.files argv with
  | error e => rw [hit] at workers; cases workers
  | ok g =>
    rw [hit] at workers
    have same := congrArg Prod.snd (Option.some.inj workers)
    change raw g = [⟨"a.o",PC.first,a⟩,⟨"b.o",LinkShared.second,b⟩] at same
    have direct : Direct v ((raw g).map Raw.object) := by
      rw [same]
      change Direct v [a,b]
      intro u mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact direct₀
      · exact direct₁
    obtain ⟨p,ok,objs,ids⟩ := loaded v par storage n r raw unsupported wide silent g
      direct (by rw [same]; exact show 2 ≤ U32.max by scalar_tac)
    rw [same] at objs ids
    refine ⟨g,p,a,b,hit,congrArg Prod.fst (Option.some.inj workers),same,left,right,name₀,name₁,ok,objs,ids,?_⟩
    rw [DriverProductionRoot.objects front tail reads.command,made,objs]
    rfl

#print axioms loaded
#print axioms intake
#print axioms reached
end DriverLivePopulation
