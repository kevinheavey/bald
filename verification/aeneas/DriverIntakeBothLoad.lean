import DriverIntakeBothCommand

/-! Read at the actual words. Neither the source nor the worker is
redirected to the stripped invocation. -/
namespace LinkReference.Equivalence.DriverIntakeBoth
open Aeneas Aeneas.Std DriverProductionRoot DriverProductionObserve
open DriverColdIntake (Operands Sites parsed live Transfer transfer)
open DriverPositiveExample

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {τ G X H ε R D L : Type} [bald_input_materialize.Foreign τ]
  {i : BaldStage.Inner} {src : Bald.Source τ}
  {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  (o : Operands τ G X H) (r : Sites i τ ε G R D L) (b : Bool)

local notation "x" => settings b
local notation "args" => words b

/-- Only the two actual reader returns need a file name, archive
word and byte correspondence. The first header also feeds append_member. -/
structure Prefix (σ : Type) [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
    (src : Bald.Source τ) : Prop where
  cmd : src.command PC.files args = some (x,paths)
  read : ∀ j (h : j < paths.length) d, PC.files.read paths[j] = some d →
    ∃ u, (Bald.front i src).eager x j paths[j] d = some u ∧
      BaldStage.bytesOf u.file.data = d ∧
      (∃ fit : paths[j].toByteArray.size ≤ U32.max, u.file.name = toStr paths[j] fit) ∧
      (u.file.origin.archive_name_len.val = 0 ∨ u.file.origin.archive_name_len.val = 2147483648)
  leading : DriverDriveMember.Leading σ src PC.files x
  workers : (r.expand PC.files args).toOption.map (fun g => (r.settings g,o.units g)) =
    ((groups (Bald.front i src) PC.files x).mapM id).map (x,·)
  noForced : o.names.forced = []
  gnu : o.frame.ld_lld = false
  executable : o.frame.output_kind = .Executable
  silent : DriverQuietReports.Quiet o.reports
  scripts : ∀ g, r.expand PC.files args = .ok g → o.scripts g = []

theorem batch (tail : LinkRoutes.Calls (Bald.Types i τ))
    (layouts : bald_input_parse.Layouts σ) (h : Prefix o r b σ src) :
    ∃ g u w, r.expand PC.files args = .ok g ∧ r.settings g = x ∧
      o.units g = [⟨"a.o",PC.first,u⟩,⟨"b.o",LinkShared.second,w⟩] ∧
      BaldStage.bytesOf u.file.data = PC.first ∧ BaldStage.bytesOf w.file.data = LinkShared.second ∧
      u.file.name = toStr "a.o" ∧ w.file.name = toStr "b.o" ∧
      (DriverDriveMember.fields u).1 = 62 ∧
      DriverLivePopulation.Direct (parsed τ) [u,w] ∧
      LinkRoutes.Ideal.objects (calls (Bald.front i src) tail) PC.files args = some [u,w] := by
  obtain ⟨u,one,left,⟨_,n₀⟩,d₀⟩ := h.read 0 (by decide) PC.first rfl
  obtain ⟨w,two,right,⟨_,n₁⟩,d₁⟩ := h.read 1 (by decide) LinkShared.second rfl
  have made : expand (Bald.front i src) PC.files x paths =
      some [⟨"a.o",PC.first,u⟩,⟨"b.o",LinkShared.second,w⟩] := by
    refine expand_iff.mpr ⟨rfl,?_⟩
    rintro (_ | _ | j) hj
    · exact ⟨PC.first,u,rfl,one,rfl⟩
    · exact ⟨LinkShared.second,w,rfl,two,rfl⟩
    · simp [paths] at hj
  have work := h.workers
  erw [serialGroups (front := Bald.front i src) (fs := PC.files) («x» := settings b),made] at work
  cases hit : r.expand PC.files args with
  | error e => rw [hit] at work; cases work
  | ok g =>
    rw [hit] at work
    refine ⟨g,u,w,rfl,congrArg Prod.fst (Option.some.inj work),
      congrArg Prod.snd (Option.some.inj work),left,right,n₀,n₁,?_,?_,?_⟩
    · change (src.parse x 0 "a.o" PC.first).map (Bald.stamp src.origin 0) = some u at one
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp one
      obtain ⟨a,eq,plain⟩ := (fresh b).1.left
      have same : PC.first = a := Option.some.inj eq
      rw [← same] at plain
      exact DriverDriveMember.firstMachine layouts plain (h.leading _ v rfl hv)
    · intro z hz
      change z ∈ ([u,w] : List (BaldStage.Parsed τ)) at hz
      rcases List.mem_cons.mp hz with e | e
      · rw [e]; exact d₀
      · rw [List.mem_singleton.mp e]; exact d₁
    · have cmd : (Bald.front i src).command PC.files args = some (x,paths) := h.cmd
      rw [DriverProductionRoot.objects _ tail cmd,made]
      rfl

variable [bald_input_materialize.Calls τ] (unsupported : ε)

/-- Construct the complete load and its engine response in one step. -/
theorem population (wide : System.Platform.numBits = 64)
    (gnu : o.frame.ld_lld = false) (exe : o.frame.output_kind = .Executable)
    (silent : DriverQuietReports.Quiet o.reports) (g : G) (u w : BaldStage.Parsed τ)
    (rows : o.units g = [⟨"a.o",PC.first,u⟩,⟨"b.o",LinkShared.second,w⟩])
    (direct : DriverLivePopulation.Direct (parsed τ) [u,w]) :
    let p : DriverEagerPopulation.Prepared (BaldStage.Parsed τ) :=
      ⟨[u,w],[0,1],[],[],none,[],none,o.names.forced,none,[],none⟩
    (live o r unsupported).load g = .ok p ∧
    ∀ prior, Transfer o.worker o.arena (o.after none) o.names o.reports [u,w] prior p := by
  intro p
  have small : [u,w].length ≤ U32.max := by scalar_tac
  refine ⟨?_,transfer o.worker o.arena (o.after none) o.names o.reports [u,w]
    wide gnu exe silent direct small⟩
  have pop := DriverLivePopulation.population (parsed τ) (o.worker o.frame.par)
    (o.arena o.frame.input_context) o.names silent direct small
  unfold DriverLivePopulation.calls at pop
  simp only [live,DriverLivePopulation.sites,DriverLoadedObjects.sites,eagerSites,rows]
  erw [pop]
  rfl

#print axioms batch
#print axioms population
end LinkReference.Equivalence.DriverIntakeBoth
