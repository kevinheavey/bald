import DriverLoadedEntry
import DriverOrderedLoadLive
import DriverOriginPairEntry

/-! The worker files include delayed relocation rows. Keep those files
through the live dispatch, even if both arguments name the same input.
The caller equations still describe setup and the cut before finish. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverLoadedEntry
open DriverProductionRoot DriverProductionObserve DriverReadRanks
open DriverOriginPair (Pair ranks workers raw)
open DriverGnuDomain (argv)
open DriverLivePopulation (Storage Names)
open _root_.DriverLoadedObjects (View response)
open DriverPrepareLoaded (Frame RawInput prepare_link_expanded)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

attribute [local instance 2000] bald_input_materialize.Foreign.toForeign

variable {τ ρ H ε G R D L : Type} [bald_input_materialize.Foreign τ]
  [bald_input_rank.Foreign ρ] {c : Context Sample.World τ}
  {disk : CoreLink.Files} {p q : String} {xs : Groups.InputsOf ρ}
  {a b : ByteArray} {u v : BaldStage.Parsed τ} {keys : bald_input_name.NameHashKeys}
  {settings : LinkReference.Command.State → BaldStage.Settings}
  {i : BaldStage.Inner} {tail : LinkRoutes.Calls (i.types τ)}

/-- The indexed materializer replaces the file of this occurrence only. -/
def parsed (τ : Type) [bald_input_materialize.Foreign τ] : View τ (BaldStage.Parsed τ) :=
  ⟨fun x => x.file,fun x file => { x with file },fun _ => rfl,fun _ _ => rfl⟩

private theorem origin {rank} (h : DriverOriginPair.Slot c rank p a u) :
    (u.file.origin.archive_name_len.val = 0 ∨ u.file.origin.archive_name_len.val = 2147483648) ∧
      u.file.origin.rank = rank := by
  obtain ⟨native,_,eq⟩ := h.origin
  rw [eq]
  cases native
  · exact ⟨.inl rfl,rfl⟩
  · exact ⟨.inr rfl,rfl⟩

theorem directPair (made : Pair settings i tail c disk true p q xs a b u v keys) :
    DriverLivePopulation.Direct (parsed τ) [u,v] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact (origin made.left).1
  · exact (origin made.right).1

variable [bald_input_materialize.Calls τ]
  (worker : H → bald_par.Par) (arena : H → Storage τ)
  (f : Frame H) (n : Names) {flags : DriverQuietReports.Flags}
  (wide : System.Platform.numBits = 64) (gnu : f.ld_lld = false)
  (exe : f.output_kind = .Executable) (silent : DriverQuietReports.Quiet flags)
  {r : Native (i.types τ) ε G (DriverEagerPopulation.Prepared (BaldStage.Parsed τ)) R D L}
  (view : G → Inputs (BaldStage.Parsed τ)) (unsupported : ε)

local notation "live" => DriverLivePopulation.calls (parsed τ) (worker f.par) (arena f.input_context) n flags
local notation "s" => eagerSites r view (fun _ => live) unsupported
local notation "front" => Bald.front i (DriverReadJoin.source (reader c ranks) (DriverReadJoin.command settings))
local notation "args" => argv true [p,q]

include wide gnu exe silent in
theorem loaded (made : Pair settings i tail c disk true p q xs a b u v keys)
    (time : DirectInputOrder.Index [p,q] → Time)
    (run : r.run disk args = (r.expand disk args).bind r.expanded)
    (project : (r.expand disk args).toOption.map (fun g => (r.settings g,view g)) =
      (workers c disk xs time).map (settings (DriverStripParity.state true [p,q]),·))
    (next : ∀ g, r.expand disk args = .ok g → r.expanded g = ((s).load g).bind r.finish) :
    ∃ g pop, Entry s disk args g pop ∧
      (front).command disk args = some (r.settings g,[p,q]) ∧
      expand front disk (r.settings g) [p,q] = some (view g) ∧
      view g = raw p q a b u v ∧
      (s).objects pop = (view g).map Raw.object ∧
      pop.files = [u,v] ∧ pop.fileIndices = [0,1] ∧
      (pop.files.map (fun x => x.file.origin.rank)).zip pop.fileIndices =
        [(1024#u32,0),(2048#u32,1)] ∧
      (u.file.name = v.file.name ↔ p = q) ∧ u.file.origin ≠ v.file.origin ∧
      response (parsed τ) worker arena (prepare_link_expanded f (pop.files.map RawInput.Object)) =
        some ([.Eager u.file,.Eager v.file],none) := by
  obtain ⟨fresh,ys,res,shape,_⟩ :=
    DriverOrderedLoad.callbacks worker arena f n wide gnu exe silent (parsed τ) (directPair made)
      (show 2 ≤ U32.max by scalar_tac)
  have loads := loadAt (r := r) (view := view) (c := live) unsupported project (made.calls time) fresh
  obtain ⟨g,pop,entry,rows,_,cmd,batch,_⟩ :=
    DriverOriginPair.enter (r := s) made view time run project next (by
      intro g hit
      obtain ⟨z,ok,_⟩ := loads g hit
      exact ⟨z,ok⟩)
  obtain ⟨z,ok,files,ids⟩ := loads g entry.opened
  cases Except.ok.inj (entry.loaded.symm.trans ok)
  have order : pop.files = [u,v] := files
  obtain ⟨names,distinct⟩ := DriverOriginPair.identities made.left made.right
  refine ⟨g,pop,entry,cmd,batch,rows,by rw [rows]; exact files,order,ids,?_,names,distinct,?_⟩
  · rw [order,ids]
    change [(u.file.origin.rank,0),(v.file.origin.rank,1)] = [(1024#u32,0),(2048#u32,1)]
    rw [(origin made.left).2,(origin made.right).2]
  · rw [order]
    rw [shape] at res
    exact res

include wide gnu exe silent in
/-- On any of the three pilot disks, construct the pair from the two
reads. Even an error in finish preserves the occurrence evidence. On a
successful bind the real and projected commands select the same program. -/
theorem pilot
    (tail : LinkRoutes.Calls (i.types τ)) (readerGnu : c.storage.parse.lld.1 = false)
    {k : DriverUnifiedScope.InputKind} (reads : DriverScopeDisk.Reads disk k)
    (direct : List.Forall₂ DriverOriginPair.Direct xs.val paths)
    (time : DirectInputOrder.Index paths → Time)
    (run : r.run disk DriverFreshExits.argv = (r.expand disk DriverFreshExits.argv).bind r.expanded)
    (project : (r.expand disk DriverFreshExits.argv).toOption.map (fun g => (r.settings g,view g)) =
      (workers c disk xs time).map (settings (DriverStripParity.state true paths),·))
    (next : ∀ g, r.expand disk DriverFreshExits.argv = .ok g → r.expanded g = ((s).load g).bind r.finish) :
    ∃ g pop u v keys, Entry s disk DriverFreshExits.argv g pop ∧
      Pair settings i tail c disk true "a.o" "b.o" xs (DriverScopeDisk.first k) LinkShared.second u v keys ∧
      pop.files = [u,v] ∧ pop.fileIndices = [0,1] ∧
      (pop.files.map (fun x => x.file.origin.rank)).zip pop.fileIndices =
        [(1024#u32,0),(2048#u32,1)] ∧
      ∀ (prep : DriverProductionObserve.Prepared (calls front tail) (r.settings g) ((s).objects pop)),
        Gates s pop prep → ∀ z, r.bind pop = .ok z →
          LinkRoutes.Stage.inputs (calls front tail) disk DriverFreshExits.argv =
            some (DriverCallerSelection.selected s g pop z) ∧
          LinkRoutes.Stage.inputs (calls (DriverCallerSelection.projected s view front) tail)
            disk DriverFreshExits.argv = some (DriverCallerSelection.selected s g pop z) := by
  obtain ⟨u,v,keys,made⟩ := DriverOriginPair.scope settings i tail c wide readerGnu reads direct
  obtain ⟨g,pop,entry,cmd,batch,_,files,order,indices,ranked,_⟩ :=
    loaded (r := r) worker arena f n wide gnu exe silent view unsupported made time run project next
  refine ⟨g,pop,u,v,keys,entry,made,order,indices,ranked,?_⟩
  intro prep gates z bound
  exact selection (f := front) (tail := tail) entry cmd batch files gates bound

#print axioms directPair
#print axioms loaded
#print axioms pilot
end LinkReference.Equivalence.DriverLoadedEntry
