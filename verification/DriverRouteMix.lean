import DriverRouteGuardsExecution

/-! A store-level writer for the guarded two-object command. Keep the
guard model's selection, scan and layout tokens. Replace its extent and
all nonempty writer calls. Neither the reference output nor a successful
replay is an input to the linker. The call order is still the guarded
left-first schedule. Only the interleaving of the writer jobs varies. -/
namespace LinkReference.Equivalence.DriverRouteMix
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverFreshExits (argv Pool)
open DriverPositiveExample.PC (files program first image)
open DriverRouteReady.Controls (types meaning)
open DriverRouteFresh (DirectOrder)
open DriverExitPair (hands checks got)
open DriverWitness (passes)
open DriverRouteGuards (input hint recount scheduled guards observation materialized)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- No dynamic stores for this pair. Notes belong to the
content worker. The empty jobs still participate in the join. -/
structure Jobs where
  size : Nat
  content : Content
  frames : Stores
  tables : Stores
  headers : Stores

variable (j : Jobs) (mix : Nat → List Stores → ByteArray)

def Jobs.queue : List Stores :=
  [j.content.inputs ++ j.content.notes,[],j.frames,j.tables,j.headers]

def Jobs.Separated : Prop :=
  LinkRoutes.Apart [j.content.inputs,[],j.frames,j.content.notes,j.tables,j.headers]

def Jobs.result := j.queue.foldl write (zeros j.size)

def writer (nextHint : Option Nat) : Calls types.types :=
  { DriverRouteGuards.fixture nextHint .empty with
    extent := fun _ _ _ _ _ => some j.size
    contents := fun _ _ _ _ _ => some j.content
    unwind := fun _ _ _ _ _ => some j.frames
    tables := fun _ _ _ _ _ => some j.tables
    headers := fun _ _ _ _ _ => some j.headers }

def calls := writer j (hint recount)

def linker (disk : DriverFreshExits.State) (pool : Pool) : Linker :=
  fun fs args => do
    let xs ← DriverRouteGuards.schedule disk pool
    let s ← replay (calls j) mix fs args xs (start (calls j))
    s.out

theorem faithful (sep : j.Separated) : Faithful (calls j) files argv where
  overlap := by intro x xs raw us d s e z _ _ _ _ _ _ h; cases h
  apart := by
    intro p o a one two three four five _ _ _ h1 h2 h3 h4 h5
    cases h1; cases h2; cases h3; cases h4; cases h5
    exact sep

/-- Reduction only needs the hint decision. In particular, even before
separation, identify returns precisely the buffer from this queue. -/
theorem played :
    ∃ s, replay (calls j) mix files argv passes (start (calls j)) = some s ∧
      s.objects = some [first,LinkShared.second] ∧ s.size = some j.size ∧
      s.contents = some j.content ∧ s.dynamic = some [] ∧ s.unwind = some j.frames ∧
      s.tables = some j.tables ∧ s.headers = some j.headers ∧
      s.out = some (mix j.size j.queue) := by
  have last : hint recount = none := (DriverRouteGuards.fits image.layout.fileEnd).stop _ _
  rw [calls,last]
  let c := writer j none
  exact ⟨(replay c mix files argv passes (start c)).getD (start c),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {j mix} {disk : DriverFreshExits.State}

theorem serial (sep : j.Separated) (legal : Threads mix) :
    mix j.size j.queue = j.result := by
  obtain ⟨all,h,eq⟩ := legal j.size j.queue
  exact eq.trans (threads h (together sep) _)

private def policy (j : Jobs) (p) (hp : Stage.inputs (calls j) files argv = some p) :
    DriverLastHint.Policy (calls j) p := by
  cases Option.some.inj (hp.symm.trans (DriverRouteGuards.selected .empty))
  exact ⟨DriverRouteGuards.settings program.options,DriverRouteGuards.report recount,
    fun _ => id,fun _ => some (1 : Nat),fun _ => rfl⟩

/-- Recover the retained program and the successful stages from the same
state that receives the interleaved stores. -/
theorem execution (missing : disk.cache.bind files.read = none) (pool : Pool)
    (sep : j.Separated) (legal : Threads mix) :
    DrivesFor (calls j) DriverFreshExits.driver mix meaning.on (linker j mix disk pool) ∧
    linker j mix disk pool files argv = some j.result ∧
    Stage.link (calls j) files argv = some j.result ∧
    ∃ s, replay (calls j) mix files argv passes (start (calls j)) = some s ∧
      s.out = some j.result ∧ DriverRouteReady.retained s = some input ∧
      ∃ t f a extra kept, DriverRouteLast.Exact (calls j) s input t f a ∧
        Ready (driven (calls j)) meaning files argv program extra kept input t
          ((calls j).sections f,a) := by
  obtain ⟨s,run,objs,_,_,_,_,_,_,out⟩ := played j mix
  rw [serial sep legal] at out
  have material := materialized objs
  have obs := (observation missing material pool passes).mpr (scheduled missing pool).2
  have extracted : DirectOrder checks.extracted := by unfold DirectOrder; decide
  have visits : DirectOrder checks.visits := by unfold DirectOrder; decide
  have ordinary : ∀ p hp a, Stage.addresses (calls j) p (calls j).first = some a →
      DriverLastHint.Ordinary (policy j p hp).setting ((policy j p hp).report a) := by
    intro p hp a _
    cases Option.some.inj (hp.symm.trans (DriverRouteGuards.selected .empty))
    exact DriverRouteGuards.fits a
  obtain ⟨valid,exec,pure_,_,_,p,t,f,a,extra,kept,same,hp,exact_,ready⟩ :=
    DriverRouteReady.ready rfl DriverRouteReady.Controls.linked hands (guards missing).1
      material extracted visits got obs run out (faithful j sep) legal (policy j)
      ordinary (DriverRouteGuards.choice .empty)
      (fun _ _ _ t chosen _ => DriverSlotPair.sound rfl chosen t)
  cases Option.some.inj (hp.symm.trans (DriverRouteGuards.selected .empty))
  have result : linker j mix disk pool files argv = some j.result := by
    simp only [linker,(scheduled missing pool).1,Option.bind_eq_bind,Option.bind_some,run,out]
  obtain ⟨b,hb,stage⟩ := (LinkRoutes.driver (faithful j sep) legal valid exec).1 rfl
  cases Option.some.inj (hb.symm.trans out)
  refine ⟨?_,result,stage,s,run,out,same,t,f,a,extra,kept,exact_,ready⟩
  rintro _ _ ⟨rfl,rfl⟩ _
  exact ⟨true,passes,s,valid,exec,fun _ => pure_,result.trans out.symm⟩

/-- Even a single legal store history suffices. Extend it to a total
scheduler by using the serial scheduler on unrelated queues. -/
def dispatch (j : Jobs) (xs : Stores) (n : Nat) (q : List Stores) :=
  if q = j.queue then write (zeros n) xs else DriverWitness.mix n q

theorem legalDispatch {xs} (h : Mixed j.queue xs) : Threads (dispatch j xs) := by
  intro n q
  unfold dispatch
  split
  · subst q
    exact ⟨xs,h,rfl⟩
  · exact DriverWitness.together.2.2.1 n q

theorem history (missing : disk.cache.bind files.read = none) (pool : Pool)
    (sep : j.Separated) {xs} (h : Mixed j.queue xs) :
    linker j (dispatch j xs) disk pool files argv = some (write (zeros j.size) xs) ∧
    write (zeros j.size) xs = j.result := by
  have eq : write (zeros j.size) xs = j.result := threads h (together sep) _
  exact ⟨(execution missing pool sep (legalDispatch h)).2.1.trans (congrArg some eq.symm),eq⟩

#print axioms played
#print axioms serial
#print axioms execution
#print axioms legalDispatch
#print axioms history
end
end LinkReference.Equivalence.DriverRouteMix
