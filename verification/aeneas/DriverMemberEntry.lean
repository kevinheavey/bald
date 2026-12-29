import DriverMemberEntryCall
import DriverProductionObserveInput
import DriverScopeDisk

/-! Direct GNU expansion at the Entry.opened boundary. The observation
relates the native leaf to the *output* of the ordered group walk. The
two independent worker observations are made before any retries. Packing
includes the unchanged One placement and all other registers of G, so
its disk independence is a substantive remaining representation law. -/
namespace LinkReference.Equivalence.DriverMemberEntry
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native paths)
open DriverProductionRoot (Front Inputs Raw expand worker)
open DriverProductionRoot.Groups.Mutable (Walk Change Dirs visit)
open DriverProductionRoot.Groups.Mutable.Snapshot (Note callbacks snapshot)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads)
open DriverUnifiedScope (InputKind)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L : Type}
  (r : Native T ε G P R D L) (f : Front T)
  (pack : T.Settings → Inputs T.Object → G)

/-- The worker error is kept opaque. The optional projection erases
errors only at the boundary to DriverProductionRoot.worker.
For the translated row use Mutable.Step and Mutable.exactStep with
the callbacks for this very directory history. -/
def Observed (fs : Files) (x : T.Settings) : Prop :=
  ∃ (D I : Type) (c : DriverProductionRoot.Groups.Mutable.Calls D ε I (Raw T.Object))
      (notes : Nat → Except ε (Raw T.Object) → List (Nat × D))
      (xs : List (Note D)) (one : Fin paths.length → Except ε (Raw T.Object))
      (step : Nat → Dirs D → Except ε (Raw T.Object) → Change D ε (Raw T.Object) → Prop)
      (out : List (Except ε (Raw T.Object)) × Dirs D),
    c.target = none ∧
    (∀ i, (one i).toOption = worker f fs x paths i) ∧
    (∀ i ds g e, step i ds g e ↔ e = visit (callbacks c notes) i ds g) ∧
    Walk step paths.length 0 ((List.finRange paths.length).map one) (snapshot xs) out ∧
    (r.expand fs argv).toOption = (out.1.mapM Except.toOption).map (pack x)

variable {fs : Files} {k : InputKind} {x : T.Settings} {u v : T.Object}

def pair (k : InputKind) (u v : T.Object) : Inputs T.Object :=
  [⟨"a.o",DriverScopeDisk.first k,u⟩,⟨"b.o",LinkShared.second,v⟩]

theorem opened (read : Reads fs k) (seen : Observed r f pack fs x)
    (left : f.eager x 0 "a.o" (DriverScopeDisk.first k) = some u)
    (right : f.eager x 1 "b.o" LinkShared.second = some v) :
    r.expand fs argv = .ok (pack x (pair k u v)) ∧
    expand f fs x paths = some (pair k u v) := by
  obtain ⟨D,I,c,notes,xs,one,step,out,initial,each,cut,walk,packed⟩ := seen
  have a := each ⟨0,by decide⟩
  have b := each ⟨1,by decide⟩
  simp [worker,paths,read.readA,left] at a
  simp [worker,paths,read.readB,right] at b
  have rows : ((List.finRange paths.length).map one).mapM Except.toOption =
      some (pair k u v) := by
    change [one ⟨0,by decide⟩,one ⟨1,by decide⟩].mapM Except.toOption = _
    simp [List.mapM_cons,a,b,pair]
  obtain ⟨ys,run,_⟩ := unproject c notes step cut ((List.finRange paths.length).map one) xs out walk
  have fixed := (handoff c notes initial rows xs (out.1,ys)).2.mp run
  rw [(Prod.mk.inj fixed).1] at packed
  change (r.expand fs argv).toOption = some (pack x (pair k u v)) at packed
  constructor
  · cases h : r.expand fs argv <;> rw [h] at packed
    · cases packed
    · exact congrArg Except.ok (Option.some.inj packed)
  · refine DriverProductionRoot.expand_iff.mpr ⟨rfl,?_⟩
    rintro (_ | _ | i) hi
    · exact ⟨_,_,read.readA,left,rfl⟩
    · exact ⟨_,_,read.readB,right,rfl⟩
    · simp [paths] at hi; omega

variable (ops : Ops ε (Raw T.Object)) (raw : G → Inputs T.Object)
  (fallback : G → Except ε G) (fields : Raw T.Object → Fields)

/-- The same post-walk batch supplies the worker equation used by
DriverDriveMember.Workers and DriverProductionObserve.Intake. -/
theorem workers (read : Reads fs k) (seen : Observed r f pack fs x)
    (left : f.eager x 0 "a.o" (DriverScopeDisk.first k) = some u)
    (right : f.eager x 1 "b.o" LinkShared.second = some v)
    (settings : r.settings (pack x (pair k u v)) = x)
    (units : raw (pack x (pair k u v)) = pair k u v) :
    (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((DriverProductionObserve.groups f fs x).mapM id).map (x,·) := by
  obtain ⟨op,batch⟩ := opened r f pack read seen left right
  rw [DriverProductionObserve.serialGroups,op,batch]
  simp only [Except.toOption,Option.map_some,settings,units]
  rfl

theorem firstHeader (k : InputKind) :
    Relr.Elf.number (DriverScopeDisk.first k) 18 2 = 62 := by
  cases k <;> kernel_rfl

/-- These are the four local cuts of DriverDriveMember.Mir. Only the
first occurrence needs a machine observation, even on the repeat. -/
theorem direct (path : Path ops fields) (read : Reads fs k) (seen : Observed r f pack fs x)
    (left : f.eager x 0 "a.o" (DriverScopeDisk.first k) = some u)
    (right : f.eager x 1 "b.o" LinkShared.second = some v)
    (units : raw (pack x (pair k u v)) = pair k u v)
    (header : (fields ⟨"a.o",DriverScopeDisk.first k,u⟩).1 =
      Relr.Elf.number (DriverScopeDisk.first k) 18 2) :
    let g := pack x (pair k u v)
    r.expand fs argv = .ok g ∧ expand f fs x paths = some (pair k u v) ∧
    execute ops raw g = some (.ok (),g) ∧ member ops raw fallback g = .ok g := by
  obtain ⟨op,batch⟩ := opened r f pack read seen left right
  exact ⟨op,batch,returned ops raw fallback path units (header.trans (firstHeader k))⟩

#print axioms opened
#print axioms workers
#print axioms firstHeader
#print axioms direct
end LinkReference.Equivalence.DriverMemberEntry
