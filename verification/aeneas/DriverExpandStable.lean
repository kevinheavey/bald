import DriverExpandStableFields
import DriverDiskCommandNative

/-! Recover the entire native expansion from a successful representative.
Workers alone loses both error payloads and private registers of G.
The additional local observations below are of the individual workers,
the mutable walk and the ExpandedInputs fields at return. No pack
function, second successful expansion, setup or load is required. -/
namespace LinkReference.Equivalence.DriverExpandStable
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionRoot (Front Raw Inputs expand worker calls between)
open DriverProductionObserve (Native paths Entry serial)
open DriverProductionRoot.Groups.Mutable (Walk Change Dirs visit)
open DriverProductionRoot.Groups.Mutable.Snapshot (Note callbacks)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads Scope original)
open DriverUnifiedScope (InputKind snapshot)
open DriverMemberEntry (pair)
open DriverDiskCommand (Context Workers)
open DriverRouteEvidence.Witness (j1 src o1)
open DriverScopeJoin (Caller Within Execution)
open DriverCallerSelection (projected)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {T : Types} {ε G P R D L Script : Type}
  {r : Native T ε G P R D L} {f : Front T} {fs disk : Files} {k : InputKind}
  {view : G → Fields T.Object Script} {settings : Context → T.Settings}

/-- Only require the return projection on supported post-walk vectors.
In particular errors, including errors replaced by retries, have no
prescribed payload. The step cut is Mutable.exactStep for a translated
row with these callbacks. -/
def Observed (r : Native T ε G P R D L) (f : Front T)
    (view : G → Fields T.Object Script) (d : Files) (x : T.Settings) : Prop :=
  ∃ (D I : Type) (c : DriverProductionRoot.Groups.Mutable.Calls D ε I (Raw T.Object))
      (notes : Nat → Except ε (Raw T.Object) → List (Nat × D))
      (xs : List (Note D)) (one : Fin paths.length → Except ε (Raw T.Object))
      (step : Nat → Dirs D → Except ε (Raw T.Object) → Change D ε (Raw T.Object) → Prop)
      (out : List (Except ε (Raw T.Object)) × Dirs D),
    c.target = none ∧
    (∀ i, (one i).toOption = worker f d x paths i) ∧
    (∀ i ds g e, step i ds g e ↔ e = visit (callbacks c notes) i ds g) ∧
    Walk step paths.length 0 ((List.finRange paths.length).map one)
      (DriverProductionRoot.Groups.Mutable.Snapshot.snapshot xs) out ∧
    ∀ rows fields, out.1.mapM Except.toOption = some rows → finish rows = some fields →
      (r.expand d argv).toOption.map (fun g => (r.settings g,view g)) = some (x,fields)

theorem returned {x : T.Settings} {u v : T.Object}
    (read : Reads fs k) (seen : Observed r f view fs x)
    (left : f.eager x 0 "a.o" (DriverScopeDisk.first k) = some u)
    (right : f.eager x 1 "b.o" LinkShared.second = some v) :
    (r.expand fs argv).toOption.map (fun g => (r.settings g,view g)) =
      some (x,⟨pair k u v,[0,1],
        ((DriverScopeDisk.first k).size + LinkShared.second.size).toUInt64,[]⟩) := by
  obtain ⟨D,I,c,notes,xs,one,step,out,initial,each,cut,walk,ret⟩ := seen
  have a := each ⟨0,by decide⟩
  have b := each ⟨1,by decide⟩
  simp [worker,paths,read.readA,left] at a
  simp [worker,paths,read.readB,right] at b
  have rows : ((List.finRange paths.length).map one).mapM Except.toOption =
      some (pair k u v) := by
    change [one ⟨0,by decide⟩,one ⟨1,by decide⟩].mapM Except.toOption = _
    simp [List.mapM_cons,a,b,pair]
  obtain ⟨ys,run,_⟩ := DriverMemberEntry.unproject c notes step cut
    ((List.finRange paths.length).map one) xs out walk
  obtain ⟨before,after⟩ := DriverMemberEntry.handoff c notes initial rows xs (out.1,ys)
  have fixed := (Prod.mk.inj (after.mp run)).1.trans before.symm
  apply ret (pair k u v) _ (by rw [fixed]; exact rows)
  exact two _ _ (sized k)

/-- On the representative only, invert the worker comparison to recover
both eager calls. Equal file bytes need not give equal stamped objects. -/
theorem operands {g : G} {raw : G → Inputs T.Object} (read : Reads disk k)
    (w : Workers settings f raw r disk)
    (ok : r.expand disk argv = .ok g) :
    let x := settings (j1,src,o1)
    ∃ u v, f.eager x 0 "a.o" (DriverScopeDisk.first k) = some u ∧
      f.eager x 1 "b.o" LinkShared.second = some v := by
  have eq := w _ (DriverDiskCommand.prepared read)
  rw [ok,DriverProductionObserve.serialGroups] at eq
  obtain ⟨_,batch,_⟩ := Option.map_eq_some_iff.mp eq.symm
  obtain ⟨_,rows⟩ := DriverProductionRoot.expand_iff.mp batch
  obtain ⟨a,u,ra,left,_⟩ := rows 0 (by decide)
  obtain ⟨b,v,rb,right,_⟩ := rows 1 (by decide)
  cases Option.some.inj (ra.symm.trans read.readA)
  cases Option.some.inj (rb.symm.trans read.readB)
  exact ⟨u,v,left,right⟩

/-- Adapter for callers already proving DriverMemberEntry.Observed.
A pack may keep more registers than ExpandedInputs. No inverse for pack,
per-disk Workers, or eager success hypotheses are needed. -/
theorem ofObserved {g : G} {raw : G → Inputs T.Object}
    {pack : T.Settings → Inputs T.Object → G}
    (a : Reads fs k) (b : Reads disk k) (w : Workers settings f raw r disk)
    (ok : r.expand disk argv = .ok g)
    (here : DriverMemberEntry.Observed r f pack fs (settings (j1,src,o1)))
    (there : DriverMemberEntry.Observed r f pack disk (settings (j1,src,o1))) :
    r.expand fs argv = r.expand disk argv := by
  obtain ⟨u,v,left,right⟩ := operands b w ok
  exact (DriverMemberEntry.opened r f pack a here left right).1.trans
    (DriverMemberEntry.opened r f pack b there left right).1.symm

/-- The representation law is explicit. Settings and the four fields
must account for G. For a group retaining other private data this can
fail even on two successful returns. -/
def Complete (r : Native T ε G P R D L) (view : G → Fields T.Object Script) :=
  Function.Injective fun g => (r.settings g,view g)

theorem stable {g : G} (complete : Complete r view)
    (a : Reads fs k) (b : Reads disk k)
    (w : Workers settings f (fun g => (view g).units) r disk)
    (ok : r.expand disk argv = .ok g)
    (here : Observed r f view fs (settings (j1,src,o1)))
    (there : Observed r f view disk (settings (j1,src,o1))) :
    r.expand fs argv = r.expand disk argv := by
  obtain ⟨u,v,left,right⟩ := operands b w ok
  have eq := (returned a here left right).trans (returned b there left right).symm
  rw [ok] at eq ⊢
  cases h : r.expand fs argv <;> rw [h] at eq
  · cases eq
  · exact congrArg Except.ok (complete (Option.some.inj eq))

/-- The very same native group survives the implied-member call.
Only the first worker owes a header observation, on its actual object.
No condition on the fallback or the second machine. -/
theorem member {g : G} (ops : DriverMemberEntry.Ops ε (Raw T.Object))
    (fallback : G → Except ε G) (header : Raw T.Object → DriverMemberEntry.Fields)
    (path : DriverMemberEntry.Path ops header)
    (a : Reads fs k) (b : Reads disk k)
    (w : Workers settings f (fun g => (view g).units) r disk)
    (ok : r.expand disk argv = .ok g)
    (here : Observed r f view fs (settings (j1,src,o1)))
    (machine : ∀ u, f.eager (settings (j1,src,o1)) 0 "a.o" (DriverScopeDisk.first k) = some u →
      (header ⟨"a.o",DriverScopeDisk.first k,u⟩).1 =
        Relr.Elf.number (DriverScopeDisk.first k) 18 2) :
    ∃ h, r.expand fs argv = .ok h ∧
      DriverMemberEntry.member ops (fun y => (view y).units) fallback h = .ok h := by
  obtain ⟨u,v,left,right⟩ := operands b w ok
  have ret := returned a here left right
  cases expansion : r.expand fs argv with
  | error => rw [expansion] at ret; cases ret
  | ok h =>
    rw [expansion] at ret
    have units : (view h).units = pair k u v :=
      congrArg (fun p : T.Settings × Fields T.Object Script => p.2.units) (Option.some.inj ret)
    exact ⟨h,rfl,(DriverMemberEntry.returned ops _ fallback path units
      ((machine u left).trans (DriverMemberEntry.firstHeader k))).2⟩

/-- Supply the native equality to ofExpansion. The representative
provides the only successful expansion and the only Workers equation.
The projected command reads that very result. -/
theorem joined {u : Caller r} {t : Calls T}
    (complete : Complete r view)
    (sample : ∀ k, Within k →
      Workers settings f (fun g => (view g).units) r (snapshot k) ∧
      ∃ e : Execution u (projected r (fun g => (view g).units) f) t (snapshot k), e.Local k)
    (seen : ∀ fs k, Reads fs k → Within k →
      Observed r f view fs (settings (j1,src,o1)))
    (enter : ∀ fs k, Reads fs k → Within k → ∀ g pop, r.expand fs argv = .ok g → r.load g = .ok pop →
      Entry (DriverDiskCommand.atDisk u fs) fs argv g pop) :
    SystemEquivalentIfFor DriverGnuDomain.inv Scope u.link ∧
    DrivesFor (i := between T) (calls (projected r (fun g => (view g).units) f) t)
      DriverGnuDomain.inv serial Scope u.link := by
  apply DriverScopeJoin.ofExpansion (fun k h => (sample k h).2) _ enter
  intro d kind read within
  obtain ⟨w,e,_⟩ := sample kind within
  have eq := stable complete read (original kind) w e.entry.opened
    (seen d kind read within) (seen _ kind (original kind) within)
  exact ⟨by unfold projected; simp only [eq],eq⟩

#print axioms member
#print axioms joined
#print axioms returned
#print axioms operands
#print axioms ofObserved
#print axioms stable
end LinkReference.Equivalence.DriverExpandStable
