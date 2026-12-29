import DriverComdatPrep

/-! The two COMDAT projections in Prepared and Gates. Only the table
entries for COMDAT and no-GC retention are installed. In particular
the native binder, its errors and its successful return are untouched. -/
namespace LinkReference.Equivalence.DriverComdatPrep
open LinkRoutes DriverProductionObserve

variable {T : Types} {ε G P R D L : Type}
  (q : Projection T ε) (t : Calls T) (x : T.Settings) (us : List T.Object)

/-- Exactly the remaining Prepared obligations, at the computed mask. -/
structure Rest where
  shards : T.Shards
  classes : T.Classes
  globals : t.globals x us = some shards
  classify : t.classify x us (dropped q us) = some classes
  off : t.collects x = false
  ordinary : t.overlaps x us (t.winners x us (dropped q us) shards) = false

variable {q t x us}

def prepared (plain : ∀ u ∈ us, Plain (q.header u)) (few : us.length ≤ 64)
    (rest : Rest q t x us) : Prepared (table q t) x us :=
  ⟨rest.shards,dropped q us,rest.classes,rest.globals,(prepareMask q t plain few).1,
    rest.classify,rest.off,rest.ordinary⟩

/-- This works for any witness the other forks construct. Uniqueness
of the returned mask ties it to the same subsequent call to keepAll. -/
theorem exactMask (plain : ∀ u ∈ us, Plain (q.header u)) (few : us.length ≤ 64)
    (p : Prepared (table q t) x us) :
    p.dropped = dropped q us ∧ (table q t).kept p.dropped = fun _ _ => true := by
  obtain ⟨ok,live⟩ := prepareMask q t (x := x) plain few
  have eq := Option.some.inj (p.comdat.symm.trans ok)
  exact ⟨eq,by rw [eq,live]⟩

theorem afterBind (plain : ∀ u ∈ us, Plain (q.header u)) (few : us.length ≤ 64)
    (p : Prepared (table q t) x us) {s : State T} {inputs binding}
    (cmd : s.command = some (x,inputs)) (objs : s.objects = some us)
    (ok : t.bind x us p.dropped p.winners = some binding)
    (fs : T.Files) (args : T.Args) :
    Does (table q t) serial fs args s
      (forks ++ [.call .bind true,.call .keepAll true]) (p.kept s binding) ∧
    (p.kept s binding).live = some (fun _ _ => true) := by
  refine ⟨DriverProductionObserve.append (p.prepare cmd objs) (p.keep cmd objs ok),?_⟩
  exact congrArg some (exactMask plain few p).2

/-- The native projection can use different implementations on grouped
files, on legacy hits, and on files that actually lost a section. -/
theorem nativeMask (plain : ∀ u ∈ us, Plain (q.header u)) (few : us.length ≤ 64)
    (p : Prepared (table q t) x us) (r : Sites T ε G P R D L) (pop : P)
    (native : Branches T.Object ε)
    (site : r.comdat pop = (dedup q.header native (r.objects pop)).map q.pack)
    (same : r.objects pop = us) :
    r.comdat pop = .ok p.dropped := by
  rw [site,same,fast native plain,(exactMask plain few p).1]
  rfl

#print axioms prepared
#print axioms exactMask
#print axioms afterBind
#print axioms nativeMask
end LinkReference.Equivalence.DriverComdatPrep
