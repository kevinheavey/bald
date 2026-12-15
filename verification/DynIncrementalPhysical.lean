import DynIncremental
import DynGroup

/-! Relate the incremental index allocation to files reopened through
PT_DYNAMIC. Never equate a consumer's VERSYM number to a provider's. -/
namespace Relr.Dynamic.Incremental

structure Opened where
  obj : Dso
  pool : VersionTable.Pool
  parsed : VersionTable.pool obj.src.bytes obj.dir.ss obj.dir.ts obj.dir.strs obj.raw.length = .ok pool

def reopen (b : ByteArray) : Except String Opened := do
  let ⟨o,_⟩ ← readObject ⟨b,0,none⟩
  match h : VersionTable.pool o.src.bytes o.dir.ss o.dir.ts o.dir.strs o.raw.length with
  | .error e => throw e
  | .ok t => return ⟨o,t,h⟩

def Opened.table (o : Opened) : Table :=
  o.pool.aliases.filterMap fun a => a.provider.map fun p => (a.index,p,a.name)

def Opened.must (o : Opened) : List Nat :=
  o.pool.aliases.filterMap fun a =>
    if a.provider.isSome && !a.weak then some a.index else none

def Opened.aliases (o : Opened) : List (NameBytes × Version) :=
  o.obj.symbols.filterMap fun s =>
    if s.defined then s.versionName.map fun n => (s.name,⟨n,s.hiddenVersion,none⟩) else none

def Opened.image (o : Opened) : Image :=
  ⟨o.table,o.must,o.obj.vers.definitions,o.aliases⟩

def Opened.revision (o : Opened) (replace : Bool) : Revision :=
  let ds := (o.obj.raw.zip o.obj.vers.entries).filterMap fun (s,v) =>
    v.bind fun ver => ver.provider.map fun p => Demand.mk (p,ver.name) (s.info / 16 == 2)
  ⟨ds,o.obj.vers.definitions,o.aliases,replace⟩

/-- Compare the version attached to each symbol, with binding and visibility.
The special index 2 semantics apply to definitions only. -/
def rows (o : Opened) :=
  o.obj.symbols.map fun s => { s with addr := 0, legacy := s.defined && s.legacy }

def contracts (o : Opened) :=
  o.pool.aliases.map fun a => (a.provider,a.name,a.weak,a.requestHidden,a.parents)

def checkPair (previous : Image) (warm cold : Opened) (replace : Bool) : Bool :=
  let plan := publish previous (cold.revision replace)
  decide ((rows warm).Perm (rows cold)) &&
    decide ((contracts warm).Perm (contracts cold)) &&
    decide (warm.table.Perm plan.table) && decide (warm.must.Perm plan.must) &&
    warm.image.definitions == plan.definitions && warm.aliases == plan.aliases

private theorem transfer {a b : Image} {r : Revision}
    (t : a.table.Perm b.table) (s : a.must.Perm b.must)
    (defs : a.definitions = b.definitions) (aliases : a.aliases = b.aliases)
    (ok : Correct b r) : Correct a r := by
  refine ⟨⟨fun e he => ok.valid.1 e (t.mem_iff.mp he),
    (t.map Prod.fst).nodup_iff.mpr ok.valid.2.1,
    (t.map Prod.snd).nodup_iff.mpr ok.valid.2.2⟩,?_,defs.trans ok.definitions,aliases.trans ok.aliases⟩
  intro k req
  rw [← ok.exact k req]
  simp only [Observes, t.mem_iff, s.mem_iff]

theorem pair_exact {p : Image} {a b : Opened} {replace : Bool}
    (prev : Valid p.table) (ok : checkPair p a b replace) :
    Correct a.image (b.revision replace) ∧ (rows a).Perm (rows b) ∧
      (contracts a).Perm (contracts b) := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  exact ⟨transfer ok.1.1.1.2 ok.1.1.2 ok.1.2 ok.2 (published p prev _),
    ok.1.1.1.1.1,ok.1.1.1.1.2⟩

structure Edit where
  warm : Opened
  cold : Opened
  replace : Bool

def replay (p : Image) : List Edit → Bool
  | [] => true
  | e :: es => checkPair p e.warm e.cold e.replace && replay e.warm.image es

/-- Each step starts from the actual last publication, including its
sparse indices. The next step can be a replacement or a fresh fallback. -/
theorem replay_exact (p : Image) (ok : Valid p.table) (es : List Edit)
    (h : replay p es) :
    ∀ e ∈ es, Equivalent e.warm.image (fresh (e.cold.revision e.replace)) ∧
      (rows e.warm).Perm (rows e.cold) ∧ (contracts e.warm).Perm (contracts e.cold) := by
  induction es generalizing p with
  | nil => simp
  | cons e es ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨out,r,c⟩ := pair_exact ok step
    exact List.forall_mem_cons.mpr
      ⟨⟨agreement out (render_exact [] (by simp [Valid,keys]) _),r,c⟩,ih _ out.valid rest⟩

end Relr.Dynamic.Incremental
