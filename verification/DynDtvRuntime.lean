import DynRuntime
import DynDtv

/-! Lower a dynamic TLS relocation group and descriptor argument to
mixed runtime cells. Re-read the installed words at each demand. -/
namespace Relr.Dynamic.Dtv

open Store

structure RuntimePlan where
  site : Nat
  modid : Nat
  offset : Nat
  entry : Nat
  arg : Nat
  generation : Nat

namespace RuntimePlan

def lower (g : Group) (bias modid entry arg generation : Nat) : RuntimePlan :=
  ⟨bias+g.site,modid,g.off,entry,arg,generation⟩

def slot (site word : Nat) : Runtime.Cell := ⟨site,.data (Runtime.word word)⟩

def cells (p : RuntimePlan) := [
  slot p.site p.modid, slot (p.site+8) p.offset,
  slot (p.site+16) p.entry, slot (p.site+24) p.arg,
  slot p.arg p.modid, slot (p.arg+8) p.offset, slot (p.arg+16) p.generation]

def bounded (p : RuntimePlan) : Prop :=
  p.modid < 2^64 ∧ p.offset < 2^64 ∧ p.entry < 2^64 ∧ p.arg < 2^64 ∧ p.generation < 2^64

def fetch (f : File) (a : Nat) := value (read f a 8)

variable {p : RuntimePlan} {cs : List Runtime.Cell}

private theorem fetched (safe : Runtime.valid cs) (f : File) (h : List Runtime.Call)
    {a x : Nat} (mem : slot a x ∈ cs) (fit : x < 2^64) :
    fetch (Runtime.loaded f cs h) a = x := by
  have wr := Runtime.effect safe f h _ mem
  simp only [slot,Runtime.Cell.size,Runtime.width,Runtime.content] at wr
  have hfit : x < 256^8 := fit
  have inv := readSerialized 8 false [x] (by simp [hfit])
  unfold fetch
  rw [wr,Runtime.word,Nat.mod_eq_of_lt fit]
  simpa [serialize,readWords,List.take_of_length_le
    (show (order false (octets 8 x)).length ≤ 8 by simp),order] using! inv

/-- The GD pair, resolver identity, argument pointer and its three
indirect words survive arbitrary calls through other lazy PLT slots. -/
def Published (p : RuntimePlan) (f : File) : Prop :=
  fetch f p.site = p.modid ∧ fetch f (p.site+8) = p.offset ∧
  fetch f (p.site+16) = p.entry ∧ fetch f (p.site+24) = p.arg ∧
  fetch f p.arg = p.modid ∧ fetch f (p.arg+8) = p.offset ∧
  fetch f (p.arg+16) = p.generation

theorem physical (safe : Runtime.valid cs) (included : p.cells ⊆ cs) (fit : p.bounded)
    (f : File) (h : List Runtime.Call) : p.Published (Runtime.loaded f cs h) := by
  obtain ⟨i,o,e,a,g⟩ := fit
  exact ⟨fetched safe f h (included (by simp [cells])) i,
    fetched safe f h (included (by simp [cells])) o,
    fetched safe f h (included (by simp [cells])) e,
    fetched safe f h (included (by simp [cells])) a,
    fetched safe f h (included (by simp [cells])) i,
    fetched safe f h (included (by simp [cells])) o,
    fetched safe f h (included (by simp [cells])) g⟩

structure Demand where
  tp : Nat
  base : Nat
  descriptor : Bool

/-- GD takes the current generation of the module found by the pair.
TLSDESC uses the generation from the indirect argument. -/
def service (p : RuntimePlan) (f : File) (w : World) (e : Demand) : Option World :=
  if e.descriptor then
    if fetch f (p.site+16) = p.entry then
      let a := fetch f (p.site+24)
      access w e.tp (fetch f a) (fetch f (a+16)) (fetch f (a+8)) e.base
    else none
  else
    let i := fetch f p.site
    match w.live i with
    | none => none
    | some m => access w e.tp i m.generation (fetch f (p.site+8)) e.base

variable {w v start : World} {m : Image} {f : File} {history : List Demand}

private theorem equivalent (pub : p.Published f)
    (live : w.live p.modid = some m) (gen : m.generation = p.generation) (e : Demand) :
    p.service f w e = access w e.tp p.modid p.generation p.offset e.base := by
  obtain ⟨i,o,r,a,j,b,g⟩ := pub
  simp [service,r,a,j,b,g,i,o,live,gen]

theorem resolved_call (safe : Runtime.valid cs) (included : p.cells ⊆ cs) (fit : p.bounded)
    (h : List Runtime.Call) (ok : Reachable w)
    (live : w.live p.modid = some m) (gen : m.generation = p.generation)
    (e : Demand) (width : e.tp < 2^64) (step : p.service (Runtime.loaded f cs h) w e = some v) :
    ∃ x, visible v e.tp p.modid = some x ∧ x.generation = p.generation ∧
      p.offset < x.data.length ∧ gd x p.offset = x.base+p.offset ∧
      desc x e.tp p.offset = x.base+p.offset := by
  rw [equivalent (physical safe included fit f h) live gen] at step
  exact resolved ok width step

def run (p : RuntimePlan) (f : File) (w : World) : List Demand → Option World
  | [] => some w
  | e :: es => (p.service f w e).bind fun next => run p f next es

private theorem framing {tp id gen off base : Nat} (op : access w tp id gen off base = some v) :
    v.live = w.live ∧ v.epoch = w.epoch := by
  unfold access at op
  split at op
  · contradiction
  split at op
  · split at op
    · cases op; exact ⟨rfl,rfl⟩
    · split at op
      · cases op; exact ⟨rfl,rfl⟩
      · contradiction
  · contradiction

private theorem untouched (pub : p.Published f) (ok : Reachable start)
    (live : start.live p.modid = some m) (gen : m.generation = p.generation)
    (done : p.run f start history = some w)
    (tp : Nat) (prior : ∀ e ∈ history, tp ≠ e.tp) :
    Reachable w ∧ w.live p.modid = some m ∧ w.slot tp = start.slot tp := by
  induction history generalizing start with
  | nil => simp [run] at done; subst w; exact ⟨ok,live,rfl⟩
  | cons e es ih =>
    rw [run,equivalent pub live gen] at done
    cases step : access start e.tp p.modid p.generation p.offset e.base with
    | none => simp [step] at done
    | some next =>
      simp only [step,Option.bind_some] at done
      have hl : next.live p.modid = some m := by rw [(framing step).1,live]
      obtain ⟨r,l,s⟩ := ih (.resolve ok step) hl done (fun x hx => prior x (by simp [hx]))
      exact ⟨r,l,s.trans (isolated step tp (prior e (by simp))).1⟩

/-- Earlier GD or descriptor calls by other threads cannot initialize
this thread's block. First demand reads the published words and installs
the whole current image for the calling thread. -/
theorem first_use (safe : Runtime.valid cs) (included : p.cells ⊆ cs) (fit : p.bounded)
    (h : List Runtime.Call) (ok : Reachable start)
    (live : start.live p.modid = some m) (gen : m.generation = p.generation)
    (done : p.run (Runtime.loaded f cs h) start history = some w)
    (e : Demand) (prior : ∀ x ∈ history, e.tp ≠ x.tp)
    (cold : visible start e.tp p.modid = none) (width : e.tp < 2^64)
    (bound : p.offset < m.data.length) (place : fits m e.base) :
    ∃ next x, p.service (Runtime.loaded f cs h) w e = some next ∧ Reachable next ∧
      next.seen e.tp = w.epoch ∧ visible next e.tp p.modid = some x ∧
      x.data = m.data ∧ gd x p.offset = e.base+p.offset ∧ desc x e.tp p.offset = e.base+p.offset := by
  have pub := physical safe included fit f h
  obtain ⟨r,l,s⟩ := untouched pub ok live gen done e.tp prior
  have miss : visible w e.tp p.modid = none := by
    unfold visible at cold ⊢
    rw [s,l,← live]
    exact cold
  rw [equivalent pub l gen,← gen]
  exact installed r l miss width bound place

/-- Once allocated, a slot keeps both its base and data under any
subsequent sequence of successful calls through this group. -/
theorem cached (safe : Runtime.valid cs) (included : p.cells ⊆ cs) (fit : p.bounded)
    (h : List Runtime.Call) (live : start.live p.modid = some m)
    (gen : m.generation = p.generation)
    (done : p.run (Runtime.loaded f cs h) start history = some w)
    {tp : Nat} {x : Cell} (prior : visible start tp p.modid = some x) :
    visible w tp p.modid = some x := by
  have pub := physical safe included fit f h
  induction history generalizing start with
  | nil => simp [run] at done; subst w; exact prior
  | cons e es ih =>
    rw [run,equivalent pub live gen] at done
    cases step : access start e.tp p.modid p.generation p.offset e.base with
    | none => simp [step] at done
    | some next =>
      simp only [step,Option.bind_some] at done
      have hl := (framing step).1
      have hs : next.slot tp p.modid = start.slot tp p.modid := by
        by_cases same : tp = e.tp
        · subst tp
          have raw := present prior
          unfold access at step
          simp only [live,prior] at step
          split at step
          · cases step
            simp [refresh,prior,raw]
          · contradiction
        · rw [(isolated step tp same).1]
      apply ih (by rw [hl,live]) done
      unfold visible
      rw [hl,hs]
      exact prior

end RuntimePlan
end Relr.Dynamic.Dtv
