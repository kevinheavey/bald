import DynLifetimeRuntime
import DynConcurrentGroup
import DynDtvRuntime

/-! One event stream for callback dispatch, concurrent PLT fixups and dynamic TLS.
An incarnation owns a set of lazy slots and the live TLS module on whose
behalf they are called. A ready-to-unmap incarnation cannot disappear with
an unfinished fixup. Finalizers may still use it until the callback queue drains. -/
namespace Relr.Dynamic.Unified

open Store Dtv Concurrent
variable {W : Type}

structure Package (W : Type) where
  owner : NameBytes
  tls : Dtv.Image
  initial : W
  config : GroupConfig W
  mapped : File
  cells : List Runtime.Cell
  safe : Runtime.valid cells

structure Frame (W : Type) where
  pkg : Package W
  events : List GroupEvent
  legal : ∀ e ∈ events, reserved pkg.config pkg.cells [] e.site
  accepted : permits pkg.config (startGroup pkg.mapped pkg.cells [] pkg.initial) events

def Frame.cold (p : Package W) : Frame W := ⟨p,[],by simp,rfl⟩

def Frame.machine (a : Frame W) :=
  a.events.foldl (Concurrent.progress a.pkg.config)
    (startGroup a.pkg.mapped a.pkg.cells [] a.pkg.initial)

theorem Frame.image (a : Frame W) :
    Concurrent.Image a.pkg.config a.pkg.cells [] (Runtime.loaded a.pkg.mapped a.pkg.cells [])
      a.pkg.initial a.events a.machine ∧
    ∀ pre e post, a.events = pre ++ e :: post → Permitted a.pkg.config a.pkg.initial pre e := by
  have h := interleaved a.pkg.config a.pkg.mapped a.pkg.safe [] a.pkg.initial a.events a.legal
  exact ⟨h.2.1,h.1.mp a.accepted⟩

private theorem more {c : GroupConfig W} {s : Machine W} {xs : List GroupEvent}
    (h : permits c s xs) (e : GroupEvent)
    (k : enabled (c.atSite e.site) (view (xs.foldl (Concurrent.progress c) s) e.site) e.call) :
    permits c s (xs ++ [e]) := by
  induction xs generalizing s with
  | nil => simpa [permits] using k
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true _ _ |>.mp h
    exact Bool.and_eq_true _ _ |>.mpr ⟨first,ih tail k⟩

def Frame.push (a : Frame W) (e : GroupEvent) : Option (Frame W) := do
  let some d := a.pkg.cells.find? (fun x => x.site == e.site) | none
  let .jump stub (some _) := d.action | none
  if mem : Runtime.Cell.mk e.site (.jump stub (some (a.pkg.config.plan e.site))) ∈ a.pkg.cells then
    if ok : enabled (a.pkg.config.atSite e.site) (view a.machine e.site) e.call then
      return ⟨a.pkg,a.events ++ [e],by
        intro f h
        rcases List.mem_append.mp h with h|h
        · exact a.legal f h
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨rfl,stub,mem⟩,more a.accepted e ok⟩
    else none
  else none

theorem Frame.push_exact {a b : Frame W} {e : GroupEvent} (ok : a.push e = some b) :
    b.pkg = a.pkg ∧ b.events = a.events ++ [e] ∧
    b.machine = Concurrent.progress a.pkg.config a.machine e ∧
    Permitted a.pkg.config a.pkg.initial a.events e := by
  have legal := b.image.2
  unfold push at ok
  repeat' first | split at ok | contradiction
  cases ok
  exact ⟨rfl,rfl,by simp [machine,List.foldl_append],legal a.events e [] rfl⟩

def Frame.idle (a : Frame W) :=
  a.events.all fun e => a.machine.phase e.site e.call.caller == .idle

theorem Frame.no_inflight (a : Frame W) (h : a.idle) (p t : Nat) :
    a.machine.phase p t = .idle := by
  cases he : (project a.events p).reverse.find? (fun e => e.caller == t) with
  | none => rw [a.image.1.locals,phaseAt,he]
  | some e =>
    have hm := List.mem_reverse.mp (List.mem_of_find?_eq_some he)
    have ht : e.caller = t := by simpa using List.find?_some he
    obtain ⟨x,hx,k⟩ := List.mem_filterMap.mp hm
    split at k
    · rename_i eq
      cases k
      have done := List.all_eq_true.mp h x hx
      rw [eq,ht] at done
      exact eq_of_beq done
    · contradiction

def Frame.covers (a : Frame W) (p : RuntimePlan) :=
  a.pkg.tls.generation = p.generation ∧ p.bounded ∧ p.cells ⊆ a.pkg.cells

/-- The actual concurrent memory, not a snapshot before any calls, supplies
the links in the dynamic descriptor and the two GD words. -/
theorem Frame.published (a : Frame W) (p : RuntimePlan) (ok : a.covers p) :
    p.Published a.machine.slot.mem := by
  obtain ⟨_,fit,inc⟩ := ok
  have h := RuntimePlan.physical a.pkg.safe inc fit a.pkg.mapped []
  have eq (q v : Nat) (hq : RuntimePlan.slot q v ∈ p.cells) :
      RuntimePlan.fetch a.machine.slot.mem q =
        RuntimePlan.fetch (Runtime.loaded a.pkg.mapped a.pkg.cells []) q := by
    have no : ∀ e ∈ a.events, (RuntimePlan.slot q v).site ≠ e.site := by
      intro e he same
      obtain ⟨_,stub,hs⟩ := a.legal e he
      have nd := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp a.pkg.safe).1
      have impossible := Runtime.uniqueCell nd (inc hq) hs same
      cases impossible
    have bound := (interleaved a.pkg.config a.pkg.mapped a.pkg.safe [] a.pkg.initial
      a.events a.legal).2.2 _ (inc hq) no
    rw [← Runtime.effect a.pkg.safe _ _ _ (inc hq)] at bound
    simp only [RuntimePlan.slot,Runtime.Cell.size,Runtime.width] at bound
    exact congrArg value bound
  unfold RuntimePlan.Published
  rw [eq p.site p.modid (by simp [RuntimePlan.cells]),
      eq _ p.offset (by simp [RuntimePlan.cells]), eq _ p.entry (by simp [RuntimePlan.cells]),
      eq _ p.arg (by simp [RuntimePlan.cells]), eq p.arg p.modid (by simp [RuntimePlan.cells]),
      eq _ p.offset (by simp [RuntimePlan.cells]),eq _ p.generation (by simp [RuntimePlan.cells])]
  exact h

structure Space (W : Type) where
  dtv : World := empty
  mapping : Nat → Option (Frame W) := fun _ => none
  keys : List Nat := []

structure Consistent (s : Space W) : Prop where
  reachable : Reachable s.dtv
  paired : ∀ i, s.dtv.live i = (s.mapping i).map (fun f => f.pkg.tls)
  listed : ∀ i f, s.mapping i = some f → i ∈ s.keys

def Space.mount (s : Space W) (i : Nat) (pkg : Package W) : Option (Space W) := do
  let w ← Dtv.load s.dtv i pkg.tls
  return ⟨w,fun j => if j = i then some (.cold pkg) else s.mapping j,i::s.keys.erase i⟩

def Space.drop (s : Space W) (i : Nat) : Space W :=
  ⟨unload s.dtv i,fun j => if j = i then none else s.mapping j,s.keys.erase i⟩

variable {s v : Space W} {i : Nat} {pkg : Package W}

theorem installed (hs : Consistent s) (h : s.mount i pkg = some v) :
    Consistent v ∧ v.mapping i = some (.cold pkg) ∧ s.mapping i = none ∧
    (∀ tp, visible v.dtv tp i = none) ∧
    ∀ tp gen off base, gen ≤ s.dtv.epoch → access v.dtv tp i gen off base = none := by
  unfold Space.mount Dtv.load at h
  split at h
  · rename_i cond
    have emptySlot := cond.1
    rw [hs.paired] at emptySlot
    simp at emptySlot
    cases h
    refine ⟨⟨.openModule (idx := i) (m := pkg.tls) hs.reachable (by rw [Dtv.load,if_pos cond]),?_,?_⟩,by simp,emptySlot,?_,?_⟩
    · intro j
      simp only
      split <;> simp_all [Frame.cold, hs.paired]
    · intro j f hf
      simp only at hf
      split at hf
      · simp [*]
      · rename_i ne
        exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne).mpr (hs.listed j f hf))
    · intro tp
      have bound := Dtv.progress hs.reachable
      simp only [visible,if_true]
      cases ht : s.dtv.slot tp i with
      | none => rfl
      | some x =>
        have le := Nat.le_trans (bound.2.2 _ _ _ ht) (bound.2.1 _)
        simp [show x.generation ≠ pkg.tls.generation by omega]
    · intro tp gen off base old
      simp [access,show gen ≠ pkg.tls.generation by omega]
  · cases h

theorem dropped (hs : Consistent s) (id : Nat) : Consistent (s.drop id) := by
  refine ⟨.close hs.reachable id,?_,?_⟩
  · intro j
    simp only [Space.drop,unload,hs.paired]
    split <;> rfl
  · intro j f hf
    simp only [Space.drop] at hf ⊢
    split at hf
    · contradiction
    · rename_i ne
      exact (List.mem_erase_of_ne ne).mpr (hs.listed j f hf)

def Space.find (s : Space W) (i gen : Nat) : Option (Frame W) :=
  (s.mapping i).filter (fun f => f.pkg.tls.generation == gen)

def Space.fixup (s : Space W) (i gen : Nat) (e : GroupEvent) : Option (Space W) := do
  let a ← s.find i gen
  let b ← a.push e
  return {s with mapping := fun j => if j = i then some b else s.mapping j}

def published (p : RuntimePlan) (a : Frame W) : Bool :=
  decide (p.modid < 2^64 ∧ p.offset < 2^64 ∧ p.entry < 2^64 ∧ p.arg < 2^64 ∧
    p.generation < 2^64) && p.cells.all (fun cell => decide (cell ∈ a.pkg.cells))

def Space.address (s : Space W) (p : RuntimePlan) (e : RuntimePlan.Demand) :
    Option (Space W) := do
  let a ← s.find p.modid p.generation
  guard (published p a && e.tp < 2^64)
  let w ← p.service a.machine.slot.mem s.dtv e
  return {s with dtv := w}

private theorem paired_find {a : Frame W} {gen : Nat} (ok : s.find i gen = some a) :
    s.mapping i = some a ∧ a.pkg.tls.generation = gen := by
  unfold Space.find Option.filter at ok
  cases hm : s.mapping i with
  | none => simp [hm] at ok
  | some b =>
    by_cases hg : b.pkg.tls.generation = gen <;> simp [hm,hg] at ok
    exact ⟨by rw [ok],ok ▸ hg⟩

theorem fixup (hs : Consistent s) {gen : Nat} {e : GroupEvent}
    (h : s.fixup i gen e = some v) :
    Consistent v ∧ ∃ a b, s.mapping i = some a ∧ v.mapping i = some b ∧
      a.pkg.tls.generation = gen ∧ b.pkg = a.pkg ∧
      b.events = a.events ++ [e] ∧ b.machine = Concurrent.progress a.pkg.config a.machine e ∧
      Permitted a.pkg.config a.pkg.initial a.events e := by
  unfold Space.fixup at h
  cases ha : s.find i gen with
  | none => simp [ha] at h
  | some a =>
    cases hb : a.push e with
    | none => simp [ha,hb] at h
    | some b =>
      simp [ha,hb] at h
      subst v
      have src := paired_find ha
      have next := Frame.push_exact hb
      refine ⟨⟨hs.reachable,?_,?_⟩,a,b,src.1,by simp,src.2,next⟩
      · intro j
        by_cases eq : j = i
        · simp [eq,hs.paired,src.1,next.1]
        · simp [eq,hs.paired]
      · intro j f hf
        simp only at hf ⊢
        split at hf
        · rename_i eq
          subst j
          exact hs.listed i a src.1
        · exact hs.listed j f hf

private theorem access_preserves {w u : World} {t id gen off base : Nat}
    (h : access w t id gen off base = some u) : u.live = w.live := by
  unfold access at h
  repeat' first | split at h | contradiction
  all_goals cases h; rfl

theorem address (hs : Consistent s) {p : RuntimePlan} {e : RuntimePlan.Demand}
    (h : s.address p e = some v) :
    Consistent v ∧ v.mapping = s.mapping ∧
    (∃ a, s.mapping p.modid = some a ∧ a.covers p ∧
      p.Published a.machine.slot.mem ∧
      p.service a.machine.slot.mem s.dtv e = some v.dtv) ∧
    access s.dtv e.tp p.modid p.generation p.offset e.base = some v.dtv ∧
    (∃ x, visible v.dtv e.tp p.modid = some x ∧ x.generation = p.generation ∧
      p.offset < x.data.length ∧ gd x p.offset = x.base+p.offset ∧
      desc x e.tp p.offset = x.base+p.offset) ∧
    ∀ t, t ≠ e.tp → v.dtv.slot t = s.dtv.slot t := by
  unfold Space.address at h
  cases ha : s.find p.modid p.generation with
  | none => simp [ha] at h
  | some a =>
    have src := paired_find ha
    have live : s.dtv.live p.modid = some a.pkg.tls := by rw [hs.paired,src.1]; rfl
    cases op : p.service a.machine.slot.mem s.dtv e with
    | none => simp [ha,op,guard] at h
    | some w =>
      by_cases hk : (published p a && e.tp < 2^64) = true
      · simp only [ha,op,hk,guard,if_true,Option.bind_eq_bind,Option.some_bind] at h
        simp at h
        subst v
        simp only [published,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hk
        have cover : a.covers p := ⟨src.2,hk.1.1,fun {_} hm => hk.1.2 _ hm⟩
        have pub := a.published p cover
        have he := op
        obtain ⟨mi,y,r,arg,x,z,g⟩ := pub
        simp [RuntimePlan.service,r,arg,x,z,g,mi,y,live,src.2] at he
        refine ⟨⟨.resolve hs.reachable he,?_,hs.listed⟩,rfl,⟨a,src.1,cover,?_,op⟩,
          he,resolved hs.reachable hk.2 he,fun t ne => (isolated he t ne).1⟩
        · exact fun j => by rw [show w.live = s.dtv.live from access_preserves he,hs.paired]
        · exact ⟨mi,y,r,arg,x,z,g⟩
      · simp only [ha,guard,hk,if_false,Option.bind_eq_bind,Option.some_bind] at h
        cases h

open Lifetime

def held (c : Catalog) (l : Lifetime.State) (f : Frame W) := retained c l.handles f.pkg.owner

def collect (c : Catalog) (l : Lifetime.State) : List Nat → Space W → Option (Space W)
  | [], s => some s
  | k::ks, s =>
    match s.mapping k with
    | none => collect c l ks s
    | some f =>
      if held c l f then collect c l ks s
      else if f.idle then collect c l ks (s.drop k)
      else none

variable {c : Catalog} {l : Lifetime.State}

theorem sweep (hs : Consistent s) {ks : List Nat} (ok : collect c l ks s = some v) :
    Consistent v ∧
    (∀ i f, v.mapping i = some f ↔ s.mapping i = some f ∧ (i ∈ ks → held c l f)) ∧
    ∀ i f, s.mapping i = some f → i ∈ ks → ¬held c l f →
      (∀ p t, f.machine.phase p t = .idle) ∧
      (∀ tp gen off base, visible v.dtv tp i = none ∧ access v.dtv tp i gen off base = none) := by
  induction ks generalizing s with
  | nil => cases ok; simp [hs]
  | cons k ks ih =>
    rw [collect] at ok
    split at ok
    · rename_i emptySlot
      obtain ⟨hv,exactMap,dead⟩ := ih hs ok
      refine ⟨hv,?_,?_⟩
      · intro j f
        rw [exactMap]
        by_cases eq : j = k <;> simp [eq,emptySlot]
      · intro j f hf hj away
        exact dead j f hf ((List.mem_cons.mp hj).resolve_left (by intro eq; rw [eq,emptySlot] at hf; cases hf)) away
    · rename_i a ha
      split at ok
      · rename_i live
        obtain ⟨hv,exactMap,dead⟩ := ih hs ok
        refine ⟨hv,?_,?_⟩
        · intro j f
          rw [exactMap]
          by_cases eq : j = k
          · subst j
            by_cases same : a = f
            · subst f; simp [live]
            · simp [ha,same]
          · simp [eq]
        · intro j f hf hj away
          exact dead j f hf ((List.mem_cons.mp hj).resolve_left
            (by intro eq; rw [eq,ha] at hf; cases hf; contradiction)) away
      · rename_i lost
        split at ok
        · rename_i done
          obtain ⟨hv,exactMap,dead⟩ := ih (dropped hs k) ok
          refine ⟨hv,?_,?_⟩
          · intro j f
            rw [exactMap]
            by_cases eq : j = k
            · subst j
              by_cases same : a = f
              · subst f; simp [Space.drop,ha,lost]
              · simp [Space.drop,ha,same]
            · simp [Space.drop,eq]
          · intro j f hf hj away
            by_cases eq : j = k
            · subst j
              rw [ha] at hf
              cases hf
              have emptySlot : v.mapping k = none := by
                cases e : v.mapping k with
                | none => rfl
                | some b => simpa [Space.drop] using ((exactMap k b).mp e).1
              exact ⟨a.no_inflight done,by simp [visible,access,hv.paired,emptySlot]⟩
            · exact dead j f (by simp [Space.drop,eq,hf]) ((List.mem_cons.mp hj).resolve_left eq) away
        · contradiction

/-- Retirement happens only after the queued finalizers and any nested
operations they requested. In-flight calls inhibit the final unmap. -/
def settle (c : Catalog) (l : Lifetime.State) (s : Space W) :=
  if l.pending.isEmpty then collect c l s.keys s else some s

theorem retired (hs : Consistent s) (done : l.pending = []) (ok : settle c l s = some v) :
    (∀ i f, v.mapping i = some f ↔ s.mapping i = some f ∧ Held c l.handles f.pkg.owner) ∧
    ∀ i f, s.mapping i = some f → ¬Held c l.handles f.pkg.owner →
      (∀ p t, f.machine.phase p t = .idle) ∧
      (∀ tp gen off base, visible v.dtv tp i = none ∧ access v.dtv tp i gen off base = none) := by
  simp [settle,done] at ok
  have h := sweep hs ok
  constructor
  · intro j f
    rw [h.2.1,← retained_exact]
    exact ⟨fun z => ⟨z.1,z.2 (hs.listed j f z.1)⟩,fun z => ⟨z.1,fun _ => z.2⟩⟩
  · intro j f hf lost
    exact h.2.2 j f hf (hs.listed j f hf) (fun live => lost (retained_exact.mp live))

structure Process (W : Type) where
  life : Lifetime.State := {}
  space : Space W := {}

inductive Op (W : Type) where
  | control (cmd : Lifetime.Op)
  | mount (id : Nat) (pkg : Package W)
  | fix (id gen : Nat) (event : GroupEvent)
  | demand (p : RuntimePlan) (e : RuntimePlan.Demand)
  | write (id gen tp : Nat) (bytes : List Nat)
  | exit (tp : Nat)

def Op.loader : Op W → Option Lifetime.Op
  | .control x => some x
  | _ => none

def barrier (c : Catalog) (l : Lifetime.State) (s : Space W) : Bool :=
  s.keys.all fun i => (s.mapping i).all fun f =>
    held c l f || f.idle

def step (c : Catalog) (z : Process W) : Op W → Option (Process W)
  | .control cmd => do
    let (u,_) ← Lifetime.step c z.life cmd
    if let .release _ := cmd then
      guard (barrier c u z.space)
    let next ← settle c u z.space
    return ⟨u,next⟩
  | .mount id p => do
    guard (retained c z.life.handles p.owner)
    return {z with space := ← z.space.mount id p}
  | .fix id gen e => do
    return {z with space := ← z.space.fixup id gen e}
  | .demand p e => do
    return {z with space := ← z.space.address p e}
  | .write id gen tp data => do
    let _ ← z.space.find id gen
    let updated ← replace z.space.dtv tp id data
    return {z with space.dtv := updated}
  | .exit tp => some {z with space.dtv := exitThread z.space.dtv tp}

def run (c : Catalog) : Process W → List (Op W) → Option (Process W)
  | z,[] => some z
  | z,x::xs => (step c z x).bind (fun u => run c u xs)

structure Ready (c : Catalog) (z : Process W) : Prop where
  space : Consistent z.space
  resident : z.life.pending = [] → ∀ i f, z.space.mapping i = some f → Held c z.life.handles f.pkg.owner

variable {z t : Process W} {xs : List (Op W)} {op : Op W}

theorem control {cmd : Lifetime.Op} (ok : step c z (.control cmd) = some t) :
    (∃ e, Lifetime.step c z.life cmd = some (t.life,e)) ∧
    settle c t.life z.space = some t.space ∧
    (∀ k, cmd = .release k → barrier c t.life z.space) := by
  cases ctrl : Lifetime.step c z.life cmd with
  | none => simp [step,ctrl] at ok
  | some pair =>
    obtain ⟨u,e⟩ := pair
    cases hs : settle c u z.space with
    | none => cases cmd <;> simp [step,ctrl,hs,guard] at ok
    | some s =>
      cases cmd with
      | release k =>
        cases test : barrier c u z.space <;> simp [step,ctrl,hs,guard,test] at ok
        · cases ok
        subst t; exact ⟨⟨_,rfl⟩,hs,by simp [test]⟩
      | _ =>
        simp [step,ctrl,hs] at ok
        subst t; exact ⟨⟨_,rfl⟩,hs,by simp⟩

theorem interlock {k : NameBytes} (hs : Consistent z.space)
    (ok : step c z (.control (.release k)) = some t)
    {f : Frame W} (hf : z.space.mapping i = some f)
    (busy : ∃ p t, f.machine.phase p t ≠ .idle) : Held c t.life.handles f.pkg.owner := by
  have test := (control ok).2.2 k rfl
  have h := List.all_eq_true.mp test i (hs.listed i f hf)
  simp only [hf,Option.all_some,Bool.or_eq_true] at h
  obtain ⟨p,u,ne⟩ := busy
  exact retained_exact.mp (h.resolve_right (fun done => ne (f.no_inflight done p u)))

theorem preserves (hs : Ready c z) (ok : step c z op = some t) :
    Ready c t ∧ ∃ es, Lifetime.run c z.life op.loader.toList = some (t.life,es) := by
  cases op with
  | control cmd =>
    obtain ⟨⟨e,ev⟩,after,_⟩ := control ok
    refine ⟨⟨?_,?_⟩,⟨[e],by simp [Op.loader,Lifetime.run,ev]⟩⟩
    · unfold settle at after
      split at after
      · exact (sweep hs.space after).1
      · rw [← Option.some.inj after]; exact hs.space
    · intro done j f hf
      exact (((retired hs.space done after).1 j f).mp hf).2
  | mount id p =>
    cases hg : retained c z.life.handles p.owner with
    | false => simp [step,hg,guard] at ok; cases ok
    | true =>
      cases hv : z.space.mount id p with
      | none => simp [step,hg,hv,guard] at ok
      | some y =>
        simp [step,hg,hv,guard] at ok
        subst t
        refine ⟨⟨(installed hs.space hv).1,?_⟩,[],rfl⟩
        intro done j f hf
        unfold Space.mount at hv
        cases hh : Dtv.load z.space.dtv id p.tls with
        | none => simp [hh] at hv
        | some w =>
          simp [hh] at hv; subst y
          simp only at hf
          split at hf
          · cases hf; exact retained_exact.mp hg
          · exact hs.resident done _ _ hf
  | fix id gen e =>
    cases hv : z.space.fixup id gen e with
    | none => simp [step,hv] at ok
    | some y =>
      simp [step,hv] at ok; subst t
      obtain ⟨h,a,b,ha,hb,_,eq,_⟩ := fixup hs.space hv
      refine ⟨⟨h,?_⟩,[],rfl⟩
      intro done j f hf
      simp only at hf ⊢
      by_cases same : j = id
      · rw [same,hb] at hf; cases hf; rw [eq]; exact hs.resident done id a ha
      · unfold Space.fixup at hv
        cases h1 : z.space.find id gen with
        | none => simp [h1] at hv
        | some old =>
          cases h2 : old.push e with
          | none => simp [h1,h2] at hv
          | some new =>
            simp [h1,h2] at hv; subst y
            exact hs.resident done j f (by simpa [same] using hf)
  | demand p e =>
    cases hv : z.space.address p e with
    | none => simp [step,hv] at ok
    | some y =>
      simp [step,hv] at ok; subst t
      obtain ⟨h,hmap,_⟩ := address hs.space hv
      exact ⟨⟨h,fun done j f hf => hs.resident done j f (by rw [← hmap]; exact hf)⟩,[],rfl⟩
  | write id gen tp data =>
    cases hg : z.space.find id gen with
    | none => simp [step,hg] at ok
    | some a =>
      cases hv : replace z.space.dtv tp id data with
      | none => simp [step,hg,hv] at ok
      | some w =>
        simp [step,hg,hv] at ok; subst t
        refine ⟨⟨⟨.modify hs.space.reachable hv,?_,hs.space.listed⟩,hs.resident⟩,[],rfl⟩
        unfold replace at hv
        repeat' first | split at hv | contradiction
        cases hv
        exact hs.space.paired
  | exit tp =>
    cases ok
    exact ⟨⟨⟨.stop hs.space.reachable tp,hs.space.paired,hs.space.listed⟩,hs.resident⟩,[],rfl⟩

private theorem life_append {q r : Lifetime.State} {ops cmds : List Lifetime.Op}
    {log more : List Lifetime.Event} (a : Lifetime.run c l ops = some (q,log))
    (b : Lifetime.run c q cmds = some (r,more)) :
    Lifetime.run c l (ops ++ cmds) = some (r,log ++ more) := by
  induction ops generalizing l log with
  | nil => cases a; exact b
  | cons o os ih =>
    cases h : Lifetime.step c l o with
    | none => simp [Lifetime.run,h] at a
    | some pair =>
      obtain ⟨v,e⟩ := pair
      cases k : Lifetime.run c v os with
      | none => simp [Lifetime.run,h,k] at a
      | some pair =>
        obtain ⟨u,es⟩ := pair
        simp [Lifetime.run,h,k] at a
        obtain ⟨rfl,rfl⟩ := a
        simp [Lifetime.run,h,ih k]

private theorem execute (hs : Ready c z) (ok : run c z xs = some t) :
    Ready c t ∧ ∃ es, Lifetime.run c z.life (xs.filterMap Op.loader) = some (t.life,es) := by
  induction xs generalizing z with
  | nil => cases ok; exact ⟨hs,[],rfl⟩
  | cons o os ih =>
    cases h : step c z o with
    | none => simp [run,h] at ok
    | some u =>
      obtain ⟨hu,e,first⟩ := preserves hs h
      obtain ⟨ht,es,tail⟩ := ih hu (by simpa [run,h] using ok)
      have eq : (o::os).filterMap Op.loader =
          o.loader.toList ++ os.filterMap Op.loader := by
        cases o <;> rfl
      exact ⟨ht,e++es,by rw [eq]; exact life_append first tail⟩

def start (W : Type) : Process W := {}

structure Observed (c : Catalog) (xs : List (Op W)) (z : Process W) : Prop where
  ready : Ready c z
  callbacks : ∃ es, Lifetime.run c {} (xs.filterMap Op.loader) = some (z.life,es) ∧
    Lifetime.Safe c {} (xs.filterMap Op.loader) z.life es
  dtv : Dtv.Valid z.space.dtv ∧ Dtv.Coherent z.space.dtv ∧ Dtv.Safe z.space.dtv
  settled : z.life.pending = [] →
    (∀ k, k ∈ z.life.active ↔ Held c z.life.handles k) ∧
    (∀ i f, z.space.mapping i = some f → f.pkg.owner ∈ z.life.active)
  mappings : ∀ i f, z.space.mapping i = some f →
    z.space.dtv.live i = some f.pkg.tls ∧
    Concurrent.Image f.pkg.config f.pkg.cells [] (Runtime.loaded f.pkg.mapped f.pkg.cells [])
      f.pkg.initial f.events f.machine ∧
    (∀ pre e post, f.events = pre ++ e :: post → Permitted f.pkg.config f.pkg.initial pre e) ∧
    (∀ p, f.covers p → p.Published f.machine.slot.mem)

theorem history (ok : run c (start W) xs = some z) : Observed c xs z := by
  have cold : Ready c (start W) := ⟨⟨.start,fun _ => rfl,by simp [start]⟩,by simp [start]⟩
  obtain ⟨h,events,he⟩ := execute cold ok
  have reach := h.space.reachable
  refine ⟨h,⟨events,he,(history_safe (by simp [start]) he).1⟩,
    ⟨Dtv.progress reach,coherent reach,geometry reach⟩,?_,?_⟩
  · intro done
    have retained := (quiescent_exact he done).2
    exact ⟨retained,fun j f hf => (retained _).mpr (h.resident done j f hf)⟩
  · intro j f hf
    refine ⟨?_,f.image.1,f.image.2,f.published⟩
    rw [h.space.paired,hf]; rfl

/-- Any finite prefix has all the image, allocation and lifecycle
invariants. Cuts may land inside a resolver or a callback. -/
theorem prefix_history {ys : List (Op W)} (ok : run c (start W) (xs ++ ys) = some z) :
    ∃ u, run c (start W) xs = some u ∧ Observed c xs u ∧ run c u ys = some z := by
  have cut (v : Process W) (left : List (Op W)) :
      run c v (left ++ ys) = (run c v left).bind (fun u => run c u ys) := by
    induction left generalizing v with
    | nil => rfl
    | cons o os ih => rw [List.cons_append,run,run,Option.bind_assoc]; exact congrArg _ (funext ih)
  rw [cut] at ok
  cases h : run c (start W) xs with
  | none => simp [h] at ok
  | some u => exact ⟨u,rfl,history h,by simpa [h] using ok⟩

theorem physical_owner (ok : run c (start W) xs = some z)
    (cert : Runtime.Certified c) (done : z.life.pending = [])
    {f : Frame W} (hf : z.space.mapping i = some f) :
    ∃ name ∈ z.life.handles, ∃ cfg root files, ∃ g : Runtime.Group cfg root files, ∃ h os,
      c name = some os ∧ root.dir.soname = name ∧ Runtime.lifetimePlan g h false = .ok os ∧
      Reach (Runtime.node root) (files.map Runtime.node) f.pkg.owner ∧
      ∃ o ∈ g.os, ∃ item, item.node.soname = f.pkg.owner ∧ Runtime.PhysicalHooks g h false o item := by
  have final := history ok
  obtain ⟨_,h,_⟩ := final.callbacks
  exact (Runtime.resident_exact cert h done _).mp ((final.settled done).2 i f hf)

theorem access_after_fixups (ok : run c (start W) xs = some z)
    {p : RuntimePlan} {e : RuntimePlan.Demand} (next : step c z (.demand p e) = some t) :
    ∃ f x, z.space.mapping p.modid = some f ∧
      p.Published f.machine.slot.mem ∧ p.service f.machine.slot.mem z.space.dtv e = some t.space.dtv ∧
      visible t.space.dtv e.tp p.modid = some x ∧ x.generation = p.generation ∧
      p.offset < x.data.length ∧ gd x p.offset = x.base+p.offset ∧
      desc x e.tp p.offset = x.base+p.offset ∧
      (z.life.pending = [] → f.pkg.owner ∈ z.life.active) ∧
      (∀ q, q ≠ e.tp → t.space.dtv.slot q = z.space.dtv.slot q) := by
  cases access : z.space.address p e with
  | none => simp [step,access] at next
  | some w =>
    simp [step,access] at next
    subst t
    have final := history ok
    obtain ⟨_,_,⟨a,ha,_,pub,service⟩,_,⟨x,hx,gen,bound,g,d⟩,other⟩ :=
      address final.ready.space access
    exact ⟨a,x,ha,pub,service,hx,gen,bound,g,d,
      fun done => (final.settled done).2 p.modid a ha,other⟩


/-- An independent observation at one cut of the full trace. -/
def Effect (c : Catalog) (z t : Process W) : Op W → Prop
  | .control cmd =>
    (∃ e, Lifetime.Delta z.life t.life cmd ∧ Lifetime.Guard c z.life t.life e) ∧
    (∀ k, cmd = .release k → ∀ j f, z.space.mapping j = some f →
      (∃ p u, f.machine.phase p u ≠ .idle) → Held c t.life.handles f.pkg.owner) ∧
    (t.life.pending = [] →
      (∀ j f, t.space.mapping j = some f ↔
        z.space.mapping j = some f ∧ Held c t.life.handles f.pkg.owner) ∧
      ∀ j f, z.space.mapping j = some f → ¬Held c t.life.handles f.pkg.owner →
        (∀ p u, f.machine.phase p u = .idle) ∧
        (∀ tp gen off base, visible t.space.dtv tp j = none ∧
          access t.space.dtv tp j gen off base = none))
  | .mount j data =>
    Held c z.life.handles data.owner ∧
    t.space.mapping j = some (.cold data) ∧ z.space.mapping j = none ∧
    (∀ tp, visible t.space.dtv tp j = none) ∧
    ∀ tp gen off base, gen ≤ z.space.dtv.epoch → access t.space.dtv tp j gen off base = none
  | .fix j gen e =>
    ∃ a b, z.space.mapping j = some a ∧ t.space.mapping j = some b ∧
      a.pkg.tls.generation = gen ∧ b.pkg = a.pkg ∧ b.events = a.events ++ [e] ∧
      b.machine = Concurrent.progress a.pkg.config a.machine e ∧
      Permitted a.pkg.config a.pkg.initial a.events e
  | .demand p e =>
    ∃ f x, z.space.mapping p.modid = some f ∧
      p.Published f.machine.slot.mem ∧ p.service f.machine.slot.mem z.space.dtv e = some t.space.dtv ∧
      visible t.space.dtv e.tp p.modid = some x ∧ x.generation = p.generation ∧
      p.offset < x.data.length ∧ gd x p.offset = x.base+p.offset ∧
      desc x e.tp p.offset = x.base+p.offset ∧
      (z.life.pending = [] → f.pkg.owner ∈ z.life.active) ∧
      (∀ q, q ≠ e.tp → t.space.dtv.slot q = z.space.dtv.slot q)
  | .write j gen tp _ =>
    (∃ f, z.space.mapping j = some f ∧ f.pkg.tls.generation = gen) ∧
    ∀ q k, q ≠ tp ∨ k ≠ j → t.space.dtv.slot q k = z.space.dtv.slot q k
  | .exit tp => ∀ j, t.space.dtv.slot tp j = none

private theorem at_event (ok : run c (start W) xs = some z) (next : step c z op = some t) :
    Effect c z t op := by
  have obs := history ok
  have hs := obs.ready.space
  cases op with
  | control cmd =>
    obtain ⟨⟨e,ev⟩,after,_⟩ := control next
    obtain ⟨_,ctrl,_⟩ := obs.callbacks
    have uniq := (Lifetime.history_safe (by simp) ctrl).2
    refine ⟨⟨e,(Lifetime.step_safe uniq ev).2⟩,?_,fun done => retired hs done after⟩
    intro k eq j f hf busy
    subst cmd
    exact interlock hs next hf busy
  | mount id data =>
    cases hg : retained c z.life.handles data.owner with
    | false => simp [step,hg,guard] at next; cases next
    | true =>
      cases hv : z.space.mount id data with
      | none => simp [step,hg,guard,hv] at next
      | some s =>
        simp [step,hg,guard,hv] at next
        subst t
        exact ⟨retained_exact.mp hg,(installed hs hv).2⟩
  | fix id gen e =>
    cases hv : z.space.fixup id gen e with
    | none => simp [step,hv] at next
    | some u =>
      simp [step,hv] at next
      subst t
      exact (fixup hs hv).2
  | demand p e => exact access_after_fixups ok next
  | write id gen tp data =>
    cases hg : z.space.find id gen with
    | none => simp [step,hg] at next
    | some a =>
      cases hv : replace z.space.dtv tp id data with
      | none => simp [step,hg,hv] at next
      | some w =>
        simp [step,hg,hv] at next
        subst t
        exact ⟨⟨a,paired_find hg⟩,fun _ _ ne => write_isolated hv ne⟩
  | exit tp =>
    cases next
    simp [Effect,exitThread]

private theorem snoc (before : run c (start W) xs = some z) (next : step c z op = some t) :
    run c (start W) (xs ++ [op]) = some t := by
  suffices ∀ v, run c v xs = some z → run c v (xs ++ [op]) = some t from this _ before
  clear before
  induction xs with
  | nil =>
    intro v h
    cases h
    simp [run,next]
  | cons y ys ih =>
    intro v h
    cases k : step c v y with
    | none => simp [run,k] at h
    | some u => simpa [run,k] using ih u (by simpa [run,k] using h)

/-- The event being observed may be anywhere in a successful interleaving,
including nested load/unload and access from a callback during a lazy fixup.
The states on both sides satisfy the common memory and reachability invariant. -/
theorem interleaving (ok : run c (start W) xs = some z) :
    Observed c xs z ∧ ∀ pre o post, xs = pre ++ o :: post →
      ∃ a b, run c (start W) pre = some a ∧ step c a o = some b ∧ run c b post = some z ∧
        Observed c pre a ∧ Observed c (pre ++ [o]) b ∧ Effect c a b o := by
  refine ⟨history ok,?_⟩
  intro pre o post eq
  subst xs
  obtain ⟨a,ha,hobs,rest⟩ := prefix_history ok
  cases he : step c a o with
  | none => simp [run,he] at rest
  | some b =>
    exact ⟨a,b,ha,he,by simpa [run,he] using rest,hobs,history (snoc ha he),at_event ha he⟩

end Relr.Dynamic.Unified
