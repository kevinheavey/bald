import DynConcurrentRuntime

/-! Several lazy slots in a mixed image. Each caller's private state is
indexed by its slot and invocation id. Every slot uses the same concrete
memory and the same resolver state. -/
namespace Relr.Dynamic.Concurrent
open Store Elf

structure GroupEvent where
  site : Nat
  call : Event

structure GroupConfig (W : Type) where
  cache : Nat → Bool
  plan : Nat → Ifunc.Plan
  handler : Nat → Nat → Nat → W → W × Nat

structure Machine (W : Type) where
  slot : Lazy.State
  world : W
  phase : Nat → Nat → Phase

variable {W : Type}

def GroupConfig.atSite (c : GroupConfig W) (p : Nat) : Config W :=
  ⟨p,c.cache p,fun t w =>
    let plan := c.plan p
    let (w',v) := match plan.route with
      | .direct a => (w,a)
      | .invoke a => c.handler p a t w
    (w',(v+plan.addend) % 2^64)⟩

def reserved (c : GroupConfig W) (cs : List Runtime.Cell) (h : List Runtime.Call) (p : Nat) :=
  Runtime.first p h = none ∧ ∃ stub, Runtime.Cell.mk p (.jump stub (some (c.plan p))) ∈ cs

def view (s : Machine W) (p : Nat) : State W := ⟨s.slot,s.world,s.phase p⟩

def progress (c : GroupConfig W) (s : Machine W) (e : GroupEvent) : Machine W :=
  let after := advance (c.atSite e.site) (view s e.site) e.call
  ⟨after.slot,after.world,fun p => if p = e.site then after.phase else s.phase p⟩

def permits (c : GroupConfig W) (s : Machine W) : List GroupEvent → Bool
  | [] => true
  | e::es => enabled (c.atSite e.site) (view s e.site) e.call && permits c (progress c s e) es

def project (xs : List GroupEvent) (p : Nat) :=
  xs.filterMap fun e => if e.site = p then some e.call else none

def published (c : GroupConfig W) (xs : List GroupEvent) (p : Nat) :=
  binding (c.cache p) (project xs p)

/-- Preserve the cross-slot order of resolver effects, including repeated
calls to the same resolver through different slots. -/
def globalResult (c : GroupConfig W) (w : W) (xs : List GroupEvent) :=
  let jobs := xs.filterMap fun e => match e.call.action with
    | .resolve _ => some (e.site,e.call.caller)
    | _ => none
  jobs.foldl (fun acc job => ((c.atSite job.1).resolve job.2 acc).1) w

def Permitted (c : GroupConfig W) (w : W) (xs : List GroupEvent) (e : GroupEvent) : Prop :=
  let phase := phaseAt (project xs e.site) e.call.caller
  match e.call.action with
  | .miss => phase = .idle ∧ published c xs e.site = none
  | .resolve v => phase = .entered ∧ v =
      ((c.atSite e.site).resolve e.call.caller (globalResult c w xs)).2
  | .publish v => phase = .resolved v
  | .hit v => phase = .idle ∧ published c xs e.site = some v

structure Image (c : GroupConfig W) (cs : List Runtime.Cell) (h : List Runtime.Call)
    (m : File) (w : W) (xs : List GroupEvent) (s : Machine W) : Prop where
  locals : ∀ p t, s.phase p t = phaseAt (project xs p) t
  shared : s.world = globalResult c w xs
  deferred : ∀ p, s.slot.pending p = (published c xs p).isNone
  bytes : ∀ p, reserved c cs h p → read s.slot.mem p 8 =
    ((published c xs p).map Runtime.word).getD (read m p 8)
  frame : ∀ q, (∀ e ∈ xs, q < e.site ∨ e.site + 8 ≤ q) → s.slot.mem q = m q

variable {c : GroupConfig W} {cs : List Runtime.Cell} {h : List Runtime.Call}
  {m : File} {w : W} {xs : List GroupEvent} {s : Machine W}

private theorem separate (safe : Runtime.valid cs) {p q : Nat}
    (a : reserved c cs h p) (b : reserved c cs h q) (ne : p ≠ q) :
    p + 8 ≤ q ∨ q + 8 ≤ p := by
  obtain ⟨_,_,ha⟩ := a
  obtain ⟨_,_,hb⟩ := b
  have gap := List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true _ _ |>.mp safe).2 _ ha) _ hb
  exact of_decide_eq_true (((Bool.or_eq_true ..).mp gap).resolve_left (fun h => ne (eq_of_beq h)))

private theorem readAfter (s : Lazy.State) (p v : Nat) :
    read (Lazy.patch s p v).mem p 8 = Runtime.word (v % 2^64) := by
  have a := read_write s.mem ⟨p,Runtime.word v⟩
  rw [Runtime.width] at a
  simpa [Lazy.patch,Runtime.word] using a

private theorem evolve (safe : Runtime.valid cs) (a : Image c cs h m w xs s)
    (e : GroupEvent) (legal : reserved c cs h e.site) :
    Image c cs h m w (xs ++ [e]) (progress c s e) := by
  obtain ⟨p,t,act⟩ := e
  have self : project (xs ++ [⟨p,t,act⟩]) p = project xs p ++ [⟨t,act⟩] := by simp [project]
  have other : ∀ q, q ≠ p → project (xs ++ [⟨p,t,act⟩]) q = project xs q :=
    fun q ne => by simp [project,Ne.symm ne]
  constructor
  · intro q u
    by_cases ne : q = p
    · subst q
      rw [self]
      by_cases eq : u = t
      · subst u
        cases act <;> simp [progress,advance,phaseAt]
      · cases act <;> simp [progress,advance,view,a.locals,phaseAt,eq,Ne.symm eq]
    · rw [other q ne]
      simp [progress,ne,a.locals]
  · cases act <;> simp [progress,advance,view,a.shared,globalResult,List.foldl_append] <;> rfl
  · intro q
    unfold published
    by_cases ne : q = p
    · subst q
      rw [self]
      cases act <;> cases hc : c.cache p <;>
        simp [progress,advance,view,GroupConfig.atSite,hc,Lazy.patch,a.deferred,published,binding]
    · rw [other q ne]
      cases act <;> cases hc : c.cache p <;>
        simp [progress,advance,view,GroupConfig.atSite,hc,Lazy.patch,a.deferred,published,ne]
  · intro q hq
    unfold published
    by_cases ne : q = p
    · subst q
      rw [self]
      cases act <;> cases hc : c.cache p <;>
        simp [progress,advance,view,GroupConfig.atSite,hc,readAfter,a.bytes p hq,published,binding]
    · rw [other q ne]
      have away : ∀ v, read (Lazy.patch s.slot p v).mem q 8 = read s.slot.mem q 8 := by
        intro v
        exact read_disjoint _ ⟨p,Runtime.word v⟩ _ _ (by simpa using separate safe legal hq (Ne.symm ne))
      cases act <;> cases hc : c.cache p <;>
        simp [progress,advance,view,GroupConfig.atSite,hc,away,a.bytes q hq,published]
  · intro q untouched
    have base := a.frame q (fun e he => untouched e (by simp [he]))
    have away : ∀ v, (Lazy.patch s.slot p v).mem q = m q := by
      intro v
      rw [← base]
      exact unchanged _ ⟨p,Runtime.word v⟩ _ (by simpa using untouched ⟨p,t,act⟩ (by simp))
    cases act <;> cases hc : c.cache p <;>
      simp [progress,advance,view,GroupConfig.atSite,hc,away,base]

private theorem bounded {p v : Nat} (ok : published c xs p = some v) : v < 2^64 := by
  unfold published binding at ok
  split at ok
  · have mem : ∀ ys : List Nat, ys.head? = some v → v ∈ ys := by
      intro ys
      cases ys <;> simp
      intro he
      exact .inl he.symm
    obtain ⟨⟨_,a⟩,_,eq⟩ := List.mem_filterMap.mp (mem _ ok)
    cases a <;> try contradiction
    rw [← Option.some.inj eq]
    exact Nat.mod_lt _ (by decide)
  · contradiction

private theorem enabledAt (a : Image c cs h m w xs s) (e : GroupEvent)
    (legal : reserved c cs h e.site) :
    enabled (c.atSite e.site) (view s e.site) e.call ↔ Permitted c w xs e := by
  obtain ⟨p,t,act⟩ := e
  have site : (c.atSite p).site = p := rfl
  have val : ∀ v, published c xs p = some v → peek 8 s.slot.mem p = v := by
    intro v hv
    have b := bounded hv
    have data := a.bytes p legal
    simp [hv,Runtime.word,Nat.mod_eq_of_lt b] at data
    unfold peek
    rw [data]
    have hw := read_word s.slot.mem p 8 v false b
    unfold peek at hw
    have hr := read_write s.slot.mem ⟨p,order false (octets 8 v)⟩
    rw [word_size] at hr
    rw [hr] at hw
    exact hw
  cases hb : published c xs p with
  | none => cases act <;> simp [enabled,Permitted,view,site,a.locals,a.shared,a.deferred,hb]
  | some v =>
    cases act <;> simp [enabled,Permitted,view,site,a.locals,a.shared,a.deferred,hb,val v hb]
    exact fun _ => eq_comm

private theorem run (safe : Runtime.valid cs) (a : Image c cs h m w xs s)
    (ys : List GroupEvent) (legal : ∀ e ∈ ys, reserved c cs h e.site) :
    (permits c s ys ↔ ∀ pre e post, ys = pre ++ e::post → Permitted c w (xs ++ pre) e) ∧
    Image c cs h m w (xs ++ ys) (ys.foldl (progress c) s) := by
  induction ys generalizing xs s with
  | nil => simp [permits,a]
  | cons y ys ih =>
    have hy := legal y (by simp)
    obtain ⟨log,mem⟩ := ih (evolve safe a y hy) (fun e he => legal e (by simp [he]))
    refine ⟨?_,by simpa using mem⟩
    rw [permits,Bool.and_eq_true,enabledAt a y hy,log]
    constructor
    · rintro ⟨first,rest⟩ pre e post eq
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        simpa [← eq.1] using first
      | cons t pre =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        simpa using rest pre e post tail
    · intro valid
      refine ⟨by simpa using valid [] y ys rfl,?_⟩
      intro pre e post he
      simpa using valid (y::pre) e post (by simp [he])

def startGroup (m : File) (cs : List Runtime.Cell) (h : List Runtime.Call) (w : W) : Machine W :=
  ⟨⟨Runtime.loaded m cs h,fun _ => true⟩,w,fun _ _ => .idle⟩

/-- An arbitrary interleaving through any set of reserved slots. Each
lookup uses the selected plan for its own site and the global resolver
state before this event. Every slot's final word is determined by its
own publication order. All other cells retain their exact mixed content. -/
theorem interleaved (c : GroupConfig W) (m : File) (safe : Runtime.valid cs)
    (h : List Runtime.Call) (w : W) (es : List GroupEvent)
    (legal : ∀ e ∈ es, reserved c cs h e.site) :
    let initial := startGroup m cs h w
    let final := es.foldl (progress c) initial
    (permits c initial es ↔ ∀ pre e post, es = pre ++ e::post → Permitted c w pre e) ∧
    Image c cs h (Runtime.loaded m cs h) w es final ∧
    ∀ d ∈ cs, (∀ e ∈ es, d.site ≠ e.site) →
      read final.slot.mem d.site d.size = Runtime.content (Runtime.relocated m cs) h d := by
  have a : Image c cs h (Runtime.loaded m cs h) w [] (startGroup m cs h w) := by
    constructor
    · intros; rfl
    · rfl
    · intro p
      cases hc : c.cache p <;> simp [published,binding,hc,project,startGroup]
    · intro p _
      cases hc : c.cache p <;> simp [published,binding,hc,project,startGroup]
    · intros; rfl
  obtain ⟨log,mem⟩ := run safe a es legal
  simp only [List.nil_append] at log mem
  refine ⟨log,mem,?_⟩
  intro d hd no
  rw [← Runtime.effect safe m h d hd]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [read_at,read_at]
  apply mem.frame
  intro e he
  obtain ⟨_,_,placed⟩ := legal e he
  have sep := List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true _ _ |>.mp safe).2 _ hd) _ placed
  have gap : d.site + d.size ≤ e.site ∨ e.site + 8 ≤ d.site := by
    exact of_decide_eq_true (((Bool.or_eq_true ..).mp sep).resolve_left (fun h => no e he (eq_of_beq h)))
  rw [read_length] at hi
  omega

end Relr.Dynamic.Concurrent
