import DynLazy
import DynIfuncElf

/-! One lazy JUMP_SLOT, an arbitrary number of callers and a stateful
resolver. A miss, a resolver effect and publication are separate events.
The lookup scope is fixed. Slot loads/stores and the specified resolver
effect are individually atomic, with no atomicity across those steps. -/
namespace Relr.Dynamic.Concurrent

open Elf Store

/-- Specializing the IFUNC dispatcher to a zero-addend PLT reference
retains the selected symbol's exact physical index and type. -/
theorem selected {src : Source} {deps : List Source} {returns : Ifunc.Returns}
    (c : Ifunc.Certificate src deps returns) {ref : Symbol} {addr : Nat}
    (ok : Ifunc.dispatch (Ifunc.scope c.root c.libs) 0 (.named ref 0) =
      some ⟨.invoke addr,0⟩) :
    ∃ s, Selected ((Ifunc.scope c.root c.libs).map Prod.fst) ref s ∧ s.addr = addr ∧
      ∃ o ∈ c.root::c.libs, ∃ i raw, o.raw[i]? = some raw ∧
        s = interpret o.src o.dir o.vers i raw ∧ raw.info % 16 = 10 := by
  obtain ⟨s,k,hs,win,_,kind⟩ := Ifunc.dispatch_sound ok
  obtain ⟨o,ho,i,r,hr,eq,ty⟩ := Ifunc.origin c hs
  simp at kind
  exact ⟨s,win,kind.2.symm,o,ho,i,r,hr,eq,ty.symm.trans kind.1⟩

inductive Phase where
  | idle
  | entered
  | resolved (target : Nat)
  deriving DecidableEq, Repr

inductive Action where
  | miss
  | resolve (target : Nat)
  | publish (target : Nat)
  | hit (target : Nat)
  deriving DecidableEq, Repr

structure Event where
  caller : Nat
  action : Action
  deriving DecidableEq, Repr

variable {W : Type}

/-- Resolve takes a caller id and shared state and returns new state and
a target address. The resolver may return a different address each time. -/
structure Config (W : Type) where
  site : Nat
  cache : Bool
  resolve : Nat → W → W × Nat

structure State (W : Type) where
  slot : Lazy.State
  world : W
  phase : Nat → Phase

def init (slot : Lazy.State) (world : W) : State W := ⟨slot,world,fun _ => .idle⟩

def enabled (c : Config W) (s : State W) (e : Event) : Bool :=
  match e.action with
  | .miss => decide (s.phase e.caller = .idle) && s.slot.pending c.site
  | .resolve v => decide (s.phase e.caller = .entered) && v == (c.resolve e.caller s.world).2
  | .publish v => decide (s.phase e.caller = .resolved v)
  | .hit v => decide (s.phase e.caller = .idle) && !s.slot.pending c.site &&
      v == peek 8 s.slot.mem c.site

def advance (c : Config W) (s : State W) (e : Event) : State W :=
  let set (p : Phase) := fun t => if t = e.caller then p else s.phase t
  match e.action with
  | .miss => { s with phase := set .entered }
  | .resolve v => { s with phase := set (.resolved v), world := (c.resolve e.caller s.world).1 }
  | .publish v =>
    ⟨if c.cache then Lazy.patch s.slot c.site v else s.slot,s.world,set .idle⟩
  | .hit _ => { s with phase := set .idle }

def accept (c : Config W) (s : State W) : List Event → Bool
  | [] => true
  | e::es => enabled c s e && accept c (advance c s e) es

/-- Abstract observations, defined by independent projections of the log. -/
def phaseAt (xs : List Event) (t : Nat) : Phase :=
  match xs.reverse.find? (fun e => e.caller == t) with
  | some ⟨_,.miss⟩ => .entered
  | some ⟨_,.resolve v⟩ => .resolved v
  | _ => .idle

def binding (cache : Bool) (xs : List Event) : Option Nat :=
  if cache then (xs.reverse.filterMap fun e => match e.action with
    | .publish v => some (v % 2^64)
    | _ => none).head?
  else none

def effects (xs : List Event) := xs.filterMap fun e => match e.action with
  | .resolve _ => some e.caller
  | _ => none

def result (c : Config W) (w : W) (xs : List Event) :=
  (effects xs).foldl (fun acc t => (c.resolve t acc).1) w

def Allowed (c : Config W) (w : W) (xs : List Event) (e : Event) : Prop :=
  match e.action with
  | .miss => phaseAt xs e.caller = .idle ∧ binding c.cache xs = none
  | .resolve v => phaseAt xs e.caller = .entered ∧ v = (c.resolve e.caller (result c w xs)).2
  | .publish v => phaseAt xs e.caller = .resolved v
  | .hit v => phaseAt xs e.caller = .idle ∧ binding c.cache xs = some v

structure Matches (c : Config W) (m : File) (w : W) (xs : List Event) (s : State W) : Prop where
  localState : ∀ t, s.phase t = phaseAt xs t
  shared : s.world = result c w xs
  deferred : s.slot.pending c.site = (binding c.cache xs).isNone
  word : peek 8 s.slot.mem c.site = (binding c.cache xs).getD (peek 8 m c.site)
  frame : ∀ q, q < c.site ∨ c.site + 8 ≤ q → s.slot.mem q = m q

variable {c : Config W} {m : File} {w : W} {xs : List Event} {s : State W}

private theorem permission (h : Matches c m w xs s) (e : Event) :
    enabled c s e ↔ Allowed c w xs e := by
  obtain ⟨t,a⟩ := e
  cases a <;> cases hb : binding c.cache xs <;>
    simp [enabled,Allowed,h.localState,h.shared,h.deferred,h.word,hb,and_assoc]
  exact fun _ => eq_comm

private theorem preserve (h : Matches c m w xs s) (e : Event) :
    Matches c m w (xs ++ [e]) (advance c s e) := by
  obtain ⟨t,a⟩ := e
  constructor
  · intro u
    by_cases he : u = t
    · subst u
      cases a <;> simp [advance,phaseAt]
    · cases a <;> simp [advance,h.localState,phaseAt,he,Ne.symm he]
  · cases a <;> simp [advance,h.shared,result,effects,List.foldl_append] <;> rfl
  · cases a <;> cases hc : c.cache <;>
      simp [advance,hc,Lazy.patch,h.deferred,binding]
  · have hw : ∀ v, peek 8 (Lazy.patch s.slot c.site v).mem c.site = v % 2^64 :=
      fun v => read_word s.slot.mem c.site 8 (v % 2^64) false
        (Nat.mod_lt _ (by decide : 0 < 2^64))
    cases a <;> cases hc : c.cache <;>
      simp [advance,hc,hw,h.word,binding]
  · intro q away
    have hf : ∀ v, (Lazy.patch s.slot c.site v).mem q = m q := by
      intro v
      rw [← h.frame q away]
      apply unchanged
      simp only [word_size]
      exact away
    cases a <;> cases hc : c.cache <;> simp [advance,hc,hf,h.frame q away]

private theorem prefixes (h : Matches c m w xs s) (ys : List Event) :
    Matches c m w (xs ++ ys) (ys.foldl (advance c) s) := by
  induction ys generalizing xs s with
  | nil => simpa
  | cons y ys ih => simpa using ih (preserve h y)

private theorem exact_log (h : Matches c m w xs s) (ys : List Event) :
    accept c s ys ↔ ∀ pre e post, ys = pre ++ e::post → Allowed c w (xs ++ pre) e := by
  induction ys generalizing xs s with
  | nil =>
    simp [accept]
  | cons y ys ih =>
    rw [accept,Bool.and_eq_true,permission h,ih (preserve h y)]
    constructor
    · rintro ⟨a,b⟩ pre e post he
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at he
        simpa [← he.1] using a
      | cons p pre =>
        obtain ⟨rfl,rest⟩ := List.cons.inj he
        simpa using b pre e post rest
    · intro hlog
      refine ⟨by simpa using hlog [] y ys rfl,?_⟩
      intro pre e post he
      simpa using hlog (y::pre) e post (by simp [he])

/-- Exact characterization of accepted schedules. Every prefix has the
last published word (or the re-entry word), all and only the effects in
resolver order, the most recent private answer for each caller, and a
frame for every byte outside the eight-byte slot. -/
theorem trace_sound (c : Config W) (slot : Lazy.State) (pending : slot.pending c.site)
    (w : W) (ys : List Event) :
    (accept c (init slot w) ys ↔ ∀ pre e post, ys = pre ++ e::post → Allowed c w pre e) ∧
    Matches c slot.mem w ys (ys.foldl (advance c) (init slot w)) := by
  have h : Matches c slot.mem w [] (init slot w) := by
    cases hc : c.cache <;> constructor <;>
      simp [init,phaseAt,result,binding,effects,pending,hc]
  exact ⟨by simpa using exact_log h ys,by simpa using prefixes h ys⟩

def tickets (site : Nat) (cache : Bool) (target : Nat → Nat) : Config Nat :=
  ⟨site,cache,fun _ n => (n+1,target n)⟩

theorem ticket_count (site : Nat) (cache : Bool) (target : Nat → Nat)
    (n : Nat) (ys : List Event) :
    result (tickets site cache target) n ys = n + (effects ys).length := by
  unfold result
  generalize effects ys = ts
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons,List.length_cons]
    rw [ih]
    simp [tickets]
    omega

/-! Eager fixups. Preserve the order of resolver calls, which can affect
subsequent answers. The byte writes can still be permuted independently
when the resolver state is disjoint from the destination words. -/
open Ifunc

abbrev Handler (W : Type) := Nat → Nat → W → W × Nat

def calls (symbols : Exports) (bias : Nat) (rows : List Row) : List (Nat × Nat) :=
  rows.filterMap fun r => match dispatch symbols bias r.target with
    | some ⟨.invoke a,_⟩ => some (r.site,a)
    | _ => none

def consume (f : Handler W) (acc : W × Returns) (call : Nat × Nat) : W × Returns :=
  let (next,v) := f call.1 call.2 acc.1
  (next,fun p r => if (p,r) = call then v else acc.2 p r)

def collect (f : Handler W) (w : W) (xs : List (Nat × Nat)) : W × Returns :=
  xs.foldl (consume f) (w,fun _ _ => 0)

def worldAfter (f : Handler W) (w : W) (xs : List (Nat × Nat)) :=
  xs.foldl (fun a x => (f x.1 x.2 a).1) w

private theorem sharedAfter (f : Handler W) (acc : W × Returns) (xs : List (Nat × Nat)) :
    (xs.foldl (consume f) acc).1 = worldAfter f acc.1 xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x _ ih => exact ih (consume f acc x)

private theorem retained (f : Handler W) (acc : W × Returns) (xs : List (Nat × Nat))
    (p r : Nat) (absent : (p,r) ∉ xs) :
    (xs.foldl (consume f) acc).2 p r = acc.2 p r := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at absent
    rw [List.foldl_cons,ih _ absent.2]
    simp [consume,absent.1]

private theorem sitesSubset (symbols : Exports) (bias : Nat) (rows : List Row) :
    ((calls symbols bias rows).map Prod.fst).Sublist (rows.map Row.site) := by
  induction rows with
  | nil => exact List.Sublist.slnil
  | cons row rows ih =>
    cases h : dispatch symbols bias row.target with
    | none =>
      simp [calls,h]
      exact List.Sublist.cons _ ih
    | some plan =>
      obtain ⟨route,_⟩ := plan
      cases route <;> simp [calls,List.filterMap_cons,h]
      · exact List.Sublist.cons _ ih
      · exact ih

private theorem uniqueSites {symbols : Exports} {bias : Nat} {initial : File} {returns : Returns}
    {rows : List Row} (ok : checkRows symbols bias returns initial rows) :
    ((calls symbols bias rows).map Prod.fst).Nodup := by
  let rs := rows.map (request symbols bias returns)
  have sorted : (planned rs).Perm (rs.map Request.lower) := List.mergeSort_perm _ _
  have safe := ((Bool.and_eq_true _ _).mp ok).2
  have nodup := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp safe).1).2
  have h := (sorted.map Op.site).nodup_iff.mp (of_decide_eq_true nodup)
  apply List.Nodup.sublist (sitesSubset symbols bias rows)
  simpa [rs,List.map_map,Function.comp_def,Request.lower,request] using h

theorem eager_effects (f : Handler W) (w : W) (symbols : Exports) (bias : Nat)
    (rows : List Row) (initial : File)
    (ok : checkRows symbols bias (collect f w (calls symbols bias rows)).2 initial rows)
    {schedule : List Op} (pm : schedule.Perm ((rows.map
      (request symbols bias (collect f w (calls symbols bias rows)).2)).map Request.lower)) :
    let xs := calls symbols bias rows
    let answers := collect f w xs
    let final := schedule.foldl (step [] 0) initial
    answers.1 = worldAfter f w xs ∧
    (∀ pre p r post, xs = pre ++ (p,r)::post →
      answers.2 p r = (f p r (worldAfter f w pre)).2) ∧
    (∀ row ∈ rows, (schedule.map Op.site).count row.site = 1 ∧
      Effect symbols bias answers.2 row (peek 8 final row.site)) ∧
    (∀ q, (∀ row ∈ rows, q < row.site ∨ row.site + 8 ≤ q) → final q = initial q) := by
  refine ⟨sharedAfter f _ _,?_,Ifunc.effects ok pm⟩
  intro pre p r post split
  have h := uniqueSites ok
  rw [split,List.map_append,List.map_cons] at h
  have clean := List.Nodup.sublist (List.suffix_append _ _).sublist h
  have absent : (p,r) ∉ post := fun bad =>
    (List.nodup_cons.mp clean).1 (List.mem_map_of_mem Prod.fst bad)
  change (collect f w (calls symbols bias rows)).2 p r = _
  rw [split,collect,List.foldl_append,List.foldl_cons,retained f _ post p r absent]
  simp [consume,sharedAfter]

end Relr.Dynamic.Concurrent
