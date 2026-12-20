import DynMachineRun

/-! Explicit instruction scheduling. Threads retain private registers,
PCs and shadow stacks. Each step reads the current shared memory, and
each locked fetch-and-add is one indivisible transition. -/
namespace Relr.Dynamic.Machine.Threads
open Store Elf

inductive Kind
  | resolver (site : Nat)
  | body
  | callback
  deriving DecidableEq, Repr

structure Task where
  kind : Kind
  pc : Option Nat
  regs : Registers
  stack : List Nat

def task (k : Kind) (s : State) : Task := ⟨k,s.pc,s.regs,s.stack⟩
def Task.atMemory (q : Task) (m : File) : State := ⟨q.pc,q.regs,q.stack,m⟩

structure Pool where
  shared : Session
  tasks : Nat → Option Task

def fresh (s : Session) : Pool := ⟨s,fun _ => none⟩

def change (p : Pool) (i : Nat) (s : Session) (q : Option Task) : Pool :=
  ⟨s,fun j => if j == i then q else p.tasks j⟩

def launch (p : Pool) (i : Nat) (s : Session) (k : Kind) (pc : Nat) :=
  change p i s (some (task k (beginAt pc s.mem)))

def continued (p : Pool) (i : Nat) (k : Kind) (t : State) :=
  change p i {p.shared with mem := t.mem} (some (task k t))

inductive Command
  | hook (pc : Nat)
  | demand (site : Nat)
  | tick
  | finish
  deriving DecidableEq, Repr

inductive Log
  | hook (pc : Nat)
  | miss (site pc : Nat)
  | hit (site target : Nat)
  | instruction (step : Event)
  | resolved (site target : Nat)
  | returned (result : Nat)
  | completed
  deriving DecidableEq, Repr

def turn (d : Domain) (cache : Bool) (p : Pool) (i : Nat) (cmd : Command) :
    Option (Log × Pool) :=
  let s := p.shared
  match p.tasks i, cmd with
  | none, .hook pc => some (.hook pc, launch p i s .callback pc)
  | none, .demand site => do
    let pc ← resolver d site
    if s.cached site then
      let x := peek 8 s.mem site
      return (.hit site x,launch p i s .body x)
    else return (.miss site pc,launch p i s (.resolver site) pc)
  | some q, .tick => do
    let (e,t) ← step d (q.atMemory s.mem)
    return (.instruction e,continued p i q.kind t)
  | some q, .finish =>
    match q.pc, q.kind with
    | none, .resolver site => do
      let x ← q.regs.get 0
      guard (permits d 0 x 1 = true)
      return (.resolved site x,launch p i (publish s cache site x) .body x)
    | none, .body => do
      let x ← q.regs.get 0
      return (.returned x,change p i s none)
    | none, .callback => some (.completed, change p i s none)
    | _, _ => none
  | _, _ => none

/-- Concrete requirements on the current invocation for each event.
In particular a resolver cannot publish an address from another caller. -/
inductive Legal (d : Domain) (cache : Bool) (p : Pool) (i : Nat) :
    Command → Log → Pool → Prop
  | hook {pc} (idle : p.tasks i = none) :
      Legal d cache p i (.hook pc) (.hook pc) (launch p i p.shared .callback pc)
  | miss {site pc} (idle : p.tasks i = none) (entry : resolver d site = some pc)
      (pending : p.shared.cached site = false) :
      Legal d cache p i (.demand site) (.miss site pc)
        (launch p i p.shared (.resolver site) pc)
  | hit {site pc} (idle : p.tasks i = none) (entry : resolver d site = some pc)
      (hit : p.shared.cached site) :
      Legal d cache p i (.demand site) (.hit site (peek 8 p.shared.mem site))
        (launch p i p.shared .body (peek 8 p.shared.mem site))
  | instruction {q : Task} {e t} (active : p.tasks i = some q)
      (step : Transition d (q.atMemory p.shared.mem) e t) :
      Legal d cache p i .tick (.instruction e) (continued p i q.kind t)
  | resolved {q : Task} {site x} (active : p.tasks i = some q) (stop : q.pc = none)
      (role : q.kind = .resolver site) (answer : q.regs.get 0 = some x) (exec : permits d 0 x 1) :
      Legal d cache p i .finish (.resolved site x)
        (launch p i (publish p.shared cache site x) .body x)
  | returned {q : Task} {x} (active : p.tasks i = some q) (stop : q.pc = none)
      (role : q.kind = .body) (answer : q.regs.get 0 = some x) :
      Legal d cache p i .finish (.returned x) (change p i p.shared none)
  | completed {q : Task} (active : p.tasks i = some q) (stop : q.pc = none)
      (role : q.kind = .callback) :
      Legal d cache p i .finish .completed (change p i p.shared none)

variable {d : Domain} {cache : Bool} {p u : Pool} {i : Nat} {cmd : Command} {log : Log}

theorem turn_iff : turn d cache p i cmd = some (log,u) ↔ Legal d cache p i cmd log u := by
  constructor
  · intro ok
    unfold turn at ok
    simp only at ok
    cases h : p.tasks i <;> cases cmd <;> rw [h] at ok <;> try contradiction
    · cases ok; exact .hook h
    · rename_i site
      cases he : resolver d site with
      | none => simp [he] at ok
      | some pc =>
        cases hit : p.shared.cached site <;> simp [he,hit] at ok <;> obtain ⟨rfl,rfl⟩ := ok
        · exact .miss h he hit
        · exact .hit h he hit
    · rename_i q
      cases hs : step d (q.atMemory p.shared.mem) with
      | none => simp [hs] at ok
      | some pair =>
        obtain ⟨e,t⟩ := pair
        simp [hs] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact .instruction h (step_iff.mp hs)
    · rename_i q
      cases hs : q.pc <;> cases hk : q.kind <;> simp [hs,hk] at ok
      · cases ha : q.regs.get 0 with
        | none => simp [ha] at ok
        | some x =>
          cases hx : permits d 0 x 1
          · simp [ha,hx,guard] at ok; cases ok
          · simp [ha,hx,guard] at ok
            obtain ⟨rfl,rfl⟩ := ok
            exact .resolved h hs hk ha hx
      · cases ha : q.regs.get 0 with
        | none => simp [ha] at ok
        | some x =>
          simp [ha] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact .returned h hs hk ha
      · obtain ⟨rfl,rfl⟩ := ok
        exact .completed h hs hk
  · intro ok
    cases ok with
    | hook h => simp [turn,h]
    | hit h he cached => simp [turn,h,he,cached]
    | miss h he pending => simp [turn,h,he,pending]
    | instruction h s => simp [turn,h,step_iff.mpr s]
    | resolved h hs hk ha hx => simp [turn,h,hs,hk,ha,hx,guard]
    | returned h hs hk ha => simp [turn,h,hs,hk,ha]
    | completed h hs hk => simp [turn,h,hs,hk]

def run (d : Domain) (cache : Bool) : Pool → List (Nat × Command) → Option (List Log × Pool)
  | p, [] => some ([],p)
  | p, (i,c)::cs => do
    let (e,t) ← turn d cache p i c
    let (es,u) ← run d cache t cs
    return (e::es,u)

inductive History (d : Domain) (cache : Bool) :
    Pool → List (Nat × Command) → List Log → Pool → Prop
  | done (p : Pool) : History d cache p [] [] p
  | more {p t u i cmd log cs es}
      (first : Legal d cache p i cmd log t) (rest : History d cache t cs es u) :
      History d cache p ((i,cmd)::cs) (log::es) u

variable {cs : List (Nat × Command)} {es : List Log}

theorem run_iff : run d cache p cs = some (es,u) ↔ History d cache p cs es u := by
  induction cs generalizing p es with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done _
    · intro ok; cases ok; rfl
  | cons pair cs ih =>
    obtain ⟨i,c⟩ := pair
    rw [run]
    constructor
    · cases ht : turn d cache p i c with
      | none => intro ok; cases ok
      | some pair =>
        obtain ⟨e,t⟩ := pair
        cases hr : run d cache t cs with
        | none => simp [hr]
        | some result =>
          obtain ⟨xs,v⟩ := result
          intro eq
          simp [hr] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact .more (turn_iff.mp ht) (ih.mp hr)
    · intro ok
      cases ok with
      | more first rest => simp [turn_iff.mpr first,ih.mpr rest]

def Owned (d : Domain) (p : Pool) : Prop :=
  ∀ i q site, p.tasks i = some q → q.kind = .resolver site →
    ∃ addr, resolver d site = some addr

theorem private_regs (ok : Legal d cache p i cmd log u) (j : Nat) (ne : j ≠ i) :
    u.tasks j = p.tasks j := by
  cases ok <;> simp [launch,continued,change,ne]

private theorem owns (ok : Legal d cache p i cmd log u) (owned : Owned d p) :
    Owned d u := by
  intro j q site active role
  by_cases eq : j = i
  · subst j
    cases ok <;> simp [launch,continued,change] at active <;> subst q <;>
      simp [task] at role
    · subst site
      exact ⟨_,by assumption⟩
    · exact owned _ _ _ (by assumption) role
  · rw [private_regs ok j eq] at active
    exact owned _ _ _ active role

def stores (cache : Bool) : Log → List Write
  | .instruction e => e.stores
  | .resolved s v => if cache then [⟨s,Runtime.word v⟩] else []
  | _ => []

theorem published (ok : Legal d cache p i cmd log u) :
    u.shared.mem = queue p.shared.mem (stores cache log) := by
  cases ok with
  | instruction _ h => exact (next h).2.1
  | resolved => cases cache <;> rfl
  | _ => rfl

theorem memory (ok : History d cache p cs es u) :
    u.shared.mem = queue p.shared.mem (es.flatMap (stores cache)) := by
  induction ok with
  | done => rfl
  | more first _ ih =>
    rw [List.flatMap_cons,queue_append,← published first,ih]

def updates (site : Nat) (cache : Bool) (old : Bool × List Nat) :
    Log → Bool × List Nat
  | .resolved p x => if cache && site == p then (true,Runtime.word x) else old
  | _ => old

def current (site : Nat) (p : Pool) :=
  (p.shared.cached site,read p.shared.mem site 8)

theorem step_reserved {a b : State} {e : Event} (h : Transition d a e b)
    (c : Runtime.Cell) (present : c ∈ d.cells) :
    read b.mem c.site (Runtime.reservation c) =
      read a.mem c.site (Runtime.reservation c) := by
  rw [(next h).2.1]
  apply read_frame
  intro w hw
  obtain ⟨len,good⟩ := (next h).2.2 w hw
  rw [len]
  simpa using List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp good).2 _ present

private theorem update (ok : Legal d cache p i cmd log u) (owned : Owned d p)
    (safe : Runtime.valid d.cells) {site addr} (member : resolver d site = some addr) :
    current site u = updates site cache (current site p) log := by
  obtain ⟨_,present⟩ := resolver_cell member
  cases ok with
  | instruction _ h =>
    exact Prod.ext rfl (step_reserved h _ present)
  | @resolved q dest x active stop role answer exec =>
    obtain ⟨_,src⟩ := owned _ _ _ active role
    obtain ⟨_,other⟩ := resolver_cell src
    cases cache with
    | false => rfl
    | true =>
      by_cases eq : site = dest
      · subst dest
        have h := read_write p.shared.mem ⟨site, Runtime.word x⟩
        simp only [Runtime.width] at h
        simp [current,updates,launch,change,publish,h]
      · have sep := List.all_eq_true.mp
          (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp safe).2 _ present) _ other
        have gap : dest+8 ≤ site ∨ site+8 ≤ dest := by
          have away : site+8 ≤ dest ∨ dest+8 ≤ site :=
            of_decide_eq_true (((Bool.or_eq_true ..).mp sep).resolve_left (fun h => eq (eq_of_beq h)))
          exact away.symm
        have h := read_disjoint p.shared.mem ⟨dest,Runtime.word x⟩ site 8 (by simpa using gap)
        simp [current,updates,launch,change,publish,eq,h]
  | _ => rfl

/-- Every slot is determined by its own publication order, even if
resolver instructions from different callers interleave. -/
theorem slot (safe : Runtime.valid d.cells) (owned : Owned d p)
    (ok : History d cache p cs es u) {site addr}
    (member : resolver d site = some addr) :
    current site u = es.foldl (updates site cache) (current site p) ∧ Owned d u := by
  induction ok with
  | done => exact ⟨rfl,owned⟩
  | more first _ ih =>
    rw [List.foldl_cons,← update first owned safe member]
    exact ih (owns first owned)


/-- Locked XADD reads this thread's operand and the shared word at the
same step. The register receives the old word, the store receives the
sum modulo 2^64. No other memory byte is written by the step. -/
theorem xadd {q : Task} {e : Event} {a : Address} {r : Nat}
    (ok : Legal d cache p i .tick (.instruction e) u) (active : p.tasks i = some q)
    (op : e.ins.op = .xadd a r) :
    ∃ addr inc t, q.regs.location a = some addr ∧ q.regs.get r = some inc ∧
      u.tasks i = some t ∧
      let old := peek 8 p.shared.mem addr
      t.regs.get r = some (old % modulus) ∧
      read u.shared.mem addr 8 = Runtime.word (add old inc) ∧
      ∀ j, j < addr ∨ addr+8 ≤ j → u.shared.mem j = p.shared.mem j := by
  cases ok with
  | @instruction w _ t hw h =>
    rw [active] at hw
    cases hw
    obtain ⟨_,_,_,f,fe,_,_,_,rfl⟩ := h
    rw [op] at fe
    simp only [evaluate,Task.atMemory,Registers.set,guard] at fe
    cases ha : q.regs.location a with
    | none => simp [ha] at fe
    | some addr =>
      cases hi : q.regs.get r with
      | none =>
        simp only [ha,Option.bind_eq_bind,Option.bind_some] at fe
        split at fe
        · simp [hi] at fe
        · cases fe
      | some inc =>
        simp only [ha,Option.bind_eq_bind,Option.bind_some] at fe
        split at fe
        · split at fe
          · simp [hi] at fe
            subst f
            let old := peek 8 p.shared.mem addr
            have rd := read_write p.shared.mem ⟨addr,Runtime.word (add old inc)⟩
            simp only [Runtime.width] at rd
            refine ⟨addr,inc,_,rfl,rfl,by simp [continued,change]; rfl,?_,rd,?_⟩
            · simp [task,commit,Registers.flags]
            · intro j hj
              exact unchanged p.shared.mem ⟨addr,Runtime.word (add old inc)⟩ j (by simpa using hj)
          · simp [hi] at fe
        · cases fe

/-- A history in which one word is written only by locked increments.
The side conditions concern pre-step operands and write footprints.
Neither the new value nor any thread's result is assumed. -/
inductive Tracks (d : Domain) (cache : Bool) (addr : Nat) :
    Pool → List (Nat × Command) → List Log → Pool → Nat → Prop
  | done (p : Pool) : Tracks d cache addr p [] [] p 0
  | other {p t u : Pool} {i : Nat} {cmd : Command} {log : Log} {cs : List (Nat × Command)} {es : List Log} {n : Nat} (first : Legal d cache p i cmd log t)
      (away : ∀ w ∈ stores cache log, w.offset + w.bytes.length ≤ addr ∨ addr+8 ≤ w.offset)
      (rest : Tracks d cache addr t cs es u n) :
      Tracks d cache addr p ((i,cmd)::cs) (log::es) u n
  | issue {p t u : Pool} {i : Nat} {e} {cs : List (Nat × Command)} {es : List Log} {n q a r} (first : Legal d cache p i .tick (.instruction e) t)
      (active : p.tasks i = some q) (op : e.ins.op = .xadd a r)
      (loc : q.regs.location a = some addr) (one : q.regs.get r = some 1)
      (rest : Tracks d cache addr t cs es u n) :
      Tracks d cache addr p ((i,.tick)::cs) (.instruction e::es) u (n+1)

private theorem peek_exact {m : File} {addr v : Nat} (h : read m addr 8 = Runtime.word v) :
    peek 8 m addr = v % modulus := by
  have hw := read_write m ⟨addr,Runtime.word v⟩
  simp only [Runtime.width] at hw
  rw [peek,h,← hw]
  exact read_word m addr 8 (v % 2^64) false (Nat.mod_lt _ (by decide : 0 < 2^64))

variable {addr v n : Nat}

/-- Total increments determine the word after any interleaving,
including across 64-bit wraparound. -/
theorem tickets (steps : Tracks d cache addr p cs es u n)
    (initial : peek 8 p.shared.mem addr = v % modulus) :
    History d cache p cs es u ∧ peek 8 u.shared.mem addr = (v+n) % modulus := by
  induction steps generalizing v with
  | done => exact ⟨.done _,initial⟩
  | other first away _ ih =>
    have same := published first
    rw [peek] at initial
    obtain ⟨rest,last⟩ := ih (v := v) (by
      rw [peek,same,read_frame _ _ _ _ away]
      exact initial)
    exact ⟨.more first rest,last⟩
  | @issue p t u i e cs es n q a r first active op loc one _ ih =>
    obtain ⟨dest,inc,_,hd,hr,_,_,word,_⟩ := xadd first active op
    rw [loc] at hd
    rw [one] at hr
    cases hd
    cases hr
    have nextWord : peek 8 t.shared.mem addr = (v+1) % modulus := by
      rw [peek_exact word,initial,add,Nat.mod_mod,Nat.mod_add_mod]
    obtain ⟨rest,last⟩ := ih nextWord
    exact ⟨.more first rest,by rw [last,show v+1+n = v+(n+1) by omega]⟩

/-- The next issuer receives exactly the ticket at the prefix length.
It may subsequently be descheduled without losing this private result. -/
theorem ticket {q : Task} {a : Address} {r : Nat} {e : Event} {t : Pool}
    (prefixSteps : Tracks d cache addr p cs es u n)
    (initial : peek 8 p.shared.mem addr = v % modulus)
    (nextStep : Legal d cache u i .tick (.instruction e) t)
    (active : u.tasks i = some q) (op : e.ins.op = .xadd a r)
    (loc : q.regs.location a = some addr) :
    ∃ w, t.tasks i = some w ∧ w.regs.get r = some ((v+n) % modulus) := by
  obtain ⟨dest,_,w,hd,_,hw,old,_⟩ := xadd nextStep active op
  rw [loc] at hd
  cases hd
  rw [(tickets prefixSteps initial).2,Nat.mod_mod] at old
  exact ⟨w,hw,old⟩

end Relr.Dynamic.Machine.Threads
