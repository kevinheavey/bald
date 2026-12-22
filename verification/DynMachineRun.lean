import DynMachine
import DynLifetimeRuntime
import DynRuntimeEffects

/-! Execute a checked hook list or a resolver directly on relocated
memory. Effects of each callback are the next callback's input. -/
namespace Relr.Dynamic.Machine

open Relr.Dynamic.Mixed Store Elf

def beginAt (pc : Nat) (m : File) : State :=
  ⟨some pc,{get := fun _ => none},[],m⟩

variable {d : Domain} {fuel : Nat} {m m' : File} {pcs : List Nat}

def hooks (d : Domain) (fuel : Nat) : List Nat → File → Option File
  | [], m => some m
  | pc :: ps, m => do
    let (_,t) ← execute d fuel (beginAt pc m)
    hooks d fuel ps t.mem

inductive Executions (d : Domain) (fuel : Nat) : List Nat → File → File → Prop
  | done (m : File) : Executions d fuel [] m m
  | call {pc : Nat} {ps : List Nat} {m n : File} {es : List Event} {t : State}
      (run : Path d (beginAt pc m) es t) (len : es.length ≤ fuel)
      (rest : Executions d fuel ps t.mem n) : Executions d fuel (pc::ps) m n

theorem hooks_iff : hooks d fuel pcs m = some m' ↔ Executions d fuel pcs m m' := by
  induction pcs generalizing m with
  | nil =>
    constructor
    · intro h; cases h; exact .done _
    · intro h; cases h; rfl
  | cons p ps ih =>
    have t : (beginAt p m).pc ≠ none := by simp [beginAt]
    rw [hooks]
    constructor
    · cases h : execute d fuel (beginAt p m) with
      | none => intro e; cases e
      | some result =>
        obtain ⟨es,u⟩ := result
        obtain ⟨path,len⟩ := (trace_iff t).mp h
        exact fun ok => .call path len (ih.mp ok)
    · intro h
      cases h with
      | call path len rest =>
        rw [(trace_iff t).mpr ⟨path,len⟩]
        exact ih.mpr rest

theorem hooks_reserved (ok : Executions d fuel pcs m m') (c : Runtime.Cell)
    (member : c ∈ d.cells) :
    read m' c.site (Runtime.reservation c) = read m c.site (Runtime.reservation c) := by
  induction ok with
  | done => rfl
  | call path _ _ ih => exact ih.trans (reserved path c member)

variable {cfg : Runtime.Config} {root : Image} {files : List Image}

def domain (g : Runtime.Group cfg root files) : Domain := ⟨g.os,g.batches.flatten,[]⟩

def sameArrays (o : Image) (m n : File) :=
  [(32,33),(25,27),(26,28)].all fun (tag,size) =>
    (Runtime.array o m tag size).toOption == (Runtime.array o n tag size).toOption

def runHooks (g : Runtime.Group cfg root files) (h : List Runtime.Call)
    (startup fini : Bool) (fuel : Nat) (m : File) : Option File := do
  let items ← (Runtime.lifetimePlan g h startup).toOption
  guard (g.os.all (fun o => sameArrays o (g.mem h) m) = true)
  let schedule := Lifecycle.Schedule.mk items
  hooks (domain g) fuel (if fini then schedule.stop else schedule.start) m

theorem lifecycle (g : Runtime.Group cfg root files) {h : List Runtime.Call}
    {startup fini : Bool} (ok : runHooks g h startup fini fuel m = some m') :
    ∃ items, (items.map (fun i : Lifecycle.Item => i.node.soname)).Perm g.names ∧
      (∀ i ∈ items, ∃ o ∈ g.os, Runtime.PhysicalHooks g h startup o i) ∧
      (∀ o ∈ g.os, sameArrays o (g.mem h) m) ∧
      Executions (domain g) fuel (if fini then (Lifecycle.Schedule.mk items).stop
        else (Lifecycle.Schedule.mk items).start) m m' ∧
      ∀ c ∈ g.batches.flatten, read m' c.site (Runtime.reservation c) =
        read m c.site (Runtime.reservation c) := by
  unfold runHooks at ok
  cases hp : Runtime.lifetimePlan g h startup with
  | error => rw [hp] at ok; cases ok
  | ok items =>
    rw [hp] at ok
    have plan := Runtime.lifetime_exact hp
    cases ha : g.os.all (fun o => sameArrays o (g.mem h) m)
    · simp [Except.toOption,ha,guard] at ok; cases ok
    simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,ha,guard,ite_true,
      pure] at ok
    have runs : Executions (domain g) fuel (if fini then (Lifecycle.Schedule.mk items).stop
        else (Lifecycle.Schedule.mk items).start) m m' := hooks_iff.mp ok
    exact ⟨_,plan.1,plan.2.2.2.2,List.all_eq_true.mp ha,runs,hooks_reserved runs⟩

/-- Search the admitted batch for a deferred IFUNC with a resolved
definition. The result contains the loader's address, with no resolver
answer supplied by the caller. -/
def resolver (d : Domain) (site : Nat) : Option Nat := do
  let c ← d.cells.find? fun c => c.site == site
  match c.action with
  | .jump _ (some ⟨.invoke r,0⟩) => some r
  | _ => none

variable {site addr v : Nat}

theorem resolver_cell (ok : resolver d site = some addr) :
    ∃ stub, Runtime.Cell.mk site (.jump stub (some ⟨.invoke addr,0⟩)) ∈ d.cells := by
  unfold resolver at ok
  cases found : d.cells.find? (fun c => c.site == site) with
  | none => rw [found] at ok; cases ok
  | some c =>
    have hm := List.mem_of_find?_eq_some found
    have eq : c.site = site := by simpa using List.find?_some found
    obtain ⟨p,a⟩ := c
    simp only at eq
    subst p
    rw [found] at ok
    simp only [Option.bind_eq_bind,Option.bind_some] at ok
    split at ok
    · cases ok; exact ⟨_,hm⟩
    · cases ok

theorem resolver_record (g : Runtime.Group cfg root files)
    (ok : resolver (domain g) site = some addr) :
    ∃ o ∈ g.os, Reach (Runtime.node root) (files.map Runtime.node) o.dir.soname ∧
      ∃ r stub, Runtime.PhysicalRecord o r ∧ site = o.src.bias + r.offset ∧
      Runtime.lower cfg g.os g.tlsRows.reduceOption o r =
        .ok (.jump stub (some ⟨.invoke addr,0⟩)) := by
  obtain ⟨stub,mem⟩ := resolver_cell ok
  obtain ⟨o,ho,h,r,hr,atSite,encoded⟩ := Runtime.provenance g mem
  exact ⟨o,ho,h,r,stub,hr,atSite,encoded⟩

def call (d : Domain) (fuel pc : Nat) (m : File) : Option (Nat × File) := do
  let (_,t) ← execute d fuel (beginAt pc m)
  return (← t.regs.get 0,t.mem)

theorem call_exact (ok : call d fuel addr m = some (v,m')) :
    ∃ es t, Path d (beginAt addr m) es t ∧ es.length ≤ fuel ∧
      t.regs.get 0 = some v ∧ m' = t.mem ∧
      m' = queue m (es.flatMap Event.stores) ∧
      ∀ c ∈ d.cells, read m' c.site (Runtime.reservation c) =
        read m c.site (Runtime.reservation c) := by
  unfold call at ok
  cases run : execute d fuel (beginAt addr m) with
  | none => rw [run] at ok; cases ok
  | some result =>
    obtain ⟨es,t⟩ := result
    obtain ⟨path,len⟩ := (trace_iff (s := beginAt addr m) (by simp [beginAt])).mp run
    rw [run] at ok
    cases h : t.regs.get 0 with
    | none => simp [h] at ok
    | some y =>
      simp [h] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨_,_,path,len,h,rfl,(effects path).2.1,reserved path⟩

structure Session where
  mem : File
  cached : Nat → Bool

def cold (m : File) : Session := ⟨m,fun _ => false⟩

def publish (s : Session) (cache : Bool) (site target : Nat) : Session :=
  if cache then
    ⟨applyWrite s.mem ⟨site,Runtime.word target⟩,
     fun p => if p == site then true else s.cached p⟩
  else s

def bind (d : Domain) (fuel : Nat) (cache : Bool) (s : Session)
    (site : Nat) : Option (Nat × Session) := do
  let pc ← resolver d site
  if s.cached site then return (peek 8 s.mem site,s)
  let (target,m) ← call d fuel pc s.mem
  guard (permits d 0 target 1 = true)
  return (target,publish {s with mem := m} cache site target)

variable {s t : Session} {cache : Bool}

theorem cache_hit (found : resolver d site = some addr) (hit : s.cached site) :
    bind d fuel cache s site = some (peek 8 s.mem site,s) := by simp [bind,found,hit]

theorem cache_miss (miss : s.cached site = false)
    (ok : bind d fuel cache s site = some (v,t)) :
    ∃ pc es u, resolver d site = some pc ∧ Path d (beginAt pc s.mem) es u ∧
      u.regs.get 0 = some v ∧ permits d 0 v 1 ∧
      t = publish {s with mem := u.mem} cache site v := by
  unfold bind at ok
  cases hr : resolver d site with
  | none => rw [hr] at ok; cases ok
  | some pc =>
    simp only [hr,miss,Bool.false_eq_true,ite_false,Option.bind_eq_bind,Option.bind_some,
      pure] at ok
    cases run : call d fuel pc s.mem with
    | none => rw [run] at ok; cases ok
    | some pair =>
      obtain ⟨y,n⟩ := pair
      have adm := call_exact run
      cases hy : permits d 0 y 1 with
      | false => rw [run] at ok; simp [guard,hy] at ok; cases ok
      | true =>
        simp [run,guard,hy] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨es,u,path,_,ret,eq,_⟩ := adm
        exact ⟨pc,_,_,rfl,path,ret,hy,by rw [eq]⟩

def invoke (d : Domain) (fuel : Nat) (cache : Bool) (s : Session)
    (site : Nat) : Option (Nat × Session) := do
  let (target,bound) ← bind d fuel cache s site
  let (result,m) ← call d fuel target bound.mem
  return (result,{bound with mem := m})

theorem invoke_exact (ok : invoke d fuel cache s site = some (v,t)) :
    ∃ target b es u, bind d fuel cache s site = some (target,b) ∧
      Path d (beginAt target b.mem) es u ∧ u.regs.get 0 = some v ∧
      t = {b with mem := u.mem} ∧ ∀ c ∈ d.cells,
        read t.mem c.site (Runtime.reservation c) = read b.mem c.site (Runtime.reservation c) := by
  unfold invoke at ok
  cases hb : bind d fuel cache s site with
  | none => rw [hb] at ok; cases ok
  | some pair =>
    obtain ⟨target,b⟩ := pair
    rw [hb] at ok
    cases hc : call d fuel target b.mem with
    | none => simp [hc] at ok
    | some pair =>
      obtain ⟨x,n⟩ := pair
      simp [hc] at ok
      obtain ⟨rfl,rfl⟩ := ok
      obtain ⟨es,u,path,_,ret,eq,_,kept⟩ := call_exact hc
      exact ⟨target,b,_,_,rfl,path,ret,by rw [eq],kept⟩


theorem patch (s : Session) (p x : Nat) (fit : x < modulus) :
    peek 8 (publish s true p x).mem p = x := by
  have hx : x < 256^8 := fit
  simpa only [publish,Runtime.word,Nat.mod_eq_of_lt fit,modulus,ite_true] using
    (show peek 8 (applyWrite s.mem ⟨p,Runtime.word x⟩) p = x from by
      unfold Runtime.word
      rw [Nat.mod_eq_of_lt fit]
      exact read_word s.mem p 8 x false hx)

/-- The first call's published address is the resolver's actual RAX,
and survives all of the implementation's own instructions. -/
theorem bound_target (miss : s.cached site = false)
    (ok : invoke d fuel true s site = some (v,t)) :
    ∃ pc es u target, resolver d site = some pc ∧ Path d (beginAt pc s.mem) es u ∧
      u.regs.get 0 = some target ∧ t.cached site ∧ peek 8 t.mem site = target ∧
      ∀ n, bind d n true t site = some (target,t) := by
  obtain ⟨target,b,_,_,first,_,_,after,kept⟩ := invoke_exact ok
  obtain ⟨pc,es,u,found,path,answer,exec,patching⟩ := cache_miss miss first
  obtain ⟨stub,member⟩ := resolver_cell found
  have h : read t.mem site 8 = read b.mem site 8 := kept _ member
  have cached : t.cached site := by simp [after,patching,publish]
  have limit : target < modulus := by
    have := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp exec).1
    unfold modulus
    omega
  have entry : peek 8 t.mem site = target := by
    rw [peek,h,patching]
    exact patch _ _ _ limit
  refine ⟨_,_,_,_,found,path,answer,cached,entry,fun n => ?_⟩
  rw [cache_hit found cached,entry]

end Relr.Dynamic.Machine
