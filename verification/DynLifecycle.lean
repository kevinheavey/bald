import DynGroup

/-! Startup and teardown for a closed group. Read relocated callback
words from the exact virtual bytes certified by the group checker. -/
namespace Relr.Dynamic.Lifecycle

open Elf Store Mapping

structure Hooks where
  pre : List Nat
  init : List Nat
  fini : List Nat
  deriving DecidableEq, Repr

def array (o : Dso) (m : File) (tag size : Nat) : Except String (List Nat) :=
  match o.dir.ts.lookup tag, o.dir.ts.lookup size with
  | none, none => .ok []
  | some a, some n =>
    if n % 8 == 0 && (mapRange o.dir.ss o.src.bytes.size a n).isSome then
      .ok ((List.range (n / 8)).map fun i => peek 8 m (a+8*i))
    else .error "invalid lifecycle array"
  | _,_ => .error "incomplete lifecycle tags"

def ArrayAt (o : Dso) (m : File) (tag size : Nat) (xs : List Nat) : Prop :=
  (o.dir.ts.lookup tag = none ∧ o.dir.ts.lookup size = none ∧ xs = []) ∨
  ∃ a n off, o.dir.ts.lookup tag = some a ∧ o.dir.ts.lookup size = some n ∧
    mapRange o.dir.ss o.src.bytes.size a n = some off ∧ xs.length * 8 = n ∧
    ∀ i < xs.length, xs[i]? = some (peek 8 m (a+8*i))

theorem array_exact {o : Dso} {m : File} {tag sz : Nat} {xs : List Nat}
    (ok : array o m tag sz = .ok xs) : ArrayAt o m tag sz xs := by
  unfold array at ok
  split at ok
  · cases ok; exact .inl ⟨by assumption,by assumption,rfl⟩
  · rename_i a n h1 h2
    split at ok
    · rename_i good
      cases ok
      obtain ⟨div,off⟩ := Bool.and_eq_true _ _ |>.mp good
      obtain ⟨addr,mapped⟩ := Option.isSome_iff_exists.mp off
      refine .inr ⟨a,n,addr,h1,h2,mapped,?_,?_⟩
      · simp only [List.length_map,List.length_range]
        have := eq_of_beq div
        omega
      · intro i hi
        simp only [List.length_map,List.length_range] at hi
        rw [List.getElem?_map,List.getElem?_range hi]
        rfl
    · cases ok
  · cases ok

def direct (o : Dso) (tag : Nat) :=
  (o.dir.ts.lookup tag).toList.map fun v => o.src.bias + v

def callbacks (o : Dso) (m : File) : Except String Hooks := do
  let pre ← array o m 32 33
  let init ← array o m 25 27
  let fini ← array o m 26 28
  return ⟨pre,direct o 12 ++ init,fini.reverse ++ direct o 13⟩

private theorem bound {α β : Type} {p : Except String α}
    {k : α → Except String β} {y : β}
    (ok : (p >>= k) = .ok y) : ∃ x, p = .ok x ∧ k x = .ok y := by
  cases p with
  | error => cases ok
  | ok x => exact ⟨x,rfl,ok⟩

theorem callbacks_exact {o : Dso} {m : File} {h : Hooks}
    (ok : callbacks o m = .ok h) : ArrayAt o m 32 33 h.pre ∧
    ∃ init fini, ArrayAt o m 25 27 init ∧ ArrayAt o m 26 28 fini ∧
      h.init = direct o 12 ++ init ∧ h.fini = fini.reverse ++ direct o 13 := by
  unfold callbacks at ok
  obtain ⟨pre,a,h⟩ := bound ok
  obtain ⟨init,b,h⟩ := bound h
  obtain ⟨fini,c,h⟩ := bound h
  cases h
  exact ⟨array_exact a,init,fini,array_exact b,array_exact c,rfl,rfl⟩

structure Item where
  node : Node
  hooks : Hooks
  deriving DecidableEq, Repr

def ready (done : List NameBytes) (o : Item) := o.node.needed.all done.contains

/-- Choose the first remaining object whose dependencies have completed.
Ties use reverse BFS order. Reject cycles without a topological schedule. -/
def order : Nat → List NameBytes → List Item → Option (List Item)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel+1, done, a::as => do
    let q := a::as
    let o ← q.find? (ready done)
    let more ← order fuel (o.node.soname :: done) (q.erase o)
    return o::more

def Precedes (done : List NameBytes) (os : List Item) : Prop :=
  ∀ pre o post, os = pre ++ o :: post →
    ∀ name ∈ o.node.needed, name ∈ done ∨ ∃ dep ∈ pre, dep.node.soname = name

theorem order_exact {fuel : Nat} {done : List NameBytes} {pending os : List Item}
    (ok : order fuel done pending = some os) :
    os.Perm pending ∧ Precedes done os := by
  induction fuel generalizing done pending os with
  | zero =>
    cases pending with
    | nil => cases ok; exact ⟨.nil,by simp [Precedes]⟩
    | cons => cases ok
  | succ fuel ih =>
    cases pending with
    | nil => cases ok; exact ⟨.nil,by simp [Precedes]⟩
    | cons a as =>
      rw [order] at ok
      cases hit : (a::as).find? (ready done) with
      | none => rw [hit] at ok; cases ok
      | some x =>
        simp only [hit, Option.bind_eq_bind, Option.some_bind] at ok
        cases tail : order fuel (x.node.soname :: done) ((a::as).erase x) with
        | none => rw [tail] at ok; cases ok
        | some xs =>
          rw [tail] at ok
          cases ok
          obtain ⟨perm,earlier⟩ := ih tail
          refine ⟨(perm.cons x).trans (List.perm_cons_erase (List.mem_of_find?_eq_some hit)).symm,?_⟩
          intro pre y post eq n hn
          cases pre with
          | nil =>
            cases eq
            have h := List.find?_some hit
            simp only [ready,List.all_eq_true] at h
            exact .inl (by simpa using h n hn)
          | cons z zs =>
            obtain ⟨rfl,e⟩ := List.cons.inj eq
            rcases earlier zs y post e n hn with h|⟨dep,mem,same⟩
            · rcases List.mem_cons.mp h with h|h
              · exact .inr ⟨x,by simp,h.symm⟩
              · exact .inl h
            · exact .inr ⟨dep,List.mem_cons_of_mem _ mem,same⟩

def executable (o : Dso) (target : Nat) : Bool :=
  target < 2^64 && target ≥ o.src.bias &&
    o.dir.ss.enum.any fun (i,s) => Mapping.hit (target-o.src.bias) s &&
      (number o.src.bytes (number o.src.bytes 32 8 + i*56+4) 4).testBit 0

variable {root : Source} {libs : List Source} {dw : Bool}

def events (i : Item) := i.hooks.pre ++ i.hooks.init ++ i.hooks.fini

def decode (p : Program root libs dw) (startup : Bool) (o : Dso) : Except String Item := do
  let h ← callbacks o (p.loaded o)
  need (h.pre.isEmpty || (startup && o.node.soname == p.main.node.soname))
    "preinit outside executable"
  let item := Item.mk (selectedNode p.rewrites o) h
  need ((events item).all fun a => p.objects.any fun t => executable t a)
    "nonexecutable callback"
  return item

structure Schedule where
  items : List Item
  deriving DecidableEq, Repr

def schedule (p : Program root libs dw) (startup : Bool) : Except String Schedule := do
  let xs ← p.objects.mapM (decode p startup)
  let some os := order xs.length [] xs.reverse | throw "cyclic initialization order"
  return ⟨os⟩

def Schedule.start (s : Schedule) : List Nat :=
  (s.items.bind (fun i => i.hooks.pre)) ++ s.items.bind (fun i => i.hooks.init)

def Schedule.stop (s : Schedule) : List Nat :=
  s.items.reverse.bind (fun i => i.hooks.fini)

private theorem mapped {p : Program root libs dw} {startup : Bool} {objs : List Dso} {xs : List Item}
    (ok : objs.mapM (decode p startup) = .ok xs) :
    xs.map (fun i => i.node.soname) = objs.map (fun o => o.node.soname) ∧
    ∀ i ∈ xs, ∃ o ∈ objs, decode p startup o = .ok i := by
  induction objs generalizing xs with
  | nil => cases ok; simp
  | cons o os ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,rest⟩ := bound ok
    obtain ⟨ys,tail,e⟩ := bound rest
    cases e
    obtain ⟨labels,each⟩ := ih tail
    constructor
    · unfold decode at first
      obtain ⟨h,_,f⟩ := bound first
      obtain ⟨_,_,f⟩ := bound f
      obtain ⟨_,_,f⟩ := bound f
      cases f
      rw [List.map_cons,List.map_cons,labels]
      rfl
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hy
      · exact ⟨o,by simp,first⟩
      · obtain ⟨u,hu,eq⟩ := each _ hy
        exact ⟨u,List.mem_cons_of_mem _ hu,eq⟩

private theorem need_ok {b : Bool} {why : String} {x : Unit} (h : need b why = .ok x) : b := by
  cases b
  · cases h
  · rfl

def FromImage (p : Program root libs dw) (startup : Bool) (i : Item) : Prop :=
  ∃ o ∈ p.objects, i.node = selectedNode p.rewrites o ∧
    callbacks o (p.loaded o) = .ok i.hooks ∧
    (i.hooks.pre = [] ∨ (startup ∧ o.node.soname = p.main.node.soname)) ∧
    (∀ a ∈ events i, ∃ t ∈ p.objects, executable t a) ∧
    (∀ r ∈ o.rs, Value (scopeOf p.objects) o.src.bias r.expr
      (peek 8 (p.loaded o) r.site) dw)

/-- Exactly one occurrence per reachable file, in dependency order.
Each callback points into an executable mapping. Only the startup
image may contribute preinit events, all before ordinary init. -/
theorem schedule_sound {p : Program root libs dw} {startup : Bool} {s : Schedule}
    (ok : schedule p startup = .ok s) :
    (s.items.map (fun i => i.node.soname)).Perm p.order ∧
    (s.items.map (fun i => i.node.soname)).Nodup ∧ Precedes [] s.items ∧
    ∀ i ∈ s.items, FromImage p startup i := by
  unfold schedule at ok
  obtain ⟨xs,hx,rest⟩ := bound ok
  split at rest
  · rename_i os sorted
    cases rest
    obtain ⟨perm,prior⟩ := order_exact sorted
    have pm := perm.trans (List.reverse_perm _)
    obtain ⟨labels,each⟩ := mapped hx
    obtain ⟨disc,names,_⟩ := program_sound p
    have result := pm.map (fun i => i.node.soname)
    rw [labels,names] at result
    refine ⟨result,result.nodup_iff.mpr disc.unique,prior,?_⟩
    intro i hi
    obtain ⟨o,ho,read⟩ := each _ (pm.mem_iff.mp hi)
    unfold decode at read
    obtain ⟨h,got,rest⟩ := bound read
    obtain ⟨_,pre,rest⟩ := bound rest
    obtain ⟨_,exec,rest⟩ := bound rest
    cases rest
    refine ⟨o,ho,rfl,got,?_,?_,(p.loaded_sound ho).1⟩
    · simpa using need_ok pre
    · simpa [List.all_eq_true,List.any_eq_true] using need_ok exec
  · cases rest

inductive Change where
  | acquire
  | release
  deriving DecidableEq, Repr

/-- A closed, unloadable group with a single external handle class.
Every successful acquisition increments the count. No acquisition
while resident may initialize the group twice. -/
def run (s : Schedule) : List Change → Nat → Option (Nat × List Nat)
  | [], n => some (n,[])
  | .acquire :: rest, n => do
    let (final,calls) ← run s rest (n+1)
    return (final, (if n = 0 then s.start else []) ++ calls)
  | .release :: _, 0 => none
  | .release :: rest, n+1 => do
    let (final,calls) ← run s rest n
    return (final, (if n = 0 then s.stop else []) ++ calls)

def periods (s : Schedule) : Nat → List Nat
  | 0 => []
  | n+1 => s.start ++ s.stop ++ periods s n

def active (s : Schedule) (n : Nat) := if n = 0 then [] else s.start

/-- All histories consist of complete initialization/finalization
periods followed only by initialization if the group is still live.
Include an earlier start if the initial handle count is nonzero. -/
theorem history_exact {s : Schedule} {n final : Nat} {ops : List Change} {calls : List Nat}
    (ok : run s ops n = some (final,calls)) :
    n + ops.count .acquire = final + ops.count .release ∧
    ∃ k, active s n ++ calls = periods s k ++ active s final := by
  induction ops generalizing n calls with
  | nil => cases ok; exact ⟨by simp,0,by simp [periods]⟩
  | cons x xs ih =>
    cases x with
    | acquire =>
      rw [run] at ok
      cases h : run s xs (n+1) with
      | none => rw [h] at ok; cases ok
      | some result =>
        obtain ⟨f,tail⟩ := result
        rw [h] at ok
        cases ok
        obtain ⟨count,k,eq⟩ := ih h
        refine ⟨?_,k,?_⟩
        · simp [List.count_cons] at *; omega
        · cases n <;> simpa [active] using eq
    | release =>
      cases n with
      | zero => cases ok
      | succ n =>
        rw [run] at ok
        cases h : run s xs n with
        | none => rw [h] at ok; cases ok
        | some result =>
          obtain ⟨f,tail⟩ := result
          rw [h] at ok
          cases ok
          obtain ⟨count,k,eq⟩ := ih h
          constructor
          · simp [List.count_cons] at *; omega
          · cases n with
            | zero =>
              refine ⟨k+1,?_⟩
              simp [active] at eq
              simp [active,periods,eq]
            | succ n => exact ⟨k,by simpa [active] using eq⟩

/-- On teardown each dependent precedes every dependency it names. -/
theorem shutdown_sound {p : Program root libs dw} {startup : Bool} {s : Schedule}
    (ok : schedule p startup = .ok s)
    {pre post : List Item} {o : Item} (pos : s.items.reverse = pre ++ o :: post)
    {name : NameBytes} (edge : name ∈ o.node.needed) :
    ∃ dep ∈ post, dep.node.soname = name := by
  have eq := congrArg List.reverse pos
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at eq
  have dep := (schedule_sound ok).2.2.1 _ _ _ eq name edge
  simpa using dep

/-- No prefix can release more handles than have been acquired. -/
def Safe (n : Nat) (ops : List Change) : Prop :=
  ∀ pre post, ops = pre ++ post → pre.count .release ≤ n + pre.count .acquire

private theorem push_safe (n : Nat) (ops : List Change) :
    Safe n (.acquire :: ops) ↔ Safe (n+1) ops := by
  constructor
  · intro ok pre post eq
    have h := ok (.acquire::pre) post (by simp [eq])
    simp [List.count_cons] at h
    omega
  · intro ok pre post eq
    cases pre with
    | nil => simp
    | cons x xs =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      have h := ok xs post e
      simp [List.count_cons]
      omega

private theorem pop_safe (n : Nat) (ops : List Change) :
    Safe (n+1) (.release :: ops) ↔ Safe n ops := by
  constructor
  · intro ok pre post eq
    have h := ok (.release::pre) post (by simp [eq])
    simp [List.count_cons] at h
    omega
  · intro ok pre post eq
    cases pre with
    | nil => simp
    | cons x xs =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      have h := ok xs post e
      simp [List.count_cons]
      omega

theorem run_iff (s : Schedule) (ops : List Change) (n : Nat) :
    (run s ops n).isSome ↔ Safe n ops := by
  induction ops generalizing n with
  | nil => simp [run,Safe]
  | cons x xs ih =>
    cases x with
    | acquire =>
      rw [push_safe,← ih,run]
      cases run s xs (n+1) <;> simp
    | release =>
      cases n with
      | zero =>
        have bad : ¬ Safe 0 (.release :: xs) := by
          intro h
          have := h [.release] xs rfl
          simp at this
        simp [run,bad]
      | succ n =>
        rw [pop_safe,← ih,run]
        cases run s xs n <;> simp

end Relr.Dynamic.Lifecycle
