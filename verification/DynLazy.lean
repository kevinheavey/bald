import DynGroup

/-!
Single-threaded lazy x86-64 PLT binding. The initial image applies
ordinary relocations and rebases each deferred jump slot's implicit
resolver address. The first call replaces just that slot. Calls are
indexed by decoded JUMP_SLOT requests in a fixed lookup scope.
-/
namespace Relr.Dynamic.Lazy

open Elf Store

structure Policy where
  now : Bool := false
  dynamicWeak : Bool := false
  strict : Bool := false

/-- RTLD_NOW (or LD_BIND_NOW), DT_BIND_NOW, DF_BIND_NOW and DF_1_NOW. -/
def eager (policy : Policy) (ts : Tags) : Bool :=
  policy.now || (ts.lookup 24).isSome ||
    ((ts.lookup 30).getD 0).testBit 3 || ((ts.lookup 0x6ffffffb).getD 0).testBit 0

def startup (delay : Bool) (m : File) (r : Request) : Request :=
  match r.expr with
  | .jump _ => if delay then ⟨r.site,.relative (peek 8 m r.site)⟩ else r
  | _ => r

@[simp] theorem startup_site (d : Bool) (m : File) (r : Request) :
    (startup d m r).site = r.site := by
  cases r with
  | mk p e => cases e <;> cases d <;> rfl

def initialRows (policy : Policy) (o : Dso) :=
  o.rs.map (startup (!eager policy o.dir.ts) o.mem)

def apart (rs : List Request) : Bool :=
  rs.all fun r => rs.all fun q =>
    decide (q = r ∨ r.site + 8 ≤ q.site ∨ q.site + 8 ≤ r.site)

def ready (policy : Policy) (symbols : List Symbol) (o : Dso) : Bool :=
  apart o.rs && applies symbols o.mem (initialRows policy o) policy.dynamicWeak

structure State where
  mem : File
  pending : Nat → Bool

def start (policy : Policy) (symbols : List Symbol) (o : Dso) : State :=
  let rows := initialRows policy o
  ⟨relocate symbols o.mem rows o.src.bias (rows.map Request.lower) policy.dynamicWeak,
    fun _ => !eager policy o.dir.ts⟩

/-- Share the prepared memory across all loader observations. -/
def preparedStart (policy : Policy) (symbols : List Symbol) (o : Dso) : State :=
  let rows := initialRows policy o
  let image := prepareWrites symbols o.mem rows o.src.bias (rows.map Request.lower) policy.dynamicWeak
  ⟨image.mem,fun _ => !eager policy o.dir.ts⟩

@[csimp] theorem start_compiled : start = preparedStart := by
  funext policy symbols o
  simp only [start,preparedStart,prepareWrites_eq]

/-- Every original request still has either its re-entry value or
the value of the matching resolution. Outside bytes never change. -/
structure Valid (policy : Policy) (symbols : List Symbol) (o : Dso) (st : State) : Prop where
  rows : ∀ r ∈ o.rs, Value symbols o.src.bias (startup (st.pending r.site) o.mem r).expr
    (peek 8 st.mem r.site) policy.dynamicWeak
  outside : ∀ p, (∀ r ∈ o.rs, p < r.site ∨ r.site + 8 ≤ p) → st.mem p = o.mem p

variable {policy : Policy} {symbols : List Symbol} {o : Dso} {st : State}

theorem initial (ok : ready policy symbols o) : Valid policy symbols o (start policy symbols o) := by
  have h := apply_sound (Bool.and_eq_true _ _ |>.mp ok).2 o.src.bias (List.Perm.refl _)
  constructor
  · intro r hr
    have res := (h.1 _ (List.mem_map_of_mem (f := (startup (!eager policy o.dir.ts) o.mem)) hr)).2
    rw [startup_site] at res
    exact res
  · intro p away
    apply h.2
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    rw [startup_site]
    exact away r hr

def patch (st : State) (p v : Nat) : State :=
  ⟨applyWrite st.mem ⟨p,order false (octets 8 (v % 2^64))⟩,
    fun q => if q = p then false else st.pending q⟩

/-- A failed dispatch has no target. Its state can be inspected, but
a real loader may terminate the process after a missing strong symbol. -/
def dispatch (policy : Policy) (symbols : List Symbol) (st : State) (p : Nat) (s : Symbol) :
    Option Nat × State :=
  if st.pending p then
    match resolveWith policy.dynamicWeak symbols s with
    | some v => (some (v % 2^64), patch st p v)
    | none => (none,st)
  else (some (peek 8 st.mem p),st)

def invoke (policy : Policy) (symbols : List Symbol) (o : Dso) (st : State) (r : Request) :
    Option Nat × State :=
  if o.rs.contains r then
    match r.expr with
    | .jump s => dispatch policy symbols st r.site s
    | _ => (none,st)
  else (none,st)

theorem cached {p : Nat} {s : Symbol} (hit : st.pending p = false) :
    dispatch policy symbols st p s = (some (peek 8 st.mem p),st) := by simp [dispatch,hit]

theorem first_call {p : Nat} {s : Symbol} {v : Nat}
    (pending : st.pending p) (found : resolveWith policy.dynamicWeak symbols s = some v) :
    dispatch policy symbols st p s = (some (v % 2^64), patch st p v) ∧
    peek 8 (patch st p v).mem p = v % 2^64 ∧
    dispatch policy symbols (patch st p v) p s = (some (v % 2^64),patch st p v) ∧
    ∀ q, q < p ∨ p+8 ≤ q → (patch st p v).mem q = st.mem q := by
  have word : peek 8 (patch st p v).mem p = v % 2^64 :=
    read_word st.mem p 8 (v % 2^64) false (Nat.mod_lt _ (by decide : 0 < 2^64))
  refine ⟨by simp [dispatch,pending,found],word,?_,?_⟩
  · rw [cached (by simp [patch]),word]
  · intro q hq
    apply unchanged
    simp only [word_size]
    exact hq

private theorem settled {p : Nat} {s : Symbol}
    (valid : Valid policy symbols o st) (hr : ⟨p,.jump s⟩ ∈ o.rs)
    (hit : st.pending p = false) :
    ∃ v, resolveWith policy.dynamicWeak symbols s = some v ∧ peek 8 st.mem p = v % 2^64 := by
  simpa only [startup,hit,Bool.false_eq_true,ite_false,Value,← resolveWith_iff] using
    valid.rows ⟨p,.jump s⟩ hr

theorem unresolved {p : Nat} {s : Symbol}
    (valid : Valid policy symbols o st) (hr : ⟨p,.jump s⟩ ∈ o.rs)
    (missing : resolveWith policy.dynamicWeak symbols s = none) :
    st.pending p = true ∧ invoke policy symbols o st ⟨p,.jump s⟩ = (none,st) := by
  cases hit : st.pending p with
  | true => simp [invoke,hr,dispatch,hit,missing]
  | false =>
    obtain ⟨v,h,_⟩ := settled valid hr hit
    rw [missing] at h
    contradiction

private theorem changed {p v : Nat} {s : Symbol}
    (ok : ready policy symbols o) (valid : Valid policy symbols o st)
    (hr : ⟨p,.jump s⟩ ∈ o.rs) (pending : st.pending p)
    (found : resolveWith policy.dynamicWeak symbols s = some v) :
    Valid policy symbols o (patch st p v) := by
  have facts := first_call pending found
  constructor
  · intro r h
    have split := (Bool.and_eq_true _ _ |>.mp ok).1
    simp only [apart,List.all_eq_true,decide_eq_true_eq] at split
    have gap : r = ⟨p,.jump s⟩ ∨ p+8 ≤ r.site ∨ r.site+8 ≤ p := split _ hr _ h
    rcases gap with rfl | gap
    · have witness := (resolveWith_iff _ _ _ _).mp found
      rw [show (patch st p v).pending p = false by simp [patch]]
      exact ⟨v,witness,facts.2.1⟩
    · have ne : r.site ≠ p := by omega
      have same : peek 8 (patch st p v).mem r.site = peek 8 st.mem r.site := by
        unfold patch peek
        rw [read_disjoint _ _ _ _ (by simp only [word_size]; exact gap)]
      have eq : (patch st p v).pending r.site = st.pending r.site := ite_eq_right ne
      rw [same,eq]
      exact valid.rows r h
  · intro q h
    exact (facts.2.2.2 q (h _ hr)).trans (valid.outside q h)

theorem invoke_sound (ok : ready policy symbols o) (valid : Valid policy symbols o st)
    (r : Request) : Valid policy symbols o (invoke policy symbols o st r).2 := by
  unfold invoke
  split
  · rename_i present
    have hr : r ∈ o.rs := by simpa using present
    cases r with
    | mk p e =>
      cases e <;> try exact valid
      rename_i s
      change Valid policy symbols o (dispatch policy symbols st p s).2
      unfold dispatch
      cases wait : st.pending p with
      | false => exact valid
      | true =>
        cases h : resolveWith policy.dynamicWeak symbols s with
        | none => exact valid
        | some v => exact changed ok valid hr wait h
  · exact valid

theorem history (ok : ready policy symbols o) (calls : List Request) :
    Valid policy symbols o
      (calls.foldl (fun st r => (invoke policy symbols o st r).2) (start policy symbols o)) := by
  have loop (xs : List Request) (state : State) (valid : Valid policy symbols o state) :
      Valid policy symbols o (xs.foldl (fun st r => (invoke policy symbols o st r).2) state) := by
    induction xs generalizing state with
    | nil => exact valid
    | cons x _ ih => exact ih _ (invoke_sound ok valid x)
  exact loop _ _ (initial ok)

/-- After every prefix, the cached address and a fresh lookup agree.
Resolution of a strong missing reference returns no target. -/
theorem target {p : Nat} {s : Symbol}
    (valid : Valid policy symbols o st) (hr : ⟨p,.jump s⟩ ∈ o.rs) :
    (invoke policy symbols o st ⟨p,.jump s⟩).1 =
      (resolveWith policy.dynamicWeak symbols s).map (· % 2^64) := by
  simp [invoke,hr]
  cases hit : st.pending p with
  | false =>
    obtain ⟨v,h,w⟩ := settled valid hr hit
    simp [dispatch,hit,h,w]
  | true =>
    cases h : resolveWith policy.dynamicWeak symbols s <;> simp [dispatch,hit,h]

/-- A cached jump slot cannot become pending again in a later call. -/
theorem stable (r : Request) {p : Nat} (hit : st.pending p = false) :
    (invoke policy symbols o st r).2.pending p = false := by
  unfold invoke
  split
  · cases r.expr <;> try exact hit
    rename_i s
    simp only [dispatch]
    split
    · cases resolveWith policy.dynamicWeak symbols s <;> simp [patch,hit]
    · exact hit
  · exact hit

private theorem pending_step {p : Nat} {s : Symbol}
    (ok : ready policy symbols o) (hr : ⟨p,.jump s⟩ ∈ o.rs) (r : Request) :
    (invoke policy symbols o st r).2.pending p = true ↔
      st.pending p = true ∧ (resolveWith policy.dynamicWeak symbols s = none ∨
        Request.mk p (.jump s) ≠ r) := by
  by_cases same : Request.mk p (.jump s) = r
  · subst r
    cases pending : st.pending p <;> cases answer : resolveWith policy.dynamicWeak symbols s <;>
      simp [invoke,hr,dispatch,answer,patch,pending]
  · have unchanged : (invoke policy symbols o st r).2.pending p = st.pending p := by
      by_cases present : r ∈ o.rs
      · have split := (Bool.and_eq_true _ _ |>.mp ok).1
        simp only [apart,List.all_eq_true,decide_eq_true_eq] at split
        have gap : p + 8 ≤ r.site ∨ r.site + 8 ≤ p :=
          (split r present _ hr).resolve_left same |>.symm
        have ne : p ≠ r.site := by omega
        unfold invoke
        split
        · cases r.expr <;> try rfl
          rename_i t
          change (dispatch policy symbols st r.site t).2.pending p = st.pending p
          unfold dispatch
          split
          · cases resolveWith policy.dynamicWeak symbols t <;> simp [patch,ne]
          · rfl
        · rfl
      · simp [invoke,present]
    simp [unchanged,same]

/-- A successful first use consumes exactly this slot's pending flag.
An eager slot never becomes pending. Failed lookups do not populate a
cache entry. The statement covers every finite list, including repeated
calls, invalid requests and calls to other symbols. -/
theorem pending_exact {p : Nat} {s : Symbol}
    (ok : ready policy symbols o) (hr : ⟨p,.jump s⟩ ∈ o.rs) (calls : List Request) :
    (calls.foldl (fun st r => (invoke policy symbols o st r).2)
      (start policy symbols o)).pending p = true ↔
    eager policy o.dir.ts = false ∧
      (resolveWith policy.dynamicWeak symbols s = none ∨ Request.mk p (.jump s) ∉ calls) := by
  have loop (xs : List Request) (state : State) :
      (xs.foldl (fun st r => (invoke policy symbols o st r).2) state).pending p = true ↔
      state.pending p = true ∧
        (resolveWith policy.dynamicWeak symbols s = none ∨ Request.mk p (.jump s) ∉ xs) := by
    induction xs generalizing state with
    | nil => simp
    | cons r xs ih =>
      rw [List.foldl_cons,ih,pending_step ok hr]
      by_cases none : resolveWith policy.dynamicWeak symbols s = none <;>
        simp [none,and_assoc]
  rw [loop]
  simp [start]

end Relr.Dynamic.Lazy
