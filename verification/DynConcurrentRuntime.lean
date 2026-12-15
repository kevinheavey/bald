import DynConcurrent
import DynRuntime

/-! Concurrent publication on the same memory as mixed ELF startup.
Only the byte image collapses to a single winning call. All resolver
effects, including those of overtaken callers, remain observable. -/
namespace Relr.Dynamic.Concurrent
open Store

variable {W : Type}

private def writeBack (m : File) (site : Nat) (winner : Option Nat) :=
  match winner with
  | none => m
  | some v => applyWrite m ⟨site,Runtime.word v⟩

private theorem lastWrite (m : File) (p u v : Nat) :
    applyWrite (applyWrite m ⟨p,Runtime.word u⟩) ⟨p,Runtime.word v⟩ =
      applyWrite m ⟨p,Runtime.word v⟩ := by
  funext q
  by_cases inside : p ≤ q ∧ q < p+8
  · rw [changed _ _ _ (by simpa using inside),changed _ _ _ (by simpa using inside)]
  · have away : q < p ∨ p+8 ≤ q := by omega
    rw [unchanged _ _ _ (by simpa using away),unchanged _ _ _ (by simpa using away),
      unchanged _ _ _ (by simpa using away)]

private theorem collapse (c : Config W) (s : State W) (es : List Event) :
    (es.foldl (advance c) s).slot.mem = writeBack s.slot.mem c.site (binding c.cache es) := by
  rw [← List.reverse_reverse es]
  generalize es.reverse = rev
  induction rev with
  | nil => cases c.cache <;> rfl
  | cons e rev ih =>
    obtain ⟨t,a⟩ := e
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    generalize rev.reverse.foldl (advance c) s = prev at ih ⊢
    cases a <;> cases hc : c.cache <;>
      simp [advance,hc,Lazy.patch,ih,binding,writeBack]
    simp only [Runtime.word,Nat.mod_mod]
    split
    · rfl
    · rename_i v _
      exact lastWrite _ _ v _

def winner (site : Nat) (target : Option Nat) : List Runtime.Call :=
  match target with
  | none => []
  | some v => [⟨site,fun _ _ => v⟩]

def runtimeStart (m : File) (cs : List Runtime.Cell) (h : List Runtime.Call) (w : W) :=
  init ⟨Runtime.loaded m cs h,fun _ => true⟩ w

/-- For any valid mixed layout and a previously untouched IFUNC slot,
all bytes agree with the ordinary runtime after a single winning call.
This includes COPY snapshots, TLS data, and previously bound slots. -/
theorem composed (m : File) {cs : List Runtime.Cell} (safe : Runtime.valid cs)
    (h : List Runtime.Call) (c : Config W) (w : W) (stub addr : Nat)
    (member : Runtime.Cell.mk c.site (.jump stub (some ⟨.invoke addr,0⟩)) ∈ cs)
    (fresh : Runtime.first c.site h = none) (es : List Event) :
    let s := runtimeStart m cs h w
    let endState := es.foldl (advance c) s
    let history := h ++ winner c.site (binding c.cache es)
    (accept c s es ↔ ∀ pre e post, es = pre ++ e::post → Allowed c w pre e) ∧
    endState.world = result c w es ∧
    endState.slot.mem = Runtime.loaded m cs history ∧
    ∀ cell ∈ cs, read endState.slot.mem cell.site cell.size =
      Runtime.content (Runtime.relocated m cs) history cell := by
  have observed := trace_sound c ⟨Runtime.loaded m cs h,fun _ => true⟩ rfl w es
  have image : (es.foldl (advance c) (runtimeStart m cs h w)).slot.mem =
      Runtime.loaded m cs (h ++ winner c.site (binding c.cache es)) := by
    rw [collapse]
    cases binding c.cache es with
    | none => simp [writeBack,runtimeStart,init,winner]
    | some v =>
      exact (Runtime.bind safe m h ⟨c.site,fun _ _ => v⟩ stub ⟨.invoke addr,0⟩ member fresh).symm
  refine ⟨observed.1,observed.2.shared,image,?_⟩
  intro cell hc
  rw [image]
  exact Runtime.effect safe _ _ _ hc


/-- A cached target comes from a real earlier resolution by the publishing
caller, including when its answer depends on prior resolver effects. -/
theorem origin {c : Config W} {slot : Lazy.State} {w : W} {es : List Event} {v : Nat}
    (pending : slot.pending c.site) (ok : accept c (init slot w) es)
    (cached : binding c.cache es = some v) :
    ∃ pre t target mid post, es = pre ++ ⟨t,.resolve target⟩ :: (mid ++ ⟨t,.publish target⟩ :: post) ∧
      target = (c.resolve t (result c w pre)).2 ∧ v = target % 2^64 := by
  have valid := (trace_sound c slot pending w es).1.mp ok
  unfold binding at cached
  split at cached
  · have mem : ∀ xs : List Nat, xs.head? = some v → v ∈ xs := by
      intro xs
      cases xs <;> simp
      intro h
      exact .inl h.symm
    have picked := mem _ cached
    obtain ⟨⟨t,a⟩,hm,ha⟩ := List.mem_filterMap.mp picked
    cases a <;> try contradiction
    rename_i target
    obtain ⟨before,post,hp⟩ := List.append_of_mem (List.mem_reverse.mp hm)
    have prev : phaseAt before t = .resolved target := valid _ _ _ hp
    unfold phaseAt at prev
    cases h : before.reverse.find? (fun e => e.caller == t) with
    | none => simp [h] at prev
    | some e =>
      obtain ⟨u,b⟩ := e
      have same := List.find?_some h
      simp only [beq_iff_eq] at same
      subst u
      cases b <;> simp [h] at prev
      subst target
      obtain ⟨pre,mid,hm⟩ := List.append_of_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some h))
      rw [hm,List.append_assoc,List.cons_append] at hp
      exact ⟨_,_,_,_,_,hp,(valid _ _ _ hp).2,(Option.some.inj ha).symm⟩
  · contradiction

/-- For a fixed direct definition, racing lookups cannot disagree. The
entire mixed image stays put if binding is disabled or still in flight. -/
theorem direct_composed (m : File) {cs : List Runtime.Cell} (safe : Runtime.valid cs)
    (h : List Runtime.Call) (site stub address : Nat) (cache : Bool)
    (member : Runtime.Cell.mk site (.jump stub (some ⟨.direct address,0⟩)) ∈ cs)
    (fresh : Runtime.first site h = none) (es : List Event)
    (ok : accept ⟨site,cache,fun _ w => (w,address)⟩ (runtimeStart m cs h ()) es) :
    let c : Config Unit := ⟨site,cache,fun _ w => (w,address)⟩
    let endState := es.foldl (advance c) (runtimeStart m cs h ())
    endState.slot.mem = Runtime.loaded m cs (h ++ winner site (binding cache es)) ∧
    ∀ v, binding cache es = some v → v = address % 2^64 := by
  have same : ∀ v, binding cache es = some v → v = address % 2^64 := by
    intro v hv
    obtain ⟨_,_,_,_,_,_,answer,eq⟩ := origin rfl ok hv
    rw [eq,answer]
  refine ⟨?_,same⟩
  rw [collapse]
  change writeBack (Runtime.loaded m cs h) site (binding cache es) = _
  cases hb : binding cache es with
  | none => simp [writeBack,winner]
  | some v =>
    rw [same v hb]
    have step := (Runtime.bind safe m h ⟨site,fun _ _ => address % 2^64⟩ stub
      ⟨.direct address,0⟩ member fresh).symm
    simpa [winner,writeBack,Ifunc.Plan.value,Runtime.word] using step

end Relr.Dynamic.Concurrent
