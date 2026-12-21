import LinkResolve
import DynScriptPlan

/-! Script file guards for allocated COMMON names. The largest tentative
definition owns the storage. A tie retains the earlier declaration, even
when a later one raises the merged alignment. -/
namespace LinkScriptCommon
open LinkResolve

structure Declaration where
  slot : Nat
  size : Nat
  deriving Repr, DecidableEq

def candidates (i : Input) (key : Nat) : List Declaration :=
  (select i).flatMap fun o =>
    o.defs.filterMap fun d => do
      guard (d.key == key && d.common.isSome)
      return ⟨← o.fileSlot,d.size⟩

def owner : List Declaration → Option Declaration
  | [] => none
  | d::ds =>
    match owner ds with
    | none => some d
    | some e => some (if d.size < e.size then e else d)

def owners (i : Input) :=
  (allocations (unmasked i)).filterMap fun c =>
    (owner (candidates i c.key)).map (fun d => (c.key,d.slot))

theorem largest {ds : List Declaration} {d : Declaration} (ok : owner ds = some d) :
    ∃ before after, ds = before ++ d::after ∧
      (∀ x ∈ before, x.size < d.size) ∧ ∀ x ∈ after, x.size ≤ d.size := by
  induction ds generalizing d with
  | nil => contradiction
  | cons e es ih =>
    cases hit : owner es with
    | none =>
      have emp : es = [] := by
        cases es with
        | nil => rfl
        | cons =>
          rw [owner] at hit
          split at hit <;> contradiction
      simp [owner,hit] at ok
      cases ok
      exact ⟨[],[],by simp [emp]⟩
    | some f =>
      have rest : ∃ before after, es = before ++ f::after ∧
          (∀ x ∈ before, x.size < f.size) ∧ ∀ x ∈ after, x.size ≤ f.size := by
        exact ih hit
      obtain ⟨pre,post,rfl,lo,hi⟩ := rest
      by_cases less : e.size < f.size
      · simp [owner,hit,less] at ok
        cases ok
        exact ⟨e::pre,post,rfl,List.forall_mem_cons.mpr ⟨less,lo⟩,hi⟩
      · simp [owner,hit,less] at ok
        cases ok
        refine ⟨[],_,rfl,by simp,?_⟩
        intro x mem
        apply Nat.le_trans _ (Nat.le_of_not_lt less)
        rcases List.mem_append.mp mem with m|m
        · exact Nat.le_of_lt (lo x m)
        rcases List.mem_cons.mp m with rfl|m
        · exact Nat.le_refl _
        · exact hi x m

theorem from_file {i : Input} {k slot : Nat} (hit : (owners i).lookup k = some slot) :
    ∃ o ∈ select i, o.fileSlot = some slot ∧
      ∃ d ∈ o.defs, d.common.isSome ∧ d.key = k ∧
        ∀ c ∈ candidates i k, c.size ≤ d.size := by
  obtain ⟨_,_,list,_⟩ := List.lookup_eq_some_iff.mp hit
  have used : (k,slot) ∈ owners i := by rw [list]; simp
  obtain ⟨c,_,mapped⟩ := List.mem_filterMap.mp used
  obtain ⟨d,ho,eq⟩ := Option.map_eq_some_iff.mp mapped
  cases eq
  obtain ⟨pre,post,rows,lo,hi⟩ := largest ho
  have mem : d ∈ candidates i c.key := by rw [rows]; simp
  obtain ⟨o,selected,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨defn,decl,ok⟩ := List.mem_filterMap.mp h
  cases source : o.fileSlot with
  | none => simp [source] at ok
  | some n =>
    simp only [source,Option.pure_def] at ok
    obtain ⟨_,test,ok⟩ := Relr.Dynamic.Script.bind_ok.mp ok
    have facts := Relr.Dynamic.Script.guard_ok test
    simp only [Bool.and_eq_true,beq_iff_eq] at facts
    obtain ⟨hk,hc⟩ := facts
    cases ok
    refine ⟨o,selected,source,defn,decl,hc,hk,?_⟩
    rw [rows]
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact Nat.le_of_lt (lo x m)
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.le_refl _
    · exact hi x m

end LinkScriptCommon
