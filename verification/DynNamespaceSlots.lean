import DynNamespaceBinding

/-! Which lookup matters after an arbitrary sequence of scope changes?
Only the first successful installing demand can change a deferred word.
Different words can therefore have different winning scopes. -/
namespace Relr.Dynamic.Namespace
open Elf Store

def resolves (p : Lazy.Policy) (a : Nat) (u : Call) :=
  u.site == a && (u.lookup p).isSome

def installed (p : Lazy.Policy) (bindNot : Bool) (o : Dso) (scope : List Symbol)
    (us : List Call) (a : Nat) : Option (List Symbol) :=
  if Lazy.eager p o.dir.ts then some scope
  else if bindNot then none
  else (us.find? (resolves p a)).map Call.scope

def Holds (p : Lazy.Policy) (o : Dso) (a : Nat) (s : Symbol) (b : Binding) :
    Option (List Symbol) → Prop
  | none => b.slots.pending a ∧ peek 8 b.slots.mem a = (o.src.bias+peek 8 o.mem a)%2^64
  | some scope => b.slots.pending a = false ∧
      ∃ v, ResolvedWith p.dynamicWeak scope s v ∧ peek 8 b.slots.mem a = v%2^64

variable {p : Lazy.Policy} {bindNot : Bool} {o : Dso} {scope : List Symbol}
    {us : List Call} {b : Binding} {u : Call} {s : Symbol} {a v n : Nat}

theorem installed_step :
    installed p bindNot o scope (us ++ [u]) a =
      (installed p bindNot o scope us a).or
        (if !bindNot && resolves p a u then some u.scope else none) := by
  unfold installed
  cases Lazy.eager p o.dir.ts <;> cases bindNot <;>
    simp [List.find?_append,List.find?_singleton]
  cases us.find? (resolves p a) <;> simp [Option.or]

theorem apart (ready : Lazy.ready p scope o) (hu : u.row ∈ o.rs)
    {r : Request} (hr : r ∈ o.rs) :
    r = u.row ∨ u.site+8 ≤ r.site ∨ r.site+8 ≤ u.site := by
  simp only [Lazy.ready,Lazy.apart,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ready
  exact ready.1 _ hu _ hr

theorem away (sep : u.site+8 ≤ a ∨ a+8 ≤ u.site) :
    (dispatch p bindNot b u).2.slots.pending a = b.slots.pending a ∧
    peek 8 (dispatch p bindNot b u).2.slots.mem a = peek 8 b.slots.mem a := by
  have diff : a ≠ u.site := by omega
  unfold dispatch
  split
  · split
    · exact ⟨rfl,rfl⟩
    · cases bindNot
      · refine ⟨by simp [Call.install,Lazy.patch,diff],congrArg Relr.value ?_⟩
        apply read_disjoint
        simpa only [word_size] using sep
      · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem Trace.slot (h : Trace p bindNot o scope us b) (hr : ⟨a,.jump s⟩ ∈ o.rs) :
    Holds p o a s b (installed p bindNot o scope us a) := by
  induction h with
  | start ok =>
    have row := (Lazy.initial ok).rows _ hr
    cases now : Lazy.eager p o.dir.ts
    · simp [installed,now,Holds,launch,Lazy.start]
      simpa [Lazy.start,Lazy.startup,now,Value] using row
    · rw [installed,ite_eq_left now]
      exact ⟨by simp [launch,Lazy.start,now],by simpa [Lazy.start,Lazy.startup,now,Value,launch] using row⟩
  | @step us b prev u hu ih =>
    rw [installed_step]
    rcases apart prev.ready hu hr with eq | sep
    · simp [Call.row] at eq
      obtain ⟨rfl,rfl⟩ := eq
      cases was : installed p bindNot o scope us u.site with
      | some syms =>
        rw [was] at ih
        rw [hit ih.1]
        exact ih
      | none =>
        rw [was] at ih
        have pending := ih.1
        cases val : u.lookup p with
        | none =>
          rw [(missing (bindNot := bindNot) pending val).1]
          simpa [resolves,val] using ih
        | some v =>
          have facts := miss (bindNot := bindNot) pending val
          cases bindNot
          · simp only [resolves,val,beq_self_eq_true,Option.isSome_some,Bool.and_true,
              Bool.not_false,ite_true,Option.or]
            have written := facts.2.2.2 rfl
            exact ⟨written.1,v,facts.2.1,written.2⟩
          · have kept := facts.2.2.1 rfl
            simpa [Holds,kept] using ih
    · have diff : u.site ≠ a := by simp only at sep; omega
      have gap := away (p := p) (bindNot := bindNot) (b := b) sep
      simp only [resolves,beq_eq_false_iff_ne.mpr diff,Bool.false_and,Bool.and_false,
        Bool.false_eq_true,ite_false,Option.or_none]
      cases was : installed p bindNot o scope us a <;> rw [was] at ih <;>
        simpa only [Holds,gap.1,gap.2] using ih


theorem Trace.range (h : Trace p bindNot o scope us b) (safe : Lazy.Preserved p o a n) :
    read b.slots.mem a n = read (launch p scope o).slots.mem a n := by
  rcases safe with now | rfl | gap
  · rw [h.eager now]
  · rfl
  induction h with
  | start => rfl
  | step _ u hr ih =>
    have hu := gap (u.site,u.sym) (List.mem_filterMap.mpr ⟨u.row,hr,rfl⟩)
    rw [← ih]
    unfold dispatch
    split
    · split
      · rfl
      · cases bindNot
        · apply read_disjoint
          simpa only [word_size] using hu
        · rfl
    · rfl

theorem Trace.ordinary (h : Trace p bindNot o scope us b)
    {r : Request} (hr : r ∈ o.rs) (plain : ∀ s, r.expr ≠ .jump s) :
    Value scope o.src.bias r.expr (peek 8 b.slots.mem r.site) p.dynamicWeak := by
  have gap : Lazy.Preserved p o r.site 8 := by
    refine .inr (.inr ?_)
    intro x hx
    obtain ⟨⟨a,e⟩,mem,eq⟩ := List.mem_filterMap.mp hx
    cases e <;> try contradiction
    rename_i t
    cases eq
    rcases apart (u := ⟨[],a,t⟩) h.ready mem hr with same|away
    · exact False.elim (plain t (congrArg Request.expr same))
    · exact away
  unfold peek
  rw [h.range gap]
  have atLoad := (Lazy.initial h.ready).rows _ hr
  have same : ∀ d m, Lazy.startup d m r = r := by
    intro d m
    simp only [Lazy.startup]
  rw [same] at atLoad
  exact atLoad

theorem Trace.outside (h : Trace p bindNot o scope us b)
    (safe : ∀ r ∈ o.rs, a < r.site ∨ r.site+8 ≤ a) : b.slots.mem a = o.mem a := by
  have gap : Lazy.Preserved p o a 1 := by
    refine .inr (.inr ?_)
    intro x hx
    obtain ⟨⟨k,e⟩,mem,eq⟩ := List.mem_filterMap.mp hx
    have d := safe _ mem
    cases e <;> try contradiction
    cases eq
    exact d.symm
  have bytes := h.range gap
  exact (List.cons.inj bytes).1.trans ((Lazy.initial h.ready).outside a safe)

theorem Trace.initialPin (h : Trace p bindNot o scope us b)
    {key : NameBytes} (pin : key ∈ initialPins p scope o) : key ∈ b.pins := by
  induction h with
  | start => exact pin
  | step _ _ _ ih => exact pins.mpr (.inl ih)

theorem Trace.boundPin (h : Trace p bindNot o scope us b)
    (hr : ⟨a,.jump s⟩ ∈ o.rs) {xs : List Symbol} {key : NameBytes}
    (cached : installed p bindNot o scope us a = some xs)
    (won : provider p xs s = some key) : key ∈ b.pins := by
  induction h with
  | start ok =>
    by_cases now : Lazy.eager p o.dir.ts
    · simp [installed,now] at cached
      subst xs
      refine startup.mpr ⟨_,List.mem_map_of_mem hr,s,?_,won⟩
      simp [Lazy.startup,now,Expr.ref]
    · simp [installed,now] at cached
  | @step us b prev u hu ih =>
    rw [installed_step] at cached
    apply pins.mpr
    cases was : installed p bindNot o scope us a with
    | some syms =>
      rw [was] at cached
      exact .inl (ih (was.trans cached))
    | none =>
      rw [was] at cached
      simp only [Option.or] at cached
      split at cached <;> try contradiction
      rename_i condition
      simp [resolves] at condition
      have pos := condition.2.1
      have pending := prev.slot hr
      rw [was] at pending
      cases cached
      rcases apart prev.ready hu hr with eq|sep
      · simp [Call.row] at eq
        rw [eq.1] at pending
        exact .inr ⟨pending.1,eq.2 ▸ won⟩
      · simp only at sep
        omega


theorem first {before after : List Call} (later : Lazy.eager p o.dir.ts = false)
    (no : ∀ x ∈ before, ¬ resolves p a x) (yes : resolves p a u) :
    installed p false o scope (before ++ u::after) a = some u.scope := by
  have hit : (before ++ u::after).find? (resolves p a) = some u :=
    List.find?_eq_some_iff_append.mpr ⟨yes,before,after,rfl,fun x hx => by simp [no x hx]⟩
  simp [installed,later,hit]

/-- On a hit it is the installation scope that explains the returned
address, even when today's search would give a different definition. -/
theorem Trace.returned (h : Trace p bindNot o scope us b) (req : u.row ∈ o.rs) :
    let selected := (installed p bindNot o scope us u.site).getD u.scope
    (dispatch p bindNot b u).1 = (resolveWith p.dynamicWeak selected u.sym).map (·%2^64) := by
  have info := h.slot req
  cases cached : installed p bindNot o scope us u.site with
  | none =>
    rw [cached] at info
    simp only [dispatch,info.1,ite_true,Option.getD_none]
    unfold Call.lookup
    cases resolveWith p.dynamicWeak u.scope u.sym <;> rfl
  | some syms =>
    rw [cached] at info
    obtain ⟨done,v,bound,eq⟩ := info
    rw [hit done]
    simp [eq,(resolveWith_iff _ _ _ _).mpr bound]

end Relr.Dynamic.Namespace
