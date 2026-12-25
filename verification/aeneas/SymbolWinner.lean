import SymbolWalk
import LinkResolveVisit

/-! A walk over the symbols of one name ends with the definition that the
reference linker picks. The two sides list the same definitions: Bald in the
order of its walk, the reference in the order of loading. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open bald_resolve_types (Definition)
open LinkResolve (Defn unmasked ordinaryDefs requests)
open LinkReference.Selector (rows summary)
variable {σ : Type} [Foreign σ]

/-- The definitions of the name with this key in both linkers. `row` is what
the reference reads for a symbol, and `turn` numbers the symbols in the order
of loading. -/
structure Lists (turn : Visit σ → Nat) (row : Visit σ → Defn) (os : List (Visit σ))
    (ds : List Defn) (k : Nat) : Prop where
  defs : ∃ loaded : List (Visit σ), loaded.Perm (os.filter fun o => o.weak || o.strong) ∧
    loaded.Pairwise (fun a b => turn a < turn b) ∧ rows (ordinaryDefs ds) k = loaded.map row
  sizes : ((requests ds k).map Defn.size).Perm ((os.filter (·.tentative)).map (·.sym.st_size.val))
  alignments : ((requests ds k).map Defn.value).Perm ((os.filter (·.tentative)).map (·.sym.st_value.val))
  binding : ∀ o ∈ os, (row o).weak = (o.sym.st_info.val / 16 == 2)

/-- Bald's choice for a name and the definition that the reference picks. -/
inductive Agree (row : Visit σ → Defn) (os : List (Visit σ)) (ds : List Defn) (k : Nat) : Choice → Option Defn → Prop
  | none : Agree row os ds k start none
  | weak {o} : o ∈ os → o.weak = true → Agree row os ds k ⟨1,.Section o.source⟩ (some (row o))
  /-- The reference gives this name the same storage. -/
  | common {size align} : (summary ds k).pending → (summary ds k).size = size.val → (summary ds k).alignment = align.val →
      Agree row os ds k ⟨2,.Common size align⟩ (some (LinkResolve.Common.defn ⟨k,[],size.val,align.val,false⟩))
  | strong {o} : o ∈ os → o.strong = true → Agree row os ds k ⟨3,.Section o.source⟩ (some (row o))

private theorem largest_perm {xs ys : List Nat} (h : xs.Perm ys) : largest xs = largest ys := by
  unfold largest
  exact h.foldl_eq (rcomm := ⟨fun a b c => by simp [Nat.max_assoc,Nat.max_comm b c]⟩) 0

private theorem kinds (o : Visit σ) : (o.weak = true → o.sym.st_info.val / 16 = 2) ∧
    (o.strong = true → o.sym.st_info.val / 16 ≠ 2) := by
  simp [Visit.weak,Visit.strong]

/-- Two definitions of a name collide in Bald exactly if the reference has
two strong ones. Otherwise both linkers pick the same definition, and also
with --allow-multiple-definition. -/
theorem winner_exact (files : Slice (bald_input_types.ObjectFile (σ := σ))) (turn : Visit σ → Nat)
    (row : Visit σ → Defn) {os : List (Visit σ)} {c : Choice} {many clash : Bool} (walk : Steps files many os c clash)
    (own : ∀ o ∈ os, files.val[(show Std.U32 from o.source.file).val]? = some o.file)
    (order : ∀ before o after, os = before ++ o :: after → ∀ p ∈ before, Rivals many p o →
      bald_input_origin.Origin.loaded_before o.file.origin p.file.origin = ok (decide (turn o < turn p)))
    (powers : ∀ o ∈ os, o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k)
    (i : LinkResolve.Input) (k : Nat) (lists : Lists turn row os (unmasked i) k) :
    (clash = true ↔ 2 ≤ (LinkResolve.strong (rows (ordinaryDefs (unmasked i)) k)).length) ∧
      (clash = false ∨ many = true → Agree row os (unmasked i) k c (LinkPlan.oracle i k)) := by
  obtain ⟨settled,report⟩ := settled files turn walk own order powers
  obtain ⟨⟨loaded,perm,sorted,same⟩,sizes,alignments,binding⟩ := lists
  have inside {o : Visit σ} (m : o ∈ loaded) : o ∈ os ∧ (o.weak = true ∨ o.strong = true) := by
    simpa using perm.mem_iff.mp m
  have weak_ {o : Visit σ} (m : o ∈ loaded) : (row o).weak = !o.strong := by
    obtain ⟨here,kind⟩ := inside m
    rw [binding o here]
    have := kinds o
    rcases kind with w | s
    · have e := this.1 w
      have : o.strong = false := by simp [Visit.strong,e]
      simp [this,e]
    · simp [s,this.2 s]
  have hard : LinkResolve.strong (rows (ordinaryDefs (unmasked i)) k) = (loaded.filter (·.strong)).map row := by
    rw [same,LinkResolve.strong,List.filter_map]
    congr 1
    exact List.filter_congr fun o m => by simp [weak_ m]
  have both : (loaded.filter (·.strong)).Perm (os.filter (·.strong)) := by
    refine (perm.filter _).trans (.of_eq ?_)
    rw [List.filter_filter]
    exact List.filter_congr fun o _ => by cases o.strong <;> simp
  have count : (LinkResolve.strong (rows (ordinaryDefs (unmasked i)) k)).length = (os.filter (·.strong)).length := by
    rw [hard,List.length_map,both.length_eq]
  refine ⟨by rw [count]; exact report,fun quiet => ?_⟩
  have outcome := LinkResolve.Visit.winner i k
  cases eq : os.filter (·.strong) with
  | cons s rest =>
    simp only [Settled,eq] at settled
    have picked : (if many then first turn rest s else s) = first turn rest s := by
      cases many with
      | true => rfl
      | false =>
        have : ¬2 ≤ (os.filter (·.strong)).length := fun h => by simp [report.mpr h] at quiet
        rw [eq] at this
        simp only [List.length_cons] at this
        rw [List.eq_nil_of_length_eq_zero (l := rest) (by omega)]
        rfl
    rw [picked] at settled
    obtain ⟨mem,low⟩ := LinkResolve.Visit.least_first turn rest s
    change first turn rest s ∈ _ at mem
    change ∀ y ∈ _,turn (first turn rest s) ≤ _ at low
    generalize first turn rest s = o at settled mem low
    rw [← eq] at mem low
    cases ordered : loaded.filter (·.strong) with
    | nil => rw [ordered] at both; exact absurd both.symm.eq_nil (by simp [eq])
    | cons x xs =>
      have found := outcome.strong (row x) (by rw [hard,ordered]; rfl)
      have rising := sorted.filter (·.strong)
      rw [ordered] at rising both
      have here := both.mem_iff.mp (List.mem_cons_self (a := x))
      have : o = x := by
        rcases List.mem_cons.mp (both.mem_iff.mpr mem) with e | later
        · exact e
        · have := (List.pairwise_cons.mp rising).1 o later
          have := low x here
          omega
      subst this
      rw [settled,found]
      obtain ⟨a,b⟩ := List.mem_filter.mp here
      exact .strong a b
  | nil =>
    simp only [Settled,eq] at settled
    have soft {o : Visit σ} (m : o ∈ loaded) : o.strong = false := by
      cases s : o.strong with
      | false => rfl
      | true =>
        have : o ∈ os.filter (·.strong) := List.mem_filter.mpr ⟨(inside m).1,s⟩
        simp [eq] at this
    have weak : ∀ d ∈ rows (ordinaryDefs (unmasked i)) k, d.weak = true := by
      intro d m
      rw [same] at m
      obtain ⟨o,mo,rfl⟩ := List.mem_map.mp m
      simp [weak_ mo,soft mo]
    have some_ : requests (unmasked i) k ≠ [] ↔ os.filter (·.tentative) ≠ [] := by
      have := sizes.length_eq
      simp only [List.length_map] at this
      rw [← List.length_pos_iff,← List.length_pos_iff,this]
    split at settled
    · next pending =>
      obtain ⟨size,align,rfl,hs,ha⟩ := settled
      rw [outcome.tentative weak (some_.mpr pending)]
      have hs : (summary (unmasked i) k).size = size.val := by rw [hs,← largest_perm sizes]; rfl
      have ha : (summary (unmasked i) k).alignment = align.val := by rw [ha,← largest_perm alignments]; rfl
      have open_ : (summary (unmasked i) k).pending := by
        refine LinkReference.Selector.pending_iff.mpr ⟨some_.mpr pending,?_⟩
        rintro ⟨d,md,plain_,own_,key_⟩
        have := weak d (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨md,by simp [plain_]⟩,by simp [key_]⟩)
        simp_all
      rw [LinkReference.Selector.Summary.storage,hs,ha]
      exact .common open_ hs ha
    · next none_ =>
      rw [outcome.weak weak (Classical.not_not.mp (mt some_.mp none_)),same]
      have all : loaded.Perm (os.filter (·.weak)) := by
        refine perm.trans (.of_eq (List.filter_congr fun o m => ?_))
        have : o.strong = false := by
          have := List.filter_eq_nil_iff.mp eq o m
          simpa using this
        simp [this]
      cases head : os.filter (·.weak) with
      | nil =>
        simp only [head] at settled
        have : loaded = [] := (head ▸ all).eq_nil
        rw [settled,this]
        exact .none
      | cons w ws =>
        simp only [head] at settled
        cases loaded with
        | nil => exact absurd all.symm.eq_nil (by simp [head])
        | cons x xs =>
          obtain ⟨mem,low⟩ := LinkResolve.Visit.least_first turn ws w
          change c = ⟨1,.Section (ws.foldl (LinkResolve.Visit.least turn) w).source⟩ at settled
          generalize ws.foldl (LinkResolve.Visit.least turn) w = o at settled mem low
          rw [← head] at mem low
          have here : x ∈ os.filter (·.weak) := all.mem_iff.mp List.mem_cons_self
          have : o = x := by
            rcases List.mem_cons.mp (all.mem_iff.mpr mem) with e | later
            · exact e
            · have := (List.pairwise_cons.mp sorted).1 o later
              have := low x here
              omega
          subst this
          rw [settled]
          obtain ⟨a,b⟩ := List.mem_filter.mp here
          exact .weak a b

#print axioms winner_exact
end bald_resolve_walk
