import Std

/-! The global rows of canonicalize. Local targets are never in the global loop or
the pending stack. Lists of seeds are in the actual set iteration order. -/
namespace IfuncCanonical

abbrev Symbol := Nat × Nat
abbrev Place := Nat × Option Nat × Nat

structure Row where
  slot : Option Nat
  canonical : Bool
  flags : UInt8
  deriving DecidableEq

abbrev Table := Nat → Row

structure Inputs where
  defined : Nat → Option Symbol
  owner : Symbol → Option Nat
  hasIfunc : Nat → Bool
  isIfunc : Symbol → Bool
  lld : Bool
  seeds : List Nat

def owns (d : Inputs) (k : Nat) (o : Symbol) := d.owner o == some k

def full (d : Inputs) := !d.lld && d.seeds.any fun k =>
  (d.defined k).any fun o => !owns d k o

/-- Last insert wins in definition_slots. The lazy index is built before
the first global can change it. -/
def winner (d : Inputs) (o : Symbol) := d.seeds.reverse.find? fun k =>
  d.defined k == some o && (!d.lld || owns d k o)

def donor (d : Inputs) (k : Nat) : Option Nat :=
  match d.defined k with
  | none => none
  | some o =>
    if d.hasIfunc o.1 && (full d || (!owns d k o && d.isIfunc o)) then winner d o else none

def clear (r : Row) : Row := { r with flags := r.flags &&& 239 }

def publish (r : Row) (slot : Option Nat) : Row :=
  { clear r with canonical := true, slot }

def direct (d : Inputs) (t : Table) : Table := fun k =>
  match donor d k with
  | some j => publish (t k) (t j).slot
  | none => if k ∈ d.seeds ∧ (d.defined k).isSome then clear (t k) else t k

theorem donor_origin {d : Inputs} {k j} (h : donor d k = some j) :
    j ∈ d.seeds ∧ ∃ o, d.defined k = some o ∧ d.defined j = some o ∧
      (d.lld = true → d.owner o = some j) := by
  unfold donor at h
  cases e : d.defined k with
  | none => simp [e] at h
  | some o =>
    simp only [e] at h
    split at h
    · change winner d o = some j at h
      unfold winner at h
      have p := List.find?_some h
      simp at p
      exact ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h), o, rfl, p.1,
        fun l => by simpa [l, owns] using p.2⟩
    · contradiction

/-- The owner of a slot resolves to the same body. The key vector stays
fixed, including any slots made redundant by overwriting a global. -/
structure Valid (place : Nat → Option Place) (keys : List (Option Place)) (t : Table) : Prop where
  right : ∀ k i, (t k).slot = some i → keys[i]? = some (place k)
  present : ∀ k, (t k).canonical → (t k).slot.isSome

variable {place : Nat → Option Place} {keys : List (Option Place)} {t : Table}

theorem definitions (d : Inputs) (h : Valid place keys t)
    (seed : ∀ j, j ∈ d.seeds ↔ (t j).canonical = true)
    (body : ∀ a b o, d.defined a = some o → d.defined b = some o → place a = place b) :
    Valid place keys (direct d t) ∧
    ∀ k, ((direct d t k).canonical ↔ (t k).canonical ∨ (donor d k).isSome) ∧
      ((t k).slot.isSome → (direct d t k).slot.isSome) := by
  have aux (k : Nat) :
      (∀ i, (direct d t k).slot = some i → keys[i]? = some (place k)) ∧
      ((direct d t k).canonical → (direct d t k).slot.isSome) ∧
      ((direct d t k).canonical ↔ (t k).canonical ∨ (donor d k).isSome) ∧
      ((t k).slot.isSome → (direct d t k).slot.isSome) := by
    unfold direct
    cases x : donor d k with
    | none =>
      simp only
      split <;> exact ⟨h.right k, h.present k, by simp [clear], id⟩
    | some j =>
      obtain ⟨m,o,a,b,_⟩ := donor_origin x
      have p := h.present j ((seed j).mp m)
      exact ⟨fun i e => by rw [body k j o a b]; exact h.right j i e,
        fun _ => p, by simp [publish], fun _ => p⟩
  exact ⟨⟨fun k => (aux k).1, fun k => (aux k).2.1⟩, fun k => (aux k).2.2⟩

/-- Script IFUNCs use alias before RelativeTo. -/
structure Script where
  name : Nat
  ifunc : Bool
  alias : Option Nat
  relative : Option Nat

def children (scripts : List Script) (base : Nat) :=
  (scripts.filter fun s => s.ifunc && s.alias.or s.relative == some base).map Script.name

abbrev Edges := Nat → List Nat

/-- A duplicate child is pushed once. Already canonical names retain their
own slot even when the parent's slot differs. -/
def fresh (edges : Edges) (t : Table) (b : Nat) :=
  ((edges b).filter fun j => !(t j).canonical).eraseDups

def spread (edges : Edges) (t : Table) (b : Nat) : Table := fun j =>
  if j ∈ fresh edges t b then publish (t j) (t b).slot else t j

/-- Head is the top of the stack. Popping a base a second time would
find no fresh children, so removing its adjacency list is immaterial. -/
def walk (edges : Edges) : Nat → List Nat → Table → Option Table
  | _, [], t => some t
  | 0, _ :: _, _ => none
  | fuel+1, b :: rest, t =>
    walk edges fuel ((fresh edges t b).reverse ++ rest) (spread edges t b)

inductive Reach (edges : Edges) (start : Table) : Nat → Prop
  | seed {k} : (start k).canonical → Reach edges start k
  | edge {b j} : Reach edges start b → j ∈ edges b → Reach edges start j

theorem marked (edges : Edges) (t : Table) (b j : Nat) :
    (spread edges t b j).canonical ↔ (t j).canonical ∨ j ∈ edges b := by
  unfold spread
  simp [fresh, publish]
  grind

structure Frontier (edges : Edges) (start t : Table) (todo : List Nat) : Prop where
  ready : ∀ k ∈ todo, (t k).canonical
  sound : ∀ k, (t k).canonical → Reach edges start k
  keeps : ∀ k, (start k).canonical → t k = start k
  pending : ∀ b, (t b).canonical → ∀ j ∈ edges b, b ∈ todo ∨ (t j).canonical
  frame : ∀ k, t k = start k ∨ ((t k).canonical ∧ (t k).flags = (clear (start k)).flags)

variable {edges : Edges} {start : Table}

theorem advance {b rest} (f : Frontier edges start t (b :: rest)) :
    Frontier edges start (spread edges t b) ((fresh edges t b).reverse ++ rest) := by
  have hb := f.ready b List.mem_cons_self
  have old (k) (h : (t k).canonical) : spread edges t b k = t k := by
    simp [spread, fresh, h]
  constructor
  · intro k m
    rw [marked]
    simp [fresh] at m
    exact m.elim (fun x => .inr x.1) fun x => .inl (f.ready k (List.mem_cons_of_mem _ x))
  · intro k h
    exact ((marked _ _ _ _).mp h).elim (f.sound k) (.edge (f.sound b hb))
  · intro k h
    have eq := f.keeps k h
    exact (old k (by rwa [eq])).trans eq
  · intro k h j m
    rw [marked] at h ⊢
    have := f.pending k
    simp [fresh]
    grind
  · intro k
    unfold spread
    split
    · rename_i m
      simp [fresh] at m
      have eq := (f.frame k).resolve_right fun x => by simp [m.2] at x
      exact .inr ⟨rfl, by simp [publish, eq]⟩
    · exact f.frame k

theorem scripts {todo fuel u} (f : Frontier edges start t todo)
    (v : Valid place keys t)
    (same : ∀ b j, j ∈ edges b → place j = place b)
    (run : walk edges fuel todo t = some u) :
    Valid place keys u ∧ ∀ k, ((u k).canonical ↔ Reach edges start k) ∧
      ((start k).canonical → u k = start k) ∧
      (u k = start k ∨ ((u k).canonical ∧ (u k).flags = (clear (start k)).flags)) := by
  induction fuel generalizing t todo
  all_goals
    cases todo with
    | nil =>
      simp [walk] at run
      subst u
      refine ⟨v, fun k => ⟨⟨f.sound k, ?_⟩, f.keeps k, f.frame k⟩⟩
      intro reach
      induction reach with
      | seed h => rwa [f.keeps _ h]
      | edge _ m ih => exact (f.pending _ ih _ m).resolve_left (by simp)
    | cons b rest =>
      try contradiction
      all_goals rename_i fuel ih
      all_goals refine ih (advance f) ?_ run
      all_goals
        have hb := f.ready b List.mem_cons_self
        constructor
        · intro k i eq
          unfold spread at eq
          split at eq
          · rename_i m
            simp [fresh] at m
            rw [same b k m.1]
            exact v.right b i eq
          · exact v.right k i eq
        · intro k
          unfold spread
          split
          · exact fun _ => v.present b hb
          · exact v.present k

theorem initial {todo : List Nat} (all : ∀ k, k ∈ todo ↔ (t k).canonical) :
    Frontier edges t t todo :=
  ⟨fun k => (all k).mp, fun _ => Reach.seed, fun _ _ => rfl,
   fun b h _ _ => .inl ((all b).mpr h), fun _ => .inl rfl⟩

theorem coverage (d : Inputs) (v : Valid place keys t)
    (seed : ∀ j, j ∈ d.seeds ↔ (t j).canonical)
    (body : ∀ a b o, d.defined a = some o → d.defined b = some o → place a = place b)
    (same : ∀ b j, j ∈ edges b → place j = place b)
    {todo fuel u} (all : ∀ k, k ∈ todo ↔ (direct d t k).canonical)
    (run : walk edges fuel todo (direct d t) = some u) :
    Valid place keys u ∧ ∀ k, ((u k).canonical ↔ Reach edges (direct d t) k) ∧
      ((u k).slot.isSome ↔ (t k).slot.isSome ∨ (u k).canonical) ∧
      ((direct d t k).canonical → u k = direct d t k) := by
  obtain ⟨h,info⟩ := definitions d v seed body
  obtain ⟨good,post⟩ := scripts (initial all) h same run
  refine ⟨good, fun k => ⟨(post k).1, ?_, (post k).2.1⟩⟩
  rcases (post k).2.2 with eq | ⟨yes,_⟩
  · rw [eq]
    refine ⟨fun m => ?_, fun x => x.elim (info k).2 (h.present k)⟩
    unfold direct at m ⊢
    cases x : donor d k <;> simp only [x] at m <;> simp only
    · split at m <;> exact .inl m
    · exact .inr rfl
  · simp [yes, good.present k yes]

#print axioms coverage
end IfuncCanonical

namespace IfuncCanonical

def left (nodes : List Nat) (t : Table) := nodes.filter fun k => !(t k).canonical

theorem returns (edges : Edges) (nodes : List Nat) (finite : ∀ b, edges b ⊆ nodes)
    (todo : List Nat) (t : Table) : ∃ fuel u, walk edges fuel todo t = some u := by
  suffices ∀ n, (left nodes t).length ≤ n → ∃ fuel u, walk edges fuel todo t = some u from
    this _ (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn generalizing todo t with
  | ind n ih =>
    induction todo with
    | nil => exact fun _ => ⟨0,t,rfl⟩
    | cons b rest more =>
      intro bound
      by_cases e : fresh edges t b = []
      · have eq : spread edges t b = t := by funext k; simp [spread,e]
        obtain ⟨m,u,h⟩ := more bound
        exact ⟨m+1,u,by simp [walk,e,eq,h]⟩
      obtain ⟨k,m⟩ := List.exists_mem_of_ne_nil _ e
      simp [fresh] at m
      have sub : (left nodes (spread edges t b)).Sublist (left nodes t) := by
        have eq : left nodes (spread edges t b) =
            (left nodes t).filter (fun j => !(spread edges t b j).canonical) := by
          unfold left
          rw [List.filter_filter]
          apply List.filter_congr
          intro j _
          have := marked edges t b j
          grind
        rw [eq]
        exact List.filter_sublist
      have lt : (left nodes (spread edges t b)).length < n := by
        apply Nat.lt_of_not_ge
        intro big
        have eq := sub.eq_of_length_le (Nat.le_trans bound big)
        have mem : k ∈ left nodes t := List.mem_filter.mpr ⟨finite b m.1, by simp [m.2]⟩
        rw [← eq] at mem
        have yes := (marked edges t b k).mpr (.inr m.1)
        simp [left,yes] at mem
      obtain ⟨r,u,h⟩ := ih _ lt ((fresh edges t b).reverse ++ rest) _ (Nat.le_refl _)
      exact ⟨r+1,u,h⟩

theorem script_returns (ss : List Script) (todo : List Nat) (t : Table) :
    ∃ fuel u, walk (children ss) fuel todo t = some u := by
  apply returns _ (ss.map Script.name)
  intro b j m
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp m
  exact List.mem_map.mpr ⟨s,(List.mem_filter.mp h).1,rfl⟩

#print axioms script_returns
end IfuncCanonical

namespace IfuncCanonical

/-- Characterize *which* globals acquire a definition slot without choosing
an order for the hash set when several definitions qualify. -/
theorem eligible (d : Inputs) (k : Nat) :
    (donor d k).isSome ↔ ∃ o, d.defined k = some o ∧ d.hasIfunc o.1 ∧
      (full d ∨ (d.owner o ≠ some k ∧ d.isIfunc o)) ∧
      ∃ j ∈ d.seeds, d.defined j = some o ∧ (d.lld → d.owner o = some j) := by
  have index (o : Symbol) : (winner d o).isSome ↔
      ∃ j ∈ d.seeds, d.defined j = some o ∧ (d.lld → d.owner o = some j) := by
    classical
    rw [← Decidable.not_iff_not]
    simp [winner, owns]
  cases h : d.defined k with
  | none => simp [donor,h]
  | some o =>
    simp only [donor,h]
    split <;> simp [owns,index] at * <;> grind

theorem flags (d : Inputs) (t : Table) (k : Nat) :
    (direct d t k).flags = if (donor d k).isSome ∨ (k ∈ d.seeds ∧ (d.defined k).isSome)
      then (t k).flags &&& 239 else (t k).flags := by
  cases e : donor d k <;> simp [direct,e,publish,clear] <;> split <;> rfl

#print axioms eligible
#print axioms flags
end IfuncCanonical
