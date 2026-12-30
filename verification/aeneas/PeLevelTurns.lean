import PeLevel

/-! What the files of a level do to the names, file by file, from the list of all that happens. -/
namespace PeLevel
open PeQueue (Member mark)

/-- Something that happens to a name, before it has a place. -/
abbrev Raw := Nat × Act

def Event.raw (e : Event) : Raw := (e.id,e.act)

/-- It changes nothing. -/
def Idle (r : Raw) : Prop := r.2 ≠ .define ∧ r.2 ≠ .refer

/-- Places in order. -/
def Before (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

variable (P : Nat → Option Member)

/-- What happens to the names, and which are fetched, without places. -/
def Names.does (g : Names) (rs : List Raw) : Names := g.after P (rs.map fun r => ⟨(0,0),r.1,r.2⟩)
def Names.gets (g : Names) (rs : List Raw) : List (Nat × Member) := (g.fetches P (rs.map fun r => ⟨(0,0),r.1,r.2⟩)).map (·.2)

theorem step_raw (g : Names) {e f : Event} (h : e.raw = f.raw) : g.step P e = g.step P f ∧ (g.fetch P e).map (·.2) = (g.fetch P f).map (·.2) := by
  obtain ⟨p,i,a⟩ := e
  obtain ⟨q,j,b⟩ := f
  cases h
  constructor
  · rfl
  · unfold Names.fetch
    cases a <;> simp only
    split
    · rfl
    · cases P i <;> rfl

theorem raw_same (es : List Event) : ∀ g : Names, g.after P es = g.does P (es.map Event.raw) ∧ (g.fetches P es).map (·.2) = g.gets P (es.map Event.raw) := by
  induction es with
  | nil => exact fun _ => ⟨rfl,rfl⟩
  | cons e es ih =>
    intro g
    obtain ⟨a,b⟩ := step_raw P g (f := ⟨(0,0),e.raw.1,e.raw.2⟩) (e := e) rfl
    obtain ⟨c,d⟩ := ih (g.step P e)
    simp only [Names.does,Names.gets,Names.after,Names.fetches,List.map_cons,List.foldl_cons,List.map_append] at c d ⊢
    exact ⟨by rw [c,a],by rw [d,b,a]⟩

theorem idle_step (g : Names) {e : Event} (h : Idle e.raw) : g.step P e = g ∧ g.fetch P e = [] := by
  obtain ⟨p,i,a⟩ := e
  unfold Names.step Names.fetch
  cases a <;> simp_all [Idle,Event.raw]

theorem idle_all (es : List Event) (h : ∀ e ∈ es, Idle e.raw) (g : Names) : g.after P es = g ∧ g.fetches P es = [] := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := idle_step P g (h e List.mem_cons_self)
    obtain ⟨c,d⟩ := ih fun e m => h e (List.mem_cons_of_mem _ m)
    simp only [Names.after,Names.fetches,List.foldl_cons,a,b] at c d ⊢
    exact ⟨c,by rw [d]; rfl⟩

/-- All that happens, cut into what each file does. `ends` has the place of the last of each. -/
inductive Cut : List (List Raw) → List (Nat × Nat) → List Event → Prop
  | nil {tail} (idle : ∀ e ∈ tail, Idle e.raw) : Cut [] [] tail
  | cons {t ts end_ ends front mine last es} (idle : ∀ e ∈ front, Idle e.raw) (is : mine.map Event.raw = t) (none_ : Idle last.raw) (at_ : last.place = end_)
      (rest : Cut ts ends es) : Cut (t::ts) (end_::ends) (front ++ mine ++ [last] ++ es)

theorem Cut.idle {ts ends es} (h : Cut ts ends es) {more : List Event} (idle : ∀ e ∈ more, Idle e.raw) : Cut ts ends (more ++ es) := by
  cases h with
  | nil tail => exact .nil fun e m => (List.mem_append.mp m).elim (idle e) (tail e)
  | cons front is none_ at_ rest =>
    have := Cut.cons (fun e m => (List.mem_append.mp m).elim (idle e) (front e)) is none_ at_ rest
    simpa only [List.append_assoc] using this

/-- What each file fetches, before its end, and what is known of the names after the last one. -/
inductive Taken : Names → List (List Raw) → List (Nat × Nat) → List Fetch → Names → Prop
  | nil (g : Names) : Taken g [] [] [] g
  | cons {g t ts end_ ends fs rest h} (gets : fs.map (·.2) = g.gets P t) (before : ∀ f ∈ fs, Before f.1 end_) (after : ∀ f ∈ rest, ¬Before f.1 end_)
      (order : ∀ e ∈ ends, Before end_ e)
      (next : Taken (g.does P t) ts ends rest h) : Taken g (t::ts) (end_::ends) (fs ++ rest) h

theorem Before.asymm {a b : Nat × Nat} (h : Before a b) : ¬Before b a := by unfold Before at *; omega

theorem Cut.places {ts ends es} (h : Cut ts ends es) : ∀ e ∈ ends, e ∈ es.map (·.place) := by
  induction h with
  | nil => simp
  | cons _ _ _ at_ _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl | m
    · simp [at_]
    · have := ih e m
      simp only [List.map_append,List.mem_append]
      exact .inr this

theorem Cut.taken {ts ends es} (h : Cut ts ends es) (order : (es.map (·.place)).Pairwise Before) : ∀ g : Names, Taken P g ts ends (g.fetches P es) (g.after P es) := by
  induction h with
  | nil idle => intro g; rw [(idle_all P _ idle g).1,(idle_all P _ idle g).2]; exact .nil g
  | @cons t ts end_ ends front mine last es idle is none_ at_ rest ih =>
    intro g
    obtain ⟨a,b⟩ := idle_all P front idle g
    have lastly := idle_all P [last] (by simpa using none_) (g.after P mine)
    have one : g.after P (front ++ mine ++ [last]) = g.after P mine := by rw [after_append,after_append,a,lastly.1]
    have two : g.fetches P (front ++ mine ++ [last]) = g.fetches P mine := by
      rw [fetches_append,fetches_append,after_append,a,b,lastly.2]; simp
    obtain ⟨c,d⟩ := raw_same P mine g
    rw [is] at c d
    rw [fetches_append P g (front ++ mine ++ [last]) es,after_append P g (front ++ mine ++ [last]) es,one,two]
    simp only [List.map_append,List.map_cons,List.map_nil,at_] at order
    have order := order
    rw [List.pairwise_append] at order
    obtain ⟨first,later,cross⟩ := order
    refine .cons d (fun f m => ?_) (fun f m => ?_) (fun e m => cross end_ (by simp) _ (rest.places e m)) (by rw [c]; exact ih later _)
    · have : f.1 ∈ mine.map (·.place) := (fetches_places P g mine).subset (List.mem_map_of_mem m)
      exact (List.pairwise_append.mp first).2.2 _ (List.mem_append_right _ this) _ (by simp)
    · have : f.1 ∈ es.map (·.place) := (fetches_places P _ es).subset (List.mem_map_of_mem m)
      exact (cross end_ (by simp) _ this).asymm

theorem strict_place {r : List Fetch} (strict : r.Pairwise fun a b => Before a.1 b.1) {a b : Fetch} (ma : a ∈ r) (mb : b ∈ r) (eq : a.1 = b.1) : a = b := by
  induction strict with
  | nil => cases ma
  | @cons x r first _ ih =>
    rcases List.mem_cons.mp ma with e | m <;> rcases List.mem_cons.mp mb with f | n
    · rw [e,f]
    · have := first b n; rw [← eq,e] at this; unfold Before at this; omega
    · have := first a m; rw [eq,f] at this; unfold Before at this; omega
    · exact ih m n

/-- Two lists with the same fetches, one in order and one with the places in strict order, are the same. -/
theorem sorted_same {l r : List Fetch} (same : l.Perm r) (sorted : l.Pairwise fun a b => ¬Before b.1 a.1) (strict : (r.map (·.1)).Pairwise Before) : l = r := by
  rw [List.pairwise_map] at strict
  refine List.Perm.eq_of_pairwise (le := fun a b => ¬Before b.1 a.1) ?_ sorted (strict.imp fun h => h.asymm) same
  intro a b ma mb x y
  have ma := same.subset ma
  have eq : a.1 = b.1 := by unfold Before at x y; exact Prod.ext (by omega) (by omega)
  exact strict_place strict ma mb eq

end PeLevel
