import MachoLinkHintWords

/-! Hints of a whole object name instructions by their addresses in it. This shares them out among the pieces of the object,
which a linker places on their own. -/
namespace MachoLink.Meaning

/-- A piece at an address in its object, and where the image has it. -/
structure Area where
  start : Nat
  size : Nat
  place : Nat
  deriving DecidableEq

namespace Area

def Has (p : Area) (a : Nat) : Prop := p.start ≤ a ∧ a < p.start+p.size
instance (p a) : Decidable (Has p a) := inferInstanceAs (Decidable (_ ∧ _))

/-- The hints about this piece alone, by offsets. -/
def mine (p : Area) (hints : List (Nat × List Nat)) : List (Nat × List Nat) :=
  hints.filterMap fun h => if ∀ a ∈ h.2, p.Has a then some (h.1,h.2.map (·-p.start)) else none

/-- The words of this piece, by offsets. -/
def view (p : Area) (words : Nat → Nat) (o : Nat) : Nat := if o < p.size then words (p.start+o) else 0

/-- Where the image has an instruction. -/
def address (p : Area) (a : Nat) : Nat := p.place+(a-p.start)

theorem view_at {p : Area} {a} (h : p.Has a) (words) : p.view words (a-p.start) = words a := by
  have := h.1; have := h.2
  rw [view,ite_eq_left (by omega)]; congr 1; omega

end Area

/-- What carrying out one hint may do to the words of an object, whose pieces are `areas`. -/
inductive Act (cell : Nat → Option Int) (areas : Area → Prop) (h : Nat × List Nat) (now : Nat → Nat) : (Nat → Nat) → Prop
  | keep : Act cell areas h now now
  | group {new : Nat → Nat} {p : Area} : areas p → (∀ a ∈ h.2, p.Has a) → isPages h = false → (∀ a, a ∉ h.2 → new a = now a) →
      (run cell (h.2.map fun a => (p.address a,new a))).isSome = true ∧
        run cell (h.2.map fun a => (p.address a,new a)) = run cell (h.2.map fun a => (p.address a,now a)) → Act cell areas h now new
  | page {new : Nat → Nat} {p : Area} {a b : Nat} : areas p → p.Has a → p.Has b → isPages h = true → h.2 = [a,b] → a < b →
      now a &&& 0x9f000000 = 0x90000000 → now b &&& 0x9f000000 = 0x90000000 → now a%32 = now b%32 →
      Reloc.Form.page.read (now a) (p.address a) = Reloc.Form.page.read (now b) (p.address b) → new b = nothing →
      (∀ c, c ≠ b → new c = now c) → Act cell areas h now new

inductive Acts (cell : Nat → Option Int) (areas : Area → Prop) : List (Nat × List Nat) → (Nat → Nat) → (Nat → Nat) → Prop
  | none {now : Nat → Nat} : Acts cell areas [] now now
  | more {h : Nat × List Nat} {hs : List (Nat × List Nat)} {now mid new : Nat → Nat} : Act cell areas h now mid →
      Acts cell areas hs mid new → Acts cell areas (h :: hs) now new

variable {cell : Nat → Option Int} {areas : Area → Prop}

private theorem view_same {p : Area} {now new : Nat → Nat} (h : ∀ a, p.Has a → new a = now a) : p.view new = p.view now := by
  funext o
  unfold Area.view
  split
  · exact h _ ⟨by omega,by omega⟩
  · rfl

/-- To each piece, a hint does what `Step` allows if it is about that piece, and nothing otherwise. -/
theorem Act.step {h : Nat × List Nat} {now new : Nat → Nat} (act : Act cell areas h now new)
    (apart : ∀ p q, areas p → areas q → p = q ∨ ∀ a, p.Has a → ¬ q.Has a) {q : Area} (mem : areas q) :
    ((∀ a ∈ h.2, q.Has a) → Step cell q.place (h.1,h.2.map (·-q.start)) (q.view now) (q.view new)) ∧
      ((¬ ∀ a ∈ h.2, q.Has a) → q.view new = q.view now) := by
  have other : ∀ p, areas p → (∀ a ∈ h.2, p.Has a) → (∀ a, a ∉ h.2 → new a = now a) → p ≠ q → q.view new = q.view now :=
    fun p hp has same ne => view_same fun a qa => same a fun m => ((apart p q hp mem).resolve_left ne a (has a m)) qa
  cases act with
  | keep => exact ⟨fun _ => .keep,fun _ => rfl⟩
  | @group _ p hp has kind same alike =>
    by_cases e : p = q
    · subst e
      refine ⟨fun _ => ?_,fun no => absurd has no⟩
      have words : ∀ w : Nat → Nat, ((h.2.map (·-p.start)).map fun o => (p.place+o,p.view w o)) = h.2.map fun a => (p.address a,w a) := by
        intro w
        rw [List.map_map]
        exact List.map_congr_left fun a ha => by simp only [Function.comp,Area.view_at (has a ha)]; rfl
      refine .group (by simpa [isPages] using kind) (fun o ho => ?_) (by rw [words]; exact alike.1) (by rw [words,words]; exact alike.2)
      unfold Area.view
      split
      · refine same _ fun m => ho ?_
        exact List.mem_map.mpr ⟨_,m,by omega⟩
      · rfl
    · have := other p hp has same e
      refine ⟨fun all => ?_,fun _ => this⟩
      rw [this]; exact .keep
  | @page _ p a b hp ha hb kind is lt x y reg reads gone same =>
    have has : ∀ c ∈ h.2, p.Has c := by simp [is,ha,hb]
    by_cases e : p = q
    · subst e
      refine ⟨fun _ => ?_,fun no => absurd has no⟩
      refine .page (first := a-p.start) (o := b-p.start) (by simpa [isPages] using kind) (by simp [is]) ⟨?_,?_,?_,?_,?_⟩ ?_ fun k hk => ?_
      · have := ha.1; have := hb.1; omega
      · rw [Area.view_at ha]; exact x
      · rw [Area.view_at hb]; exact y
      · rw [Area.view_at ha,Area.view_at hb]; exact reg
      · rw [Area.view_at ha,Area.view_at hb]; exact reads
      · rw [Area.view_at hb]; exact gone
      · unfold Area.view
        split
        · exact same _ (by have := hb.1; omega)
        · rfl
    · have := other p hp has (fun c hc => same c fun e => hc (by simp [is,e])) e
      refine ⟨fun all => ?_,fun _ => this⟩
      rw [this]; exact .keep

theorem Acts.steps (apart : ∀ p q, areas p → areas q → p = q ∨ ∀ a, p.Has a → ¬ q.Has a) {q : Area} (mem : areas q) :
    ∀ {hs : List (Nat × List Nat)} {now new : Nat → Nat}, Acts cell areas hs now new →
      Steps cell q.place (q.mine hs) (q.view now) (q.view new)
  | [], _, _, .none => .none
  | h :: hs, _, _, .more act rest => by
    have more := Acts.steps apart mem rest
    obtain ⟨yes,no⟩ := act.step apart mem
    by_cases has : ∀ a ∈ h.2, q.Has a
    · have : q.mine (h :: hs) = (h.1,h.2.map (·-q.start)) :: q.mine hs := by simp only [Area.mine,List.filterMap_cons,ite_eq_left has]
      rw [this]; exact .more (yes has) more
    · have : q.mine (h :: hs) = q.mine hs := by simp only [Area.mine,List.filterMap_cons,ite_eq_right has]
      rw [this,← no has]; exact more

private theorem mine_filter (q : Area) (f : Nat → Bool) (hs : List (Nat × List Nat)) :
    q.mine (hs.filter fun h => f h.1) = (q.mine hs).filter fun h => f h.1 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [Area.mine] at ih ⊢
    by_cases has : ∀ a ∈ h.2, q.Has a <;> cases e : f h.1
    · simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,List.filterMap_cons,ite_eq_left has,ih]
    · simp only [List.filter_cons,e,ite_true,List.filterMap_cons,ite_eq_left has,ih]
    · simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,List.filterMap_cons,ite_eq_right has,ih]
    · simp only [List.filter_cons,e,ite_true,List.filterMap_cons,ite_eq_right has,ih]

/-- **All hints of an object, carried out**: each of its pieces is as the claim asks. `every` are the hints that the claim knows of the
piece. A linker need not use them all, but those that it doesn't use may not be about instructions of the others. -/
theorem acts_loosened (apart : ∀ p q, areas p → areas q → p = q ∨ ∀ a, p.Has a → ¬ q.Has a) {q : Area} (mem : areas q)
    {hs : List (Nat × List Nat)} {want mid new : Nat → Nat}
    (first : Acts cell areas (hs.filter fun h => !isPages h) want mid) (second : Acts cell areas (hs.filter isPages) mid new)
    (alone : Separate ((q.mine hs).filter fun h => !isPages h)) {every : List (Nat × List Nat)} (known : ∀ h ∈ q.mine hs, h ∈ every)
    (rest : ∀ h ∈ every, isPages h = false → h ∈ q.mine hs ∨ ∀ g ∈ q.mine hs, isPages g = false → ∀ o ∈ h.2, o ∉ g.2) :
    ∃ skipped, Loosened cell every q.place (q.view want) (q.view new) skipped := by
  have one := first.steps apart mem
  have two := second.steps apart mem
  rw [show (hs.filter fun h => !isPages h) = hs.filter fun h => (fun k => !(k == 1)) h.1 from rfl,mine_filter q (fun k => !(k == 1))] at one
  rw [show hs.filter isPages = hs.filter fun h => (· == 1) h.1 from rfl,mine_filter q (· == 1)] at two
  refine steps_loosened one two alone (fun h hh => ?_) (fun h hh => ?_) fun h hh no => ?_
  · obtain ⟨a,b⟩ := List.mem_filter.mp hh
    exact ⟨known h a,by simpa [isPages] using b⟩
  · obtain ⟨a,b⟩ := List.mem_filter.mp hh
    exact ⟨known h a,b⟩
  · rcases rest h hh no with a | a
    · exact .inl (List.mem_filter.mpr ⟨a,by simpa [isPages] using no⟩)
    · refine .inr fun g hg => ?_
      obtain ⟨b,c⟩ := List.mem_filter.mp hg
      exact a g b (by simpa [isPages] using c)

end MachoLink.Meaning
