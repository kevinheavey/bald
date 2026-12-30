import MachoLinkPointed

/-! What dyld does for each pointer, given the rows that Bald writes for it. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning MachoLink.Image

/-- A row for a definition of another image. -/
structure Bound where
  address : Nat
  name : String
  addend : Int
  library : Origin
  optional : Bool

/-- A row for a definition of this image that others may replace. -/
structure Shared where
  address : Nat
  name : String
  addend : Int

/-- The rows before Bald gives them one of the two forms. -/
structure Requests where
  slides : List Nat
  binds : List Bound
  shares : List Shared

namespace Requests
variable (q : Requests)

def table : List (Nat × Order) :=
  q.slides.map (·,.slide)++q.binds.map (fun b => (b.address,.bind b.name b.addend))++q.shares.map fun s => (s.address,.share s.name s.addend)

/-- A row to move the address `now`, and the byte above it, with the image. -/
def slide (now : Nat → Int) (z : Nat) : Pointer :=
  let n := (now z%2^64).toNat
  { address := z, word := .rebase (n%2^56), high := n/2^56 }

/-- The older form. Names that images share have a stage of their own, after a default. `weak` says which names of other images are of that kind. -/
def classic (now : Nat → Int) (weak : String → Bool) : List Pointer :=
  (q.slides++q.shares.map (·.address)).map (slide now)++
    q.binds.map (fun b => { address := b.address, word := .bind b.library b.name b.addend b.optional })++
    (q.shares.map (fun s => ({ address := s.address, word := .bind .weak s.name s.addend false, stage := .shared } : Pointer))++
      (q.binds.filter (weak ·.name)).map fun b => { address := b.address, word := .bind .weak b.name b.addend false, stage := .shared })

/-- The form with chains, which has one request for each pointer. -/
def chained (now : Nat → Int) (weak : String → Bool) : List Pointer :=
  q.slides.map (slide now)++
    q.binds.map (fun b => { address := b.address, word := .bind (if weak b.name then .weak else b.library) b.name b.addend b.optional })++
    q.shares.map fun s => { address := s.address, word := .bind .weak s.name s.addend false }

/-- What the names stand for in the link. -/
structure Known (l : Link) (v : View) (weak : String → Bool) : Prop where
  once : (q.table.map (·.1)).Nodup
  binds : ∀ b ∈ q.binds, ∃ p, l.job.resolved.home (.global b.name) = .outside p ∧ source v b.library = l.supplier p ∧ b.optional = l.optional b.name ∧
    weak b.name = p.weak

private theorem filter_none {α : Type} {f : α → Nat} {z : Nat} {xs : List α} (h : z ∉ xs.map f) : xs.filter (f · == z) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x m e
  exact h (List.mem_map.mpr ⟨x,m,by simpa using e⟩)

private theorem filter_one {α : Type} {f : α → Nat} : ∀ {xs : List α} {x : α}, (xs.map f).Nodup → x ∈ xs → xs.filter (f · == f x) = [x]
  | a :: xs, x, once, m => by
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp m with rfl | m
    · rw [List.filter_cons_of_pos (by simp),filter_none once.1]
    · have : f a ≠ f x := fun e => once.1 (e ▸ List.mem_map_of_mem m)
      rw [List.filter_cons_of_neg (by simpa using this),filter_one once.2 m]

/-- The rows at one address, for either form. -/
theorem at_ {l : Link} {v : View} {weak : String → Bool} (h : q.Known l v weak) (now : Nat → Int) {z : Nat} {o : Order} (row : (z,o) ∈ q.table) :
    (((q.classic now weak).filter (·.address == z)).map fun p => (p.stage.rank,word v p)) = o.words l false (now z) ∧
      (((q.chained now weak).filter (·.address == z)).map fun p => (p.stage.rank,word v p)) = o.words l true (now z) := by
  have once := h.once
  simp only [table,List.map_append,List.map_map] at once
  rw [List.nodup_append,List.nodup_append] at once
  obtain ⟨⟨s1,b1,sb⟩,w1,sw⟩ := once
  have s1 : (q.slides.map id).Nodup := s1
  have b1 : (q.binds.map (·.address)).Nodup := b1
  have w1 : (q.shares.map (·.address)).Nodup := w1
  have S (y : z ∉ q.slides) : q.slides.filter (· == z) = [] := filter_none (f := id) (by simpa using y)
  have B (y : z ∉ q.binds.map (·.address)) : q.binds.filter (·.address == z) = [] := filter_none y
  have W (y : z ∉ q.shares.map (·.address)) : q.shares.filter (·.address == z) = [] := filter_none y
  have parts : (((q.classic now weak).filter (·.address == z)).map fun p => (p.stage.rank,word v p)) =
        ((q.slides.filter (· == z)).map fun a => (0,Link.here (now a)))++((q.shares.filter (·.address == z)).map fun s => (0,Link.here (now s.address)))++
        ((q.binds.filter (·.address == z)).map fun b => (0,Word.name (source v b.library) b.name b.addend b.optional))++
        (((q.shares.filter (·.address == z)).map fun s => (1,Word.name .weak s.name s.addend false))++
          (((q.binds.filter (·.address == z)).filter (weak ·.name)).map fun b => (1,Word.name .weak b.name b.addend false))) ∧
      (((q.chained now weak).filter (·.address == z)).map fun p => (p.stage.rank,word v p)) =
        ((q.slides.filter (· == z)).map fun a => (0,Link.here (now a)))++
        ((q.binds.filter (·.address == z)).map fun b => (0,Word.name (if weak b.name then .weak else source v b.library) b.name b.addend b.optional))++
        ((q.shares.filter (·.address == z)).map fun s => (0,Word.name .weak s.name s.addend false)) := by
    constructor
    · simp only [classic,List.filter_append,List.map_append,List.filter_map,List.map_map,List.filter_filter]
      simp [Function.comp_def,slide,Stage.rank,word,source,Link.here,Bool.and_comm]
    · simp only [chained,List.filter_append,List.map_append,List.filter_map,List.map_map]
      simp only [Function.comp_def,slide,Stage.rank,word,Link.here]
      simp only [show ∀ b : Bound, source v (if weak b.name then .weak else b.library) = if weak b.name then .weak else source v b.library from
        fun b => by split <;> rfl]
      simp [source]
  rw [parts.1,parts.2]
  simp only [table,List.mem_append,List.mem_map,Prod.mk.injEq] at row
  rcases row with (⟨a,m,rfl,rfl⟩ | ⟨b,m,rfl,rfl⟩) | ⟨w,m,rfl,rfl⟩
  · have nb : a ∉ q.binds.map (·.address) := fun k => sb a (by simpa using m) a (by simpa using k) rfl
    have nw : a ∉ q.shares.map (·.address) := fun k => sw a (by simpa using .inl m) a (by simpa using k) rfl
    rw [B nb,W nw,show q.slides.filter (· == a) = [a] from filter_one (f := id) s1 m]
    simp [Order.words]
  · have ns : b.address ∉ q.slides := fun k => sb _ (by simpa using k) b.address (by simpa using ⟨b,m,rfl⟩) rfl
    have nw : b.address ∉ q.shares.map (·.address) := fun k => sw b.address (by simpa using .inr ⟨b,m,rfl⟩) _ (by simpa using k) rfl
    rw [S ns,W nw,filter_one b1 m]
    obtain ⟨p,home,from_,opt,w⟩ := h.binds b m
    simp only [Order.words,home,← from_,← opt,← w]
    cases e : weak b.name <;> simp [e]
  · have ns : w.address ∉ q.slides := fun k => sw w.address (by simpa using .inl k) _ (by simpa using ⟨w,m,rfl⟩) rfl
    have nb : w.address ∉ q.binds.map (·.address) := fun k => sw w.address (by simpa using .inr (by simpa using k)) _ (by simpa using ⟨w,m,rfl⟩) rfl
    rw [S ns,B nb,filter_one w1 m]
    simp [Order.words]
#print axioms at_
end Requests

/-- What dyld writes at an address, from a list of pointers in any order. -/
theorem words_are {b : ByteArray} {v : View} {c : Runtime.Contents} {ps : List Pointer} (same : v.pointers.toList.Perm ps) {z : Nat} {ws : Words}
    (is : (ps.filter (·.address == z)).map (fun p => (p.stage.rank,word v p)) = ws) (order : ws.Pairwise (·.1 < ·.1)) : (seen b v c).words z = ws := by
  have fold : ∀ qs : List Pointer, (qs.reverse.foldl (init := ({} : Std.HashMap Nat Words)) fun m p =>
      m.insert p.address ((p.stage.rank,word v p) :: m.getD p.address [])).getD z [] = (qs.filter (·.address == z)).map fun p => (p.stage.rank,word v p) := by
    intro qs
    rw [List.foldl_reverse]
    induction qs with
    | nil => simp
    | cons p qs ih =>
      rw [List.foldr_cons,Std.HashMap.getD_insert]
      by_cases e : p.address = z
      · subst e; simp [ih]
      · simp [e,ih]
  refine (fold _).trans ?_
  have sort : (Pointer.sorted v.pointers.toList).Perm ps := (List.mergeSort_perm _ _).trans same
  have perm := sort.filter (·.address == z) |>.map fun p => (p.stage.rank,word v p)
  rw [is] at perm
  -- Both have their stages in order.
  have up : ((Pointer.sorted v.pointers.toList).filter (·.address == z)).Pairwise fun p q => p.stage.rank ≤ q.stage.rank := by
    have := List.pairwise_mergeSort (le := fun p q : Pointer => p.address < q.address || (p.address == q.address && p.stage.rank ≤ q.stage.rank))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) v.pointers.toList
    refine ((this.sublist List.filter_sublist).imp_of_mem ?_)
    intro p q hp hq h
    simp only [List.mem_filter,beq_iff_eq] at hp hq
    simp only [hp.2,hq.2,Nat.lt_irrefl,decide_false,Bool.false_or,beq_self_eq_true,Bool.true_and,decide_eq_true_eq] at h
    exact h
  have up : (((Pointer.sorted v.pointers.toList).filter (·.address == z)).map fun p => (p.stage.rank,word v p)).Pairwise (·.1 ≤ ·.1) :=
    List.pairwise_map.mpr up
  refine perm.eq_of_pairwise (le := fun p q => p.1 < q.1 ∨ p = q) ?_ ?_ ?_
  · rintro a b _ _ (h | h) (h' | h')
    · omega
    · exact h'.symm
    · exact h
    · exact h
  · have ranks : (((Pointer.sorted v.pointers.toList).filter (·.address == z)).map fun p => (p.stage.rank,word v p)).Pairwise (·.1 ≠ ·.1) :=
      (perm.pairwise_iff (fun h => Ne.symm h)).mpr (order.imp fun h => Nat.ne_of_lt h)
    exact (up.and ranks).imp fun h => .inl (Nat.lt_of_le_of_ne h.1 h.2)
  · exact order.imp .inl

namespace Requests
variable {q : Requests}

/-- **dyld does for each row what its order says**, in either form. -/
theorem words_right {l : Link} {b : ByteArray} {v : View} {c : Runtime.Contents} {weak : String → Bool} (h : q.Known l v weak) (now : Nat → Int) {chains : Bool}
    (same : v.pointers.toList.Perm (if chains then q.chained now weak else q.classic now weak)) {z : Nat} {o : Order} (row : (z,o) ∈ q.table) :
    (seen b v c).words z = o.words l chains (now z) := by
  have parts := q.at_ h now row
  refine words_are same (by cases chains; exact parts.1; exact parts.2) ?_
  cases o with
  | slide => simp [Order.words]
  | share => cases chains <;> simp [Order.words]
  | bind name addend =>
    simp only [Order.words]
    split
    · rename_i p _
      cases p.weak <;> cases chains <;> simp
    · exact .nil

/-- And it does nothing for other addresses. -/
theorem listed {v : View} {now : Nat → Int} {weak : String → Bool} {chains : Bool}
    (same : v.pointers.toList.Perm (if chains then q.chained now weak else q.classic now weak)) {p : Pointer} (m : p ∈ v.pointers.toList) :
    ∃ o, (p.address,o) ∈ q.table := by
  replace m := same.mem_iff.mp m
  cases chains
  all_goals
    simp only [Bool.false_eq_true,ite_true,ite_false,classic,chained,List.mem_append,List.mem_map,List.mem_filter] at m
    simp only [table,List.mem_append,List.mem_map,Prod.mk.injEq]
  · rcases m with (⟨a,m | ⟨s,m,rfl⟩,rfl⟩ | ⟨b,m,rfl⟩) | ⟨s,m,rfl⟩ | ⟨b,⟨m,_⟩,rfl⟩
    · exact ⟨_,.inl (.inl ⟨a,m,rfl,rfl⟩)⟩
    · exact ⟨_,.inr ⟨s,m,rfl,rfl⟩⟩
    · exact ⟨_,.inl (.inr ⟨b,m,rfl,rfl⟩)⟩
    · exact ⟨_,.inr ⟨s,m,rfl,rfl⟩⟩
    · exact ⟨_,.inl (.inr ⟨b,m,rfl,rfl⟩)⟩
  · rcases m with (⟨a,m,rfl⟩ | ⟨b,m,rfl⟩) | ⟨s,m,rfl⟩
    · exact ⟨_,.inl (.inl ⟨a,m,rfl,rfl⟩)⟩
    · exact ⟨_,.inl (.inr ⟨b,m,rfl,rfl⟩)⟩
    · exact ⟨_,.inr ⟨s,m,rfl,rfl⟩⟩
/-- A name that dyld looks up is that of a row. -/
theorem named {v : View} {now : Nat → Int} {weak : String → Bool} {chains : Bool}
    (same : v.pointers.toList.Perm (if chains then q.chained now weak else q.classic now weak)) {p : Pointer} (m : p ∈ v.pointers.toList)
    {o name addend optional} (is : p.word = .bind o name addend optional) : ∃ z, (z,.bind name addend) ∈ q.table ∨ (z,.share name addend) ∈ q.table := by
  replace m := same.mem_iff.mp m
  cases chains
  all_goals
    simp only [Bool.false_eq_true,ite_true,ite_false,classic,chained,List.mem_append,List.mem_map,List.mem_filter] at m
    simp only [table,List.mem_append,List.mem_map,Prod.mk.injEq]
  · rcases m with (⟨a,m | ⟨s,m,rfl⟩,rfl⟩ | ⟨b,m,rfl⟩) | ⟨s,m,rfl⟩ | ⟨b,⟨m,_⟩,rfl⟩ <;> cases is
    · exact ⟨_,.inl (.inl (.inr ⟨b,m,rfl,rfl⟩))⟩
    · exact ⟨_,.inr (.inr ⟨s,m,rfl,rfl⟩)⟩
    · exact ⟨_,.inl (.inl (.inr ⟨b,m,rfl,rfl⟩))⟩
  · rcases m with (⟨a,m,rfl⟩ | ⟨b,m,rfl⟩) | ⟨s,m,rfl⟩ <;> cases is
    · exact ⟨_,.inl (.inl (.inr ⟨b,m,rfl,rfl⟩))⟩
    · exact ⟨_,.inr (.inr ⟨s,m,rfl,rfl⟩)⟩
#print axioms words_right
#print axioms listed
end Requests
end MachoLink.Bald
