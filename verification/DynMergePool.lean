import DynMerge

/-! SHF_MERGE script blocks at byte alignment. Whole entries keep their first
input order. Eligible strings share storage with a longer string's suffix. -/
namespace Relr.Dynamic.Merge.Pool

def attach (tails : Bool) (e : Name) (rest : List (Name × Name)) :=
  let w := (rest.head?.map Prod.snd).getD e
  let share := tails && e.length < w.length && e.isSuffixOf w
  (e,if share then w else e) :: rest

def assign (tails : Bool) (xs : List Name) := xs.foldr (attach tails) []

def scan (tails : Bool) (xs : List Name) :=
  assign tails (stable (fun a b => decide (a.reverse ≤ b.reverse)) (distinct xs))

def kept (tails : Bool) (xs : List Name) :=
  (distinct xs).filter fun e => (scan tails xs).contains (e,e)

theorem sources (tails : Bool) (xs : List Name) :
    (assign tails xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (attach tails a (assign tails xs)).map Prod.fst = _
    simp [attach,ih]

private theorem self (tails : Bool) (xs : List Name) (e w : Name)
    (member : (e,w) ∈ assign tails xs) :
    (w,w) ∈ assign tails xs ∧ e <:+ w := by
  induction xs generalizing e w with
  | nil => contradiction
  | cons a xs ih =>
    change (e,w) ∈ attach tails a (assign tails xs) at member
    change (w,w) ∈ attach tails a (assign tails xs) ∧ _
    let next := ((assign tails xs).head?.map Prod.snd).getD a
    by_cases share : tails && a.length < next.length && a.isSuffixOf next
    · have short := (Bool.and_eq_true _ _ |>.mp share).2
      have existsW : (next,next) ∈ assign tails xs := by
        cases q : assign tails xs with
        | nil => simp [next,q] at share
        | cons p ps =>
          obtain ⟨x,y⟩ := p
          have h := (ih x y (by simp [q])).1
          simpa [next,q] using h
      have ext : attach tails a (assign tails xs) = (a,next)::assign tails xs := by
        unfold attach
        dsimp only
        erw [ite_eq_left share]
      rw [ext,List.mem_cons] at member ⊢
      rcases member with eq | tail
      · obtain ⟨he,hw⟩ := Prod.mk.inj eq; subst e w; exact ⟨.inr existsW,List.isSuffixOf_iff_suffix.mp short⟩
      · exact ⟨.inr (ih _ _ tail).1,(ih _ _ tail).2⟩
    · have ext : attach tails a (assign tails xs) = (a,a)::assign tails xs := by
        unfold attach
        dsimp only
        rw [ite_eq_right share]
      rw [ext,List.mem_cons] at member ⊢
      rcases member with eq | tail
      · cases eq; exact ⟨.inl rfl,List.suffix_refl _⟩
      · exact ⟨.inr (ih _ _ tail).1,(ih _ _ tail).2⟩

theorem owners (tails : Bool) (xs : List Name) :
    (kept tails xs).Nodup ∧ ((scan tails xs).map Prod.fst).Perm (distinct xs) := by
  constructor
  · exact (keys xs).1.filter _
  · unfold scan; rw [sources]; exact permuted _ _

theorem suffix (tails : Bool) (xs : List Name) (e w : Name)
    (pair : (e,w) ∈ scan tails xs) : w ∈ kept tails xs ∧ e <:+ w := by
  obtain ⟨own,suf⟩ := self tails _ e w pair
  have mem := (owners tails xs).2.mem_iff.mp (List.mem_map.mpr ⟨(w,w),own,rfl⟩)
  exact ⟨List.mem_filter.mpr ⟨mem,by simpa using! own⟩,suf⟩

def offset (e : Name) : List Name → Nat
  | [] => 0
  | x::xs => if e == x then 0 else x.length + offset e xs

private theorem full (xs : List Name) (e : Name) (mem : e ∈ xs) :
    ∃ rest, xs.flatten.drop (offset e xs) = e ++ rest := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases eq : e = a
    · subst a; exact ⟨xs.flatten,by simp [offset]⟩
    · obtain ⟨r,h⟩ := ih ((List.mem_cons.mp mem).resolve_left eq)
      refine ⟨r,?_⟩
      have ne : (e == a) = false := by simp [eq]
      rw [offset,ne,ite_eq_right (by decide),List.flatten_cons,← List.drop_drop,List.drop_left,h]

def locate (tails : Bool) (xs : List Name) (e : Name) : Option Nat := do
  let w ← (scan tails xs).lookup e
  return offset w (kept tails xs) + (w.length-e.length)

private theorem found {table : List (Name × Name)} {e : Name}
    (h : e ∈ table.map Prod.fst) : ∃ w, table.lookup e = some w ∧ (e,w) ∈ table := by
  induction table with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨x,y⟩ := a
    by_cases eq : e = x
    · subst x; exact ⟨y,by simp,by simp⟩
    · obtain ⟨w,h1,h2⟩ := ih (by simpa [eq] using h)
      refine ⟨w,?_,List.mem_cons_of_mem _ h2⟩
      rw [List.lookup_cons,show (e == x) = false by simp [eq]]
      exact h1

/-- Every input byte sequence can be read at the computed offset in first-order
deduplicated storage, including copies pointing into the middle of a string. -/
theorem recovery (tails : Bool) (xs : List Name) (e : Name) (h : e ∈ xs) :
    ∃ p, locate tails xs e = some p ∧
      (((kept tails xs).flatten.drop p).take e.length = e) := by
  have mem := (owners tails xs).2.mem_iff.mpr ((keys xs).2 e |>.mpr h)
  obtain ⟨w,hit,pair⟩ := found mem
  obtain ⟨owner,suf⟩ := suffix tails xs e w pair
  obtain ⟨rest,hrest⟩ := full (kept tails xs) w owner
  refine ⟨offset w (kept tails xs) + (w.length-e.length),by simp [locate,hit],?_⟩
  rw [← List.drop_drop,hrest]
  obtain ⟨pre,eq⟩ := suf
  rw [← eq,List.length_append,Nat.add_sub_cancel,List.append_assoc,List.drop_left,List.take_left]

end Relr.Dynamic.Merge.Pool
