import PeLinkImageProofs

/-! An import table that comes in pieces, one from each member of a library, as `dlltool` makes them. If the pieces of a DLL lie next to each other, the
loader reads one import for each. See clanker-docs/pe-link-claim.md. -/
namespace PeLink
open CoreLink Relr

private theorem value_append (xs ys : List Nat) : value (xs ++ ys) = value xs+256^xs.length*value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp only [List.cons_append,value,ih,List.length_cons,Nat.pow_succ]; rw [Nat.mul_add,Nat.add_assoc,Nat.mul_comm (256^xs.length) 256,Nat.mul_assoc]

theorem number_split (m : Mapped) (a n k : Nat) : m.number a (n+k) = m.number a n+256^n*m.number (a+n) k := by
  unfold Mapped.number
  have : Store.read m.byte a (n+k) = Store.read m.byte a n ++ Store.read m.byte (a+n) k := by
    simp [Store.read,List.range_add,Nat.add_assoc,Function.comp_def]
  rw [this,value_append]
  simp [Store.read]

/-- The rows that a reader found, one by one. -/
theorem Rows.at {α : Type} {one : Nat → α → Prop} {last : Nat → Prop} {stride : Nat} : ∀ {xs : List α} {a : Nat}, Rows one last stride a xs →
    last (a+stride*xs.length) ∧ (∀ k < xs.length, ¬last (a+stride*k)) ∧ ∀ k x, xs[k]? = some x → one (a+stride*k) x
  | [], a, h => ⟨h,by simp,by simp⟩
  | x :: xs, a, ⟨here,is,rest⟩ => by
    obtain ⟨stop,open_,each⟩ := rest.at
    have next (k : Nat) : a+stride*(k+1) = a+stride+stride*k := by rw [Nat.mul_succ]; omega
    refine ⟨by rw [List.length_cons,next]; exact stop,fun k lt => ?_,fun k y at_ => ?_⟩
    · cases k with
      | zero => simpa using here
      | succ k => rw [next]; exact open_ k (by simpa using lt)
    · cases k with
      | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at at_; simpa [← at_] using is
      | succ k => rw [next]; exact each k y (by simpa using at_)

/-- There are as many rows as there are before the first end. -/
theorem Rows.count {α : Type} {one : Nat → α → Prop} {last : Nat → Prop} {stride : Nat} {xs : List α} {a n : Nat} (h : Rows one last stride a xs)
    (stop : last (a+stride*n)) (open_ : ∀ k < n, ¬last (a+stride*k)) : xs.length = n := by
  obtain ⟨stop',open',_⟩ := h.at
  rcases Nat.lt_trichotomy xs.length n with lt | eq | gt
  · exact absurd stop' (open_ _ lt)
  · exact eq
  · exact absurd stop (open' _ gt)

/-- What memory has for a DLL, whoever wrote it: a row at `a`, the name of the DLL, and a list of `names`, whose slots start at `first`. -/
structure Offered (m : Mapped) (w a : Nat) (library : String) (first : Nat) (names : List ImportName) : Prop where
  lookup : m.number a 4 ≠ 0
  library : m.Text (m.number (a+12) 4) library
  slots : m.number (a+16) 4 = first
  entry : ∀ k x, names[k]? = some x → Wants m w (m.number a 4+w*k) x ∧ m.number (m.number a 4+w*k) w ≠ 0
  stop : Ended m w (m.number a 4+w*names.length)

/-- The import that the loader reads. -/
def offer (w : Nat) (library : String) (first : Nat) (names : List ImportName) : Import := ⟨library,false,(names.zipIdx.map fun p => (first+w*p.2,p.1)).toArray⟩

/-- **The loader's row has one slot for each name**, in their order. -/
theorem Startup.offered {m : Mapped} {w : Nat} {table : Nat × Nat} {a first : Nat} {i : Import} {library : String} {names : List ImportName}
    (h : Startup m w table a i) (o : Offered m w a library first names) : i = offer w library first names := by
  obtain ⟨_,now,_,lib,slots⟩ := h
  have from_ : lookupOf m a = m.number a 4 := by unfold lookupOf; rw [ite_eq_right o.lookup]
  rw [from_,o.slots] at slots
  have open_ : ∀ k < names.length, ¬Ended m w (m.number a 4+w*k) := fun k lt h => (o.entry k _ (List.getElem?_eq_getElem lt)).2 h.2
  have count := slots.count o.stop open_
  obtain ⟨_,_,each⟩ := slots.at
  have same : i.slots.toList = names.zipIdx.map fun p => (first+w*p.2,p.1) := by
    refine List.ext_getElem? fun k => ?_
    cases at_ : i.slots.toList[k]? with
    | none =>
      have : names.length ≤ k := by rw [← count]; exact List.getElem?_eq_none_iff.mp at_
      simp [List.getElem?_eq_none_iff.mpr this]
    | some s =>
      have lt : k < names.length := by rw [← count]; exact (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨slot,_,wants_⟩ := each k s at_
      have name_ := wants_unique wants_ (o.entry k _ (List.getElem?_eq_getElem lt)).1
      simp only [List.getElem?_map,List.getElem?_zipIdx,List.getElem?_eq_getElem lt,Option.map_some,Nat.zero_add,Option.some.injEq]
      exact Prod.ext (by dsimp only; rw [slot]; omega) name_
  obtain ⟨l,d,ss⟩ := i
  dsimp only at now lib same
  subst now
  rw [text_unique lib o.library]
  unfold offer
  congr 1
  exact Array.toList_inj.mp (by simpa using same)

/-- **The loader reads one import for each DLL**, in the order of their rows. -/
theorem Listed.offered {m : Mapped} {w : Nat} {table d : Nat × Nat} {now : List Import} {all : List (String × Nat × List ImportName)} (h : Listed m (Startup m w table) 20 d now)
    (there : d ≠ (0,0)) (rows : ∀ k r, all[k]? = some r → Offered m w (d.1+20*k) r.1 r.2.1 r.2.2 ∧ m.number (d.1+20*k) 20 ≠ 0)
    (stop : Ended m 20 (d.1+20*all.length) ∧ d.1+20*all.length+20 ≤ d.1+d.2) : now = all.map fun r => offer w r.1 r.2.1 r.2.2 := by
  unfold Listed at h
  rw [ite_eq_right there] at h
  have count := h.count (n := all.length) stop fun k lt e => (rows k _ (List.getElem?_eq_getElem lt)).2 e.1.2
  obtain ⟨_,_,each⟩ := h.at
  refine List.ext_getElem? fun k => ?_
  cases at_ : now[k]? with
  | none =>
    have : all.length ≤ k := by rw [← count]; exact List.getElem?_eq_none_iff.mp at_
    simp [List.getElem?_eq_none_iff.mpr this]
  | some i =>
    have lt : k < all.length := by rw [← count]; exact (List.getElem?_eq_some_iff.mp at_).1
    have here := (each k i at_).offered (rows k _ (List.getElem?_eq_getElem lt)).1
    simp [List.getElem?_eq_getElem lt,here]

#print axioms Listed.offered
end PeLink
