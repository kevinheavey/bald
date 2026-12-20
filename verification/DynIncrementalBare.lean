import DynIncremental

/-! Requirements left by the link itself can have no associated symbol
(e.g. GLIBC_ABI_DT_RELR). Rust computes this set *before* removing old
imports. Keep those records even when no final import uses them. -/
namespace Relr.Dynamic.Incremental.Bare

abbrev Entry := Nat × Key

/-- The input table includes the newly allocated requirements. Indices
are the low 15 bits of version words. The scan includes both the old
symbol table and the newly appended imports. -/
def bare (t : Table) (had : List Nat) :=
  (t.map Prod.fst).filter fun i => !had.contains i

def keep (t : Table) (had used : List Nat) : Table :=
  t.filter fun e => used.contains e.1 || (bare t had).contains e.1

def weaken (p : Image) (had used strong : List Nat) : List Nat :=
  ((keep p.table had used).filter fun e =>
    if (bare p.table had).contains e.1 then p.must.contains e.1
    else strong.contains e.1).map Prod.fst

def apply (p : Image) (had used strong : List Nat) : Image :=
  { p with table := keep p.table had used, must := weaken p had used strong }

variable {p : Image} {had used strong : List Nat} {x : Entry}

theorem classified (hx : x ∈ p.table) :
    x.1 ∈ bare p.table had ↔ x.1 ∉ had := by
  simp [bare, show x.1 ∈ p.table.map Prod.fst from List.mem_map.mpr ⟨x,hx,rfl⟩]

theorem keep_exact :
    x ∈ keep p.table had used ↔ x ∈ p.table ∧ (x.1 ∈ used ∨ x.1 ∉ had) := by
  simp [keep]
  exact fun hx => or_congr_right (classified hx)

private theorem unique {α β : Type} {f : α → β} {xs : List α}
    (ok : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (eq : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp ok
    rcases List.mem_cons.mp hx with rfl | tx <;> rcases List.mem_cons.mp hy with rfl | ty
    · rfl
    · exact False.elim (absent (List.mem_map.mpr ⟨y,ty,eq.symm⟩))
    · exact False.elim (absent (List.mem_map.mpr ⟨x,tx,eq⟩))
    · exact ih nd tx ty

theorem weaken_exact (ok : Valid p.table) (hx : x ∈ keep p.table had used) :
    x.1 ∈ weaken p had used strong ↔
      (if x.1 ∈ had then x.1 ∈ strong else x.1 ∈ p.must) := by
  have prev := (keep_exact.mp hx).1
  have bareEq := classified (had := had) prev
  have pick : x.1 ∈ weaken p had used strong ↔
      (if (bare p.table had).contains x.1 then p.must.contains x.1 else strong.contains x.1) = true := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := List.mem_map.mp h
      obtain ⟨inside,v⟩ := List.mem_filter.mp hy
      rw [unique ok.2.1 (keep_exact.mp inside).1 prev e] at v
      exact v
    · exact fun v => List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,v⟩,rfl⟩
  by_cases h : x.1 ∈ had <;> simp [pick,bareEq,h]

/-- A bare version keeps its exact key, index and old flag. This holds
even for arbitrary later usage and strength sets. -/
theorem preserve (ok : Valid p.table) (hx : x ∈ p.table) (none : x.1 ∉ had) :
    x ∈ (apply p had used strong).table ∧
      (x.1 ∈ (apply p had used strong).must ↔ x.1 ∈ p.must) := by
  have stay : x ∈ keep p.table had used := keep_exact.mpr ⟨hx, .inr none⟩
  exact ⟨stay, (weaken_exact ok stay).trans (by rw [ite_eq_right none])⟩

/-- Reference construction in terms of the pre-retirement snapshot.
A previously used requirement follows the final symbols. An independent
linker requirement inherits its original mandatory bit. -/
def obligation (p : Image) (had used strong : List Nat) (e : Entry) : Option Demand :=
  if e.1 ∈ had then
    if e.1 ∈ used then some ⟨e.2, !strong.contains e.1⟩ else none
  else some ⟨e.2,!p.must.contains e.1⟩

def revision (p : Image) (had used strong : List Nat) : Revision :=
  ⟨p.table.filterMap (obligation p had used strong),p.definitions,p.aliases,false⟩

private theorem source (e : Entry) (d : Demand) :
    obligation p had used strong e = some d ↔
      (e.1 ∈ used ∨ e.1 ∉ had) ∧ e.2 = d.key ∧
      (d.weak = false ↔ if e.1 ∈ had then e.1 ∈ strong else e.1 ∈ p.must) := by
  cases d with
  | mk k weak =>
    by_cases old : e.1 ∈ had <;> by_cases live : e.1 ∈ used <;>
      cases weak <;> simp [obligation,old,live]

theorem fresh_exact (p : Image) (ok : Valid p.table) (had used strong : List Nat) :
    Equivalent (apply p had used strong) (fresh (revision p had used strong)) := by
  apply agreement _ (render_exact [] (by simp [Valid,keys]) (revision p had used strong))
  have sub : (keep p.table had used).Sublist p.table := List.filter_sublist
  refine ⟨⟨fun e h => ok.1 e (sub.subset h), (sub.map Prod.fst).nodup ok.2.1,
      (sub.map Prod.snd).nodup ok.2.2⟩,?_,rfl,rfl⟩
  let r := revision p had used strong
  have flag (e : Entry) (h : e ∈ keep p.table had used) :
      e.1 ∈ weaken p had used strong ↔ Incremental.strong r.imports e.2 := by
    rw [weaken_exact ok h]
    simp only [Incremental.strong,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
    obtain ⟨he,active⟩ := keep_exact.mp h
    constructor
    · intro hit
      exact ⟨⟨e.2,false⟩,List.mem_filterMap.mpr ⟨e,he,(source e _).mpr
        ⟨active,rfl,iff_of_true rfl hit⟩⟩,rfl,rfl⟩
    · rintro ⟨d,hd,eq,w⟩
      obtain ⟨y,hy,hy'⟩ := List.mem_filterMap.mp hd
      obtain ⟨_,keyEq,req⟩ := (source y d).mp hy'
      have same := unique (f := Prod.snd) ok.2.2 hy he (keyEq.trans eq)
      subst y
      exact req.mp w
  intro k required
  constructor
  · rintro ⟨i,hi,h⟩
    have v := flag (i,k) hi
    obtain ⟨he,active⟩ := keep_exact.mp hi
    let d : Demand := ⟨k, !((weaken p had used strong).contains i)⟩
    have need : d.weak = false ↔ (if i ∈ had then i ∈ strong else i ∈ p.must) := by
      simpa [d] using (weaken_exact (strong := strong) ok
        (show (i,k) ∈ keep p.table had used from hi))
    exact ⟨List.mem_map.mpr ⟨d,List.mem_filterMap.mpr ⟨(i,k),he,(source _ _).mpr
      ⟨active,rfl,need⟩⟩,rfl⟩,Bool.eq_iff_iff.mpr (h.symm.trans v)⟩
  · rintro ⟨hk,rfl⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
    obtain ⟨⟨i,k⟩,he,h⟩ := List.mem_filterMap.mp hd
    obtain ⟨active,eq,_⟩ := (source _ _).mp h
    have stay : (i,k) ∈ keep p.table had used := keep_exact.mpr ⟨he,active⟩
    change k = d.key at eq
    rw [← eq]
    exact ⟨i,stay,flag (i,k) stay⟩

structure Scan where
  had : List Nat
  used : List Nat
  strong : List Nat

def run (p : Image) : List Scan → Image
  | [] => p
  | s::ss => run (apply p s.had s.used s.strong) ss

/-- No bound on the number of prune/weaken passes. If the standalone
version never gains a symbol, its original obligation survives them all. -/
theorem persistent (p : Image) (ok : Valid p.table) (ss : List Scan) (hx : x ∈ p.table)
    (unused : ∀ s ∈ ss, x.1 ∉ s.had) :
    x ∈ (run p ss).table ∧ (x.1 ∈ (run p ss).must ↔ x.1 ∈ p.must) := by
  induction ss generalizing p with
  | nil => exact ⟨hx,Iff.rfl⟩
  | cons s ss ih =>
    have sub : (keep p.table s.had s.used).Sublist p.table := List.filter_sublist
    have valid : Valid (apply p s.had s.used s.strong).table :=
      ⟨fun e h => ok.1 e (sub.subset h), (sub.map Prod.fst).nodup ok.2.1,
       (sub.map Prod.snd).nodup ok.2.2⟩
    obtain ⟨stay,flag⟩ := preserve (used := s.used) (strong := s.strong) ok hx
      (unused s (by simp))
    obtain ⟨mem,final⟩ := ih _ valid stay (fun y hy => unused y (by simp [hy]))
    exact ⟨mem,final.trans flag⟩

private def sample : Image :=
  ⟨[(2,[65],[88]), (5,[65],[89]), (9,[66],[88])], [2,9], [], []⟩

-- 2 is a mandatory standalone requirement. 5 was used and is gone.
-- 9 shares 2's spelling in another library and is now weak.
example : bare sample.table [5,9] = [2] := by decide
example : apply sample [5,9] [9] [] =
    ⟨[(2,[65],[88]),(9,[66],[88])],[2],[],[]⟩ := by decide
-- A previously weak standalone requirement must not be promoted.
example : apply sample [2,9] [2,9] [2,9] = sample := by decide
-- A newly added import is part of 'had' before pruning.
example : apply sample [2,5,9] [5] [5] = ⟨[(5,[65],[89])],[5],[],[]⟩ := by decide

end Relr.Dynamic.Incremental.Bare
