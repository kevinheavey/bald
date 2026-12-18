import DynShardPool

/-! A circular table with a separate occupancy bit, modelled as an
optional entry. No assumption on how often distinct bytes share a tag. -/
namespace Relr.Dynamic.Shard.Probe
open Pool

abbrev Table := List (Option Entry)
abbrev Tag := List Nat → Nat

def turn (i : Nat) (t : Table) := t.drop i ++ t.take i
def allRows (t : Table) := t.filterMap id

def cluster : Table → List Entry
  | [] | none::_ => []
  | some r::xs => r::cluster xs

def key (tag : Tag) (r : Entry) := tag r.fragment.bytes
def keep (tag : Tag) (k : Nat) (r : Entry) := key tag r == k
def home (k : Nat) (t : Table) := turn (k%t.length) t

/-- Each tag's complete insertion history is reachable before the
first empty bucket, with no additional copies behind that gap. -/
def Valid (tag : Tag) (t : Table) (history : List Entry) :=
  ∀ k, (cluster (home k t)).filter (keep tag k) = history.filter (keep tag k) ∧
       (allRows (home k t)).filter (keep tag k) = history.filter (keep tag k)

theorem index (k n : Nat) : k &&& (2^n-1) = k % 2^n := Nat.and_pow_two_is_mod _ _

@[simp] theorem turn_len (i : Nat) (t : Table) : (turn i t).length = t.length := by
  simp [turn]; omega

theorem count (i : Nat) (t : Table) : (allRows (turn i t)).length = (allRows t).length := by
  have eq := congrArg (fun l => (allRows l).length) (List.take_append_drop i t)
  simp only [allRows,List.filterMap_append,List.length_append] at eq
  simp [turn,allRows,← eq,Nat.add_comm]

theorem flip (i : Nat) (t : Table) :
    turn (t.length-i) (turn i t) = t := by
  have a : turn (t.length-i) (turn i t) = t.take i ++ t.drop i := by
    change turn (t.length-i) (t.drop i ++ t.take i) = _
    rw [← List.length_drop i t]
    simp [turn]
  rw [a,List.take_append_drop]

private theorem splitAt (i j : Nat) (t : Table) (h : i ≤ j) :
    turn i t = (t.drop i).take (j-i) ++ (t.drop j ++ t.take i) ∧
    turn j t = (t.drop j ++ t.take i) ++ (t.drop i).take (j-i) := by
  have dr := List.take_append_drop (j-i) (t.drop i)
  rw [List.drop_drop, Nat.add_comm (j-i), Nat.add_sub_of_le h] at dr
  have tk := List.take_add t i (j-i)
  rw [Nat.add_sub_of_le h] at tk
  exact ⟨by rw [← List.append_assoc,dr]; rfl,by rw [List.append_assoc,← tk]; rfl⟩

private theorem cut (i j : Nat) (t : Table) (hi : i < t.length) (hj : j < t.length) :
    ∃ a b, turn i t = a ++ b ∧ turn j t = b ++ a ∧ b ≠ [] := by
  by_cases h : i ≤ j
  · obtain ⟨l,r⟩ := splitAt i j t h
    refine ⟨_,_,l,r,?_⟩
    intro e
    have d := congrArg List.length e
    simp at d; omega
  · obtain ⟨r,l⟩ := splitAt j i t (by omega)
    refine ⟨_,_,l,r,?_⟩
    intro e
    have d := congrArg List.length e
    simp at d; omega

private theorem behind (p : Entry → Bool) (t : Table) :
    ∃ tail, (allRows t).filter p = (cluster t).filter p ++ tail := by
  induction t with
  | nil => exact ⟨[],rfl⟩
  | cons a t ih =>
    cases a with
    | none => exact ⟨_,rfl⟩
    | some a =>
      obtain ⟨tail,h⟩ := ih
      refine ⟨tail,?_⟩
      change (a::allRows t).filter p = (a::cluster t).filter p ++ tail
      simp [List.filter_cons,h]; split <;> simp

def fill (r : Entry) : Table → Table
  | [] => []
  | none::t => some r::t
  | some x::t => some x::fill r t

inductive Extension (r : Entry) : Table → Table → Prop where
  | nil : Extension r [] []
  | same (a : Option Entry) {t u} : Extension r t u → Extension r (a::t) (a::u)
  | add {t u} : Extension r t u → Extension r (none::t) (some r::u)

theorem Extension.refl (r : Entry) (t : Table) : Extension r t t := by
  induction t with
  | nil => exact .nil
  | cons a t ih => exact .same a ih

theorem Extension.rotate {r : Entry} {t u : Table} (e : Extension r t u) (i : Nat) :
    Extension r (turn i t) (turn i u) := by
  have both : Extension r (t.take i) (u.take i) ∧ Extension r (t.drop i) (u.drop i) := by
    induction e generalizing i with
    | nil => simp; exact .nil
    | same a h ih =>
      cases i with
      | zero => exact ⟨.nil,.same a h⟩
      | succ i => exact ⟨.same a (ih i).1,(ih i).2⟩
    | add h ih =>
      cases i with
      | zero => exact ⟨.nil,.add h⟩
      | succ i => exact ⟨.add (ih i).1,(ih i).2⟩
  have join {a b : Table} (e' : Extension r a b) : Extension r (a ++ t.take i) (b ++ u.take i) := by
    induction e' with
    | nil => exact both.1
    | same a _ ih => exact .same a ih
    | add _ ih => exact .add ih
  exact join both.2

private theorem other {r : Entry} {t u : Table} (e : Extension r t u)
    (p : Entry → Bool) (ne : p r = false) :
    (allRows u).filter p = (allRows t).filter p ∧
    ∃ tail, (cluster u).filter p = (cluster t).filter p ++ tail := by
  induction e with
  | nil => exact ⟨rfl,[],rfl⟩
  | same a _ ih =>
    cases a with
    | none => exact ⟨ih.1,[],rfl⟩
    | some a =>
      obtain ⟨q,tail,w⟩ := ih
      unfold allRows at *
      refine ⟨by simp [List.filterMap_cons,List.filter_cons,q],tail,?_⟩
      simp [cluster,List.filter_cons,w]; split <;> simp
  | add _ ih =>
    obtain ⟨q,_⟩ := ih
    unfold allRows at *
    exact ⟨by simp [List.filterMap_cons,List.filter_cons,ne,q],_,rfl⟩

private theorem filled (r : Entry) (t : Table) (space : (allRows t).length < t.length) :
    Extension r t (fill r t) ∧ (fill r t).length = t.length ∧
    (allRows (fill r t)).length = (allRows t).length + 1 ∧
    ∃ tail, allRows t = cluster t ++ tail ∧
      allRows (fill r t) = cluster t ++ r :: tail ∧
      ∃ more, cluster (fill r t) = cluster t ++ r :: more := by
  induction t with
  | nil => contradiction
  | cons a t ih =>
    cases a with
    | none => exact ⟨.add (.refl _ _),rfl,rfl,allRows t,rfl,rfl,cluster t,rfl⟩
    | some a =>
      have h : (allRows t).length < t.length := Nat.lt_of_succ_lt_succ space
      obtain ⟨e,l,c,tail,old,new,more,seq⟩ := ih h
      refine ⟨.same _ e,congrArg Nat.succ l,congrArg Nat.succ c,tail,?_,?_,more,?_⟩
      · exact congrArg (List.cons a) old
      · exact congrArg (List.cons a) new
      · exact congrArg (List.cons a) seq

def put (tag : Tag) (t : Table) (r : Entry) :=
  turn (t.length - key tag r % t.length) (fill r (home (key tag r) t))


private theorem squeeze {u : Table} {p : Entry → Bool} {xs : List Entry}
    (a : (allRows u).filter p = xs) (b : ∃ rest, (cluster u).filter p = xs ++ rest) :
    (cluster u).filter p = xs := by
  obtain ⟨rest,eq⟩ := b
  obtain ⟨tail,all⟩ := behind p u
  have d := congrArg List.length all
  rw [a,eq,List.length_append,List.length_append] at d
  have e : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [eq,e,List.append_nil]

theorem insert {tag : Tag} {t : Table} {xs : List Entry} (v : Valid tag t xs)
    (space : (allRows t).length < t.length) (r : Entry) :
    (put tag t r).length = t.length ∧
    (allRows (put tag t r)).length = (allRows t).length+1 ∧
    Valid tag (put tag t r) (xs ++ [r]) := by
  let k := key tag r
  let i := k % t.length
  let u := home k t
  let y := put tag t r
  have len : u.length = t.length := turn_len _ _
  have n : (allRows u).length = (allRows t).length := count _ _
  obtain ⟨e,l,c,tail,old,new,more,seq⟩ := filled r u (by omega)
  have size : y.length = t.length := (turn_len _ _).trans (l.trans len)
  have back : home k y = fill r u := by
    have small : i < t.length := Nat.mod_lt k (by omega)
    rw [home,size]
    have a := flip (t.length-i) (fill r u)
    rw [show (fill r u).length - (t.length-i) = i by omega] at a
    exact a
  refine ⟨size,(count _ _).trans (c.trans (by rw [n])),?_⟩
  have ex : Extension r t y := by
    have a := e.rotate (t.length-i)
    change Extension r (turn _ (turn i t)) _ at a
    rw [flip] at a
    exact a
  intro j
  obtain ⟨q,h⟩ := v j
  by_cases eq : k = j
  · subst j
    change (cluster u).filter _ = _ at q
    change (allRows u).filter _ = _ at h
    rw [old,List.filter_append,q] at h
    have nil : tail.filter (keep tag k) = [] := List.append_cancel_left (h.trans (List.append_nil _).symm)
    have hit : keep tag k r = true := by simp [keep,k]
    change (cluster (home k y)).filter _ = _ ∧ (allRows (home k y)).filter _ = _
    rw [back]
    have all : (allRows (fill r u)).filter (keep tag k) = (xs ++ [r]).filter (keep tag k) := by
      simp [new,List.filter_cons,hit,q,nil]
    refine ⟨squeeze all ⟨more.filter (keep tag k),?_⟩,all⟩
    simp [seq,List.filter_cons,hit,q]
  · have miss : keep tag j r = false := by simp [keep]; exact eq
    have rot : Extension r (home j t) (home j y) := by rw [home,home,size]; exact ex.rotate _
    obtain ⟨a,tail,more⟩ := other rot _ miss
    have all : (allRows (home j y)).filter (keep tag j) = (xs ++ [r]).filter (keep tag j) := by
      simp [a,h,List.filter_cons,miss]
    refine ⟨squeeze all ⟨tail,?_⟩,all⟩
    simp [more,q,List.filter_cons,miss]

private theorem breakAt (a b : Table) :
    cluster (a ++ none::b) = cluster a := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [cluster,ih]

/-- Cutting the circular walk at *any* unoccupied slot cannot split a
probe cluster. Filtering the resulting walk by tag thus restores that
tag's entire insertion history, even for a cluster crossing slot zero. -/
theorem gap_order {tag : Tag} {t : Table} {xs : List Entry} (v : Valid tag t xs)
    (start : Nat) (within : start < t.length) (empty : (turn start t).head? = some none)
    (k : Nat) : (allRows (turn start t)).filter (keep tag k) = xs.filter (keep tag k) := by
  obtain ⟨a,b,first,second,nonempty⟩ :=
    cut (k%t.length) start t (Nat.mod_lt _ (by omega)) within
  cases b with
  | nil => contradiction
  | cons x b =>
    rw [second] at empty
    have : x = none := Option.some.inj empty
    subst x
    obtain ⟨q,h⟩ := v k
    rw [home,first,breakAt] at q
    rw [home,first,allRows,List.filterMap_append,List.filter_append] at h
    obtain ⟨tail,e⟩ := behind (keep tag k) a
    change (allRows a).filter _ ++ (allRows (none::b)).filter _ = _ at h
    rw [e,q,List.append_assoc] at h
    have z := List.append_cancel_left (h.trans (List.append_nil _).symm)
    simp at z
    obtain ⟨l,r⟩ := z
    rw [second,allRows,List.filterMap_append,List.filter_append]
    change (allRows (none::b)).filter _ ++ (allRows a).filter _ = _
    have z : (allRows (none::b)).filter (keep tag k) = [] := by simpa using r
    rw [z,e,q,l,List.nil_append,List.append_nil]

def blank (n : Nat) : Table := List.replicate n none

private theorem vacant (n : Nat) :
    allRows (blank n) = [] ∧ cluster (blank n) = [] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change allRows (none::blank n) = [] ∧ cluster (none::blank n) = []
    exact ⟨ih.1,rfl⟩

theorem fresh (tag : Tag) (n : Nat) : Valid tag (blank n) [] := by
  intro k
  have eq : home k (blank n) = blank n := by
    simp only [home,turn,blank,List.length_replicate,List.drop_replicate,List.take_replicate]
    have plus (x y : Nat) : List.replicate x (none : Option Entry) ++ List.replicate y none = List.replicate (x+y) none := by
      induction x with
      | zero => simp
      | succ x ih => simp [Nat.succ_add,List.replicate_succ,ih]
    rw [plus,show n-k%n + min (k%n) n = n by omega]
  rw [eq,(vacant n).1,(vacant n).2]
  exact ⟨rfl,rfl⟩

theorem rebuild {tag : Tag} {t : Table} {xs : List Entry} (v : Valid tag t xs)
    (ys : List Entry) (space : (allRows t).length + ys.length ≤ t.length) :
    (ys.foldl (put tag) t).length = t.length ∧
    (allRows (ys.foldl (put tag) t)).length = (allRows t).length + ys.length ∧
    Valid tag (ys.foldl (put tag) t) (xs ++ ys) := by
  induction ys generalizing xs t with
  | nil => simp [v]
  | cons a ys ih =>
    rw [List.length_cons] at space
    obtain ⟨s,c,p⟩ := insert v (by omega) a
    obtain ⟨n,m,w⟩ := ih p (by omega)
    rw [List.foldl_cons,List.length_cons]
    exact ⟨n.trans s,by omega,by simpa using w⟩

def grow (tag : Tag) (start : Nat) (t : Table) :=
  (allRows (turn start t)).foldl (put tag) (blank (2*t.length))

theorem growth {tag : Tag} {t : Table} {xs : List Entry} (v : Valid tag t xs)
    (start : Nat) (within : start < t.length) (empty : (turn start t).head? = some none) :
    (grow tag start t).length = 2*t.length ∧
    (allRows (grow tag start t)).length = (allRows t).length ∧
    Valid tag (grow tag start t) xs := by
  have cap : (blank (2*t.length)).length = 2*t.length := List.length_replicate _ _
  have size : (allRows t).length ≤ t.length := List.length_filterMap_le _ _
  have space : (allRows (blank (2*t.length))).length +
      (allRows (turn start t)).length ≤ (blank (2*t.length)).length := by
    rw [(vacant _).1,count,cap,List.length_nil]; omega
  obtain ⟨a,b,c⟩ := rebuild (fresh tag _) _ space
  rw [(vacant _).1,List.length_nil,Nat.zero_add,count] at b
  refine ⟨a.trans cap,b,?_⟩
  intro k
  rw [← gap_order v start within empty k]
  exact c k

theorem gap {t : Table} (space : (allRows t).length < t.length) :
    (cluster t).length < t.length ∧ (turn (cluster t).length t).head? = some none := by
  have aux : (cluster t).length < t.length ∧
      (t.drop (cluster t).length).head? = some none := by
    induction t with
    | nil => contradiction
    | cons x t ih =>
      cases x with
      | none => exact ⟨Nat.zero_lt_succ _,rfl⟩
      | some r =>
        obtain ⟨a,b⟩ := ih (Nat.lt_of_succ_lt_succ space)
        exact ⟨Nat.succ_lt_succ a,b⟩
  exact ⟨aux.1,by rw [turn,List.head?_append,aux.2]; rfl⟩

def lookup (tag : Tag) (t : Table) (x : Fragment) (strict : Bool) :=
  (cluster (home (tag x.bytes) t)).find? fun r =>
    Mir.hit (keep tag (tag x.bytes) r) strict r.pos x.align r.fragment.bytes x.bytes

private theorem select (tag : Tag) (x : Fragment) (strict : Bool) (rs : List Entry) :
    (rs.find? fun r => Mir.hit (keep tag (tag x.bytes) r) strict r.pos x.align
      r.fragment.bytes x.bytes) =
    (rs.filter (keep tag (tag x.bytes))).find? (fun r =>
      Mir.hit true strict r.pos x.align r.fragment.bytes x.bytes) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [List.find?_cons,List.filter_cons]
    cases eq : keep tag (tag x.bytes) a
    · simpa [Mir.hit,eq] using ih
    · simp only [if_true,List.find?_cons,ih]

def owners (s : Store) := s.entries.filter Entry.owned

/-- Even if unrelated tags are arbitrarily interleaved, the actual hit
test on each occupied slot gives the first compatible occurrence. -/
theorem first {tag : Tag} {t : Table} {s : Store} (v : Valid tag t (owners s))
    (x : Fragment) (strict : Bool) (unchecked : strict = false → x.align = 1) :
    lookup tag t x strict = s.entries.find? (accept x) := by
  rw [lookup,select,(v _).1,owners]
  generalize s.entries = es
  induction es with
  | nil => rfl
  | cons r es ih =>
    rw [List.filter_cons,List.find?_cons]
    by_cases own : r.owned = true
    · rw [if_pos own,List.filter_cons]
      by_cases same : keep tag (tag x.bytes) r = true
      · rw [if_pos same,List.find?_cons,probe_hit x r own _ _ unchecked]
        rw [Bool.true_and,ih]
      · have diff : r.fragment.bytes ≠ x.bytes := by
          intro h
          exact same (by simp [keep,key,h])
        rw [if_neg same]
        rw [ih,show accept x r = false by simp [accept,diff]]
    · rw [if_neg own]
      simpa [accept,own] using ih

theorem safe {tag : Tag} {t : Table} {s : Store} (v : Valid tag t (owners s))
    (ok : Pool.sound s) (x : Fragment) (strict : Bool) (unchecked : strict = false → x.align = 1)
    {r : Entry} (hit : lookup tag t x strict = some r) :
    r.owned ∧ r.pos % x.align = 0 ∧ ∃ a b, a.length = r.pos ∧ s.data = a ++ x.bytes ++ b := by
  rw [first v x strict unchecked] at hit
  have yes := List.find?_some hit
  simp only [accept,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨a,b,p,e⟩ := (ok r (List.mem_of_find?_eq_some hit)).2.1
  exact ⟨yes.1.1,yes.1.2,a,b,p,by rw [e,yes.2]⟩

def reserve (tag : Tag) (t : Table) :=
  if (allRows t).length ≥ t.length * 2 / 3 then grow tag (cluster t).length t else t

def update (tag : Tag) (t : Table) (s : Store) (x : Fragment) :=
  match lookup tag t x (x.align != 1) with
  | some _ => t
  | none =>
    let data := s.data ++ pad s.data x.align
    put tag (reserve tag t) ⟨x,data.length,true⟩

def Ready (tag : Tag) (t : Table) (s : Store) :=
  16 ≤ t.length ∧ (allRows t).length < t.length ∧ Valid tag t (owners s)

theorem advance {tag : Tag} {t : Table} {s : Store} (inv : Ready tag t s)
    (x : Fragment) : Ready tag (update tag t s x) (Pool.step s x) := by
  obtain ⟨size,space,v⟩ := inv
  rw [update,first v x _ (by simp),Pool.step]
  cases s.entries.find? (accept x) with
  | some r =>
    refine ⟨size,space,?_⟩
    change Valid tag t (owners ⟨s.data,s.entries ++ [⟨x,r.pos,false⟩]⟩)
    simpa only [owners,List.filter_append,List.filter_cons,if_neg (by decide : ¬false = true),
      List.filter_nil,List.append_nil] using v
  | none =>
    let u := reserve tag t
    have prep : 16 ≤ u.length ∧ (allRows u).length + 1 < u.length ∧ Valid tag u (owners s) := by
      dsimp only [u,reserve]
      split
      · obtain ⟨within,empty⟩ := gap space
        obtain ⟨l,c,valid⟩ := growth v _ within empty
        exact ⟨by omega,by omega,valid⟩
      · exact ⟨size,by omega,v⟩
    let r : Entry := ⟨x,(s.data ++ pad s.data x.align).length,true⟩
    obtain ⟨large,slack,valid⟩ := prep
    obtain ⟨l,c,h⟩ := insert valid (by omega) r
    change Ready tag (put tag u r) ⟨_,s.entries ++ [r]⟩
    refine ⟨by omega,by omega,?_⟩
    change Valid tag _ ((s.entries ++ [r]).filter Entry.owned)
    rw [List.filter_append]
    exact h

def run (cap : Nat) (tag : Tag) (xs : List Fragment) :=
  xs.foldl (fun st x => (update tag st.1 st.2 x,Pool.step st.2 x))
    (blank cap,Pool.empty)

theorem ready {cap : Nat} (initial : 16 ≤ cap) (tag : Tag) (xs : List Fragment) :
    Ready tag (run cap tag xs).1 (pool xs) := by
  have walk (t : Table) (s : Store) (ok : Ready tag t s) :
      Ready tag (xs.foldl (fun st x => (update tag st.1 st.2 x,Pool.step st.2 x)) (t,s)).1
        (xs.foldl Pool.step s) := by
    induction xs generalizing t s with
    | nil => exact ok
    | cons f _ ih => exact ih _ _ (advance ok f)
  have init : Ready tag (blank cap) Pool.empty := by
    have len : (blank cap).length = cap := List.length_replicate _ _
    refine ⟨by omega,?_,fresh tag cap⟩
    rw [(vacant cap).1,List.length_nil]; omega
  exact walk _ _ init

/-- Lookup agrees with the shard pool after any sequence of inserts,
including any number of automatic growths and incompatible duplicates. -/
theorem history {cap : Nat} (initial : 16 ≤ cap) (tag : Tag) (xs : List Fragment) (x : Fragment) :
    lookup tag (run cap tag xs).1 x (x.align != 1) = (pool xs).entries.find? (accept x) := by
  exact first (ready initial tag xs).2.2 x _ (by simp)

theorem recovery {cap : Nat} (initial : 16 ≤ cap) (tag : Tag) (xs : List Fragment) (x : Fragment)
    {r : Entry} (hit : lookup tag (run cap tag xs).1 x (x.align != 1) = some r) :
    r.owned ∧ r.pos % x.align = 0 ∧ ∃ a b, a.length = r.pos ∧
      (pool xs).data = a ++ x.bytes ++ b :=
  safe (ready initial tag xs).2.2 (local_pool xs).1 x _ (by simp) hit

private theorem fill_len (r : Entry) (t : Table) : (fill r t).length = t.length := by
  induction t with
  | nil => rfl
  | cons a t ih => cases a <;> simp [fill,ih]

private theorem put_len (tag : Tag) (t : Table) (r : Entry) : (put tag t r).length = t.length := by
  simp [put,fill_len,home]

private theorem grow_len (tag : Tag) (i : Nat) (t : Table) : (grow tag i t).length = 2*t.length := by
  have aux (xs : List Entry) (u : Table) : (xs.foldl (put tag) u).length = u.length := by
    induction xs generalizing u with
    | nil => rfl
    | cons r _ ih => rw [List.foldl_cons,ih,put_len]
  rw [grow,aux,blank,List.length_replicate]

/-- At every step the Rust mask and circular remainder agree, including
after a capacity doubling. -/
theorem mask (tag : Tag) (xs : List Fragment) (n i : Nat) :
    let t := (run (2^n) tag xs).1
    i &&& (t.length-1) = i % t.length := by
  have pow (t : Table) (s : Store) (h : ∃ j, t.length = 2^j) :
      ∃ j, (xs.foldl (fun st x => (update tag st.1 st.2 x,Pool.step st.2 x)) (t,s)).1.length = 2^j := by
    induction xs generalizing t s with
    | nil => exact h
    | cons r _ ih =>
      apply ih (update tag t s r) (Pool.step s r)
      rw [update]; split
      · exact h
      · dsimp only
        rw [put_len,reserve]; split
        · obtain ⟨j,e⟩ := h
          exact ⟨j+1,by rw [grow_len,e,Nat.pow_succ,Nat.mul_comm]⟩
        · exact h
  obtain ⟨j,e⟩ := pow (blank (2^n)) Pool.empty ⟨n,List.length_replicate _ _⟩
  dsimp only [run]
  rw [e,index]

private def collide : Tag := fun _ => 15
private def weak : Fragment := ⟨[1,2,3],0,15,0⟩
private def strong : Fragment := {weak with exp := 3}
private def wrapped : Table :=
  let rest := (List.range 8).map fun i => Entry.mk ⟨[i],0,15,0⟩ (11+i) true
  (⟨weak,1,true⟩::⟨strong,8,true⟩::rest).foldl (put collide) (blank 16)

/-- Both copies fit a weak lookup. The first copy landed in slot 15 and
the next in slot 0. Walking from zero silently flips the preferred offset. -/
theorem wrapped_priority :
    (cluster wrapped).length = 9 ∧ (allRows wrapped).length = 10 ∧
    (lookup collide wrapped weak false).map Entry.pos = some 1 ∧
    (lookup collide (reserve collide wrapped) weak false).map Entry.pos = some 1 ∧
    (lookup collide (grow collide 0 wrapped) weak false).map Entry.pos = some 8 ∧
    (lookup collide (reserve collide wrapped) strong true).map Entry.pos = some 8 := by
  decide

end Relr.Dynamic.Shard.Probe
