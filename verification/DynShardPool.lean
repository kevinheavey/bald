import DynShard

/-! Pool one canonical output name. Every live input occurrence, including
an alias, has an aligned owner with exactly the requested bytes. No hash
injectivity premise. Bytes are represented by naturals, alignments by their
base-two exponents. -/
namespace Relr.Dynamic.Shard.Pool

structure Fragment where
  bytes : List Nat
  exp : Nat
  h : Nat
  h2 : Nat
  deriving Repr, DecidableEq

def Fragment.align (x : Fragment) := 2^x.exp

structure Entry where
  fragment : Fragment
  pos : Nat
  owned : Bool
  deriving Repr, DecidableEq

structure Store where
  data : List Nat
  entries : List Entry
  deriving Repr

def empty : Store := ⟨[],[]⟩

def readable (s : Store) (r : Entry) :=
  r.pos % r.fragment.align = 0 ∧
  (∃ pre post, pre.length = r.pos ∧ s.data = pre ++ r.fragment.bytes ++ post) ∧
  (∃ o ∈ s.entries, o.owned ∧ o.pos = r.pos ∧ o.fragment.bytes = r.fragment.bytes)

def sound (s : Store) := ∀ r ∈ s.entries, readable s r

theorem init : sound empty := by simp [sound,empty]

private theorem extend {s t : Store} {suffix : List Nat} (ok : sound s)
    (bytes : t.data = s.data ++ suffix) (more : ∀ o ∈ s.entries, o ∈ t.entries)
    (r : Entry) (hr : r ∈ s.entries) : readable t r := by
  obtain ⟨m,⟨l,u,h,e⟩,o,ho,p⟩ := ok r hr
  exact ⟨m,⟨l,u ++ suffix,h,by simp [bytes,e]⟩,o,more o ho,p⟩

def pad (data : List Nat) (a : Nat) :=
  List.replicate (Place.Mir.up data.length a - data.length) 0

theorem padded (data : List Nat) (a : Nat) (ha : 0 < a) :
    (data ++ pad data a).length = Place.Mir.up data.length a := by
  simp only [List.length_append,pad,List.length_replicate]
  exact Nat.add_sub_of_le (Place.aligned _ a ha).1

def accept (x : Fragment) (r : Entry) :=
  r.owned && r.pos % x.align == 0 && r.fragment.bytes == x.bytes

/-- For a valid stored owner, a matching probe tag reduces the actual
short-circuit graph to exact byte equality and the required alignment. -/
theorem probe_hit (x : Fragment) (r : Entry) (own : r.owned)
    (same strict : Bool) (unchecked : strict = false → x.align = 1) :
    Mir.hit same strict r.pos x.align r.fragment.bytes x.bytes =
      (same && accept x r) := by
  apply Bool.eq_iff_iff.mpr
  cases strict with
  | false => cases same <;> simp [Mir.hit,accept,own,unchecked rfl,Nat.mod_one]
  | true =>
    have mask : r.pos &&& (x.align-1) = r.pos % x.align := Nat.and_two_pow_sub_one_eq_mod _ _
    cases same <;> simp [Mir.hit,accept,own,mask]


theorem collision (x : Fragment) (r : Entry) (h : r.fragment.bytes ≠ x.bytes)
    (same strict : Bool) : Mir.hit same strict r.pos x.align r.fragment.bytes x.bytes = false := by
  simp [Mir.hit,h]

def step (s : Store) (x : Fragment) : Store :=
  match s.entries.find? (accept x) with
  | some r => ⟨s.data,s.entries ++ [⟨x,r.pos,false⟩]⟩
  | none =>
    let data := s.data ++ pad s.data x.align
    ⟨data ++ x.bytes,s.entries ++ [⟨x,data.length,true⟩]⟩

theorem reuse (s : Store) (x : Fragment) :
    (∃ r ∈ s.entries, r.owned ∧ r.pos % x.align = 0 ∧ r.fragment.bytes = x.bytes) ↔
    ∃ r, (step s x).entries = s.entries ++ [r] ∧ r.owned = false := by
  unfold step
  split
  next r h =>
    obtain ⟨⟨own,m⟩,e⟩ := (show (r.owned = true ∧ r.pos % x.align = 0) ∧
        r.fragment.bytes = x.bytes by simpa [accept] using List.find?_some h)
    exact ⟨fun _ => ⟨_,rfl,rfl⟩,fun _ => ⟨_,List.mem_of_find?_eq_some h,own,m,e⟩⟩
  next h =>
    constructor
    · rintro ⟨r,mem,own,m,e⟩
      exact False.elim ((List.find?_eq_none.mp h r mem) (by simp [accept,own,m,e]))
    · simp

theorem insert {s : Store} (ok : sound s) (x : Fragment) : sound (step s x) := by
  unfold step
  split
  next o h =>
    obtain ⟨⟨own,m⟩,e⟩ := (show (o.owned = true ∧ o.pos % x.align = 0) ∧
        o.fragment.bytes = x.bytes by simpa [accept] using List.find?_some h)
    have ho := List.mem_of_find?_eq_some h
    intro r hr
    simp only [List.mem_append,List.mem_singleton] at hr
    rcases hr with hr|rfl
    · exact extend (suffix := []) ok (by simp) (fun _ h => List.mem_append_left _ h) r hr
    · obtain ⟨l,u,k,b⟩ := (ok o ho).2.1
      exact ⟨m,⟨l,u,k,by simp [b,e]⟩,o,List.mem_append_left _ ho,own,rfl,e⟩
  next =>
    intro r hr
    simp only [List.mem_append,List.mem_singleton] at hr
    rcases hr with hr|rfl
    · exact extend (suffix := pad s.data x.align ++ x.bytes) ok (by simp)
        (fun _ h => List.mem_append_left _ h) r hr
    · have ha : 0 < x.align := Nat.pow_pos (by decide)
      refine ⟨?_,⟨s.data ++ pad s.data x.align,[],rfl,by simp⟩,
        ⟨x,(s.data ++ pad s.data x.align).length,true⟩,by simp,rfl,rfl,rfl⟩
      simp only [padded _ _ ha]
      exact (Place.aligned _ _ ha).2.1

def pool (xs : List Fragment) := xs.foldl step empty

theorem local_pool (xs : List Fragment) :
    sound (pool xs) ∧ (pool xs).entries.map Entry.fragment = xs := by
  have go (s : Store) (ok : sound s) :
      sound (xs.foldl step s) ∧ (xs.foldl step s).entries.map Entry.fragment =
        s.entries.map Entry.fragment ++ xs := by
    induction xs generalizing s with
    | nil => simp [ok]
    | cons x xs ih =>
      obtain ⟨p,q⟩ := ih _ (insert ok x)
      refine ⟨p,?_⟩
      rw [List.foldl_cons,q]
      unfold step
      split <;> simp
  exact go _ init

def maxExp (xs : List Entry) := xs.foldr (fun x a => max x.fragment.exp a) 0

theorem dominates {xs : List Entry} {x : Entry} (h : x ∈ xs) :
    x.fragment.exp ≤ maxExp xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change _ ≤ max a.fragment.exp (maxExp xs)
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def move (p : Nat) (r : Entry) : Entry := {r with pos := p+r.pos}

def append (s t : Store) : Store :=
  let gap := if t.data.isEmpty then [] else pad s.data (2^maxExp t.entries)
  let start := if t.data.isEmpty then 0 else (s.data ++ gap).length
  ⟨s.data ++ gap ++ t.data,s.entries ++ t.entries.map (move start)⟩

theorem paste {s t : Store} (hs : sound s) (ht : sound t) : sound (append s t) := by
  intro r hr
  let gap := if t.data.isEmpty then [] else pad s.data (2^maxExp t.entries)
  let start := if t.data.isEmpty then 0 else (s.data ++ gap).length
  rcases List.mem_append.mp hr with hr|hr
  · exact extend (suffix := gap ++ t.data) hs (by simp [append,gap])
      (fun _ h => List.mem_append_left _ h) _ hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨m,⟨l,u,k,b⟩,o,ho,w,j,e⟩ := ht x hx
  have a : 2^maxExp t.entries ∣ start := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [start,gap]
    split
    · simp
    · have pos : 0 < 2^maxExp t.entries := Nat.pow_pos (by decide)
      rw [padded _ _ pos]
      exact (Place.aligned _ _ pos).2.1
  refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_add
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (dominates (x := x) hx)) a) (Nat.dvd_of_mod_eq_zero m)),
    ?_,move start o,List.mem_append_right _ (List.mem_map_of_mem ho),w,?_,e⟩
  · cases h : t.data with
    | nil =>
      simp [h] at b
      obtain ⟨rfl,z,rfl⟩ := b
      exact ⟨[],s.data,by simp [move] at k ⊢; omega,by simp [append,move,h,z]⟩
    | cons y ys =>
      exact ⟨s.data ++ gap ++ l,u,by simp [move,gap,h,k,Nat.add_assoc],
        by simp only [append,move]; change s.data ++ gap ++ t.data = _; simp [b]⟩
  · simp [move,start,gap,j]

def shard (n : Nat) (x : Fragment) := Mir.shard n x.h

def bucket (n : Nat) (xs : List Fragment) (i : Nat) :=
  xs.filter (fun x => shard n x == i)

theorem stable_groups (n i : Nat) (gs : List (List Fragment)) :
    bucket n gs.flatten i = (gs.map (fun g => bucket n g i)).flatten :=
  List.filter_flatten

theorem partition (n : Nat) (xs : List Fragment) (ns : List Nat) (nodup : ns.Nodup)
    (cover : ∀ x ∈ xs, shard n x ∈ ns) : (ns.flatMap (bucket n xs)).Perm xs := by
  induction ns generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .refl _
    | cons x xs => exact False.elim (by simpa using cover x (by simp))
  | cons i ns ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    let rest := xs.filter (fun x => !(shard n x == i))
    have c : ∀ x ∈ rest, shard n x ∈ ns := by
      intro x hx
      obtain ⟨m,ne⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (cover x m)).resolve_left (by simpa using ne)
    have eq : ns.flatMap (bucket n xs) = ns.flatMap (bucket n rest) := by
      unfold List.flatMap
      congr 1
      apply List.map_congr_left
      intro k hk
      unfold bucket
      dsimp only [rest]
      rw [List.filter_filter]
      congr 2
      funext x
      by_cases h : shard n x = k
      · have ne : k ≠ i := by intro e; apply fresh; simpa [e] using hk
        simp [h,ne]
      · simp [h]
    rw [List.flatMap_cons,eq]
    exact (List.Perm.append_left _ (ih _ nd c)).trans (List.filter_append_perm _ _)

def combine (n : Nat) (xs : List Fragment) (s : Store) (i : Nat) :=
  append s (pool (bucket n xs i))

def finish (n : Nat) (xs : List Fragment) (pre : List Nat := []) :=
  (List.range n).foldl (combine n xs) ⟨pre,[]⟩

theorem complete (n : Nat) (hn : 0 < n) (xs : List Fragment) (pre : List Nat) :
    sound (finish n xs pre) ∧ ((finish n xs pre).entries.map Entry.fragment).Perm xs := by
  have run (ids : List Nat) (s : Store) (ok : sound s) :
      sound (ids.foldl (combine n xs) s) ∧
      (ids.foldl (combine n xs) s).entries.map Entry.fragment =
        s.entries.map Entry.fragment ++ ids.flatMap (bucket n xs) := by
    induction ids generalizing s with
    | nil => simp [ok]
    | cons i ids ih =>
      obtain ⟨h,e⟩ := local_pool (bucket n xs i)
      obtain ⟨p,q⟩ := ih _ (paste ok h)
      refine ⟨p,?_⟩
      rw [List.foldl_cons,combine,q,List.flatMap_cons]
      have lift (a : Nat) : Entry.fragment ∘ move a = Entry.fragment := rfl
      simp [append,lift,e]
  obtain ⟨p,q⟩ := run (List.range n) ⟨pre,[]⟩ (by simp [sound])
  refine ⟨p,?_⟩
  rw [finish,q]
  apply partition n xs _ (List.nodup_range)
  intro x _
  apply List.mem_range.mpr
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

/-- Packed local result before eager or deferred expansion. -/
theorem decode (off : Nat) (owner : Bool) (bound : off < 2^31) :
    Mir.word off owner < 2^32 ∧
    Mir.word off owner &&& (2^31-1) = off ∧
    (Mir.word off owner &&& 2^31 != 0) = owner := by
  have packed : Mir.word off owner = 2^31*owner.toNat + off := by
    rw [Nat.two_pow_add_eq_or_of_lt bound]
    apply Nat.eq_of_testBit_eq
    intro i
    cases owner <;> simp [Mir.word,Bool.or_comm]
  have high : Mir.word off owner &&& 2^31 = if owner then 2^31 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases eq : i = 31
    · subst i
      rw [Mir.word,Nat.testBit_or,Nat.testBit_lt_two_pow bound,Nat.testBit_two_pow_self]
      simp
    · have ne := Ne.symm eq
      rw [Nat.testBit_two_pow_of_ne ne]
      cases owner <;> simp only [Bool.and_false, Bool.false_eq_true, ite_false, ite_true,
        Nat.zero_testBit, Nat.testBit_two_pow_of_ne ne]
  rw [high,Nat.and_two_pow_sub_one_eq_mod,packed]
  cases owner <;> simp <;> omega

theorem expandable {s : Store} (ok : sound s) (bound : s.data.length ≤ 2^31)
    (r : Entry) (mem : r ∈ s.entries) (positive : 0 < r.fragment.bytes.length) :
    Mir.word r.pos r.owned < 2^32 ∧
    Mir.word r.pos r.owned &&& (2^31-1) = r.pos ∧
    (Mir.word r.pos r.owned &&& 2^31 != 0) = r.owned := by
  obtain ⟨l,u,e,h⟩ := (ok r mem).2.1
  rw [h,List.length_append,List.length_append] at bound
  exact decode _ _ (by omega)

end Relr.Dynamic.Shard.Pool
