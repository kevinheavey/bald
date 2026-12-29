import PeLinkRuntimeMemory
import PeLinkRuntimeSearch

/-! The resource directory: a tree of types, names and languages. -/
namespace PeLink
open CoreLink

/-- What names an entry: UTF-16 units or a number. -/
inductive ResourceId where
  | name (units : List Nat)
  | id (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Named entries come first. Windows searches one part or the other. -/
structure Level (α : Type) where
  named : Array (List Nat × α)
  numbered : Array (List Nat × α)
  deriving Repr, Inhabited

structure Resource where
  address : Nat
  size : Nat
  codePage : Nat
  deriving DecidableEq, Repr, Inhabited

abbrev Resources := Level (Level (Level Resource))

namespace Level

def entries (l : Level α) : List (ResourceId × α) :=
  l.named.toList.map (fun e => (.name e.1,e.2)) ++ l.numbered.toList.map (fun e => (.id e.1.head!,e.2))

private def side [Inhabited α] (xs : Array (List Nat × α)) (key : List Nat) (i : Nat) : Ordering :=
  if key = xs[i]!.1 then .eq else if key < xs[i]!.1 then .lt else .gt

private def pick [Inhabited α] (xs : Array (List Nat × α)) (key : List Nat) : Option α :=
  (search (side xs key) 0 xs.size).map fun i => xs[i]!.2

/-- Find an entry as Windows does. -/
def get? [Inhabited α] (l : Level α) : ResourceId → Option α
  | .name s => pick l.named s
  | .id n => pick l.numbered [n]

/-- Both parts are sorted, and no name repeats. -/
def sorted [Inhabited α] (l : Level α) : Bool :=
  adjacent (fun a b => a.1 < b.1) l.named && adjacent (fun a b => a.1 < b.1) l.numbered &&
    l.numbered.all fun e => e.1.length == 1

private theorem pick_exact [Inhabited α] {xs : Array (List Nat × α)}
    (h : adjacent (fun a b => decide (a.1 < b.1)) xs = true) {key : List Nat} {x : α} :
    pick xs key = some x ↔ (key,x) ∈ xs := by
  have order : Ordered (side xs key) xs.size := by
    intro i j lt hj
    have := adjacent_all (by simp only [decide_eq_true_eq]; exact fun _ _ _ => List.lt_trans) h i j lt hj
    simp only [decide_eq_true_eq] at this
    simp only [side]
    by_cases a : key < xs[j]!.1
    · refine .inr ?_
      rw [ite_eq_right (fun e => List.lt_irrefl _ (e ▸ a)),ite_eq_left a]
    · refine .inl ?_
      have after : xs[i]!.1 < key := by
        rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp a) with b | b
        · exact List.lt_trans this b
        · exact b ▸ this
      rw [ite_eq_right (fun e => List.lt_irrefl _ (e ▸ after)),ite_eq_right (fun b => List.lt_irrefl _ (List.lt_trans after b))]
  have hit (i : Nat) : side xs key i = .eq ↔ key = xs[i]!.1 := by
    simp only [side]
    split
    · simp [*]
    · split <;> simp [*]
  simp only [pick,Option.map_eq_some_iff,search_exact order,hit,Array.mem_iff_getElem]
  constructor
  · rintro ⟨i,⟨hi,rfl⟩,rfl⟩; exact ⟨i,hi,by simp [hi]⟩
  · rintro ⟨i,hi,e⟩; exact ⟨i,⟨hi,by simp [hi,e]⟩,by simp [hi,e]⟩

/-- The search finds exactly the entries of a sorted directory. -/
theorem get_exact [Inhabited α] {l : Level α} (h : l.sorted = true) {key : ResourceId} {x : α} :
    l.get? key = some x ↔ (key,x) ∈ l.entries := by
  simp only [sorted,Bool.and_eq_true] at h
  obtain ⟨⟨named,numbered⟩,one⟩ := h
  have one := Array.all_eq_true'.mp one
  cases key with
  | name s => simp [get?,entries,pick_exact named]
  | id n =>
    simp only [get?,entries,pick_exact numbered,List.mem_append,List.mem_map,Prod.mk.injEq,reduceCtorEq,false_and,
      and_false,exists_const,false_or,ResourceId.id.injEq,Array.mem_toList_iff]
    constructor
    · intro mem; exact ⟨_,mem,rfl,rfl⟩
    · rintro ⟨⟨k,y⟩,mem,rfl,rfl⟩
      have := one _ mem
      simp only [beq_iff_eq,List.length_eq_one_iff] at this
      obtain ⟨n,rfl⟩ := this
      exact mem

end Level

section
variable (m : Memory) (a size : Nat)

/-- A field inside the resource directory, at an offset. -/
private def inside (p n : Nat) : Result Nat := do
  require (p+n ≤ size) "resource directory entry points outside the directory"
  m.number (a+p) n

/-- A directory at an offset. Its entries must all be directories, or all
be resources. -/
private def level (p : Nat) (deeper : Bool) (child : Nat → Result α) : Result (Level α) := do
  let named ← inside m a size (p+12) 2
  let numbered ← inside m a size (p+14) 2
  let entry := fun i => do
    let key ← inside m a size (p+16+8*i) 4
    let data ← inside m a size (p+20+8*i) 4
    require (data.testBit 31 == deeper) "resource tree does not have three levels"
    let key ← if i < named then do
        require (key.testBit 31) "named resource entry without a name"
        let s := key%2^31
        (List.range (← inside m a size s 2)).mapM fun j => inside m a size (s+2+2*j) 2
      else do
        require (key < 65536) "invalid resource number"
        pure [key]
    return (key,← child (data%2^31))
  let all := (← (List.range (named+numbered)).mapM entry).toArray
  return ⟨all.extract 0 named,all.extract named all.size⟩

private def resource (p : Nat) : Result Resource := do
  require ((← inside m a size (p+12) 4) == 0) "invalid resource"
  return ⟨← inside m a size p 4,← inside m a size (p+4) 4,← inside m a size (p+8) 4⟩
end

/-- The resource directory of `size` bytes at `a`. -/
def Memory.resourcesAt (m : Memory) (a size : Nat) : Result Resources :=
  level m a size 0 true fun p => level m a size p true fun p => level m a size p false (resource m a size)

/-! ## Reading what is there -/

/-- The first word of an entry, for a string or a number. -/
def Memory.Key (m : Memory) (a size p : Nat) : ResourceId → Prop
  | .name units => ∃ s < 2^31, p+4 ≤ size ∧ m.number (a+p) 4 = .ok (s+2^31) ∧ s+2+2*units.length ≤ size ∧ m.number (a+s) 2 = .ok units.length ∧
      ∀ (j : Nat) u, units[j]? = some u → m.number (a+(s+2+2*j)) 2 = .ok u
  | .id n => n < 65536 ∧ p+4 ≤ size ∧ m.number (a+p) 4 = .ok n

/-- The directory at `p` has these entries. The strings are the first `n`. `child` says what is at the offset of an entry. -/
structure Memory.LevelAt (m : Memory) (a size p : Nat) (deeper : Bool) (n : Nat) (entries : List (ResourceId × α)) (child : Nat → α → Prop) : Prop where
  room : p+16 ≤ size
  named : m.number (a+(p+12)) 2 = .ok n
  numbered : m.number (a+(p+14)) 2 = .ok (entries.length-n)
  few : n ≤ entries.length
  order : ∀ (i : Nat) e, entries[i]? = some e → (i < n ↔ ∃ u, e.1 = .name u)
  each : ∀ (i : Nat) e, entries[i]? = some e → m.Key a size (p+16+8*i) e.1 ∧ ∃ c < 2^31, p+24+8*i ≤ size ∧
    m.number (a+(p+20+8*i)) 4 = .ok (c+if deeper then 2^31 else 0) ∧ child c e.2

/-- The entries as the reader gives them. -/
def Level.of (n : Nat) (entries : List (ResourceId × α)) : Level α :=
  let all := (entries.map fun e => ((match e.1 with | .name u => u | .id k => [k]),e.2)).toArray
  ⟨all.extract 0 n,all.extract n all.size⟩

private theorem inside_ok {m : Memory} {a size p n v : Nat} (room : p+n ≤ size) (h : m.number (a+p) n = .ok v) : inside m a size p n = .ok v := by
  unfold inside require
  simp [room,h]; rfl

private theorem mapM_range {f : Nat → Result β} {ys : List β} (h : ∀ (i : Nat) y, ys[i]? = some y → f i = .ok y) : (List.range ys.length).mapM f = .ok ys := by
  have main : ∀ n k, k+n = ys.length → (List.range' k n).mapM f = .ok (ys.drop k) := by
    intro n
    induction n with
    | zero => intro k e; rw [List.drop_eq_nil_of_le (by omega)]; rfl
    | succ n ih =>
      intro k e
      have lt : k < ys.length := by omega
      rw [List.range'_succ,List.mapM_cons,h k _ (List.getElem?_eq_getElem lt),ih (k+1) (by omega),List.drop_eq_getElem_cons lt]
      rfl
  rw [List.range_eq_range']
  exact main ys.length 0 (by omega)

private theorem marked {c : Nat} (small : c < 2^31) : (c+2^31).testBit 31 = true ∧ (c+2^31)%2^31 = c := by
  simp only [Nat.reducePow] at small ⊢
  refine ⟨?_,by omega⟩
  rw [Nat.testBit_eq_decide_div_mod_eq,show (2:Nat)^31 = 2147483648 from rfl]
  simp only [decide_eq_true_eq]; omega

private theorem plain {c : Nat} (small : c < 2^31) : c.testBit 31 = false ∧ c%2^31 = c := ⟨Nat.testBit_lt_two_pow small,Nat.mod_eq_of_lt small⟩

private theorem ok_bind (x : α) (f : α → Result β) : ((.ok x : Result α) >>= f) = f x := rfl

private theorem yes {b : Bool} {reason : String} (h : b = true) : require b reason = .ok () := by unfold require; rw [h]; rfl

private theorem level_ok {m : Memory} {a size p n : Nat} {deeper : Bool} {entries : List (ResourceId × α)} {child : Nat → α → Prop} {f : Nat → Result α}
    (h : m.LevelAt a size p deeper n entries child) (below : ∀ c x, child c x → f c = .ok x) : level m a size p deeper f = .ok (.of n entries) := by
  have room := h.room
  unfold level
  rw [inside_ok (by omega) h.named,ok_bind,inside_ok (by omega) h.numbered,ok_bind]
  dsimp only
  have len : n+(entries.length-n) = (entries.map fun e => ((match e.1 with | .name u => u | .id k => [k]),e.2)).length := by have := h.few; simp only [List.length_map]; omega
  rw [len,mapM_range fun i y hy => ?_]
  · rfl
  · rw [List.getElem?_map] at hy
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨key,c,small,far,lead,ch⟩ := h.each i e he
    have order := h.order i e he
    obtain ⟨id,x⟩ := e
    have bit : (c+if deeper then 2^31 else 0).testBit 31 = deeper ∧ (c+if deeper then 2^31 else 0)%2^31 = c := by
      cases deeper with
      | true => exact marked small
      | false => exact plain small
    generalize (c+if deeper then 2^31 else 0) = w at bit lead
    cases id with
    | name u =>
      obtain ⟨s,ss,r,w1,all,count,units⟩ := key
      have first : i < n := order.mpr ⟨u,rfl⟩
      obtain ⟨sb,sm⟩ := marked ss
      generalize s+2^31 = z at w1 sb sm
      rw [inside_ok (by omega) w1,ok_bind,inside_ok (by omega) lead,ok_bind,bit.1,bit.2,yes (beq_self_eq_true _),ok_bind,ite_eq_left first,sb,sm,yes rfl,ok_bind,
        inside_ok (by omega) count,ok_bind,mapM_range fun j u hj => inside_ok (by have := (List.getElem?_eq_some_iff.mp hj).1; omega) (units j u hj),ok_bind,below c x ch,ok_bind]
      rfl
    | id k =>
      obtain ⟨small',r,w1⟩ := key
      have last : ¬ i < n := fun lt => by obtain ⟨_,e⟩ := order.mp lt; cases e
      rw [inside_ok (by omega) w1,ok_bind,inside_ok (by omega) lead,ok_bind,bit.1,bit.2,yes (beq_self_eq_true _),ok_bind,ite_eq_right last,yes (decide_eq_true small'),ok_bind,below c x ch]
      rfl

/-- The entry of the data at `p`. -/
structure Memory.LeafAt (m : Memory) (a size p : Nat) (r : Resource) : Prop where
  room : p+16 ≤ size
  address : m.number (a+p) 4 = .ok r.address
  length : m.number (a+(p+4)) 4 = .ok r.size
  page : m.number (a+(p+8)) 4 = .ok r.codePage
  zero : m.number (a+(p+12)) 4 = .ok 0

private theorem resource_ok {m : Memory} {a size p : Nat} {r : Resource} (h : m.LeafAt a size p r) : resource m a size p = .ok r := by
  have room := h.room
  unfold resource
  rw [inside_ok (by omega) h.zero,inside_ok (by omega) h.address,inside_ok (by omega) h.length,inside_ok (by omega) h.page]
  rfl

/-- A directory that is there, with what is in its entries. Each level has the number of its strings beside it. -/
def Memory.TreeAt (m : Memory) (a size n : Nat) (tree : List (ResourceId × Nat × List (ResourceId × List (ResourceId × Resource)))) : Prop :=
  m.LevelAt a size 0 true n tree fun c t => m.LevelAt a size c true t.1 t.2 fun c t => m.LevelAt a size c false 0 t fun c r => m.LeafAt a size c r

def treeOf (n : Nat) (tree : List (ResourceId × Nat × List (ResourceId × List (ResourceId × Resource)))) : Resources :=
  .of n (tree.map fun t => (t.1,.of t.2.1 (t.2.2.map fun t => (t.1,.of 0 t.2))))

private theorem LevelAt.map {m : Memory} {a size p n : Nat} {deeper : Bool} {entries : List (ResourceId × α)} {child : Nat → α → Prop} {child' : Nat → β → Prop} (f : α → β)
    (h : m.LevelAt a size p deeper n entries child) (g : ∀ c x, child c x → child' c (f x)) : m.LevelAt a size p deeper n (entries.map fun e => (e.1,f e.2)) child' where
  room := h.room
  named := h.named
  numbered := by rw [List.length_map]; exact h.numbered
  few := by rw [List.length_map]; exact h.few
  order := fun i e he => by
    rw [List.getElem?_map] at he
    obtain ⟨e',he',rfl⟩ := Option.map_eq_some_iff.mp he
    exact h.order i e' he'
  each := fun i e he => by
    rw [List.getElem?_map] at he
    obtain ⟨e',he',rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨key,c,a,b,d,ch⟩ := h.each i e' he'
    exact ⟨key,c,a,b,d,g c _ ch⟩

/-- **Windows reads the tree that is there.** -/
theorem Memory.resourcesAt_ok {m : Memory} {a size n : Nat} {tree : List (ResourceId × Nat × List (ResourceId × List (ResourceId × Resource)))}
    (h : m.TreeAt a size n tree) : m.resourcesAt a size = .ok (treeOf n tree) := by
  unfold Memory.resourcesAt treeOf
  refine level_ok (LevelAt.map (fun t => .of t.1 (t.2.map fun t => (t.1,.of 0 t.2))) h (child' := fun c y =>
    level m a size c true (fun p => level m a size p false (resource m a size)) = .ok y) fun c t ht => ?_) fun _ _ h => h
  refine level_ok (LevelAt.map (fun t => .of 0 t) ht (child' := fun c y => level m a size c false (resource m a size) = .ok y) fun c t ht => ?_) fun _ _ h => h
  exact level_ok ht fun _ _ h => resource_ok h

/-- The entries are those that are there, in their order. -/
theorem Level.entries_of {n : Nat} {entries : List (ResourceId × α)}
    (order : ∀ (i : Nat) e, entries[i]? = some e → (i < n ↔ ∃ u, e.1 = .name u)) : (Level.of n entries).entries = entries := by
  unfold Level.of Level.entries
  simp only [Array.toList_extract,List.extract_eq_take_drop,List.size_toArray,List.length_map,Nat.sub_zero,List.drop_zero]
  refine Eq.trans ?_ (List.take_append_drop n entries)
  congr 1
  · apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map,List.getElem?_take]
    split
    · rename_i lt
      cases he : entries[i]? with
      | none => rfl
      | some e =>
        obtain ⟨u,hu⟩ := (order i e he).mp lt
        obtain ⟨id,x⟩ := e
        simp only at hu
        subst hu
        rfl
    · rfl
  · rw [List.take_of_length_le (by simp)]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map,List.getElem?_drop]
    cases he : entries[n+i]? with
    | none => rfl
    | some e =>
      obtain ⟨id,x⟩ := e
      cases id with
      | name u => exact absurd ((order _ _ he).mpr ⟨u,rfl⟩) (by omega)
      | id k => rfl

/-! ## What was read -/

/-- The directory at `p` says these entries, in this order. `child` says what is at the offset of each. -/
structure Memory.Says (m : Memory) (a p : Nat) (deeper : Bool) (entries : List (ResourceId × α)) (child : Nat → α → Prop) : Prop where
  count : ∃ n k, m.number (a+(p+12)) 2 = .ok n ∧ m.number (a+(p+14)) 2 = .ok k ∧ entries.length = n+k
  each : ∀ (i : Nat) e, entries[i]? = some e → ∃ w v, m.number (a+(p+16+8*i)) 4 = .ok w ∧ m.number (a+(p+20+8*i)) 4 = .ok v ∧ v.testBit 31 = deeper ∧ child (v%2^31) e.2 ∧
    match e.1 with
    | .id n => w = n ∧ n < 65536
    | .name units => w.testBit 31 = true ∧ m.number (a+w%2^31) 2 = .ok units.length ∧ ∀ (j : Nat) u, units[j]? = some u → m.number (a+(w%2^31+2+2*j)) 2 = .ok u

theorem Memory.Says.mono {m : Memory} {a p : Nat} {deeper : Bool} {entries : List (ResourceId × α)} {child child' : Nat → α → Prop} (h : m.Says a p deeper entries child)
    (g : ∀ c x, child c x → child' c x) : m.Says a p deeper entries child' :=
  ⟨h.count,fun i e he => let ⟨w,v,a,b,c,d,f⟩ := h.each i e he; ⟨w,v,a,b,c,g _ _ d,f⟩⟩

private theorem inside_says {m : Memory} {a size p n v : Nat} (h : inside m a size p n = .ok v) : m.number (a+p) n = .ok v := by
  unfold inside at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  exact h

private theorem mapM_says {f : β → Result γ} : ∀ {xs : List β} {ys : List γ}, xs.mapM f = .ok ys → ys.length = xs.length ∧ ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → f x = .ok y
  | [],ys,h => by rw [List.mapM_nil] at h; cases h; simp
  | x :: xs,ys,h => by
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    obtain ⟨ys',hys,h⟩ := bind_ok.mp h
    cases h
    obtain ⟨len,all⟩ := mapM_says hys
    refine ⟨by simp [len],fun i a b ha hb => ?_⟩
    cases i with
    | zero => simp at ha hb; subst ha; subst hb; exact hy
    | succ i => exact all i a b (by simpa using ha) (by simpa using hb)

private theorem level_says {m : Memory} {a size p : Nat} {deeper : Bool} {f : Nat → Result α} {l : Level α} (h : level m a size p deeper f = .ok l) :
    m.Says a p deeper l.entries fun c x => f c = .ok x := by
  unfold level at h
  obtain ⟨n,hn,h⟩ := bind_ok.mp h
  obtain ⟨k,hk,h⟩ := bind_ok.mp h
  obtain ⟨ys,hys,h⟩ := bind_ok.mp h
  obtain ⟨len,all⟩ := mapM_says hys
  rw [List.length_range] at len
  cases h
  have entries : (⟨ys.toArray.extract 0 n,ys.toArray.extract n ys.toArray.size⟩ : Level α).entries =
      (ys.take n).map (fun e => (.name e.1,e.2)) ++ (ys.drop n).map (fun e => (.id e.1.head!,e.2)) := by
    unfold Level.entries
    simp only [Array.toList_extract,List.extract_eq_take_drop,List.size_toArray,Nat.sub_zero,List.drop_zero]
    rw [List.take_of_length_le (l := ys.drop n) (by simp)]
  rw [entries]
  refine ⟨⟨n,k,inside_says hn,inside_says hk,by simp; omega⟩,fun i e he => ?_⟩
  have lt : i < n+k := by have := (List.getElem?_eq_some_iff.mp he).1; simp at this; omega
  obtain ⟨y,hy⟩ : ∃ y, ys[i]? = some y := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have run := all i i y (by simp [lt]) hy
  obtain ⟨w,hw,run⟩ := bind_ok.mp run
  obtain ⟨v,hv,run⟩ := bind_ok.mp run
  obtain ⟨_,bit,run⟩ := bind_ok.mp run
  have bit : v.testBit 31 = deeper := by simpa [require_ok] using bit
  by_cases first : i < n
  · rw [List.getElem?_append_left (by simp; omega),List.getElem?_map,List.getElem?_take,ite_eq_left first,hy] at he
    cases he
    rw [ite_eq_left first] at run
    obtain ⟨_,named,run⟩ := bind_ok.mp run
    obtain ⟨c,hc,run⟩ := bind_ok.mp run
    obtain ⟨key,hkey,run⟩ := bind_ok.mp run
    obtain ⟨x,hx,run⟩ := bind_ok.mp run
    cases run
    obtain ⟨len,units⟩ := mapM_says hkey
    rw [List.length_range] at len
    exact ⟨w,v,inside_says hw,inside_says hv,bit,hx,by simpa [require_ok] using named,by rw [len]; exact inside_says hc,fun j u hj =>
      inside_says (units j j u (List.getElem?_range (by have : j < key.length := (List.getElem?_eq_some_iff.mp hj).1; omega)) hj)⟩
  · rw [List.getElem?_append_right (by simp; omega),List.getElem?_map,List.getElem?_drop] at he
    have : n+(i-(List.map (fun e => (ResourceId.name e.1,e.2)) (List.take n ys)).length) = i := by simp; omega
    rw [this,hy] at he
    cases he
    rw [ite_eq_right first] at run
    obtain ⟨_,small,run⟩ := bind_ok.mp run
    obtain ⟨_,single,run⟩ := bind_ok.mp run
    cases single
    obtain ⟨x,hx,run⟩ := bind_ok.mp run
    cases run
    exact ⟨w,v,inside_says hw,inside_says hv,bit,hx,rfl,by simp [require_ok] at small; exact small⟩

/-- **What Windows found is what the directories say.** -/
theorem Memory.resourcesAt_says {m : Memory} {a size : Nat} {t : Resources} (h : m.resourcesAt a size = .ok t) :
    m.Says a 0 true t.entries fun c y => m.Says a c true y.entries fun c z => m.Says a c false z.entries fun c r =>
      m.number (a+c) 4 = .ok r.address ∧ m.number (a+(c+4)) 4 = .ok r.size ∧ m.number (a+(c+8)) 4 = .ok r.codePage := by
  refine (level_says h).mono fun c y h => (level_says h).mono fun c z h => (level_says h).mono fun c r h => ?_
  unfold resource at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨x,hx,h⟩ := bind_ok.mp h
  obtain ⟨y,hy,h⟩ := bind_ok.mp h
  obtain ⟨z,hz,h⟩ := bind_ok.mp h
  cases h
  exact ⟨inside_says hx,inside_says hy,inside_says hz⟩

/-- What the resource directory means. -/
structure ResourceFacts (m : Memory) (a size : Nat) (t : Resources) : Prop where
  read : m.resourcesAt a size = .ok t
  types : t.sorted = true
  names : ∀ e ∈ t.entries, e.2.sorted = true
  languages : ∀ e ∈ t.entries, ∀ f ∈ e.2.entries, f.2.sorted = true
  data : ∀ e ∈ t.entries, ∀ f ∈ e.2.entries, ∀ g ∈ f.2.entries,
    g.2.size = 0 ∨ m.mapped g.2.address g.2.size = true

def Memory.checkResourcesAt (m : Memory) (a size : Nat) : Result Resources := do
  let t ← m.resourcesAt a size
  require (t.sorted && t.entries.all fun e => e.2.sorted && e.2.entries.all fun f => f.2.sorted)
    "unordered resource directory"
  require (t.entries.all fun e => e.2.entries.all fun f => f.2.entries.all fun g =>
    g.2.size == 0 || m.mapped g.2.address g.2.size) "unmapped resource"
  return t

theorem Memory.checkResourcesAt_sound {m : Memory} {a size : Nat} {t : Resources}
    (h : m.checkResourcesAt a size = .ok t) : ResourceFacts m a size t := by
  obtain ⟨_,read,h⟩ := bind_ok.mp h
  obtain ⟨_,sorted,h⟩ := bind_ok.mp h
  obtain ⟨_,data,h⟩ := bind_ok.mp h
  cases h
  simp only [require_ok,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,beq_iff_eq] at sorted data
  exact ⟨read,sorted.1,fun e he => (sorted.2 e he).1,fun e he => (sorted.2 e he).2,data⟩

def Memory.checkResources (m : Memory) : Result (Option Resources) :=
  match m.directory 2 with
  | none => .ok none
  | some (a,n) => return some (← m.checkResourcesAt a n)

/-- Find a resource by type, name and language. -/
def Level.find (t : Resources) (type name language : ResourceId) : Option Resource := do
  (← (← t.get? type).get? name).get? language

/-- The three searches find a resource exactly if the tree lists it there. -/
theorem ResourceFacts.find_exact {m : Memory} {a size : Nat} {t : Resources} (h : ResourceFacts m a size t)
    {type name language : ResourceId} {r : Resource} : t.find type name language = some r ↔
      ∃ names, (type,names) ∈ t.entries ∧ ∃ languages, (name,languages) ∈ names.entries ∧
        (language,r) ∈ languages.entries := by
  simp only [Level.find,Option.bind_eq_bind,Option.bind_eq_some_iff,Level.get_exact h.types]
  constructor
  · rintro ⟨names,ht,languages,hn,hl⟩
    have hn := (Level.get_exact (h.names _ ht)).mp hn
    exact ⟨names,ht,languages,hn,(Level.get_exact (h.languages _ ht _ hn)).mp hl⟩
  · rintro ⟨names,ht,languages,hn,hl⟩
    exact ⟨names,ht,languages,(Level.get_exact (h.names _ ht)).mpr hn,
      (Level.get_exact (h.languages _ ht _ hn)).mpr hl⟩

end PeLink
