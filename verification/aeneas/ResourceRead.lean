import ResourceFill
import PeLinkMeaning

/-! Windows reads the tree that Bald writes, once the linker has put it into an image. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore ResourceSteps ResourceDirs ResourceTypes ResourceFill
open PeLink
namespace ResourceRead

/-- The image has the tree at `a`. The linker adds `a` to the words that `relocations` names. -/
structure Placed (m : Memory) (a : Nat) (out : List Std.U8) (relocations : List Nat) : Prop where
  same : ∀ p n, p+n ≤ out.length → (∀ r ∈ relocations, p+n ≤ r ∨ r+4 ≤ p) → m.number (a+p) n = .ok (num out p n)
  moved : ∀ r ∈ relocations, m.number (a+r) 4 = .ok (num out r 4+a)

def idOf : names.Name → ResourceId
  | .Id id => .id id.val
  | .String cs => .name (cs.val.map (·.val))

/-- What the format can hold, and what the order of the entries has to be. -/
structure Fit (ts : List tree.Typed) : Prop where
  types : ∀ i y, ts[i]? = some y → (i < strings ts (·.name) ↔ isText y.name = true) ∧ ∀ id, y.name = .Id id → id.val < 65536
  names : ∀ y ∈ ts, ∀ j n, y.names.val[j]? = some n → (j < strings y.names.val (·.name) ↔ isText n.name = true) ∧ ∀ id, n.name = .Id id → id.val < 65536
  languages : ∀ y ∈ ts, ∀ n ∈ y.names.val, ∀ l ∈ n.leaves.val, l.language.val < 65536

/-- A resource as a program finds it. -/
def stocked (pages : Bool) (y : tree.Typed) (n : tree.Named) (l : tree.Leaf) : Meaning.Stocked :=
  ⟨⟨idOf y.name,idOf n.name,.id l.language.val⟩,if pages then l.codepage.val else 0,l.data.val.map fun b => b.val.toUInt8⟩

variable {m : Memory} {a : Nat} {s : State} {relocations : List Nat}

private theorem free {pages : Bool} {types : List tree.Typed} (c : Complete s types pages relocations) {p n : Nat} (own : ∀ b, p ≤ b → b < p+n → s.own b = none) (pos : 0 < n) :
    ∀ r ∈ relocations, p+n ≤ r ∨ r+4 ≤ p := by
  intro r mem
  obtain ⟨i,j,k,w⟩ := c.words r mem
  by_contra h
  have h : r < p+n ∧ p < r+4 := by omega
  have := own (max p r) (by omega) (by omega)
  rw [w.own (max p r) (by omega) (by omega)] at this
  cases this

private theorem reads {pages : Bool} {types : List tree.Typed} (c : Complete s types pages relocations) (h : Placed m a s.out relocations) {p n v : Nat} (pos : 0 < n) (holds : Holds s p n v) :
    m.number (a+p) n = .ok v := by
  have value := holds.num
  have room := holds.room
  obtain ⟨x,has,len,_⟩ := holds
  rw [h.same p n room (free c (by rw [← len]; exact has.own) pos),value]

private theorem num16 (x : Std.U16) : Stub.unsigned (le16 x) = x.val := LeFields.value16 x

private theorem unit_at {cs : List Std.U16} {i : Nat} (lt : i < cs.length) : ((units cs).drop (2*i)).take 2 = le16 cs[i] := by
  induction cs generalizing i with
  | nil => simp at lt
  | cons c cs ih =>
    have two := le16_length c
    cases i with
    | zero => simp [units,two]
    | succ i =>
      have : (units (c :: cs)).drop (2*(i+1)) = (units cs).drop (2*i) := by
        change (le16 c ++ units cs).drop _ = _
        rw [List.drop_append,List.drop_eq_nil_of_le (by omega),two]; simp; congr 1
      rw [this,ih (by simpa using lt)]; rfl

private theorem has_part {p : Nat} {x : List Std.U8} (h : Has s p x) (k n : Nat) (room : k+n ≤ x.length) : Has s (p+k) ((x.drop k).take n) := by
  have r := h.room
  have len : ((x.drop k).take n).length = n := by simp; omega
  refine ⟨by omega,fun b lo hi => h.own b (by omega) (by omega),fun i lt => ?_⟩
  rw [len] at lt
  rw [Nat.add_assoc,h.same (k+i) (by omega),List.getElem?_take,ite_eq_left lt,List.getElem?_drop]

private theorem key_ok {pages : Bool} {types : List tree.Typed} (c : Complete s types pages relocations) (h : Placed m a s.out relocations) {p : Nat} {n : names.Name}
    (sp : Spelled s p n) (small : ∀ id, n = .Id id → id.val < 65536) : m.Key a s.out.length p (idOf n) := by
  cases n with
  | Id id => exact ⟨small id rfl,Holds.room sp,reads c h (by omega) sp⟩
  | String cs =>
    obtain ⟨q,lt,w,count,has⟩ := sp
    have room := has.room
    rw [units_length] at room
    refine ⟨q,lt,w.room,reads c h (by omega) w,by simpa using room,by simpa using reads c h (by omega) count,fun j u hj => ?_⟩
    rw [List.getElem?_map] at hj
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hx
    have part := has_part has (2*j) 2 (by rw [units_length]; omega)
    rw [unit_at lt] at part
    exact reads c h (by omega) ⟨_,part,le16_length _,num16 _⟩

/-- The data of a leaf are at an address of the image. -/
private def DataAt (m : Memory) (data : List Std.U8) (address : Nat) : Prop := ∀ i b, data[i]? = some b → m.number (address+i) 1 = .ok b.val

private theorem leaf_ok {pages : Bool} {types : List tree.Typed} (c : Complete s types pages relocations) (h : Placed m a s.out relocations) {l : tree.Leaf} {at_ p : Nat} {t : Tag}
    (e : Entered s pages l at_ p) (mem : p ∈ relocations) (f : Filled s p l.data.val t) :
    ∃ address, m.LeafAt a s.out.length p ⟨address,l.data.val.length,if pages then l.codepage.val else 0⟩ ∧ DataAt m l.data.val address := by
  obtain ⟨q,⟨w,rfl,keeps⟩,has⟩ := f
  have word : num s.out p 4 = w.val := by
    have : (s.out.drop p).take 4 = le32 w := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take,List.getElem?_drop]
      split
      · exact keeps.same i (by simpa using by assumption)
      · rw [List.getElem?_eq_none (by simp; omega)]
    unfold num
    rw [this]
    exact LeFields.value32 w
  refine ⟨w.val+a,⟨by have := e.zero.room; omega,by rw [h.moved p mem,word],reads c h (by omega) e.size,reads c h (by omega) e.page,reads c h (by omega) e.zero⟩,fun i b hb => ?_⟩
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have part := has_part has i 1 (by omega)
  rw [show w.val+a+i = a+(w.val+i) by omega]
  refine reads c h (by omega) ⟨_,part,by simp; omega,?_⟩
  rw [show (l.data.val.drop i).take 1 = [l.data.val[i]] by rw [List.drop_eq_getElem_cons lt]; rfl]
  simp [Stub.unsigned]

/-- The tree in the words of the reader. `address` has the place of the data. -/
private def shape (pages : Bool) (address : Nat → Nat → Nat → Nat) (types : List tree.Typed) : List (ResourceId × Nat × List (ResourceId × List (ResourceId × Resource))) :=
  types.mapIdx fun i y => (idOf y.name,strings y.names.val (·.name),y.names.val.mapIdx fun j n => (idOf n.name,n.leaves.val.mapIdx fun k l =>
    (.id l.language.val,⟨address i j k,l.data.val.length,if pages then l.codepage.val else 0⟩)))

private theorem is_name (n : names.Name) : isText n = true ↔ ∃ u, idOf n = .name u := by cases n <;> simp [isText,idOf]

private theorem shape_ok {pages : Bool} {types : List tree.Typed} (c : Complete s types pages relocations) (h : Placed m a s.out relocations) (fit : Fit types) :
    ∃ address, m.TreeAt a s.out.length (strings types (·.name)) (shape pages address types) ∧
      ∀ (i j k : Nat) y n l, types[i]? = some y → y.names.val[j]? = some n → n.leaves.val[k]? = some l → DataAt m l.data.val (address i j k) := by
  -- Where everything is.
  have all : ∀ i, ∃ (d : Nat) (e : Nat → Nat) (p q : Nat → Nat → Nat), ∀ y, types[i]? = some y → Spelled s (16+8*i) y.name ∧ d < 2^31 ∧ Holds s (16+8*i+4) 4 (d+2^31) ∧
      Counted s d y.names.val (·.name) ∧ ∀ (j : Nat) n, y.names.val[j]? = some n → Spelled s (d+16+8*j) n.name ∧ e j < 2^31 ∧ Holds s (d+16+8*j+4) 4 (e j+2^31) ∧ Holds s (e j+12) 2 0 ∧
        Holds s (e j+14) 2 n.leaves.val.length ∧ ∀ (k : Nat) l, n.leaves.val[k]? = some l → Entered s pages l (e j+16+8*k) (p j k) ∧
          m.LeafAt a s.out.length (p j k) ⟨q j k,l.data.val.length,if pages then l.codepage.val else 0⟩ ∧ DataAt m l.data.val (q j k) := by
    intro i
    cases hy : types[i]? with
    | none => exact ⟨0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun y h => by cases h⟩
    | some y =>
      obtain ⟨sp,d,small,lead,count,names_⟩ := c.types i y hy
      have inner : ∀ j, ∃ (e : Nat) (p q : Nat → Nat), ∀ n, y.names.val[j]? = some n → Spelled s (d+16+8*j) n.name ∧ e < 2^31 ∧ Holds s (d+16+8*j+4) 4 (e+2^31) ∧ Holds s (e+12) 2 0 ∧
          Holds s (e+14) 2 n.leaves.val.length ∧ ∀ (k : Nat) l, n.leaves.val[k]? = some l → Entered s pages l (e+16+8*k) (p k) ∧
            m.LeafAt a s.out.length (p k) ⟨q k,l.data.val.length,if pages then l.codepage.val else 0⟩ ∧ DataAt m l.data.val (q k) := by
        intro j
        cases hn : y.names.val[j]? with
        | none => exact ⟨0,fun _ => 0,fun _ => 0,fun n h => by cases h⟩
        | some n =>
          obtain ⟨sp,e,small,lead,zero,count,leaves_⟩ := names_ j n hn
          have last : ∀ k, ∃ p q, ∀ l, n.leaves.val[k]? = some l → Entered s pages l (e+16+8*k) p ∧
              m.LeafAt a s.out.length p ⟨q,l.data.val.length,if pages then l.codepage.val else 0⟩ ∧ DataAt m l.data.val q := by
            intro k
            cases hl : n.leaves.val[k]? with
            | none => exact ⟨0,0,fun l h => by cases h⟩
            | some l =>
              obtain ⟨p,entered,mem,filled⟩ := leaves_ k l hl
              obtain ⟨q,at_,data⟩ := leaf_ok c h entered mem filled
              exact ⟨p,q,fun l' e => by cases e; exact ⟨entered,at_,data⟩⟩
          choose p q hpq using last
          exact ⟨e,p,q,fun n' e' => by cases e'; exact ⟨sp,small,lead,zero,count,hpq⟩⟩
      choose e p q hq using inner
      exact ⟨d,e,p,q,fun y' e' => by cases e'; exact ⟨sp,small,lead,count,hq⟩⟩
  choose d e p q all using all
  have read : ∀ {p n v}, 0 < n → Holds s p n v → m.number (a+p) n = .ok v := fun pos h' => reads c h pos h'
  refine ⟨q,?_,fun i j k y n l hy hn hl => (((all i y hy).2.2.2.2 j n hn).2.2.2.2.2 k l hl).2.2⟩
  have le : ∀ {α : Type} (xs : List α) f, strings xs f ≤ xs.length := fun xs f => List.countP_le_length
  refine ⟨by have := c.counted.2.room; omega,read (by omega) c.counted.1,by simpa [shape] using read (by omega) c.counted.2,by simpa [shape] using le _ _,fun i t ht => ?_,fun i t ht => ?_⟩
  all_goals
    unfold shape at ht
    rw [List.getElem?_mapIdx] at ht
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp ht
  · exact (fit.types i y hy).1.trans (is_name _)
  · obtain ⟨sp,small,lead,count,names_⟩ := all i y hy
    refine ⟨by simpa using key_ok c h sp (fit.types i y hy).2,d i,small,by have := lead.room; omega,by rw [show 0+20+8*i = 16+8*i+4 by omega]; exact read (by omega) lead,?_⟩
    have my := List.mem_of_getElem? hy
    refine ⟨by have := count.2.room; omega,read (by omega) count.1,by simpa using read (by omega) count.2,by simpa using le _ _,fun j t ht => ?_,fun j t ht => ?_⟩
    all_goals
      rw [List.getElem?_mapIdx] at ht
      obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp ht
    · exact (fit.names y my j n hn).1.trans (is_name _)
    · obtain ⟨sp,small,lead,zero,count,leaves_⟩ := names_ j n hn
      refine ⟨key_ok c h sp (fit.names y my j n hn).2,e i j,small,by have := lead.room; omega,by rw [show d i+20+8*j = d i+16+8*j+4 by omega]; exact read (by omega) lead,?_⟩
      refine ⟨by have := count.room; omega,read (by omega) zero,by simpa using read (by omega) count,by simp,fun k t ht => ?_,fun k t ht => ?_⟩
      all_goals
        rw [List.getElem?_mapIdx] at ht
        obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp ht
      · simp
      · obtain ⟨entered,leaf,_⟩ := leaves_ k l hl
        have lang := fit.languages y my n (List.mem_of_getElem? hn) l (List.mem_of_getElem? hl)
        exact ⟨⟨lang,entered.language.room,read (by omega) entered.language⟩,p i j k,entered.small,by have := entered.lead.room; omega,
          by rw [show e i j+20+8*k = e i j+16+8*k+4 by omega]; simpa using read (by omega) entered.lead,leaf⟩

private theorem mapped {α β γ : Type} (xs : List α) (f : Nat → α → β) (g : β → γ) : (xs.mapIdx f).map g = xs.mapIdx fun i x => g (f i x) := by
  apply List.ext_getElem?
  intro i
  simp [Option.map_map,Function.comp_def]

private theorem mapM_all {α β : Type} {f : α → CoreLink.Result β} {xs : List α} {ys : List β} (len : xs.length = ys.length)
    (h : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → f x = .ok y) : xs.mapM f = .ok ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      rw [List.mapM_cons,h 0 x y rfl rfl,ih (by simpa using len) fun i a b ha hb => h (i+1) a b (by simpa using ha) (by simpa using hb)]
      rfl

/-- **Windows finds each resource of the tree with its data, and nothing else.** -/
theorem tree_read {pages : Bool} {types : List tree.Typed} (c : Complete s types pages relocations) (h : Placed m a s.out relocations) (fit : Fit types) :
    ∃ t, m.resourcesAt a s.out.length = .ok t ∧ m.stock t = .ok (types.flatMap fun y => y.names.val.flatMap fun n => n.leaves.val.map fun l => stocked pages y n l) := by
  obtain ⟨address,at_,data⟩ := shape_ok c h fit
  refine ⟨_,Memory.resourcesAt_ok at_,?_⟩
  -- The reader gives the entries of each level in their order.
  have top : (treeOf (strings types (·.name)) (shape pages address types)).entries = (shape pages address types).map fun t => (t.1,.of t.2.1 (t.2.2.map fun t => (t.1,.of 0 t.2))) :=
    Level.entries_of fun i e he => by
      rw [List.getElem?_map] at he
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp he
      exact at_.order i t ht
  have inner : ∀ (i : Nat) y, types[i]? = some y → ∀ (j : Nat) n, y.names.val[j]? = some n → ((Level.of 0 (n.leaves.val.mapIdx fun k l =>
      (ResourceId.id l.language.val,(⟨address i j k,l.data.val.length,if pages then l.codepage.val else 0⟩ : Resource)))).entries.mapM fun g => do
        let data ← (List.range g.2.size).mapM fun i => m.number (g.2.address+i) 1
        return (⟨⟨idOf y.name,idOf n.name,g.1⟩,g.2.codePage,data.map fun v : Nat => v.toUInt8⟩ : Meaning.Stocked)) = .ok (n.leaves.val.map fun l => stocked pages y n l) := by
    intro i y hy j n hn
    rw [Level.entries_of fun k e he => by
      rw [List.getElem?_mapIdx] at he
      obtain ⟨l,_,rfl⟩ := Option.map_eq_some_iff.mp he
      simp]
    refine mapM_all (by simp) fun k g r hg hr => ?_
    rw [List.getElem?_mapIdx] at hg
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp hg
    rw [List.getElem?_map,hl] at hr
    cases hr
    have bytes : (List.range l.data.val.length).mapM (fun b => m.number (address i j k+b) 1) = .ok (l.data.val.map (·.val)) := by
      refine mapM_all (by simp) fun b x v hx hv => ?_
      obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hx
      rw [List.getElem?_map] at hv
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hv
      simpa using data i j k y n l hy hn hl b w hw
    dsimp only
    rw [bytes]
    change Except.ok _ = _
    simp [stocked]
  have middle : ∀ (i : Nat) y, types[i]? = some y → ((Level.of (strings y.names.val (·.name)) (y.names.val.mapIdx fun j n => (idOf n.name,Level.of 0 (n.leaves.val.mapIdx fun k l =>
      (ResourceId.id l.language.val,(⟨address i j k,l.data.val.length,if pages then l.codepage.val else 0⟩ : Resource)))))).entries.mapM fun f => f.2.entries.mapM fun g => do
        let data ← (List.range g.2.size).mapM fun i => m.number (g.2.address+i) 1
        return (⟨⟨idOf y.name,f.1,g.1⟩,g.2.codePage,data.map fun v : Nat => v.toUInt8⟩ : Meaning.Stocked)) = .ok (y.names.val.map fun n => n.leaves.val.map fun l => stocked pages y n l) := by
    intro i y hy
    rw [Level.entries_of fun k e he => by
      rw [List.getElem?_mapIdx] at he
      obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp he
      exact (fit.names y (List.mem_of_getElem? hy) k n hn).1.trans (is_name _)]
    refine mapM_all (by simp) fun j g r hg hr => ?_
    rw [List.getElem?_mapIdx] at hg
    obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp hg
    rw [List.getElem?_map,hn] at hr
    cases hr
    exact inner i y hy j n hn
  have outer : (treeOf (strings types (·.name)) (shape pages address types)).entries.mapM (fun e => e.2.entries.mapM fun f => f.2.entries.mapM fun g => do
        let data ← (List.range g.2.size).mapM fun i => m.number (g.2.address+i) 1
        return (⟨⟨e.1,f.1,g.1⟩,g.2.codePage,data.map fun v : Nat => v.toUInt8⟩ : Meaning.Stocked)) =
      .ok (types.map fun y => y.names.val.map fun n => n.leaves.val.map fun l => stocked pages y n l) := by
    rw [top]
    refine mapM_all (by simp [shape]) fun i g r hg hr => ?_
    rw [List.getElem?_map,shape,List.getElem?_mapIdx] at hg
    cases hy : types[i]? with
    | none => rw [hy] at hg; cases hg
    | some y =>
      rw [hy] at hg
      rw [List.getElem?_map,hy] at hr
      cases hg
      cases hr
      have := middle i y hy
      simpa only [mapped] using this
  unfold Memory.stock
  rw [show (treeOf (strings types (·.name)) (shape pages address types)).entries.mapM _ = _ from outer]
  change Except.ok _ = _
  simp only [List.flatMap,List.flatten_flatten,List.map_map]
  rfl

#print axioms tree_read

private def one {α : Type} (x : α) : alloc.vec.Vec α := ⟨.from [x] (by simp; scalar_tac)⟩
private theorem one_val {α : Type} (x : α) : (one x).val = [x] := Slice.from_val _ _

/-- `Fit` can hold: type `A` before type 24, each with one name and one language. -/
example : Fit [⟨.String (one 65#u16),0#usize,one ⟨.Id 5#u32,0#usize,one ⟨1033#u32,.from [] (by simp),0#u32,0#usize⟩⟩⟩,
    ⟨.Id 24#u32,0#usize,one ⟨.Id 1#u32,0#usize,one ⟨0#u32,.from [] (by simp),0#u32,0#usize⟩⟩⟩] := by
  constructor
  · intro i y h
    rcases i with _ | _ | i <;> simp at h <;> subst h <;> simp [strings,isText]
  · intro y m j n h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> rcases j with _ | j <;> simp [one_val] at h <;> subst h <;> simp [strings,isText,one_val]
  · intro y m n m' l m''
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> simp [one_val] at m' <;> subst m' <;> simp [one_val] at m'' <;> subst m'' <;> simp

end ResourceRead
