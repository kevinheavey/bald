import IfuncShares
import AllPaths
/-! `unify_origins` gives names of one origin one slot. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases AllPaths
set_option linter.unusedSimpArgs false
namespace IfuncSlots
open MapLooks
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable IpltSlotId)

/-- Two names have one origin. -/
def Alike {O : Type} (origin : GotTarget → Option O) (a b : GotTarget) : Prop := a = b ∨ ∃ p, origin a = some p ∧ origin b = some p

theorem Alike.symm {O : Type} {origin : GotTarget → Option O} {a b : GotTarget} : Alike origin a b → Alike origin b a := by
  rintro (rfl | ⟨p,x,y⟩)
  · exact .inl rfl
  · exact .inr ⟨p,y,x⟩
theorem Alike.trans {O : Type} {origin : GotTarget → Option O} {a b c : GotTarget} : Alike origin a b → Alike origin b c → Alike origin a c := by
  rintro (rfl | ⟨p,x,y⟩) (rfl | ⟨q,z,w⟩)
  · exact .inl rfl
  · exact .inr ⟨q,z,w⟩
  · exact .inr ⟨p,x,y⟩
  · obtain rfl : p = q := by rw [y] at z; exact Option.some.inj z
    exact .inr ⟨p,x,w⟩

/-- `entry(k).or_insert(v)` gives the value of the key, which is `v` if it had none. -/
theorem offered {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (m : std.collections.hash.map.HashMap K V) (k : K) (v : V) (same : ∀ x, eq.partialEqInst.eq k x = ok (decide (k = x))) :
    ∃ m' w, (do
      let (e,entry_back) ← std.collections.hash.map.HashMap.entry eq m k
      let (slot1,or_insert_back) ← std.collections.hash.map.Entry.or_insert e v
      let e1 := or_insert_back slot1
      let hm := entry_back e1
      ok (hm,slot1)) = ok (m',w) ∧ w = (look m k).getD v ∧ ∀ j, look m' j = if j = k then some w else look m j := by
  rcases entered eq m k same with ⟨n,j,w,known,at_,run⟩ | ⟨none_,run⟩
  · refine ⟨m,w,?_,by simp [known],fun j => ?_⟩
    · have lt := (List.getElem?_eq_some_iff.1 at_).1
      simp only [run,bind_ok,uncurry,std.collections.hash.map.Entry.or_insert,at_]
      have : m.entries.set n (j,w) = m.entries := by
        rw [← (List.getElem?_eq_some_iff.1 at_).2]; exact List.set_getElem_self lt
      simp [this,std.collections.hash.map.Entry.entries]
    · split
      · subst_vars; exact known
      · rfl
  · refine ⟨⟨(k,v) :: m.entries⟩,v,?_,by simp [none_],fun j => look_push m k j v⟩
    simp [run,std.collections.hash.map.Entry.or_insert,std.collections.hash.map.Entry.entries]

/-- What the first loop knows after the names `l`. `defs` has the slot of each origin, `remap` the new slot of each old one, and `keys` the first name of each new slot. -/
structure Joined {O : Type} [DecidableEq O] (origin : GotTarget → Option O) (l : List GotTarget) (defs : std.collections.hash.map.HashMap O IpltSlotId) (remap : List IpltSlotId) (keys : List GotTarget) : Prop where
  count : remap.length = l.length
  /-- The new slot of a name has a first name of the same origin. -/
  right : ∀ (i : Nat) x (s : IpltSlotId), l[i]? = some x → remap[i]? = some s → ∃ j, keys[s.val]? = some j ∧ Alike origin x j
  /-- Every first name is one of the names, and its own slot is this one. -/
  own : ∀ (n : Nat) j, keys[n]? = some j → ∃ (i : Nat) (s : IpltSlotId), l[i]? = some j ∧ remap[i]? = some s ∧ s.val = n
  /-- Names of one origin get the slot of the origin. -/
  known : ∀ (i : Nat) x s p, l[i]? = some x → remap[i]? = some s → origin x = some p → look defs p = some s
  /-- An origin that is noted has a slot. -/
  real : ∀ p (s : IpltSlotId), look defs p = some s → ∃ j, keys[s.val]? = some j ∧ origin j = some p
  /-- A representative is no later in the ranked input than any name using its slot. -/
  first : ∀ (i : Nat) (s : IpltSlotId), remap[i]? = some s →
    ∃ j ≤ i, l[j]? = keys[s.val]? ∧ remap[j]? = some s
  short : keys.length ≤ l.length
  /-- If no slot is saved, all stay as they were. -/
  still : keys.length = l.length → keys = l ∧ ∀ (i : Nat) (s : IpltSlotId), remap[i]? = some s → s.val = i

theorem Joined.nothing {O : Type} [DecidableEq O] (origin : GotTarget → Option O) : Joined origin [] ⟨[]⟩ [] [] :=
  ⟨rfl,by simp,by simp,by simp,by simp [look],by simp,by simp,by simp⟩

/-- One more name. `s` is the slot that its origin has, or else the next one. -/
theorem Joined.more {O : Type} [DecidableEq O] {origin : GotTarget → Option O} {l : List GotTarget} {defs defs' : std.collections.hash.map.HashMap O IpltSlotId} {remap : List IpltSlotId} {keys : List GotTarget}
    (h : Joined origin l defs remap keys) (x : GotTarget) (next s : IpltSlotId) (nv : next.val = keys.length)
    (given : match origin x with
      | none => s = next ∧ defs' = defs
      | some p => s = (look defs p).getD next ∧ ∀ q, look defs' q = if q = p then some s else look defs q) :
    Joined origin (l ++ [x]) defs' (remap ++ [s]) (if s = next then keys ++ [x] else keys) := by
  -- The slot of a known origin is one of the first names, so it isn't the next one.
  have old : ∀ p r, look defs p = some r → r.val < keys.length := fun p r e => by
    obtain ⟨j,at_,_⟩ := h.real p r e
    exact (List.getElem?_eq_some_iff.1 at_).1
  have grown : ∀ (n : Nat) j, keys[n]? = some j → (if s = next then keys ++ [x] else keys)[n]? = some j := by
    intro n j e
    split
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
    · exact e
  -- The slot of the new name.
  have new_ : ∃ j, (if s = next then keys ++ [x] else keys)[s.val]? = some j ∧ Alike origin x j ∧ ∀ p, origin x = some p → origin j = some p := by
    by_cases e : s = next
    · refine ⟨x,?_,.inl rfl,fun _ h => h⟩
      rw [ite_eq_left e,e,nv]; simp
    · rw [ite_eq_right e]
      cases o : origin x with
      | none => rw [o] at given; exact absurd given.1 e
      | some p =>
        rw [o] at given; simp only at given
        cases k : look defs p with
        | none => rw [k] at given; exact absurd given.1 e
        | some r =>
          rw [k] at given
          have : s = r := given.1
          subst this
          obtain ⟨j,a,b⟩ := h.real p s k
          exact ⟨j,a,.inr ⟨p,o,b⟩,fun q hq => by cases hq; exact b⟩
  have defs_ : ∀ q r, look defs q = some r → look defs' q = some r := by
    intro q r e
    cases o : origin x with
    | none => rw [o] at given; simp only at given; rw [given.2]; exact e
    | some p =>
      rw [o] at given; simp only at given
      rw [given.2 q]
      split
      · rename_i same; subst same; rw [e] at given; rw [given.1]; rfl
      · exact e
  have last (i : Nat) {α : Type} (a : List α) (b y : α) (e : (a ++ [b])[i]? = some y) : a[i]? = some y ∨ i = a.length ∧ b = y := by
    by_cases inside : i < a.length
    · rw [List.getElem?_append_left inside] at e; exact .inl e
    · rw [List.getElem?_append_right (by omega)] at e
      have := (List.getElem?_eq_some_iff.1 e).1
      simp at this
      have : i = a.length := by omega
      subst this; simp at e; exact .inr ⟨rfl,e⟩
  constructor
  · simp [h.count]
  · intro i y r a b
    rcases last i _ _ _ a with a | ⟨a,rfl⟩ <;> rcases last i _ _ _ b with b | ⟨b,rfl⟩
    · obtain ⟨j,c,d⟩ := h.right i y r a b
      exact ⟨j,grown _ j c,d⟩
    · have := (List.getElem?_eq_some_iff.1 a).1; have := h.count; omega
    · have := (List.getElem?_eq_some_iff.1 b).1; have := h.count; omega
    · obtain ⟨j,c,d,_⟩ := new_; exact ⟨j,c,d⟩
  · intro n j a
    by_cases e : s = next
    · rw [ite_eq_left e] at a
      rcases last n _ _ _ a with a | ⟨rfl,rfl⟩
      · obtain ⟨i,r,b,c,d⟩ := h.own n j a
        exact ⟨i,r,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1]; exact b,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 c).1]; exact c,d⟩
      · exact ⟨l.length,s,by simp,by rw [← h.count]; simp,by rw [e,nv]⟩
    · rw [ite_eq_right e] at a
      obtain ⟨i,r,b,c,d⟩ := h.own n j a
      exact ⟨i,r,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1]; exact b,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 c).1]; exact c,d⟩
  · intro i y r p a b o
    rcases last i _ _ _ a with a | ⟨a,rfl⟩ <;> rcases last i _ _ _ b with b | ⟨b,rfl⟩
    · exact defs_ p r (h.known i y r p a b o)
    · have := (List.getElem?_eq_some_iff.1 a).1; have := h.count; omega
    · have := (List.getElem?_eq_some_iff.1 b).1; have := h.count; omega
    · rw [o] at given; simp only at given; rw [given.2 p]; simp
  · intro p r e
    cases o : origin x with
    | none =>
      rw [o] at given; simp only at given; rw [given.2] at e
      obtain ⟨j,a,b⟩ := h.real p r e
      exact ⟨j,grown _ j a,b⟩
    | some q =>
      have own_ := given
      rw [o] at own_; simp only at own_
      rw [own_.2 p] at e
      split at e
      · rename_i same; subst same
        obtain rfl : s = r := by simpa using e
        obtain ⟨j,a,_,b⟩ := new_
        exact ⟨j,a,b p o⟩
      · obtain ⟨j,a,b⟩ := h.real p r e
        exact ⟨j,grown _ j a,b⟩
  · intro i r m
    have keep (j : Nat) (u : IpltSlotId) (at_ : remap[j]? = some u) :
        (l ++ [x])[j]? = l[j]? ∧ (remap ++ [s])[j]? = some u := by
      have inside := (List.getElem?_eq_some_iff.mp at_).1
      rw [List.getElem?_append_left inside, List.getElem?_append_left (by rwa [← h.count]), at_]
      exact ⟨rfl,rfl⟩
    rcases last i _ _ _ m with m | ⟨rfl,rfl⟩
    · obtain ⟨j,le,key,at_⟩ := h.first i r m
      obtain ⟨y,hy⟩ : ∃ y, l[j]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by rw [← h.count]; exact (List.getElem?_eq_some_iff.mp at_).1)⟩
      exact ⟨j,le,(keep j r at_).1.trans (hy.trans (grown _ _ (key.symm.trans hy)).symm),(keep j r at_).2⟩
    · by_cases eq : s = next
      · exact ⟨remap.length,le_rfl,by simp [eq,nv,h.count],by simp⟩
      · obtain ⟨y,hy,_⟩ := new_
        rw [ite_eq_right eq] at hy
        obtain ⟨j,u,key,at_,uv⟩ := h.own _ y hy
        have same : u = s := UScalar.eq_of_val_eq uv
        subst u
        exact ⟨j,Nat.le_of_lt (List.getElem?_eq_some_iff.mp at_).1,
          by rw [(keep j s at_).1,key,ite_eq_right eq,hy],(keep j s at_).2⟩
  · have := h.short; split <;> simp <;> omega
  · intro len
    have short := h.short
    by_cases e : s = next
    · rw [ite_eq_left e] at len ⊢
      obtain ⟨a,b⟩ := h.still (by simpa using len)
      refine ⟨by rw [a],fun i r c => ?_⟩
      rcases last i _ _ _ c with c | ⟨c',rfl⟩
      · exact b i r c
      · rw [e,nv,c',h.count,a]
    · rw [ite_eq_right e] at len; simp at len; omega

/-- A slot number is its position. -/
theorem numbered (i : Std.Usize) : Every (IpltSlotId.try_from_usize i) fun o => ∀ n, o = some n → n.val = i.val := by
  unfold IpltSlotId.try_from_usize
  by_cases fit : i.val ≤ Std.U32.max
  · have : IpltSlotId.try_from_usize i = ok (some (UScalar.cast .U32 i)) := by
      simp [IpltSlotId.try_from_usize,core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar,fit,core.result.Result.ok,core.option.Try.branch]
    unfold IpltSlotId.try_from_usize at this
    rw [this]
    refine Every.value fun n e => ?_
    cases e
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  · have : IpltSlotId.try_from_usize i = ok none := by
      simp [IpltSlotId.try_from_usize,core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar,fit,core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual]
    unfold IpltSlotId.try_from_usize at this
    rw [this]
    exact Every.value fun n e => by cases e

theorem looped_ {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {P : β → Prop}
    (h : Every (body x) fun c => match c with | .cont y => Every (loop body y) P | .done y => P y) : Every (loop body x) P := by
  rw [loop.eq_1]
  refine Every.step fun c run => ?_
  have := h c run
  cases c <;> simp only at this ⊢
  · exact this
  · exact Every.value this

theorem pushed_ {T : Type} {v w : alloc.vec.Vec T} {x : T} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  simp only at run
  split at run
  · simp at run; subst run; simp
  · simp at run

/-- The loop over the names. -/
theorem joined_all {O T : Type} [DecidableEq O] (eq : core.cmp.Eq O) (hash : core.hash.Hash O) (inst : core.ops.function.FnMut T GotTarget (Option O)) (k : T) (origin : GotTarget → Option O)
    (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) (own : ∀ g, Every (inst.call_mut k g) fun r => r = (origin g,k)) (s : Slice GotTarget) :
    ∀ (todo : List GotTarget) (i : Nat) (defs : std.collections.hash.map.HashMap O IpltSlotId) (remap : alloc.vec.Vec IpltSlotId) (keys : alloc.vec.Vec GotTarget), s.val.drop i = todo →
      Joined origin (s.val.take i) defs remap.val keys.val →
      Every (lld.unify_origins_loop0 eq hash inst ⟨s,i⟩ k defs remap keys) fun r => ∃ d, Joined origin s.val d r.1.val r.2.val := by
  intro todo
  induction todo with
  | nil =>
    intro i defs remap keys rest h
    have : s.val.length ≤ i := List.drop_eq_nil_iff.1 rest
    rw [List.take_of_length_le this] at h
    unfold lld.unify_origins_loop0
    refine looped_ ?_
    simp only [lld.unify_origins_loop0.body]
    exact Every.known (LoopRounds.noItem s i rest) (Every.value ⟨defs,h⟩)
  | cons x todo ih =>
    intro i defs remap keys rest h
    obtain ⟨next_,rest',_⟩ := LoopRounds.item s i x todo rest
    have taken := (took rest).2
    unfold lld.unify_origins_loop0
    refine looped_ ?_
    simp only [lld.unify_origins_loop0.body]
    refine Every.known next_ (Every.step fun o e1 => Every.step fun next e2 => Every.step fun (o2,k') e3 => ?_)
    have nv : next.val = keys.val.length := by
      have := numbered _ o e1
      cases o with
      | none => simp [core.option.Option.unwrap] at e2
      | some n =>
        have : n = next := by simpa [core.option.Option.unwrap] using e2
        subst this
        simpa using this n rfl
    have got := own x _ e3
    simp only [Prod.mk.injEq] at got
    obtain ⟨rfl,rfl⟩ := got
    refine Every.step fun (defs',slot) e4 => ?_
    have given : match origin x with
        | none => slot = next ∧ defs' = defs
        | some p => slot = (look defs p).getD next ∧ ∀ q, look defs' q = if q = p then some slot else look defs q := by
      cases o : origin x with
      | none => rw [o] at e4; simp at e4; exact ⟨e4.2.symm,e4.1.symm⟩
      | some p =>
        rw [o] at e4
        obtain ⟨m',w,run,wv,looks⟩ := offered eq defs p next (same p)
        simp only at e4 run
        rw [run] at e4
        simp at e4
        obtain ⟨rfl,rfl⟩ := e4
        exact ⟨wv,looks⟩
    have h' := h.more x next slot nv given
    rw [← taken] at h'
    refine Every.step fun remap' e5 => ?_
    have rv := pushed_ e5
    refine Every.known (x := decide (slot = next)) (by simp [IpltSlotId.Insts.CoreCmpPartialEqIpltSlotId.eq]) ?_
    refine Every.either (fun yes => Every.step fun keys' e6 => Every.value ?_) (fun no => Every.value ?_)
    · refine ih (i+1) defs' remap' keys' rest' ?_
      rw [rv,pushed_ e6]
      simpa [show slot = next by simpa using yes] using h'
    · refine ih (i+1) defs' remap' keys rest' ?_
      rw [rv]
      simpa [show ¬ slot = next by simpa using no] using h'

/-- An entry has the same key afterwards, and the new slot of its old one. -/
def Moved (remap : List IpltSlotId) (e e' : GotTarget × IpltSlotId) : Prop := e'.1 = e.1 ∧ remap[e.2.val]? = some e'.2

/-- The loop over the slots of the names. -/
theorem moved_all (remap : alloc.vec.Vec IpltSlotId) : ∀ (es : List (GotTarget × IpltSlotId)) (back : List (GotTarget × IpltSlotId) → List (GotTarget × IpltSlotId)),
    Every (lld.unify_origins_loop1 es back remap) fun r => ∃ es', r.2 r.1 = back es' ∧ List.Forall₂ (Moved remap.val) es es' := by
  intro es
  induction es with
  | nil =>
    intro back
    unfold lld.unify_origins_loop1
    refine looped_ ?_
    simp only [lld.unify_origins_loop1.body]
    exact Every.known rfl (Every.value ⟨[],rfl,.nil⟩)
  | cons e es ih =>
    intro back
    unfold lld.unify_origins_loop1
    refine looped_ ?_
    simp only [lld.unify_origins_loop1.body]
    refine Every.known rfl (Every.step fun i e1 => Every.step fun s e2 => Every.value ?_)
    obtain ⟨i',e1',iv⟩ := index_slot e.2
    have : i = i' := by rw [show IpltSlotId.index e.2 = ok i from e1,ok.injEq] at e1'; exact e1'
    subst this
    have at_ : remap.val[e.2.val]? = some s := by
      rw [← iv]
      simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize] at e2
      cases k : remap.val[i.val]? <;> simp [k] at e2
      rw [e2]
    refine (ih _).imp fun r => ?_
    rintro ⟨es',x,y⟩
    exact ⟨(e.1,s) :: es',x,.cons ⟨rfl,at_⟩ y⟩

theorem look_moved {remap : List IpltSlotId} : ∀ {es es' : List (GotTarget × IpltSlotId)}, List.Forall₂ (Moved remap) es es' → ∀ k,
    (look ⟨es⟩ k = none ↔ look ⟨es'⟩ k = none) ∧ ∀ s, look ⟨es⟩ k = some s → look ⟨es'⟩ k = remap[s.val]?
  | _,_,.nil,k => by simp [look]
  | _,_,.cons (a := e) (b := e') one more,k => by
    have ih := look_moved more k
    obtain ⟨a,b⟩ := one
    obtain ⟨x,s⟩ := e
    obtain ⟨y,r⟩ := e'
    simp only at a b
    subst a
    rw [show look ⟨(y,s) :: _⟩ k = _ from look_push (K := GotTarget) ⟨_⟩ y k s,show look ⟨(y,r) :: _⟩ k = _ from look_push (K := GotTarget) ⟨_⟩ y k r]
    split
    · refine ⟨by simp,fun s' h => ?_⟩
      cases h; exact b.symm
    · exact ih

/-- **Two names have one slot after `unify_origins` exactly if their first names have one origin**, and the table has the same names as before. `Same` is what names of one slot
had in common. -/
theorem united {O T : Type} [DecidableEq O] (eq : core.cmp.Eq O) (hash : core.hash.Hash O) (inst : core.ops.function.FnMut T GotTarget (Option O)) (k : T) (origin : GotTarget → Option O)
    (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) (own : ∀ g, Every (inst.call_mut k g) fun r => r = (origin g,k)) {Same : GotTarget → GotTarget → Prop} (t : IpltTable) (h : Stubs Same t) :
    Every (lld.unify_origins eq hash inst t k) fun u => Stubs (fun a b => ∃ c, Same a c ∧ Alike origin c b) u ∧ (∀ a, look u.slots a = none ↔ look t.slots a = none) ∧
      u.canonical = t.canonical ∧ u.resolver_words = t.resolver_words ∧
      ∀ a b s r i j, look t.slots a = some s → look t.slots b = some r → t.keys.val[s.val]? = some i → t.keys.val[r.val]? = some j → (look u.slots a = look u.slots b ↔ Alike origin i j) := by
  unfold lld.unify_origins
  refine Every.known rfl (Every.known (x := ⟨alloc.vec.Vec.deref t.keys,0⟩) rfl (Every.step fun (remap,keys) run => ?_))
  obtain ⟨d,all⟩ := joined_all eq hash inst k origin same own (alloc.vec.Vec.deref t.keys) t.keys.val 0 ⟨[]⟩ (alloc.vec.Vec.with_capacity _ _) (alloc.vec.Vec.with_capacity _ _) (by simp [alloc.vec.Vec.deref])
    (by simpa [alloc.vec.Vec.with_capacity] using Joined.nothing origin) _ run
  have names : (alloc.vec.Vec.deref t.keys).val = t.keys.val := by simp [alloc.vec.Vec.deref]
  rw [names] at all
  -- What the new table says, whether it was written or not.
  have done_ : ∀ u : IpltTable, u.keys.val = keys.val → u.canonical = t.canonical → u.resolver_words = t.resolver_words →
      (∀ a, (look t.slots a = none ↔ look u.slots a = none) ∧ ∀ s, look t.slots a = some s → look u.slots a = remap.val[s.val]?) →
      Stubs (fun a b => ∃ c, Same a c ∧ Alike origin c b) u ∧ (∀ a, look u.slots a = none ↔ look t.slots a = none) ∧ u.canonical = t.canonical ∧ u.resolver_words = t.resolver_words ∧
        ∀ a b s r i j, look t.slots a = some s → look t.slots b = some r → t.keys.val[s.val]? = some i → t.keys.val[r.val]? = some j → (look u.slots a = look u.slots b ↔ Alike origin i j) := by
    intro u ku c w slots
    -- Every old slot has a new one.
    have there : ∀ (n : Nat) x, t.keys.val[n]? = some x → ∃ s, remap.val[n]? = some s := by
      intro n x e
      have := (List.getElem?_eq_some_iff.1 e).1
      exact ⟨_,List.getElem?_eq_getElem (by rw [all.count]; exact this)⟩
    refine ⟨⟨fun n x e => ?_,fun a s e => ?_⟩,fun a => (slots a).1.symm,c,w,fun a b s r i j ea eb ei ej => ?_⟩
    · rw [ku] at e
      obtain ⟨m,s,p,q,sv⟩ := all.own n x e
      obtain ⟨o,l,ov⟩ := h.own m x p
      exact ⟨s,by rw [(slots x).2 o l,ov]; exact q,sv⟩
    · cases old : look t.slots a with
      | none => rw [(slots a).1.1 old] at e; cases e
      | some o =>
        obtain ⟨m,p,q⟩ := h.right a o old
        rw [(slots a).2 o old] at e
        obtain ⟨j,x,y⟩ := all.right _ m s p e
        exact ⟨j,by rw [ku]; exact x,m,q,y⟩
    · rw [(slots a).2 s ea,(slots b).2 r eb]
      obtain ⟨x,hx⟩ := there _ _ ei
      obtain ⟨y,hy⟩ := there _ _ ej
      constructor
      · intro one
        obtain ⟨m,m1,m2⟩ := all.right _ i x ei hx
        obtain ⟨n,n1,n2⟩ := all.right _ j y ej hy
        rw [hx,hy,Option.some.injEq] at one; subst one
        rw [m1,Option.some.injEq] at n1; subst n1
        exact m2.trans n2.symm
      · rintro (rfl | ⟨p,oi,oj⟩)
        · -- A name is the first of one slot only.
          obtain ⟨o1,l1,v1⟩ := h.own _ _ ei
          obtain ⟨o2,l2,v2⟩ := h.own _ _ ej
          rw [l1,Option.some.injEq] at l2; subst l2
          rw [← v1,← v2]
        · rw [hx,hy,← all.known _ i x p ei hx oi,← all.known _ j y p ej hy oj]
  refine Every.either (fun _ => ?_) (fun no => Every.value ?_)
  · refine Every.known rfl (Every.step fun (vm,back) run1 => Every.value ?_)
    obtain ⟨es,x,y⟩ := moved_all remap t.slots.entries _ _ run1
    have x : back vm = es := x
    refine done_ _ rfl rfl rfl fun a => ?_
    simp only [x]
    exact look_moved y a
  · have len : keys.val.length = t.keys.val.length := by simpa using no
    obtain ⟨same_,still⟩ := all.still len
    refine done_ t same_.symm rfl rfl fun a => ⟨Iff.rfl,fun s e => ?_⟩
    obtain ⟨m,p,_⟩ := h.right a s e
    obtain ⟨r,hr⟩ : ∃ r, remap.val[s.val]? = some r := ⟨_,List.getElem?_eq_getElem (by rw [all.count]; exact (List.getElem?_eq_some_iff.1 p).1)⟩
    rw [e,hr,Option.some.injEq]
    exact (UScalar.eq_of_val_eq (still _ r hr)).symm
#print axioms joined_all
#print axioms united
end IfuncSlots
