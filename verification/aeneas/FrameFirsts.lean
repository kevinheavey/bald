import FrameStarts

/-! The collector for large links finds the first CIE for each key, whatever parts its workers take. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types bald_eh_frame_collect.bald_input_types
open FrameGather FrameShare FrameCount
namespace FrameFirsts

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {K : Type} [DecidableEq K]

/-- Of the CIEs with the keys `kss`, section by section, `p` is the first from section `a` that has the key `k`. -/
def First (kss : List (List K)) (a : Nat) (k : K) (p : Nat × Nat) : Prop :=
  a ≤ p.1 ∧ ∃ ks, kss[p.1]? = some ks ∧ ks[p.2]? = some k ∧ k ∉ ks.take p.2 ∧
    ∀ i ks', a ≤ i → i < p.1 → kss[i]? = some ks' → k ∉ ks'

omit [DecidableEq K] in
private theorem mem_take {ks : List K} {i j : Nat} {k : K} (h : ks[i]? = some k) (lt : i < j) : k ∈ ks.take j :=
  List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt lt]; exact h)

omit [DecidableEq K] in
theorem First.same {kss : List (List K)} {a : Nat} {k : K} {p q : Nat × Nat} (h : First kss a k p) (g : First kss a k q) : p = q := by
  obtain ⟨la,ks,at_,is,new,before⟩ := h
  obtain ⟨lb,ks',at',is',new',before'⟩ := g
  rcases Nat.lt_trichotomy p.1 q.1 with lt | eq | gt
  · exact absurd (List.mem_of_getElem? is) (before' _ _ la lt at_)
  · rw [eq,at'] at at_; cases at_
    rcases Nat.lt_trichotomy p.2 q.2 with lt | eq' | gt
    · exact absurd (mem_take is lt) new'
    · exact Prod.ext eq eq'
    · exact absurd (mem_take is' gt) new
  · exact absurd (List.mem_of_getElem? is') (before _ _ lb gt at')

omit [DecidableEq K] in
theorem First.earlier {kss : List (List K)} {a b : Nat} {k : K} {p : Nat × Nat} (h : First kss b k p) (le : a ≤ b)
    (none_ : ∀ i ks, a ≤ i → i < b → kss[i]? = some ks → k ∉ ks) : First kss a k p := by
  obtain ⟨lb,ks,at_,is,new,before⟩ := h
  exact ⟨by omega,ks,at_,is,new,fun i ks' la lt at' => if low : i < b then none_ i ks' la low at' else before i ks' (by omega) lt at'⟩

/-! ## One part -/

/-- What a worker has found when it has read the sections from `a` to `i`, and `done_` of the next one. -/
structure Sofar (kss : List (List K)) (a i : Nat) (done_ : List K) (seen : std.collections.hash.set.HashSet K)
    (found : List (K × (Std.Usize × Std.Usize))) : Prop where
  right : ∀ e ∈ found, First kss a e.1 (spot e.2)
  known : ∀ k ∈ seen.keys, ∃ p, (k,p) ∈ found
  all : ∀ i' ks k, a ≤ i' → i' < i → kss[i']? = some ks → k ∈ ks → k ∈ seen.keys
  now : ∀ k ∈ done_, k ∈ seen.keys

theorem keys_loop (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (kss : List (List K)) (start offset : Std.Usize) (small : start.val+offset.val ≤ Std.Usize.max) (all : Slice K)
    (here : kss[start.val+offset.val]? = some all.val) :
    ∀ (ks : List K) (n : Std.Usize) (seen : std.collections.hash.set.HashSet K) (found : alloc.vec.Vec (K × (Std.Usize × Std.Usize))),
    all.val.drop n.val = ks → Sofar kss start.val (start.val+offset.val) (all.val.take n.val) seen found.val →
    found.val.length+ks.length ≤ Std.Usize.max →
    ∃ seen' found', parallel.firsts_loop0_loop0 eq hash ⟨⟨all,n.val⟩,n⟩ start seen found offset = ok (seen',found') ∧
      Sofar kss start.val (start.val+offset.val) all.val seen' found'.val ∧ found'.val.length ≤ found.val.length+ks.length := by
  intro ks
  induction ks with
  | nil =>
    intro n seen found at_ good _
    have past : all.val.length ≤ n.val := by simpa using at_
    rw [List.take_of_length_le past] at good
    exact ⟨seen,found,LoopRounds.last (by simp only [parallel.firsts_loop0_loop0.body,FrameCount.noItem all n at_,bind_ok,uncurry]),good,by simp⟩
  | cons k ks ih =>
    intro n seen found at_ good room
    obtain ⟨n',isn,step,rest⟩ := FrameCount.item all n k ks at_
    have inside : n.val < all.val.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at at_; cases at_
    have is : all.val[n.val]? = some k := by
      have := congrArg List.head? at_; simpa [List.head?_drop] using this
    have take : all.val.take n'.val = all.val.take n.val ++ [k] := by
      rw [isn,List.take_add_one,is]; rfl
    have add := std.collections.hash.set.HashSet.insert.spec (Shared0A.Insts.CoreCmpEq eq) seen k fun y => same y k
    simp only [List.length_cons] at room
    by_cases old : k ∈ seen.keys
    · obtain ⟨s,f,run,good',few⟩ := ih n' seen found rest (by
        rw [take]
        exact ⟨good.right,good.known,good.all,fun k' m => by
          rcases List.mem_append.mp m with m | m
          · exact good.now k' m
          · cases List.mem_singleton.mp m; exact old⟩) (by omega)
      refine ⟨s,f,(LoopRounds.more ?_).trans run,good',by simp only [List.length_cons]; omega⟩
      simp only [parallel.firsts_loop0_loop0.body,step,bind_ok,uncurry,add,old,not_true_eq_false,decide_false,ite_true,Bool.false_eq_true,ite_false]
    · obtain ⟨i,plus,wrap,isi⟩ := Straight.plusSize start offset small
      obtain ⟨w,grow,more⟩ := push found (k,(i,n)) (by omega)
      have fresh : First kss start.val k (spot (i,n)) := by
        refine ⟨by simp only [spot]; omega,all.val,by simp only [spot,isi]; exact here,is,fun m => old (good.now k m),fun i' ks' a lt at' m => old ?_⟩
        exact good.all i' ks' k a (by simpa only [spot,isi] using lt) at' m
      obtain ⟨s,f,run,good',few⟩ := ih n' ⟨k :: seen.keys⟩ w rest (by
        rw [take,more]
        refine ⟨fun e m => ?_,fun k' m => ?_,fun i' ks' k' a lt at' m => List.mem_cons_of_mem _ (good.all i' ks' k' a lt at' m),fun k' m => ?_⟩
        · rcases List.mem_append.mp m with m | m
          · exact good.right e m
          · cases List.mem_singleton.mp m; exact fresh
        · rcases List.mem_cons.mp m with rfl | m
          · exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _)⟩
          · exact (good.known k' m).imp fun _ h => List.mem_append_left _ h
        · rcases List.mem_append.mp m with m | m
          · exact List.mem_cons_of_mem _ (good.now k' m)
          · cases List.mem_singleton.mp m; exact List.mem_cons_self) (by rw [more]; simp; omega)
      refine ⟨s,f,(LoopRounds.more ?_).trans run,good',by rw [more] at few; simp at few ⊢; omega⟩
      have pure_ {α : Type} (x : α) : lift x = ok x := rfl
      have both := And.intro (And.intro plus wrap) @pure_
      simp only [parallel.firsts_loop0_loop0.body,step,bind_ok,uncurry,add,old,not_false_eq_true,decide_true,ite_true,ite_false,both,grow]

def keys (ps : List (alloc.vec.Vec Rec × alloc.vec.Vec K)) : List (List K) := ps.map (·.2.val)

theorem sections_loop (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (kss : List (List K)) (start : Std.Usize) (part : Slice (alloc.vec.Vec Rec × alloc.vec.Vec K))
    (here : ∀ (i : Nat) x, part.val[i]? = some x → kss[start.val+i]? = some x.2.val) (small : start.val+part.val.length ≤ Std.Usize.max) :
    ∀ (ps : List (alloc.vec.Vec Rec × alloc.vec.Vec K)) (n : Std.Usize) (seen : std.collections.hash.set.HashSet K)
      (found : alloc.vec.Vec (K × (Std.Usize × Std.Usize))),
    part.val.drop n.val = ps → Sofar kss start.val (start.val+n.val) [] seen found.val →
    found.val.length+((keys ps).map List.length).sum ≤ Std.Usize.max → n.val ≤ part.val.length →
    ∃ (seen' : std.collections.hash.set.HashSet K) (found' : _), parallel.firsts_loop0 eq hash ⟨⟨part,n.val⟩,n⟩ start seen found = ok found' ∧
      Sofar kss start.val (start.val+part.val.length) [] seen' found'.val := by
  intro ps
  induction ps with
  | nil =>
    intro n seen found at_ good _ le
    have past : part.val.length ≤ n.val := by simpa using at_
    obtain rfl' : n.val = part.val.length := by omega
    rw [rfl'] at good
    exact ⟨seen,found,LoopRounds.last (by simp only [parallel.firsts_loop0.body,FrameCount.noItem part n at_,bind_ok,uncurry]),good⟩
  | cons x ps ih =>
    intro n seen found at_ good room _
    obtain ⟨n',isn,step,rest⟩ := FrameCount.item part n x ps at_
    have inside : n.val < part.val.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at at_; cases at_
    have is : part.val[n.val]? = some x := by
      have := congrArg List.head? at_; simpa [List.head?_drop] using this
    have view : (alloc.vec.Vec.deref x.2).val = x.2.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
    simp only [keys,List.map_cons,List.sum_cons] at room
    obtain ⟨s,f,run,good',few⟩ := keys_loop eq hash same kss start n (by omega) (alloc.vec.Vec.deref x.2) (by rw [view]; exact here _ _ is) x.2.val 0#usize seen found
      (by rw [view]; rfl) (by simpa using good) (by omega)
    obtain ⟨s',f',run',good''⟩ := ih n' s f rest (by
      refine ⟨good'.right,good'.known,fun i ks k a lt at' m => ?_,by simp⟩
      rcases Nat.lt_or_ge i (start.val+n.val) with low | high
      · exact good'.all i ks k a low at' m
      · obtain rfl : i = start.val+n.val := by omega
        rw [here _ _ is] at at'; cases at'
        exact good'.now k (by rw [view]; exact m)) (by unfold keys; omega) (by omega)
    refine ⟨s',f',(LoopRounds.more ?_).trans run',good''⟩
    simp only [parallel.firsts_loop0.body,step,bind_ok,uncurry,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    refine (congrArg (fun m => m >>= _) run).trans ?_
    exact bind_ok _ _

/-- What a worker returns for the sections from `a` to `b`. -/
structure Part (kss : List (List K)) (a b : Nat) (found : List (K × (Std.Usize × Std.Usize))) : Prop where
  right : ∀ e ∈ found, First kss a e.1 (spot e.2)
  all : ∀ i ks k, a ≤ i → i < b → kss[i]? = some ks → k ∈ ks → ∃ p, (k,p) ∈ found

theorem firsts (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (kss : List (List K)) (start : Std.Usize) (part : Slice (alloc.vec.Vec Rec × alloc.vec.Vec K))
    (here : ∀ (i : Nat) x, part.val[i]? = some x → kss[start.val+i]? = some x.2.val) (small : start.val+part.val.length ≤ Std.Usize.max)
    (room : ((keys part.val).map List.length).sum ≤ Std.Usize.max) :
    ∃ found, parallel.firsts eq hash part start = ok found ∧ Part kss start.val (start.val+part.val.length) found.val := by
  obtain ⟨s,f,run,good⟩ := sections_loop eq hash same kss start part here small part.val 0#usize ⟨[]⟩ (alloc.vec.Vec.new _) rfl
    ⟨by simp,by simp,fun i ks k a lt => by simp at lt; omega,by simp⟩ (by simpa using room) (by simp)
  refine ⟨f,?_,good.right,fun i ks k a lt at_ m => good.known k (good.all i ks k a lt at_ m)⟩
  simp only [parallel.firsts,std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,core.slice.Slice.iter,bind_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default]
  exact run

/-! ## The parts together -/

/-- The table has the first CIE from section `a` for each key. -/
def Table (eq : core.cmp.Eq K) (kss : List (List K)) (a : Nat) (m : std.collections.hash.map.HashMap K (Std.Usize × Std.Usize)) : Prop :=
  ∀ k, (∃ p, std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries = ok (some p) ∧ First kss a k (spot p)) ∨
    (std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries = ok none ∧
      ∀ i ks, a ≤ i → kss[i]? = some ks → k ∉ ks)

omit [DecidableEq K] in
private theorem search_total {V : Type} (eq : core.cmp.Eq K) (k : K) (total : ∀ b, ∃ x, eq.partialEqInst.eq k b = ok x) :
    ∀ es : List (K × V), ∃ o, std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k es = ok o
  | [] => ⟨none,rfl⟩
  | (k',v) :: es => by
    obtain ⟨x,run⟩ := total k'
    obtain ⟨o,rest⟩ := search_total eq k total es
    cases x
    · exact ⟨o,by simp [std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,run,rest]⟩
    · exact ⟨some v,by simp [std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,run]⟩

theorem insert_loop (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) :
    ∀ (es : List (K × (Std.Usize × Std.Usize))) (iter : alloc.vec.into_iter.IntoIter (K × (Std.Usize × Std.Usize)))
      (m : std.collections.hash.map.HashMap K (Std.Usize × Std.Usize)), iter.val = es →
    ∃ m', parallel.collect_parallel_loop0_loop0 eq hash iter m = ok m' ∧ ∀ k,
      (∃ p, (k,p) ∈ es ∧ std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m'.entries = ok (some p)) ∨
      ((∀ p, (k,p) ∉ es) ∧ std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m'.entries =
        std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries) := by
  intro es
  induction es with
  | nil =>
    intro iter m here
    refine ⟨m,LoopRounds.last ?_,fun k => .inr ⟨by simp,rfl⟩⟩
    simp only [parallel.collect_parallel_loop0_loop0.body,next_none iter here,bind_ok,uncurry]
  | cons e es ih =>
    intro iter m here
    obtain ⟨iter',step,here'⟩ := next_some iter e es here
    obtain ⟨old,m₁,add,are⟩ : ∃ old m₁, std.collections.hash.map.HashMap.insert (Shared0A.Insts.CoreCmpEq eq) (Shared0T.Insts.CoreHashHash hash)
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m e.1 e.2 = ok (old,m₁) ∧
        ∀ k, std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m₁.entries =
          if k = e.1 then ok (some e.2) else std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries := by
      obtain ⟨old,find⟩ := search_total (Shared0A.Insts.CoreCmpEq eq) e.1 (fun b => ⟨_,same e.1 b⟩) m.entries
      refine ⟨old,⟨(e.1,e.2) :: m.entries⟩,by simp only [std.collections.hash.map.HashMap.insert,find,bind_ok],fun k => ?_⟩
      by_cases h : k = e.1 <;> simp [std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,same,h]
    obtain ⟨m',run,holds⟩ := ih iter' m₁ here'
    refine ⟨m',(LoopRounds.more ?_).trans run,fun k => ?_⟩
    · simp only [parallel.collect_parallel_loop0_loop0.body,step,bind_ok,uncurry,add]
    · rcases holds k with ⟨p,mem,is⟩ | ⟨none_,is⟩
      · exact .inl ⟨p,List.mem_cons_of_mem _ mem,is⟩
      · rw [are] at is
        by_cases h : k = e.1
        · rw [ite_eq_left h] at is
          exact .inl ⟨e.2,by rw [h]; exact List.mem_cons_self,is⟩
        · rw [ite_eq_right h] at is
          refine .inr ⟨fun p mem => ?_,is⟩
          rcases List.mem_cons.mp mem with x | x
          · exact h (congrArg Prod.fst x)
          · exact none_ p x

theorem merge_loop (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (kss : List (List K)) (size : Nat) : ∀ (n : Nat) (parts : alloc.vec.Vec (alloc.vec.Vec (K × (Std.Usize × Std.Usize))))
      (m : std.collections.hash.map.HashMap K (Std.Usize × Std.Usize)), parts.val.length = n →
    (∀ (c : Nat) f, parts.val[c]? = some f → Part kss (c*size) ((c+1)*size) f.val) → Table eq kss (n*size) m →
    ∃ m', parallel.collect_parallel_loop0 eq hash parts m = ok m' ∧ Table eq kss 0 m' := by
  intro n
  induction n with
  | zero =>
    intro parts m len _ table
    have : parts.val = [] := List.length_eq_zero_iff.mp len
    refine ⟨m,LoopRounds.last ?_,by simpa using table⟩
    simp [parallel.collect_parallel_loop0.body,alloc.vec.Vec.pop,this]
  | succ n ih =>
    intro parts m len each_ table
    obtain ⟨init,last,split⟩ : ∃ init last, parts.val = init ++ [last] := by
      rcases List.eq_nil_or_concat parts.val with h | ⟨a,b,h⟩
      · rw [h] at len; cases len
      · exact ⟨a,b,by simpa using h⟩
    have long : init.length = n := by rw [split] at len; simpa using len
    obtain ⟨parts',pop,rest⟩ : ∃ parts', alloc.vec.Vec.pop parts = ok (some last,parts') ∧ parts'.val = init := by
      refine ⟨.from init (by have := parts.property; omega),?_,by simp⟩
      exact alloc.vec.Vec.pop_last _ _ _ (by simp [split])
    obtain ⟨m₁,run,holds⟩ := insert_loop eq hash same last.val last m rfl
    have own := each_ n last (by rw [split,List.getElem?_append_right (by omega)]; simp [long])
    obtain ⟨m',later,done_⟩ := ih parts' m₁ (by rw [rest,long]) (fun c f h => each_ c f (by
      rw [rest] at h; rw [split,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h)) (by
      intro k
      rcases holds k with ⟨p,mem,is⟩ | ⟨none_,is⟩
      · exact .inl ⟨p,is,own.right _ mem⟩
      · have missing (i : Nat) (ks : List K) (a : n*size ≤ i) (lt : i < (n+1)*size) (at_ : kss[i]? = some ks) : k ∉ ks :=
          fun mem => by obtain ⟨p,there⟩ := own.all i ks k a lt at_ mem; exact none_ p there
        rcases table k with ⟨p,is',first⟩ | ⟨is',no⟩
        · exact .inl ⟨p,is.trans is',first.earlier (Nat.mul_le_mul_right _ (by omega)) missing⟩
        · exact .inr ⟨is.trans is',fun i ks a at_ => if low : i < (n+1)*size then missing i ks a low at_ else no i ks (by omega) at_⟩)
    refine ⟨m',(LoopRounds.more ?_).trans later,done_⟩
    simp only [parallel.collect_parallel_loop0.body,pop,bind_ok,uncurry,alloc.vec.IntoIteratorVec.into_iter]
    refine (bind_ok _ _).trans ?_
    rw [run]
    exact bind_ok _ _

end FrameFirsts
