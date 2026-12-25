import FrameWhole

/-! The collector for large links returns the same records as the one for small links, whatever its workers do. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types bald_eh_frame_collect.bald_input_types
open FrameGather FrameShare FrameCount FrameFirsts FrameWhole ParLaws
namespace FrameParallel

/-! ## Steps on all items -/

section
variable {α β Self Item : Type}

theorem get_of_map {f : α → β} {xs : List α} {ys : List β} (h : xs.map f = ys) {i : Nat} {x : α} (at_ : xs[i]? = some x) :
    ys[i]? = some (f x) := by rw [← h,List.getElem?_map,at_]; rfl

/-- One step for each item, which can use its place. -/
theorem steps {f : α → Result β} {P : Nat → β → Prop} : ∀ (xs : List α), (∀ i x, xs[i]? = some x → ∃ y, f x = ok y ∧ P i y) →
    ∃ ys : List β, bald_par.each f xs = ok ys ∧ ys.length = xs.length ∧ ∀ i y, ys[i]? = some y → P i y := by
  intro xs
  induction xs generalizing P with
  | nil => exact fun _ => ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    intro h
    obtain ⟨y,run,py⟩ := h 0 x rfl
    obtain ⟨ys,rest,len,all⟩ := ih (P := fun i => P (i+1)) fun i z at_ => h (i+1) z (by simpa using at_)
    refine ⟨y :: ys,by simp [bald_par.each,run,rest],by simp [len],fun i z at_ => ?_⟩
    cases i with
    | zero => cases at_; exact py
    | succ i => exact all i z (by simpa using at_)

private theorem oks {E : Type} : ∀ zs : List (core.result.Result β E), (∀ (i : Nat) z, zs[i]? = some z → ∃ y, z = core.result.Result.Ok y) → ∃ ys : List β, zs = ys.map core.result.Result.Ok
  | [], _ => ⟨[],rfl⟩
  | z :: zs, h => by
    obtain ⟨y,rfl⟩ := h 0 z rfl
    obtain ⟨ys,rfl⟩ := oks zs fun i x at_ => h (i+1) x (by simpa using at_)
    exact ⟨y :: ys,rfl⟩

theorem fine_steps {E : Type} {f : α → Result (core.result.Result β E)} {P : Nat → β → Prop} (xs : List α)
    (h : ∀ i x, xs[i]? = some x → ∃ y, f x = ok (.Ok y) ∧ P i y) :
    ∃ ys : List β, bald_par.each f xs = ok (ys.map .Ok) ∧ ys.length = xs.length ∧ ∀ i y, ys[i]? = some y → P i y := by
  obtain ⟨zs,run,len,all⟩ := steps (f := f) (P := fun i z => ∃ y, z = .Ok y ∧ P i y) xs fun i x at_ => by
    obtain ⟨y,run,py⟩ := h i x at_; exact ⟨_,run,y,rfl,py⟩
  have := oks zs fun i z at_ => (all i z at_).imp fun _ h => h.1
  obtain ⟨ys,rfl⟩ := this
  refine ⟨ys,run,by simpa using len,fun i y at_ => ?_⟩
  obtain ⟨y',eq,p⟩ := all i (.Ok y) (get_of_map rfl at_)
  cases eq; exact p

theorem numbers (xs : List α) (room : xs.length ≤ Std.Usize.max) : ∃ ys : List (Std.Usize × α), bald_par.numbered 0 xs = ok ys ∧ ys.length = xs.length ∧
    ∀ (i : Nat) (y : Std.Usize × α), ys[i]? = some y → y.1.val = i ∧ xs[i]? = some y.2 := by
  obtain ⟨ys,run,items,places⟩ := numbered_ok xs 0 (by omega)
  have len : ys.length = xs.length := by rw [← items,List.length_map]
  refine ⟨ys,run,len,fun i y at_ => ⟨?_,get_of_map items at_⟩⟩
  have := get_of_map places at_
  rw [List.getElem?_range' (by rw [← len]; exact (List.getElem?_eq_some_iff.mp at_).1)] at this
  simpa using (Option.some.inj this).symm

open rayon.iter.ParallelIterator in
/-- `collect` into a `Result`, if no item is an error. -/
theorem collect_all {E : Type} {inst : rayon.iter.ParallelIterator Self (core.result.Result Item E)} {i : Self} {xs : List Item}
    (h : Gives inst i (xs.map .Ok)) (room : xs.length ≤ Std.Usize.max) :
    ∃ v, collect.default inst (core.result.Result.Insts.RayonIterFromParallelIteratorResult E (alloc.vec.Vec.Insts.RayonIterFromParallelIterator Item)) i =
      ok (.Ok v) ∧ v.val = xs := by
  obtain ⟨r,drive,all⟩ := h
  obtain ⟨r',step,items⟩ := mapRuns_ok (fun _ zs => ok (zs.filterMap fun | .Ok x => some x | .Err _ => none))
    (fun _ a b out h => ⟨_,_,rfl,rfl,by rw [ok.injEq] at h; rw [← h,List.filterMap_append]⟩) r.runs 0 _ rfl
  have got : r'.items = xs := by
    rw [items]
    have : r.runs.items = xs.map .Ok := all
    rw [this,List.filterMap_map]
    simp
  obtain ⟨v,make,is⟩ := vec_ok (xs := r'.items) (by rw [got]; exact room)
  refine ⟨v,?_,is.trans got⟩
  simp only [collect.default,drive,bind_ok,core.result.Result.Insts.RayonIterFromParallelIteratorResult,all,List.filterMap_map]
  have none_ {γ : Type} (ys : List Item) : ys.filterMap (fun _ => (none : Option γ)) = [] := by simp
  simp only [Function.comp_def,none_,List.length_nil,List.getElem?_nil,List.head?_nil,bald_par.Items.mapRuns]
  refine (congrArg (fun m => (m >>= fun runs => ok (⟨r.par,runs⟩ : bald_par.Items Item)) >>= _) step).trans ?_
  refine (congrArg (fun m => m >>= _) (bind_ok _ _)).trans ((bind_ok _ _).trans ?_)
  exact (congrArg (fun m => m >>= fun all => ok (core.result.Result.Ok all)) make).trans (bind_ok _ _)
end

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {K : Type} [DecidableEq K]

theorem tight_append {xs ys : List Frag} : ∀ {a b c : Nat}, FrameCollect.Tight a xs b → FrameCollect.Tight b ys c → FrameCollect.Tight a (xs ++ ys) c := by
  induction xs with
  | nil => intro a b c h g; cases h; exact g
  | cons x xs ih => intro a b c h g; exact ⟨h.1,ih h.2 g⟩

theorem part_size : parallel.PART.val = 1024 := by simp [parallel.PART]

theorem range_get (a b : Std.Usize) {i : Nat} {x : Std.Usize} (at_ : (rayon.range.IterUsize.items ⟨a,b⟩)[i]? = some x) :
    x.val = a.val+i ∧ i < b.val-a.val := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  unfold rayon.range.IterUsize.items at lt ⊢
  simp only [List.length_ofFn] at lt
  exact ⟨by simp,lt⟩

theorem sum_sub {α : Type} (f : α → Nat) {xs ys : List α} (h : xs.Sublist ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega

theorem rows_le : ∀ (rs : List Rec) (n : Nat), (rows n rs).length ≤ rs.length
  | [], _ => Nat.le_refl _
  | r :: rs, n => by
    have a := rows_le rs n
    have b := rows_le rs (n+1)
    unfold rows; split <;> simp only [List.length_cons] <;> omega

omit [DecidableEq K] in
theorem keys_le : ∀ (ps : List (Section K)), (∀ p ∈ ps, (rows 0 p.1.val).length = p.2.val.length) → ((keys ps).map List.length).sum ≤ FrameGather.count ps
  | [], _ => Nat.le_refl _
  | p :: ps, h => by
    have rest := keys_le ps fun q m => h q (List.mem_cons_of_mem _ m)
    have one := h p List.mem_cons_self
    have less := rows_le p.1.val 0
    simp only [keys,FrameGather.count,List.map_cons,List.sum_cons] at rest ⊢
    omega

/-- The link that is read, and what each section has room for. -/
structure Input (all : Slice InputSectionId) (parsed : Slice (Section K)) (each_ : List (List (Item K))) : Prop where
  long : all.val.length = parsed.val.length
  same : each_.length = parsed.val.length
  items : ∀ (i : Nat) s p, all.val[i]? = some s → parsed.val[i]? = some p → ∃ a, each_[i]? = some a ∧ items s [] p.1.val p.2.val = some a
  keyed : ∀ p ∈ parsed.val, (rows 0 p.1.val).length = p.2.val.length
  few : FrameGather.count parsed.val < 2^32
  small : total parsed.val+4 < 2^64
  room : parsed.val.length < Std.Usize.max

variable {all : Slice InputSectionId} {parsed : Slice (Section K)} {each_ : List (List (Item K))}

omit [DecidableEq K] in
theorem Input.fits (h : Input all parsed each_) {i : Nat} {p : Section K} (at_ : parsed.val[i]? = some p) :
    bytes p.1.val+4 < 2^64 := by
  have le : bytes p.1.val+0 ≤ total parsed.val := sum_sub (fun p : Section K => bytes p.1.val) (List.singleton_sublist.mpr (List.mem_of_getElem? at_))
  have := h.small
  omega

/-! ## The five passes -/

omit [DecidableEq K] in
theorem counted (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (par : bald_par.Par) (h : Input all parsed each_) :
    ∃ v : alloc.vec.Vec parallel.Counts, rayon.iter.ParallelIterator.collect.default
      (rayon.iter.map.Map.Insts.RayonIterParallelIterator (rayon.slice.Iter.Insts.RayonIterParallelIteratorSharedDataT (Section K))
        (parallel.collect_parallel.closure.Insts.CoreOpsFunctionFnTupleShared3PairVecRecVecResultCountsError eq hash))
      (core.result.Result.Insts.RayonIterFromParallelIteratorResult anyhow.Error (alloc.vec.Vec.Insts.RayonIterFromParallelIterator parallel.Counts))
      ⟨⟨par,parsed⟩,()⟩ = ok (.Ok v) ∧ v.val.length = parsed.val.length ∧
      ∀ (i : Nat) c, v.val[i]? = some c → ∀ p, parsed.val[i]? = some p → Counted c p.1.val := by
  obtain ⟨cs,run,len,good⟩ := fine_steps (E := anyhow.Error)
    (f := (parallel.collect_parallel.closure.Insts.CoreOpsFunctionFnTupleShared3PairVecRecVecResultCountsError eq hash).call ())
    (P := fun i c => ∀ p, parsed.val[i]? = some p → Counted c p.1.val) parsed.val fun i p at_ => by
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨a,_,is⟩ := h.items i _ p (List.getElem?_eq_getElem (by rw [h.long]; exact lt)) at_
      have view : (alloc.vec.Vec.deref p.1).val = p.1.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
      obtain ⟨c,run,good⟩ := count _ (alloc.vec.Vec.deref p.1) (alloc.vec.Vec.len p.2) p.2.val a (by rw [view]; exact is)
        (by rw [view]; exact h.keyed p (List.mem_of_getElem? at_)) (by simp) (by rw [view]; have := h.fits at_; omega)
      refine ⟨c,run,fun q at' => ?_⟩
      rw [at_] at at'; cases at'; rw [view] at good; exact good
  obtain ⟨v,all_,is⟩ := collect_all (gives_map _ _ (gives_iter par parsed) run) (by rw [len]; exact Nat.le_of_lt h.room)
  exact ⟨v,all_,by rw [is,len],by rw [is]; exact good⟩

theorem table (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (par : bald_par.Par) (h : Input all parsed each_) :
    ∃ parts m, rayon.iter.ParallelIterator.collect.default
      (rayon.iter.map.Map.Insts.RayonIterParallelIterator (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
        (rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice (Section K)))
        (parallel.collect_parallel.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared3SlicePairVecRecVecVecPairShared4KPairUsizeUsize eq hash))
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator (alloc.vec.Vec (K × (Std.Usize × Std.Usize)))) ⟨⟨⟨par,parsed,parallel.PART⟩⟩,()⟩ = ok parts ∧
      parallel.collect_parallel_loop0 eq hash parts ⟨[]⟩ = ok m ∧ Table eq (keys parsed.val) 0 m := by
  have room := h.room
  have whole := pieces_length parallel.PART.val parsed
  rw [part_size] at whole
  have up : parsed.val.length ≤ (bald_par.pieces parallel.PART.val parsed).length*1024 := by rw [part_size,whole]; omega
  have down : ∀ c, c < (bald_par.pieces parallel.PART.val parsed).length → c*1024 < parsed.val.length := by
    intro c lt; rw [part_size,whole] at lt; omega
  obtain ⟨ns,number,len,at_⟩ := numbers (bald_par.pieces parallel.PART.val parsed) (by rw [part_size,whole]; omega)
  obtain ⟨fs,run,len',good⟩ := steps
    (f := (parallel.collect_parallel.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared3SlicePairVecRecVecVecPairShared4KPairUsizeUsize eq hash).call ())
    (P := fun c f => Part (keys parsed.val) (c*1024) ((c+1)*1024) f.val) ns fun c x here => by
      obtain ⟨number_,piece⟩ := at_ c x here
      obtain ⟨n,part⟩ := x
      simp only at number_ piece
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp piece
      have start := down c lt
      have view := pieces_get parallel.PART.val parsed c lt
      rw [is,part_size] at view
      obtain ⟨s,mul,wrap,iss⟩ := Straight.timesSize n parallel.PART (by rw [part_size,number_]; omega)
      rw [part_size,number_] at iss
      have size : part.val.length = min 1024 (parsed.val.length-c*1024) := by rw [view]; simp
      obtain ⟨f,run,good⟩ := firsts eq hash same (keys parsed.val) s part (fun i x hx => by
          rw [view] at hx
          rw [iss]
          unfold keys
          have lt := (List.getElem?_eq_some_iff.mp hx).1
          rw [List.getElem?_take_of_lt (by rw [List.length_take] at lt; omega),List.getElem?_drop] at hx
          rw [List.getElem?_map,hx]; rfl) (by rw [iss,size]; omega) (by
          have less := keys_le part.val fun p m => h.keyed p (by rw [view] at m; exact List.mem_of_mem_drop (List.mem_of_mem_take m))
          have sub : part.val.Sublist parsed.val := by rw [view]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
          have : FrameGather.count part.val ≤ FrameGather.count parsed.val := sum_sub (fun p : Section K => p.1.val.length) sub
          have few := h.few
          have least : 2^32 ≤ Std.Usize.max+1 := by scalar_tac
          omega)
      refine ⟨f,?_,by rw [← iss]; exact good.right,fun i ks k a lt' hk mem => ?_⟩
      · have pure_ {α : Type} (x : α) : lift x = ok x := rfl
        have both := And.intro (And.intro mul wrap) @pure_
        simp only [parallel.collect_parallel.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared3SlicePairVecRecVecVecPairShared4KPairUsizeUsize.call,
          uncurry,both,bind_ok,run]
      · have low : i < parsed.val.length := by
          have := (List.getElem?_eq_some_iff.mp hk).1; unfold keys at this; simpa using this
        exact good.all i ks k (by omega) (by rw [iss,size]; omega) hk mem
  have g := gives_enumerate (inst := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice (Section K)) (gives_chunks par parsed parallel.PART) number
  obtain ⟨parts,collect,is⟩ := collect_ok (gives_map (parallel.collect_parallel.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared3SlicePairVecRecVecVecPairShared4KPairUsizeUsize eq hash) () g run)
    (by rw [len',len,part_size,whole]; omega)
  obtain ⟨m,merge,done_⟩ := merge_loop eq hash same (keys parsed.val) 1024 parts.val.length parts ⟨[]⟩ rfl (by rw [is]; exact good) fun k =>
    .inr ⟨rfl,fun i ks a hk => by
      have low : i < parsed.val.length := by
        have := (List.getElem?_eq_some_iff.mp hk).1; unfold keys at this; simpa using this
      rw [is,len',len] at a; omega⟩
  exact ⟨parts,m,collect,merge,done_⟩

/-- The first CIE for a key, as the table has it. -/
def look (m : std.collections.hash.map.HashMap K (Std.Usize × Std.Usize)) (k : K) : Option (Nat × Nat) :=
  (m.entries.find? fun e => decide (k = e.1)).map fun e => spot e.2

theorem look_is {eq : core.cmp.Eq K} (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    {m : std.collections.hash.map.HashMap K (Std.Usize × Std.Usize)} {k : K} {o : Option (Std.Usize × Std.Usize)}
    (find : std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries = ok o) : look m k = o.map spot := by
  have := std.collections.hash.map.HashMap.get.spec (core.borrow.Borrow.Blanket K) eq m k id (fun _ _ => rfl) (same k)
  unfold std.collections.hash.map.HashMap.get at this
  rw [find,ok.injEq] at this
  rw [this,Option.map_map]; rfl

theorem Input.read (h : Input all parsed each_) {eq : core.cmp.Eq K} (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    {m : std.collections.hash.map.HashMap K (Std.Usize × Std.Usize)}
    (t : Table eq (keys parsed.val) 0 m) : Read all.val parsed.val each_ (look m) := by
  refine ⟨h.long,h.same,h.items,h.keyed,fun k p => ?_⟩
  rcases t k with ⟨q,find,first⟩ | ⟨find,no⟩
  · rw [look_is same find,Option.map_some,Option.some_inj]
    exact ⟨fun e => e ▸ first,fun f => first.same f⟩
  · rw [look_is same find,Option.map_none]
    refine iff_of_false nofun ?_
    rintro ⟨_,ks,at_,is,_,_⟩
    exact no _ ks (Nat.zero_le _) at_ (List.mem_of_getElem? is)

theorem owned (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) (par : bald_par.Par) (h : Input all parsed each_)
    {m : std.collections.hash.map.HashMap K (Std.Usize × Std.Usize)} (t : Table eq (keys parsed.val) 0 m) {cs : alloc.vec.Vec parallel.Counts}
    (len : cs.val.length = parsed.val.length) (good : ∀ (i : Nat) c, cs.val[i]? = some c → ∀ p, parsed.val[i]? = some p → Counted c p.1.val) :
    ∃ v : alloc.vec.Vec parallel.Owned, rayon.iter.ParallelIterator.collect.default
      (rayon.iter.map.Map.Insts.RayonIterParallelIterator (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
        (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Section K)))
        (parallel.collect_parallel.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared3PairVecRecVecResultOwnedError eq hash))
      (core.result.Result.Insts.RayonIterFromParallelIteratorResult anyhow.Error (alloc.vec.Vec.Insts.RayonIterFromParallelIterator parallel.Owned))
      ⟨⟨⟨par,parsed⟩⟩,(m,cs)⟩ = ok (.Ok v) ∧ v.val.length = parsed.val.length ∧
      ∀ (i : Nat) o, v.val[i]? = some o → ∀ p, parsed.val[i]? = some p → Owns o (look m) i p.2.val (rows 0 p.1.val) := by
  obtain ⟨ns,number,lenn,at_⟩ := numbers parsed.val (Nat.le_of_lt h.room)
  obtain ⟨os,run,len',good'⟩ := fine_steps (E := anyhow.Error)
    (f := (parallel.collect_parallel.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared3PairVecRecVecResultOwnedError eq hash).call (m,cs))
    (P := fun i o => ∀ p, parsed.val[i]? = some p → Owns o (look m) i p.2.val (rows 0 p.1.val)) ns fun i x here => by
      obtain ⟨number_,there⟩ := at_ i x here
      obtain ⟨n,p⟩ := x
      simp only at number_ there
      subst number_
      have lt := (List.getElem?_eq_some_iff.mp there).1
      have hc := List.getElem?_eq_getElem (l := cs.val) (i := n.val) (by omega)
      have right := good _ _ hc p there
      generalize cs.val[n.val] = c at hc right
      have viewk : (alloc.vec.Vec.deref p.2).val = p.2.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
      have viewc : (alloc.vec.Vec.deref c.cies).val = c.cies.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
      have keyed := h.keyed p (List.mem_of_getElem? there)
      obtain ⟨o,run,owns⟩ := own eq hash m (look m) n (alloc.vec.Vec.deref c.cies) (alloc.vec.Vec.deref p.2) (by
          have := congrArg List.length right.cies
          rw [List.length_map] at this
          rw [viewk,viewc]; omega) (by
          rw [viewc,right.cies]
          have := h.fits there
          have le : ∀ (rs : List Rec) (n : Nat), ((rows n rs).map (·.2)).sum ≤ bytes rs := by
            intro rs
            induction rs with
            | nil => intro n; simp [rows]
            | cons r rs ih =>
              intro n
              have a := ih n
              have b := ih (n+1)
              have cut : bytes (r :: rs) = r.len.val+bytes rs := by simp [bytes]
              rw [cut]; unfold rows; split <;> [skip; simp only [List.map_cons,List.sum_cons]] <;> omega
          have := le p.1.val 0
          omega) (by
          rw [viewk]
          intro k mem
          rcases t k with ⟨q,find,_⟩ | ⟨_,no⟩
          · exact ⟨q,find,look_is same find⟩
          · exact absurd mem (no n.val p.2.val (Nat.zero_le _) (by unfold keys; rw [List.getElem?_map,there]; rfl)))
      rw [viewk,viewc,right.cies] at owns
      refine ⟨o,?_,fun q at' => ?_⟩
      · simp only [parallel.collect_parallel.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared3PairVecRecVecResultOwnedError.call,uncurry,at_vec hc,bind_ok,run]
      · rw [there] at at'; cases at'; exact owns
  have g := gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Section K)) (gives_iter par parsed) number
  obtain ⟨v,collect,is⟩ := collect_all (gives_map _ _ g run) (by rw [len',lenn]; exact Nat.le_of_lt h.room)
  exact ⟨v,collect,by rw [is,len',lenn],by rw [is]; exact good'⟩

/-- The whole output. -/
abbrev whole (parsed : Slice (Section K)) (each_ : List (List (Item K))) : List (Item K × Nat) := outs each_ parsed.val.length

variable {F : K → Option (Nat × Nat)} {cs : alloc.vec.Vec parallel.Counts} {os : alloc.vec.Vec parallel.Owned}

/-- What the first passes say of each section. -/
structure Known (parsed : Slice (Section K)) (F : K → Option (Nat × Nat)) (cs : alloc.vec.Vec parallel.Counts) (os : alloc.vec.Vec parallel.Owned) : Prop where
  counts : cs.val.length = parsed.val.length
  count : ∀ (i : Nat) c, cs.val[i]? = some c → ∀ p, parsed.val[i]? = some p → Counted c p.1.val
  owns : os.val.length = parsed.val.length
  own : ∀ (i : Nat) o, os.val[i]? = some o → ∀ p, parsed.val[i]? = some p → Owns o F i p.2.val (rows 0 p.1.val)

theorem begins (h : Input all parsed each_) (r : Read all.val parsed.val each_ F) (k : Known parsed F cs os) :
    ∃ w, parallel.starts (alloc.vec.Vec.deref cs) (alloc.vec.Vec.deref os) = ok w ∧ w.val.length = parsed.val.length+1 ∧
      ∀ i ≤ parsed.val.length, ∃ x, w.val[i]? = some x ∧ x.1.val = (outs each_ i).length ∧ x.2.val = lengths (outs each_ i) := by
  have viewc : (alloc.vec.Vec.deref cs).val = cs.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have viewo : (alloc.vec.Vec.deref os).val = os.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have long := k.counts
  have := FrameStarts.starts (alloc.vec.Vec.deref cs) (alloc.vec.Vec.deref os) (by rw [viewc,viewo,k.counts,k.owns]) (by rw [viewc,long]; exact h.room)
    (fun i => ((outs each_ i).length,lengths (outs each_ i))) (by simp [outs,lengths]) (fun i c o hc ho => by
      rw [viewc] at hc; rw [viewo] at ho
      have at_ := List.getElem?_eq_getElem (l := parsed.val) (i := i) (by have := (List.getElem?_eq_some_iff.mp hc).1; omega)
      have a := k.count i c hc _ at_
      have b := k.own i o ho _ at_
      obtain ⟨x,y,_⟩ := r.size at_
      have kept := congrArg List.length b.kept
      rw [List.length_map] at kept
      apply Prod.ext <;> simp only
      · rw [x,a.fdes,kept]; rfl
      · rw [y,a.bytes,b.bytes]; rfl) (fun i le => by
      rw [viewc,long] at le
      have := r.bound i le
      have := h.few; have := h.small
      constructor <;> simp only <;> omega)
  rw [viewc,long] at this
  exact this

theorem linked (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (par : bald_par.Par) (h : Input all parsed each_) (r : Read all.val parsed.val each_ F)
    (k : Known parsed F cs os) {w : alloc.vec.Vec (Std.Usize × Std.U64)}
    (starts : ∀ i ≤ parsed.val.length, ∃ x, w.val[i]? = some x ∧ x.1.val = (outs each_ i).length ∧ x.2.val = lengths (outs each_ i)) :
    ∃ v : alloc.vec.Vec (alloc.vec.Vec (EhFrameFragmentId × Bool)), rayon.iter.ParallelIterator.collect.default
      (rayon.iter.map.Map.Insts.RayonIterParallelIterator (rayon.range.Iter.Insts.RayonIterParallelIterator Usize.Insts.RayonRangePrivateRangeInteger)
        (parallel.collect_parallel.closure_3.Insts.CoreOpsFunctionFnTupleUsizeResultVecPairEhFrameFragmentIdBoolError eq hash))
      (core.result.Result.Insts.RayonIterFromParallelIteratorResult anyhow.Error
        (alloc.vec.Vec.Insts.RayonIterFromParallelIterator (alloc.vec.Vec (EhFrameFragmentId × Bool))))
      ⟨⟨par,⟨0#usize,Slice.len parsed⟩⟩,(os,cs,w)⟩ = ok (.Ok v) ∧ v.val.length = parsed.val.length ∧
      ∀ (i : Nat) ids, v.val[i]? = some ids → ∀ p, parsed.val[i]? = some p → ∀ (j : Nat) key, p.2.val[j]? = some key →
        ∃ id : Std.U32, ids.val[j]? = some (id,mine F i p.2.val j) ∧ owner (whole parsed each_) key = some id.val := by
  have viewc : (alloc.vec.Vec.deref cs).val = cs.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have viewo : (alloc.vec.Vec.deref os).val = os.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have vieww : (alloc.vec.Vec.deref w).val = w.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have lenr : (rayon.range.IterUsize.items ⟨0#usize,Slice.len parsed⟩).length = parsed.val.length := by simp [rayon.range.IterUsize.items]
  obtain ⟨vs,run,len,good⟩ := fine_steps (E := anyhow.Error)
    (f := (parallel.collect_parallel.closure_3.Insts.CoreOpsFunctionFnTupleUsizeResultVecPairEhFrameFragmentIdBoolError eq hash).call (os,cs,w))
    (P := fun i ids => ∀ p, parsed.val[i]? = some p → ∀ (j : Nat) key, p.2.val[j]? = some key →
        ∃ id : Std.U32, ids.val[j]? = some (id,mine F i p.2.val j) ∧ owner (whole parsed each_) key = some id.val)
    (rayon.range.IterUsize.items ⟨0#usize,Slice.len parsed⟩) fun i n here => by
      obtain ⟨number_,low⟩ := range_get _ _ here
      have number_ : n.val = i := by simpa using number_
      subst number_
      have low : n.val < parsed.val.length := by simpa using low
      have lo : n.val < os.val.length := by have := k.owns; omega
      have ho := List.getElem?_eq_getElem (l := os.val) (i := n.val) lo
      have at_ := List.getElem?_eq_getElem (l := parsed.val) (i := n.val) low
      generalize parsed.val[n.val] = p at at_
      have right := k.own _ _ ho p at_
      generalize os.val[n.val] = o at ho right
      have views : (alloc.vec.Vec.deref o.owners).val = o.owners.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
      have owner_of {j : Nat} {q : Std.Usize × Std.Usize} (hq : o.owners.val[j]? = some q) : ∃ key, p.2.val[j]? = some key ∧ F key = some (spot q) := by
        have := get_of_map right.owners hq
        rw [List.getElem?_map,Option.map_eq_some_iff] at this
        exact this
      obtain ⟨ids,run,len,all_⟩ := FrameStarts.link n (alloc.vec.Vec.deref cs) (alloc.vec.Vec.deref os) (alloc.vec.Vec.deref w)
        (fun j id => ∀ key, p.2.val[j]? = some key → owner (whole parsed each_) key = some id.val) (alloc.vec.Vec.deref o.owners) fun j q hq => by
          rw [views] at hq
          obtain ⟨key,is,own⟩ := owner_of hq
          obtain ⟨p',row,at',inside,hr,final⟩ := r.place (a := q.1.val) (b := q.2.val) own
          have lt' := (List.getElem?_eq_some_iff.mp at').1
          obtain ⟨st,hs,st1,_⟩ := starts q.1.val (Nat.le_of_lt lt')
          have hc' := List.getElem?_eq_getElem (l := cs.val) (i := q.1.val) (by have := k.counts; omega)
          have ho' := List.getElem?_eq_getElem (l := os.val) (i := q.1.val) (by have := k.owns; omega)
          have cies := (k.count _ _ hc' p' at').cies
          have kept := (k.own _ _ ho' p' at').kept
          rw [← cies,List.getElem?_map,Option.map_eq_some_iff] at hr
          obtain ⟨row',hr,rfl⟩ := hr
          have bound : (outs each_ q.1.val).length+(pair row').1+(FrameShare.first (mine F q.1.val p'.2.val) 0 q.2.val).length < 2^32 := by
            obtain ⟨e,there,_⟩ := owner_there final
            have a := (List.getElem?_eq_some_iff.mp there).1
            have b := (r.bound _ (Nat.le_refl _)).1
            have := h.few
            omega
          obtain ⟨id,frag,isid⟩ := FrameStarts.fragment (alloc.vec.Vec.deref cs) (alloc.vec.Vec.deref os) (alloc.vec.Vec.deref w) q
            (by rw [viewc]; exact hc') (by rw [viewo]; exact ho') (by rw [vieww]; exact hs) hr (mine F q.1.val p'.2.val) p'.2.val.length kept
            (Nat.le_of_lt inside) (by rw [st1]; exact bound)
          refine ⟨id,frag,fun key' is' => ?_⟩
          rw [is] at is'; cases is'
          rw [final,isid,st1]; rfl
      refine ⟨ids,?_,fun p' at' j key is => ?_⟩
      · simp only [parallel.collect_parallel.closure_3.Insts.CoreOpsFunctionFnTupleUsizeResultVecPairEhFrameFragmentIdBoolError.call,uncurry,at_vec ho,bind_ok,run]
      · rw [at_] at at'; cases at'
        have long := congrArg List.length right.owners
        simp only [List.length_map] at long
        have lt := (List.getElem?_eq_some_iff.mp is).1
        have li : j < ids.val.length := by rw [len,views]; omega
        have there := List.getElem?_eq_getElem (l := ids.val) (i := j) li
        obtain ⟨q,hq,own,flag⟩ := all_ j _ there
        rw [views] at hq
        obtain ⟨key',is',own'⟩ := owner_of hq
        rw [is] at is'; cases is'
        refine ⟨ids.val[j].1,?_,own key is⟩
        rw [there]
        congr 1
        refine Prod.ext rfl (flag.trans ?_)
        unfold mine
        rw [is,Option.bind_some,own']; simp
  obtain ⟨v,collect,is⟩ := collect_all (gives_map _ _ (gives_numbers par ⟨0#usize,Slice.len parsed⟩) run) (by rw [len,lenr]; exact Nat.le_of_lt h.room)
  exact ⟨v,collect,by rw [is,len,lenr],by rw [is]; exact good⟩

/-- Sections that each add their own part add up to the output. -/
theorem joined {fss : List (List Frag)} (same : fss.length = parsed.val.length) (more : Nat → List (Item K × Nat))
    (grow : ∀ i < parsed.val.length, outs each_ (i+1) = outs each_ i ++ more i)
    (parts : ∀ (i : Nat) fs, fss[i]? = some fs → List.Forall₂ Draws fs (more i) ∧
      FrameCollect.Tight (lengths (outs each_ i)) fs (lengths (outs each_ (i+1)))) :
    List.Forall₂ Draws fss.flatten (whole parsed each_) ∧ FrameCollect.Tight 0 fss.flatten (lengths (whole parsed each_)) := by
  suffices ∀ i ≤ parsed.val.length, List.Forall₂ Draws (fss.take i).flatten (outs each_ i) ∧
      FrameCollect.Tight 0 (fss.take i).flatten (lengths (outs each_ i)) by
    have := this _ (Nat.le_refl _)
    rwa [← same,List.take_length,same] at this
  intro i
  induction i with
  | zero => intro _; exact ⟨by simp [outs],by simp [outs,lengths,FrameCollect.Tight]⟩
  | succ i ih =>
    intro le
    have ⟨a,b⟩ := ih (by omega)
    have at_ := List.getElem?_eq_getElem (l := fss) (i := i) (by omega)
    obtain ⟨c,d⟩ := parts i _ at_
    rw [List.take_add_one,at_]
    simp only [Option.toList_some,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    refine ⟨?_,tight_append b d⟩
    rw [grow i (by omega)]
    exact List.rel_append a c

theorem drawn (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (par : bald_par.Par) (h : Input all parsed each_) (r : Read all.val parsed.val each_ F)
    {w : alloc.vec.Vec (Std.Usize × Std.U64)}
    (starts : ∀ i ≤ parsed.val.length, ∃ x, w.val[i]? = some x ∧ x.1.val = (outs each_ i).length ∧ x.2.val = lengths (outs each_ i))
    {v : alloc.vec.Vec (alloc.vec.Vec (EhFrameFragmentId × Bool))} (len : v.val.length = parsed.val.length)
    (ids : ∀ (i : Nat) ids, v.val[i]? = some ids → ∀ p, parsed.val[i]? = some p → ∀ (j : Nat) key, p.2.val[j]? = some key →
        ∃ id : Std.U32, ids.val[j]? = some (id,mine F i p.2.val j) ∧ owner (whole parsed each_) key = some id.val) :
    ∃ out : alloc.vec.Vec Frag, bald_parallel_write.runs.collect
        (parallel.collect_parallel.closure_5.Insts.CoreOpsFunctionFnTupleUsizeUsize eq hash)
        (rayon.iter.map.Map.Insts.RayonIterIndexedParallelIterator (rayon.iter.enumerate.Enumerate.Insts.RayonIterIndexedParallelIteratorPairUsizeClause0_Clause0_Item
          (rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator (alloc.vec.Vec (EhFrameFragmentId × Bool))))
          (parallel.collect_parallel.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeVecPairEhFrameFragmentIdBoolRun eq hash))
        parallel.Run.Insts.CoreIterTraitsExact_sizeExactSizeIteratorFrag ⟨⟨⟨par,v⟩⟩,(w,all,parsed)⟩ w = ok out ∧
      List.Forall₂ Draws out.val (whole parsed each_) ∧ FrameCollect.Tight 0 out.val (lengths (whole parsed each_)) := by
  have room := h.room
  have least : 2^32 ≤ Std.Usize.max+1 := by scalar_tac
  obtain ⟨ns,number,lenn,at_⟩ := numbers v.val (by omega)
  -- The runs.
  obtain ⟨rs,make,lenr,good⟩ := steps
    (f := (parallel.collect_parallel.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeVecPairEhFrameFragmentIdBoolRun eq hash).call (w,all,parsed))
    (P := fun i run => ∃ s p cies, all.val[i]? = some s ∧ parsed.val[i]? = some p ∧ v.val[i]? = some cies ∧ run.section = s ∧
      run.records.val = p.1.val ∧ run.next.val = 0 ∧ run.cies = cies ∧ run.met.val = 0 ∧ run.out_off.val = lengths (outs each_ i) ∧
      (outs each_ i).length+run.left.val = (outs each_ (i+1)).length) ns fun i x here => by
      obtain ⟨number_,there⟩ := at_ i x here
      obtain ⟨n,cies⟩ := x
      simp only at number_ there
      subst number_
      have lt := (List.getElem?_eq_some_iff.mp there).1
      rw [len] at lt
      have hp := List.getElem?_eq_getElem (l := parsed.val) (i := n.val) lt
      have hs := List.getElem?_eq_getElem (l := all.val) (i := n.val) (by rw [h.long]; exact lt)
      obtain ⟨x,hx,x1,x2⟩ := starts n.val (Nat.le_of_lt lt)
      obtain ⟨y,hy,y1,_⟩ := starts (n.val+1) lt
      have ⟨size,_⟩ := r.size hp
      obtain ⟨m,add,wrap,ism⟩ := Straight.plusSize n 1#usize (by simp; omega)
      have ism : m.val = n.val+1 := by simpa using ism
      obtain ⟨l,sub,wrap',isl⟩ := Straight.minusSize y.1 x.1 (by omega)
      have view : (alloc.vec.Vec.deref parsed.val[n.val].1).val = parsed.val[n.val].1.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
      refine ⟨⟨all.val[n.val]'(by rw [h.long]; exact lt),alloc.vec.Vec.deref parsed.val[n.val].1,0#usize,cies,0#usize,x.2,l⟩,?_,
        _,_,cies,hs,hp,there,rfl,view,rfl,rfl,rfl,x2,by simp only; omega⟩
      have pure_ {α : Type} (x : α) : lift x = ok x := rfl
      have both := And.intro (And.intro add wrap) (And.intro (And.intro sub wrap') @pure_)
      simp only [parallel.collect_parallel.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeVecPairEhFrameFragmentIdBoolRun.call,uncurry,at_vec hx,bind_ok,
        both,at_vec (show w.val[m.val]? = some y by rw [ism]; exact hy),at_slice hs,at_slice hp]
  obtain ⟨its,drive,are⟩ := gives_map (parallel.collect_parallel.closure_4.Insts.CoreOpsFunctionFnTuplePairUsizeVecPairEhFrameFragmentIdBoolRun eq hash) (w,all,parsed)
    (gives_enumerate (inst := rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator (alloc.vec.Vec (EhFrameFragmentId × Bool))) (gives_vec par v) number) make
  obtain ⟨ms,number',lenm,at'⟩ := numbers rs (by omega)
  have offset (i : Std.Usize) (le : i.val ≤ parsed.val.length) : ∃ x : Std.Usize,
      parallel.collect_parallel.closure_5.Insts.CoreOpsFunctionFnTupleUsizeUsize.call eq hash w i = ok x ∧ x.val = (outs each_ i.val).length := by
    obtain ⟨x,hx,x1,_⟩ := starts i.val le
    exact ⟨x.1,by simp only [parallel.collect_parallel.closure_5.Insts.CoreOpsFunctionFnTupleUsizeUsize.call,at_vec hx,bind_ok,uncurry],x1⟩
  -- Their records.
  let more i := adds (outs each_ i) ((each_[i]?).getD [])
  have grow : ∀ i < parsed.val.length, outs each_ (i+1) = outs each_ i ++ more i := by
    intro i lt
    obtain ⟨_,a,_,here,_⟩ := r.get (List.getElem?_eq_getElem lt)
    simp only [more,here,Option.getD_some]
    rw [outs_succ here,fold_adds]
  obtain ⟨fss,ran,lenf,parts⟩ := steps (f := fun (x : Std.Usize × parallel.Run) => do
      let start ← (parallel.collect_parallel.closure_5.Insts.CoreOpsFunctionFnTupleUsizeUsize eq hash).call w x.1
      let after ← x.1 + 1#usize
      let stop ← (parallel.collect_parallel.closure_5.Insts.CoreOpsFunctionFnTupleUsizeUsize eq hash).call w after
      let len ← stop - start
      let hint ← parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.size_hint x.2
      massert (hint = (len,some len))
      bald_par.exactly FrameRun.next len.val x.2)
    (P := fun i fs => List.Forall₂ Draws fs (more i) ∧ FrameCollect.Tight (lengths (outs each_ i)) fs (lengths (outs each_ (i+1)))) ms fun i x here => by
      obtain ⟨number_,there⟩ := at' i x here
      obtain ⟨n,run⟩ := x
      simp only at number_ there
      subst number_
      obtain ⟨s,p,cies,hs,hp,hv,sec,recs,next_,cies_,met,off,left⟩ := good _ _ there
      have lt := (List.getElem?_eq_some_iff.mp hp).1
      obtain ⟨start,begin_,iss⟩ := offset n (Nat.le_of_lt lt)
      obtain ⟨m,add,wrap,ism⟩ := Straight.plusSize n 1#usize (by simp; omega)
      have ism : m.val = n.val+1 := by simpa using ism
      obtain ⟨stop,end_,ise⟩ := offset m (by omega)
      rw [ism] at ise
      obtain ⟨l,sub,wrap',isl⟩ := Straight.minusSize stop start (by omega)
      obtain rfl : l = run.left := UScalar.eq_of_val_eq (by omega)
      obtain ⟨s',a,hs',here',is⟩ := r.get hp
      rw [hs] at hs'; cases hs'
      have more_ : more n.val = adds (outs each_ n.val) a := by simp only [more,here',Option.getD_some]
      have bound' : lengths (outs each_ n.val)+bytes p.1.val < 2^64 := by
        have := r.fits hp; have := h.small; omega
      obtain ⟨fs,exact_,draws,tight⟩ := FrameRun.made (mine F n.val p.2.val) s p.2.val (whole parsed each_) p.1.val p.2.val [] a (outs each_ n.val) run 0 sec
        (by rw [recs,next_]; rfl) is rfl met (h.keyed p (List.mem_of_getElem? hp)) (r.new hp (r.known n.val (Nat.le_of_lt lt))) (by simp)
        (by rw [cies_]; exact ids _ _ hv p hp) (by rw [← outs_succ here']; exact outs_grow lt) (by
          have := congrArg List.length (grow n.val lt)
          rw [List.length_append,more_] at this; omega) (by rw [off]; exact bound')
      refine ⟨fs,?_,by rw [more_]; exact draws,?_⟩
      · have pure_ {α : Type} (x : α) : lift x = ok x := rfl
        have both := And.intro (And.intro add wrap) (And.intro (And.intro sub wrap') @pure_)
        simp only [begin_,end_,both,bind_ok,parallel.Run.Insts.CoreIterTraitsIteratorIteratorFrag.size_hint,massert,ite_true,exact_]
      · rw [off] at tight
        rw [grow n.val lt,lengths_append,more_]; exact tight
  obtain ⟨draws,tight⟩ := joined (each_ := each_) (parsed := parsed) (by omega) more grow parts
  have few : (whole parsed each_).length ≤ FrameGather.count parsed.val := (r.bound _ (Nat.le_refl _)).1
  obtain ⟨out,vec,is⟩ := vec_ok (xs := fss.flatten) (by have := draws.length_eq; have := h.few; omega)
  refine ⟨out,?_,by rw [is]; exact draws,by rw [is]; exact tight⟩
  obtain ⟨zero,first_,isz⟩ := offset 0#usize (by simp)
  have isz : zero = 0#usize := UScalar.eq_of_val_eq (by rw [isz]; simp [outs])
  subst isz
  simp only [bald_parallel_write.runs.collect]
  refine (congrArg (fun m => m >>= _) drive).trans ((bind_ok _ _).trans ?_)
  simp only [bald_par.collectRuns,first_,bind_ok,massert,ite_true,are,number']
  refine (congrArg (fun m => m >>= fun parts => bald_par.vec parts.flatten) ran).trans ((bind_ok _ _).trans vec)

/-- The FDEs of all sections. -/
theorem summed (r : Read all.val parsed.val each_ F) (k : Known parsed F cs os) :
    ((cs.val.map (·.fdes)).map UScalar.val).sum = ((whole parsed each_).filter fun x => isFde x.1.record).length := by
  suffices ∀ i ≤ parsed.val.length, (((cs.val.take i).map (·.fdes)).map UScalar.val).sum = ((outs each_ i).filter fun x => isFde x.1.record).length by
    have := this _ (Nat.le_refl _)
    rwa [← k.counts,List.take_length,k.counts] at this
  intro i
  induction i with
  | zero => intro _; simp [outs]
  | succ i ih =>
    intro le
    have at_ := List.getElem?_eq_getElem (l := parsed.val) (i := i) (by omega)
    have hc := List.getElem?_eq_getElem (l := cs.val) (i := i) (by have := k.counts; omega)
    have one := (k.count i _ hc _ at_).fdes
    have ⟨_,_,more⟩ := r.size at_
    rw [more,← ih (by omega),← one,List.take_add_one,hc]
    simp only [Option.toList_some,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem fde_count (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (h : Input all parsed each_) (r : Read all.val parsed.val each_ F) (k : Known parsed F cs os) :
    let sum := core.iter.traits.iterator.Iterator.sum.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter parallel.Counts)
      (parallel.collect_parallel.closure_6.Insts.CoreOpsFunctionFnMutTupleShared3CountsUsize eq hash))
    ∃ n, (sum core.iter.traits.accum.checked.SumUsize ⟨⟨alloc.vec.Vec.deref cs,0⟩,()⟩ = ok n ∧
        sum core.iter.traits.accum.wrapping.SumUsize ⟨⟨alloc.vec.Vec.deref cs,0⟩,()⟩ = ok n) ∧
      n.val = ((whole parsed each_).filter fun x => isFde x.1.record).length := by
  have total := summed r k
  have few : (whole parsed each_).length ≤ FrameGather.count parsed.val := (r.bound _ (Nat.le_refl _)).1
  have least : 2^32 ≤ Std.Usize.max+1 := by scalar_tac
  have source : (core.iter.traits.iterator.IteratorSliceIter parallel.Counts).Yields ⟨alloc.vec.Vec.deref cs,0⟩ cs.val := by
    simpa only [List.drop_zero,alloc.vec.Vec.deref,Slice.from_val] using core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref cs) 0
  have mapped := source.map (parallel.collect_parallel.closure_6.Insts.CoreOpsFunctionFnMutTupleShared3CountsUsize eq hash) () (·.fdes) (fun _ _ => rfl)
  obtain ⟨n,checked,wrapping,value⟩ := mapped.sumUsize (by
    rw [total]
    have := List.length_filter_le (fun x : Item K × Nat => isFde x.1.record) (whole parsed each_)
    have := h.few
    omega)
  exact ⟨n,⟨checked,wrapping⟩,value.trans total⟩

/-- **The collector for large links returns what the one for small links returns** (`FrameGather.collected`): the same records at the
same places, with the same links from FDEs to CIEs, whatever the workers do. -/
theorem gathered (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (par : bald_par.Par) (all : Slice InputSectionId) (parsed : Slice (Section K)) (long : all.val.length = parsed.val.length)
    (its : List (Item K)) (is : link (all.val.zip parsed.val) = some its) (keyed : ∀ p ∈ parsed.val, (rows 0 p.1.val).length = p.2.val.length)
    (few : FrameGather.count parsed.val < 2^32) (small : total parsed.val+4 < 2^64) (room : parsed.val.length < Std.Usize.max) :
    ∃ eh out, parallel.collect_parallel eq hash par all parsed = ok (.Ok eh) ∧ Collected eh out ∧ Whole [] its out := by
  obtain ⟨each_,sames,rfl,items⟩ := split all.val parsed.val its long is
  have h : Input all parsed each_ := ⟨long,sames,items,keyed,few,small,room⟩
  obtain ⟨cs,run1,lenc,goodc⟩ := counted eq hash par h
  obtain ⟨parts,m,run2,run3,t⟩ := table eq hash same par h
  have r := h.read same t
  obtain ⟨os,run4,leno,goodo⟩ := owned eq hash same par h t lenc goodc
  have k : Known parsed (look m) cs os := ⟨lenc,goodc,leno,goodo⟩
  obtain ⟨w,run5,_,starts⟩ := begins h r k
  obtain ⟨v,run6,lenv,ids⟩ := linked eq hash par h r k starts
  obtain ⟨frags,run7,draws,tight⟩ := drawn eq hash par h r starts lenv ids
  obtain ⟨n,run8,fdes⟩ := fde_count eq hash h r k
  obtain ⟨last,hl,_,size⟩ := starts _ (Nat.le_refl _)
  have hl : w.val[(Slice.len parsed).val]? = some last := by simpa using hl
  have out_is : whole parsed each_ = each_.flatten.foldl place [] := by
    show (each_.take parsed.val.length).flatten.foldl place [] = _
    rw [← sames,List.take_length]
  obtain ⟨fresh,made⟩ : ∃ d, EhFrames.Insts.CoreDefaultDefault.default = ok d := by
    simp [EhFrames.Insts.CoreDefaultDefault.default,alloc.rcs.arc.Arc.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,bald_eh_frame_policy.Table.Insts.CoreDefaultDefault.default,
      bald_eh_frame_policy.Input.Insts.CoreDefaultDefault.default]
  have none_ : frags.val = [] ↔ whole parsed each_ = [] := by
    have := draws.length_eq
    rw [← List.length_eq_zero_iff,this,List.length_eq_zero_iff]
  obtain ⟨z,add_,isz⟩ : ∃ z : Std.U64, ((if decide (frags.val = []) then ok last.2 else last.2 + 4#u64) = ok z ∧
      (if decide (frags.val = []) then ok last.2 else ok (last.2.wrapping_add 4#u64)) = ok z) ∧
      z.val = lengths (whole parsed each_)+if whole parsed each_ = [] then 0 else 4 := by
    by_cases empty : frags.val = []
    · refine ⟨last.2,?_,by rw [ite_eq_left (none_.mp empty),size]; rfl⟩
      simp [empty]
    · have bound := (r.bound _ (Nat.le_refl _)).2
      obtain ⟨z,add,wrap,isz⟩ := Straight.plus64 last.2 4#u64 (by rw [size]; simp only [Std.U64.max,Std.U64.numBits]; simp; omega)
      refine ⟨z,?_,by rw [isz,size,ite_eq_right fun h => empty (none_.mpr h)]; rfl⟩
      simp [empty,add,wrap]
  refine ⟨{fresh with frags := frags, size := z, fde_count := n},whole parsed each_,?_,⟨draws,tight,isz,fdes⟩,?_⟩
  · have part : ¬parallel.PART.val = 0 := by rw [part_size]; decide
    have none : alloc.vec.Vec.is_empty frags = ok (decide (frags.val = [])) := by simp [alloc.vec.Vec.is_empty]
    unfold parallel.collect_parallel
    simp only [bald_par.Par.iter,bald_par.Par.chunks,bald_par.Par.into_iter,rayon.iter.IntoParallelRefIterator.Blanket,
      SharedDataSlice.Insts.RayonIterIntoParallelIteratorIterSharedDataT,core.ops.range.Range.Insts.RayonIterIntoParallelIteratorIterClause0_Item,
      alloc.vec.Vec.Insts.RayonIterIntoParallelIteratorIntoIterT,alloc.vec.Vec.Insts.RayonIterIntoParallelIterator,
      rayon.iter.ParallelIterator.map.default,part,ite_false,
      rayon.iter.IndexedParallelIterator.enumerate.default,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      core.result.Result.Insts.CoreOpsTry.branch,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,
      bald_par.Adapts.adapted,id,uncurry,run1,run2,run3,run4,run5,run6,run7,run8,at_vec hl,alloc.rcs.arc.Arc.new,made,none,add_,bind_ok]
  · rw [out_is]
    exact link_whole _ [] _ (fun _ _ _ h => by simp at h) is

#print axioms gathered
end FrameParallel
