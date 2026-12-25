module
public import ParModel
@[expose] public section

/-! When the operations of `ParModel` give the sequential result, for every `Par`. -/
open Aeneas Aeneas.Std Result bald_par
namespace ParLaws

variable {α β Self Item : Type}

@[simp] theorem runs_items (c : Cut) (xs : List α) : (c.runs xs).items = xs := by
  induction c generalizing xs with
  | whole => rfl
  | «at» n l r hl hr => simp [Cut.runs,Runs.items,hl,hr]

@[simp] theorem of_all (par : Par) (xs : List α) : (Items.of par xs).all = xs := runs_items _ _

theorem each_ok (f : α → Result β) (P : α → β → Prop) : ∀ xs : List α, (∀ x ∈ xs, ∃ y, f x = ok y ∧ P x y) →
    ∃ ys, each f xs = ok ys ∧ List.Forall₂ P xs ys
  | [], _ => ⟨[],rfl,.nil⟩
  | x :: xs, h => by
    obtain ⟨y,run,py⟩ := h x (by simp)
    obtain ⟨ys,rest,pys⟩ := each_ok f P xs fun z hz => h z (by simp [hz])
    exact ⟨y :: ys,by simp [each,run,rest],.cons py pys⟩

theorem each_pure (f : α → Result β) (g : α → β) (xs : List α) (h : ∀ x ∈ xs, f x = ok (g x)) :
    each f xs = ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [each,h x (by simp),ih fun z hz => h z (by simp [hz])]

theorem each_append {f : α → Result β} : ∀ {xs ys : List α} {out : List β}, each f (xs ++ ys) = ok out →
    ∃ a b, each f xs = ok a ∧ each f ys = ok b ∧ out = a ++ b
  | [], ys, out, h => ⟨[],out,rfl,h,rfl⟩
  | x :: xs, ys, out, h => by
    simp only [List.cons_append,each] at h
    cases hx : f x with
    | ret y =>
      cases hr : each f (xs ++ ys) with
      | ret rest =>
        obtain ⟨a,b,ha,hb,rfl⟩ := each_append hr
        rw [hx,hr] at h
        simp only [bind_ok,ok.injEq] at h
        exact ⟨y :: a,b,by simp [each,hx,ha],hb,h.symm⟩
      | vis e k => rw [hx,hr] at h; simp at h
      | div => rw [hx,hr] at h; simp at h
    | vis e k => rw [hx] at h; simp at h
    | div => rw [hx] at h; simp at h

/-- A step on each run that gives the whole answer when the answers are put together. -/
theorem mapRuns_ok (f : Nat → List α → Result (List β))
    (split : ∀ n xs ys out, f n (xs ++ ys) = ok out → ∃ a b, f n xs = ok a ∧ f (n + xs.length) ys = ok b ∧ out = a ++ b) :
    ∀ (r : Runs α) (n : Nat) (out : List β), f n r.items = ok out → ∃ r', r.mapRuns f n = ok r' ∧ r'.items = out
  | .one xs, n, out, h => ⟨.one out,by simp [Runs.mapRuns,show f n xs = ok out from h],rfl⟩
  | .two l r, n, out, h => by
    obtain ⟨a,b,ha,hb,rfl⟩ := split n l.items r.items out h
    obtain ⟨l',hl,il⟩ := mapRuns_ok f split l n a ha
    obtain ⟨r',hr,ir⟩ := mapRuns_ok f split r _ b hb
    exact ⟨.two l' r',by simp [Runs.mapRuns,hl,hr],by simp [Runs.items,il,ir]⟩

/-- The parallel iterator `i` produces `xs`, however it is cut. -/
def Gives (inst : rayon.iter.ParallelIterator Self Item) (i : Self) (xs : List Item) : Prop :=
  ∃ r, inst.drive i = ok r ∧ r.all = xs

theorem gives_iter (par : Par) (s : Slice α) :
    Gives (rayon.slice.Iter.Insts.RayonIterParallelIteratorSharedDataT α) ⟨par,s⟩ s.val := ⟨_,rfl,of_all _ _⟩

theorem gives_iter_mut (par : Par) (s : Slice α) :
    Gives (rayon.slice.IterMut.Insts.RayonIterParallelIteratorMutDataT α) ⟨par,s⟩ s.val := ⟨_,rfl,of_all _ _⟩

theorem gives_vec (par : Par) (v : alloc.vec.Vec α) :
    Gives (rayon.vec.IntoIter.Insts.RayonIterParallelIterator α) ⟨par,v⟩ v.val := ⟨_,rfl,of_all _ _⟩

theorem gives_range (par : Par) (r : core.ops.range.Range Std.Usize) :
    Gives rayon.range.IterUsize.Insts.RayonIterParallelIteratorUsize ⟨par,r⟩ (rayon.range.IterUsize.items r) :=
  ⟨_,rfl,of_all _ _⟩

theorem gives_numbers (par : Par) (r : core.ops.range.Range Std.Usize) :
    Gives (rayon.range.Iter.Insts.RayonIterParallelIterator Usize.Insts.RayonRangePrivateRangeInteger) ⟨par,r⟩
      (rayon.range.IterUsize.items r) := ⟨_,rfl,of_all _ _⟩

theorem gives_chunks (par : Par) (s : Slice α) (n : Std.Usize) :
    Gives (rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice α) ⟨par,s,n⟩ (pieces n.val s) :=
  ⟨_,rfl,of_all _ _⟩

theorem gives_chunks_mut (par : Par) (s : Slice α) (n : Std.Usize) :
    Gives (rayon.slice.chunks.ChunksMut.Insts.RayonIterParallelIteratorMutDataSlice α) ⟨par,s,n⟩ (pieces n.val s) :=
  ⟨_,rfl,of_all _ _⟩

theorem gives_map {F R : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item}
    (fn : core.ops.function.Fn F Item R) (f : F) {ys : List R} (h : Gives inst i xs) (run : each (fn.call f) xs = ok ys) :
    Gives (rayon.iter.map.Map.Insts.RayonIterParallelIterator inst fn) ⟨i,f⟩ ys := by
  obtain ⟨r,drive,rfl⟩ := h
  obtain ⟨r',step,items⟩ := mapRuns_ok (fun _ => each (fn.call f)) (fun _ _ _ _ => each_append) r.runs 0 ys run
  exact ⟨⟨r.par,r'⟩,by simp [rayon.iter.map.Map.Insts.RayonIterParallelIterator,maps_each,drive,Items.mapRuns,step],items⟩

theorem gives_copied {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (copy : core.marker.Copy Item)
    (h : Gives inst i xs) : Gives (rayon.iter.copied.Copied.Insts.RayonIterParallelIterator inst copy) ⟨i⟩ xs := h

theorem gives_chain {A B : Type} {left : rayon.iter.ParallelIterator A Item} {right : rayon.iter.ParallelIterator B Item}
    {a : A} {b : B} {xs ys : List Item} (h : Gives left a xs) (h' : Gives right b ys) :
    Gives (rayon.iter.chain.Chain.Insts.RayonIterParallelIterator left right) ⟨a,b⟩ (xs ++ ys) := by
  obtain ⟨r,drive,rfl⟩ := h
  obtain ⟨r',drive',rfl⟩ := h'
  exact ⟨_,by simp only [rayon.iter.chain.Chain.Insts.RayonIterParallelIterator,drive,drive',bind_ok]; rfl,rfl⟩

theorem kept_append {f : α → Result (Option β)} {xs ys : List α} {out : List β} (h : kept f (xs ++ ys) = ok out) :
    ∃ a b, kept f xs = ok a ∧ kept f ys = ok b ∧ out = a ++ b := by
  unfold kept at h ⊢
  cases e : each f (xs ++ ys) with
  | ret all =>
    obtain ⟨a,b,ha,hb,rfl⟩ := each_append e
    rw [e] at h
    simp only [bind_ok,ok.injEq,List.filterMap_append] at h
    exact ⟨_,_,by simp [ha],by simp [hb],h.symm⟩
  | vis e' k => rw [e] at h; simp at h
  | div => rw [e] at h; simp at h

theorem gives_filter_map {F R : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item}
    (fn : core.ops.function.Fn F Item (Option R)) (f : F) {ys : List R} (h : Gives inst i xs)
    (run : kept (fn.call f) xs = ok ys) :
    Gives (rayon.iter.filter_map.FilterMap.Insts.RayonIterParallelIterator inst fn) ⟨i,f⟩ ys := by
  obtain ⟨r,drive,rfl⟩ := h
  obtain ⟨r',step,items⟩ := mapRuns_ok (fun _ => kept (fn.call f)) (fun _ _ _ _ => kept_append) r.runs 0 ys run
  exact ⟨⟨r.par,r'⟩,by simp [rayon.iter.filter_map.FilterMap.Insts.RayonIterParallelIterator,drive,Items.mapRuns,step],items⟩

theorem gives_filter {F : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item}
    (fn : core.ops.function.Fn F Item Bool) (f : F) {ys : List Item} (h : Gives inst i xs)
    (run : chosen (fn.call f) xs = ok ys) :
    Gives (rayon.iter.filter.Filter.Insts.RayonIterParallelIterator inst fn) ⟨i,f⟩ ys := by
  obtain ⟨r,drive,rfl⟩ := h
  obtain ⟨r',step,items⟩ := mapRuns_ok (fun _ => chosen (fn.call f)) (fun _ _ _ _ => kept_append) r.runs 0 ys run
  exact ⟨⟨r.par,r'⟩,by simp [rayon.iter.filter.Filter.Insts.RayonIterParallelIterator,drive,Items.mapRuns,step],items⟩

theorem index_ok {n : Nat} (h : n ≤ Std.Usize.max) : ∃ i, index n = ok i ∧ i.val = n := by
  unfold index
  rw [dite_eq_left h]
  exact ⟨_,rfl,rfl⟩

theorem numbered_append : ∀ {xs ys : List α} (n : Nat) {out : List (Std.Usize × α)}, numbered n (xs ++ ys) = ok out →
    ∃ a b, numbered n xs = ok a ∧ numbered (n + xs.length) ys = ok b ∧ out = a ++ b
  | [], ys, n, out, h => ⟨[],out,rfl,h,rfl⟩
  | x :: xs, ys, n, out, h => by
    simp only [List.cons_append,numbered] at h
    cases hx : index n with
    | ret i =>
      cases hr : numbered (n+1) (xs ++ ys) with
      | ret rest =>
        obtain ⟨a,b,ha,hb,rfl⟩ := numbered_append (n+1) hr
        rw [hx,hr] at h
        simp only [bind_ok,ok.injEq] at h
        refine ⟨(i,x) :: a,b,by simp [numbered,hx,ha],?_,h.symm⟩
        rw [← hb]; congr 1; simp; omega
      | vis e k => rw [hx,hr] at h; simp at h
      | div => rw [hx,hr] at h; simp at h
    | vis e k => rw [hx] at h; simp at h
    | div => rw [hx] at h; simp at h

/-- Items get their own positions, whatever the cuts. -/
theorem numbered_ok : ∀ (xs : List α) (n : Nat), n + xs.length ≤ Std.Usize.max + 1 → ∃ out, numbered n xs = ok out ∧
    out.map (·.2) = xs ∧ out.map (·.1.val) = List.range' n xs.length
  | [], n, _ => ⟨[],rfl,rfl,rfl⟩
  | x :: xs, n, h => by
    simp only [List.length_cons] at h
    obtain ⟨i,hi,vi⟩ := index_ok (n := n) (by omega)
    obtain ⟨out,run,items,places⟩ := numbered_ok xs (n+1) (by omega)
    exact ⟨(i,x) :: out,by simp [numbered,hi,run],by simp [items],by simp [places,vi,List.range'_succ]⟩

theorem gives_enumerate {inst : rayon.iter.IndexedParallelIterator Self Item} {i : Self} {xs : List Item}
    {ys : List (Std.Usize × Item)} (h : Gives inst.ParallelIteratorInst i xs) (run : numbered 0 xs = ok ys) :
    Gives (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item inst) ⟨i⟩ ys := by
  obtain ⟨r,drive,rfl⟩ := h
  obtain ⟨r',step,items⟩ := mapRuns_ok numbered (fun n _ _ _ => numbered_append n) r.runs 0 ys run
  exact ⟨⟨r.par,r'⟩,by simp [rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item,
    drive,Items.mapRuns,step],items⟩

theorem gives_zip {A B X Y : Type} {left : rayon.iter.IndexedParallelIterator A X}
    {right : rayon.iter.IndexedParallelIterator B Y} {a : A} {b : B} {xs : List X} {ys : List Y}
    (h : Gives left.ParallelIteratorInst a xs) (k : Gives right.ParallelIteratorInst b ys) :
    Gives (rayon.iter.zip.Zip.Insts.RayonIterParallelIteratorPair left right) ⟨a,b⟩ (xs.zip ys) := by
  obtain ⟨r,da,rfl⟩ := h
  obtain ⟨q,db,rfl⟩ := k
  exact ⟨.of r.par (r.all.zip q.all),by simp only [rayon.iter.zip.Zip.Insts.RayonIterParallelIteratorPair,da,db,bind_ok],of_all _ _⟩

/-- `zip` with an iterator that is already parallel or can become one. -/
theorem zip_ok {Z Iter X Y Out : Type} [out : Adapts (Self × Iter) (rayon.iter.zip.Zip Self Iter) Out]
    {left : rayon.iter.IndexedParallelIterator Self X} {into : rayon.iter.IntoParallelIterator Z Iter Y}
    {right : rayon.iter.IndexedParallelIterator Iter Y} {a : Self} {z : Z} {xs : List X} (b : Par → Iter)
    (h : Gives left.ParallelIteratorInst a xs) (turn : ∀ par, into.into_par_iter par z = ok (b par)) :
    ∃ par, rayon.iter.IndexedParallelIterator.zip.default left into right a z = ok (out.adapted ⟨a,b par⟩) := by
  obtain ⟨r,drive,_⟩ := h
  exact ⟨r.par,by simp only [rayon.iter.IndexedParallelIterator.zip.default,drive,bind_ok,turn]⟩

/-- `zip` with an iterator that is already parallel. -/
theorem zip_parallel {Iter X Y Out : Type} [out : Adapts (Self × Iter) (rayon.iter.zip.Zip Self Iter) Out]
    {left : rayon.iter.IndexedParallelIterator Self X} {into : rayon.iter.ParallelIterator Iter Y}
    {right : rayon.iter.IndexedParallelIterator Iter Y} {a : Self} (b : Iter) {xs : List X} (h : Gives left.ParallelIteratorInst a xs) :
    rayon.iter.IndexedParallelIterator.zip.default left (rayon.iter.IntoParallelIterator.Blanket into) right a b = ok (out.adapted ⟨a,b⟩) := by
  obtain ⟨_,run⟩ := zip_ok (right := right) (into := rayon.iter.IntoParallelIterator.Blanket into) (fun _ => b) h fun _ => rfl
  exact run

theorem chunks_ok (par : Par) (s : Slice α) {n : Std.Usize} (pos : 0 < n.val) : par.chunks s n = ok ⟨par,s,n⟩ := by
  unfold Par.chunks
  rw [ite_eq_right (by omega)]

theorem chunks_mut_ok (par : Par) (s : Slice α) {n : Std.Usize} (pos : 0 < n.val) :
    par.chunks_mut s n = ok (⟨par,s,n⟩,rayon.slice.chunks.ChunksMut.slice) := by
  unfold Par.chunks_mut
  rw [ite_eq_right (by omega)]

theorem iter_mut_ok (par : Par) (s : Slice α) : par.iter_mut (rayon.iter.IntoParallelRefMutIterator.Blanket
    (MutDataSlice.Insts.RayonIterIntoParallelIteratorIterMutMutDataT α)) s = ok (⟨par,s⟩,rayon.slice.IterMut.slice) := by
  unfold Par.iter_mut
  exact bind_tc_ok _ _

/-! ### Results -/

theorem vec_ok {xs : List α} (h : xs.length ≤ Std.Usize.max) : ∃ v, vec xs = ok v ∧ v.val = xs := by
  unfold vec
  rw [dite_eq_left h]
  exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩

open rayon.iter.ParallelIterator

/-- `collect` keeps the order. -/
theorem collect_ok {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (h : Gives inst i xs)
    (room : xs.length ≤ Std.Usize.max) :
    ∃ v, collect.default inst (alloc.vec.Vec.Insts.RayonIterFromParallelIterator Item) i = ok v ∧ v.val = xs := by
  obtain ⟨r,drive,rfl⟩ := h
  obtain ⟨v,run,is⟩ := vec_ok room
  exact ⟨v,by simp only [collect.default,drive,bind_ok]; exact run,is⟩

theorem each_join {f : α → Result β} : ∀ {xs ys : List α} {a b : List β}, each f xs = ok a → each f ys = ok b →
    each f (xs ++ ys) = ok (a ++ b)
  | [], _, a, _, one, two => by
    obtain rfl : [] = a := by simpa [each] using one
    exact two
  | x :: xs, _, a, _, one, two => by
    simp only [each,List.cons_append] at one ⊢
    cases head : f x using Result.cases with
    | ret y =>
      cases tail : each f xs using Result.cases with
      | ret l =>
        obtain rfl : y :: l = a := by simpa [head,tail] using one
        simp [each_join tail two]
      | vis e k => simp [head,tail] at one
      | div => simp [head,tail] at one
    | vis e k => simp [head] at one
    | div => simp [head] at one

theorem lends_vec (par : Par) (v : alloc.vec.Vec α) (out : List α) (len : out.length = v.val.length) :
    ∃ back, (lendsVec α).put (⟨par,v⟩ : rayon.vec.IntoIter α) out = ok ⟨par,back⟩ ∧ back.val = out :=
  ⟨.from out (len ▸ v.property),dite_eq_left len,alloc.vec.Vec.from_val _ _⟩

/-- A closure that writes to its items: `collect` gives what it returned for each, and the items come back changed. -/
theorem collect_lent {F R : Type} {fn : Writes F α (R × α)} (par : Par) (v : alloc.vec.Vec α) (f : F) (P : α → R × α → Prop)
    (run : ∀ x ∈ v.val, ∃ y, fn.call f x = ok y ∧ P x y) :
    ∃ out back ys, collect.lent ⟨rayon.vec.IntoIter.Insts.RayonIterParallelIterator α,fn⟩ (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R)
      ⟨⟨par,v⟩,f⟩ = ok (out,⟨⟨par,back⟩,f⟩) ∧ List.Forall₂ P v.val ys ∧ out.val = ys.map (·.1) ∧ back.val = ys.map (·.2) := by
  obtain ⟨items,drive,all⟩ := gives_vec par v
  obtain ⟨ys,mapped,each_⟩ := each_ok (fn.call f) P v.val run
  obtain ⟨r1,run1,is1⟩ := mapRuns_ok (fun _ => each (fn.call f)) (fun n xs zs out h => each_append h) items.runs 0 ys (by rw [show items.runs.items = v.val from all]; exact mapped)
  obtain ⟨r2,run2,is2⟩ := mapRuns_ok (fun _ (xs : List (R × α)) => ok (xs.map (·.1))) (fun n xs zs out h => ⟨_,_,rfl,rfl,by simpa using h.symm⟩) r1 0
    (ys.map (·.1)) (by rw [is1])
  have len := each_.length_eq
  have few := v.property
  obtain ⟨out,made,isOut⟩ := vec_ok (xs := ys.map (·.1)) (by rw [List.length_map]; omega)
  obtain ⟨back,put,isBack⟩ := lends_vec par v (ys.map (·.2)) (by rw [List.length_map]; omega)
  refine ⟨out,back,ys,?_,each_,isOut,isBack⟩
  simp only [collect.lent,drive,bind_ok,Items.mapRuns,run1,run2]
  simp only [alloc.vec.Vec.Insts.RayonIterFromParallelIterator,Items.all,is2,is1,made,put,bind_ok]

/-- What runs of items were mapped to, together. -/
theorem mapRuns_each {f : α → Result β} : ∀ (r : Runs α) (n : Nat) (r' : Runs β),
    r.mapRuns (fun _ => each f) n = ok r' → each f r.items = ok r'.items := by
  intro r
  induction r with
  | one xs =>
    intro n r' run
    simp only [Runs.mapRuns] at run
    cases one : each f xs using Result.cases with
    | ret ys =>
      obtain rfl : Runs.one ys = r' := by simpa [one] using run
      exact one
    | vis e k => simp [one] at run
    | div => simp [one] at run
  | two l r il ir =>
    intro n r' run
    simp only [Runs.mapRuns] at run
    cases one : l.mapRuns (fun _ => each f) n using Result.cases with
    | ret a =>
      cases two : r.mapRuns (fun _ => each f) (n + l.items.length) using Result.cases with
      | ret b =>
        obtain rfl : Runs.two a b = r' := by simpa [one,two] using run
        exact each_join (il _ _ one) (ir _ _ two)
      | vis e k => simp [one,two] at run
      | div => simp [one,two] at run
    | vis e k => simp [one] at run
    | div => simp [one] at run

/-! What a successful `drive` says about the closures under it. -/

theorem driven {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (h : Gives inst i xs) {r : Items Item}
    (ran : inst.drive i = ok r) : r.all = xs := by
  obtain ⟨r',drive,is⟩ := h
  rw [drive] at ran
  obtain rfl : r' = r := by simpa using ran
  exact is

theorem driven_map {F R : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} (fn : core.ops.function.Fn F Item R) (f : F)
    {r : Items R} (ran : (rayon.iter.map.Map.Insts.RayonIterParallelIterator inst fn).drive ⟨i,f⟩ = ok r) :
    ∃ r', inst.drive i = ok r' ∧ each (fn.call f) r'.all = ok r.all := by
  simp only [rayon.iter.map.Map.Insts.RayonIterParallelIterator] at ran
  cases one : inst.drive i using Result.cases with
  | ret r' =>
    simp only [one,bind_ok,Items.mapRuns,maps_each] at ran
    cases two : r'.runs.mapRuns (fun _ => each (fn.call f)) 0 using Result.cases with
    | ret q =>
      simp only [two,bind_ok] at ran
      obtain rfl : (⟨r'.par,q⟩ : Items R) = r := by simpa using ran
      exact ⟨r',rfl,mapRuns_each _ _ _ two⟩
    | vis e k => simp [two] at ran
    | div => simp [two] at ran
  | vis e k => simp [one] at ran
  | div => simp [one] at ran

theorem driven_chain {A B : Type} {left : rayon.iter.ParallelIterator A Item} {right : rayon.iter.ParallelIterator B Item}
    {c : rayon.iter.chain.Chain A B} {r : Items Item} (ran : (rayon.iter.chain.Chain.Insts.RayonIterParallelIterator left right).drive c = ok r) :
    ∃ x y, left.drive c.a = ok x ∧ right.drive c.b = ok y ∧ r.all = x.all ++ y.all := by
  simp only [rayon.iter.chain.Chain.Insts.RayonIterParallelIterator] at ran
  cases one : left.drive c.a using Result.cases with
  | ret x =>
    cases two : right.drive c.b using Result.cases with
    | ret y =>
      simp only [one,two,bind_ok] at ran
      obtain rfl : (⟨x.par,.two x.runs y.runs⟩ : Items Item) = r := by simpa using ran
      exact ⟨x,y,rfl,rfl,rfl⟩
    | vis e k => simp [one,two] at ran
    | div => simp [one,two] at ran
  | vis e k => simp [one] at ran
  | div => simp [one] at ran

/-- `chain` only joins its two sides. -/
theorem chained {C Iter : Type} {left : rayon.iter.ParallelIterator Self Item} {into : rayon.iter.IntoParallelIterator C Iter Item}
    {a : Self} {c : C} (b : Par → Iter) (turn : ∀ par, into.into_par_iter par c = ok (b par)) {x : rayon.iter.chain.Chain Self Iter}
    (ran : rayon.iter.ParallelIterator.chain.default left into a c = ok x) : ∃ par, x = ⟨a,b par⟩ := by
  unfold rayon.iter.ParallelIterator.chain.default at ran
  cases one : left.drive a using Result.cases with
  | ret r =>
    simp only [one,bind_ok,turn] at ran
    exact ⟨r.par,by simpa using ran.symm⟩
  | vis e k => simp [one] at ran
  | div => simp [one] at ran

/-- If a mapped iterator has a result, the closure returned for each item. -/
theorem collect_map {F R : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (h : Gives inst i xs)
    (fn : core.ops.function.Fn F Item R) (f : F) {v : alloc.vec.Vec R}
    (ran : collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator inst fn)
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R) ⟨i,f⟩ = ok v) : each (fn.call f) xs = ok v.val := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [collect.default,rayon.iter.map.Map.Insts.RayonIterParallelIterator,maps_each,drive,bind_ok,Items.mapRuns] at ran
  cases one : r.runs.mapRuns (fun _ => each (fn.call f)) 0 using Result.cases with
  | ret r' =>
    simp only [one,bind_ok] at ran
    have made : vec r'.items = ok v := ran
    have : v.val = r'.items := by
      unfold vec at made
      split at made
      · have := show _ = v by simpa using made
        rw [← this]; simp
      · simp at made
    rw [this]
    exact mapRuns_each _ _ _ one
  | vis e k => simp [one] at ran
  | div => simp [one] at ran

theorem kept_join {f : α → Result (Option β)} {xs ys : List α} {a b : List β} (one : kept f xs = ok a) (two : kept f ys = ok b) :
    kept f (xs ++ ys) = ok (a ++ b) := by
  unfold kept at one two ⊢
  cases e : each f xs using Result.cases with
  | ret l =>
    cases g : each f ys using Result.cases with
    | ret r =>
      rw [e] at one; rw [g] at two
      simp only [bind_ok,ok.injEq] at one two
      rw [each_join e g]
      simp only [bind_ok,List.filterMap_append,one,two]
    | vis e k => simp [g] at two
    | div => simp [g] at two
  | vis e' k => simp [e] at one
  | div => simp [e] at one

theorem mapRuns_kept {f : α → Result (Option β)} : ∀ (r : Runs α) (n : Nat) (r' : Runs β),
    r.mapRuns (fun _ => kept f) n = ok r' → kept f r.items = ok r'.items := by
  intro r
  induction r with
  | one xs =>
    intro n r' run
    simp only [Runs.mapRuns] at run
    cases one : kept f xs using Result.cases with
    | ret ys =>
      obtain rfl : Runs.one ys = r' := by simpa [one] using run
      exact one
    | vis e k => simp [one] at run
    | div => simp [one] at run
  | two l r il ir =>
    intro n r' run
    simp only [Runs.mapRuns] at run
    cases one : l.mapRuns (fun _ => kept f) n using Result.cases with
    | ret a =>
      cases two : r.mapRuns (fun _ => kept f) (n + l.items.length) using Result.cases with
      | ret b =>
        obtain rfl : Runs.two a b = r' := by simpa [one,two] using run
        exact kept_join (il _ _ one) (ir _ _ two)
      | vis e k => simp [one,two] at run
      | div => simp [one,two] at run
    | vis e k => simp [one] at run
    | div => simp [one] at run

theorem vec_val {xs : List α} {v : alloc.vec.Vec α} (made : vec xs = ok v) : v.val = xs := by
  unfold vec at made
  split at made
  · have := show _ = v by simpa using made
    rw [← this]; simp
  · simp at made

theorem eachAt_all (f : Nat → α → Result β) (P : α → β → Prop) : ∀ (xs : List α) (n : Nat), (∀ k, ∀ x ∈ xs, ∃ y, f k x = ok y ∧ P x y) →
    ∃ ys, eachAt f n xs = ok ys ∧ List.Forall₂ P xs ys
  | [], _, _ => ⟨[],rfl,.nil⟩
  | x :: xs, n, h => by
    obtain ⟨y,run,py⟩ := h n x (by simp)
    obtain ⟨ys,rest,pys⟩ := eachAt_all f P xs (n+1) fun k z hz => h k z (by simp [hz])
    exact ⟨y :: ys,by simp [eachAt,run,rest],.cons py pys⟩

theorem eachAt_calls {f : Nat → α → Result β} : ∀ {xs : List α} {n : Nat} {ys : List β}, eachAt f n xs = ok ys →
    List.Forall₂ (fun x y => ∃ k, f k x = ok y) xs ys
  | [], _, ys, h => by
    obtain rfl : [] = ys := by simpa [eachAt] using h
    exact .nil
  | x :: xs, n, ys, h => by
    simp only [eachAt] at h
    cases one : f n x using Result.cases with
    | ret y =>
      cases rest : eachAt f (n+1) xs using Result.cases with
      | ret ys' =>
        simp only [one,rest,bind_ok] at h
        obtain rfl : y :: ys' = ys := by simpa using h
        exact .cons ⟨n,one⟩ (eachAt_calls rest)
      | vis e k => simp [one,rest] at h
      | div => simp [one,rest] at h
    | vis e k => simp [one] at h
    | div => simp [one] at h

theorem mapRuns_at_ok (f : Nat → α → Result β) (P : α → β → Prop) : ∀ (r : Runs α) (n : Nat),
    (∀ k, ∀ x ∈ r.items, ∃ y, f k x = ok y ∧ P x y) → ∃ r', r.mapRuns (eachAt f) n = ok r' ∧ List.Forall₂ P r.items r'.items
  | .one xs, n, h => by
    obtain ⟨ys,run,all⟩ := eachAt_all f P xs n h
    exact ⟨.one ys,by simp [Runs.mapRuns,run],all⟩
  | .two l r, n, h => by
    obtain ⟨l',one,left⟩ := mapRuns_at_ok f P l n fun k x at_ => h k x (by simp [Runs.items,at_])
    obtain ⟨r',two,right⟩ := mapRuns_at_ok f P r (n + l.items.length) fun k x at_ => h k x (by simp [Runs.items,at_])
    exact ⟨.two l' r',by simp [Runs.mapRuns,one,two],List.rel_append left right⟩

theorem mapRuns_at_calls {f : Nat → α → Result β} : ∀ (r : Runs α) (n : Nat) (r' : Runs β), r.mapRuns (eachAt f) n = ok r' →
    List.Forall₂ (fun x y => ∃ k, f k x = ok y) r.items r'.items
  | .one xs, n, r', h => by
    simp only [Runs.mapRuns] at h
    cases one : eachAt f n xs using Result.cases with
    | ret ys =>
      simp only [one,bind_ok] at h
      obtain rfl : Runs.one ys = r' := by simpa using h
      exact eachAt_calls one
    | vis e k => simp [one] at h
    | div => simp [one] at h
  | .two l r, n, r', h => by
    simp only [Runs.mapRuns] at h
    cases one : l.mapRuns (eachAt f) n using Result.cases with
    | ret a =>
      cases two : r.mapRuns (eachAt f) (n + l.items.length) using Result.cases with
      | ret b =>
        simp only [one,two,bind_ok] at h
        obtain rfl : Runs.two a b = r' := by simpa using h
        exact List.rel_append (mapRuns_at_calls l n a one) (mapRuns_at_calls r _ b two)
      | vis e k => simp [one,two] at h
      | div => simp [one,two] at h
    | vis e k => simp [one] at h
    | div => simp [one] at h

/-- `map_par` has a result for each item if its closure returns with every `Par`. -/
theorem gives_map_par {F R : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (h : Gives inst i xs)
    (fn : Nested F Item R) (f : F) (P : Item → R → Prop) (run : ∀ par, ∀ x ∈ xs, ∃ y, fn.fn.call f (par,x) = ok y ∧ P x y) :
    ∃ ys, Gives (rayon.iter.map.Map.Insts.RayonIterParallelIterator inst fn) ⟨i,f⟩ ys ∧ List.Forall₂ P xs ys := by
  obtain ⟨r,drive,rfl⟩ := h
  obtain ⟨r',step,all⟩ := mapRuns_at_ok (fun k x => fn.fn.call f (r.par.child k,x)) P r.runs 0 fun k => run _
  exact ⟨r'.items,⟨⟨r.par,r'⟩,by
    simp only [rayon.iter.map.Map.Insts.RayonIterParallelIterator,drive,bind_ok,Items.mapRuns,Maps.run,step],rfl⟩,all⟩

/-- What `map_par` collects are results of its closure, in order, each for some `Par`. -/
theorem collect_map_par {F R : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (h : Gives inst i xs)
    (fn : Nested F Item R) (f : F) {v : alloc.vec.Vec R}
    (ran : collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator inst fn)
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R) ⟨i,f⟩ = ok v) :
    List.Forall₂ (fun x y => ∃ par, fn.fn.call f (par,x) = ok y) xs v.val := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [collect.default,rayon.iter.map.Map.Insts.RayonIterParallelIterator,drive,bind_ok,Items.mapRuns,Maps.run] at ran
  cases one : r.runs.mapRuns (eachAt fun k x => fn.fn.call f (r.par.child k,x)) 0 using Result.cases with
  | ret r' =>
    simp only [one,bind_ok] at ran
    have made : vec r'.items = ok v := ran
    rw [vec_val made]
    exact (mapRuns_at_calls _ _ _ one).imp fun _ _ ⟨_,call⟩ => ⟨_,call⟩
  | vis e k => simp [one] at ran
  | div => simp [one] at ran

/-- If a filtered iterator has a result, it is the items for which the closure returned something. -/
theorem collect_filter_map {F R : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (h : Gives inst i xs)
    (fn : core.ops.function.Fn F Item (Option R)) (f : F) {v : alloc.vec.Vec R}
    (ran : collect.default (rayon.iter.filter_map.FilterMap.Insts.RayonIterParallelIterator inst fn)
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R) ⟨i,f⟩ = ok v) : kept (fn.call f) xs = ok v.val := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [collect.default,rayon.iter.filter_map.FilterMap.Insts.RayonIterParallelIterator,drive,bind_ok,Items.mapRuns] at ran
  cases one : r.runs.mapRuns (fun _ => kept (fn.call f)) 0 using Result.cases with
  | ret r' =>
    simp only [one,bind_ok] at ran
    rw [vec_val ran]
    exact mapRuns_kept _ _ _ one
  | vis e k => simp [one] at ran
  | div => simp [one] at ran

private theorem first {x : Result α} {f : α → Result β} {y : β} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem mapRuns_some (g : α → Option β) : ∀ (r : Runs α) (n : Nat) (r' : Runs β),
    r.mapRuns (fun _ xs => ok (xs.filterMap g)) n = ok r' → r'.items = r.items.filterMap g := by
  intro r
  induction r with
  | one xs =>
    intro n r' run
    have : Runs.one (xs.filterMap g) = r' := by simpa [Runs.mapRuns] using run
    rw [← this]; rfl
  | two l r il ir =>
    intro n r' run
    obtain ⟨a,one,run⟩ := first run
    obtain ⟨b,two,run⟩ := first run
    have : Runs.two a b = r' := by simpa using run
    rw [← this]
    simp only [Runs.items,il _ _ one,ir _ _ two,List.filterMap_append]

/-- If a mapped iterator is collected without an error, every item was mapped without one. -/
theorem collect_fine {F R E : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (h : Gives inst i xs)
    (fn : core.ops.function.Fn F Item (core.result.Result R E)) (f : F) {v : alloc.vec.Vec R}
    (ran : collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator inst fn)
      (core.result.Result.Insts.RayonIterFromParallelIteratorResult E (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R)) ⟨i,f⟩ = ok (.Ok v)) :
    each (fn.call f) xs = ok (v.val.map .Ok) := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [collect.default,rayon.iter.map.Map.Insts.RayonIterParallelIterator,maps_each,drive,bind_ok,Items.mapRuns] at ran
  cases one : r.runs.mapRuns (fun _ => each (fn.call f)) 0 using Result.cases with
  | ret r' =>
    simp only [one,bind_ok,core.result.Result.Insts.RayonIterFromParallelIteratorResult] at ran
    split at ran
    · simp at ran
    · rename_i none_
      have clean : ∀ x ∈ r'.items, ∃ y, x = .Ok y := by
        intro x hx
        cases x with
        | Ok y => exact ⟨y,rfl⟩
        | Err e =>
          exfalso
          have no := ((Option.orElse_eq_none _ _).1 none_).2
          rw [List.head?_eq_none_iff,List.filterMap_eq_nil_iff] at no
          have := no _ hx
          simp at this
      obtain ⟨i2,two,ran⟩ := first ran
      obtain ⟨r2,runs_,e⟩ := first two
      have e : (⟨r.par,r2⟩ : Items R) = i2 := by simpa using e
      subst e
      obtain ⟨w,made,ran⟩ := first ran
      have : w = v := by simpa using ran
      subst this
      have items := mapRuns_some _ _ _ _ runs_
      rw [vec_val made]
      refine (mapRuns_each _ _ _ one).trans (congrArg ok ?_)
      show _ = r2.items.map _
      rw [items]
      clear * - clean
      generalize r'.items = l at clean
      induction l with
      | nil => rfl
      | cons x l ih =>
        obtain ⟨y,rfl⟩ := clean x (by simp)
        simp only [List.filterMap_cons,List.map_cons,← ih fun x h => clean x (by simp [h])]
  | vis e k => simp [one] at ran
  | div => simp [one] at ran

theorem unzip_ok {inst : rayon.iter.ParallelIterator Self (α × β)} {i : Self} {xs : List (α × β)}
    {newA : core.default.Default (alloc.vec.Vec α)} {newB : core.default.Default (alloc.vec.Vec β)} (h : Gives inst i xs)
    (emptyA : newA.default = ok (alloc.vec.Vec.new α)) (emptyB : newB.default = ok (alloc.vec.Vec.new β))
    (room : xs.length ≤ Std.Usize.max) : ∃ a b, unzip.default inst inst newA
      (alloc.vec.Vec.Insts.RayonIterParallelExtend α) newB (alloc.vec.Vec.Insts.RayonIterParallelExtend β) i = ok (a,b) ∧ a.val = xs.map (·.1) ∧ b.val = xs.map (·.2) := by
  obtain ⟨r,drive,rfl⟩ := h
  have split {γ : Type} (f : α × β → γ) := mapRuns_ok (fun _ xs => ok (xs.map f))
    (fun _ xs ys out h => ⟨_,_,rfl,rfl,by rw [ok.injEq] at h; rw [← h,List.map_append]⟩) r.runs 0 _ rfl
  obtain ⟨left,run_left,is_left⟩ := split Prod.fst
  obtain ⟨right,run_right,is_right⟩ := split Prod.snd
  obtain ⟨a,run_a,is_a⟩ := vec_ok (xs := r.all.map (·.1)) (by simpa using room)
  obtain ⟨b,run_b,is_b⟩ := vec_ok (xs := r.all.map (·.2)) (by simpa using room)
  refine ⟨a,b,?_,is_a,is_b⟩
  have none {γ : Type} : (alloc.vec.Vec.new γ).val = [] := rfl
  simp only [unzip.default,drive,bind_ok,Items.mapRuns,run_left,run_right,emptyA,emptyB,
    alloc.vec.Vec.Insts.RayonIterParallelExtend,none,List.nil_append,
    Items.all,is_left,is_right]
  simp only [Items.all] at run_a run_b
  simp only [run_a,run_b,bind_ok]

theorem all_ok {P : Type} {inst : rayon.iter.ParallelIterator Self Item} {fn : core.ops.function.Fn P Item Bool}
    {i : Self} {xs : List Item} (p : P) {g : Item → Bool} (h : Gives inst i xs) (run : ∀ x ∈ xs, fn.call p x = ok (g x)) :
    all.default inst fn i p = ok (xs.all g) := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [all.default,drive,bind_ok,each_pure _ g _ run,List.all_map]
  rfl

theorem any_ok {P : Type} {inst : rayon.iter.ParallelIterator Self Item} {fn : core.ops.function.Fn P Item Bool}
    {i : Self} {xs : List Item} (p : P) {g : Item → Bool} (h : Gives inst i xs) (run : ∀ x ∈ xs, fn.call p x = ok (g x)) :
    any.default inst fn i p = ok (xs.any g) := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [any.default,drive,bind_ok,each_pure _ g _ run,List.any_map]
  rfl

theorem chosen_ok {f : α → Result Bool} {g : α → Bool} {xs : List α} (run : ∀ x ∈ xs, f x = ok (g x)) :
    chosen f xs = ok (xs.filter g) := by
  unfold chosen kept
  rw [each_pure _ (fun x => if g x then some x else none) xs fun x hx => by simp [run x hx]]
  simp only [bind_ok,ok.injEq,List.filterMap_map]
  rw [← List.filterMap_eq_filter]
  rfl

theorem find_first_ok {P : Type} {inst : rayon.iter.ParallelIterator Self Item} {fn : core.ops.function.Fn P Item Bool}
    {i : Self} {xs : List Item} (p : P) {g : Item → Bool} (h : Gives inst i xs) (run : ∀ x ∈ xs, fn.call p x = ok (g x)) :
    find_first.default inst fn i p = ok (xs.find? g) := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [find_first.default,drive,bind_ok,chosen_ok run,List.head?_filter]

/-- `find_any` returns a match if there is one, but does not say which. -/
theorem find_any_ok {P : Type} {inst : rayon.iter.ParallelIterator Self Item} {fn : core.ops.function.Fn P Item Bool}
    {i : Self} {xs : List Item} (p : P) {g : Item → Bool} (h : Gives inst i xs) (run : ∀ x ∈ xs, fn.call p x = ok (g x)) :
    ∃ o, find_any.default inst fn i p = ok o ∧ (o = none ↔ ∀ x ∈ xs, g x = false) ∧ ∀ x, o = some x → x ∈ xs ∧ g x := by
  obtain ⟨r,drive,rfl⟩ := h
  refine ⟨_,by simp only [find_any.default,drive,bind_ok,chosen_ok run]; rfl,?_,?_⟩
  · generalize pick : r.par.pick _ = n
    constructor
    · intro none
      cases e : (r.all.filter g)[n]? <;> rw [e] at none <;> simp_all
    · intro no
      have : r.all.filter g = [] := by simpa [List.filter_eq_nil_iff] using no
      simp [this]
  · intro x found
    have : x ∈ r.all.filter g := by
      cases e : (r.all.filter g)[r.par.pick (r.all.filter g).length]? with
      | some y => rw [e] at found; cases Option.some.inj found; exact List.mem_of_getElem? e
      | none => rw [e] at found; exact List.mem_of_mem_head? (by simpa using found)
    simpa using this

/-- A reduction gives a right answer for all items if `op` turns right answers for two
neighbouring runs into one for both. `Right xs a` says that `a` is an answer for `xs`. -/
theorem reduce_ok {OP ID : Type} {inst : rayon.iter.ParallelIterator Self Item}
    {op : core.ops.function.Fn OP (Item × Item) Item} {identity : core.ops.function.Fn ID Unit Item} {i : Self}
    {xs : List Item} (id : ID) (f : OP) (h : Gives inst i xs) (Right : List Item → Item → Prop)
    (empty : ∃ z, identity.call id () = ok z ∧ Right [] z) (one : ∀ x ∈ xs, Right [x] x)
    (two : ∀ l r a b, l ++ r <:+: xs → Right l a → Right r b → ∃ c, op.call f (a,b) = ok c ∧ Right (l ++ r) c) :
    ∃ out, reduce.default inst op identity i id f = ok out ∧ Right xs out := by
  obtain ⟨r,drive,rfl⟩ := h
  obtain ⟨z,start,rz⟩ := empty
  have folds : ∀ (ys done : List Item) (a : Item), done ++ ys <:+: r.all → Right done a →
      ∃ out, ys.foldlM (fun a x => op.call f (a,x)) a = ok out ∧ Right (done ++ ys) out := by
    intro ys
    induction ys with
    | nil => intro done a _ ha; exact ⟨a,rfl,by simpa using ha⟩
    | cons y ys ih =>
      intro done a inside ha
      have here : done ++ [y] <:+: r.all := .trans ⟨[],ys,by simp⟩ inside
      obtain ⟨b,step,hb⟩ := two done [y] a y here ha (one y (here.subset (by simp)))
      obtain ⟨out,rest,ho⟩ := ih (done ++ [y]) b (by simpa using inside) hb
      exact ⟨out,by simp [List.foldlM_cons,step,rest],by simpa using ho⟩
  have tree : ∀ t : Runs Item, t.items <:+: r.all →
      ∃ out, t.join (fold op identity id f) (fun a b => op.call f (a,b)) = ok out ∧ Right t.items out := by
    intro t
    induction t with
    | one ys =>
      intro inside
      obtain ⟨out,run,ho⟩ := folds ys [] z (by simpa [Runs.items] using inside) rz
      exact ⟨out,by simp [Runs.join,fold,start,run],by simpa [Runs.items] using ho⟩
    | two l q hl hq =>
      intro inside
      obtain ⟨a,ra,pa⟩ := hl (.trans ⟨[],q.items,by simp [Runs.items]⟩ inside)
      obtain ⟨b,rb,pb⟩ := hq (.trans ⟨l.items,[],by simp [Runs.items]⟩ inside)
      obtain ⟨c,rc,pc⟩ := two _ _ a b inside pa pb
      exact ⟨c,by simp [Runs.join,ra,rb,rc],pc⟩
  obtain ⟨out,run,ho⟩ := tree r.runs (List.infix_refl _)
  exact ⟨out,by simp only [reduce.default,drive,bind_ok]; exact run,ho⟩

/-! ### Slices in pieces -/

theorem pieces_length (n : Nat) (s : Slice α) : (pieces n s).length = (s.val.length + n - 1) / n := by simp [pieces]

theorem pieces_get (n : Nat) (s : Slice α) (i : Nat) (h : i < (pieces n s).length) :
    (pieces n s)[i].val = (s.val.drop (i*n)).take n := by simp [pieces,Slice.from_val]

theorem cut_flatten (n : Nat) (pos : 0 < n) : ∀ (k : Nat) (xs : List α), xs.length ≤ k*n →
    ((List.range k).map fun i => (xs.drop (i*n)).take n).flatten = xs
  | 0, xs, h => by simp at h; simp [h]
  | k+1, xs, h => by
    have rest := cut_flatten n pos k (xs.drop n) (by rw [List.length_drop,Nat.succ_mul] at *; omega)
    rw [List.range_succ_eq_map,List.map_cons,List.flatten_cons,List.map_map]
    simp only [Nat.zero_mul,List.drop_zero]
    conv_rhs => rw [← List.take_append_drop n xs,← rest]
    congr 3
    funext i
    simp only [Function.comp,List.drop_drop,Nat.succ_mul]
    congr 2; omega

/-- The pieces are the slice, in order. -/
theorem pieces_flatten (n : Nat) (pos : 0 < n) (s : Slice α) : ((pieces n s).map (·.val)).flatten = s.val := by
  rw [← cut_flatten n pos ((s.val.length + n - 1) / n) s.val (by
    have whole := Nat.div_add_mod (s.val.length + n - 1) n
    have part := Nat.mod_lt (s.val.length + n - 1) pos
    rw [Nat.mul_comm] at whole; omega)]
  congr 1
  simp [pieces,Slice.from_val]

/-! ### Writing to separate items -/

theorem lends_iter_mut (par : Par) (s : Slice α) (out : List α) (len : out.length = s.val.length) :
    ∃ i, Lends.put (⟨par,s⟩ : rayon.slice.IterMut α) out = ok i ∧ i.slice.val = out := by
  simp only [Lends.put]
  rw [dite_eq_left len]
  exact ⟨_,rfl,Slice.from_val _ _⟩

/-- Pieces that keep their lengths go back in order. -/
theorem lends_chunks_mut (par : Par) (s : Slice α) (n : Std.Usize) (pos : 0 < n.val) (out : List (Slice α))
    (len : out.map (·.val.length) = (pieces n.val s).map (·.val.length)) :
    ∃ i, Lends.put (⟨par,s,n⟩ : rayon.slice.chunks.ChunksMut α) out = ok i ∧ i.slice.val = (out.map (·.val)).flatten := by
  have whole : (out.map (·.val)).flatten.length = s.val.length := by
    rw [← pieces_flatten n.val pos s,List.length_flatten,List.length_flatten]
    simpa [List.map_map,Function.comp_def] using congrArg List.sum len
  simp only [Lends.put]
  rw [dite_eq_left ⟨len,whole⟩]
  exact ⟨_,rfl,Slice.from_val _ _⟩

/-- `for_each` over `&mut` items leaves in each what its own call left there. -/
theorem for_each_ok {F Back : Type} [lends : Lends Self Back] {inst : rayon.iter.ParallelIterator Self Item}
    {fn : Writes F Item Back} {i : Self} {xs : List Item} {out : List Back} {after : Self} (f : F) (h : Gives inst i xs)
    (run : each (fn.call f) xs = ok out) (put : lends.put i out = ok after) : for_each.default inst fn i f = ok after := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [for_each.default,ForEach.run,drive,bind_ok,run,put]

/-- What `eachAt` returns, if the function does on every item. -/
theorem eachAt_ok {β : Type} {f : Nat → α → Result β} {post : Nat → α → β → Prop} : ∀ (xs : List α) (m : Nat),
    (∀ (n : Nat) (x : α), xs[n]? = some x → ∃ y, f (m + n) x = ok y ∧ post n x y) →
    ∃ out, eachAt f m xs = ok out ∧ out.length = xs.length ∧ ∀ (n : Nat) (x : α), xs[n]? = some x → ∃ y, out[n]? = some y ∧ post n x y
  | [], _, _ => ⟨[],rfl,rfl,fun n x no => by simp at no⟩
  | x :: xs, m, run => by
    obtain ⟨y,ran,here⟩ := run 0 x rfl
    obtain ⟨out,rest,len,all_⟩ := eachAt_ok (post := fun n => post (n+1)) xs (m+1) fun n z at_ => by
      obtain ⟨w,ran,h⟩ := run (n+1) z (by simpa using at_)
      exact ⟨w,by rw [show m + 1 + n = m + (n + 1) by omega]; exact ran,h⟩
    refine ⟨y :: out,by simp only [eachAt,Nat.add_zero] at ran ⊢; simp only [ran,rest,bind_ok],by simp [len],fun n z at_ => ?_⟩
    cases n with
    | zero => cases at_; exact ⟨y,rfl,here⟩
    | succ n => simpa using all_ n z (by simpa using at_)

/-- `for_each_par` calls the closure once for each item, with some `Par` of its own. -/
theorem for_each_par_ok {F Back : Type} [lends : Lends Self Back] {inst : rayon.iter.ParallelIterator Self Item}
    {fn : Writes F (Par × Item) Back} {i : Self} {xs : List Item} (f : F) (h : Gives inst i xs) {post : Nat → Item → Back → Prop} {after : Self → Prop}
    (run : ∀ (par : Par) (n : Nat) (x : Item), xs[n]? = some x → ∃ y, fn.call f (par,x) = ok y ∧ post n x y)
    (put : ∀ out : List Back, out.length = xs.length → (∀ (n : Nat) (x : Item), xs[n]? = some x → ∃ y, out[n]? = some y ∧ post n x y) →
      ∃ r, lends.put i out = ok r ∧ after r) : ∃ r, bald_par.ParIteratorExt.for_each_par.default ⟨inst⟩ fn i f = ok r ∧ after r := by
  obtain ⟨items,drive,rfl⟩ := h
  obtain ⟨out,ran,len,all_⟩ := eachAt_ok (f := fun k x => fn.call f (items.par.child k,x)) items.all 0 fun n x at_ => run _ n x at_
  obtain ⟨r,done_,h⟩ := put out len all_
  exact ⟨r,by simp only [bald_par.ParIteratorExt.for_each_par.default,drive,ran,bind_ok]; exact done_,h⟩

/-- `try_for_each` over `&mut` items does the same if no call stops it. -/
theorem try_for_each_ok {F R Back : Type} [lends : Lends Self Back] {inst : rayon.iter.ParallelIterator Self Item}
    {fn : Writes F Item (R × Back)} {stops : rayon.iter.private.Try R Unit} {i : Self} {xs : List Item} {out : List (R × Back)}
    {after : Self} (f : F) (h : Gives inst i xs) (run : each (fn.call f) xs = ok out)
    (pass : ∀ x ∈ out, stops.goes_on x.1 = true) (put : lends.put i (out.map (·.2)) = ok after) :
    try_for_each.default inst fn stops i f = ok (stops.from_output (),after) := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [try_for_each.default,TryEach.run,drive,bind_ok,run,List.all_eq_true.mpr pass,ite_true,put]

/-- `for_each` over two kinds of `&mut` items. -/
theorem for_each_two {F X Y : Type} [lends : LendsTwo Self X Y] {inst : rayon.iter.ParallelIterator Self Item}
    {fn : Writes F Item (X × Y)} {i : Self} {xs : List Item} {out : List (X × Y)} {after : Self} (f : F) (h : Gives inst i xs)
    (run : each (fn.call f) xs = ok out) (put : lends.put i out = ok after) : for_each.default inst fn i f = ok (after,after) := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [for_each.default,ForEach.run,drive,bind_ok,run,put]

/-- `for_each` over three kinds of `&mut` items. -/
theorem for_each_three {F X Y W : Type} [lends : LendsThree Self X Y W] {inst : rayon.iter.ParallelIterator Self Item}
    {fn : Writes F Item (X × Y × W)} {i : Self} {xs : List Item} {out : List (X × Y × W)} {after : Self} (f : F) (h : Gives inst i xs)
    (run : each (fn.call f) xs = ok out) (put : lends.put i out = ok after) : for_each.default inst fn i f = ok (after,after,after) := by
  obtain ⟨r,drive,rfl⟩ := h
  simp only [for_each.default,ForEach.run,drive,bind_ok,run,put]

/-- Each result is that of some item. -/
theorem each_from {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = ok y
  | [], ys, h => by
    obtain rfl : [] = ys := by simpa [each] using h
    simp
  | x :: xs, ys, h => by
    simp only [each] at h
    cases one : f x using Result.cases with
    | ret y =>
      cases rest : each f xs using Result.cases with
      | ret ys' =>
        simp only [one,rest,bind_ok] at h
        obtain rfl : y :: ys' = ys := by simpa using h
        intro z at_
        obtain rfl | at_ := List.mem_cons.mp at_
        · exact ⟨x,by simp,one⟩
        · obtain ⟨w,here,run⟩ := each_from rest z at_
          exact ⟨w,by simp [here],run⟩
      | vis e k => simp [one,rest] at h
      | div => simp [one,rest] at h
    | vis e k => simp [one] at h
    | div => simp [one] at h

theorem chunks_mut_put {i j : rayon.slice.chunks.ChunksMut α} {out : List (Slice α)} (put : Lends.put i out = ok j) :
    j.slice.val.length = i.slice.val.length := by
  simp only [Lends.put] at put
  split at put
  · rename_i h
    obtain rfl := show _ = j by simpa using put
    rw [Slice.from_val]
    exact h.2
  · simp at put

theorem iter_mut_put {i j : rayon.slice.IterMut α} {out : List α} (put : Lends.put i out = ok j) : j.slice.val = out := by
  simp only [Lends.put] at put
  split at put
  · obtain rfl := show _ = j by simpa using put
    exact Slice.from_val _ _
  · simp at put

/-! ### Sorts -/

theorem mergeSort_congr (le le' : α → α → Bool) (xs : List α) (h : ∀ a ∈ xs, ∀ b ∈ xs, le a b = le' a b) :
    xs.mergeSort le = xs.mergeSort le' := by
  have := List.map_mergeSort (f := id) (r := le) (s := le') (l := xs) (by simpa using h)
  simpa using this

/-- A stable sort is the merge sort by the order that the comparison describes. -/
theorem stable_ok {cmp : α → α → Result Ordering} {s : Slice α} {below : α → α → Bool} (o : sort.Order cmp s.val below) :
    ∃ out, sort.stable cmp s = ok out ∧ out.val = s.val.mergeSort fun a b => !below b a := by
  have h : ∃ below, sort.Order cmp s.val below := ⟨below,o⟩
  unfold sort.stable
  rw [dite_eq_left h]
  refine ⟨_,rfl,?_⟩
  rw [Slice.from_val]
  apply mergeSort_congr
  intro a ha b hb
  obtain ⟨o1,r1,i1⟩ := h.choose_spec.1 b hb a ha
  obtain ⟨o2,r2,i2⟩ := o.1 b hb a ha
  rw [r1,ok.injEq] at r2
  subst r2
  rw [Bool.eq_iff_iff.mpr (i1.symm.trans i2)]

theorem mergeSort_ordered {below : α → α → Bool} {xs : List α}
    (asymm : ∀ a ∈ xs, ∀ b ∈ xs, below a b = true → below b a = false)
    (trans : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, below b a = false → below c b = false → below c a = false) :
    (xs.mergeSort fun a b => !below b a).Pairwise fun a b => below b a = false := by
  have whole := List.map_mergeSort (f := Subtype.val) (r := fun a b : {x // x ∈ xs} => !below b.val a.val)
    (s := fun a b => !below b a) (l := xs.attach) (fun _ _ _ _ => rfl)
  rw [List.attach_map_subtype_val] at whole
  rw [← whole,List.pairwise_map]
  refine (List.pairwise_mergeSort ?_ ?_ xs.attach).imp fun h => by simpa using h
  · intro a b c h k
    simp only [Bool.not_eq_true'] at h k ⊢
    exact trans a a.2 b b.2 c c.2 h k
  · intro a b
    cases h : below b.val a.val with
    | false => rfl
    | true => simp [asymm b b.2 a a.2 h]

/-- An unstable sort gives the same elements in order. -/
theorem unstable_ok {cmp : α → α → Result Ordering} {s : Slice α} {below : α → α → Bool} (o : sort.Order cmp s.val below) :
    ∃ out, sort.unstable cmp s = ok out ∧ out.val.Perm s.val ∧ out.val.Pairwise fun a b => below b a = false := by
  have perm := (core.slice.Slice.ties s.val).property
  obtain ⟨out,run,is⟩ := stable_ok (cmp := cmp) (below := below)
    (s := .from (core.slice.Slice.ties s.val).val (by rw [perm.length_eq]; exact s.property)) (by
      rw [Slice.from_val]
      exact ⟨fun a ha b hb => o.1 a (perm.subset ha) b (perm.subset hb),
        fun a ha b hb => o.2.1 a (perm.subset ha) b (perm.subset hb),
        fun a ha b hb c hc => o.2.2 a (perm.subset ha) b (perm.subset hb) c (perm.subset hc)⟩)
  rw [Slice.from_val] at is
  have same : out.val.Perm s.val := is ▸ (List.mergeSort_perm _ _).trans perm
  refine ⟨out,run,same,?_⟩
  rw [is]
  exact mergeSort_ordered (fun a ha b hb => o.2.1 a (perm.subset ha) b (perm.subset hb))
    fun a ha b hb c hc => o.2.2 a (perm.subset ha) b (perm.subset hb) c (perm.subset hc)

/-- Sorting by a number that each item has. -/
theorem order_nat {cmp : α → α → Result Ordering} {xs : List α} (n : α → Nat)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, cmp a b = ok (compare (n a) (n b))) : sort.Order cmp xs fun a b => decide (n a < n b) :=
  ⟨fun a ha b hb => ⟨_,h a ha b hb,by rw [Nat.compare_eq_lt,decide_eq_true_iff]⟩,
    fun _ _ _ _ => by simp only [decide_eq_true_iff,decide_eq_false_iff_not]; omega,
    fun _ _ _ _ _ _ => by simp only [decide_eq_false_iff_not]; omega⟩

end ParLaws
