import LinkResolveArchives
import CoreLinkSearchOrder

/-! The search of the claim about ELF links (`CoreLink.Search`) and the one that Bald's archive scan is proved against (`Links`). The first asks of
each candidate in turn whether a name is wanted, the second asks of all open references which member comes next. They load the same files in the same
order, if the first wants a candidate whenever a reference can pull it. -/
namespace LinkResolve
open CoreLink (Search)
open CoreLink.Search (Pass Exhausts Rounds Settles)
variable {σ μ : Type}

/-- The search `x` wants what an open reference can pull, for the candidates `mine` that are not loaded yet. `obj` is the candidate as an object, `always` says that it is a named file,
and `known s live` that these files are loaded in the state `s`. -/
structure Mirrors (x : Search σ μ) (obj : μ → Object) (always : μ → Bool) (mine : μ → Prop) (known : σ → List Object → Prop) : Prop where
  must : ∀ {s live m}, known s live → mine m → obj m ∉ live → always m = true → x.wants s m = true
  asks : ∀ {s live m}, known s live → mine m → obj m ∉ live → always m = false → (x.wants s m = true ↔ ∃ d ∈ demands .gnu live, Eligible .gnu live (d,obj m))
  adds : ∀ {s t live m}, known s live → mine m → obj m ∉ live → x.load s m = .ok t → known t (live ++ [obj m])

private theorem next_none {live : List Object} {o : Object} (idle : ∀ d ∈ demands .gnu live, ¬Eligible .gnu live (d,o)) :
    ((demands .gnu live).find? fun d => eligible .gnu live (d,o)) = none :=
  List.find?_eq_none.mpr fun d hd h => idle d hd ((eligible_iff _ _ _).mp h)

private theorem next_cons (live pool : List Object) (o : Object) :
    next .gnu live (o :: pool) = if ((demands .gnu live).find? fun d => eligible .gnu live (d,o)).isSome then some o else next .gnu live pool := by
  unfold next choose
  simp only [show (ArchiveMode.gnu == ArchiveMode.lazy) = false from rfl,Bool.false_eq_true,ite_false,List.findSome?_cons]
  cases (demands .gnu live).find? fun d => eligible .gnu live (d,o) <;> simp

private theorem next_last (live : List Object) (o : Object) (idle : ∀ d ∈ demands .gnu live, ¬Eligible .gnu live (d,o)) :
    ∀ pool, next .gnu live (pool ++ [o]) = next .gnu live pool
  | [] => by rw [List.nil_append,next_cons,next_none idle]; rfl
  | y :: pool => by rw [List.cons_append,next_cons,next_cons,next_last live o idle pool]

/-- A member that nothing can pull now may as well come last. -/
private theorem rotate {live pool result : List Object} {o : Object} (once : (o :: pool).Nodup) (idle : ∀ d ∈ demands .gnu live, ¬Eligible .gnu live (d,o))
    (t : Trace .gnu live (pool ++ [o]) result) : Trace .gnu live (o :: pool) result := by
  have same : next .gnu live (o :: pool) = next .gnu live (pool ++ [o]) := by rw [next_cons,next_none idle,next_last live o idle]; rfl
  cases t with
  | stop settled => exact .stop ((stop_iff _ _ _).mp (same.trans ((stop_iff _ _ _).mpr settled)))
  | @step _ _ y _ pull rest =>
    have pull' := (next_iff _ _ _ _).mp (same.trans ((next_iff _ _ _ _).mpr pull))
    refine .step pull' ?_
    have other : y ≠ o := by
      rintro rfl
      obtain ⟨d,⟨yes,before,after,eq,_⟩⟩ := pull
      exact idle d (probes_iff.mp (show (d,y) ∈ _ by rw [eq]; simp)).1 yes
    have mem : y ∈ pool := by simpa [other] using pull.member
    obtain ⟨front,back,rfl⟩ := List.append_of_mem mem
    have fresh : y ∉ front := fun h => (List.nodup_append.mp (List.nodup_cons.mp once).2).2.2 y h y (by simp) rfl
    have a := remainder_at (front := front) (back := back ++ [o]) fresh
    have b := remainder_at (front := o :: front) (back := back) (show y ∉ o :: front by simp [fresh,other])
    rw [List.append_assoc,List.cons_append,a] at rest
    rw [show o :: (front ++ y :: back) = (o :: front) ++ y :: back from rfl,b]
    simpa using rest

section
variable {x : Search σ μ} {obj : μ → Object} {always : μ → Bool} {mine : μ → Prop} {known : σ → List Object → Prop}

open Classical in
private theorem pass_traces (w : Mirrors x obj always mine known) {s t : σ} {ms rest : List μ} (pass : Pass x s ms t rest) : ∀ {live : List Object}, known s live →
    (∀ m ∈ ms, always m = false ∧ mine m ∧ obj m ∉ live) → (ms.map obj).Nodup →
    ∃ more, known t (live ++ more) ∧ more.length + rest.length = ms.length ∧ rest.map obj = (ms.map obj).filter (· ∉ more) ∧ (∀ o ∈ more, o ∈ ms.map obj) ∧ (∀ m ∈ rest, m ∈ ms) ∧
      (more = [] → ∀ m ∈ ms, x.wants s m = false) ∧
      ∀ passed result, (ms.map obj ++ passed).Nodup → Trace .gnu (live ++ more) (passed ++ rest.map obj) result → Trace .gnu live (ms.map obj ++ passed) result := by
  induction pass with
  | done s => exact fun k _ _ => ⟨[],by simpa using k,rfl,rfl,by simp,by simp,by simp,fun passed result _ t => by simpa using t⟩
  | @take s t u m ms rest wanted loaded _ ih =>
    intro live k lazy_ once
    obtain ⟨fresh,once'⟩ := List.nodup_cons.mp once
    obtain ⟨more,k',size,left,inside,sub,_,trace⟩ := ih (w.adds k (lazy_ m (by simp)).2.1 (lazy_ m (by simp)).2.2 loaded) (fun n h => by
      obtain ⟨a,b,c⟩ := lazy_ n (by simp [h])
      refine ⟨a,b,fun yes => ?_⟩
      rcases List.mem_append.mp yes with yes | yes
      · exact c yes
      · exact fresh (List.mem_singleton.mp yes ▸ List.mem_map_of_mem h)) once'
    refine ⟨obj m :: more,by simpa using k',by simp only [List.length_cons]; omega,?_,?_,fun m h => List.mem_cons_of_mem _ (sub m h),fun h => by simp at h,fun passed result once t => ?_⟩
    · rw [left,List.map_cons,List.filter_cons_of_neg (by simp)]
      refine List.filter_congr fun o ho => ?_
      have : o ≠ obj m := fun h => fresh (h ▸ ho)
      simp [this]
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · simp
      · exact List.mem_cons_of_mem _ (inside o ho)
    · obtain ⟨d,hd,yes⟩ := (w.asks k (lazy_ m (by simp)).2.1 (lazy_ m (by simp)).2.2 (lazy_ m (by simp)).1).mp wanted
      have pull : next .gnu live (obj m :: (ms.map obj ++ passed)) = some (obj m) := by
        rw [next_cons,ite_eq_left (List.find?_isSome.mpr ⟨d,hd,(eligible_iff _ _ _).mpr yes⟩)]
      refine .step ((next_iff _ _ _ _).mp pull) ?_
      have at_ := remainder_at (front := []) (back := ms.map obj ++ passed) (o := obj m) (by simp)
      rw [List.nil_append,List.append_nil] at at_
      rw [show (m :: ms).map obj ++ passed = obj m :: (ms.map obj ++ passed) from rfl,at_]
      exact trace passed result (List.nodup_cons.mp once).2 (by simpa using t)
  | @skip s u m ms rest unwanted _ ih =>
    intro live k lazy_ once
    obtain ⟨fresh,once'⟩ := List.nodup_cons.mp once
    obtain ⟨more,k',size,left,inside,sub,quiet,trace⟩ := ih k (fun m h => lazy_ m (by simp [h])) once'
    refine ⟨more,k',by simp only [List.length_cons]; omega,?_,fun o ho => List.mem_cons_of_mem _ (inside o ho),?_,fun h => ?_,fun passed result once t => ?_⟩
    · rw [List.map_cons,List.map_cons,List.filter_cons_of_pos (by simpa using fun h => fresh (inside _ h)),left]
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · simp
      · exact List.mem_cons_of_mem _ (sub n hn)
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact unwanted
      · exact quiet h n hn
    · refine rotate once (fun d hd yes => ?_) ?_
      · rw [(w.asks k (lazy_ m (by simp)).2.1 (lazy_ m (by simp)).2.2 (lazy_ m (by simp)).1).mpr ⟨d,hd,yes⟩] at unwanted; cases unwanted
      · change Trace .gnu live (ms.map obj ++ passed ++ [obj m]) result
        rw [List.append_assoc]
        refine trace (passed ++ [obj m]) result ?_ (by simpa using t)
        rw [← List.append_assoc]
        exact (List.perm_append_singleton (obj m) (ms.map obj ++ passed)).nodup_iff.mpr once

open Classical in
/-- One archive, until a whole pass loads nothing. -/
private theorem exhausts_trace (w : Mirrors x obj always mine known) {s t : σ} {pool rest : List μ} (e : Exhausts x s pool t rest) : ∀ {live : List Object}, known s live →
    (∀ m ∈ pool, always m = false ∧ mine m ∧ obj m ∉ live) → (pool.map obj).Nodup →
    ∃ more, known t (live ++ more) ∧ more.length + rest.length = pool.length ∧ rest.map obj = (pool.map obj).filter (· ∉ more) ∧ (∀ o ∈ more, o ∈ pool.map obj) ∧ (∀ m ∈ rest, m ∈ pool) ∧
      Trace .gnu live (pool.map obj) (live ++ more) := by
  induction e with
  | @stop s t pool rest pass same =>
    intro live k lazy_ once
    obtain ⟨more,k',size,left,inside,sub,quiet,trace⟩ := pass_traces w pass k lazy_ once
    obtain rfl : more = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨[],k',size,left,inside,sub,?_⟩
    have := trace [] live (by simpa using once) (by
      rw [List.append_nil,List.nil_append]
      refine .stop fun d hd hard o ho offer => Classical.byContradiction fun open_ => ?_
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ho
      have := (w.asks k (lazy_ m (sub m hm)).2.1 (lazy_ m (sub m hm)).2.2 (lazy_ m (sub m hm)).1).mpr ⟨d,hd,hard,open_,offer⟩
      rw [quiet rfl m (sub m hm)] at this; cases this)
    simpa using this
  | @again s t u pool left rest pass less _ ih =>
    intro live k lazy_ once
    obtain ⟨more,k',size,left_,inside,sub,_,trace⟩ := pass_traces w pass k lazy_ once
    obtain ⟨more',k2,size',rest_,inside',sub',trace'⟩ := ih k' (fun m h => by
      obtain ⟨a,b,c⟩ := lazy_ m (sub m h)
      have : obj m ∈ left.map obj := List.mem_map_of_mem h
      rw [left_] at this
      exact ⟨a,b,fun yes => (List.mem_append.mp yes).elim c (by simpa using (List.mem_filter.mp this).2)⟩) (by rw [left_]; exact once.filter _)
    refine ⟨more ++ more',by simpa using k2,by rw [List.length_append]; omega,?_,?_,fun m h => sub m (sub' m h),?_⟩
    · rw [rest_,left_,List.filter_filter]
      refine List.filter_congr fun o _ => ?_
      simp [Bool.and_comm]
    · intro o ho
      rcases List.mem_append.mp ho with h | h
      · exact inside o h
      · have := inside' o h
        rw [left_] at this
        exact (List.mem_filter.mp this).1
    · have := trace [] (live ++ more ++ more') (by simpa using once) (by simpa using trace')
      simpa using this

/-- Named files are loaded one after the other. -/
private theorem always_all (w : Mirrors x obj always mine known) {s t : σ} {ms rest : List μ} (pass : Pass x s ms t rest) : ∀ {live : List Object}, known s live → (∀ m ∈ ms, always m = true ∧ mine m ∧ obj m ∉ live) → (ms.map obj).Nodup →
    rest = [] ∧ known t (live ++ ms.map obj) := by
  induction pass with
  | done s => exact fun k _ _ => ⟨rfl,by simpa using k⟩
  | @take s _ _ m _ _ _ loaded _ ih =>
    intro live k named once
    obtain ⟨fresh,once'⟩ := List.nodup_cons.mp once
    obtain ⟨e,k'⟩ := ih (w.adds k (named m (by simp)).2.1 (named m (by simp)).2.2 loaded) (fun n h => by
      obtain ⟨a,b,c⟩ := named n (by simp [h])
      refine ⟨a,b,fun yes => ?_⟩
      rcases List.mem_append.mp yes with yes | yes
      · exact c yes
      · exact fresh (List.mem_singleton.mp yes ▸ List.mem_map_of_mem h)) once'
    exact ⟨e,by simpa using k'⟩
  | @skip s u m ms rest unwanted _ _ =>
    intro live k named _
    rw [w.must k (named m (by simp)).2.1 (named m (by simp)).2.2 (named m (by simp)).1] at unwanted; cases unwanted

private inductive Each {A B : Type} (P : A → B → Prop) : List A → List B → Prop
  | nil : Each P [] []
  | cons {a b as bs} (one : P a b) (others : Each P as bs) : Each P (a :: as) (b :: bs)

private theorem Each.next {A B : Type} {P Q : A → B → Prop} {as : List A} {bs : List B} (h : Each P as bs) (step : ∀ a, ∀ b ∈ bs, P a b → Q a b) : Each Q as bs := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (step _ _ (by simp) one) (ih fun a b mb => step a b (by simp [mb]))

private theorem Each.mapped {A B : Type} {P : A → B → Prop} {f : A → B} : ∀ {as : List A}, (∀ a ∈ as, P a (f a)) → Each P as (as.map f)
  | [], _ => .nil
  | a :: _, h => .cons (h a (by simp)) (Each.mapped fun b mb => h b (by simp [mb]))

/-- An input as a shelf. -/
def shelfOf (obj : μ → Object) (always : μ → Bool) (pool : List μ) : Shelf := ⟨pool.all always,pool.map obj⟩

open Classical in
/-- What the search has left of a shelf: all of it before the first pass, later no named file, and of an archive the members that are not loaded. -/
private def Stands (obj : μ → Object) (always : μ → Bool) (mine : μ → Prop) (first : Bool) (live : List Object) (pool : List μ) (b : Shelf) : Prop :=
  if b.required then (if first then pool.map obj = b.rows ∧ ∀ m ∈ pool, always m = true ∧ mine m ∧ obj m ∉ live else pool = [])
  else (∀ m ∈ pool, always m = false ∧ mine m) ∧ pool.map obj = b.rows.filter (· ∉ live)

open Classical in
/-- Once more through one shelf. -/
private theorem shelf_looks (w : Mirrors x obj always mine known) {s t : σ} {pool rest : List μ} (e : Exhausts x s pool t rest) {live : List Object} (k : known s live) {first : Bool} {b : Shelf}
    (stands : Stands obj always mine first live pool b) (once : b.rows.Nodup) :
    known t (look first live b) ∧ Stands obj always mine false (look first live b) rest b ∧ (look first live b).length + rest.length = live.length + pool.length ∧
      ∀ o ∈ look first live b, o ∈ live ∨ o ∈ b.rows := by
  unfold Stands at stands
  unfold look Stands
  cases named : b.required with
  | true =>
    rw [named] at stands
    simp only [ite_true] at stands ⊢
    cases first with
    | true =>
      simp only [ite_true] at stands ⊢
      obtain ⟨rows,all⟩ := stands
      suffices rest = [] ∧ known t (live ++ pool.map obj) by
        obtain ⟨rfl,k'⟩ := this
        refine ⟨rows ▸ k',by simp,by rw [← rows]; simp,fun o ho => List.mem_append.mp ho⟩
      cases e with
      | stop pass _ => exact always_all w pass k all (rows ▸ once)
      | again pass _ more =>
        obtain ⟨rfl,k'⟩ := always_all w pass k all (rows ▸ once)
        cases more with
        | stop pass _ => cases pass; exact ⟨rfl,k'⟩
        | again _ less _ => simp at less
    | false =>
      simp only [Bool.false_eq_true,ite_false] at stands ⊢
      subst stands
      cases e with
      | stop pass _ => cases pass; exact ⟨k,rfl,rfl,fun o h => .inl h⟩
      | again _ less _ => simp at less
  | false =>
    rw [named] at stands
    simp only [Bool.false_eq_true,ite_false] at stands ⊢
    obtain ⟨lazy_,rows⟩ := stands
    obtain ⟨more,k',size,left,inside,sub,trace⟩ := exhausts_trace w e k (fun m h => ⟨(lazy_ m h).1,(lazy_ m h).2,by
      have : obj m ∈ pool.map obj := List.mem_map_of_mem h
      rw [rows] at this
      simpa using (List.mem_filter.mp this).2⟩) (by rw [rows]; exact once.filter _)
    have is : select ⟨live,b.rows.filter (· ∉ live),.gnu⟩ = live ++ more := (select_exact _ _).mpr (rows ▸ trace)
    rw [is]
    refine ⟨k',⟨fun m h => lazy_ m (sub m h),?_⟩,by rw [List.length_append]; omega,fun o ho => ?_⟩
    · rw [left,rows,List.filter_filter]
      refine List.filter_congr fun o _ => ?_
      simp [Bool.and_comm]
    · rcases List.mem_append.mp ho with h | h
      · exact .inl h
      · have := inside o h
        rw [rows] at this
        exact .inr (List.mem_filter.mp this).1

open Classical in
/-- Files of other shelves don't matter. -/
private theorem Stands.other {first : Bool} {live more : List Object} {pool : List μ} {b : Shelf} (h : Stands obj always mine first live pool b) (apart : ∀ o ∈ b.rows, o ∈ more → o ∈ live)
    (grow : ∀ o ∈ live, o ∈ more) : Stands obj always mine first more pool b := by
  unfold Stands at h ⊢
  cases named : b.required with
  | true =>
    rw [named] at h
    simp only [ite_true] at h ⊢
    cases first with
    | false => exact h
    | true => exact ⟨h.1,fun m hm => ⟨(h.2 m hm).1,(h.2 m hm).2.1,fun yes => (h.2 m hm).2.2 (apart _ (h.1 ▸ List.mem_map_of_mem hm) yes)⟩⟩
  | false =>
    rw [named] at h
    simp only [Bool.false_eq_true,ite_false] at h ⊢
    refine ⟨h.1,h.2.trans (List.filter_congr fun o ho => ?_)⟩
    simpa using ⟨fun yes => grow o yes,fun yes => apart o ho yes⟩

/-- Once more through all shelves of a unit. -/
private theorem round_looks (w : Mirrors x obj always mine known) {s t : σ} {pools rests : List (List μ)} (r : Rounds x s pools t rests) : ∀ {live : List Object} {first : Bool} {bs : List Shelf},
    known s live → Each (Stands obj always mine first live) pools bs → (bs.flatMap Shelf.rows).Nodup →
    known t (round first live bs) ∧ Each (Stands obj always mine false (round first live bs)) rests bs ∧
      (round first live bs).length + CoreLink.Search.count rests = live.length + CoreLink.Search.count pools ∧ ∀ o ∈ round first live bs, o ∈ live ∨ o ∈ bs.flatMap Shelf.rows := by
  induction r with
  | done s =>
    intro live first bs k stands _
    cases stands
    exact ⟨k,.nil,rfl,fun o h => .inl h⟩
  | @more s t u pool rest pools rests one _ ih =>
    intro live first bs k stands once
    cases stands with
    | @cons _ b _ bs here others =>
      rw [List.flatMap_cons] at once
      obtain ⟨own,outer,apart⟩ := List.nodup_append.mp once
      obtain ⟨k',left,size,inside⟩ := shelf_looks w one k here own
      have grows := look_grows first live b
      obtain ⟨k2,lefts,size',inside'⟩ := ih k' (others.next fun pool c mc st => st.other (fun o ho more => (inside o more).resolve_right fun h =>
        apart o h o (List.mem_flatMap.mpr ⟨c,mc,ho⟩) rfl) grows) outer
      refine ⟨k2,.cons (left.other (fun o ho more => (inside' o more).resolve_right fun h => apart o ho o h rfl) (round_grows first _ bs)) lefts,?_,fun o ho => ?_⟩
      · simp only [CoreLink.Search.count,List.map_cons,List.sum_cons] at size' ⊢
        change (round first (look first live b) bs).length + _ = _
        omega
      · rw [List.flatMap_cons,List.mem_append]
        rcases inside' o ho with h | h
        · exact (inside o h).imp_right .inl
        · exact .inr (.inr h)

/-- A unit, until a whole pass loads nothing. -/
private theorem settles_passes (w : Mirrors x obj always mine known) {s t : σ} {pools rests : List (List μ)} (r : Settles x s pools t rests) : ∀ {live : List Object} {first : Bool} {bs : List Shelf},
    known s live → Each (Stands obj always mine first live) pools bs → (bs.flatMap Shelf.rows).Nodup →
    ∃ result, Passes bs first live result ∧ known t result ∧ ∀ o ∈ result, o ∈ live ∨ o ∈ bs.flatMap Shelf.rows := by
  induction r with
  | stop round_ same =>
    intro live first bs k stands once
    obtain ⟨k',_,size,_⟩ := round_looks w round_ k stands once
    obtain ⟨more,e⟩ := round_prefix first bs live
    rw [e,List.length_append] at size
    obtain rfl : more = [] := List.length_eq_zero_iff.mp (by omega)
    rw [List.append_nil] at e
    exact ⟨live,.stop e,e ▸ k',fun o h => .inl h⟩
  | again round_ _ _ ih =>
    intro live first bs k stands once
    obtain ⟨k',left,_,inside⟩ := round_looks w round_ k stands once
    obtain ⟨result,passes,k2,inside'⟩ := ih k' left once
    exact ⟨result,.more passes,k2,fun o h => (inside' o h).elim (inside o) .inr⟩

/-- **Both searches load the same files in the same order.** Each input has only named files or only members of an archive, and no file is there twice. -/
theorem search_links (w : Mirrors x obj always mine known) : ∀ {groups : List (List (List μ))} {s t : σ} {live : List Object}, x.run s groups = .ok t → known s live →
    (∀ g ∈ groups, ∀ pool ∈ g, (∀ m ∈ pool, always m = true) ∨ (pool ≠ [] ∧ ∀ m ∈ pool, always m = false)) → (groups.flatten.flatten.map obj).Nodup →
    (∀ m ∈ groups.flatten.flatten, mine m ∧ obj m ∉ live) → ∃ result, Links live (groups.map (·.map (shelfOf obj always))) result ∧ known t result := by
  intro groups
  induction groups with
  | nil =>
    intro s t live ok k _ _ _
    cases ok
    exact ⟨live,.done,k⟩
  | cons g groups ih =>
    intro s t live ok k kinds once fresh
    unfold Search.run at ok
    rw [List.foldlM_cons] at ok
    cases settled : x.settle s g with
    | error e => rw [settled] at ok; cases ok
    | ok p =>
      obtain ⟨mid,rests⟩ := p
      rw [settled] at ok
      have ok : x.run mid groups = .ok t := ok
      have rows : (g.map (shelfOf obj always)).flatMap Shelf.rows = g.flatten.map obj := by
        rw [List.flatMap_map,List.map_flatten,List.flatMap_def]; rfl
      rw [List.flatten_cons,List.flatten_append,List.map_append] at once
      obtain ⟨own,outer,apart⟩ := List.nodup_append.mp once
      have stands : Each (Stands obj always mine true live) g (g.map (shelfOf obj always)) := by
        refine Each.mapped fun pool mp => ?_
        have here : ∀ m ∈ pool, mine m ∧ obj m ∉ live := fun m hm => fresh m (by simp only [List.flatten_cons,List.flatten_append,List.mem_append]; exact .inl (List.mem_flatten.mpr ⟨pool,mp,hm⟩))
        unfold Stands shelfOf
        dsimp only
        rcases kinds g (by simp) pool mp with all | ⟨some_,none_⟩
        · rw [List.all_eq_true.mpr all]
          exact ⟨rfl,fun m hm => ⟨all m hm,here m hm⟩⟩
        · have : pool.all always = false := by
            obtain ⟨m,rest,rfl⟩ := List.exists_cons_of_ne_nil some_
            simp [none_ m (by simp)]
          rw [this]
          refine ⟨fun m hm => ⟨none_ m hm,(here m hm).1⟩,(List.filter_eq_self.mpr fun o ho => ?_).symm⟩
          obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ho
          simpa using (here m hm).2
      obtain ⟨midway,passes,k',inside⟩ := settles_passes w (CoreLink.Search.settles_iff.mp settled) k stands (rows ▸ own)
      obtain ⟨result,links,k2⟩ := ih ok k' (fun h mh => kinds h (by simp [mh])) outer fun m hm => by
        obtain ⟨own_,new⟩ := fresh m (by simp only [List.flatten_cons,List.flatten_append,List.mem_append]; exact .inr hm)
        refine ⟨own_,fun yes => ?_⟩
        rcases inside _ yes with h | h
        · exact new h
        · rw [rows] at h
          exact apart _ h _ (List.mem_map_of_mem hm) rfl
      exact ⟨result,.unit passes links,k2⟩

#print axioms search_links
end


/-! A candidate that is never loaded changes nothing, so the search is the same without it. -/
section
variable {x : Search σ μ} (keep : μ → Bool)

private theorem pass_without {s t : σ} {ms rest : List μ} (h : Pass x s ms t rest) : ∃ ks, x.Loads s ks t ∧ (∀ k ∈ ks ++ rest, k ∈ ms) ∧
    ((∀ k ∈ ks, keep k = true) → Pass x s (ms.filter keep) t (rest.filter keep) ∧ (ms.filter keep).length + rest.length = ms.length + (rest.filter keep).length) := by
  induction h with
  | done s => exact ⟨[],.none _,by simp,fun _ => ⟨.done _,rfl⟩⟩
  | @take _ _ _ m _ _ wanted loaded _ ih =>
    obtain ⟨ks,loads,mem,same⟩ := ih
    refine ⟨m::ks,.more wanted loaded loads,by simp only [List.mem_append,List.mem_cons] at mem ⊢; grind,fun all => ?_⟩
    obtain ⟨p,n⟩ := same fun k hk => all k (by simp [hk])
    rw [List.filter_cons_of_pos (all m (by simp))]
    exact ⟨.take wanted loaded p,by simp only [List.length_cons]; omega⟩
  | @skip _ _ m _ _ unwanted _ ih =>
    obtain ⟨ks,loads,mem,same⟩ := ih
    refine ⟨ks,loads,by simp only [List.mem_append,List.mem_cons] at mem ⊢; grind,fun all => ?_⟩
    obtain ⟨p,n⟩ := same all
    by_cases k : keep m = true
    · rw [List.filter_cons_of_pos k,List.filter_cons_of_pos k]
      exact ⟨.skip unwanted p,by simp only [List.length_cons]; omega⟩
    · rw [List.filter_cons_of_neg k,List.filter_cons_of_neg k]
      exact ⟨p,by simp only [List.length_cons]; omega⟩

private theorem exhausts_without {s t : σ} {ms rest : List μ} (h : Exhausts x s ms t rest) : ∃ ks, x.Loads s ks t ∧ (∀ k ∈ ks ++ rest, k ∈ ms) ∧
    ((∀ k ∈ ks, keep k = true) → Exhausts x s (ms.filter keep) t (rest.filter keep) ∧ (ms.filter keep).length + rest.length = ms.length + (rest.filter keep).length) := by
  induction h with
  | stop pass _ =>
    obtain ⟨ks,loads,mem,same⟩ := pass_without keep pass
    exact ⟨ks,loads,mem,fun all => ⟨.stop (same all).1 (by have := (same all).2; omega),(same all).2⟩⟩
  | again pass _ _ ih =>
    obtain ⟨ks,loads,mem,same⟩ := pass_without keep pass
    obtain ⟨ls,loads',mem',same'⟩ := ih
    refine ⟨ks ++ ls,loads.trans loads',by simp only [List.mem_append] at mem mem' ⊢; grind,fun all => ?_⟩
    obtain ⟨p,n⟩ := same fun k hk => all k (by simp [hk])
    obtain ⟨p',n'⟩ := same' fun k hk => all k (by simp [hk])
    exact ⟨.again p (by omega) p',by omega⟩

private theorem rounds_without {s t : σ} {ps rest : List (List μ)} (h : Rounds x s ps t rest) : ∃ ks, x.Loads s ks t ∧ (∀ k ∈ ks ++ rest.flatten, k ∈ ps.flatten) ∧
    ((∀ k ∈ ks, keep k = true) → Rounds x s (ps.map (·.filter keep)) t (rest.map (·.filter keep)) ∧
      CoreLink.Search.count (ps.map (·.filter keep)) + CoreLink.Search.count rest = CoreLink.Search.count ps + CoreLink.Search.count (rest.map (·.filter keep))) := by
  induction h with
  | done => exact ⟨[],.none _,by simp,fun _ => ⟨.done _,rfl⟩⟩
  | more first _ ih =>
    obtain ⟨ks,loads,mem,same⟩ := exhausts_without keep first
    obtain ⟨ls,loads',mem',same'⟩ := ih
    refine ⟨ks ++ ls,loads.trans loads',by simp only [List.flatten_cons,List.mem_append] at mem mem' ⊢; grind,fun all => ?_⟩
    obtain ⟨p,n⟩ := same fun k hk => all k (by simp [hk])
    obtain ⟨p',n'⟩ := same' fun k hk => all k (by simp [hk])
    refine ⟨.more p p',?_⟩
    simp only [CoreLink.Search.count,List.map_cons,List.sum_cons] at n' ⊢
    omega

private theorem settles_without {s t : σ} {ps rest : List (List μ)} (h : Settles x s ps t rest) : ∃ ks, x.Loads s ks t ∧ (∀ k ∈ ks ++ rest.flatten, k ∈ ps.flatten) ∧
    ((∀ k ∈ ks, keep k = true) → Settles x s (ps.map (·.filter keep)) t (rest.map (·.filter keep))) := by
  induction h with
  | stop round _ =>
    obtain ⟨ks,loads,mem,same⟩ := rounds_without keep round
    exact ⟨ks,loads,mem,fun all => .stop (same all).1 (by have := (same all).2; omega)⟩
  | again round _ _ ih =>
    obtain ⟨ks,loads,mem,same⟩ := rounds_without keep round
    obtain ⟨ls,loads',mem',same'⟩ := ih
    refine ⟨ks ++ ls,loads.trans loads',by simp only [List.mem_append] at mem mem' ⊢; grind,fun all => ?_⟩
    obtain ⟨p,n⟩ := same fun k hk => all k (by simp [hk])
    exact .again p (by omega) (same' fun k hk => all k (by simp [hk]))

/-- **A search can leave out what it never loads.** -/
theorem run_without : ∀ {groups : List (List (List μ))} {s t : σ}, x.run s groups = .ok t → ∃ ks, x.Loads s ks t ∧ (∀ k ∈ ks, k ∈ groups.flatten.flatten) ∧
    ((∀ k ∈ ks, keep k = true) → x.run s (groups.map (·.map (·.filter keep))) = .ok t) := by
  intro groups
  induction groups with
  | nil => intro s t ok; cases ok; exact ⟨[],.none _,by simp,fun _ => rfl⟩
  | cons g groups ih =>
    intro s t ok
    simp only [Search.run,List.foldlM_cons,CoreLink.bind_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,⟨⟨u,left⟩,one,rfl⟩,ok⟩ := ok
    obtain ⟨ks,loads,mem,same⟩ := settles_without keep (CoreLink.Search.settles_iff.mp one)
    obtain ⟨ls,loads',mem',same'⟩ := ih ok
    refine ⟨ks ++ ls,loads.trans loads',by simp only [List.flatten_cons,List.mem_append] at mem mem' ⊢; grind,fun all => ?_⟩
    simp only [Search.run,List.map_cons,List.foldlM_cons,CoreLink.bind_ok,pure,Except.pure,Except.ok.injEq]
    exact ⟨_,⟨_,CoreLink.Search.settles_iff.mpr (same fun k hk => all k (by simp [hk])),rfl⟩,same' fun k hk => all k (by simp [hk])⟩
end

#print axioms run_without
end LinkResolve
