import LinkResolveArchives

/-! Archive selection sees only names, binding and kind. The reference reads
the files again for each part of the command, and numbers them anew. Lists of
files that correspond in this way select files that correspond. Such lists
are written as one list of pairs here. The keys of local symbols contain the
number of the file, but no reference has such a key (`Public`). -/
namespace LinkResolve

/-- What the choice of members sees of a definition. -/
def Defn.sight (x : Defn) : Nat × Bool × Bool × Nat := (x.key,x.weak,x.common.isNone,x.kind)

/-- The key of a name, and not of a local symbol of one file (`localKey`). -/
def Public (k : Nat) : Bool := k == 0 || k % 257 != 0

/-- What it sees of a file. -/
def Object.sight (o : Object) : List (Nat × Bool × Bool × Nat) × List Ref :=
  ((o.defs.filter fun x => Public x.key).map Defn.sight,o.refs)

/-- References and tentative definitions have names. -/
structure Object.Clean (o : Object) : Prop where
  refs : ∀ r ∈ o.refs, Public r.key = true
  commons : ∀ x ∈ o.defs, x.common.isSome = true → Public x.key = true

private def asks (s : List (Nat × Bool × Bool × Nat) × List Ref) : List (Ref × Bool) :=
  s.2.map (·,false) ++ s.1.filterMap fun x => if x.2.2.1 then none else some (⟨x.1,false⟩,true)

private def hit (q : Ref × Bool) (x : Nat × Bool × Bool × Nat) : Bool := x.1 == q.1.key && (!q.2 || (!x.2.1 && x.2.2.1))

private def open_ (live : List (List (Nat × Bool × Bool × Nat) × List Ref)) (o : List (Nat × Bool × Bool × Nat) × List Ref)
    (q : Ref × Bool) : Bool :=
  !q.1.weak && !(live.any fun s => s.1.any (hit q)) && o.1.any fun x => hit q x && (!q.2 || x.2.2.2 != 2)

private theorem flat_congr {α β} {xs : List α} {f g : α → List β} (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  rw [List.flatMap_def,List.flatMap_def,List.map_congr_left h]

private theorem find_congr {α} {xs : List α} {f g : α → Bool} (h : ∀ x ∈ xs, f x = g x) : xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.find?_cons,List.find?_cons,h x (by simp),ih fun y m => h y (by simp [m])]

private theorem filter_congr {α β} {xs : List α} {f g : α → Option β} (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.filterMap_cons,List.filterMap_cons,h x (by simp),ih fun y m => h y (by simp [m])]

private theorem demands_sight {live : List Object} (clean : ∀ o ∈ live, o.Clean) :
    (demands .gnu live).map (fun d => (d.ref,d.upgrade)) = live.flatMap fun o => asks o.sight := by
  unfold demands
  rw [List.map_flatMap]
  refine flat_congr fun o m => ?_
  have none_ : (ArchiveMode.gnu == .lazy) = false := rfl
  simp only [none_,Bool.false_eq_true,ite_false,List.map_append,List.map_map,asks,Object.sight,List.filterMap_map,List.map_filterMap,
    List.filterMap_filter]
  refine congr (congrArg _ (List.map_congr_left fun _ _ => rfl)) (filter_congr fun x mx => ?_)
  cases h : x.common with
  | none => simp [Defn.sight,h]
  | some _ => simp [Defn.sight,h,(clean o m).commons x mx (by simp [h])]

private theorem any_filter {α} {xs : List α} {f g : α → Bool} (h : ∀ x ∈ xs, f x = true → g x = true) : xs.any f = (xs.filter g).any f := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true,List.mem_filter]
  exact ⟨fun ⟨x,m,p⟩ => ⟨x,⟨m,h x m p⟩,p⟩,fun ⟨x,m,p⟩ => ⟨x,m.1,p⟩⟩

private theorem eligible_sight (live : List Object) {d : Demand} (name : Public d.ref.key = true) (o : Object) :
    eligible .gnu live (d,o) = open_ (live.map Object.sight) o.sight (d.ref,d.upgrade) := by
  have same : answers d = fun x => hit (d.ref,d.upgrade) x.sight := rfl
  have mode : (ArchiveMode.gnu != ArchiveMode.fortran) = true := rfl
  have gnu : (ArchiveMode.gnu != ArchiveMode.gnu) = false := rfl
  have public_ (x : Defn) (h : hit (d.ref,d.upgrade) x.sight = true) : Public x.key = true := by
    have : x.key = d.ref.key := by simp only [hit,Defn.sight,Bool.and_eq_true,beq_iff_eq] at h; exact h.1
    rw [this]; exact name
  have served (x : Object) : (x.defs.any fun x => hit (d.ref,d.upgrade) x.sight) =
      (x.defs.filter fun x => Public x.key).any fun x => hit (d.ref,d.upgrade) x.sight := any_filter fun x _ h => public_ x h
  have offers : (o.defs.any fun x => hit (d.ref,d.upgrade) x.sight && (!d.upgrade || x.kind != 2)) =
      (o.defs.filter fun x => Public x.key).any fun x => hit (d.ref,d.upgrade) x.sight && (!d.upgrade || x.kind != 2) :=
    any_filter fun x _ h => public_ x (Bool.and_eq_true_iff.mp h).1
  simp only [eligible,open_,availableLater,List.any_map,Object.sight,Function.comp_def,same,mode,gnu,Bool.true_or,Bool.and_true,Bool.or_false,
    served,offers]
  rfl

/-- The next member is the first that some open demand wants. -/
private theorem next_sight {live : List Object} (clean : ∀ o ∈ live, o.Clean) (pool : List Object) :
    next .gnu live pool = pool.find? fun o => ((live.flatMap fun o => asks o.sight).any (open_ (live.map Object.sight) o.sight)) := by
  have none_ : (ArchiveMode.gnu == .lazy) = false := rfl
  unfold next choose
  simp only [none_,Bool.false_eq_true,ite_false]
  induction pool with
  | nil => rfl
  | cons o pool ih =>
    have test : ((live.flatMap fun o => asks o.sight).any (open_ (live.map Object.sight) o.sight)) =
        ((demands .gnu live).find? fun d => eligible .gnu live (d,o)).isSome := by
      rw [← demands_sight clean,List.any_map,Bool.eq_iff_iff,List.any_eq_true,List.find?_isSome]
      have named : ∀ d ∈ demands .gnu live, Public d.ref.key = true := by
        intro d ask
        obtain ⟨p,mp,one⟩ := demands_of.mp ask
        simp only [demands,List.flatMap_cons,List.flatMap_nil,List.append_nil,none_,Bool.false_eq_true,ite_false,List.mem_append,
          List.mem_map,List.mem_filterMap] at one
        rcases one with ⟨r,m,rfl⟩ | ⟨x,m,e⟩
        · exact (clean p mp).refs r m
        · split at e
          · cases e; exact (clean p mp).commons x m (by assumption)
          · cases e
      simp only [Function.comp]
      exact ⟨fun ⟨d,m,h⟩ => ⟨d,m,(eligible_sight live (named d m) o).trans h⟩,fun ⟨d,m,h⟩ => ⟨d,m,(eligible_sight live (named d m) o).symm.trans h⟩⟩
    rw [List.findSome?_cons,List.find?_cons,test]
    cases ((demands .gnu live).find? fun d => eligible .gnu live (d,o)) with
    | none => exact ih
    | some d => rfl

private theorem nodup_of_map {α β} {f : α → β} {xs : List α} (h : (xs.map f).Nodup) : xs.Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at h
  exact List.nodup_iff_pairwise_ne.mpr (h.imp fun ne e => ne (congrArg f e))

/-- Pairs of files that look the same, with no file twice. -/
structure Paired (zs : List (Object × Object)) : Prop where
  same : ∀ z ∈ zs, z.1.sight = z.2.sight ∧ z.1.Clean ∧ z.2.Clean
  left : (zs.map Prod.fst).Nodup
  right : (zs.map Prod.snd).Nodup

private theorem cut {zs front back : List (Object × Object)} {z : Object × Object} (f : Object × Object → Object) (once : (zs.map f).Nodup)
    (eq : zs = front ++ z :: back) : remainder .gnu (zs.map f) (f z) = (back ++ front).map f := by
  subst eq
  rw [List.map_append,List.map_cons,remainder_at]
  · simp
  · rw [List.map_append,List.map_cons] at once
    exact fun m => (List.nodup_append.mp once).2.2 _ m _ (by simp) rfl

/-- Corresponding files are selected. -/
theorem select_pairs {live pool : List (Object × Object)} (p : Paired (live ++ pool)) :
    ∃ ws, (∀ z ∈ ws, z ∈ pool) ∧ (live ++ ws).Nodup ∧ select ⟨live.map Prod.fst,pool.map Prod.fst,.gnu⟩ = (live ++ ws).map Prod.fst ∧
      select ⟨live.map Prod.snd,pool.map Prod.snd,.gnu⟩ = (live ++ ws).map Prod.snd := by
  unfold select
  simp only [List.length_map]
  generalize pool.length = n
  induction n generalizing live pool with
  | zero => exact ⟨[],by simp,by simpa using (List.nodup_append.mp (nodup_of_map p.left)).1,by simp [drain]⟩
  | succ n ih =>
    have sights : live.map (Object.sight ∘ Prod.fst) = live.map (Object.sight ∘ Prod.snd) :=
      List.map_congr_left fun z m => (p.same z (by simp [m])).1
    have wants : (live.map Prod.fst).flatMap (fun o => asks o.sight) = (live.map Prod.snd).flatMap fun o => asks o.sight := by
      rw [List.flatMap_map,List.flatMap_map]
      exact flat_congr fun z m => by rw [(p.same z (by simp [m])).1]
    let test := fun z : Object × Object => ((live.map Prod.fst).flatMap fun o => asks o.sight).any
      (open_ ((live.map Prod.fst).map Object.sight) z.1.sight)
    have first : next .gnu (live.map Prod.fst) (pool.map Prod.fst) = (pool.find? test).map Prod.fst := by
      rw [next_sight (by simp only [List.mem_map]; rintro _ ⟨z,m,rfl⟩; exact (p.same z (by simp [m])).2.1),List.find?_map]; rfl
    have second : next .gnu (live.map Prod.snd) (pool.map Prod.snd) = (pool.find? test).map Prod.snd := by
      rw [next_sight (by simp only [List.mem_map]; rintro _ ⟨z,m,rfl⟩; exact (p.same z (by simp [m])).2.2),List.find?_map]
      congr 1
      refine find_congr fun z m => ?_
      simp only [Function.comp,test,wants,List.map_map]
      rw [sights,(p.same z (by simp [m])).1]
    simp only [drain,first,second]
    cases found : pool.find? test with
    | none => exact ⟨[],by simp,by simpa using (List.nodup_append.mp (nodup_of_map p.left)).1,by simp⟩
    | some z =>
      obtain ⟨_,front,back,eq,_⟩ := List.find?_eq_some_iff_append.mp found
      have pl := p.left; have pr := p.right
      rw [List.map_append] at pl pr
      have order : ((live ++ [z]) ++ (back ++ front)).Perm (live ++ pool) := by
        rw [eq,List.append_assoc]
        refine List.Perm.append_left live ?_
        rw [List.singleton_append,← List.cons_append]
        exact List.perm_append_comm
      have p' : Paired ((live ++ [z]) ++ (back ++ front)) :=
        ⟨fun w m => p.same w (order.mem_iff.mp m),(order.map _).nodup_iff.mpr p.left,(order.map _).nodup_iff.mpr p.right⟩
      obtain ⟨ws,sub,once,e1,e2⟩ := ih p'
      refine ⟨z :: ws,?_,by simpa using once,?_,?_⟩
      · intro w m
        rcases List.mem_cons.mp m with rfl | m
        · rw [eq]; simp
        · have := sub w m
          rw [eq]; simp only [List.mem_append,List.mem_cons] at this ⊢; rcases this with h | h <;> simp [h]
      · simp only [Option.map_some,cut Prod.fst (List.nodup_append.mp pl).2.1 eq]
        simpa using e1
      · simp only [Option.map_some,cut Prod.snd (List.nodup_append.mp pr).2.1 eq]
        simpa using e2

/-- Pairs of shelves. -/
structure Shelf₂ where
  required : Bool
  rows : List (Object × Object)

def Shelf₂.one (b : Shelf₂) : Shelf := ⟨b.required,b.rows.map Prod.fst⟩
def Shelf₂.two (b : Shelf₂) : Shelf := ⟨b.required,b.rows.map Prod.snd⟩

/-- Lists of pairs from one correspondence. -/
structure From (all zs : List (Object × Object)) : Prop where
  sub : ∀ z ∈ zs, z ∈ all
  once : zs.Nodup

section
variable {all : List (Object × Object)}

private theorem inj {f : Object × Object → Object} : ∀ {all : List (Object × Object)}, (all.map f).Nodup → ∀ z ∈ all, ∀ w ∈ all, f z = f w → z = w := by
  intro all once z hz w hw e
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hz
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hw
  have := (once.getElem_inj (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simp [ei,ej,e])
  subst this
  exact ei.symm.trans ej

private theorem mem_map {f : Object × Object → Object} (once : (all.map f).Nodup) {zs : List (Object × Object)} (h : ∀ z ∈ zs, z ∈ all)
    {z : Object × Object} (m : z ∈ all) : f z ∈ zs.map f ↔ z ∈ zs :=
  ⟨fun h' => by obtain ⟨w,mw,e⟩ := List.mem_map.mp h'; exact inj once w (h w mw) z m e ▸ mw,fun h' => List.mem_map_of_mem h'⟩

private theorem nodup_map {f : Object × Object → Object} (once : (all.map f).Nodup) {zs : List (Object × Object)} (h : From all zs) :
    (zs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  refine (List.nodup_iff_pairwise_ne.mp h.once).imp_of_mem fun hz hw ne e => ne ?_
  exact inj once _ (h.sub _ hz) _ (h.sub _ hw) e

private theorem map_inj {f : Object × Object → Object} (once : (all.map f).Nodup) : ∀ {zs ws : List (Object × Object)},
    (∀ z ∈ zs, z ∈ all) → (∀ z ∈ ws, z ∈ all) → zs.map f = ws.map f → zs = ws := by
  intro zs
  induction zs with
  | nil => intro ws _ _ e; simpa using e.symm
  | cons z zs ih =>
    intro ws h1 h2 e
    cases ws with
    | nil => simp at e
    | cons w ws =>
      simp only [List.map_cons,List.cons.injEq] at e
      rw [inj once z (h1 z (by simp)) w (h2 w (by simp)) e.1,ih (fun z m => h1 z (by simp [m])) (fun z m => h2 z (by simp [m])) e.2]

private theorem look_pairs (p : Paired all) {live : List (Object × Object)} (l : From all live) {b : Shelf₂} (r : From all b.rows) (first : Bool)
    (fresh : first = true → b.required = true → ∀ z ∈ b.rows, z ∉ live) :
    ∃ ws, From all ws ∧ (∀ z ∈ ws, z ∈ live ∨ z ∈ b.rows) ∧ look first (live.map Prod.fst) b.one = ws.map Prod.fst ∧
      look first (live.map Prod.snd) b.two = ws.map Prod.snd := by
  classical
  cases kind : b.required with
  | true =>
    cases first with
    | false => exact ⟨live,l,fun _ h => .inl h,by simp [look,Shelf₂.one,Shelf₂.two,kind]⟩
    | true =>
      refine ⟨live ++ b.rows,⟨fun z m => (List.mem_append.mp m).elim (l.sub z) (r.sub z),?_⟩,fun z m => List.mem_append.mp m,
        by simp [look,Shelf₂.one,Shelf₂.two,kind]⟩
      exact List.nodup_append.mpr ⟨l.once,r.once,fun z hz w hw e => fresh rfl kind w hw (e ▸ hz)⟩
  | false =>
    let rest := b.rows.filter fun z => decide (z ∉ live)
    have cutf {f : Object × Object → Object} (once : (all.map f).Nodup) :
        (b.rows.map f).filter (fun o => decide (o ∉ live.map f)) = rest.map f := by
      rw [List.filter_map]
      congr 1
      exact List.filter_congr fun z m => by simp only [Function.comp]; exact decide_eq_decide.mpr (not_congr (mem_map once l.sub (r.sub z m)))
    have whole : From all (live ++ rest) := by
      refine ⟨fun z m => (List.mem_append.mp m).elim (l.sub z) fun h => r.sub z (List.mem_filter.mp h).1,?_⟩
      refine List.nodup_append.mpr ⟨l.once,r.once.filter _,fun z hz w hw e => ?_⟩
      have := (List.mem_filter.mp hw).2
      simp only [decide_eq_true_eq] at this
      exact this (e ▸ hz)
    have pw : Paired (live ++ rest) := ⟨fun z m => p.same z (whole.sub z m),nodup_map p.left whole,nodup_map p.right whole⟩
    obtain ⟨ws,sub,once,e1,e2⟩ := select_pairs pw
    refine ⟨live ++ ws,⟨fun z m => (List.mem_append.mp m).elim (l.sub z) fun h => whole.sub z (by simp [sub z h]),once⟩,fun z m => ?_,?_,?_⟩
    · exact (List.mem_append.mp m).imp id fun h => (List.mem_filter.mp (sub z h)).1
    · rw [← e1]
      simp only [look,Shelf₂.one,kind,Bool.false_eq_true,ite_false]
      exact congrArg (fun x => select ⟨_,x,_⟩) (cutf p.left)
    · rw [← e2]
      simp only [look,Shelf₂.two,kind,Bool.false_eq_true,ite_false]
      exact congrArg (fun x => select ⟨_,x,_⟩) (cutf p.right)

private theorem round_pairs (p : Paired all) (first : Bool) (bs : List Shelf₂) : ∀ {live : List (Object × Object)}, From all live →
    (∀ b ∈ bs, From all b.rows) → (bs.flatMap Shelf₂.rows).Nodup →
    (first = true → ∀ b ∈ bs, b.required = true → ∀ z ∈ b.rows, z ∉ live) →
    ∃ ws, From all ws ∧ round first (live.map Prod.fst) (bs.map Shelf₂.one) = ws.map Prod.fst ∧
      round first (live.map Prod.snd) (bs.map Shelf₂.two) = ws.map Prod.snd := by
  induction bs with
  | nil => exact fun l _ _ _ => ⟨_,l,rfl,rfl⟩
  | cons b bs ih =>
    intro live l rows once fresh
    rw [List.flatMap_cons] at once
    obtain ⟨ws,w,from_,e1,e2⟩ := look_pairs p l (rows b (by simp)) first fun f => fresh f b (by simp)
    obtain ⟨vs,v,e3,e4⟩ := ih w (fun c m => rows c (by simp [m])) (List.nodup_append.mp once).2.1 fun f c m k z hz hw => by
      rcases from_ z hw with h | h
      · exact fresh f c (by simp [m]) k z hz h
      · exact (List.nodup_append.mp once).2.2 z h z (List.mem_flatMap.mpr ⟨c,m,hz⟩) rfl
    refine ⟨vs,v,?_,?_⟩
    · rw [← e3,← e1]; rfl
    · rw [← e4,← e2]; rfl

/-- The passes over corresponding groups load corresponding files. -/
theorem Passes.pairs (p : Paired all) {bs : List Shelf₂} (rows : ∀ b ∈ bs, From all b.rows) (once : (bs.flatMap Shelf₂.rows).Nodup)
    {first : Bool} {left result : List Object} (t : Passes (bs.map Shelf₂.one) first left result) :
    ∀ {live : List (Object × Object)}, From all live → left = live.map Prod.fst →
      (first = true → ∀ b ∈ bs, b.required = true → ∀ z ∈ b.rows, z ∉ live) →
      ∃ ws, From all ws ∧ result = ws.map Prod.fst ∧ Passes (bs.map Shelf₂.two) first (live.map Prod.snd) (ws.map Prod.snd) := by
  induction t with
  | @stop first left same =>
    intro live l e fresh
    subst e
    obtain ⟨ws,w,e1,e2⟩ := round_pairs p first bs l rows once fresh
    have := map_inj p.left l.sub w.sub (same.symm.trans e1)
    subst this
    exact ⟨live,l,rfl,.stop e2⟩
  | more _ ih =>
    intro live l e fresh
    subst e
    obtain ⟨ws,w,e1,e2⟩ := round_pairs p _ bs l rows once fresh
    obtain ⟨vs,v,e3,t⟩ := ih w e1 (fun f => by cases f)
    exact ⟨vs,v,e3,.more (by rw [e2]; exact t)⟩
end

#print axioms Passes.pairs
#print axioms select_pairs
end LinkResolve
