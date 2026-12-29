import MachoLoadRun

/-! The Lean linker's files, by the walk on numbers, for a command line on which objects can follow archives. -/
open CoreLink MachoLink
namespace MachoLoadMixed
open MachoLoading (World mark go_step)
open MachoLoadWalk MachoLoadRun

def members (all : List Candidate) : List Candidate := all.filter fun c => !c.always
def objects (all : List Candidate) : List Candidate := all.filter (·.always)

/-- The numbers of the files in their order on the command line. The next archive member has the number `m`, and the next other file `k`. -/
def order : List Candidate → Nat → Nat → List Nat
  | [], _, _ => []
  | c::cs, m, k => if c.always then k :: order cs m (k+1) else m :: order cs (m+1) k

/-- The Lean linker's work for each file. -/
def blocks : List Candidate → Nat → List (List Task)
  | [], _ => []
  | c::cs, m => if c.always then c.tasks :: blocks cs m else (c.summary.offers.toList.map fun o => .offer o.name m c.position) :: blocks cs (m+1)

theorem gathered : ∀ (cs : List Candidate) (acc : Pool Task × List (List Task)),
    cs.foldl gather acc = (acc.1 ++ ((members cs).map fun c => some c.tasks).toArray,(blocks cs acc.1.size).reverse ++ acc.2) := by
  intro cs
  induction cs with
  | nil => intro acc; simp [members,blocks]
  | cons c cs ih =>
    intro acc
    rw [List.foldl_cons,ih]
    by_cases a : c.always = true
    · simp [gather,a,members,blocks]
    · simp [gather,a,members,blocks]

theorem mem_firsts {n : String} : ∀ (ns seen : List String), n ∈ seen ∨ n ∈ ns → n ∈ seen ++ firsts seen ns := by
  intro ns
  induction ns with
  | nil => intro seen h; simpa [firsts] using h
  | cons a ns ih =>
    intro seen h
    unfold firsts
    split
    · rename_i old
      refine ih seen ?_
      rcases h with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl old
        · exact .inr h
    · have := ih (seen ++ [a]) (by simp only [List.mem_append,List.mem_singleton]; rcases h with h | h
                                   · exact .inl (.inl h)
                                   · rcases List.mem_cons.mp h with rfl | h
                                     · exact .inl (.inr rfl)
                                     · exact .inr h)
      simpa using this

variable {r : Resolved} {e z : List Candidate}

theorem numbered {x : String × Nat × Nat} (h : x ∈ offers z) : ∃ i, (setting r e z).number x.1 = some i := by
  have mem : x.1 ∈ names z := by
    have := mem_firsts ((offers z).map (·.1)) [] (.inr (List.mem_map_of_mem h))
    simpa [names] using this
  exact Option.isSome_iff_exists.mp (by change ((names z).idxOf? x.1).isSome = true; simpa using mem)

/-- Which names are registered after these offers. -/
def known (r : Resolved) (e z : List Candidate) (before : List (String × Nat × Nat)) (i : Nat) : Bool :=
  (before.any fun x => (setting r e z).number x.1 == some i) && ((setting r e z).w.definer i).isSome

/-- The member that loads a name is the first that offers it, unless a library has it. -/
theorem definer_is {n : String} {i : Nat} (num : (setting r e z).number n = some i) {x : String × Nat × Nat} (found : (offers z).find? (·.1 == n) = some x) :
    (setting r e z).w.definer i = if provided r n x.2.2 then none else some x.2.1 := by
  have at_ : (names z)[i]? = some n := idx_get num
  simp only [setting,at_,Option.bind_some,found]

/-- One archive member. -/
theorem member_same (sorted : (offers z).Pairwise fun a b => a.2.2 ≤ b.2.2) {m p : Nat} {reading : List Nat} {es : List Task} {fs : List MachoLoading.Task} :
    ∀ (os : List (Offer Claim)) (before after : List (String × Nat × Nat)), offers z = before ++ os.map (fun o => (o.name,m,p)) ++ after →
    Same (setting r e z) (known r e z (before ++ os.map fun o => (o.name,m,p))) reading es fs →
    Same (setting r e z) (known r e z before) reading (os.map (fun o => .offer o.name m p) ++ es)
      ((((os.filterMap fun o => (setting r e z).number o.name).filter fun i => decide ((setting r e z).w.definer i = some m)).map .register) ++ fs) := by
  intro os
  induction os with
  | nil => intro before after _ rest; simpa using rest
  | cons o os ih =>
    intro before after split rest
    let x : String × Nat × Nat := (o.name,m,p)
    have split' : offers z = (before ++ [x]) ++ os.map (fun o => (o.name,m,p)) ++ after := by rw [split]; simp [x]
    have next := ih (before ++ [x]) after split' (by simpa [x] using rest)
    have mem : x ∈ offers z := by rw [split']; simp
    obtain ⟨i,num⟩ := numbered (r := r) (e := e) mem
    have num : (setting r e z).number o.name = some i := num
    obtain ⟨y,found⟩ : ∃ y, (offers z).find? (·.1 == o.name) = some y :=
      Option.isSome_iff_exists.mp (by rw [List.find?_isSome]; exact ⟨x,mem,by simp [x]⟩)
    have definer := definer_is (r := r) (e := e) num found
    have name : y.1 = o.name := by simpa using List.find?_some found
    have more (j : Nat) : known r e z (before ++ [x]) j = (known r e z before j || (decide (j = i) && ((setting r e z).w.definer j).isSome)) := by
      have : ((setting r e z).number x.1 == some j) = decide (j = i) := by
        rw [show (setting r e z).number x.1 = some i from num]
        by_cases a : j = i
        · simp [a]
        · simp [a,Ne.symm a]
      unfold known
      rw [List.any_append,List.any_cons,List.any_nil,Bool.or_false,this,Bool.and_or_distrib_right]
    -- An offer of the name before this one, if `y` isn't this one.
    have old : o.name ∈ before.map (·.1) → y ∈ before := fun h => by
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
      obtain ⟨y',hy'⟩ := Option.isSome_iff_exists.mp (show (before.find? (·.1 == o.name)).isSome by rw [List.find?_isSome]; exact ⟨a,ha,by simpa using eq⟩)
      rw [split,List.append_assoc,List.find?_append,hy'] at found
      simp only [Option.some_or,Option.some.injEq] at found
      exact found ▸ List.mem_of_find?_eq_some hy'
    have first : o.name ∉ before.map (·.1) → y = x := fun h => by
      rw [split',List.append_assoc,List.append_assoc,List.find?_append,List.find?_eq_none.mpr (fun a ha eq => h (List.mem_map.mpr ⟨a,ha,by simpa using eq⟩))] at found
      simpa [x] using found.symm
    have le : y.2.2 ≤ p := by
      by_cases h : o.name ∈ before.map (·.1)
      · rw [split'] at sorted
        have := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp sorted).1).1).2.2 y (old h) x (by simp)
        exact this
      · rw [first h]; exact Nat.le_refl _
    rw [List.map_cons,List.cons_append,List.filterMap_cons_some (f := fun o : Offer Claim => (setting r e z).number o.name) num]
    by_cases lib : provided r o.name y.2.2 = true
    · have none_ : (setting r e z).w.definer i = none := by rw [definer,ite_eq_left lib]
      rw [List.filter_cons_of_neg (by simp [none_])]
      refine .given (provided_later lib le) ?_
      have : known r e z (before ++ [x]) = known r e z before := by
        funext j; rw [more j]
        by_cases a : j = i
        · subst a; simp [none_]
        · simp [a]
      rw [← this]; exact next
    · have some_ : (setting r e z).w.definer i = some y.2.1 := by rw [definer,ite_eq_right lib]
      by_cases h : o.name ∈ before.map (·.1)
      · have on : known r e z before i = true := by
          unfold known
          rw [some_,Option.isSome_some,Bool.and_true,List.any_eq_true]
          exact ⟨y,old h,by rw [name,num]; simp⟩
        have same : known r e z (before ++ [x]) = known r e z before := by
          funext j; rw [more j]
          by_cases a : j = i
          · subst a; simp [on]
          · simp [a]
        rw [same] at next
        by_cases mine : y.2.1 = m
        · rw [List.filter_cons_of_pos (by simp [some_,mine])]
          exact .twice num on (by simp [some_]) next
        · rw [List.filter_cons_of_neg (by simp [some_,mine])]
          exact .again num on (.inr (by simp [some_])) next
      · have is := first h
        have off : known r e z before i = false := by
          unfold known
          rw [Bool.and_eq_false_iff]; left
          rw [List.any_eq_false]
          intro a ha eq
          have eq : (setting r e z).number a.1 = some i := by simpa using eq
          exact h (List.mem_map.mpr ⟨a,ha,fine.apart eq num⟩)
        rw [is] at some_
        rw [List.filter_cons_of_pos (by simp [some_,x])]
        refine .register num off (by rw [some_,ite_eq_right (by rw [is] at lib; exact lib)]) ?_
        have : known r e z (before ++ [x]) = mark (known r e z before) i := by
          funext j; rw [more j]; unfold mark
          by_cases a : j = i
          · subst a; simp [some_]
          · simp [a]
        rw [← this]; exact next

theorem drop_next {α : Type} {l : List α} {k : Nat} {a : α} {rest : List α} (h : l.drop k = a::rest) : l[k]? = some a ∧ l.drop (k+1) = rest := by
  constructor
  · have := congrArg (·[0]?) h; simpa using this
  · rw [← List.drop_drop,h]; rfl

/-- The offers of the archive members from the number `m` on. -/
def offersFrom (cs : List Candidate) (m : Nat) : List (String × Nat × Nat) :=
  (cs.zipIdx m).flatMap fun (c,m) => c.summary.offers.toList.map fun o => (o.name,m,c.position)

/-- The whole command line. -/
theorem line_same (sorted : (offers z).Pairwise fun a b => a.2.2 ≤ b.2.2) : ∀ (cs : List Candidate) (m k : Nat) (before : List (String × Nat × Nat)),
    z.drop m = members cs → e.drop k = objects cs → offers z = before ++ offersFrom (members cs) m →
    Same (setting r e z) (known r e z before) [] (blocks cs m).flatten
      ((order cs m (z.length+k)).flatMap ((setting r e z).w.entry fun f => decide (z.length ≤ f))) := by
  intro cs
  induction cs with
  | nil => intro m k before _ _ _; exact .nil
  | cons c cs ih =>
    intro m k before hz he split
    by_cases a : c.always = true
    · have hz : z.drop m = members cs := by rw [hz]; simp [members,a]
      obtain ⟨at_,he'⟩ := drop_next (l := e) (a := c) (rest := objects cs) (by rw [he]; simp [objects,a])
      have split : offers z = before ++ offersFrom (members cs) m := by rw [split]; simp [members,a]
      have is : (setting r e z).file (z.length+k) = c := by
        change file e z _ = _
        rw [file_other,at_]; rfl
      have := (ih m (k+1) before hz he' split).file fine (z.length+k)
      rw [is] at this
      simp only [blocks,order,a,ite_true,List.flatten_cons,List.flatMap_cons,World.entry,Nat.le_add_right,decide_true]
      exact this
    · obtain ⟨at_,hz'⟩ := drop_next (l := z) (a := c) (rest := members cs) (by rw [hz]; simp [members,a])
      have he : e.drop k = objects cs := by rw [he]; simp [objects,a]
      have split : offers z = before ++ c.summary.offers.toList.map (fun o => (o.name,m,c.position)) ++ offersFrom (members cs) (m+1) := by
        rw [split]; simp [members,a,offersFrom,List.zipIdx_cons]
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      have := member_same (r := r) (e := e) sorted c.summary.offers.toList before _ split (ih (m+1) k _ hz' he split)
      have is : (setting r e z).w.defines m = c.summary.offers.toList.filterMap fun o => (setting r e z).number o.name := by
        change ((file e z m).summary.offers.toList.filterMap _) = _
        rw [file_member at_]; rfl
      have off : decide (z.length ≤ m) = false := by simpa using lt
      simp only [blocks,order,a,Bool.false_eq_true,ite_false,List.flatten_cons,List.flatMap_cons,World.entry,off,is]
      exact this

/-- Every file comes once. -/
theorem order_perm : ∀ (cs : List Candidate) (m k : Nat), (order cs m k).Perm (List.range' m (members cs).length ++ List.range' k (objects cs).length) := by
  intro cs
  induction cs with
  | nil => intro m k; exact .refl _
  | cons c cs ih =>
    intro m k
    by_cases a : c.always = true
    · simp only [order,a,ite_true,members,objects,List.filter_cons,Bool.not_true,Bool.false_eq_true,ite_false,List.length_cons,List.range'_succ]
      exact ((ih m (k+1)).cons k).trans List.perm_middle.symm
    · simp only [order,a,members,objects,List.filter_cons,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,List.length_cons,List.range'_succ]
      exact (ih (m+1) k).cons m

theorem order_once (cs : List Candidate) : (order cs 0 (members cs).length).Nodup ∧
    ∀ f ∈ order cs 0 (members cs).length, f < (members cs ++ objects cs).length := by
  have perm := order_perm cs 0 (members cs).length
  have all : List.range' 0 (members cs).length ++ List.range' (members cs).length (objects cs).length = List.range (members cs ++ objects cs).length := by
    rw [List.range_eq_range',List.length_append]
    have := List.range'_append_1 (s := 0) (m := (members cs).length) (n := (objects cs).length)
    simpa using this
  rw [all] at perm
  exact ⟨perm.nodup_iff.mpr List.nodup_range,fun f hf => List.mem_range.mp (perm.mem_iff.mp hf)⟩

/-- The files that the link reads, in the order of reading and in that of the command line. -/
structure Read (start r : Resolved) (all : List Candidate) (t : MachoLoading.State) : Prop where
  loaded : ∃ c : Choosing, r = c.resolved.reorder (c.order true) ∧ c.resolved.files.size = t.loaded.length ∧
    ∀ (k m : Nat), t.loaded[k]? = some m → ∃ f, (file (objects all) (members all) m).file = .ok f ∧ c.resolved.files[k]? = some f
  files : ∃ l : List Nat, l.Perm t.placed ∧ (l.Pairwise fun a b => (file (objects all) (members all) a).place ≤ (file (objects all) (members all) b).place) ∧
    r.files.toList.map some = l.map fun m => (file (objects all) (members all) m).file.toOption

/-- **The Lean linker reads the files that the walk on numbers reads**, on any command line, if members don't replace tentative names. -/
theorem run_is {start : Resolved} {pools : List (List Candidate)} {roots : List String} {rules : Rules} {all : List Candidate} (few : rules.overrides = false)
    (line : rules.byPlace = true) (is : pools.flatten.zipIdx.map (fun (c,place) => { c with place }) = all)
    (sorted : (offers (members all)).Pairwise fun a b => a.2.2 ≤ b.2.2) (new : start.table = {}) (none_ : start.files = #[]) (ok : Resolved.run start pools roots rules = .ok r) :
    ∃ t left, (setting start (objects all) (members all)).w.walk.go {} ((setting start (objects all) (members all)).w.pool (members all).length)
        ((roots.filterMap (setting start (objects all) (members all)).number).map .refer ++ (order all 0 (members all).length).flatMap
          ((setting start (objects all) (members all)).w.entry fun f => decide ((members all).length ≤ f))) [] = .ok (t,left) ∧ Read start r all t := by
  unfold Resolved.run at ok
  simp only [is] at ok
  rw [show all.foldl (init := ((#[],[]) : Pool Task × List (List Task))) (fun (pool,work) c =>
      if c.always then (pool,c.tasks :: work)
      else (pool.push (some c.tasks),(c.summary.offers.toList.map fun o => .offer o.name pool.size c.position) :: work)) = all.foldl gather (#[],[]) from rfl,
    gathered] at ok
  simp only [List.append_nil,List.reverse_reverse] at ok
  obtain ⟨⟨c,rest⟩,go,ok⟩ := bind_ok.mp ok
  have finish : c.finish rules rest = .ok c := by unfold Choosing.finish; simp only [few]; rfl
  simp only [finish] at ok
  cases ok
  let e := objects all
  let z := members all
  have pool_is : (#[] ++ ((members all).map fun c => some c.tasks).toArray : Pool Task) = (z.map fun c => some c.tasks).toArray := by simp [z]
  rw [pool_is] at go
  have front : Same (setting start e z) (fun _ => false) []
      ((roots.map fun name => .need ⟨name,0,true,true⟩) ++ (blocks all 0).flatten)
      ((roots.filterMap (setting start e z).number).map .refer ++ (order all 0 z.length).flatMap ((setting start e z).w.entry fun f => decide (z.length ≤ f))) := by
    have := (line_same (r := start) (e := e) (z := z) sorted all 0 0 [] rfl rfl (by simp [offers,offersFrom,z])).needs (roots.map fun name => ⟨name,0,true,true⟩)
    rw [List.map_map,List.filterMap_map] at this
    have none_ : known start e z [] = fun _ => false := by funext i; simp [known]
    rw [none_] at this
    exact this
  obtain ⟨ss,ds,reading,t,left,run,like⟩ := go_is fine (start_like new none_) front go
  refine ⟨t,left,run,⟨c,by rw [line],like.size,like.files⟩,?_⟩
  -- The files of the image are those that ended, by their place on the command line.
  let by_ := fun f g : Nat => decide (c.places.getD f 0 ≤ c.places.getD g 0)
  let ks := c.done.toList.mergeSort by_
  have perm : ks.Perm c.done.toList := List.mergeSort_perm _ _
  have there : ∀ k ∈ ks, ∃ m, t.loaded[k]? = some m := fun k hk => by
    have : t.loaded[k]? ∈ t.placed.map some := like.done ▸ List.mem_map_of_mem (perm.mem_iff.mp hk)
    obtain ⟨m,_,eq⟩ := List.mem_map.mp this
    exact ⟨m,eq.symm⟩
  have place (k m : Nat) (h : t.loaded[k]? = some m) : c.places.getD k 0 = (file e z m).place := by
    have : c.places.toList[k]? = some (file e z m).place := by rw [like.places,List.getElem?_map,h]; rfl
    rw [Array.getD_eq_getD_getElem?,← Array.getElem?_toList,this]; rfl
  have ordered : ks.Pairwise fun a b => by_ a b = true :=
    List.pairwise_mergeSort (by intro a b c x y; simp only [by_,decide_eq_true_eq] at *; omega) (by intro a b; simp only [by_,Bool.or_eq_true,decide_eq_true_eq]; omega) _
  refine ⟨ks.filterMap (fun k => t.loaded[k]?),?_,?_,?_⟩
  · refine (perm.filterMap _).trans (.of_eq ?_)
    have := congrArg (List.filterMap id) like.done
    simpa [List.filterMap_map,Function.comp_def] using this
  · refine List.Pairwise.filterMap _ (fun a b le x hx y hy => ?_) ordered
    simp only [by_,decide_eq_true_eq] at le
    rw [place a x hx,place b y hy] at le
    exact le
  · simp only [Resolved.reorder,Choosing.order,line,ite_true,Array.toList_filterMap]
    change (ks.filterMap fun k => c.resolved.files[k]?).map some = _
    clear_value ks
    clear perm ordered
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      obtain ⟨m,at_⟩ := there k (by simp)
      obtain ⟨f,is,at_f⟩ := like.files k m at_
      rw [List.filterMap_cons_some at_f,List.filterMap_cons_some at_,List.map_cons,List.map_cons,ih fun k hk => there k (by simp [hk])]
      rw [show (file (objects all) (members all) m).file = .ok f from is]; rfl

#print axioms run_is
end MachoLoadMixed
