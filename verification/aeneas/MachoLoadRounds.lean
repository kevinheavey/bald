import MachoLoadLast

/-! Bald searches archives in rounds. After each round, the objects that were read can ask for more archives. The next round begins with all files that were read, the archive members that are
left, and those of the new archives. `loop_is` proves that this gives the same files, in the same orders, as one run with all archives, which is what the Lean linker does after each round. -/
open CoreLink MachoLink
open MachoLoadRun MachoLoadLeft MachoLoadLater MachoLoadTails
open MachoLoadMixed (members objects order)
open MachoLoading (World State Task)
open MachoNameTable (firsts)
open MachoLoadTwins (Same)
namespace MachoLoadRounds

theorem same_files {e z e' z' : List Candidate} {M : Nat → Nat → Prop} (same : ∀ {m k}, M m k → file e z m = file e' z' k) {ms ks : List Nat} (h : List.Forall₂ M ms ks) :
    ms.map (file e z) = ks.map (file e' z') := by
  induction h with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons,List.map_cons,same one,ih]

/-- Both runs of the first round load the same members. -/
theorem same_members {e z1 z2 : List Candidate} {ms ks : List Nat} (h : List.Forall₂ (First e z1 z2) ms ks) (m : Nat) (lt : m < z1.length) : m ∈ ms ↔ m ∈ ks := by
  induction h with
  | nil => rfl
  | cons one _ ih =>
    rw [List.mem_cons,List.mem_cons,ih]
    refine or_congr_left ?_
    rcases one with ⟨rfl,_⟩ | ⟨q,_,rfl,rfl⟩
    · rfl
    · rw [List.length_append]; omega

/-- What is left keeps its order. -/
theorem rest_part (z : List Candidate) (gone : Nat → Bool) : (rest z gone).Sublist z := by
  have : ((kept z gone).map (·.1)).Sublist (z.zipIdx.map (·.1)) := List.filter_sublist.map _
  rwa [List.zipIdx_map_fst] at this


/-- What is left after two rounds. -/
theorem rest_again {α : Type} {f : Nat → Bool} {g : α × Nat → Bool} : ∀ (K : List (α × Nat)) (k : Nat), (∀ (i : Nat) x, K[i]? = some x → f (k+i) = g x) →
    ((((K.map (·.1)).zipIdx k).filter fun x => f x.2).map (·.1)) = (K.filter g).map (·.1)
  | [], _, _ => rfl
  | x :: K, k, h => by
    have one := h 0 x rfl
    have more := rest_again (f := f) (g := g) K (k+1) fun i y hy => by have := h (i+1) y (by simpa using hy); rwa [Nat.add_assoc,Nat.add_comm 1 i]
    rw [Nat.add_zero] at one
    rw [List.map_cons,List.zipIdx_cons,List.filter_cons,List.filter_cons,← one]
    cases f k <;> simp [more]

/-! ## A round -/

/-- The work for a command line. `mixed` says that an object follows an archive. -/
def tasks (mixed : Bool) (r : Resolved) (roots : List String) (all : List Candidate) : List MachoLoading.Task :=
  let g := setting r (objects all) (members all)
  (roots.filterMap g.number).map .refer ++ if mixed then (order all 0 (members all).length).flatMap (g.w.entry fun f => decide ((members all).length ≤ f))
    else (others (objects all) (members all)).flatMap g.w.work ++ (List.range (names (members all)).length).map .register

/-- Files that were read, in the order of reading, and in that in which reading them ended. The latter is that of the image, if no object follows an archive. -/
structure Loaded where
  read : List Candidate
  placed : List Candidate
  /-- The archive members that were not loaded. -/
  left : List Candidate

/-- One run with these files. -/
def Reads (mixed : Bool) (r : Resolved) (roots : List String) (all : List Candidate) (x : Loaded) : Prop :=
  ∃ (t : State) (pool : Pool MachoLoading.Task), (setting r (objects all) (members all)).w.walk.go {} ((setting r (objects all) (members all)).w.pool (members all).length) (tasks mixed r roots all) [] = .ok (t,pool) ∧
    x = ⟨t.loaded.map (file (objects all) (members all)),t.placed.map (file (objects all) (members all)),rest (members all) (Gone t)⟩

/-- A file that was read is read again, whether or not it comes from an archive. -/
def eager (c : Candidate) : Candidate := { c with always := true }

variable {mixed : Bool} {roots : List String} {r r1 r2 : Resolved} {cs1 cs2 : List Candidate}

/-- The names that are registered before the new archives come. -/
def registered (mixed : Bool) (w : World) (count known : Nat) : List Nat := if mixed then offered w count else List.range known

theorem registered_low {e z z1 : List Candidate} (part : ∃ z2, z = z1 ++ z2) : ∀ i ∈ registered mixed (setting r e z).w z1.length (names z1).length, i < (names z1).length := by
  unfold registered
  cases mixed with
  | false => exact fun i => List.mem_range.mp
  | true => exact offered_low part

theorem registered_most {e z z1 : List Candidate} (part : ∃ z2, z = z1 ++ z2) :
    ∀ i < (names z1).length, i ∈ registered mixed (setting r e z).w z1.length (names z1).length ∨ (setting r e z).w.definer i = none := by
  obtain ⟨z2,rfl⟩ := part
  unfold registered
  cases mixed with
  | false => exact fun i h => .inl (List.mem_range.mpr h)
  | true => exact offered_most

/-- The first round leaves this of a run with all archives. -/
theorem first_leaves {e z1 z2 : List Candidate} {s : State} {left : Pool MachoLoading.Task} (h1 : members cs1 = z1) (ho : objects cs1 = e)
    (run : (setting r e (z1 ++ z2)).w.walk.go {} ((setting r e (z1 ++ z2)).w.pool (z1 ++ z2).length) ((roots.filterMap (setting r e (z1 ++ z2)).number).map .refer ++
      if mixed then (order cs1 0 (z1 ++ z2).length).flatMap ((setting r e (z1 ++ z2)).w.entry fun f => decide ((z1 ++ z2).length ≤ f))
      else (others e (z1 ++ z2)).flatMap (setting r e (z1 ++ z2)).w.work ++ (List.range (names z1).length).map .register) [] = .ok (s,left)) :
    MachoLoadTraced.Left (setting r e (z1 ++ z2)).w (z1 ++ z2).length (others e (z1 ++ z2)) (roots.filterMap (setting r e (z1 ++ z2)).number)
      (registered mixed (setting r e (z1 ++ z2)).w z1.length (names z1).length) s left := by
  unfold registered
  have others_le {m : Nat} (h : m ∈ others e (z1 ++ z2)) : (z1 ++ z2).length ≤ m := (List.mem_range'_1.mp h).1
  cases mixed with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run ⊢
    exact MachoLoadTraced.round_leaves (fun _ => others_le) (fun i => by simp [World.work]) (fun m => by simp [World.work]) (fun m => by simp [World.work]) (fun i => by simp [World.work]) run
  | true =>
    simp only [ite_true] at run ⊢
    let a := setting r e (z1 ++ z2)
    have perm := MachoLoadMixed.order_perm cs1 0 (z1 ++ z2).length
    rw [h1,ho] at perm
    have in_order (m : Nat) : m ∈ order cs1 0 (z1 ++ z2).length ↔ m < z1.length ∨ m ∈ others e (z1 ++ z2) := by
      rw [perm.mem_iff,List.mem_append,List.mem_range'_1]
      unfold others
      exact or_congr_left ⟨fun h => by have := h.2; omega,fun h => ⟨Nat.zero_le _,by omega⟩⟩
    have high (m : Nat) : (m ∈ order cs1 0 (z1 ++ z2).length ∧ (z1 ++ z2).length ≤ m) ↔ m ∈ others e (z1 ++ z2) := by
      rw [in_order]
      refine ⟨fun ⟨h,le⟩ => h.resolve_left fun h => ?_,fun h => ⟨.inr h,others_le h⟩⟩
      rw [List.length_append] at le; omega
    obtain ⟨en1,en2,en3,en4⟩ := entries (w := a.w) (len := (z1 ++ z2).length) (ord := order cs1 0 (z1 ++ z2).length)
    refine MachoLoadTraced.round_leaves (fun _ => others_le) (fun i => ?_) (fun m => ?_) (fun m => ?_) (fun i => ?_) run
    · rw [List.mem_append,en1 i]
      refine or_congr (by simp) (exists_congr fun m => ?_)
      rw [← and_assoc,high m]
    · rw [List.mem_append,en2 m,high m]; simp
    · rw [List.mem_append,en3 m,high m]; simp
    · rw [List.mem_append,en4 i,offered_iff]
      constructor
      · rintro (h | ⟨m,h,lt,k⟩)
        · simp at h
        · exact ⟨m,((in_order m).mp h).resolve_right fun h => by have := others_le h; omega,k⟩
      · rintro ⟨m,lt,k⟩; exact .inr ⟨m,(in_order m).mpr (.inl lt),by rw [List.length_append]; omega,k⟩

/-- The work for the files that are there, the members that are left, and those of new archives. -/
theorem later_tasks {e' z z' : List Candidate} (he : ∀ c ∈ e', c.always = true) (hz : ∀ c ∈ z ++ z', c.always = false) :
    members (e' ++ (z ++ z')) = z ++ z' ∧ objects (e' ++ (z ++ z')) = e' ∧ let b := setting r e' (z ++ z')
    tasks mixed r roots (e' ++ (z ++ z')) = (roots.filterMap b.number).map .refer ++ ((others e' (z ++ z')).flatMap b.w.work ++
      ((registered mixed b.w z.length (names z).length).map .register ++
        if mixed then (List.range' z.length z'.length).flatMap (b.w.entry fun f => decide ((z ++ z').length ≤ f))
        else (List.range' (names z).length (firsts (names z) (z'.flatMap named)).length).map .register)) := by
  obtain ⟨m3,o3,ord3⟩ := only_objects he
  obtain ⟨m4,o4,ord4⟩ := only_members hz
  have mem3 : members (e' ++ (z ++ z')) = z ++ z' := by rw [members_append,m3,m4,List.nil_append]
  have obj3 : objects (e' ++ (z ++ z')) = e' := by rw [objects_append,o3,o4,List.append_nil]
  refine ⟨mem3,obj3,?_⟩
  unfold tasks registered
  simp only [mem3,obj3]
  congr 1
  cases mixed with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    congr 1
    rw [names_from,List.length_append,List.range_eq_range',← List.range'_append_1,Nat.zero_add,List.map_append,List.range_eq_range']
  | true =>
    simp only [ite_true]
    rw [order_append,ord3,m3,ord4,List.flatMap_append]
    congr 1
    · refine List.flatMap_congr fun m hm => ?_
      unfold World.entry; rw [ite_eq_left (by simpa using (List.mem_range'_1.mp hm).1)]
    · rw [show List.range' (0+([] : List Candidate).length) (z ++ z').length = List.range' 0 (z.length + z'.length) by rw [List.length_append]; rfl,← List.range'_append_1,List.flatMap_append,Nat.zero_add]
      congr 1
      rw [← List.range_eq_range']
      unfold offered
      rw [List.map_flatMap]
      refine List.flatMap_congr fun m hm => ?_
      have := List.mem_range.mp hm
      unfold World.entry; rw [ite_eq_right (by simp; omega)]

/-- **One more round.** `cs1` are the files of the earlier rounds, and `cs2` what new archives have. `r2` knows more libraries than `r1`, but none of them comes before a member of `cs1`. If one run with
all these files succeeds, so does a run without the new ones, and one that begins with the files that it read and goes on with the rest. That adds the same files, in the same orders. -/
theorem step_is (few : ∀ c ∈ cs2, c.always = false) (agree : ∀ x ∈ offers (members cs1), provided r2 x.1 x.2.2 = provided r1 x.1 x.2.2) {y : Loaded} (whole : Reads mixed r2 roots (cs1 ++ cs2) y) :
    ∃ x new newP, Reads mixed r1 roots cs1 x ∧ y.read = x.read ++ new ∧ y.placed = x.placed ++ newP ∧
      Reads mixed r2 roots (x.read.map eager ++ (x.left ++ cs2)) ⟨x.read.map eager ++ new,x.read.map eager ++ newP,y.left⟩ := by
  obtain ⟨t,pool,run,rfl⟩ := whole
  let e := objects cs1
  let z1 := members cs1
  obtain ⟨m2,o2,ord2⟩ := only_members few
  have mem2 : members (cs1 ++ cs2) = z1 ++ cs2 := by rw [members_append,m2]
  have obj2 : objects (cs1 ++ cs2) = e := by rw [objects_append,o2,List.append_nil]
  unfold tasks at run
  simp only [mem2,obj2] at run ⊢
  let a := setting r2 e (z1 ++ cs2)
  -- One run with all archives begins with the first round.
  let front := (roots.filterMap a.number).map MachoLoading.Task.refer ++ if mixed then (order cs1 0 (z1 ++ cs2).length).flatMap (a.w.entry fun f => decide ((z1 ++ cs2).length ≤ f))
      else (others e (z1 ++ cs2)).flatMap a.w.work ++ (List.range (names z1).length).map .register
  let back := if mixed then (List.range' z1.length cs2.length).flatMap (a.w.entry fun f => decide ((z1 ++ cs2).length ≤ f))
      else (List.range' (names z1).length (firsts (names z1) (cs2.flatMap named)).length).map MachoLoading.Task.register
  have run : a.w.walk.go {} (a.w.pool (z1 ++ cs2).length) (front ++ back) [] = .ok (t,pool) := by
    rw [← run]
    congr 1
    unfold front back
    cases mixed with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      rw [names_from,List.length_append,List.range_eq_range',List.range_eq_range',← List.range'_append_1 (m := (names z1).length),Nat.zero_add]
      simp only [List.map_append,List.append_assoc]
      rfl
    | true =>
      simp only [ite_true]
      rw [order_append,ord2,List.flatMap_append,← List.append_assoc,Nat.zero_add]
  rw [MachoLoading.go_append rfl] at run
  obtain ⟨⟨s,left⟩,run2,more⟩ := bind_ok.mp run
  have same : Same (Alike r2 r1 e e (z1 ++ cs2) z1) (First e z1 cs2) (fun _ => False) front (tasks mixed r1 roots cs1) := by
    unfold front tasks
    cases mixed with
    | false => exact plain_same roots
    | true =>
      exact (refers_same known_first roots).append (order_same (r := r2) (r' := r1) (e := e) (z1 := z1) (z2 := cs2) agree cs1 0 0 (by simp [z1]) (by simp [e]))
  obtain ⟨t1,pool1,run1,placed,loaded⟩ := first_round agree same run2
  have first := first_leaves (r := r2) (e := e) (z1 := z1) (z2 := cs2) (mixed := mixed) (roots := roots) rfl rfl run2
  have low := registered_low (mixed := mixed) (r := r2) (e := e) (z1 := z1) ⟨cs2,rfl⟩
  have most := registered_most (mixed := mixed) (r := r2) (e := e) (z1 := z1) ⟨cs2,rfl⟩
  have few_ : ∀ m < (z1 ++ cs2).length, Gone s m = true → m < z1.length := fun m lt h => loaded_low first low m lt (by simpa using h)
  have whole := kept_append few_
  -- What is left is the same, with and without the new archives.
  have gone_same : ∀ m < z1.length, Gone t1 m = Gone s m := fun m lt => decide_eq_decide.mpr (same_members placed m lt).symm
  have left_same : rest z1 (Gone t1) = rest z1 (Gone s) := by
    unfold rest kept
    congr 1
    refine List.filter_congr fun x hx => ?_
    rw [gone_same _ (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hx)).1]
  let e' := (t1.loaded.map (file e z1)).map eager
  have stand : Stand e (z1 ++ cs2) s.placed e' := fun x => by
    have : (∃ c ∈ e', c.summary = x) ↔ ∃ c ∈ s.loaded.map (file e (z1 ++ cs2)), c.summary = x := by
      rw [same_files first_file loaded]; simp [e',eager]; rfl
    rw [this]
    simp [first.read]
  have hz : ∀ c ∈ z1 ++ cs2, c.always = false := fun c hc => (List.mem_append.mp hc).elim (fun h => by simpa using (List.mem_filter.mp h).2) (few c)
  have part := rest_part (z1 ++ cs2) (Gone s)
  have namesB : names (rest (z1 ++ cs2) (Gone s)) = names (rest z1 (Gone s)) ++ firsts (names (rest z1 (Gone s))) (cs2.flatMap named) := by rw [whole]; exact names_from cs2
  let b := setting r2 e' (rest (z1 ++ cs2) (Gone s))
  let fs := if mixed then (List.range' (rest z1 (Gone s)).length cs2.length).flatMap (b.w.entry fun f => decide ((rest (z1 ++ cs2) (Gone s)).length ≤ f))
    else (List.range' (names (rest z1 (Gone s))).length (firsts (names (rest z1 (Gone s))) (cs2.flatMap named)).length).map MachoLoading.Task.register
  have tails : Same (Alike r2 r2 e e' (z1 ++ cs2) (rest (z1 ++ cs2) (Gone s))) (Later (z1 ++ cs2) (Gone s)) (fun i => s.defined i = true) back fs := by
    unfold back fs
    cases mixed with
    | false =>
      exact tails_same (cs2.flatMap named) (names z1) (names (rest z1 (Gone s))) (names_from cs2) namesB
        (fun n h => mem_names.mpr (rest_known n (mem_names.mp h))) (fun n in1 out i x => old_defined first in1 out x)
    | true => exact line_tail (e' := e') first few_ cs2.length 0 (Nat.zero_add _)
  have jlow := registered_low (mixed := mixed) (r := r2) (e := e') (z1 := rest z1 (Gone s)) ⟨cs2,whole⟩
  have jmost := registered_most (mixed := mixed) (r := r2) (e := e') (z1 := rest z1 (Gone s)) ⟨cs2,whole⟩
  obtain ⟨t3,pool3,run3,⟨newP,newP',p,p',allP⟩,new,new',l,l',all⟩ := later_core low most first stand tails more jlow jmost
  have hz3 : ∀ c ∈ rest z1 (Gone s) ++ cs2, c.always = false := fun c hc => hz c (part.subset (by rw [whole]; exact hc))
  obtain ⟨mem3,obj3,work3⟩ := later_tasks (mixed := mixed) (r := r2) (roots := roots) (e' := e') (z := rest z1 (Gone s)) (z' := cs2) (by simp [e',eager]) hz3
  have old := congrArg id (others_are (e := e') (z := rest (z1 ++ cs2) (Gone s)))
  refine ⟨_,new.map (file e (z1 ++ cs2)),newP.map (file e (z1 ++ cs2)),⟨t1,pool1,run1,rfl⟩,?_,?_,t3,pool3,?_,?_⟩
  · rw [l,List.map_append,same_files first_file loaded]
  · rw [p,List.map_append,same_files first_file placed]
  · rw [show rest (members cs1) (Gone t1) = rest z1 (Gone s) from left_same,mem3,obj3,work3,← whole]
    exact run3
  · rw [show rest (members cs1) (Gone t1) = rest z1 (Gone s) from left_same,mem3,obj3,← whole,l',p',List.map_append,List.map_append]
    rw [Loaded.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · rw [same_files (fun h => (later_file h).1) all]; exact congrArg (· ++ _) old.symm
    · rw [same_files (fun h => (later_file h).1) allP]; exact congrArg (· ++ _) old.symm
    · symm
      refine (rest_again (f := fun k => !Gone t3 k) (g := fun x => !Gone t x.2) (kept (z1 ++ cs2) (Gone s)) 0 fun k x hx => ?_).trans ?_
      · obtain ⟨c,m⟩ := x
        have is : Later (z1 ++ cs2) (Gone s) m k := ⟨c,hx⟩
        have here : m ∉ s.placed := by simpa using (kept_at hx).2
        have there : k ∉ others e' (rest (z1 ++ cs2) (Gone s)) := fun h => by
          have := (later_file (e := e) (e' := e') is).2.2; have := (List.mem_range'_1.mp h).1; omega
        refine congrArg (!·) (decide_eq_decide.mpr ?_)
        rw [p,p',Nat.zero_add,List.mem_append,List.mem_append,or_iff_right here,or_iff_right there]
        clear p p'
        induction allP with
        | nil => simp
        | cons one _ ih => rw [List.mem_cons,List.mem_cons,ih]; exact or_congr_left (later_apart is one).symm
      · unfold rest kept
        rw [List.filter_filter]
        congr 1
        refine List.filter_congr fun x _ => ?_
        simp only [Gone,p,List.mem_append,Bool.decide_or,Bool.not_or]
        cases decide (x.2 ∈ s.placed) <;> simp

/-! ## All rounds -/

/-- Bald's loop. Each round begins with the files that are there and the members that are left, and with those of new archives, for which it knows more libraries. New files are placed after the others. -/
inductive Loop (mixed : Bool) (roots : List String) : Loaded → List (Resolved × List Candidate) → Loaded → Prop
  | done {x} : Loop mixed roots x [] x
  | next {x y r cs more new newP left} (round : Reads mixed r roots (x.read.map eager ++ (x.left ++ cs)) ⟨x.read.map eager ++ new,x.read.map eager ++ newP,left⟩)
      (rest : Loop mixed roots ⟨x.read ++ new,x.placed ++ newP,left⟩ more y) : Loop mixed roots x ((r,cs)::more) y

/-- Libraries that come later are no nearer than those archives that are there. -/
def Agree : Resolved → List Candidate → List (Resolved × List Candidate) → Prop
  | _, _, [] => True
  | r, cs, (r',cs')::more => (∀ x ∈ offers (members cs), provided r' x.1 x.2.2 = provided r x.1 x.2.2) ∧ (∀ c ∈ cs', c.always = false) ∧ Agree r' (cs ++ cs') more

/-- What the last round knows. -/
def last (r : Resolved) : List (Resolved × List Candidate) → Resolved
  | [] => r
  | (r',_)::more => last r' more

theorem reads_only {all : List Candidate} {x y : Loaded} (h : Reads mixed r roots all x) (h' : Reads mixed r roots all y) : x = y := by
  obtain ⟨t,p,a,rfl⟩ := h
  obtain ⟨t',p',b,rfl⟩ := h'
  cases a.symm.trans b
  rfl

theorem loop_only {x : Loaded} {more : List (Resolved × List Candidate)} : ∀ {y z : Loaded}, Loop mixed roots x more y → Loop mixed roots x more z → y = z := by
  intro y z h
  induction h generalizing z with
  | done => intro h'; cases h'; rfl
  | next round _ ih =>
    intro h'
    cases h' with
    | next round' rest' =>
      have := reads_only round round'
      simp only [Loaded.mk.injEq,List.append_cancel_left_eq] at this
      obtain ⟨rfl,rfl,rfl⟩ := this
      exact ih rest'

/-- **Loading in rounds is loading at once.** `cs` are the files of the command line, and `more` has what each later round adds. If one run with all these files reads `y`, then so does the loop: the same
files in the same orders, and it leaves the same members. -/
theorem loop_is : ∀ {more : List (Resolved × List Candidate)} {r : Resolved} {cs : List Candidate} {y : Loaded}, Agree r cs more → Reads mixed (last r more) roots (cs ++ more.flatMap (·.2)) y →
    ∃ x, Reads mixed r roots cs x ∧ Loop mixed roots x more y ∧ ∀ z, Loop mixed roots x more z → z = y
  | [], r, cs, y, _, h => ⟨y,by simpa [last] using h,.done,fun z h => by cases h; rfl⟩
  | (r',cs')::more, r, cs, y, ⟨same,few,later⟩, h => by
    obtain ⟨x',one,loop,_⟩ := loop_is (y := y) later (by simpa [last,List.append_assoc] using h)
    obtain ⟨x,new,newP,first,a,b,round⟩ := step_is few same one
    have loop : Loop mixed roots ⟨x.read ++ new,x.placed ++ newP,x'.left⟩ more y := by rw [← a,← b]; exact loop
    exact ⟨x,first,.next round loop,fun z h => loop_only h (.next round loop)⟩

/-- Every file that a run reads is one of the command. -/
theorem tasks_fine {cs : List Candidate} (m : Nat) (h : .start m ∈ tasks mixed r roots cs ∨ .finish m ∈ tasks mixed r roots cs) : m < (members cs).length + (objects cs).length := by
  unfold tasks at h
  cases mixed with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    have : m ∈ others (objects cs) (members cs) := by simpa [World.work] using h
    exact (List.mem_range'_1.mp this).2
  | true =>
    simp only [ite_true] at h
    obtain ⟨_,starts,ends,_⟩ := entries (w := (setting r (objects cs) (members cs)).w) (len := (members cs).length) (ord := order cs 0 (members cs).length)
    have : m ∈ order cs 0 (members cs).length := by
      rcases h with h | h
      · exact ((starts m).mp (by simpa using h)).1
      · exact ((ends m).mp (by simpa using h)).1
    simpa using (MachoLoadMixed.order_once cs).2 m this

/-- A file that is read after all others and has the last place is the last in the image. -/
theorem order_last {c : Choosing} {t : State} {g : Nat → Candidate} {byPlace : Bool} (kept : MachoLoadRun.Kept c t g) {ls ps : List Nat} {m : Nat} (loaded : t.loaded = ls ++ [m]) (placed : t.placed = ps ++ [m])
    (new : m ∉ ls ∧ m ∉ ps) (after : ∀ k ∈ ls, (g k).place < (g m).place) : (c.order byPlace).toList.getLast? = some ls.length := by
  have done := kept.done
  rw [placed,List.map_append] at done
  obtain ⟨ds,l,split,front,back⟩ := List.map_eq_append_iff.mp done
  obtain ⟨n,rfl,at_⟩ := List.map_eq_singleton_iff.mp back
  have at_ : t.loaded[n]? = some m := at_
  have is : n = ls.length := by
    rw [loaded] at at_
    by_contra no
    by_cases lt : n < ls.length
    · rw [List.getElem?_append_left lt] at at_; exact new.1 (List.mem_of_getElem? at_)
    · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_
  subst is
  have single : ls.length ∉ ds := fun h => by
    have := List.mem_map_of_mem (f := fun k : Nat => t.loaded[k]?) h
    rw [front] at this
    obtain ⟨k,hk,e⟩ := List.mem_map.mp this
    rw [at_] at e; cases e; exact new.2 hk
  unfold Choosing.order
  cases byPlace with
  | false => simp only [Bool.false_eq_true,ite_false]; rw [split]; simp
  | true =>
    simp only [ite_true]
    let by_ := fun f g : Nat => decide (c.places.getD f 0 ≤ c.places.getD g 0)
    have perm : (c.done.toList.mergeSort by_).Perm (ds ++ [ls.length]) := split ▸ List.mergeSort_perm _ _
    have ordered : (c.done.toList.mergeSort by_).Pairwise fun a b => by_ a b = true :=
      List.pairwise_mergeSort (by intro a b c x y; simp only [by_,decide_eq_true_eq] at *; omega) (by intro a b; simp only [by_,Bool.or_eq_true,decide_eq_true_eq]; omega) _
    change (c.done.toList.mergeSort by_).toArray.toList.getLast? = _
    generalize c.done.toList.mergeSort by_ = l at perm ordered
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (perm.mem_iff.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
    cases b with
    | nil => simp
    | cons k b =>
      exfalso
      have place (k m : Nat) (h : t.loaded[k]? = some m) : c.places.getD k 0 = (g m).place := by
        have : c.places.toList[k]? = some (g m).place := by rw [kept.places,List.getElem?_map,h]; rfl
        rw [Array.getD_eq_getD_getElem?,← Array.getElem?_toList,this]; rfl
      have le := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 k List.mem_cons_self
      simp only [by_,decide_eq_true_eq] at le
      have once : (a ++ k :: b).Perm ds := by
        have : (ls.length :: (a ++ k :: b)).Perm (ls.length :: ds) := (List.perm_middle.symm.trans perm).trans List.perm_append_comm
        exact this.cons_inv
      have hk : k ∈ ds := once.mem_iff.mp (by simp)
      have : t.loaded[k]? ∈ ps.map some := front ▸ List.mem_map_of_mem (f := fun k : Nat => t.loaded[k]?) hk
      obtain ⟨m',_,e⟩ := List.mem_map.mp this
      have there : t.loaded[k]? = some m' := e.symm
      have lt : k < ls.length := by
        have := (List.getElem?_eq_some_iff.mp there).1
        rw [loaded,List.length_append,List.length_singleton] at this
        have : k ≠ ls.length := fun h => single (h ▸ hk)
        omega
      rw [place _ _ at_,place _ _ there] at le
      have := after m' (by rw [loaded,List.getElem?_append_left lt] at there; exact List.mem_of_getElem? there)
      omega

/-- The place of a file is that on the command line. -/
theorem line_places {l all : List Candidate} (split : l.zipIdx.map (fun (c,place) => { c with place }) = all) {i : Nat} {c : Candidate} (at_ : all[i]? = some c) : c.place = i := by
  rw [← split,List.getElem?_map,List.getElem?_zipIdx] at at_
  cases x : l[i]? with
  | none => simp [x] at at_
  | some d => simp [x] at at_; rw [← at_]

/-- **What the Lean linker reads is such a run**: its files, in the order of reading and in that of the image. The first decides between weak definitions. The linker can have files of its own after all others
(`last`), if they ask for no archive member. -/
theorem run_reads {start r : Resolved} {pools : List (List Candidate)} {rules : Rules} {cs final : List Candidate} (idle : start.Idle pools roots rules)
    (split : pools.flatten.zipIdx.map (fun (c,place) => { c with place }) = cs ++ final) (own : ∀ c ∈ final, c.always = true)
    (quiet : ∀ c ∈ final, ∀ d ∈ c.summary.demands.toList, d.pulls = true → d.name ∉ names (members cs))
    (line : rules.byPlace = false → cs = objects cs ++ members cs) (sorted : (offers (members cs)).Pairwise fun a b => a.2.2 ≤ b.2.2) (new : start.table = {}) (none_ : start.files = #[])
    (ok : Resolved.run start pools roots rules = .ok r) : ∃ x, Reads rules.byPlace start roots cs x ∧
      (∀ c pool, start.walked pools roots rules.lax = .ok (c,pool) → c.resolved.files.toList.map some = (x.read ++ final).map (·.file.toOption) ∧
        ∀ f, final = [f] → (c.order rules.byPlace).toList.getLast? = some x.read.length) ∧
      if rules.byPlace then ∃ l : List Candidate, l.Perm (x.placed ++ final) ∧ (l.Pairwise fun a b => a.place ≤ b.place) ∧ r.files.toList.map some = l.map (·.file.toOption)
      else r.files.toList.map some = (x.placed ++ final).map (·.file.toOption) := by
  have ok := idle.plain ok
  have few : { rules with overrides := false }.overrides = false := rfl
  let e := objects cs
  let z := members cs
  obtain ⟨no,own_,ord⟩ := only_objects own
  have both {ms ls : List Nat} (h : ms = ls ++ List.range' (z.length+e.length) final.length) (fine : ∀ m ∈ ls, m < z.length+e.length) :
      ms.map (file (e ++ final) z) = ls.map (file e z) ++ final := by
    rw [h,List.map_append,MachoLoadLast.last_files,List.map_congr_left fun m hm => MachoLoadLast.file_before (fine m hm)]
  -- The work for the last files comes after all other work.
  have done {t : State} {pool : Pool MachoLoading.Task} {es : List MachoLoading.Task} (is : es = tasks rules.byPlace start roots cs) (run : (setting start (e ++ final) z).w.walk.go {} ((setting start (e ++ final) z).w.pool z.length)
      (es ++ (List.range' (z.length+e.length) final.length).flatMap (setting start (e ++ final) z).w.work) [] = .ok (t,pool)) :
      ∃ x, Reads rules.byPlace start roots cs x ∧ t.loaded.map (file (e ++ final) z) = x.read ++ final ∧ t.placed.map (file (e ++ final) z) = x.placed ++ final ∧
        ∀ c, MachoLoadRun.Kept c t (file (e ++ final) z) → c.resolved.files.toList.map some = (x.read ++ final).map (·.file.toOption) ∧ ∀ f, final = [f] → (c.order rules.byPlace).toList.getLast? = some x.read.length := by
    rw [is] at run
    obtain ⟨s,run,a,b,inside⟩ := MachoLoadLast.without_last quiet tasks_fine run
    have a' := both a fun m h => inside m (.inl h)
    refine ⟨_,⟨s,pool,run,rfl⟩,a',both b fun m h => inside m (.inr h),fun c kept => ⟨by rw [kept.files,← a',List.map_map]; rfl,fun f single => ?_⟩⟩
    have one : List.range' (z.length+e.length) final.length = [z.length+e.length] := by rw [single]; rfl
    rw [one] at a b
    have := order_last (byPlace := rules.byPlace) kept a b ⟨fun h => Nat.lt_irrefl _ (inside _ (.inl h)),fun h => Nat.lt_irrefl _ (inside _ (.inr h))⟩ fun k hk => by
      have lt := inside k (.inl hk)
      have own_place : (file (e ++ final) z (z.length+e.length)).place = cs.length := by
        have there : file (e ++ final) z (z.length+e.length) = f := by
          have := MachoLoadLast.last_files (e := e) (z := z) (last := final)
          rw [one] at this
          exact List.singleton_inj.mp (this.trans single)
        rw [there]
        exact line_places split (by rw [single]; simp)
      rw [own_place,MachoLoadLast.file_before lt]
      have mem : file e z k ∈ cs := by
        unfold file
        rw [List.getElem?_eq_getElem (by simpa using lt)]
        rcases List.mem_append.mp (List.getElem_mem (l := z ++ e) (n := k) (by simpa using lt)) with h | h
        · exact (List.mem_filter.mp h).1
        · exact (List.mem_filter.mp h).1
      obtain ⟨i,hi⟩ := List.getElem?_of_mem mem
      have lt := (List.getElem?_eq_some_iff.mp hi).1
      rw [line_places split (by rw [List.getElem?_append_left lt]; exact hi)]; exact lt
    simpa using this
  cases by_ : rules.byPlace with
  | false =>
    obtain ⟨t,pool,run,read,files⟩ := MachoLoadRun.run_is few by_ (split.trans (congrArg (· ++ final) (line by_))) (fun c hc => (List.mem_filter.mp hc).2) (fun c hc => by simpa using (List.mem_filter.mp hc).2)
      own sorted new none_ ok
    rw [by_] at done
    obtain ⟨x,is,a,b,kept_⟩ := done (by
      unfold tasks
      simp only [Bool.false_eq_true,ite_false]
      congr 2
      exact List.flatMap_congr fun m hm => MachoLoadLast.work_before (List.mem_range'_1.mp hm).2) run
    refine ⟨x,is,fun c pool h => kept_ c (read c pool h),?_⟩
    · simp only [Bool.false_eq_true,ite_false]; rw [files,← b,List.map_map]; rfl
  | true =>
    have mem : members (cs ++ final) = z := by rw [members_append,no,List.append_nil]
    have obj : objects (cs ++ final) = e ++ final := by rw [objects_append,own_]
    obtain ⟨t,pool,run,⟨c,p,walked,kept⟩,l,perm,places,files⟩ := MachoLoadMixed.run_is few by_ split (by rw [mem]; exact sorted) new none_ ok
    rw [mem,obj] at run kept places files
    rw [by_] at done
    rw [order_append,ord,List.flatMap_append,← List.append_assoc] at run
    rw [List.flatMap_congr (l := List.range' _ final.length) (g := (setting start (e ++ final) z).w.work) fun m hm => by
      have := (List.mem_range'_1.mp hm).1
      unfold World.entry; rw [ite_eq_left (by simp; omega)]] at run
    have reads_ := fun h => done h run
    obtain ⟨x,is,a,b,kept_⟩ := reads_ (by
      unfold tasks
      simp only [ite_true]
      congr 1
      refine List.flatMap_congr fun m hm => MachoLoadLast.entry_before ?_ _
      simpa using (MachoLoadMixed.order_once cs).2 m hm)
    refine ⟨x,is,fun c' pool h => ?_,?_⟩
    · rw [walked] at h
      cases h
      exact kept_ c kept
    · simp only [ite_true]
      refine ⟨l.map (file (e ++ final) z),by rw [← b]; exact perm.map _,List.pairwise_map.mpr places,?_⟩
      rw [files,List.map_map]; rfl

#print axioms loop_is
#print axioms run_reads
end MachoLoadRounds
