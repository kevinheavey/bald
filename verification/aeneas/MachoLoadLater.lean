import MachoLoadLeft

/-! A later round of loading archive members. It begins with the files that are there by then, the members that are left, and what new archives have. That gives the same files as one run with
all archives. -/
open CoreLink MachoLink
open MachoLoadRun MachoLoadLeft
open MachoLoading (World State Task)
open MachoLoadTwins (Same Like Twin)
open MachoNameTable (firsts mem_firsts)
namespace MachoLoadLater

variable {r r' : Resolved} {e e' z1 z2 : List Candidate} {gone : Nat → Bool}

theorem kept_at {z : List Candidate} {k m : Nat} {c : Candidate} (h : (kept z gone)[k]? = some (c,m)) : z[m]? = some c ∧ gone m = false := by
  have mem := List.mem_filter.mp (List.mem_of_getElem? h)
  exact ⟨List.mk_mem_zipIdx_iff_getElem?.mp mem.1,by simpa using mem.2⟩

theorem kept_there {z : List Candidate} {m : Nat} {c : Candidate} (h : z[m]? = some c) (g : gone m = false) : ∃ k : Nat, (kept z gone)[k]? = some (c,m) :=
  List.getElem?_of_mem (List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr h,by simpa using g⟩)

theorem kept_once (z : List Candidate) : ((kept z gone).map (·.2)).Nodup := by
  have : ((kept z gone).map (·.2)).Sublist (z.zipIdx.map (·.2)) := List.filter_sublist.map _
  refine this.nodup ?_
  rw [List.zipIdx_map_snd]; exact List.nodup_range'

/-- The number of a member that is left, now. -/
def Later (z : List Candidate) (gone : Nat → Bool) (m k : Nat) : Prop := ∃ c, (kept z gone)[k]? = some (c,m)

theorem later_apart {z : List Candidate} {m k m' k' : Nat} (h : Later z gone m k) (h' : Later z gone m' k') : m = m' ↔ k = k' := by
  obtain ⟨c,h⟩ := h
  obtain ⟨c',h'⟩ := h'
  constructor
  · rintro rfl
    have a : ((kept z gone).map (·.2))[k]? = some m := by rw [List.getElem?_map,h]; rfl
    have b : ((kept z gone).map (·.2))[k']? = some m := by rw [List.getElem?_map,h']; rfl
    obtain ⟨l,x⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨l',y⟩ := List.getElem?_eq_some_iff.mp b
    exact (List.Nodup.getElem_inj_iff (kept_once z)).mp (x.trans y.symm)
  · rintro rfl
    rw [h] at h'; cases h'; rfl

abbrev rest (z : List Candidate) (gone : Nat → Bool) : List Candidate := (kept z gone).map (·.1)

theorem later_file {z : List Candidate} {m k : Nat} (h : Later z gone m k) : file e z m = file e' (rest z gone) k ∧ m < z.length ∧ k < (rest z gone).length := by
  obtain ⟨c,h⟩ := h
  have a := (kept_at h).1
  have b : (rest z gone)[k]? = some c := by rw [List.getElem?_map,h]; rfl
  exact ⟨by rw [file_member a,file_member b],(List.getElem?_eq_some_iff.mp a).1,(List.getElem?_eq_some_iff.mp b).1⟩

theorem rest_known {z : List Candidate} (n : String) (h : ∃ c ∈ rest z gone, n ∈ named c) : ∃ c ∈ z, n ∈ named c := by
  obtain ⟨c,hc,hn⟩ := h
  obtain ⟨⟨c,m⟩,hx,rfl⟩ := List.mem_map.mp hc
  exact ⟨c,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hx).1),hn⟩

/-- If no member that is gone has the name, its first member is the same. -/
theorem definer_later {z : List Candidate} {n : String} {i j : Nat} (a : (setting r e z).number n = some i) (b : (setting r e' (rest z gone)).number n = some j)
    (no : ∀ (m : Nat) c, z[m]? = some c → gone m = true → n ∉ named c) :
    ((setting r e z).w.definer i = none ∧ (setting r e' (rest z gone)).w.definer j = none) ∨
      ∃ m k, (setting r e z).w.definer i = some m ∧ (setting r e' (rest z gone)).w.definer j = some k ∧ Later z gone m k := by
  obtain ⟨x,found,same,_⟩ := found_some (number_some.mp ⟨i,a⟩)
  have := find_left (gone := gone) (n := n) z.zipIdx 0 fun y hy g => no y.2 y.1 (List.mk_mem_zipIdx_iff_getElem?.mp hy) g
  unfold offers at found
  rw [found] at this
  obtain ⟨k,c,h1,h2⟩ := this
  rw [Nat.zero_add] at h1
  rw [MachoLoadMixed.definer_is a found,MachoLoadMixed.definer_is b (x := (x.1,k,x.2.2)) h1]
  by_cases p : provided r n x.2.2 = true
  · left; simp [p]
  · right; simp only [p,Bool.false_eq_true,ite_false]
    exact ⟨_,_,rfl,rfl,c,h2⟩

/-! ## The new archives -/

theorem number_iff {z : List Candidate} {n : String} {i : Nat} : (setting r e z).number n = some i ↔ (names z)[i]? = some n :=
  ⟨idx_get (l := names z),idx_at (names_once z)⟩

theorem mem_names {z : List Candidate} {n : String} : n ∈ names z ↔ ∃ c ∈ z, n ∈ named c := by
  rw [← number_some (r := {}) (e := [])]
  exact ⟨fun h => (List.getElem?_of_mem h).imp fun i h => number_iff.mpr h,fun ⟨i,h⟩ => List.mem_of_getElem? (number_iff.mp h)⟩

/-- The names that the new archives add are the same, apart from those that only files that are gone from the list had. -/
theorem tails_same {z z' : List Candidate} {M : Nat → Nat → Prop} {Old : Nat → Prop} : ∀ (l sa sf : List String), names z = sa ++ firsts sa l → names z' = sf ++ firsts sf l → (∀ n ∈ sf, n ∈ sa) →
    (∀ n ∈ sa, n ∉ sf → ∀ i, (setting r e z).number n = some i → Old i) →
    Same (Alike r r e e' z z') M Old ((List.range' sa.length (firsts sa l).length).map .register) ((List.range' sf.length (firsts sf l).length).map .register)
  | [], _, _, _, _, _, _ => .nil
  | n :: l, sa, sf, ha, hf, sub, old => by
    by_cases b : n ∈ sf
    · have a := sub n b
      simp only [firsts,a,b,ite_true] at ha hf ⊢
      exact tails_same l sa sf ha hf sub old
    · simp only [firsts,b,ite_false] at hf ⊢
      have num' : (setting r e' z').number n = some sf.length := number_iff.mpr (by rw [hf]; simp)
      by_cases a : n ∈ sa
      · simp only [firsts,a,ite_true] at ha ⊢
        rw [List.length_cons,List.range'_succ,List.map_cons]
        obtain ⟨i,hi⟩ := List.getElem?_of_mem a
        have num : (setting r e z).number n = some i := number_iff.mpr (by rw [ha,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)
        refine .again ⟨n,num,num'⟩ (old n a b i num) ?_
        have := tails_same (M := M) (Old := Old) l sa (sf ++ [n]) ha (by rw [hf]; simp) (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact sub x h
          · rw [List.mem_singleton.mp h]; exact a) (fun x hx no => old x hx fun h => no (List.mem_append_left _ h))
        simpa using this
      · simp only [firsts,a,ite_false] at ha ⊢
        rw [List.length_cons,List.length_cons,List.range'_succ,List.range'_succ,List.map_cons,List.map_cons]
        have num : (setting r e z).number n = some sa.length := number_iff.mpr (by rw [ha]; simp)
        refine .register ⟨n,num,num'⟩ ?_
        have := tails_same (M := M) (Old := Old) l (sa ++ [n]) (sf ++ [n]) (by rw [ha]; simp) (by rw [hf]; simp) (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact List.mem_append_left _ (sub x h)
          · exact List.mem_append_right _ h) (fun x hx no => by
          rcases List.mem_append.mp hx with h | h
          · exact old x h fun h => no (List.mem_append_left _ h)
          · exact absurd (List.mem_append_right _ h) no)
        simpa using this

theorem quiet {w : World} {rest : List MachoLoading.Task} : ∀ (js : List Nat) (s : State) (pool : Pool MachoLoading.Task), (∀ j ∈ js, s.wanted j = true → ∀ k ∈ w.asks s j, pool.work? k = none) →
    w.walk.go s pool (js.map .register ++ rest) [] = w.walk.go { s with registered := fun j => decide (j ∈ js) || s.registered j } pool rest []
  | [], s, pool, _ => by simp
  | j :: js, s, pool, h => by
    rw [List.map_cons,List.cons_append,MachoLoading.go_step]
    have none_ : pool.take (w.step s (.register j)).2 = (pool,[]) := by
      refine MachoLoading.take_settled fun k hk => ?_
      simp only [World.step] at hk
      split at hk
      · rename_i want; exact h j List.mem_cons_self want k hk
      · cases hk
    rw [none_]
    refine (quiet js (w.step s (.register j)).1 pool fun i hi want k hk => h i (List.mem_cons_of_mem _ hi) want k hk).trans ?_
    congr 2
    funext i
    simp only [World.step,MachoLoading.mark,List.mem_cons]
    by_cases a : i = j <;> by_cases b : i ∈ js <;> simp [a,b]

/-! ## The round -/

theorem names_from {z : List Candidate} (l : List Candidate) : names (z ++ l) = names z ++ firsts (names z) (l.flatMap named) := names_append

theorem kept_append (few : ∀ m < (z1 ++ z2).length, gone m = true → m < z1.length) : rest (z1 ++ z2) gone = rest z1 gone ++ z2 := by
  have : (z2.zipIdx z1.length).filter (fun x => !gone x.2) = z2.zipIdx z1.length := List.filter_eq_self.mpr fun x hx => by
    obtain ⟨c,m⟩ := x
    obtain ⟨le,at_⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp hx
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    cases g : gone m with
    | false => rfl
    | true => have := few m (by rw [List.length_append]; omega) g; omega
  unfold rest kept
  rw [List.zipIdx_append,List.filter_append,Nat.zero_add,this,List.map_append,List.zipIdx_map_fst]

/-- The files that a later round begins with stand for those that were placed. -/
def Stand (e z : List Candidate) (placed : List Nat) (e' : List Candidate) : Prop := ∀ s, (∃ c ∈ e', c.summary = s) ↔ ∃ m ∈ placed, (file e z m).summary = s

theorem stand_all {placed : List Nat} (h : Stand e (z1 ++ z2) placed e') {z : List Candidate} (P : CoreLink.Summary Claim → Prop) :
    (∃ m ∈ placed, P (file e (z1 ++ z2) m).summary) ↔ ∃ k ∈ others e' z, P (file e' z k).summary := by
  have : (∃ k ∈ others e' z, P (file e' z k).summary) ↔ ∃ c ∈ e', P c.summary := by
    have := others_are (e := e') (z := z)
    constructor
    · rintro ⟨k,hk,p⟩
      have mem := List.mem_map_of_mem (f := file e' z) hk
      rw [this] at mem
      exact ⟨_,mem,p⟩
    · rintro ⟨c,hc,p⟩
      rw [← this] at hc
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
      exact ⟨k,hk,p⟩
  rw [this]
  constructor
  · rintro ⟨m,hm,p⟩
    obtain ⟨c,hc,e⟩ := (h _).mpr ⟨m,hm,rfl⟩
    exact ⟨c,hc,e ▸ p⟩
  · rintro ⟨c,hc,p⟩
    obtain ⟨m,hm,e⟩ := (h _).mp ⟨c,hc,rfl⟩
    exact ⟨m,hm,e ▸ p⟩

theorem defines_iff {z : List Candidate} {n : String} {i m : Nat} (h : (setting r e z).number n = some i) : i ∈ (setting r e z).w.defines m ↔ n ∈ (file e z m).summary.offers.toList.map (·.name) := by
  rw [fine.defines m n i h]
  change (∃ o ∈ (file e z m).summary.offers, _) ↔ _
  simp

theorem refers_iff {z : List Candidate} {n : String} {i m : Nat} (h : (setting r e z).number n = some i) :
    i ∈ (setting r e z).w.refers m ↔ ∃ d ∈ (file e z m).summary.demands.toList, d.pulls = true ∧ d.name = n := by
  rw [fine.refers m,List.mem_filterMap]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  unfold MachoLoadWalk.Setting.asked
  split
  · rename_i p
    exact ⟨fun a => ⟨p,number_apart a h⟩,fun a => a.2 ▸ h⟩
  · rename_i p; simp [p]

theorem roots_iff {z : List Candidate} {n : String} {i : Nat} (roots : List String) (h : (setting r e z).number n = some i) : i ∈ roots.filterMap (setting r e z).number ↔ n ∈ roots := by
  rw [List.mem_filterMap]
  exact ⟨fun ⟨a,ha,x⟩ => number_apart x h ▸ ha,fun a => ⟨n,a,h⟩⟩

/-- The first names have the first numbers. -/
theorem number_low {z : List Candidate} {l l' : List String} (is : names z = l ++ l') {n : String} {i : Nat} (h : (setting r e z).number n = some i) : i < l.length ↔ n ∈ l := by
  have at_ := number_iff.mp h
  constructor
  · intro lt; rw [is,List.getElem?_append_left lt] at at_; exact List.mem_of_getElem? at_
  · intro mem
    obtain ⟨j,hj⟩ := List.getElem?_of_mem mem
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    have : (setting r e z).number n = some j := number_iff.mpr (by rw [is,List.getElem?_append_left lt]; exact hj)
    rw [h] at this; cases this; exact lt

/-- The first round loads only members of the first archives. -/
theorem loaded_low {files wants : List Nat} {s : State} {left : Pool MachoLoading.Task}
    (first : MachoLoadTraced.Left (setting r e (z1 ++ z2)).w (z1 ++ z2).length files wants (List.range (names z1).length) s left) : ∀ m < (z1 ++ z2).length, m ∈ s.placed → m < z1.length := by
  intro m lt h
  obtain ⟨i,hi,d⟩ := first.few m lt h
  have num := idx_at (names_once z1) (List.getElem?_eq_getElem (List.mem_range.mp hi))
  rw [definer_first (r := r) (r' := r) (e := e) (z2 := z2) (fun _ _ => rfl) num] at d
  exact definer_able d

/-- Archives keep their order if members are left out. -/
theorem sorted_part {z z' : List Candidate} (part : z'.Sublist z) (sorted : (offers z).Pairwise fun a b => a.2.2 ≤ b.2.2) : (offers z').Pairwise fun a b => a.2.2 ≤ b.2.2 := by
  have places : ∀ (l : List Candidate) (k : Nat), ((l.zipIdx k).flatMap fun (c,m) => c.summary.offers.toList.map fun o => (o.name,m,c.position)).map (·.2.2) = l.flatMap fun c => c.summary.offers.toList.map fun _ => c.position := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons c l ih => intro k; rw [List.zipIdx_cons,List.flatMap_cons,List.map_append,ih,List.flatMap_cons,List.map_map]; rfl
  have a := (List.pairwise_map (f := fun x : String × Nat × Nat => x.2.2) (R := (· ≤ ·))).mpr sorted
  refine (List.pairwise_map (f := fun x : String × Nat × Nat => x.2.2) (R := (· ≤ ·))).mp ?_
  unfold offers at a ⊢
  rw [places] at a ⊢
  exact a.sublist (part.flatMap _)

/-- **A later round loads the rest of what one run with all archives loads.** `s` is what the first round leaves of that run. -/
theorem later_round {roots : List String} {s : State} {left : Pool MachoLoading.Task}
    (first : MachoLoadTraced.Left (setting r e (z1 ++ z2)).w (z1 ++ z2).length (others e (z1 ++ z2)) (roots.filterMap (setting r e (z1 ++ z2)).number) (List.range (names z1).length) s left)
    (stand : Stand e (z1 ++ z2) s.placed e') {t : State} {pool : Pool MachoLoading.Task}
    (ok : (setting r e (z1 ++ z2)).w.walk.go s left ((List.range' (names z1).length ((names (z1 ++ z2)).length - (names z1).length)).map .register) [] = .ok (t,pool))
    {t' : State} {pool' : Pool MachoLoading.Task}
    (ok' : let z := rest z1 (fun m => decide (m ∈ s.placed)) ++ z2
      (setting r e' z).w.walk.go {} ((setting r e' z).w.pool z.length)
        ((roots.filterMap (setting r e' z).number).map .refer ++ ((others e' z).flatMap (setting r e' z).w.work ++ (List.range (names z).length).map .register)) [] = .ok (t',pool')) :
    ∃ new new', t.placed = s.placed ++ new ∧ t'.placed = others e' (rest z1 (fun m => decide (m ∈ s.placed)) ++ z2) ++ new' ∧
      List.Forall₂ (Later (z1 ++ z2) fun m => decide (m ∈ s.placed)) new new' := by
  generalize gone_ : (fun m => decide (m ∈ s.placed)) = gone at *
  have gone_is (m : Nat) : gone m = true ↔ m ∈ s.placed := by rw [← gone_]; simp
  -- Only members of the first archives are loaded already.
  have few : ∀ m < (z1 ++ z2).length, gone m = true → m < z1.length := fun m lt g => loaded_low first m lt ((gone_is m).mp g)
  have whole := kept_append (z2 := z2) few
  rw [← whole] at ok' ⊢
  let a := setting r e (z1 ++ z2)
  let b := setting r e' (rest (z1 ++ z2) gone)
  have tw : Twin a.w b.w (Alike r r e e' (z1 ++ z2) (rest (z1 ++ z2) gone)) (Later (z1 ++ z2) gone) := twin later_apart (fun h => congrArg _ (later_file h).1) rest_known
  -- What the files that are there define and refer to is the same.
  have defined {n : String} {i j : Nat} (x : a.number n = some i) (y : b.number n = some j) : s.defined i = true ↔ j ∈ (others e' (rest (z1 ++ z2) gone)).flatMap b.w.defines := by
    rw [first.defined i,List.mem_flatMap]
    exact (exists_congr fun m => and_congr_right fun _ => defines_iff x).trans ((stand_all stand fun s => n ∈ s.offers.toList.map (·.name)).trans
      (exists_congr fun k => and_congr_right fun _ => defines_iff y).symm)
  have wanted {n : String} {i j : Nat} (x : a.number n = some i) (y : b.number n = some j) :
      s.wanted i = true ↔ j ∈ (others e' (rest (z1 ++ z2) gone)).flatMap b.w.refers ∨ j ∈ roots.filterMap b.number := by
    rw [first.wanted i,List.mem_flatMap,roots_iff roots x,roots_iff roots y,or_comm]
    exact or_congr_left ((exists_congr fun m => and_congr_right fun _ => refers_iff x).trans ((stand_all stand fun s => ∃ d ∈ s.demands.toList, d.pulls = true ∧ d.name = n).trans
      (exists_congr fun k => and_congr_right fun _ => refers_iff y).symm))
  -- A name that no file has yet has the same first member.
  have still {n : String} {i : Nat} (x : a.number n = some i) (no : ¬ s.defined i = true) (m : Nat) (c : Candidate) (at_ : (z1 ++ z2)[m]? = some c) (g : gone m = true) : n ∉ named c := fun h => by
    refine no ((first.defined i).mpr ⟨m,(gone_is m).mp g,(defines_iff x).mpr ?_⟩)
    rw [file_member at_]; exact h
  let s0 : State := ⟨fun n => decide (n ∈ (others e' (rest (z1 ++ z2) gone)).flatMap b.w.defines) || false,
    fun n => decide (n ∈ (others e' (rest (z1 ++ z2) gone)).flatMap b.w.refers) || (decide (n ∈ roots.filterMap b.number) || false),fun _ => false,
    [] ++ others e' (rest (z1 ++ z2) gone),[] ++ others e' (rest (z1 ++ z2) gone)⟩
  have begin_ : b.w.walk.go s0 (b.w.pool (rest (z1 ++ z2) gone).length) ((List.range (names (rest (z1 ++ z2) gone)).length).map .register) [] = .ok (t',pool') := by
    have ok' : b.w.walk.go {} (b.w.pool (rest (z1 ++ z2) gone).length) ((roots.filterMap b.number).map .refer ++ ((others e' (rest (z1 ++ z2) gone)).flatMap b.w.work ++
      (List.range (names (rest (z1 ++ z2) gone)).length).map .register)) [] = .ok (t',pool') := ok'
    rw [refers_first _ _ _ rfl,works_first _ _ _ rfl] at ok'
    exact ok'
  have namesA : names (z1 ++ z2) = names z1 ++ firsts (names z1) (z2.flatMap named) := names_from z2
  have namesB : names (rest (z1 ++ z2) gone) = names (rest z1 gone) ++ firsts (names (rest z1 gone)) (z2.flatMap named) := by rw [whole]; exact names_from z2
  have gone_defined {n : String} {i : Nat} (x : a.number n = some i) {m : Nat} {c : Candidate} (at_ : (z1 ++ z2)[m]? = some c) (hn : n ∈ named c) (g : gone m = true) : s.defined i = true :=
    (first.defined i).mpr ⟨m,(gone_is m).mp g,(defines_iff x).mpr (by rw [file_member at_]; exact hn)⟩
  have old {n : String} (in1 : n ∈ names z1) (out : n ∉ names (rest z1 gone)) {i : Nat} (x : a.number n = some i) : s.defined i = true := by
    obtain ⟨c,hc,hn⟩ := mem_names.mp in1
    obtain ⟨m,hm⟩ := List.getElem?_of_mem hc
    refine gone_defined x (m := m) (c := c) (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).1]; exact hm) hn ?_
    by_contra g
    obtain ⟨k,hk⟩ := kept_there hm (by simpa using g)
    exact out (mem_names.mpr ⟨c,List.mem_map.mpr ⟨_,List.mem_of_getElem? hk,rfl⟩,hn⟩)
  have same_defined {n : String} {i j : Nat} (x : a.number n = some i) (y : b.number n = some j) : s.defined i = s0.defined j := by
    rw [Bool.eq_iff_iff,defined x y]; simp [s0]
  have same_wanted {n : String} {i j : Nat} (x : a.number n = some i) (y : b.number n = some j) : s.wanted i = s0.wanted j := by
    rw [Bool.eq_iff_iff,wanted x y]; simp [s0]
  -- Registering the names of the members that are left asks for nothing.
  have silent : ∀ j ∈ List.range (names (rest z1 gone)).length, s0.wanted j = true → ∀ k ∈ b.w.asks s0 j, (b.w.pool (rest (z1 ++ z2) gone).length).work? k = none := by
    intro j hj want k hk
    have hj := List.mem_range.mp hj
    obtain ⟨n,hn⟩ : ∃ n, (names (rest z1 gone))[j]? = some n := ⟨_,List.getElem?_eq_getElem hj⟩
    have y : b.number n = some j := number_iff.mpr (by rw [namesB,List.getElem?_append_left hj]; exact hn)
    have in1 : n ∈ names z1 := mem_names.mpr (rest_known n (mem_names.mp (List.mem_of_getElem? hn)))
    obtain ⟨i,x⟩ : ∃ i, a.number n = some i := number_some.mpr (mem_names.mp (by rw [namesA]; exact List.mem_append_left _ in1))
    unfold World.asks at hk
    rw [← same_defined x y] at hk
    split at hk
    · cases hk
    · rename_i no
      rcases definer_later (r := r) (e := e) (e' := e') x y (still x no) with ⟨_,none_⟩ | ⟨m,k',d,d',later⟩
      · rw [none_] at hk; cases hk
      · -- The first round would have loaded it.
        obtain ⟨c,later⟩ := later
        have lt := (List.getElem?_eq_some_iff.mp (kept_at later).1).1
        have calm := first.calm i ((first.registered i).mpr (List.mem_range.mpr ((number_low namesA x).mpr in1))) (by rw [same_wanted x y]; exact want) m
          (by unfold World.asks; rw [ite_eq_right no,d]; simp)
        rw [first.pool m lt,ite_eq_right (fun h => by have := (gone_is m).mpr h; rw [(kept_at later).2] at this; cases this)] at calm
        cases calm
  have two : (names (rest (z1 ++ z2) gone)).length = (names (rest z1 gone)).length + (firsts (names (rest z1 gone)) (z2.flatMap named)).length := by rw [namesB,List.length_append]
  have begin2 := begin_
  rw [two,List.range_eq_range',← List.range'_append_1,Nat.zero_add,List.map_append,← List.range_eq_range',quiet _ s0 _ silent] at begin2
  let s1 : State := { s0 with registered := fun j => decide (j ∈ List.range (names (rest z1 gone)).length) || s0.registered j }
  have like : Like a.w b.w (Alike r r e e' (z1 ++ z2) (rest (z1 ++ z2) gone)) (Later (z1 ++ z2) gone) (fun i => s.defined i = true) s.placed (others e' (rest (z1 ++ z2) gone)) s left s1
      (b.w.pool (rest (z1 ++ z2) gone).length) := by
    refine ⟨fun ⟨n,x,y⟩ => same_defined x y,fun ⟨n,x,y⟩ => same_wanted x y,fun {i j} ⟨n,x,y⟩ => ?_,fun {i j} ⟨n,x,y⟩ => ?_,fun {i} no => ?_,fun h => h,fun {m k} later => ?_,[],[],by simp,by simp [s1,s0],.nil⟩
    · by_cases in1 : n ∈ names z1
      · by_cases inr : n ∈ names (rest z1 gone)
        · right
          rw [(first.registered i).mpr (List.mem_range.mpr ((number_low namesA x).mpr in1))]
          simp [s1,(number_low namesB y).mpr inr]
        · exact .inl (old in1 inr x)
      · right
        have inr : n ∉ names (rest z1 gone) := fun h => in1 (mem_names.mpr (rest_known n (mem_names.mp h)))
        have r1 : s.registered i = false := Bool.eq_false_iff.mpr fun h => in1 ((number_low namesA x).mp (List.mem_range.mp ((first.registered i).mp h)))
        have r2 : ¬ j < (names (rest z1 gone)).length := fun h => inr ((number_low namesB y).mp h)
        rw [r1]; simp [s1,s0,r2]
    · by_cases d : s.defined i = true
      · exact .inl d
      · exact .inr (definer_later (r := r) (e := e) (e' := e') x y (still x d))
    · by_cases lt : i < (names (z1 ++ z2)).length
      · left
        have x : a.number (names (z1 ++ z2))[i] = some i := number_iff.mpr (List.getElem?_eq_getElem lt)
        obtain ⟨c,hc,hn⟩ := mem_names.mp (List.getElem_mem lt)
        obtain ⟨m,hm⟩ := List.getElem?_of_mem hc
        refine gone_defined x hm hn ?_
        by_contra g
        obtain ⟨k,hk⟩ := kept_there hm (by simpa using g)
        obtain ⟨j,y⟩ : ∃ j, b.number (names (z1 ++ z2))[i] = some j := number_some.mpr ⟨c,List.mem_map.mpr ⟨_,List.mem_of_getElem? hk,rfl⟩,hn⟩
        exact no j ⟨_,x,y⟩
      · right
        refine Bool.eq_false_iff.mpr fun h => lt ?_
        have := List.mem_range.mp ((first.registered i).mp h)
        rw [namesA,List.length_append]; omega
    · right
      obtain ⟨_,lt,lt'⟩ := later_file (e := e) (e' := e') later
      obtain ⟨c,later⟩ := later
      rw [first.pool m lt,ite_eq_right (fun h => by have := (gone_is m).mpr h; rw [(kept_at later).2] at this; cases this),MachoLoadAll.pool_work,ite_eq_left lt']
      exact ⟨rfl,rfl⟩
  have tails := tails_same (r := r) (e := e) (e' := e') (M := Later (z1 ++ z2) gone) (Old := fun i => s.defined i = true) (z2.flatMap named) (names z1) (names (rest z1 gone)) namesA namesB
    (fun n h => mem_names.mpr (rest_known n (mem_names.mp h))) (fun n in1 out i x => old in1 out x)
  rw [show (names (z1 ++ z2)).length - (names z1).length = (firsts (names z1) (z2.flatMap named)).length by rw [namesA,List.length_append]; omega] at ok
  obtain ⟨t2,pool2,run,after⟩ := MachoLoadTwins.twins_go tw tails like ok
  rw [begin2] at run
  cases run
  obtain ⟨u,v,h1,h2,all⟩ := after.placed
  exact ⟨u,v,h1,h2,all⟩

#print axioms later_round
end MachoLoadLater
