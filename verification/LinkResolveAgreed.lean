import LinkResolveOrder

/-! Names with several providers. A linker that loads members in its own
order often still ends with the members that one search of GNU ld loads. It
can tell from the members that it loaded: for each name that one of them
wants, one loaded member has it, and GNU ld's scan reaches that member first.
The scan goes on from the file that wants the name to the end of the archive,
and then from the start. -/
namespace LinkResolve

/-- What a result must satisfy to be that of one search of the reference. -/
structure Agreed (reg pool xs : List Object) : Prop where
  once : ∀ p ∈ reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served reg d →
    ∀ o ∈ xs, (∃ x ∈ o.defs, Answers d x) → ∀ q ∈ xs, (∃ x ∈ q.defs, Answers d x) → q = o
  first : ∀ p ∈ reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served reg d →
    ∀ o ∈ xs, (∃ x ∈ o.defs, Answers d x) → ∀ y ∈ pool, Offers .gnu d y →
      Offers .gnu d o ∧ (y = o ∨ y = p ∨ [o,y].Sublist (remainder .gnu pool p))

/-- The scan loads the first member with an open demand. -/
theorem Pull.split {live pool : List Object} {o : Object} (h : Pull .gnu live pool o) : ∃ front back,
    pool = front ++ o :: back ∧ (∃ d ∈ demands .gnu live, Eligible .gnu live (d,o)) ∧
      ∀ y ∈ front, ∀ d ∈ demands .gnu live, ¬Eligible .gnu live (d,y) := by
  have found := (next_iff _ _ _ _).mpr h
  unfold next choose at found
  rw [ite_eq_right (by decide)] at found
  obtain ⟨⟨d,o'⟩,hit,same⟩ := Option.map_eq_some_iff.mp found
  cases same
  replace found := hit
  clear hit
  obtain ⟨front,a,back,eq,hit,none_⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨e,look,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  refine ⟨front,back,eq,⟨d,List.mem_of_find?_eq_some look,(eligible_iff _ _ _).mp (show eligible .gnu live (d,o') = true from by simpa using List.find?_some look)⟩,fun y m e ask ok => ?_⟩
  have := none_ y m
  rw [Option.map_eq_none_iff,List.find?_eq_none] at this
  exact this e ask ((eligible_iff _ _ _).mpr ok)

/-- After a member the scan goes on behind it. -/
theorem remainder_at {front back : List Object} {o : Object} (fresh : o ∉ front) :
    remainder .gnu (front ++ o :: back) o = back ++ front := by
  have none_ : ∀ x ∈ front, x ≠ o := fun x m e => fresh (e ▸ m)
  unfold remainder
  rw [ite_eq_left rfl,List.dropWhile_append_of_pos (by simpa using none_),List.takeWhile_append_of_pos (by simpa using none_)]
  simp

/-- The members that are left, from where the scan is. -/
private def Left (pool live rest : List Object) : Prop := ∃ a b, pool = a ++ b ∧ rest = (b ++ a).filter (· ∉ live)

open Classical in
private theorem Left.step {pool live front back : List Object} {o : Object} (once : pool.Nodup)
    (left : Left pool live (front ++ o :: back)) :
    Left pool (live ++ [o]) (back ++ front) ∧ o ∈ pool ∧
      back ++ front = (remainder .gnu pool o).filter (· ∉ live ++ [o]) := by
  obtain ⟨a,b,rfl,eq⟩ := left
  have turned : (b ++ a).Nodup := (List.perm_append_comm.nodup_iff).mp once
  obtain ⟨l,r,whole,fl,fr⟩ := List.filter_eq_append_iff.mp eq.symm
  obtain ⟨skip,rest,rfl,idle,keep,fr⟩ := List.filter_eq_cons_iff.mp fr
  have place : b ++ a = (l ++ skip) ++ o :: rest := by rw [whole]; simp
  rw [place] at turned
  obtain ⟨n1,n2,apart⟩ := List.nodup_append.mp turned
  have out : ∀ x ∈ l ++ skip, x ≠ o := fun x m => apart x m o (by simp)
  have out' : ∀ x ∈ rest, x ≠ o := fun x m e => (List.nodup_cons.mp n2).1 (e ▸ m)
  have grow (xs : List Object) (h : ∀ x ∈ xs, x ≠ o) : xs.filter (· ∉ live ++ [o]) = xs.filter (· ∉ live) :=
    List.filter_congr fun x m => by simp [h x m]
  have quiet : skip.filter (· ∉ live) = [] := List.filter_eq_nil_iff.mpr fun x m => by simpa using idle x m
  have lefts : back ++ front = (rest ++ (l ++ skip)).filter (· ∉ live ++ [o]) := by
    rw [grow _ (fun x m => (List.mem_append.mp m).elim (out' x) (out x)),List.filter_append,List.filter_append,quiet,
      fl,List.append_nil]
    exact congrArg (· ++ front) fr.symm
  have self : (rest ++ (l ++ skip) ++ [o]).filter (· ∉ live ++ [o]) = (rest ++ (l ++ skip)).filter (· ∉ live ++ [o]) := by
    rw [List.filter_append]; simp
  -- The place of `o` in the pool itself.
  rcases List.append_eq_append_iff.mp place with ⟨c,h1,h2⟩ | ⟨c,h1,h2⟩
  · -- `o` is in `a`.
    have eqa : a = c ++ o :: rest := h2
    have eqr : l ++ skip = b ++ c := h1
    subst eqa
    refine ⟨⟨c ++ [o],rest ++ b,by simp,?_⟩,by simp,?_⟩
    · rw [lefts,← self,eqr]; simp
    · rw [List.append_assoc,List.cons_append,remainder_at (fun m => out o (by rw [eqr]; simp [m]) rfl),lefts,eqr]; simp
  · cases c with
    | nil =>
      simp only [List.append_nil,List.nil_append] at h1 h2
      subst h2
      refine ⟨⟨[o],rest ++ b,by simp,?_⟩,by simp,?_⟩
      · rw [lefts,← self,← h1]
      · have := remainder_at (front := []) (back := rest ++ b) (o := o) (by simp)
        rw [List.nil_append,List.append_nil] at this
        rw [List.cons_append,this,lefts,← h1]
    | cons y c =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h2
      subst h1
      refine ⟨⟨a ++ (l ++ skip) ++ [o],c,by simp,?_⟩,by simp,?_⟩
      · rw [lefts,← self]; simp
      · have fresh : o ∉ a ++ (l ++ skip) := fun m => (List.mem_append.mp m).elim
          (fun h => out' o (by simp [h]) rfl) (fun h => out o h rfl)
        have eq2 : a ++ (l ++ skip ++ o :: c) = (a ++ (l ++ skip)) ++ o :: c := by simp
        rw [eq2,remainder_at fresh,lefts]; simp

/-- Each open demand that a member can still serve has its provider in front
of the other members that could serve it. -/
private def Leads (xs live rest : List Object) : Prop :=
  ∀ d ∈ demands .gnu live, d.ref.weak = false → ¬Served live d → ∀ y ∈ rest, Offers .gnu d y →
    ∃ o ∈ xs, o ∈ rest ∧ Offers .gnu d o ∧ (y = o ∨ [o,y].Sublist rest)

private theorem pair_split {α} {front back : List α} {o x y : α}
    (h : [x,y].Sublist (front ++ o :: back)) (hx : x ∉ front) (ho : x ≠ o) : x ∈ back ∧ [x,y].Sublist back := by
  have : [x,y].Sublist back := by
    induction front with
    | nil =>
      rcases List.sublist_cons_iff.mp h with h | ⟨r,eq,_⟩
      · exact h
      · exact (ho (List.cons.inj eq).1).elim
    | cons z zs ih =>
      rcases List.sublist_cons_iff.mp h with h | ⟨r,eq,_⟩
      · exact ih h (fun m => hx (by simp [m]))
      · exact (hx (by simp [(List.cons.inj eq).1])).elim
  exact ⟨this.subset (by simp),this⟩

open Classical in
private theorem only {reg pool xs : List Object} (agreed : Agreed reg pool xs) (once : pool.Nodup)
    (settled : Settled .gnu (reg ++ xs) pool) {live rest result : List Object} (t : Trace .gnu live rest result)
    (starts : ∀ o ∈ reg, o ∈ live) (inside : ∀ o ∈ live, o ∈ reg ++ xs) (left : Left pool live rest)
    (leads : Leads xs live rest) : ∀ o ∈ result, o ∈ reg ++ xs := by
  -- The scan is in the mode of GNU ld throughout.
  generalize mode_ : ArchiveMode.gnu = mode at t
  induction t with
  | stop => exact inside
  | @step live rest o result pull _ ih =>
    subst mode_
    obtain ⟨front,back,rfl,⟨d,ask,ok⟩,idle⟩ := pull.split
    have nodup : (front ++ o :: back).Nodup := by
      obtain ⟨a,b,eq,e⟩ := left
      rw [e]
      exact ((List.perm_append_comm.nodup_iff).mp (eq ▸ once)).filter _
    have fresh : o ∉ front := fun m => (List.nodup_append.mp nodup).2.2 o m o (by simp) rfl
    -- It is the provider of its demand.
    have member : o ∈ xs := by
      obtain ⟨p,mem,_,offer,place⟩ := leads d ask ok.1 ok.2.1 o (by simp) ok.2.2
      rcases place with rfl | place
      · exact mem
      · by_cases same : p = o
        · exact same ▸ mem
        · have here : p ∉ front := fun m => idle p m d ask ⟨ok.1,ok.2.1,offer⟩
          exact ((List.nodup_cons.mp (List.nodup_append.mp nodup).2.1).1 ((pair_split place here same).2.subset (by simp))).elim
    obtain ⟨left',inPool,turn⟩ := left.step once
    rw [remainder_at fresh] at ih
    refine ih (fun x m => by simp [starts x m]) (fun x m => ?_) left' ?_
    · rcases List.mem_append.mp m with m | m
      · exact inside x m
      · simp [List.mem_singleton.mp m,member]
    · intro e ask' hard open_ y my offer
      obtain ⟨p,owner,one⟩ := demands_of.mp ask'
      have missing : ¬Served live e := fun h => open_ (h.mono (by simp +contextual))
      have notReg : ¬Served reg e := fun h => missing (h.mono starts)
      rcases List.mem_append.mp owner with old | new
      · -- An older demand: the scan has not reached its provider.
        have my' : y ∈ front ++ o :: back := by
          rcases List.mem_append.mp my with m | m <;> simp [m]
        obtain ⟨q,mq,inq,offq,place⟩ := leads e (demands_of.mpr ⟨p,old,one⟩) hard missing y my' offer
        have here : q ∉ front := fun m => idle q m e (demands_of.mpr ⟨p,old,one⟩) ⟨hard,missing,offq⟩
        have other : q ≠ o := fun h => by
          obtain ⟨x,row,hit⟩ := offq.answers
          exact open_ ⟨q,by simp [h],x,row,hit⟩
        have back_ : q ∈ back := by
          rcases List.mem_append.mp inq with m | m
          · exact (here m).elim
          · exact (List.mem_cons.mp m).resolve_left other
        refine ⟨q,mq,by simp [back_],offq,place.imp id fun h => ?_⟩
        exact (pair_split h here other).2.trans (List.sublist_append_left _ _)
      · -- A demand of the new member.
        cases List.mem_singleton.mp new
        have mine : o ∈ reg ++ xs := by simp [member]
        have yPool : y ∈ pool := by
          rw [turn] at my
          exact (remainder_perm .gnu pool o).subset (List.mem_filter.mp my).1 |> List.mem_of_mem_erase
        obtain ⟨q,mq,x,row,hit⟩ := settled e (demands_of.mpr ⟨o,mine,one⟩) hard y yPool offer
        have qx : q ∈ xs := (List.mem_append.mp mq).resolve_left fun h => notReg ⟨q,h,x,row,hit⟩
        obtain ⟨offq,place⟩ := agreed.first o mine e one hard notReg q qx ⟨x,row,hit⟩ y yPool offer
        have out : q ∉ live ++ [o] := fun m => open_ ⟨q,m,x,row,hit⟩
        have yout : y ∉ live ++ [o] := by
          rw [turn] at my
          simpa using (List.mem_filter.mp my).2
        rcases place with rfl | rfl | place
        · exact ⟨y,qx,my,offq,.inl rfl⟩
        · exact (yout (by simp)).elim
        · have sub : [q,y].Sublist (back ++ front) := by
            rw [turn]
            have := place.filter (fun x => decide (x ∉ live ++ [o]))
            rwa [List.filter_eq_self.mpr (by
              intro x m
              rcases List.mem_cons.mp m with rfl | m
              · simpa using out
              · cases List.mem_singleton.mp m; simpa using yout)] at this
          exact ⟨q,qx,sub.subset (by simp),offq,.inr sub⟩

/-- If the loaded members agree with the scan in this way, they are those of
the reference, whatever order they were loaded in. -/
theorem Agreed.same {reg pool xs : List Object} (agreed : Agreed reg pool xs) (once : pool.Nodup)
    (apart : ∀ o ∈ reg, o ∉ pool) (t : Run .gnu reg pool (reg ++ xs)) (o : Object) :
    o ∈ reg ++ xs ↔ o ∈ select ⟨reg,pool,.gnu⟩ := by
  classical
  have settled : Settled .gnu (reg ++ xs) pool := fun d ask hard o member offer =>
    t.settled d ask hard o (by simp [member]) offer
  obtain ⟨ys,eq,asked⟩ := t.asked
  cases List.append_cancel_left eq
  have trace : Trace .gnu reg pool (select ⟨reg,pool,.gnu⟩) := (select_exact ⟨reg,pool,.gnu⟩ _).mp rfl
  have sound := only agreed once settled trace (fun _ h => h) (fun _ h => by simp [h])
    ⟨[],pool,by simp,(by rw [List.append_nil]; exact (List.filter_eq_self.mpr fun x m => by simpa using fun r => apart x r m).symm)⟩
    (fun d ask hard missing y my offer => by
      obtain ⟨p,owner,one⟩ := demands_of.mp ask
      have mine : p ∈ reg ++ xs := by simp [owner]
      obtain ⟨q,mq,x,row,hit⟩ := settled d (demands_of.mpr ⟨p,mine,one⟩) hard y my offer
      have qx : q ∈ xs := (List.mem_append.mp mq).resolve_left fun h => missing ⟨q,h,x,row,hit⟩
      obtain ⟨offq,place⟩ := agreed.first p mine d one hard missing q qx ⟨x,row,hit⟩ y my offer
      have whole : remainder .gnu pool p = pool := by
        have out : ∀ x ∈ pool, (x != p) = true := fun x m => by simpa using fun e : x = p => apart p owner (e ▸ m)
        have drop := List.dropWhile_append_of_pos (l₂ := []) out
        have take := List.takeWhile_append_of_pos (l₂ := []) out
        simp only [List.append_nil,List.dropWhile_nil,List.takeWhile_nil] at drop take
        simp [remainder,drop,take]
      rw [whole] at place
      rcases place with rfl | rfl | place
      · exact ⟨y,qx,my,offq,.inl rfl⟩
      · exact (apart y owner my).elim
      · exact ⟨q,qx,place.subset (by simp),offq,.inr place⟩)
  have keeps := trace.run.keeps
  have done := trace.run.settled
  refine ⟨fun m => ?_,sound o⟩
  rcases List.mem_append.mp m with m | m
  · exact keeps.1 o m
  -- Each member was asked for by one that the reference also has.
  suffices all : ∀ n, ∀ a x b, xs = a ++ x :: b → a.length = n → x ∈ select ⟨reg,pool,.gnu⟩ by
    obtain ⟨a,b,eq⟩ := List.append_of_mem m
    exact all _ a o b eq rfl
  intro n
  induction n using Nat.strongRecOn with | _ n ih =>
  intro a x b eq len
  obtain ⟨p,here,d,one,hard,missing,offer⟩ := asked a x b eq
  have owner : p ∈ select ⟨reg,pool,.gnu⟩ := by
    rcases here with h | h
    · exact keeps.1 p h
    · obtain ⟨a1,a2,e⟩ := List.append_of_mem h
      exact ih a1.length (by rw [← len,e]; simp) a1 p (a2 ++ x :: b) (by rw [eq,e]; simp) rfl
  have mine : p ∈ reg ++ xs := by
    rcases here with h | h
    · simp [h]
    · rw [eq]; simp [h]
  have mx : x ∈ xs := by rw [eq]; simp
  have xPool : x ∈ pool := by
    rcases t.keeps.2 x (by simp [mx]) with h | h
    · obtain ⟨y,row,hit⟩ := offer.answers
      exact (missing ⟨x,h,y,row,hit⟩).elim
    · exact h
  obtain ⟨q,mq,y,row,hit⟩ := done d (demands_of.mpr ⟨p,owner,one⟩) hard x (by simp [xPool]) offer
  have qx : q ∈ xs := (List.mem_append.mp (sound q mq)).resolve_left fun h => missing ⟨q,h,y,row,hit⟩
  exact agreed.once p mine d one hard missing x mx offer.answers q qx ⟨y,row,hit⟩ ▸ mq

/-! With two providers of a name, `Alone` fails, but the result still agrees
if the scan reaches the loaded one first. -/

private instance (d x) : Decidable (Answers d x) := by unfold Answers; infer_instance
private instance (live d) : Decidable (Served live d) := by unfold Served; infer_instance
private instance (mode d o) : Decidable (Offers mode d o) := by unfold Offers; infer_instance

private def file (slot : Nat) (defs uses : List Nat) : Object :=
  ⟨[],defs.map fun k => ⟨k,0,0,1,0,0,none⟩,[],some slot,[],[],[],uses.map fun k => ⟨k,false⟩,{}⟩

private def main := file 0 [] [1]
private def users := file 1 [1] [2]
private def near := file 2 [2] []
private def far := file 3 [2] []

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem two_providers : Agreed [main] [users,near,far] [users,near] ∧ ¬Agreed [main] [users,near,far] [users,far] ∧
    ¬Alone .gnu [main] [users,near,far] := by
  refine ⟨⟨by decide,by decide⟩,fun h => absurd h.first (by decide),fun h => ?_⟩
  have := h users (.pulled (.regular (List.mem_singleton.mpr rfl)) (d := ⟨main,⟨1,false⟩,false⟩) (by decide) rfl (by decide)
    (by decide) (by decide)) ⟨users,⟨2,false⟩,false⟩ (by decide) rfl (by decide) near (by decide) (by decide) far (by decide) (by decide)
  exact absurd this (by decide)

private def early := file 1 [2] []
private def wants := file 2 [1] [2]

/-- Two archives of a group are not one pool. GNU ld searches the first one
until it adds nothing, so a name goes to an earlier member of the same
archive. In one pool the scan would reach the second archive first. -/
theorem archives_apart : select ⟨[main],[early,wants],.gnu⟩ = [main,wants,early] ∧
    select ⟨[main],[early,wants,far],.gnu⟩ = [main,wants,far] := by
  constructor <;> decide

#print axioms Agreed.same
#print axioms archives_apart
#print axioms two_providers
end LinkResolve
