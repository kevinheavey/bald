import LinkResolveAgreed

/-! Several archives. GNU ld searches one archive after another, and goes
through a group again until a whole pass adds nothing. A linker that loads
members in its own order can compare its result with that order of visits. -/
namespace LinkResolve

/-- A named file, or an archive. -/
structure Shelf where
  required : Bool
  rows : List Object

/-- One archive: the members that are open are all behind one of `xs`. -/
private def Clears (xs live rest : List Object) : Prop :=
  ∀ d ∈ demands .gnu live, d.ref.weak = false → ¬Served live d → ∀ y ∈ rest, y ∉ xs → Offers .gnu d y →
    ∃ o ∈ xs, o ∈ rest ∧ Offers .gnu d o ∧ [o,y].Sublist rest

open Classical in
private theorem within {pool xs : List Object} (once : pool.Nodup) {live rest result : List Object}
    {start : List Object} (own : ∀ p ∈ xs, p ∈ pool → ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served start d →
      ∀ y ∈ pool, y ∉ xs → Offers .gnu d y → ∃ o ∈ xs, Offers .gnu d o ∧ [o,y].Sublist (remainder .gnu pool p))
    (t : Trace .gnu live rest result) (starts : ∀ o ∈ start, o ∈ live) (left : Left pool live rest)
    (clears : Clears xs live rest) : ∀ o ∈ result, o ∈ live ∨ o ∈ xs := by
  generalize mode_ : ArchiveMode.gnu = mode at t
  induction t with
  | stop => exact fun _ h => .inl h
  | @step live rest o result pull _ ih =>
    subst mode_
    obtain ⟨front,back,rfl,⟨d,ask,ok⟩,idle⟩ := pull.split
    have nodup : (front ++ o :: back).Nodup := by
      obtain ⟨a,b,eq,e⟩ := left
      rw [e]
      exact ((List.perm_append_comm.nodup_iff).mp (eq ▸ once)).filter _
    have fresh : o ∉ front := fun m => (List.nodup_append.mp nodup).2.2 o m o (by simp) rfl
    have member : o ∈ xs := by
      refine Classical.byContradiction fun out => ?_
      obtain ⟨p,mem,_,offer,place⟩ := clears d ask ok.1 ok.2.1 o (by simp) out ok.2.2
      have same : p ≠ o := fun h => out (h ▸ mem)
      have here : p ∉ front := fun m => idle p m d ask ⟨ok.1,ok.2.1,offer⟩
      exact (List.nodup_cons.mp (List.nodup_append.mp nodup).2.1).1 ((pair_split place here same).2.subset (by simp))
    obtain ⟨left',inPool,turn⟩ := left.step once
    rw [remainder_at fresh] at ih
    have next := ih (fun x m => by simp [starts x m]) left' (fun e ask' hard open_ y my out offer => by
      obtain ⟨p,owner,one⟩ := demands_of.mp ask'
      have missing : ¬Served live e := fun h => open_ (h.mono (by simp +contextual))
      rcases List.mem_append.mp owner with old | new
      · have my' : y ∈ front ++ o :: back := by
          rcases List.mem_append.mp my with m | m <;> simp [m]
        obtain ⟨q,mq,inq,offq,place⟩ := clears e (demands_of.mpr ⟨p,old,one⟩) hard missing y my' out offer
        have here : q ∉ front := fun m => idle q m e (demands_of.mpr ⟨p,old,one⟩) ⟨hard,missing,offq⟩
        have other : q ≠ o := fun h => by
          obtain ⟨x,row,hit⟩ := offq.answers
          exact open_ ⟨q,by simp [h],x,row,hit⟩
        obtain ⟨inBack,sub⟩ := pair_split place here other
        exact ⟨q,mq,by simp [inBack],offq,sub.trans (List.sublist_append_left _ _)⟩
      · cases List.mem_singleton.mp new
        rw [turn] at my
        obtain ⟨my,yout⟩ := List.mem_filter.mp my
        have yPool : y ∈ pool := List.mem_of_mem_erase ((remainder_perm .gnu pool o).subset my)
        obtain ⟨q,mq,offq,place⟩ := own o member inPool e one hard (fun h => missing (h.mono starts)) y yPool out offer
        have qout : q ∉ live ++ [o] := fun m => by
          obtain ⟨x,row,hit⟩ := offq.answers
          exact open_ ⟨q,m,x,row,hit⟩
        have sub : [q,y].Sublist (back ++ front) := by
          rw [turn]
          have := place.filter (fun x => decide (x ∉ live ++ [o]))
          rwa [List.filter_eq_self.mpr (by
            intro x m
            rcases List.mem_cons.mp m with rfl | m
            · simpa using qout
            · cases List.mem_singleton.mp m; exact yout)] at this
        exact ⟨q,mq,sub.subset (by simp),offq,sub⟩)
    intro x m
    rcases next x m with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl h
      · exact .inr (List.mem_singleton.mp h ▸ member)
    · exact .inr h

/-! ## Passes over a group -/

open Classical in
/-- What reading one shelf adds. Named files are read in the first pass only. -/
noncomputable def look (first : Bool) (live : List Object) (b : Shelf) : List Object :=
  if b.required then (if first then live ++ b.rows else live) else select ⟨live,b.rows.filter (· ∉ live),.gnu⟩

noncomputable def round (first : Bool) (live : List Object) (bs : List Shelf) : List Object := bs.foldl (look first) live

section
variable (start : List Object) (bs : List Shelf) (xs : List Object)

/-- Shelf `k` is visited between the time that `p` is loaded and the next visit of shelf `j`. -/
def Between (p : Object) (k j : Nat) : Prop :=
  (p ∈ start ∧ k < j) ∨ ∃ (i : Nat) (c : Shelf), bs[i]? = some c ∧ p ∈ c.rows ∧ if i < j then i ≤ k ∧ k < j else i ≤ k ∨ k < j

/-- A loaded file: from before the group, named in it, or a member. -/
def Loaded (p : Object) : Prop := p ∈ start ∨ ∃ (i : Nat) (c : Shelf), bs[i]? = some c ∧ p ∈ c.rows ∧ (c.required = true ∨ p ∈ xs)

/-- A file that the group names on the shelf of `p` or before it has the name. -/
def Before (p : Object) (d : Demand) : Prop :=
  ∃ (i : Nat) (e : Shelf) (k : Nat) (c : Shelf), bs[i]? = some e ∧ p ∈ e.rows ∧ bs[k]? = some c ∧ k ≤ i ∧ c.required = true ∧ ∃ o ∈ c.rows, ∃ x ∈ o.defs, Answers d x

/-- The members `xs` agree with the visits. Whenever a member that was not
loaded has a name that a loaded file wants, the visits reach another
provider first. And each member was loaded for a name that no other loaded
file has. -/
structure Fits : Prop where
  distinct : (bs.flatMap Shelf.rows).Nodup ∧ ∀ o ∈ start, o ∉ bs.flatMap Shelf.rows
  source : ∀ x ∈ xs, ∃ b ∈ bs, b.required = false ∧ x ∈ b.rows
  /-- For a name of a member of the same archive, the search goes on behind it. -/
  own : ∀ b ∈ bs, b.required = false → ∀ p ∈ xs, p ∈ b.rows → ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served start d →
    ∀ y ∈ b.rows, y ∉ xs → Offers .gnu d y → Before bs p d ∨ ∃ o ∈ xs, Offers .gnu d o ∧ [o,y].Sublist (remainder .gnu b.rows p)
  /-- Otherwise the provider is on a shelf that is visited before, or in front in the same archive. -/
  other : ∀ p, Loaded start bs xs p → ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served start d →
    ∀ j b, bs[j]? = some b → b.required = false → p ∉ b.rows → ∀ y ∈ b.rows, y ∉ xs → Offers .gnu d y →
      Before bs p d ∨ (∃ k c, bs[k]? = some c ∧ Between start bs p k j ∧ ∃ o ∈ c.rows, Offers .gnu d o ∧ (c.required = true ∨ o ∈ xs)) ∨
        ∃ o ∈ xs, Offers .gnu d o ∧ [o,y].Sublist b.rows
  asked : ∀ a x b, xs = a ++ x :: b → ∃ p, (p ∈ start ∨ (∃ c : Shelf, c ∈ bs ∧ c.required = true ∧ p ∈ c.rows) ∨ p ∈ a) ∧
    ∃ d ∈ demands .gnu [p], d.ref.weak = false ∧ ¬Served start d ∧ Offers .gnu d x ∧
      ∀ q, Loaded start bs xs q → (∃ r ∈ q.defs, Answers d r) → q = x

/-- What holds just before the visit of shelf `j`. -/
private structure Visit (j : Nat) (live : List Object) : Prop where
  starts : ∀ o ∈ start, o ∈ live
  inside : ∀ o ∈ live, Loaded start bs xs o
  named : ∀ k b, bs[k]? = some b → b.required = true → (k < j ∨ ∃ i c p, bs[i]? = some c ∧ p ∈ c.rows ∧ p ∈ live ∧ j ≤ i) →
    ∀ o ∈ b.rows, o ∈ live
  swept : ∀ p ∈ live, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served live d → ∀ k b, bs[k]? = some b →
    b.required = false → Between start bs p k j → ∀ y ∈ b.rows, y ∉ live → ¬Offers .gnu d y
end

section
variable {start : List Object} {bs : List Shelf} {xs : List Object}

theorem same_shelf (once : (bs.flatMap Shelf.rows).Nodup ∧ ∀ o ∈ start, o ∉ bs.flatMap Shelf.rows) {i k : Nat} {b c : Shelf} {o : Object}
    (hb : bs[i]? = some b) (hc : bs[k]? = some c) (ob : o ∈ b.rows) (oc : o ∈ c.rows) : i = k := by
  have flat := once.1
  have apart := (List.pairwise_flatMap.mp flat).2
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hk,ek⟩ := List.getElem?_eq_some_iff.mp hc
  rcases Nat.lt_trichotomy i k with h | h | h
  · exact (List.pairwise_iff_getElem.mp apart i k hi hk h o (by rw [ei]; exact ob) o (by rw [ek]; exact oc) rfl).elim
  · exact h
  · exact (List.pairwise_iff_getElem.mp apart k i hk hi h o (by rw [ek]; exact oc) o (by rw [ei]; exact ob) rfl).elim

private theorem not_start (once : (bs.flatMap Shelf.rows).Nodup ∧ ∀ o ∈ start, o ∉ bs.flatMap Shelf.rows) {i : Nat} {b : Shelf} {o : Object}
    (hb : bs[i]? = some b) (ob : o ∈ b.rows) : o ∉ start := fun h =>
  once.2 o h (List.mem_flatMap.mpr ⟨b,List.mem_of_getElem? hb,ob⟩)

/-- One more shelf changes nothing for the files from before, except at that shelf. -/
private theorem Between.back {p : Object} {k j : Nat} (h : Between start bs p k (j+1)) (other : k ≠ j) : Between start bs p k j := by
  rcases h with ⟨m,h⟩ | ⟨i,c,hc,m,h⟩
  · exact .inl ⟨m,by omega⟩
  · refine .inr ⟨i,c,hc,m,?_⟩
    split at h <;> split <;> omega

open Classical in
private theorem Visit.step (fits : Fits start bs xs) {j : Nat} {live : List Object} {b : Shelf} (at_ : bs[j]? = some b)
    {first : Bool} (read : first = false → b.required = true → ∀ o ∈ b.rows, o ∈ live) (v : Visit start bs xs j live) :
    Visit start bs xs (j+1) (look first live b) ∧ (∀ o ∈ live, o ∈ look first live b) := by
  have inB := List.mem_of_getElem? at_
  cases kind : b.required with
  | true =>
    -- The rows of a named file are in the new list in both passes.
    obtain ⟨more,eq,sub,all⟩ : ∃ more, look first live b = live ++ more ∧ (∀ o ∈ more, o ∈ b.rows) ∧ ∀ o ∈ b.rows, o ∈ live ++ more := by
      cases first with
      | true => exact ⟨b.rows,by simp [look,kind],fun _ h => h,fun o h => by simp [h]⟩
      | false => exact ⟨[],by simp [look,kind],by simp,fun o h => by simp [read rfl kind o h]⟩
    rw [eq]
    have grow : ∀ o ∈ live, o ∈ live ++ more := by simp +contextual
    refine ⟨⟨fun o h => grow o (v.starts o h),fun o h => ?_,fun k c hc rc when o ho => ?_,
      fun p hp d ask hard open_ k c hc rc bet y my out => ?_⟩,grow⟩
    · rcases List.mem_append.mp h with h | h
      · exact v.inside o h
      · exact Or.inr ⟨j,b,at_,sub o h,.inl kind⟩
    · by_cases here : k = j
      · subst here; rw [at_] at hc; cases hc; exact all o ho
      · refine grow o (v.named k c hc rc ?_ o ho)
        rcases when with h | ⟨i,e,p,he,pe,hp,h⟩
        · exact .inl (by omega)
        · refine .inr ⟨i,e,p,he,pe,?_,by omega⟩
          refine (List.mem_append.mp hp).resolve_right fun m => ?_
          have := same_shelf fits.distinct at_ he (sub p m) pe
          omega
    · have lazy_ : k ≠ j := fun h => by subst h; rw [at_] at hc; cases hc; rw [kind] at rc; cases rc
      rcases List.mem_append.mp hp with hp | hp
      · exact v.swept p hp d ask hard (fun h => open_ (h.mono grow)) k c hc rc (bet.back lazy_) y my (fun h => out (grow y h))
      · -- A new file has seen nothing but its own shelf.
        rcases bet with ⟨m,_⟩ | ⟨i,e,he,m,h⟩
        · exact (not_start fits.distinct at_ (sub p hp) m).elim
        · have := same_shelf fits.distinct at_ he (sub p hp) m
          split at h <;> omega
  | false =>
    have eq : look first live b = select ⟨live,b.rows.filter (· ∉ live),.gnu⟩ := by simp [look,kind]
    have trace : Trace .gnu live (b.rows.filter (· ∉ live)) (look first live b) := by
      rw [eq]; exact (select_exact ⟨live,b.rows.filter (· ∉ live),.gnu⟩ _).mp rfl
    obtain ⟨grow,source⟩ := trace.run.keeps
    have settled := trace.run.settled
    have nodup : b.rows.Nodup := (List.pairwise_flatMap.mp fits.distinct.1).1 b inB
    have known {p d} (mp : p ∈ live ∨ p ∈ b.rows) (early : Before bs p d) : Served live d := by
      obtain ⟨i,e,k,c,he,pe,hc,le,rc,o,ho,x,row,hit⟩ := early
      refine ⟨o,v.named k c hc rc ?_ o ho,x,row,hit⟩
      rcases Nat.lt_or_ge k j with h | h
      · exact .inl h
      · rcases mp with mp | mp
        · exact .inr ⟨i,e,p,he,pe,mp,by omega⟩
        · have := same_shelf fits.distinct at_ he mp pe
          subst this
          have : k = j := by omega
          subst this
          rw [at_] at hc; cases hc; rw [kind] at rc; cases rc
    have only := within nodup (start := live) (fun p mp row d ask hard open_ y my out offer =>
        (fits.own b inB kind p mp row d ask hard (fun h => open_ (h.mono v.starts)) y my out offer).resolve_left
          fun early => open_ (known (.inr row) early)) trace (fun _ h => h) ⟨[],b.rows,rfl,by simp⟩
      (fun d ask hard open_ y my out offer => by
        obtain ⟨p,owner,one⟩ := demands_of.mp ask
        obtain ⟨my,yout⟩ := List.mem_filter.mp my
        have yout : y ∉ live := by simpa using yout
        by_cases mine : p ∈ b.rows
        · exact (v.swept p owner d one hard open_ j b at_ kind (.inr ⟨j,b,at_,mine,by simp⟩) y my yout offer).elim
        have unserved {o} (offer : Offers .gnu d o) : o ∉ live := fun m => by
          obtain ⟨x,row,hit⟩ := offer.answers
          exact open_ ⟨o,m,x,row,hit⟩
        rcases fits.other p (v.inside p owner) d one hard (fun h => open_ (h.mono v.starts)) j b at_ kind mine y my out offer with
          early | ⟨k,c,hc,bet,o,ho,offo,which⟩ | ⟨o,mo,offo,place⟩
        · exact (open_ (known (.inl owner) early)).elim
        · cases rc : c.required with
          | true =>
            refine (unserved offo (v.named k c hc rc ?_ o ho)).elim
            rcases bet with ⟨_,h⟩ | ⟨i,e,he,m,h⟩
            · exact .inl h
            · split at h
              · exact .inl h.2
              · exact .inr ⟨i,e,p,he,m,owner,by omega⟩
          | false => exact (v.swept p owner d one hard open_ k c hc rc bet o ho (unserved offo) offo).elim
        · have sub : [o,y].Sublist (b.rows.filter (· ∉ live)) := by
            have := place.filter (fun x => decide (x ∉ live))
            rwa [List.filter_eq_self.mpr (by
              intro x m
              rcases List.mem_cons.mp m with rfl | m
              · simpa using unserved offo
              · cases List.mem_singleton.mp m; simpa using yout)] at this
          exact ⟨o,mo,sub.subset (by simp),offo,sub⟩)
    have mine : ∀ o ∈ look first live b, o ∈ live ∨ o ∈ b.rows := fun o h => (source o h).imp id fun h => (List.mem_filter.mp h).1
    refine ⟨⟨fun o h => grow o (v.starts o h),fun o h => ?_,fun k c hc rc when o ho => ?_,
      fun p hp d ask hard open_ k c hc rc bet y my out => ?_⟩,grow⟩
    · rcases mine o h with m | m
      · exact v.inside o m
      · rcases only o h with h | h
        · exact v.inside o h
        · exact Or.inr ⟨j,b,at_,m,.inr h⟩
    · have other : k ≠ j := fun h => by subst h; rw [at_] at hc; cases hc; rw [kind] at rc; cases rc
      refine grow o (v.named k c hc rc ?_ o ho)
      rcases when with h | ⟨i,e,p,he,pe,hp,h⟩
      · exact .inl (by omega)
      · refine .inr ⟨i,e,p,he,pe,?_,by omega⟩
        refine (mine p hp).resolve_right fun m => ?_
        have := same_shelf fits.distinct at_ he m pe
        omega
    · by_cases here : k = j
      · subst here
        rw [at_] at hc
        cases hc
        have fresh : y ∉ live := fun h => out (grow y h)
        exact fun offer => open_ (settled d (demands_of.mpr ⟨p,hp,ask⟩) hard y (by simp [my,fresh]) offer)
      · rcases mine p hp with old | new
        · exact v.swept p old d ask hard (fun h => open_ (h.mono grow)) k c hc rc (bet.back here) y my (fun h => out (grow y h))
        · rcases bet with ⟨m,_⟩ | ⟨i,e,he,m,h⟩
          · exact (not_start fits.distinct at_ new m).elim
          · have := same_shelf fits.distinct at_ he new m
            split at h <;> omega

/-- A whole pass. -/
private theorem Visit.pass (fits : Fits start bs xs) {first : Bool} (todo : List Shelf) :
    ∀ (done : List Shelf) (live : List Object), bs = done ++ todo → Visit start bs xs done.length live →
      (first = false → ∀ b : Shelf, b ∈ bs → b.required = true → ∀ o ∈ b.rows, o ∈ live) →
      Visit start bs xs bs.length (round first live todo) ∧ ∀ o ∈ live, o ∈ round first live todo := by
  induction todo with
  | nil => exact fun done live eq v _ => ⟨by simpa [round,eq] using v,fun _ h => h⟩
  | cons b todo ih =>
    intro done live eq v read
    have at_ : bs[done.length]? = some b := by rw [eq]; simp
    obtain ⟨next,grow⟩ := v.step fits at_ (fun f r => read f b (by rw [eq]; simp) r)
    obtain ⟨last,more⟩ := ih (done ++ [b]) (look first live b) (by rw [eq]; simp) (by simpa using next)
      (fun f c m r o ho => grow o (read f c m r o ho))
    exact ⟨last,fun o h => more o (grow o h)⟩

private theorem Visit.begin (fits : Fits start bs xs) : Visit start bs xs 0 start := by
  refine ⟨fun _ h => h,fun _ h => Or.inl h,fun k b hb rb when o ho => ?_,fun p hp d ask hard open_ k b hb rb bet => ?_⟩
  · rcases when with h | ⟨i,c,p,hc,pc,hp,_⟩
    · omega
    · exact (not_start fits.distinct hc pc hp).elim
  · rcases bet with ⟨_,h⟩ | ⟨i,c,hc,m,_⟩
    · omega
    · exact (not_start fits.distinct hc m hp).elim

/-- After a pass every named file is read, and the next pass starts. -/
private theorem Visit.again {live : List Object} (v : Visit start bs xs bs.length live) :
    Visit start bs xs 0 live ∧ ∀ b : Shelf, b ∈ bs → b.required = true → ∀ o ∈ b.rows, o ∈ live := by
  have read : ∀ (k : Nat) (b : Shelf), bs[k]? = some b → b.required = true → ∀ o ∈ b.rows, o ∈ live := fun k b hb rb o ho =>
    v.named k b hb rb (.inl (List.getElem?_eq_some_iff.mp hb).1) o ho
  refine ⟨⟨v.starts,v.inside,fun k b hb rb _ => read k b hb rb,fun p hp d ask hard open_ k b hb rb bet => ?_⟩,fun b m => ?_⟩
  · refine v.swept p hp d ask hard open_ k b hb rb ?_
    have kin := (List.getElem?_eq_some_iff.mp hb).1
    rcases bet with ⟨_,h⟩ | ⟨i,c,hc,m,h⟩
    · omega
    · have := (List.getElem?_eq_some_iff.mp hc).1
      exact .inr ⟨i,c,hc,m,by split at h <;> split <;> omega⟩
  · obtain ⟨k,h,e⟩ := List.mem_iff_getElem.mp m
    exact read k b (List.getElem?_eq_some_iff.mpr ⟨h,e⟩)

/-- The passes over a group until one adds nothing. -/
inductive Passes (bs : List Shelf) : Bool → List Object → List Object → Prop
  | stop {first live} : round first live bs = live → Passes bs first live live
  | more {first live result} : Passes bs false (round first live bs) result → Passes bs first live result

private theorem Passes.visit (fits : Fits start bs xs) {first live result} (t : Passes bs first live result)
    (v : Visit start bs xs 0 live) (read : first = false → ∀ b : Shelf, b ∈ bs → b.required = true → ∀ o ∈ b.rows, o ∈ live) :
    Visit start bs xs 0 result ∧ (∀ b : Shelf, b ∈ bs → b.required = true → ∀ o ∈ b.rows, o ∈ result) ∧
      ∃ first, round first result bs = result := by
  induction t with
  | @stop first live same =>
    obtain ⟨last,_⟩ := v.pass fits (first := first) bs [] live rfl read
    rw [same] at last
    exact ⟨v,last.again.2,first,same⟩
  | more _ ih =>
    have last := (v.pass fits bs [] _ rfl read).1.again
    exact ih last.1 fun _ => last.2

open Classical in
private theorem look_ok (first : Bool) (live : List Object) (b : Shelf) : (∀ o ∈ live, o ∈ look first live b) ∧
    (b.required = false → ∀ p ∈ live, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ∀ y ∈ b.rows, Offers .gnu d y →
      Served (look first live b) d) := by
  cases kind : b.required with
  | true => cases first <;> simp +contextual [look,kind]
  | false =>
    have trace : Trace .gnu live (b.rows.filter (· ∉ live)) (look first live b) := by
      simp only [look,kind]
      exact (select_exact ⟨live,b.rows.filter (· ∉ live),.gnu⟩ _).mp rfl
    have grow := trace.run.keeps.1
    refine ⟨grow,fun _ p hp d ask hard y my offer => ?_⟩
    by_cases have_ : y ∈ live
    · obtain ⟨x,row,hit⟩ := offer.answers
      exact ⟨y,grow y have_,x,row,hit⟩
    · exact trace.run.settled d (demands_of.mpr ⟨p,grow p hp,ask⟩) hard y (by simp [my,have_]) offer

private theorem round_ok (first : Bool) (bs : List Shelf) : ∀ live, (∀ o ∈ live, o ∈ round first live bs) ∧
    ∀ b ∈ bs, b.required = false → ∀ p ∈ live, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ∀ y ∈ b.rows, Offers .gnu d y →
      Served (round first live bs) d := by
  induction bs with
  | nil => exact fun live => ⟨fun _ h => h,by simp⟩
  | cons c bs ih =>
    intro live
    obtain ⟨grow,done⟩ := look_ok first live c
    obtain ⟨more,rest⟩ := ih (look first live c)
    refine ⟨fun o h => more o (grow o h),fun b m kind p hp d ask hard y my offer => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact (done kind p hp d ask hard y my offer).mono more
    · exact rest b m kind p (grow p hp) d ask hard y my offer

theorem look_grows (first : Bool) (live : List Object) (b : Shelf) : ∀ o ∈ live, o ∈ look first live b := (look_ok first live b).1

theorem round_grows (first : Bool) (live : List Object) (bs : List Shelf) : ∀ o ∈ live, o ∈ round first live bs :=
  (round_ok first bs live).1

theorem round_prefix (first : Bool) (bs : List Shelf) : ∀ live, ∃ more, round first live bs = live ++ more := by
  classical
  induction bs with
  | nil => exact fun live => ⟨[],by simp [round]⟩
  | cons b bs ih =>
    intro live
    obtain ⟨xs,one⟩ : ∃ xs, look first live b = live ++ xs := by
      unfold look
      split
      · split
        · exact ⟨_,rfl⟩
        · exact ⟨[],by simp⟩
      · obtain ⟨xs,eq,_⟩ := ((select_exact ⟨live,b.rows.filter (· ∉ live),.gnu⟩ _).mp rfl).run.asked
        exact ⟨xs,eq⟩
    obtain ⟨ys,two⟩ := ih (look first live b)
    refine ⟨xs ++ ys,?_⟩
    rw [← List.append_assoc,← one]
    exact two

/-- A search of a settled pool adds nothing. -/
theorem select_settled {live pool : List Object} (done : Settled .gnu live pool) : select ⟨live,pool,.gnu⟩ = live :=
  (select_exact ⟨live,pool,.gnu⟩ live).mpr (.stop done)

theorem Passes.prefix_ {first live result} (t : Passes bs first live result) : ∃ more, result = live ++ more := by
  induction t with
  | stop => exact ⟨[],by simp⟩
  | @more first live _ _ ih =>
    obtain ⟨xs,one⟩ := round_prefix first bs live
    obtain ⟨ys,two⟩ := ih
    exact ⟨xs ++ ys,by rw [two,one,List.append_assoc]⟩

/-- When the passes end, no member of the group serves an open demand. -/
theorem Passes.settled {first live result} (t : Passes bs first live result) :
    ∀ b ∈ bs, b.required = false → ∀ d ∈ demands .gnu result, d.ref.weak = false → ∀ y ∈ b.rows, Offers .gnu d y →
      Served result d := by
  induction t with
  | @stop first live same =>
    intro b m kind d ask hard y my offer
    obtain ⟨p,hp,one⟩ := demands_of.mp ask
    have := (round_ok first bs live).2 b m kind p hp d one hard y my offer
    rwa [same] at this
  | more _ ih => exact ih

/-- The passes load the members that fit the order of the visits, and no others. -/
theorem Passes.exact (fits : Fits start bs xs) {result} (t : Passes bs true start result) (o : Object) :
    o ∈ result ↔ Loaded start bs xs o := by
  obtain ⟨v,read,_⟩ := t.visit fits (Visit.begin fits) (by simp)
  refine ⟨v.inside o,fun h => ?_⟩
  rcases h with h | ⟨i,c,hc,m,kind | mx⟩
  · exact v.starts o h
  · exact read c (List.mem_of_getElem? hc) kind o m
  suffices all : ∀ n, ∀ a x b, xs = a ++ x :: b → a.length = n → x ∈ result by
    obtain ⟨a,b,eq⟩ := List.append_of_mem mx
    exact all _ a o b eq rfl
  intro n
  induction n using Nat.strongRecOn with | _ n ih =>
  intro a x b eq len
  obtain ⟨p,owner,d,ask,hard,_,offer,sole⟩ := fits.asked a x b eq
  have hp : p ∈ result := by
    rcases owner with h | ⟨c,hc,rc,h⟩ | h
    · exact v.starts p h
    · exact read c hc rc p h
    · obtain ⟨a1,a2,e⟩ := List.append_of_mem h
      exact ih a1.length (by rw [← len,e]; simp) a1 p (a2 ++ x :: b) (by rw [eq,e]; simp) rfl
  obtain ⟨c,hc,rc,row⟩ := fits.source x (by rw [eq]; simp)
  obtain ⟨q,mq,y,hy,hit⟩ := t.settled c hc rc d (demands_of.mpr ⟨p,hp,ask⟩) hard x row offer
  exact sole q (v.inside q mq) ⟨y,hy,hit⟩ ▸ mq

/-- The files from before the group matter only as a set. -/
theorem Fits.same {other : List Object} (fits : Fits start bs xs) (same : ∀ o, o ∈ start ↔ o ∈ other) : Fits other bs xs := by
  have served {d} : Served other d ↔ Served start d :=
    ⟨fun h => h.mono fun o m => (same o).mpr m,fun h => h.mono fun o m => (same o).mp m⟩
  have loaded {p} : Loaded other bs xs p ↔ Loaded start bs xs p := or_congr (same p).symm .rfl
  have between {p k j} : Between other bs p k j ↔ Between start bs p k j := or_congr (and_congr (same p).symm .rfl) .rfl
  refine ⟨⟨fits.distinct.1,fun o m => fits.distinct.2 o ((same o).mpr m)⟩,fits.source,?_,?_,?_⟩
  · intro b m kind p mp row d ask hard open_
    exact fits.own b m kind p mp row d ask hard (fun h => open_ (served.mpr h))
  · intro p hp d ask hard open_ j b hb kind out y my notIn offer
    refine (fits.other p (loaded.mp hp) d ask hard (fun h => open_ (served.mpr h)) j b hb kind out y my notIn offer).imp id (Or.imp ?_ id)
    exact fun ⟨k,c,hc,bet,rest⟩ => ⟨k,c,hc,between.mpr bet,rest⟩
  · intro a x b eq
    obtain ⟨p,owner,d,ask,hard,open_,offer,sole⟩ := fits.asked a x b eq
    exact ⟨p,owner.imp (same p).mp id,d,ask,hard,fun h => open_ (served.mp h),offer,fun q hq => sole q (loaded.mp hq)⟩

/-! ## A command

Each group, and each file or archive outside of a group, is one unit. A
linker finishes one before it starts the next. -/

inductive Links : List Object → List (List Shelf) → List Object → Prop
  | done {live} : Links live [] live
  | unit {live u us mid result} : Passes u true live mid → Links mid us result → Links live (u :: us) result

/-- What is loaded of some units: the named files, and the members `xs`. -/
def Kept (xs : List Object) (us : List (List Shelf)) (o : Object) : Prop :=
  ∃ u ∈ us, ∃ b ∈ u, o ∈ b.rows ∧ (b.required = true ∨ o ∈ xs)

/-- The members `xs` of a command agree with the order of GNU ld's visits.
`reg` has all named files. -/
structure Agrees (start : List Object) (us : List (List Shelf)) (reg xs : List Object) : Prop where
  distinct : (us.flatten.flatMap Shelf.rows).Nodup ∧ ∀ o ∈ start, o ∉ us.flatten.flatMap Shelf.rows
  named : ∀ o, o ∈ reg ↔ o ∈ start ∨ ∃ u ∈ us, ∃ b ∈ u, b.required = true ∧ o ∈ b.rows
  source : ∀ x ∈ xs, ∃ u ∈ us, ∃ b ∈ u, b.required = false ∧ x ∈ b.rows
  /-- Each member was loaded for a name that the named files leave open. The
  file that wants it is not in a later unit. No other loaded member has the
  name, except in a later unit. -/
  asked : ∀ a x b, xs = a ++ x :: b → ∃ p, (p ∈ reg ∨ p ∈ a) ∧ ∃ d ∈ demands .gnu [p], d.ref.weak = false ∧
    ¬Served reg d ∧ Offers .gnu d x ∧ ∀ done u todo, us = done ++ u :: todo → (∃ c ∈ u, x ∈ c.rows) →
      (p ∈ start ∨ Kept xs (done ++ [u]) p) ∧ ∀ q ∈ xs, Kept xs (done ++ [u]) q → (∃ r ∈ q.defs, Answers d r) → q = x
  /-- `Fits.own` and `Fits.other` for each unit, after the units before it. -/
  visits : ∀ done u todo, us = done ++ u :: todo → ∀ live, (∀ o, o ∈ live ↔ o ∈ start ∨ Kept xs done o) →
    (∀ b ∈ u, b.required = false → ∀ p ∈ xs, p ∈ b.rows → ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served live d →
      ∀ y ∈ b.rows, y ∉ xs → Offers .gnu d y →
        Before u p d ∨ ∃ o ∈ xs, o ∈ b.rows ∧ Offers .gnu d o ∧ [o,y].Sublist (remainder .gnu b.rows p)) ∧
    ∀ p, Loaded live u xs p → ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served live d →
      ∀ j b, u[j]? = some b → b.required = false → p ∉ b.rows → ∀ y ∈ b.rows, y ∉ xs → Offers .gnu d y →
        Before u p d ∨ (∃ k c, u[k]? = some c ∧ Between live u p k j ∧ ∃ o ∈ c.rows, Offers .gnu d o ∧ (c.required = true ∨ o ∈ xs)) ∨
          ∃ o ∈ xs, Offers .gnu d o ∧ [o,y].Sublist b.rows

open Classical in
/-- If a linker loaded `xs` in any order, and they agree with the visits,
then GNU ld loads the same. -/
theorem Agrees.exact {us : List (List Shelf)} {reg : List Object} (agrees : Agrees start us reg xs) {result} (t : Links start us result) (o : Object) :
    o ∈ result ↔ o ∈ reg ++ xs := by
  have all : o ∈ reg ++ xs ↔ o ∈ start ∨ Kept xs us o := by
    rw [List.mem_append,agrees.named]
    constructor
    · rintro ((h | ⟨u,m,b,n,r,h⟩) | h)
      · exact .inl h
      · exact .inr ⟨u,m,b,n,h,.inl r⟩
      · obtain ⟨u,m,b,n,_,row⟩ := agrees.source o h
        exact .inr ⟨u,m,b,n,row,.inr h⟩
    · rintro (h | ⟨u,m,b,n,h,r | r⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨u,m,b,n,r,h⟩)
      · exact .inr r
  rw [all]
  suffices steps : ∀ todo done live, us = done ++ todo → (∀ o, o ∈ live ↔ o ∈ start ∨ Kept xs done o) →
      Links live todo result → ∀ o, o ∈ result ↔ o ∈ start ∨ Kept xs us o from
    steps us [] start rfl (fun o => by simp [Kept]) t o
  intro todo
  induction todo with
  | nil =>
    intro done live eq so run
    cases run
    simpa [eq] using so
  | cons u todo ih =>
    intro done live eq so run
    cases run with
    | @unit _ _ _ mid _ passes rest =>
    -- The rows of this unit are apart from those before it.
    have flat : us.flatten.flatMap Shelf.rows = (done.flatten.flatMap Shelf.rows ++ u.flatMap Shelf.rows) ++ todo.flatten.flatMap Shelf.rows := by
      rw [eq]; simp
    have nodup := agrees.distinct.1
    rw [flat] at nodup
    obtain ⟨front,_,_⟩ := List.nodup_append.mp nodup
    obtain ⟨_,mine,apart⟩ := List.nodup_append.mp front
    have rowIn {b : Shelf} {o : Object} (m : b ∈ u) (h : o ∈ b.rows) : o ∈ u.flatMap Shelf.rows := List.mem_flatMap.mpr ⟨b,m,h⟩
    have before {o} (h : o ∈ start ∨ Kept xs done o) : o ∉ u.flatMap Shelf.rows := by
      intro m
      rcases h with h | ⟨v,mv,b,mb,row,_⟩
      · exact agrees.distinct.2 o h (by rw [flat]; simp only [List.mem_append]; exact .inl (.inr m))
      · exact apart o (List.mem_flatMap.mpr ⟨b,List.mem_flatten.mpr ⟨v,mv,mb⟩,row⟩) o m rfl
    let ys := xs.filter fun o => decide (o ∈ u.flatMap Shelf.rows)
    have ys_mem {o} : o ∈ ys ↔ o ∈ xs ∧ o ∈ u.flatMap Shelf.rows := by simp only [ys,List.mem_filter,decide_eq_true_eq]
    have loaded {p} : Loaded live u ys p ↔ Loaded live u xs p := by
      refine or_congr .rfl ⟨?_,?_⟩ <;> rintro ⟨i,c,hc,row,k⟩ <;> refine ⟨i,c,hc,row,k.imp id ?_⟩
      · exact fun h => (ys_mem.mp h).1
      · exact fun h => ys_mem.mpr ⟨h,rowIn (List.mem_of_getElem? hc) row⟩
    have whole {p} (h : Loaded live u xs p) : p ∈ reg ++ xs := by
      have um : u ∈ us := by rw [eq]; simp
      rcases h with h | ⟨i,c,hc,row,k | k⟩
      · rcases (so p).mp h with h | ⟨v,mv,b,mb,row,k | k⟩
        · exact List.mem_append_left _ ((agrees.named p).mpr (.inl h))
        · exact List.mem_append_left _ ((agrees.named p).mpr (.inr ⟨v,by rw [eq]; simp [mv],b,mb,k,row⟩))
        · exact List.mem_append_right _ k
      · exact List.mem_append_left _ ((agrees.named p).mpr (.inr ⟨u,um,c,List.mem_of_getElem? hc,k,row⟩))
      · exact List.mem_append_right _ k
    have one {b c : Shelf} {v : List Shelf} {o : Object} (mb : b ∈ u) (rb : o ∈ b.rows) (mv : v ∈ us) (mc : c ∈ v)
        (rc : o ∈ c.rows) : c = b := by
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (List.mem_flatten.mpr ⟨u,by rw [eq]; simp,mb⟩ : b ∈ us.flatten)
      obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp (List.mem_flatten.mpr ⟨v,mv,mc⟩ : c ∈ us.flatten)
      have := same_shelf (start := start) agrees.distinct (List.getElem?_eq_some_iff.mpr ⟨hi,ei⟩) (List.getElem?_eq_some_iff.mpr ⟨hk,ek⟩) rb rc
      subst this
      rw [← ei,ek]
    obtain ⟨own,other⟩ := agrees.visits done u todo eq live so
    have fits : Fits live u ys := by
      refine ⟨⟨mine,fun o h => before ((so o).mp h)⟩,?_,?_,?_,?_⟩
      · intro x h
        obtain ⟨mx,row⟩ := ys_mem.mp h
        obtain ⟨b,mb,row⟩ := List.mem_flatMap.mp row
        refine ⟨b,mb,?_,row⟩
        obtain ⟨v,mv,c,mc,kind,rc⟩ := agrees.source x mx
        exact one mb row mv mc rc ▸ kind
      · intro b mb kind p mp row d ask hard open_ y my out offer
        rcases own b mb kind p (ys_mem.mp mp).1 row d ask hard open_ y my
          (fun h => out (ys_mem.mpr ⟨h,rowIn mb my⟩)) offer with early | ⟨o,mo,ro,offo,place⟩
        · exact .inl early
        exact .inr ⟨o,ys_mem.mpr ⟨mo,rowIn mb ro⟩,offo,place⟩
      · intro p hp d ask hard open_ j b hb kind out y my notIn offer
        rcases other p (loaded.mp hp) d ask hard open_ j b hb kind out y my
          (fun h => notIn (ys_mem.mpr ⟨h,rowIn (List.mem_of_getElem? hb) my⟩)) offer with early | ⟨k,c,hc,bet,o,ro,offo,w⟩ | ⟨o,mo,offo,place⟩
        · exact .inl early
        · exact .inr (.inl ⟨k,c,hc,bet,o,ro,offo,w.imp id fun h => ys_mem.mpr ⟨h,rowIn (List.mem_of_getElem? hc) ro⟩⟩)
        · exact .inr (.inr ⟨o,ys_mem.mpr ⟨mo,rowIn (List.mem_of_getElem? hb) (place.subset (by simp))⟩,offo,place⟩)
      · intro a x b split
        obtain ⟨l,r,e,fl,fr⟩ := List.filter_eq_append_iff.mp split
        obtain ⟨skip,rest_,rfl,idle,keep,fr⟩ := List.filter_eq_cons_iff.mp fr
        have mx : x ∈ xs := by rw [e]; simp
        have row : x ∈ u.flatMap Shelf.rows := by simpa using keep
        obtain ⟨c,mc,rx⟩ := List.mem_flatMap.mp row
        obtain ⟨p,owner,d,ask,hard,open_,offer,rest'⟩ := agrees.asked (l ++ skip) x rest_ (by rw [e]; simp)
        obtain ⟨onward,alone⟩ := rest' done u todo eq ⟨c,mc,rx⟩
        have sole {q} (mq : Loaded live u xs q) (hit : ∃ r ∈ q.defs, Answers d r) : q = x := by
          rcases List.mem_append.mp (whole mq) with h | h
          · exact (open_ ⟨q,h,hit⟩).elim
          · refine alone q h ?_ hit
            rcases mq with m | ⟨i,b,hb,row,w⟩
            · rcases (so q).mp m with m | ⟨v,mv,r⟩
              · exact (open_ ⟨q,(agrees.named q).mpr (.inl m),hit⟩).elim
              · exact ⟨v,by simp [mv],r⟩
            · exact ⟨u,by simp,b,List.mem_of_getElem? hb,row,w⟩
        refine ⟨p,?_,d,ask,hard,fun ⟨q,mq,hit⟩ => ?_,offer,fun q hq hit => sole (loaded.mp hq) hit⟩
        · have place : p ∈ live ∨ ∃ b ∈ u, p ∈ b.rows ∧ (b.required = true ∨ p ∈ xs) := by
            rcases onward with h | ⟨v,mv,b,mb,rp,w⟩
            · exact .inl ((so p).mpr (.inl h))
            · rcases List.mem_append.mp mv with mv | mv
              · exact .inl ((so p).mpr (.inr ⟨v,mv,b,mb,rp,w⟩))
              · cases List.mem_singleton.mp mv; exact .inr ⟨b,mb,rp,w⟩
          rcases place with h | ⟨b,mb,rp,w | w⟩
          · exact .inl h
          · exact .inr (.inl ⟨b,mb,w,rp⟩)
          · refine .inr (.inr ?_)
            have inU : p ∈ u.flatMap Shelf.rows := rowIn mb rp
            rcases owner with h | h
            · -- A named file is not a member.
              obtain ⟨v,mv,c,mc,kind,rc⟩ := agrees.source p w
              rcases (agrees.named p).mp h with h | ⟨v',mv',c',mc',kind',rc'⟩
              · exact (before (.inl h) inU).elim
              · rw [one mb rp mv mc rc] at kind
                rw [one mb rp mv' mc' rc',kind] at kind'
                cases kind'
            · rcases List.mem_append.mp h with h | h
              · rw [← fl]; exact List.mem_filter.mpr ⟨h,by simpa using inU⟩
              · exact (idle p h (by simpa using inU)).elim
        · have := sole (.inl mq) hit
          subst this
          exact before ((so q).mp mq) row
    have next := passes.exact fits
    refine ih (done ++ [u]) mid (by rw [eq]; simp) (fun o => ?_) rest
    rw [next,loaded]
    constructor
    · rintro (h | ⟨i,c,hc,row,k⟩)
      · exact ((so o).mp h).imp id fun ⟨v,mv,r⟩ => ⟨v,by simp [mv],r⟩
      · exact .inr ⟨u,by simp,c,List.mem_of_getElem? hc,row,k⟩
    · rintro (h | ⟨v,mv,c,mc,row,k⟩)
      · exact .inl ((so o).mpr (.inl h))
      · rcases List.mem_append.mp mv with mv | mv
        · exact .inl ((so o).mpr (.inr ⟨v,mv,c,mc,row,k⟩))
        · cases List.mem_singleton.mp mv
          obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp mc
          exact .inr ⟨i,c,List.getElem?_eq_some_iff.mpr ⟨hi,ei⟩,row,k⟩

/-! In this group the first archive has the wanted member behind the one that
it needs, and the second archive has the same name again. The result is that
of GNU ld, not that of one pool (`archives_apart`). -/

private instance (d x) : Decidable (Answers d x) := by unfold Answers; infer_instance
private instance (live d) : Decidable (Served live d) := by unfold Served; infer_instance
private instance (mode d o) : Decidable (Offers mode d o) := by unfold Offers; infer_instance

private def file (slot : Nat) (defs uses : List Nat) : Object :=
  ⟨[],defs.map fun k => ⟨k,0,0,1,0,0,none⟩,[],some slot,[],[],[],uses.map fun k => ⟨k,false⟩,{}⟩

private def main := file 0 [] [1]
private def early := file 1 [2] []
private def wants := file 2 [1] [2]
private def far := file 3 [2] []
private def group : List Shelf := [⟨false,[early,wants]⟩,⟨false,[far]⟩]

private theorem loaded {o : Object} (h : Loaded [main] group [wants,early] o) : o ∈ [main,wants,early] := by
  rcases h with h | ⟨i,c,hc,m,k | k⟩
  · simp at h; simp [h]
  · match i,hc with
    | 0,hc => cases hc; cases k
    | 1,hc => cases hc; cases k
    | i+2,hc => simp [group] at hc
  · simp at k; simp [k]

theorem group_fits : Fits [main] group [wants,early] where
  distinct := by decide
  source := by decide
  own := fun b m kind p mp row d ask hard open_ y my out offer => .inr (by revert b p d y; decide)
  other := fun p hp d ask hard open_ j b hb kind out y my notIn offer => by
    have := loaded hp
    match j,hb with
    | 0,hb => cases hb; exact (notIn (by simpa [or_comm] using my)).elim
    | 1,hb =>
      cases hb
      cases List.mem_singleton.mp my
      have asks : ∀ p ∈ [main,wants,early], ∀ d ∈ demands .gnu [p], Offers .gnu d far → p = wants ∧ Offers .gnu d early := by decide
      obtain ⟨rfl,serves⟩ := asks p this d ask offer
      exact .inr (.inl ⟨0,_,rfl,.inr ⟨0,_,rfl,by simp,by simp⟩,early,by simp,serves,.inr (by simp)⟩)
    | j+2,hb => simp [group] at hb
  asked := fun a x b eq => by
    match a,eq with
    | [],eq =>
      cases eq
      refine ⟨main,by simp,⟨main,⟨1,false⟩,false⟩,by decide,rfl,by decide,by decide,fun q hq hit =>
        (show ∀ q ∈ [main,wants,early], (∃ r ∈ q.defs, Answers ⟨main,⟨1,false⟩,false⟩ r) → q = wants by decide) q (loaded hq) hit⟩
    | [_],eq =>
      cases eq
      refine ⟨wants,by simp,⟨wants,⟨2,false⟩,false⟩,by decide,rfl,by decide,by decide,fun q hq hit =>
        (show ∀ q ∈ [main,wants,early], (∃ r ∈ q.defs, Answers ⟨wants,⟨2,false⟩,false⟩ r) → q = early by decide) q (loaded hq) hit⟩
    | _ :: _ :: a,eq => simp at eq

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The same as a command: the named file, and then the group. -/
theorem command_agrees : Agrees [] [[⟨true,[main]⟩],group] [main] [wants,early] where
  distinct := by decide
  named := fun o => by simp [group]
  source := by decide
  asked := fun a x b eq => by
    obtain ⟨p,owner,d,ask,hard,open_,offer,sole⟩ := group_fits.asked a x b eq
    refine ⟨p,?_,d,ask,hard,open_,offer,fun done u todo eq' row => ?_⟩
    · rcases owner with h | ⟨c,m,k,_⟩ | h
      · exact .inl h
      · simp [group] at m; rcases m with rfl | rfl <;> cases k
      · exact .inr h
    · have mx : x ∈ [wants,early] := by rw [eq]; simp
      have shelf {q} (m : q ∈ [wants,early]) : ∃ b ∈ group, q ∈ b.rows :=
        ⟨⟨false,[early,wants]⟩,by simp [group],by simpa [or_comm] using m⟩
      match done,eq' with
      | [],eq' =>
        cases eq'
        exact (show ∀ x ∈ [wants,early], ¬∃ b ∈ [(⟨true,[main]⟩ : Shelf)], x ∈ b.rows by decide) x mx row |>.elim
      | [_],eq' =>
        cases eq'
        refine ⟨.inr ?_,fun q m _ hit => sole q (.inr ⟨0,_,rfl,by simpa [or_comm] using m,.inr m⟩) hit⟩
        have inXs {q} (m : q ∈ [wants,early]) : Kept [wants,early] ([[⟨true,[main]⟩]] ++ [group]) q := by
          obtain ⟨b,mb,rb⟩ := shelf m
          exact ⟨group,by simp,b,mb,rb,.inr m⟩
        rcases owner with h | ⟨c,m,k,_⟩ | h
        · exact ⟨_,by simp; exact .inl rfl,_,List.mem_singleton.mpr rfl,h,.inl rfl⟩
        · simp [group] at m; rcases m with rfl | rfl <;> cases k
        · exact inXs (by rw [eq]; simp [h])
      | _ :: _ :: a,eq' => simp at eq'
  visits := fun done u todo eq live so => by
    match done,eq with
    | [],eq =>
      cases eq
      refine ⟨by simp,fun p _ d _ _ _ j b hb kind => ?_⟩
      match j,hb with
      | 0,hb => cases hb; cases kind
      | j+1,hb => simp at hb
    | [_],eq =>
      cases eq
      have fits := group_fits.same (other := live) fun o => by rw [so]; simp [Kept]
      refine ⟨fun b m kind p mp row d ask hard open_ y my out offer => ?_,fits.other⟩
      refine (fits.own b m kind p mp row d ask hard open_ y my out offer).imp id fun ⟨o,mo,offo,place⟩ => ?_
      exact ⟨o,mo,List.mem_of_mem_erase ((remainder_perm .gnu b.rows p).subset (place.subset (by simp))),offo,place⟩
    | _ :: _ :: a,eq => simp at eq

#print axioms command_agrees
#print axioms Passes.exact
#print axioms Agrees.exact
#print axioms group_fits
end
end LinkResolve
