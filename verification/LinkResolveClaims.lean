import LinkResolveContest

/-! A queue that claims names. For each name that several archives have, Bald
keeps the first loaded member that has it, and whether the member was loaded
for that name. It reports a contested name if a reference would get another
provider and the visits may reach that one first. This is a run without such
a report. The steps follow `admits`, `claim_names` and `note_defined` in
`bald-resolve-extract-chosen`, compared by reading. -/
namespace LinkResolve

/-- A reference in the queue: the file that wants the name, the demand, and the provider. -/
structure Wait where
  user : Object
  demand : Demand
  provider : Object

/-- The member that has each name, and whether it was loaded for the name. -/
abbrev Owners := Nat → Option (Object × Bool)

/-- What is fixed before the queue starts. -/
structure Table where
  start : List Object
  reg : List Object
  units : List (List Shelf)
  place : Object → Place
  /-- Several archives have the name. -/
  several : Nat → Prop
  /-- The provider for a demand of a file. -/
  pick : Object → Demand → Object

def Has (o : Object) (d : Demand) : Prop := ∃ r ∈ o.defs, Answers d r

variable (t : Table)

/-- Member `o` is loaded: for each name that several archives have, the owner stays or `o` becomes it. -/
def Claimed (own : Owners) (o : Object) (next : Owners) : Prop :=
  ∀ k, next k = own k ∨ (own k = none ∧ ∃ c, next k = some (o,c) ∧ Provides k o)

/-- What the drain does with one name of a loaded member. -/
inductive Asks (live : List Object) (own : Owners) (o : Object) (d : Demand) : List Wait → Prop
  | absent : (∀ y, Lazy t.units y → ¬Offers .gnu d y) → Asks live own o d []
  /-- `note_defined` reports nothing. -/
  | defined : Served live d → (t.several d.ref.key → ∀ m c, own d.ref.key = some (m,c) →
      t.pick o d = m ∨ (t.place m).unit < (t.place o).unit) → Asks live own o d []
  | loaded : ¬Served live d → t.pick o d ∈ live → Asks live own o d []
  | queued : ¬Served live d → (∃ y, Lazy t.units y ∧ Offers .gnu d y) → Asks live own o d [⟨o,d,t.pick o d⟩]

inductive AsksAll (live : List Object) (own : Owners) (o : Object) : List Demand → List Wait → Prop
  | nil : AsksAll live own o [] []
  | cons {d ds ws more} : Asks t live own o d ws → AsksAll live own o ds more → AsksAll live own o (d :: ds) (ws ++ more)

inductive Claims : List Object → List Wait → Owners → List Object → Prop
  | done {live own} : Claims live [] own live
  | order {live queue again own result} : queue.Perm again → Claims live again own result → Claims live queue own result
  | drop {live w queue own result} : w.provider ∈ live → Claims live queue own result → Claims live (w :: queue) own result
  /-- The file comes after the archives with the name, and one of them has defined it. -/
  | late {live w queue own result} : w.user ∉ t.start → (t.place w.provider).unit < (t.place w.user).unit →
      Served live w.demand → Claims live queue own result → Claims live (w :: queue) own result
  /-- `admits` would also load the first provider on the command line beside
  an owner that was loaded for another name. It always reports that, because
  no owner is in an earlier unit than that provider. Otherwise it refuses, and reports nothing if the owner is in an
  earlier unit. -/
  | refuse {live w queue own result m c} : t.several w.demand.ref.key → own w.demand.ref.key = some (m,c) → m ≠ w.provider →
      (t.place m).unit < (t.place w.provider).unit → Claims live queue own result → Claims live (w :: queue) own result
  | load {live w queue own mid next more result} : w.provider ∉ live →
      (w.user ∈ t.start ∨ (t.place w.user).unit ≤ (t.place w.provider).unit) →
      (t.several w.demand.ref.key → (∀ m c, own w.demand.ref.key = some (m,c) → m = w.provider) ∧
        mid w.demand.ref.key = some (w.provider,true)) →
      (∀ k, (k ≠ w.demand.ref.key ∨ ¬t.several k) → mid k = own k) →
      Claimed mid w.provider next → (∀ k, t.several k → Provides k w.provider → next k ≠ none ∧
        ∀ m, mid k = some (m,true) → m = w.provider ∨ (t.place m).unit < (t.place w.provider).unit) →
      AsksAll t (live ++ [w.provider]) next w.provider ((demands .gnu [w.provider]).filter fun d => !d.ref.weak) more →
      Claims (live ++ [w.provider]) (queue ++ more) next result → Claims live (w :: queue) own result

/-- The table is that of the command, for names without a tentative definition. -/
structure Table.Right (xs : List Object) : Prop where
  distinct : (t.units.flatten.flatMap Shelf.rows).Nodup ∧ ∀ o ∈ t.start, o ∉ t.units.flatten.flatMap Shelf.rows
  named : ∀ o, o ∈ t.reg ↔ o ∈ t.start ∨ ∃ u ∈ t.units, ∃ b ∈ u, b.required = true ∧ o ∈ b.rows
  placed : ∀ (k : Nat) u (j : Nat) (b : Shelf) (r : Nat) o, t.units[k]? = some u → u[j]? = some b → b.rows[r]? = some o → t.place o = ⟨k,j,r⟩
  plain : ∀ p ∈ t.reg ++ xs, ∀ d ∈ demands .gnu [p], d.upgrade = false
  lone : ∀ u ∈ t.units, ∀ b ∈ u, b.required = false → ∀ p ∈ t.reg ++ xs, ∀ d ∈ demands .gnu [p], ∀ y ∈ b.rows, Offers .gnu d y →
    ∀ o ∈ b.rows, Offers .gnu d o → o = y
  early : ∀ p ∈ t.reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → Served t.reg d → ∃ g ∈ t.reg, (∃ x ∈ g.defs, Answers d x) ∧
    (g ∈ t.start ∨ ∀ y, Lazy t.units y → Offers .gnu d y → (t.place g).Lt (t.place y))
  /-- `ScanOrder::key` puts the provider first. -/
  sooner : ∀ p ∈ t.reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served t.reg d → ∀ y, Lazy t.units y → Offers .gnu d y →
    Lazy t.units (t.pick p d) ∧ Offers .gnu d (t.pick p d) ∧ (y = t.pick p d ∨
      (p ∈ t.start ∧ Sooner none (t.place (t.pick p d)) (t.place y)) ∨ (p ∉ t.start ∧ Sooner (some (t.place p)) (t.place (t.pick p d)) (t.place y)))
  /-- A name of one archive has one provider. -/
  single : ∀ p ∈ t.reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served t.reg d → ¬t.several d.ref.key → ∀ y, Lazy t.units y → Offers .gnu d y → y = t.pick p d

/-- What holds at each step. -/
private structure Inv (live : List Object) (queue : List Wait) (own : Owners) : Prop where
  starts : ∀ o ∈ t.reg, o ∈ live
  members : ∀ o ∈ live, o ∈ t.reg ∨ Lazy t.units o
  waits : ∀ w ∈ queue, w.user ∈ live ∧ w.demand ∈ demands .gnu [w.user] ∧ w.demand.ref.weak = false ∧ ¬Served t.reg w.demand ∧
    w.provider = t.pick w.user w.demand ∧ Lazy t.units w.provider ∧ Offers .gnu w.demand w.provider
  owned : ∀ k m c, t.several k → own k = some (m,c) → m ∈ live ∧ Lazy t.units m ∧ Provides k m
  owner : ∀ k, t.several k → ∀ o ∈ live, Lazy t.units o → Provides k o → own k ≠ none
  served : ∀ p ∈ live, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served t.reg d → (∃ y, Lazy t.units y ∧ Offers .gnu d y) →
    t.pick p d ∈ live ∨ (p ∉ t.start ∧ ∃ q ∈ live, Lazy t.units q ∧ Has q d ∧ (t.place q).unit < (t.place p).unit) ∨
      ∃ w ∈ queue, w.user = p ∧ w.demand = d

/-- What each member was loaded for. -/
private def Reasons (live : List Object) (own : Owners) : Prop :=
  ∃ xs, live = t.reg ++ xs ∧ ∀ a x b, xs = a ++ x :: b → ∃ p, (p ∈ t.reg ∨ p ∈ a) ∧ ∃ d ∈ demands .gnu [p], d.ref.weak = false ∧
    ¬Served t.reg d ∧ Offers .gnu d x ∧ t.pick p d = x ∧ (p ∈ t.start ∨ (t.place p).unit ≤ (t.place x).unit) ∧
      (∀ q ∈ xs, Has q d → q = x ∨ (t.place x).unit < (t.place q).unit) ∧
      (t.several d.ref.key → own d.ref.key = some (x,true))

variable {t}

private theorem has_offers {xs : List Object} (right : t.Right xs) {p : Object} (mp : p ∈ t.reg ++ xs) {d : Demand}
    (ask : d ∈ demands .gnu [p]) {o : Object} : Has o d ↔ Offers .gnu d o :=
  ⟨fun ⟨x,row,hit⟩ => ⟨.inl (by decide),x,row,hit,.inl (right.plain p mp d ask)⟩,fun h => h.answers⟩

private theorem provides_has {xs : List Object} (right : t.Right xs) {p : Object} (mp : p ∈ t.reg ++ xs) {d : Demand}
    (ask : d ∈ demands .gnu [p]) {o : Object} : Provides d.ref.key o ↔ Has o d :=
  ⟨fun ⟨x,row,key⟩ => ⟨x,row,key,.inl (right.plain p mp d ask)⟩,fun ⟨x,row,key,_⟩ => ⟨x,row,key⟩⟩

private theorem lazy_reg {xs : List Object} (right : t.Right xs) {o : Object} (z : Lazy t.units o) : o ∉ t.start := by
  obtain ⟨u,mu,b,mb,_,row⟩ := z
  exact fun s => right.distinct.2 o s (List.mem_flatMap.mpr ⟨b,List.mem_flatten.mpr ⟨u,mu,mb⟩,row⟩)

private theorem Claims.keeps {live queue own result} (c : Claims t live queue own result) : ∀ o ∈ live, o ∈ result := by
  induction c with
  | done => exact fun _ h => h
  | order _ _ ih | drop _ _ ih | late _ _ _ _ ih | refuse _ _ _ _ _ ih => exact ih
  | load _ _ _ _ _ _ _ _ ih => exact fun o h => ih o (by simp [h])

private theorem AsksAll.each {live own o ds more} (h : AsksAll t live own o ds more) :
    (∀ d ∈ ds, ∃ ws, Asks t live own o d ws ∧ ∀ w ∈ ws, w ∈ more) ∧ ∀ w ∈ more, ∃ d ∈ ds, ∃ ws, Asks t live own o d ws ∧ w ∈ ws := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    refine ⟨fun d m => ?_,fun w m => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,one,fun w h => by simp [h]⟩
      · obtain ⟨ws,a,b⟩ := ih.1 d m
        exact ⟨ws,a,fun w h => by simp [b w h]⟩
    · rcases List.mem_append.mp m with m | m
      · exact ⟨_,by simp,_,one,m⟩
      · obtain ⟨d,md,ws,a,b⟩ := ih.2 w m
        exact ⟨d,by simp [md],ws,a,b⟩

private theorem split_last {α} {xs a b : List α} {x y : α} (h : xs ++ [y] = a ++ x :: b) :
    (b = [] ∧ x = y ∧ a = xs) ∨ ∃ c, b = c ++ [y] ∧ xs = a ++ x :: c := by
  rcases List.eq_nil_or_concat b with rfl | ⟨c,z,rfl⟩
  · have := List.append_inj' h rfl
    exact .inl ⟨rfl,by simpa using this.2.symm,this.1.symm⟩
  · have h : xs ++ [y] = (a ++ x :: c) ++ [z] := by rw [h]; simp [List.concat_eq_append]
    have := List.append_inj' h rfl
    have e : y = z := by simpa using this.2
    exact .inr ⟨c,by simp [List.concat_eq_append,e],this.1⟩

private theorem runs {xs : List Object} (right : t.Right xs) {live queue own result} (c : Claims t live queue own result)
    (inside : ∀ o ∈ result, o ∈ t.reg ++ xs) (inv : Inv t live queue own) (why : Reasons t live own) :
    ∃ last, Inv t result [] last ∧ Reasons t result last := by
  induction c with
  | done => exact ⟨_,inv,why⟩
  | order same _ ih =>
    exact ih inside {inv with
      waits := fun w m => inv.waits w (same.mem_iff.mpr m)
      served := fun p hp d ask hard open_ any => (inv.served p hp d ask hard open_ any).imp id
        (Or.imp id fun ⟨w,m,e⟩ => ⟨w,same.mem_iff.mp m,e⟩)} why
  | @drop live w queue own result gone go ih =>
    refine ih inside {inv with
      waits := fun w m => inv.waits w (by simp [m])
      served := fun p hp d ask hard open_ any => ?_} why
    rcases inv.served p hp d ask hard open_ any with h | h | ⟨v,m,e1,e2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rcases List.mem_cons.mp m with rfl | m
      · have := (inv.waits v (by simp)).2.2.2.2.1
        rw [e1,e2] at this
        exact .inl (this ▸ gone)
      · exact .inr (.inr ⟨v,m,e1,e2⟩)
  | @late live w queue own result out back has go ih =>
    refine ih inside {inv with
      waits := fun w m => inv.waits w (by simp [m])
      served := fun p hp d ask hard open_ any => ?_} why
    rcases inv.served p hp d ask hard open_ any with h | h | ⟨v,m,e1,e2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rcases List.mem_cons.mp m with rfl | m
      · subst e1 e2
        have pick := (inv.waits v (by simp)).2.2.2.2.1
        have mp := inside _ (go.keeps _ hp)
        obtain ⟨q,mq,x,row,hit⟩ := has
        have z := (inv.members q mq).resolve_left fun r => open_ ⟨q,r,x,row,hit⟩
        refine .inr (.inl ⟨out,q,mq,z,⟨x,row,hit⟩,?_⟩)
        obtain ⟨_,_,order⟩ := right.sooner _ mp _ ask hard open_ q z ((has_offers right mp ask).mp ⟨x,row,hit⟩)
        rw [← pick] at order
        rcases order with e | ⟨s,_⟩ | ⟨_,o⟩
        · rw [e]; exact back
        · exact (out s).elim
        · simp only [Sooner,Place.Lt,Place.group] at o
          split at o <;> split at o <;> (try split at o) <;> (try split at o) <;> omega
      · exact .inr (.inr ⟨v,m,e1,e2⟩)
  | @refuse live w queue own result m c many owned other back go ih =>
    refine ih inside {inv with
      waits := fun w m => inv.waits w (by simp [m])
      served := fun p hp d ask hard open_ any => ?_} why
    rcases inv.served p hp d ask hard open_ any with h | h | ⟨v,mv,e1,e2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rcases List.mem_cons.mp mv with rfl | mv
      · subst e1 e2
        have pick := (inv.waits v (by simp)).2.2.2.2.1
        have mp := inside _ (go.keeps _ hp)
        obtain ⟨ml,z,has⟩ := inv.owned _ m c many owned
        have has := (provides_has right mp ask).mp has
        obtain ⟨_,_,order⟩ := right.sooner _ mp _ ask hard open_ m z ((has_offers right mp ask).mp has)
        rw [← pick] at order
        rcases order with e | ⟨_,o⟩ | ⟨out,o⟩
        · exact (other e).elim
        · simp only [Sooner,Place.Lt] at o; omega
        · refine .inr (.inl ⟨out,m,ml,z,has,?_⟩)
          simp only [Sooner,Place.Lt,Place.group] at o
          split at o <;> split at o <;> (try split at o) <;> (try split at o) <;> omega
      · exact .inr (.inr ⟨v,mv,e1,e2⟩)
  | @load live w queue own mid next more result fresh onward granted keep claimed claims asks go ih =>
    obtain ⟨user,wask,whard,wopen,wpick,wlazy,woffer⟩ := inv.waits w (by simp)
    have mu := inside _ (go.keeps _ (by simp [user]) : w.user ∈ result)
    have mx := inside _ (go.keeps _ (by simp) : w.provider ∈ result)
    have grow : ∀ o ∈ live, o ∈ live ++ [w.provider] := by simp +contextual
    have xHas := (has_offers right mu wask).mpr woffer
    have xKey := (provides_has right mu wask).mpr xHas
    -- An owner stays.
    have stays {k} (many : t.several k) {m c} (h : own k = some (m,c)) : k ≠ w.demand.ref.key ∧ mid k = some (m,c) ∧ next k = some (m,c) := by
      have other : k ≠ w.demand.ref.key := fun e => by
        subst e
        have := (granted many).1 m c h
        subst this
        exact fresh (inv.owned _ _ c many h).1
      have m1 := (keep k (.inl other)).trans h
      refine ⟨other,m1,?_⟩
      rcases claimed k with e | ⟨e,_⟩
      · rw [e,m1]
      · rw [m1] at e; cases e
    have owner : ∀ k, t.several k → ∀ o ∈ live ++ [w.provider], Lazy t.units o → Provides k o → next k ≠ none := by
      intro k many o ho z has
      rcases List.mem_append.mp ho with ho | ho
      · cases e : own k with
        | none => exact (inv.owner k many o ho z has e).elim
        | some mc => rw [(stays many e).2.2]; simp
      · cases List.mem_singleton.mp ho
        exact (claims k many has).1
    have owned : ∀ k m c, t.several k → next k = some (m,c) → m ∈ live ++ [w.provider] ∧ Lazy t.units m ∧ Provides k m := by
      intro k m c many h
      rcases claimed k with e | ⟨_,c',e,has⟩
      · by_cases key : k = w.demand.ref.key
        · subst key
          rw [e,(granted many).2] at h
          cases h
          exact ⟨by simp,wlazy,xKey⟩
        · rw [e,keep k (.inl key)] at h
          obtain ⟨a,b,c⟩ := inv.owned k m c many h
          exact ⟨grow m a,b,c⟩
      · rw [e] at h
        cases h
        exact ⟨by simp,wlazy,has⟩
    obtain ⟨each,from_⟩ := asks.each
    refine ih inside ⟨fun o h => grow o (inv.starts o h),fun o h => ?_,fun v m => ?_,owned,owner,fun p hp d ask hard open_ any => ?_⟩ ?_
    · rcases List.mem_append.mp h with h | h
      · exact inv.members o h
      · cases List.mem_singleton.mp h; exact .inr wlazy
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨a,rest⟩ := inv.waits v (by simp [m])
        exact ⟨grow _ a,rest⟩
      · obtain ⟨d,md,ws,one,mv⟩ := from_ v m
        obtain ⟨ask,hard⟩ : d ∈ demands .gnu [w.provider] ∧ d.ref.weak = false := by simpa using md
        cases one with
        | absent | defined | loaded => cases mv
        | queued open_ any =>
          cases List.mem_singleton.mp mv
          obtain ⟨y,z,offer⟩ := any
          obtain ⟨a,b,_⟩ := right.sooner _ mx d ask hard (fun h => open_ (h.mono fun o m => grow o (inv.starts o m))) y z offer
          exact ⟨by simp,ask,hard,fun h => open_ (h.mono fun o m => grow o (inv.starts o m)),rfl,a,b⟩
    · rcases List.mem_append.mp hp with hp | hp
      · rcases inv.served p hp d ask hard open_ any with h | ⟨a,q,mq,b⟩ | ⟨v,mv,e1,e2⟩
        · exact .inl (grow _ h)
        · exact .inr (.inl ⟨a,q,grow q mq,b⟩)
        · rcases List.mem_cons.mp mv with rfl | mv
          · rw [e1,e2] at wpick
            exact .inl (by rw [← wpick]; simp)
          · exact .inr (.inr ⟨v,by simp [mv],e1,e2⟩)
      · cases List.mem_singleton.mp hp
        obtain ⟨ws,one,sub⟩ := each d (by simp [ask,hard])
        cases one with
        | absent no => obtain ⟨y,z,offer⟩ := any; exact (no y z offer).elim
        | loaded _ h => exact .inl h
        | queued => exact .inr (.inr ⟨⟨w.provider,d,t.pick w.provider d⟩,
          List.mem_append_right _ (sub _ (List.mem_singleton.mpr rfl)),rfl,rfl⟩)
        | defined has said =>
          obtain ⟨q,mq,x,row,hit⟩ := has
          have z : Lazy t.units q := by
            rcases List.mem_append.mp mq with m | m
            · exact (inv.members q m).resolve_left fun r => open_ ⟨q,r,x,row,hit⟩
            · cases List.mem_singleton.mp m; exact wlazy
          have qHas : Has q d := ⟨x,row,hit⟩
          by_cases many : t.several d.ref.key
          · cases e : next d.ref.key with
            | none => exact (owner _ many q mq z ((provides_has right mx ask).mpr qHas) e).elim
            | some mc =>
              obtain ⟨m,c⟩ := mc
              obtain ⟨a,b,has⟩ := owned _ m c many e
              rcases said many m c e with same | far
              · exact .inl (same ▸ a)
              · exact .inr (.inl ⟨lazy_reg right wlazy,m,a,b,(provides_has right mx ask).mp has,far⟩)
          · exact .inl (right.single _ mx d ask hard open_ many q z ((has_offers right mx ask).mp qHas) ▸ mq)
    · obtain ⟨ys,eq,each⟩ := why
      refine ⟨ys ++ [w.provider],by rw [eq]; simp,fun a x b split => ?_⟩
      have old {q} (m : q ∈ ys) : q ∈ live := by rw [eq]; simp [m]
      rcases split_last split with ⟨rfl,rfl,rfl⟩ | ⟨c,rfl,e⟩
      · refine ⟨w.user,by rw [eq] at user; simpa using user,w.demand,wask,whard,wopen,woffer,wpick.symm,onward,fun q mq has => ?_,fun many => ?_⟩
        · rcases List.mem_append.mp mq with mq | mq
          · refine .inl ?_
            have z := (inv.members q (old mq)).resolve_left fun r => wopen ⟨q,r,has⟩
            by_cases many : t.several w.demand.ref.key
            · cases e : own w.demand.ref.key with
              | none => exact (inv.owner _ many q (old mq) z ((provides_has right mu wask).mpr has) e).elim
              | some mc => exact ((stays many e).1 rfl).elim
            · rw [wpick]; exact right.single _ mu _ wask whard wopen many q z ((has_offers right mu wask).mp has)
          · exact .inl (List.mem_singleton.mp mq)
        · rcases claimed w.demand.ref.key with e | ⟨e,_⟩
          · rw [e,(granted many).2]
          · rw [(granted many).2] at e; cases e
      · obtain ⟨p,owner_,d,ask,hard,open_,offer,pick,on,sole,own_⟩ := each a x c e
        have mp : p ∈ t.reg ++ xs := by
          refine inside p (go.keeps p (grow p ?_))
          rw [eq]
          rcases owner_ with h | h
          · simp [h]
          · rw [e]; simp [h]
        refine ⟨p,owner_,d,ask,hard,open_,offer,pick,on,fun q mq has => ?_,fun many => (stays many (own_ many)).2.2⟩
        rcases List.mem_append.mp mq with mq | mq
        · exact sole q mq has
        · cases List.mem_singleton.mp mq
          by_cases many : t.several d.ref.key
          · exact ((claims _ many ((provides_has right mp ask).mpr has)).2 x (stays many (own_ many)).2.1).imp Eq.symm id
          · exact .inl ((right.single p mp d ask hard open_ many _ wlazy ((has_offers right mp ask).mp has)).trans pick)

/-- If the queue starts with every open reference of the named files and no
name is contested, the loaded members meet the conditions of `Uncontested`. -/
theorem Claims.uncontested {xs : List Object} (right : t.Right xs) {queue : List Wait} {own : Owners}
    (c : Claims t t.reg queue own (t.reg ++ xs)) (empty : ∀ k, own k = none)
    (waits : ∀ w ∈ queue, w.user ∈ t.reg ∧ w.demand ∈ demands .gnu [w.user] ∧ w.demand.ref.weak = false ∧ ¬Served t.reg w.demand ∧
      w.provider = t.pick w.user w.demand ∧ Lazy t.units w.provider ∧ Offers .gnu w.demand w.provider)
    (covers : ∀ p ∈ t.reg, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served t.reg d → (∃ y, Lazy t.units y ∧ Offers .gnu d y) →
      ∃ w ∈ queue, w.user = p ∧ w.demand = d) : Uncontested t.start t.units t.reg xs t.place := by
  have lazy_out {o} (z : Lazy t.units o) : o ∉ t.reg := by
    intro m
    rcases (right.named o).mp m with s | ⟨v,mv,c,mc,kind,rc⟩
    · exact lazy_reg right z s
    · obtain ⟨u,mu,b,mb,kind',rb⟩ := z
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (List.mem_flatten.mpr ⟨v,mv,mc⟩)
      obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp (List.mem_flatten.mpr ⟨u,mu,mb⟩)
      have := same_shelf (start := t.start) right.distinct (List.getElem?_eq_some_iff.mpr ⟨hi,ei⟩) (List.getElem?_eq_some_iff.mpr ⟨hk,ek⟩) rc rb
      subst this
      rw [← ei,ek,kind'] at kind; cases kind
  obtain ⟨last,inv,ys,eq,each⟩ := runs right c (fun _ h => h)
    ⟨fun _ h => h,fun _ h => .inl h,waits,fun k m c _ h => (by rw [empty] at h; cases h),
      fun k _ o ho z _ => (lazy_out z ho).elim,fun p hp d ask hard open_ any => .inr (.inr (covers p hp d ask hard open_ any))⟩
    ⟨[],by simp,fun a x b h => by simp at h⟩
  cases List.append_cancel_left eq
  have source : ∀ x ∈ xs, Lazy t.units x := by
    intro x mx
    rcases inv.members x (by simp [mx]) with r | z
    · obtain ⟨a,b,e⟩ := List.append_of_mem mx
      obtain ⟨p,_,d,_,_,open_,offer,_⟩ := each a x b e
      exact (open_ ⟨x,r,offer.answers⟩).elim
    · exact z
  refine ⟨right.distinct,right.named,source,right.placed,right.plain,right.lone,right.early,fun p mp d ask hard open_ y z out offer => ?_,fun a x b e => ?_⟩
  · obtain ⟨pz,po,order⟩ := right.sooner p mp d ask hard open_ y z offer
    rcases inv.served p mp d ask hard open_ ⟨y,z,offer⟩ with h | ⟨s,q,mq,zq,has,far⟩ | ⟨w,m,_⟩
    · have mx := (List.mem_append.mp h).resolve_left (lazy_out pz)
      exact .inl ⟨_,mx,po,order.resolve_left fun e => out (e ▸ mx)⟩
    · exact .inr ⟨s,q,(List.mem_append.mp mq).resolve_left (lazy_out zq),has,far⟩
    · cases m
  · obtain ⟨p,owner,d,ask,hard,open_,offer,_,on,sole,_⟩ := each a x b e
    exact ⟨p,owner,d,ask,hard,open_,offer,on,sole⟩

/-- So GNU ld's visits load the same members. -/
theorem Claims.exact {xs : List Object} (right : t.Right xs) {queue : List Wait} {own : Owners}
    (c : Claims t t.reg queue own (t.reg ++ xs)) (empty : ∀ k, own k = none)
    (waits : ∀ w ∈ queue, w.user ∈ t.reg ∧ w.demand ∈ demands .gnu [w.user] ∧ w.demand.ref.weak = false ∧ ¬Served t.reg w.demand ∧
      w.provider = t.pick w.user w.demand ∧ Lazy t.units w.provider ∧ Offers .gnu w.demand w.provider)
    (covers : ∀ p ∈ t.reg, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served t.reg d → (∃ y, Lazy t.units y ∧ Offers .gnu d y) →
      ∃ w ∈ queue, w.user = p ∧ w.demand = d) {linked} (reference : Links t.start t.units linked) (o : Object) :
    o ∈ linked ↔ o ∈ t.reg ++ xs :=
  (c.uncontested right empty waits covers).agrees.exact reference o

/-! The conditions can hold for a name with two providers. -/

private def file (slot : Nat) (defs uses : List Nat) : Object :=
  ⟨[],defs.map fun k => ⟨k,0,0,1,0,0,none⟩,[],some slot,[],[],[],uses.map fun k => ⟨k,false⟩,{}⟩

private def main := file 0 [] [1]
private def near := file 1 [1] []
private def far := file 2 [1] []
private def want : Demand := ⟨main,⟨1,false⟩,false⟩
private def links : Table where
  start := []
  reg := [main]
  units := [[⟨true,[main]⟩],[⟨false,[near]⟩],[⟨false,[far]⟩]]
  place := fun o => ⟨o.fileSlot.getD 0,0,0⟩
  several := (· = 1)
  pick := fun _ _ => near

private theorem members {o : Object} (z : Lazy links.units o) : o = near ∨ o = far := by
  obtain ⟨u,mu,b,mb,kind,row⟩ := z
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at mu
  rcases mu with rfl | rfl | rfl <;> cases List.mem_singleton.mp mb
  · cases kind
  · exact .inl (List.mem_singleton.mp row)
  · exact .inr (List.mem_singleton.mp row)

private theorem only {p : Object} (mp : p ∈ links.reg ++ [near]) {d : Demand} (ask : d ∈ demands .gnu [p]) : p = main ∧ d = want :=
  (show ∀ p ∈ [main,near], ∀ d ∈ demands .gnu [p], p = main ∧ d = want by decide) p mp d ask

theorem links_right : links.Right [near] where
  distinct := by decide
  named := fun o => by simp [links]
  placed := fun k u j b r o hu hb hr => by
    match k,hu with
    | 0,hu | 1,hu | 2,hu =>
      cases hu
      match j,hb with
      | 0,hb =>
        cases hb
        match r,hr with
        | 0,hr => cases hr; rfl
        | r+1,hr => simp at hr
      | j+1,hb => simp at hb
    | k+3,hu => simp [links] at hu
  plain := fun p mp d ask => by rw [(only mp ask).2]; rfl
  lone := fun u mu b mb kind p mp d ask y my _ o ho _ => by
    simp only [links,List.mem_cons,List.not_mem_nil,or_false] at mu
    rcases mu with rfl | rfl | rfl <;> cases List.mem_singleton.mp mb <;>
      rw [List.mem_singleton.mp my,List.mem_singleton.mp ho]
  early := fun p mp d ask _ served => by
    obtain ⟨g,mg,x,row,_⟩ := served
    cases List.mem_singleton.mp mg
    cases row
  sooner := fun p mp d ask _ _ y z _ => by
    obtain ⟨rfl,rfl⟩ := only mp ask
    refine ⟨⟨_,List.mem_cons_of_mem _ (.head _),_,.head _,rfl,.head _⟩,⟨.inl (by decide),_,.head _,⟨rfl,.inl rfl⟩,.inl rfl⟩,?_⟩
    exact (members z).imp id fun e => .inr ⟨by simp [links],by rw [e]; simp [Sooner,Place.group,Place.Lt,links,main,near,far,file]⟩
  single := fun p mp d ask _ _ one => (one (by rw [(only mp ask).2]; rfl)).elim

theorem links_claim : Claims links links.reg [⟨main,want,near⟩] (fun _ => none) (links.reg ++ [near]) := by
  let own : Owners := fun k => if k = 1 then some (near,true) else none
  refine .load (mid := own) (next := own) (more := []) (by decide) (.inr (by decide)) (fun _ => ⟨by simp,rfl⟩) (fun k h => ?_)
    (fun _ => .inl rfl) (fun k many _ => ?_) .nil .done
  · have : k ≠ 1 := h.elim id id
    simp [own,this]
  · cases many
    exact ⟨by simp [own],fun m h => by cases h; exact .inl rfl⟩

#print axioms links_right
#print axioms links_claim
#print axioms Claims.uncontested
#print axioms Claims.exact
end LinkResolve
