import MachoNameChosen
import MachoNamesFit
import MachoLinkChosen

/-! Bald's tables say the right thing about each name before its aliases (`MachoNamesFit.Right`), if they hold what `choice_is` and `all_is` say. -/
open CoreLink MachoLink MachoLink.Meaning MachoLink.Bald
open MachoNameChoice (Def Rows)
open MachoNameChosen (Stand chosen_same)
namespace MachoNamesRight

/-- Whether a symbol is defined in a section, or as a number. -/
def placed (s : Symbol) : Bool := match s.location with | .absolute | .inside _ => true | _ => false

/-- Symbol `j` of file `i`, in the order of reading, is a definition for other files. -/
def Defines (read : List ObjectFile) (i j : Nat) (s : Symbol) : Prop := ∃ f, read[i]? = some f ∧ f.symbols[j]? = some s ∧ s.external = true ∧ placed s = true

/-- What a definition stands for. -/
def sense (d : Def) (s : Symbol) : Sense := if s.location = .absolute then .number s.value else .place d.object s.value

/-- **Bald's definitions are those of the files.** `at_ i j` is the one that Bald has for symbol `j` of file `i`. Files of the linker's own are not among its objects. -/
structure Listed (x : Selected) (read : List ObjectFile) (to_ : Nat → Nat) (id : String → Nat) (ds : List Def) (at_ : Nat → Nat → Def) : Prop where
  into : ∀ i j s, Defines read i j s → (x.object (to_ i)).isSome = true → at_ i j ∈ ds ∧ (at_ i j).named = id s.name ∧ ((at_ i j).strong = true ↔ s.weak = false) ∧
    x.object (to_ i) = some (at_ i j).object
  onto : ∀ d ∈ ds, ∃ i j s, Defines read i j s ∧ (x.object (to_ i)).isSome = true ∧ at_ i j = d
  order : ∀ i j s i' j' s', Defines read i j s → Defines read i' j' s' → (x.object (to_ i)).isSome = true → (x.object (to_ i')).isSome = true →
    (i < i' ∨ i = i' ∧ j < j') → (at_ i j).place < (at_ i' j').place

/-! ## The definitions of a name in the claim -/

theorem offer_is {f : ObjectFile} {o : Offer Claim} : o ∈ f.defines.offers ↔ ∃ s c, f.symbols[o.symbol]? = some s ∧ s.claim = some c ∧ o = ⟨s.name,o.symbol,c⟩ := by
  unfold ObjectFile.defines ObjectFile.summary
  simp only [Array.mem_filterMap,Array.mem_mapIdx,id]
  constructor
  · rintro ⟨_,⟨i,lt,rfl⟩,h⟩
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨f.symbols[i],c,by simp,hc,rfl⟩
  · rintro ⟨s,c,hs,hc,eq⟩
    obtain ⟨lt,at_⟩ := Array.getElem?_eq_some_iff.mp hs
    exact ⟨some o,⟨o.symbol,lt,by rw [at_,hc]; simp only [Option.map_some]; rw [← eq]⟩,rfl⟩

theorem offered_is {read : List ObjectFile} {n : String} {i : Nat} {o : Offer Claim} : (i,o) ∈ offersOf (read.map (·.defines)) n ↔
    ∃ f s c, read[i]? = some f ∧ f.symbols[o.symbol]? = some s ∧ s.claim = some c ∧ s.name = n ∧ o = ⟨n,o.symbol,c⟩ := by
  rw [mem_offersOf]
  constructor
  · rintro ⟨d,hd,ho,rfl⟩
    rw [List.getElem?_map] at hd
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨s,c,hs,hc,eq⟩ := offer_is.mp ho
    have : o.name = s.name := congrArg Offer.name eq
    exact ⟨f,s,c,hf,hs,hc,this.symm,by rw [this]; exact eq⟩
  · rintro ⟨f,s,c,hf,hs,hc,rfl,eq⟩
    exact ⟨f.defines,by rw [List.getElem?_map,hf]; rfl,offer_is.mpr ⟨s,c,hs,hc,eq⟩,congrArg Offer.name eq⟩

/-- They come in the order of the files, and of the symbols in each. -/
theorem offers_sorted (read : List ObjectFile) (n : String) :
    (offersOf (read.map (·.defines)) n).Pairwise fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.symbol < b.2.symbol := by
  have own : ∀ f : ObjectFile, f.defines.offers.toList.Pairwise fun a b => a.symbol < b.symbol := by
    intro f
    unfold ObjectFile.defines ObjectFile.summary
    rw [Array.toList_filterMap]
    refine List.Pairwise.filterMap _ (R := fun a b : Option (Offer Claim) => ∀ x ∈ a, ∀ y ∈ b, x.symbol < y.symbol) (fun a b h x hx y hy => h x hx y hy) ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt x hx y hy
    simp only [Array.getElem_toList,Array.getElem_mapIdx,Option.mem_def,Option.map_eq_some_iff] at hx hy
    obtain ⟨_,_,rfl⟩ := hx
    obtain ⟨_,_,rfl⟩ := hy
    exact lt
  unfold offersOf
  rw [List.pairwise_flatMap]
  constructor
  · rintro ⟨d,i⟩ hd
    have hd := List.mk_mem_zipIdx_iff_getElem?.mp hd
    rw [List.getElem?_map] at hd
    obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp hd
    rw [List.pairwise_map]
    exact ((own f).filter _).imp fun h => .inr ⟨rfl,h⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt a ha b hb
    simp only [List.getElem_zipIdx,Nat.zero_add,List.mem_map] at ha hb
    obtain ⟨_,_,rfl⟩ := ha
    obtain ⟨_,_,rfl⟩ := hb
    exact .inl lt

theorem winner_mem {J : Join Claim} {n : String} : ∀ {es : List (Nat × Offer Claim)} {a c : Option (Choice Claim)}, es.foldlM (contest J n) a = .ok c → ∀ x, c = some x →
    a = some x ∨ (∃ y, a = some y ∧ x.file = y.file ∧ x.symbol = y.symbol) ∨ ∃ e ∈ es, x.file = e.1 ∧ x.symbol = e.2.symbol := by
  intro es
  induction es with
  | nil => intro a c ok x h; cases ok; exact .inl h
  | cons e es ih =>
    intro a c ok x h
    obtain ⟨b,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    have step : ∀ y, b = some y → (∃ z, a = some z ∧ y.file = z.file ∧ y.symbol = z.symbol) ∨ y.file = e.1 ∧ y.symbol = e.2.symbol := by
      intro y hy
      unfold contest at one
      split at one
      · cases one; cases hy; exact .inr ⟨rfl,rfl⟩
      · split at one
        · cases one
        · rename_i z _ r _ _
          cases one; cases hy
          cases r
          · exact .inl ⟨z,rfl,rfl,rfl⟩
          · exact .inr ⟨rfl,rfl⟩
    have at_ : (∃ y, b = some y ∧ x.file = y.file ∧ x.symbol = y.symbol) ∨ ∃ e ∈ es, x.file = e.1 ∧ x.symbol = e.2.symbol := by
      rcases ih ok x h with h | h | h
      · exact .inl ⟨x,h,rfl,rfl⟩
      · exact .inl h
      · exact .inr h
    rcases at_ with ⟨y,hy,f,s⟩ | ⟨e',he,r⟩
    · rcases step y hy with ⟨z,hz,f',s'⟩ | ⟨f',s'⟩
      · exact .inr (.inl ⟨z,hz,f.trans f',s.trans s'⟩)
      · exact .inr (.inr ⟨e,List.mem_cons_self,f.trans f',s.trans s'⟩)
    · exact .inr (.inr ⟨e',List.mem_cons_of_mem _ he,r⟩)

/-! ## The tables -/

/-- **What Bald's tables hold before its aliases,** by `choice_is` for definitions and `all_is` for tentative storage. An alias may have replaced a weak definition of its name, so these names don't count. -/
structure Tables {κ : Type} (f : String → κ) (x : Selected) (l : Link) (read : List ObjectFile) (to_ : Nat → Nat) (id : String → Nat) (ds : List Def) (at_ : Nat → Nat → Def)
    (start : κ → Option Sense) : Prop where
  /-- The definition with the least key. With `-dead_strip`, a number that nothing kept refers to is taken out. -/
  definitions : ∀ n, l.job.resolved.aliased n = none → (∃ d ∈ ds, d.named = id n) → ∃ b ∈ ds, b.named = id n ∧ (∀ e ∈ ds, e.named = id n → b.key ≤ e.key) ∧
    ∀ i j s, Defines read i j s → (x.object (to_ i)).isSome = true → at_ i j = b → x.dropped n ∨ start (f n) = some (sense b s)
  commons : ∀ n, l.job.resolved.aliased n = none → (¬∃ d ∈ ds, d.named = id n) → l.job.resolved.home (.global n) = .common n → x.dropped n ∨ start (f n) = some (.common n)
  /-- Names that no file defines: the Mach header, and what libraries have. -/
  others : ∀ n, l.job.resolved.aliased n = none → l.job.resolved.chosen n = none → l.job.resolved.home (.global n) ≠ .missing →
    x.dropped n ∨ ∃ h, start (f n) = some h ∧ h.Is x l (l.job.resolved.home (.global n))
  /-- Names that only the linker's own files define: calls that pass on a selector. -/
  made : ∀ n c, l.job.resolved.aliased n = none → l.job.resolved.chosen n = some c → x.object c.file = none → l.job.resolved.home (.global n) ≠ .missing →
    x.dropped n ∨ ∃ h, start (f n) = some h ∧ h.Is x l (l.job.resolved.home (.global n))

theorem claim_is {s : Symbol} {c : Claim} (h : s.claim = some c) : s.external = true ∧
    ((placed s = true ∧ c.rank < 2 ∧ (c.rank = 0 ↔ s.weak = false)) ∨ (∃ n a, s.location = .common n a) ∧ c.rank = 2 ∨ ∃ t, s.location = .alias t) := by
  unfold Symbol.claim at h
  cases e : s.external with
  | false => simp [e] at h
  | true =>
    refine ⟨rfl,?_⟩
    simp only [e,Bool.not_true,Bool.false_eq_true,ite_false] at h
    cases loc : s.location with
    | undefined => simp [loc] at h
    | «alias» t => exact .inr (.inr ⟨t,rfl⟩)
    | common n a => simp only [loc,Option.some.injEq] at h; subst h; exact .inr (.inl ⟨⟨n,a,rfl⟩,rfl⟩)
    | absolute => simp only [loc,Option.some.injEq] at h; subst h; left; cases w : s.weak <;> simp [placed,loc,Claim.rank]
    | inside k => simp only [loc,Option.some.injEq] at h; subst h; left; cases w : s.weak <;> simp [placed,loc,Claim.rank]

/-- **The least of Bald's definitions of a name is the one that the link chooses.** `alone` says that no object defines a name that the linker's own files do. -/
theorem bound_is {x : Selected} {l : Link} {lax : Bool} {read : List ObjectFile} {to_ : Nat → Nat} (from_ : l.job.resolved.From lax read to_)
    {id : String → Nat} (inj : Function.Injective id) {ds : List Def} (rows : Rows ds) {at_ : Nat → Nat → Def} (listed : Listed x read to_ id ds at_)
    (own : ∀ (i j : Nat) (p : ObjectFile) (s : Symbol) t, l.files[i]? = some p → p.symbols[j]? = some s → s.external = true → s.location = .alias t → l.job.resolved.aliased s.name = some t)
    (alone : ∀ i j s i' j' s', Defines read i j s → Defines read i' j' s' → s.name = s'.name → (x.object (to_ i)).isSome = true → (x.object (to_ i')).isSome = true)
    {n : String} (plain : l.job.resolved.aliased n = none) {c : Choice Claim} (ch : l.job.resolved.chosen n = some c)
    {b : Def} (hb : b ∈ ds) (bn : b.named = id n) (least : ∀ e ∈ ds, e.named = id n → b.key ≤ e.key) :
    ∃ i p s, read[i]? = some p ∧ to_ i = c.file ∧ p.symbols[c.symbol]? = some s ∧ s.name = n ∧ Defines read i c.symbol s ∧ at_ i c.symbol = b := by
  have some_ : ∃ d ∈ ds, d.named = id n := ⟨b,hb,bn⟩
  obtain ⟨c0,won,same⟩ := from_.chosen n
  rw [ch] at same
  cases c0 with
  | none => cases same
  | some c0 =>
    simp only [Option.map_some,Option.some.injEq] at same
    -- No definition of the name is an alias.
    have direct : ∀ (e : Nat × Offer Claim), e ∈ offersOf (read.map (·.defines)) n → ∃ p s, read[e.1]? = some p ∧ p.symbols[e.2.symbol]? = some s ∧ s.claim = some e.2.claim ∧ s.name = n ∧
        ∀ t, s.location ≠ .alias t := by
      rintro ⟨i,o⟩ he
      obtain ⟨p,s,cl,hp,hs,hc,hn,eq⟩ := offered_is.mp he
      refine ⟨p,s,hp,hs,by rw [hc,eq],hn,fun t ht => ?_⟩
      have := own (to_ i) o.symbol p s t (from_.files i p hp) hs (claim_is hc).1 ht
      rw [hn,plain] at this; cases this
    obtain ⟨e,he,ef,es⟩ : ∃ e ∈ offersOf (read.map (·.defines)) n, c0.file = e.1 ∧ c0.symbol = e.2.symbol := by
      rcases winner_mem won c0 rfl with h | ⟨_,h,_⟩ | h
      · cases h
      · cases h
      · exact h
    obtain ⟨p,s,hp,hs,hc,hn,na⟩ := direct e he
    have file_ : c.file = to_ e.1 := by rw [same]; simp only [ef]
    have symbol_ : c.symbol = e.2.symbol := by rw [same]; simp only [es]
    have stand : Stand ds (id n) (offersOf (read.map (·.defines)) n) fun e => at_ e.1 e.2.symbol := by
      -- An object has each definition of this name.
      obtain ⟨d,hd,dn⟩ := some_
      obtain ⟨i0,j0,s0,def0,obj0,rfl⟩ := listed.onto d hd
      have name0 : s0.name = n := inj (((listed.into _ _ _ def0 obj0).2.1).symm.trans dn)
      have each : ∀ e ∈ offersOf (read.map (·.defines)) n, e.2.claim.rank < 2 → ∃ s, Defines read e.1 e.2.symbol s ∧ s.name = n ∧ (x.object (to_ e.1)).isSome = true ∧
          (e.2.claim.rank = 0 ↔ s.weak = false) := by
        intro e he rank
        obtain ⟨p,s,hp,hs,hc,hn,na⟩ := direct e he
        obtain ⟨ext,h | h | ⟨t,h⟩⟩ := claim_is hc
        · have d : Defines read e.1 e.2.symbol s := ⟨p,hp,hs,ext,h.1⟩
          exact ⟨s,d,hn,alone _ _ _ _ _ _ def0 d (name0.trans hn.symm) obj0,h.2.2⟩
        · omega
        · exact absurd h (na t)
      refine ⟨fun e he rank => ?_,fun d hd dn => ?_,?_⟩
      · obtain ⟨s,d,hn,ob,weak⟩ := each e he rank
        obtain ⟨mem,nm,strong,_⟩ := listed.into _ _ _ d ob
        exact ⟨mem,by rw [nm,hn],strong.trans weak.symm⟩
      · obtain ⟨i,j,s,d,ob,rfl⟩ := listed.onto d hd
        have hn : s.name = n := inj (((listed.into _ _ _ d ob).2.1).symm.trans dn)
        obtain ⟨p,hp,hs,ext,pl⟩ := d
        obtain ⟨c,hc⟩ : ∃ c, s.claim = some c := by
          unfold Symbol.claim; unfold placed at pl; rw [ext]
          cases loc : s.location <;> simp [loc] at pl ⊢
        have rank : c.rank < 2 := by
          obtain ⟨_,h | ⟨⟨_,_,h⟩,_⟩ | ⟨t,h⟩⟩ := claim_is hc
          · exact h.2.1
          · simp [placed,h] at pl
          · simp [placed,h] at pl
        exact ⟨(i,⟨n,j,c⟩),offered_is.mpr ⟨p,s,c,hp,hs,hc,hn,rfl⟩,rank,rfl⟩
      · refine List.Pairwise.imp_of_mem ?_ (offers_sorted read n)
        intro a b ha hb lt ra rb
        obtain ⟨s,d,_,ob,_⟩ := each a ha ra
        obtain ⟨s',d',_,ob',_⟩ := each b hb rb
        exact listed.order _ _ _ _ _ _ d d' ob ob' lt
    obtain ⟨e',he',rank,eq,y,hy,yf,ys⟩ := chosen_same rows stand hb bn least won
    cases hy
    -- The chosen symbol is the one of this definition.
    have fe : e'.1 = e.1 := yf.symm.trans ef
    have se : e'.2.symbol = e.2.symbol := ys.symm.trans es
    have pl : placed s = true := by
      obtain ⟨p',s',hp',hs',hc',_,na'⟩ := direct e' he'
      rw [fe,hp] at hp'; cases hp'
      rw [se,hs] at hs'; cases hs'
      obtain ⟨_,h | h | ⟨t,h⟩⟩ := claim_is hc'
      · exact h.1
      · omega
      · exact absurd h (na' t)
    have d : Defines read e.1 e.2.symbol s := ⟨p,hp,hs,(claim_is hc).1,pl⟩
    rw [fe,se] at eq
    exact ⟨e.1,p,s,hp,file_.symm,by rw [symbol_]; exact hs,hn,by rw [symbol_]; exact d,by rw [symbol_]; exact eq⟩

/-- **Bald's tables are right before its aliases.** `alone` says that no object defines a name that the linker's own files do. -/
theorem right_is {κ : Type} {f : String → κ} {x : Selected} {l : Link} {lax : Bool} {read : List ObjectFile} {to_ : Nat → Nat} (from_ : l.job.resolved.From lax read to_)
    {id : String → Nat} (inj : Function.Injective id) {ds : List Def} (rows : Rows ds) {at_ : Nat → Nat → Def} (listed : Listed x read to_ id ds at_)
    {start : κ → Option Sense} (tables : Tables f x l read to_ id ds at_ start)
    (own : ∀ (i j : Nat) (p : ObjectFile) (s : Symbol) t, l.files[i]? = some p → p.symbols[j]? = some s → s.external = true → s.location = .alias t → l.job.resolved.aliased s.name = some t)
    (alone : ∀ i j s i' j' s', Defines read i j s → Defines read i' j' s' → s.name = s'.name → (x.object (to_ i)).isSome = true → (x.object (to_ i')).isSome = true) :
    MachoNamesFit.Right f x l start := by
  intro n plain there
  cases ch : l.job.resolved.chosen n with
  | none => exact tables.others n plain ch there
  | some c =>
    obtain ⟨c0,won,same⟩ := from_.chosen n
    rw [ch] at same
    cases c0 with
    | none => cases same
    | some c0 =>
      simp only [Option.map_some,Option.some.injEq] at same
      cases obj : x.object c.file with
      | none => exact tables.made n c plain ch obj there
      | some o =>
        -- No definition of the name is an alias.
        have direct : ∀ (e : Nat × Offer Claim), e ∈ offersOf (read.map (·.defines)) n → ∃ p s, read[e.1]? = some p ∧ p.symbols[e.2.symbol]? = some s ∧ s.claim = some e.2.claim ∧ s.name = n ∧
            ∀ t, s.location ≠ .alias t := by
          rintro ⟨i,o⟩ he
          obtain ⟨p,s,cl,hp,hs,hc,hn,eq⟩ := offered_is.mp he
          refine ⟨p,s,hp,hs,by rw [hc,eq],hn,fun t ht => ?_⟩
          have := own (to_ i) o.symbol p s t (from_.files i p hp) hs (claim_is hc).1 ht
          rw [hn,plain] at this; cases this
        obtain ⟨e,he,ef,es⟩ : ∃ e ∈ offersOf (read.map (·.defines)) n, c0.file = e.1 ∧ c0.symbol = e.2.symbol := by
          rcases winner_mem won c0 rfl with h | ⟨_,h,_⟩ | h
          · cases h
          · cases h
          · exact h
        obtain ⟨p,s,hp,hs,hc,hn,na⟩ := direct e he
        have file : l.job.resolved.files[c.file]? = some p := by rw [same]; simp only [ef]; exact from_.files e.1 p hp
        have symbol : p.symbols[c.symbol]? = some s := by rw [same]; simp only [es]; exact hs
        have home : l.job.resolved.home (.global n) = Resolved.symbolHome c.file s := by
          unfold Resolved.home; simp only [ch,file,Option.bind_some,symbol]
        have file_ : c.file = to_ e.1 := by rw [same]; simp only [ef]
        by_cases some_ : ∃ d ∈ ds, d.named = id n
        · obtain ⟨b,hb,bn,least,value⟩ := tables.definitions n plain some_
          obtain ⟨i,p',s',hp',ti,hs',_,d,eq⟩ := bound_is from_ inj rows listed own alone plain ch hb bn least
          have same_ : l.job.resolved.files[to_ i]? = some p' := from_.files i p' hp'
          rw [ti,file] at same_; cases same_
          rw [symbol] at hs'; cases hs'
          have pl := d.choose_spec.2.2.2
          rcases value _ _ s d (by rw [ti,obj]; rfl) eq with h | h
          · exact .inl h
          · refine .inr ⟨_,h,?_⟩
            have ob : x.object c.file = some b.object := by
              rw [← ti,← eq]; exact (listed.into _ _ _ d (by rw [ti,obj]; rfl)).2.2.2
            rw [home]
            unfold sense Resolved.symbolHome
            unfold placed at pl
            cases loc : s.location <;> simp [loc] at pl ⊢
            · simp [Sense.Is]
            · exact ⟨_,_,ob,rfl⟩
        · obtain ⟨ext,h | ⟨⟨a,b,h⟩,_⟩ | ⟨t,h⟩⟩ := claim_is hc
          · exact absurd ⟨_,(listed.into _ _ _ ⟨p,hp,hs,ext,h.1⟩ (by rw [← file_,obj]; rfl)).1,by rw [(listed.into _ _ _ ⟨p,hp,hs,ext,h.1⟩ (by rw [← file_,obj]; rfl)).2.1,hn]⟩ some_
          · have at_common : l.job.resolved.home (.global n) = .common n := by rw [home]; unfold Resolved.symbolHome; simp only [h,hn]
            rcases tables.commons n plain some_ at_common with h | h
            · exact .inl h
            · exact .inr ⟨_,h,by rw [at_common]; rfl⟩
          · exact absurd h (na t)

#print axioms bound_is
#print axioms right_is
end MachoNamesRight
