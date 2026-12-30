import MachoLiveNamed
import MachoNamesListed
import MachoAliasNames
import MachoLinkBaldFile
import MachoLinkWalked

/-! The walk's table of names leads to the atoms with the definitions that the link chooses (`Walked.Agrees.leads`). -/
open MachoLink MachoLink.Meaning MachoLink.Bald CoreLink
open MachoNameChoice (Def Rows)
open MachoNamesRight (Defines Listed bound_is offered_is winner_mem claim_is)
namespace MachoLiveNames

/-- The least number that each name is offered, if there is one. That is what threads leave (`fetch_min`). -/
def Table (offers : Nat → Nat → Prop) (t : Nat → Nat) : Prop :=
  ∀ n, (t n = 2^64-1 ∧ ∀ x, ¬offers n x) ∨ (offers n (t n) ∧ ∀ x, offers n x → t n ≤ x)

/-- What the walk is offered, against the definitions `ds` of the link's own table: those in a section. -/
structure Shares (x : Selected) (read : List ObjectFile) (to_ : Nat → Nat) (ds : List Def) (at_ : Nat → Nat → Def) (offers : Nat → Nat → Prop) : Prop where
  into : ∀ i j s k o, Defines read i j s → s.location = .inside k → x.object (to_ i) = some o → at_ i j ∈ ds → offers (at_ i j).named (at_ i j).key
  onto : ∀ n x, offers n x → ∃ d ∈ ds, d.named = n ∧ x = d.key

/-! ## What the objects offer -/

open MachoLiveNamed (Object Counts Offers)
open MachoLink.Read (readSymbol symbolLocation numbering_kept)

/-- What the Lean linker reads from a row that is defined in a section, and from no other. -/
theorem inside_is {r : MachoLink.Read.Row} {sections : Array MachoLink.Section} {s : Symbol} (read : readSymbol r sections = .ok s) :
    s.name = r.name ∧ s.external = r.external ∧ s.desc = r.desc ∧ ((∃ k, s.location = .inside k) ↔ r.kind = 0xe) := by
  unfold readSymbol at read
  obtain ⟨location,at_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  cases read
  refine ⟨rfl,rfl,rfl,?_⟩
  unfold symbolLocation at at_
  split at at_
  · rename_i k; split at at_ <;> cases at_ <;> simp [k]
  · rename_i k; cases at_; simp [k]
  · rename_i k; cases at_; simp [k]
  · rename_i k
    split at at_
    · obtain ⟨_,_,at_⟩ := bind_ok.mp at_
      obtain ⟨_,_,at_⟩ := bind_ok.mp at_
      cases at_; simp [k]
    · cases at_
  · cases at_

variable {σ : Type} [bald_macho_live_definitions.Foreign σ]

/-- **How the walk's objects stand for the files.** `held o` is what Bald read of object `o`. An object of Bald's own has no file, and defines nothing. -/
structure Stands (x : Selected) (read : List ObjectFile) (to_ : Nat → Nat) (id : String → Nat) (at_ : Nat → Nat → Def) (objects : List (Object (σ := σ))) (held : Nat → Held)
    (called : Nat → Nat → Nat) : Prop where
  means : ∀ (i o : Nat) p, read[i]? = some p → x.object (to_ i) = some o → (held o).Means p ∧ ∃ y, objects[o]? = some y
  rows : ∀ (o : Nat) y, objects[o]? = some y → ∀ k : Nat, ((held o).rows[k]? = none ↔ y.symbols.val[k]? = none) ∧
    ∀ r z, (held o).rows[k]? = some r → y.symbols.val[k]? = some z → r.type = z.n_type.val ∧ r.desc = z.n_desc.val ∧ called o k = id r.name
  /-- A symbol in a section is in one of its atoms. -/
  homes : ∀ (o : Nat) y, objects[o]? = some y → ∀ (k : Nat) z, y.symbols.val[k]? = some z → MachoLiveNamed.stab z = false → MachoLiveNamed.inside z = true →
    ∃ t, y.sym_sect.val[k]? = some t ∧ Aeneas.Std.UScalar.val t < y.sections.val.length
  others : ∀ (o : Nat) y, objects[o]? = some y → (∃ (i : Nat) (p : ObjectFile), read[i]? = some p ∧ x.object (to_ i) = some o) ∨ ∀ k z, ¬Counts y k z
  /-- `at_` gives the rows. -/
  places : ∀ i j s o, Defines read i j s → x.object (to_ i) = some o → (at_ i j).object = o ∧ (held o).number (at_ i j).symbol = some j

/-- **The walk is offered the definitions in sections.** -/
theorem shares_is {x : Selected} {read : List ObjectFile} {to_ : Nat → Nat} {id : String → Nat} {ds : List Def} {at_ : Nat → Nat → Def}
    (listed : Listed x read to_ id ds at_) {objects : List (Object (σ := σ))} {held : Nat → Held} {called : Nat → Nat → Nat}
    (stands : Stands x read to_ id at_ objects held called) :
    Shares x read to_ ds at_ fun n v => ∃ (o : Nat) (y : Object (σ := σ)), objects[o]? = some y ∧ ∃ a, Offers called y o (n,v,a) := by
  -- A row of an object with a file, and the symbol that the file has there.
  have row : ∀ {i o j k : Nat} {p s y}, read[i]? = some p → x.object (to_ i) = some o → objects[o]? = some y → (held o).number k = some j → p.symbols[j]? = some s →
      ∃ z, y.symbols.val[k]? = some z ∧ called o k = id s.name ∧ MachoLiveNamed.stab z = false ∧ MachoLiveNamed.external z = s.external ∧
        (MachoLiveNamed.inside z = true ↔ ∃ m, s.location = .inside m) ∧ (MachoLiveNamed.inside z = true → MachoLiveNamed.weak z = s.weak) := by
    intro i o j k p s y hp ob hy num hs
    obtain ⟨means,_⟩ := stands.means i o p hp ob
    obtain ⟨_,r,hr,stab,_⟩ := numbering_kept (MachoNamesListed.number_iff.mp num)
    obtain ⟨j',s',hj,hs',run⟩ := means.symbols k r hr stab
    cases num.symm.trans hj
    cases hs.symm.trans hs'
    obtain ⟨name_,ext,desc,place⟩ := inside_is run
    cases hz : y.symbols.val[k]? with
    | none => rw [((stands.rows o y hy k).1).mpr hz] at hr; cases hr
    | some z =>
      obtain ⟨type,desc',call⟩ := (stands.rows o y hy k).2 r z hr hz
      refine ⟨z,rfl,by rw [call,name_],?_,?_,?_,fun ins => ?_⟩
      · unfold MachoLiveNamed.stab; rw [← type]; exact stab
      · unfold MachoLiveNamed.external; rw [← type,ext]; rfl
      · rw [place]; unfold MachoLiveNamed.inside MachoLink.Read.Row.kind; rw [← type,beq_iff_eq]
      · unfold MachoLiveNamed.weak; rw [ins,Bool.true_and,← desc',← desc]; rfl
  constructor
  · intro i j s k o def_ loc ob mem
    have def' := def_
    obtain ⟨p,hp,hs,ext,_⟩ := def'
    obtain ⟨_,y,hy⟩ := stands.means i o p hp ob
    obtain ⟨obj,num⟩ := stands.places i j s o def_ ob
    obtain ⟨z,hz,call,stab,ext',ins,wk⟩ := row hp ob hy num hs
    have ins := ins.mpr ⟨k,loc⟩
    obtain ⟨_,named,strong,_⟩ := listed.into i j s def_ (by rw [ob]; rfl)
    obtain ⟨t,ht,lt⟩ := stands.homes o y hy _ z hz stab ins
    refine ⟨o,y,hy,(o,Aeneas.Std.UScalar.val t),_,z,t,⟨hz,stab,ext'.trans ext,ins,t,ht,lt⟩,ht,?_⟩
    rw [call,named,wk ins]
    unfold Def.key Def.place
    rw [obj,show (at_ i j).strong = !s.weak by rw [Bool.eq_iff_iff,strong]; cases s.weak <;> simp]
  · rintro n v ⟨o,y,hy,_,k,z,_,counts,_,eq⟩
    cases eq
    rcases stands.others o y hy with ⟨i,p,hp,ob⟩ | none_
    · obtain ⟨means,_⟩ := stands.means i o p hp ob
      obtain ⟨hz,stab,ext,ins,_⟩ := counts
      cases hr : (held o).rows[k]? with
      | none => rw [((stands.rows o y hy k).1).mp hr] at hz; cases hz
      | some r =>
        obtain ⟨type,_,_⟩ := (stands.rows o y hy k).2 r z hr hz
        obtain ⟨j,s,num,hs,_⟩ := means.symbols k r hr (by unfold MachoLiveNamed.stab at stab; rw [← type] at stab; exact stab)
        obtain ⟨z',hz',call,_,ext',ins',wk⟩ := row hp ob hy num hs
        cases hz.symm.trans hz'
        obtain ⟨m,loc⟩ := ins'.mp ins
        have def_ : Defines read i j s := ⟨p,hp,hs,ext'.symm.trans ext,by simp [MachoNamesRight.placed,loc]⟩
        obtain ⟨obj,num'⟩ := stands.places i j s o def_ ob
        obtain ⟨mem,named,strong,_⟩ := listed.into i j s def_ (by rw [ob]; rfl)
        refine ⟨_,mem,named.trans call.symm,?_⟩
        rw [wk ins]
        unfold Def.key Def.place
        rw [obj,(MachoNamesListed.rowOf_is num').symm.trans (MachoNamesListed.rowOf_is num),show (at_ i j).strong = !s.weak by rw [Bool.eq_iff_iff,strong]; cases s.weak <;> simp]
    · exact absurd counts (none_ _ _)

/-! ## The definition that the link chooses -/

/-- **A name of the walk's table has the definition that the link chooses**, if that is in a section of an object. -/
theorem chosen_is {x : Selected} {l : Link} {lax : Bool} {read : List ObjectFile} {to_ : Nat → Nat} (from_ : l.job.resolved.From lax read to_)
    {id : String → Nat} (inj : Function.Injective id) {ds : List Def} (rows : Rows ds) {at_ : Nat → Nat → Def} (listed : Listed x read to_ id ds at_)
    (own : ∀ (i j : Nat) (p : ObjectFile) (s : Symbol) t, l.files[i]? = some p → p.symbols[j]? = some s → s.external = true → s.location = .alias t → l.job.resolved.aliased s.name = some t)
    (alone : ∀ i j s i' j' s', Defines read i j s → Defines read i' j' s' → s.name = s'.name → (x.object (to_ i)).isSome = true → (x.object (to_ i')).isSome = true)
    {offers : Nat → Nat → Prop} (shares : Shares x read to_ ds at_ offers) {t : Nat → Nat} (table : Table offers t)
    {n : String} (plain : l.job.resolved.aliased n = none) {f k a o : Nat} (home : l.job.resolved.home (.global n) = .inside f k a) (object : x.object f = some o) :
    ∃ i j p s, read[i]? = some p ∧ to_ i = f ∧ l.files[f]? = some p ∧ p.symbols[j]? = some s ∧ s.location = .inside k ∧ s.value = a ∧ Defines read i j s ∧
      at_ i j ∈ ds ∧ (at_ i j).object = o ∧ t (id n) = (at_ i j).key := by
  -- The definition that the link chooses.
  obtain ⟨c,p,s,ch,hp,hs,loc,file,value⟩ : ∃ c p s, l.job.resolved.chosen n = some c ∧ l.job.resolved.files[c.file]? = some p ∧ p.symbols[c.symbol]? = some s ∧
      s.location = .inside k ∧ c.file = f ∧ s.value = a := by
    unfold Resolved.home at home
    dsimp only at home
    cases ch : l.job.resolved.chosen n with
    | none =>
      simp only [ch] at home
      split at home
      · cases home
      · split at home <;> first | cases home | (split at home <;> cases home)
    | some c =>
      simp only [ch] at home
      cases hp : l.job.resolved.files[c.file]? with
      | none => simp [hp] at home
      | some p =>
        cases hs : p.symbols[c.symbol]? with
        | none => simp [hp,hs] at home
        | some s =>
          simp only [hp,Option.bind_some,hs] at home
          unfold Resolved.symbolHome at home
          cases loc : s.location <;> simp only [loc] at home <;> cases home
          exact ⟨c,p,s,rfl,hp,hs,loc,rfl,rfl⟩
  subst file
  -- Bald has it.
  obtain ⟨c0,won,same⟩ := from_.chosen n
  rw [ch] at same
  cases c0 with
  | none => cases same
  | some c0 =>
  simp only [Option.map_some,Option.some.injEq] at same
  obtain ⟨e,he,ef,es⟩ : ∃ e ∈ offersOf (read.map (·.defines)) n, c0.file = e.1 ∧ c0.symbol = e.2.symbol := by
    rcases winner_mem won c0 rfl with h | ⟨_,h,_⟩ | h
    · cases h
    · cases h
    · exact h
  obtain ⟨p1,s1,cl,hp1,hs1,hc,hn,_⟩ := offered_is.mp he
  have file_ : c.file = to_ e.1 := by rw [same]; simp only [ef]
  have symbol_ : c.symbol = e.2.symbol := by rw [same]; simp only [es]
  have := from_.files e.1 p1 hp1
  rw [← file_,hp] at this; cases this
  rw [← symbol_,hs] at hs1; cases hs1
  have there : Defines read e.1 c.symbol s := ⟨p,hp1,hs,(claim_is hc).1,by simp [MachoNamesRight.placed,loc]⟩
  obtain ⟨mem,named,_,_⟩ := listed.into _ _ _ there (by rw [← file_,object]; rfl)
  rw [hn] at named
  -- The least one is the chosen one.
  obtain ⟨b,hb,bn,least⟩ : ∃ b ∈ ds, b.named = id n ∧ ∀ e ∈ ds, e.named = id n → b.key ≤ e.key := by
    have some_ : ∃ m, ∃ d ∈ ds, d.named = id n ∧ d.key = m := ⟨_,_,mem,named,rfl⟩
    classical
    obtain ⟨b,hb,bn,key⟩ := Nat.find_spec some_
    exact ⟨b,hb,bn,fun e he en => key ▸ Nat.find_min' some_ ⟨e,he,en,rfl⟩⟩
  obtain ⟨i,p2,s2,hp2,ti,hs2,_,def_,eq⟩ := bound_is from_ inj rows listed own alone plain ch hb bn least
  have := from_.files i p2 hp2
  rw [ti,hp] at this; cases this
  rw [hs] at hs2; cases hs2
  have mem' : at_ i c.symbol ∈ ds := eq ▸ hb
  obtain ⟨_,_,_,obj⟩ := listed.into _ _ _ def_ (by rw [ti,object]; rfl)
  rw [ti,object] at obj
  refine ⟨i,c.symbol,p,s,hp2,ti,hp,hs,loc,value,def_,mem',(Option.some.inj obj).symm,?_⟩
  have offered := shares.into _ _ _ _ _ def_ loc (by rw [ti]; exact object) mem'
  rw [eq,bn] at offered
  rcases table (id n) with ⟨_,none_⟩ | ⟨it,low⟩
  · exact absurd offered (none_ _)
  · obtain ⟨d,hd,dn,key⟩ := shares.onto _ _ it
    rw [eq]
    exact Nat.le_antisymm (low _ offered) (key ▸ least d hd dn)

/-- **Every name leads to the atom with its definition**, also through aliases: `Walked.Agrees.leads`. `start` has the atoms of the table without definitions that an alias replaces, and `now` those after
`settle`. -/
theorem leads_is {x : Selected} {l : Link} {lax : Bool} {read : List ObjectFile} {to_ : Nat → Nat} (from_ : l.job.resolved.From lax read to_)
    {id : String → Nat} (inj : Function.Injective id) {ds : List Def} (rows : Rows ds) {at_ : Nat → Nat → Def} (listed : Listed x read to_ id ds at_)
    (own : ∀ (i j : Nat) (p : ObjectFile) (s : Symbol) t, l.files[i]? = some p → p.symbols[j]? = some s → s.external = true → s.location = .alias t → l.job.resolved.aliased s.name = some t)
    (alone : ∀ i j s i' j' s', Defines read i j s → Defines read i' j' s' → s.name = s'.name → (x.object (to_ i)).isSome = true → (x.object (to_ i')).isSome = true)
    {offers : Nat → Nat → Prop} (shares : Shares x read to_ ds at_ offers) {t : Nat → Nat} (table : Table offers t)
    -- The aliases.
    (exact : l.job.resolved.table.Exact) (follows : ∀ g ∈ l.job.resolved.table.globals.toList, l.job.resolved.Follows g)
    {pairs : List (Nat × Nat)} (lists : MachoAliasNames.Lists id l.job.resolved pairs) {start now : Nat → Option (Nat × Nat)} {parked : Nat → List Nat}
    (new : ∀ p ∈ pairs, start p.2 = none) (settled : MachoAliasChains.Settled pairs start now parked)
    -- The walk, and how its objects stand for the files.
    {w : Walked} (leads : ∀ called, w.leads called = now (id called))
    (atoms : ∀ n, l.job.resolved.aliased n = none → ∀ d ∈ ds, t (id n) = d.key → ∃ q m, w.parts d.object = some q ∧ q.home[d.symbol]? = some m ∧ start (id n) = some (d.object,m))
    (numbered : ∀ i j s, Defines read i j s → at_ i j ∈ ds → ∀ q, w.parts (at_ i j).object = some q → q.held.number (at_ i j).symbol = some j)
    (reads : ∀ f o g, x.object f = some o → l.files[f]? = some g → ∃ q, w.parts o = some q ∧ q.Reads g)
    -- No called leads to an empty atom at the end of a section.
    (firm : ∀ called o m, w.Mentions called → w.leads called = some (o,m) → ∀ q, w.parts o = some q → ∀ (k : Nat) ps, q.pieces[k]? = some ps → ∀ a b, (a,b,m) ∈ ps → Firm ps (a,b,m)) :
    ∀ called f k a o, w.Mentions called → l.job.resolved.home (l.job.resolved.named called) = .inside f k a → x.object f = some o → ∃ m, w.leads called = some (o,m) ∧
      ∀ g q s ps, l.job.resolved.files[f]? = some g → w.parts o = some q → g.sections[k]? = some s → q.pieces[k]? = some ps → Holds ps (a-s.address) m := by
  intro called f k a o used home object
  have plain : l.job.resolved.aliased (l.job.resolved.follow called) = none := by
    cases h : l.job.resolved.aliased (l.job.resolved.follow called) with
    | none => rfl
    | some t =>
      have := MachoNamesFit.alias_missing h
      rw [show l.job.resolved.home (.global (l.job.resolved.follow called)) = .inside f k a from home] at this; cases this
  obtain ⟨i,j,p,s,_,_,hp,hs,loc,value,def_,mem,obj,least⟩ := chosen_is from_ inj rows listed own alone shares table plain home object
  obtain ⟨q,m,parts,hm,first⟩ := atoms _ plain _ mem least
  rw [obj] at parts first
  have to_ : w.leads called = some (o,m) := by rw [leads,MachoAliasNames.means_same exact follows lists inj new settled]; exact first
  refine ⟨m,to_,fun g q' s' ps hg parts' hs' hps => ?_⟩
  cases parts.symm.trans parts'
  cases hp.symm.trans hg
  obtain ⟨q'',parts'',read⟩ := reads f o p object hp
  cases parts.symm.trans parts''
  obtain ⟨y,s1,_,hs1,_,_,_,_,place⟩ := read.rows _ _ (numbered i j s def_ mem q (by rw [obj]; exact parts))
  cases hs.symm.trans hs1
  obtain ⟨_,t',ps',m',ht,hps',hm',around⟩ := place k loc
  cases hs'.symm.trans ht
  cases hps.symm.trans hps'
  cases hm.symm.trans hm'
  rw [value] at around
  obtain ⟨u,v,mem_,low,up⟩ := around
  exact ⟨u,v,mem_,low,up,firm called o m used to_ q parts k ps hps u v mem_⟩

#print axioms shares_is
#print axioms chosen_is
#print axioms leads_is
end MachoLiveNames
