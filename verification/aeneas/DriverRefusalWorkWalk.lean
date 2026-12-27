import DriverRefusalWeak
import ShardTable

/-! Track the default ELF visibility and absence of a discarded definition
through first-use initialization and the translated declaration walk. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalWork
open bald_resolve_walk DriverRefusalWeak DriverDiagClosed BindFinish
open bald_resolve_types (Global)
open private walk_bound walk_same walk_indexed from ShardWalk
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {ρ T : Type} [bald_resolve_walk.Foreign ρ]

private def fields (g : Global (σ := ρ)) : Prop :=
  g.visibility = 0#u8 ∧ g.lost_copy = .None

/-- Correspondence at the first global borrow in a walk. -/
def Initializes (inst : Table (σ := ρ) T) (on : bald_resolve_walk.Contents)
    (shows : T → Nat → Option (Global (σ := ρ))) (inv : T → Option Nat → List Place → Prop) : Prop :=
  ∀ t done f a g back, inv t (some f.val) done →
    inst.global t f a (on.at_ f.val a.val).id = ok (g,back) →
    shows t (nameAt on (f.val,a.val)) = none → ∃ bytes, Global.undefined bytes = ok g

theorem initializes (names : region.Names (σ := ρ)) (sh : Std.Usize) (base : Std.U32)
    (lld exclude : Bool) :
    Initializes (table names sh base lld exclude) (contents names sh base lld exclude)
      (fun t n => (t.cells.val[n]?).join)
      (fun t cur _ => FirstWrites.Fits t.cells t.ready ∧ ∀ f, cur = some f → hereOf names f = some t.here) := by
  intro t done f a g back inv run empty
  obtain ⟨⟨g',put,ready⟩,borrow,run⟩ := walk_bound run
  have eq : g' = g := congrArg Prod.fst (walk_same run)
  subst g'
  rcases (FirstWrites.get_exact (makes names) inv.1 borrow).1 with there | ⟨_,made⟩
  · change (t.cells.val[FirstWrites.place ((contents names sh base lld exclude).at_ f.val a.val).id]?).join = none at empty
    rw [there] at empty; cases empty
  · obtain ⟨text,_,create⟩ := walk_bound made
    exact ⟨text,create⟩

private theorem first {g : Global (σ := ρ)} {text} (ran : Global.undefined text = ok g) : fields g := by
  obtain ⟨_,_,make⟩ := walk_bound ran
  rw [← walk_same make]
  exact ⟨rfl,rfl⟩

private theorem typed {g g' : Global (σ := ρ)} {kind}
    (ran : Global.set_unresolved_type g kind = ok g') (ok_ : fields g) : fields g' := by
  simp only [Global.set_unresolved_type,lift,bind_ok] at ran
  rw [← walk_same ran]
  exact ok_

private theorem declaration {types types' gid} {g g' : Global (σ := ρ)}
    {d : bald_resolve_shard_state.undefined.Declaration} (old : fields g)
    (ran : bald_resolve_shard_state.undefined.UndefinedTypes.observe types false gid g d = ok (types',g')) :
    fields g' := by
  obtain ⟨o,_,ran⟩ := walk_bound ran
  obtain ⟨t,assign,ran⟩ := walk_bound ran
  have kept : t.2.2.2.2.2.1 = 0#u8 ∧ t.2.2.2.2.2.2.2.1 = .None := by
    split at assign
    · rw [← walk_same assign]; exact old
    split at assign
    · rw [← walk_same assign]; exact old
    obtain ⟨g1,set,assign⟩ := walk_bound assign
    iterate 3 obtain ⟨_,_,set⟩ := walk_bound set
    rw [← walk_same assign,← walk_same set]
    exact old
  obtain ⟨sb,i,defn,i1,i2,i3,i4,lc,b,b1,us⟩ := t
  simp only [uncurry,Bool.false_eq_true,ite_false] at ran
  repeat' first
    | (have e := congrArg Prod.snd (walk_same ran)
       rw [← show _ = g' from e]; exact kept)
    | split at ran
    | (have e := congrArg Prod.snd (walk_same ran)
       rw [← show _ = g' from e]; exact updated)
    | (obtain ⟨g1,set,ran⟩ := walk_bound ran
       have updated := typed set kept)
    | obtain ⟨_,_,ran⟩ := walk_bound ran

private theorem reference {types types' gid} {g g' : Global (σ := ρ)}
    {d : bald_resolve_shard_state.undefined.Declaration} {touched touched'} (old : fields g)
    (ran : bald_resolve_binding.observe_reference false types gid g d touched = ok (types',g',touched')) :
    fields g' := by
  have body {m : Result (Std.U8 × alloc.vec.Vec Std.U32)} (call : (do
      let (i,v) ← m
      let (u,g1) ← bald_resolve_shard_state.undefined.UndefinedTypes.observe types false gid {g with tls := i} d
      ok (u,g1,v)) = ok (types',g',touched')) : fields g' := by
    obtain ⟨⟨i,v⟩,_,call⟩ := walk_bound call
    obtain ⟨⟨u,g1⟩,see,call⟩ := walk_bound call
    have e : g1 = g' := congrArg (·.2.1) (walk_same call)
    rw [← e]
    exact declaration (g := {g with tls := i}) old see
  rw [bald_resolve_binding.observe_reference] at ran
  split at ran
  · obtain ⟨_,_,ran⟩ := walk_bound ran
    dsimp only at ran
    split at ran
    · obtain ⟨_,_,ran⟩ := walk_bound ran
      split at ran
      · have e : g = g' := congrArg (·.2.1) (walk_same ran)
        rw [← e]; exact old
      · exact body ran
    · exact body ran
  · exact body ran

private def Ordinary (o : Visit ρ) : Prop :=
  o.sym.st_other = 0#u8 ∧ o.sym.st_shndx = 0#u16

private def Seen (inputs : Inputs (σ := ρ)) (on : bald_resolve_walk.Contents) (p : Place)
    (g g' : Global (σ := ρ)) : Prop :=
  ∃ o, row inputs on p = some o ∧ (Ordinary o → fields g → fields g')

variable {inputs : Inputs (σ := ρ)} {on : bald_resolve_walk.Contents}

private theorem sees (gnu : inputs.policy.lld_duplicates = false) : Steady (Seen inputs on) inputs on := by
  intro f a file g s notes out atFile _ ran
  unfold resolve_symbol at ran
  simp only [uncurry] at ran
  obtain ⟨x,read,ran⟩ := walk_bound ran
  have atSym := walk_indexed read
  simp only [Seen,row,atFile,Option.bind_eq_bind,Option.bind_some,atSym]
  refine ⟨_,rfl,?_⟩
  intro ordinary clean
  have other : x.st_other = 0#u8 := ordinary.1
  have undef : x.st_shndx = 0#u16 := ordinary.2
  iterate 2 obtain ⟨_,_,ran⟩ := walk_bound ran
  obtain ⟨variant,_,ran⟩ := walk_bound ran
  obtain ⟨_,_,ran⟩ := walk_bound ran
  obtain ⟨vis,readVis,ran⟩ := walk_bound ran
  have zero : vis = 0#u8 := by
    simp only [gnu,Bool.false_eq_true,ite_false,other] at readVis
    rw [← walk_same readVis];rfl
  obtain ⟨visible,kept,ran⟩ := walk_bound ran
  have same : visible = g.visibility := by simpa [zero] using kept.symm
  obtain ⟨b,is,ran⟩ := walk_bound ran
  have yes : b = true := by
    simp only [bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,undef] at is
    rw [← walk_same is]; rfl
  simp only [yes,ite_true] at ran
  iterate 3 obtain ⟨_,_,ran⟩ := walk_bound ran
  obtain ⟨⟨ut,g1,v⟩,see,ran⟩ := walk_bound ran
  simp only [uncurry] at ran
  rw [← walk_same ran]
  rw [gnu,same] at see
  exact reference (g := {g with visibility := g.visibility, variant_cc := variant}) clean see

private def Tracked (inputs : Inputs (σ := ρ)) (on : bald_resolve_walk.Contents)
    (shown : Nat → Option (Global (σ := ρ))) (done : List Place) : Prop :=
  ∀ n g, shown n = some g → (∀ o ∈ symbolsOf inputs on done n, Ordinary o) → fields g

private theorem track {inst : Table (σ := ρ) T}
    {shows : T → Nat → Option (Global (σ := ρ))} {Inv : T → Option Nat → List Place → Prop}
    {Does : Place → Global (σ := ρ) → Global (σ := ρ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) (init : Initializes inst on shows Inv) :
    LawfulFor (fun p g h => Does p g h ∧ Seen inputs on p g h) inst on shows
      (fun t cur done => Inv t cur done ∧ Tracked inputs on (shows t) done) where
  enter t cur done f r t' inv ran := by
    obtain ⟨x,y,z⟩ := laws.enter _ _ _ _ _ _ inv.1 ran
    exact ⟨x,y,z,by rw [y]; exact inv.2⟩
  excludes t done f b inv ran := laws.excludes _ _ _ _ inv.1 ran
  number t done f a o t' inv new ran := by
    obtain ⟨x,y,z,v⟩ := laws.number _ _ _ _ _ _ inv.1 new ran
    refine ⟨x,y,z,v,fun n g atG all => inv.2 n g (z ▸ atG) ?_⟩
    intro u mem
    apply all
    simp only [symbolsOf,List.filter_append,List.filterMap_append]
    exact List.mem_append_left _ mem
  global t done f a g back inv here ran := by
    obtain ⟨old,write⟩ := laws.global _ _ _ _ _ _ inv.1 here ran
    refine ⟨old,fun h same ⟨more,o,read,got⟩ => ?_⟩
    obtain ⟨next,updated⟩ := write h same more
    refine ⟨⟨next,fun n x atX all => ?_⟩,updated⟩
    rw [updated] at atX
    by_cases eq : n = nameAt on (f.val,a.val)
    · subst n
      rw [nameAt,Function.update_self] at atX
      cases atX
      refine got (all o (List.mem_filterMap.mpr ⟨_,List.mem_filter.mpr ⟨here,by simp⟩,read⟩)) ?_
      rcases old with hit | ⟨empty,_⟩
      · exact inv.2 _ g hit all
      · obtain ⟨_,start⟩ := init _ _ _ _ _ _ inv.1 ran empty
        exact first start
    · unfold nameAt at eq
      rw [Function.update_of_ne eq] at atX
      exact inv.2 n x atX all

variable {α δ σ : Type} [SharedTypes.Foreign α] [bald_undefined_diagnose.Foreign δ]
  [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : DriverProductionRefusal.Job δ} {b : Batch ρ p}

/-- Extra walk handoff. The concrete table satisfies this by initializes. -/
def Starts (b : Batch ρ p) : Prop :=
  ∀ sh h, Initializes (b.job sh h).inst (b.on sh) (b.job sh h).shows (b.job sh h).Inv

/-- The projection between the two extracted Global types on joining shards. -/
def Copies (b : Batch ρ p) (base : Nat → Nat) (gs : List (Assign.Global (σ := σ))) : Prop :=
  ∀ sh n h g, b.shown sh n = some h → gs[base sh + n]? = some g →
    h.visibility = g.visibility ∧ (h.lost_copy = .None ↔ g.lost_copy = .None)

private theorem afterWalk (init : Starts b) {sh} (lt : sh < 16) :
    Tracked b.inputs (b.on sh) (b.shown sh) (places (b.on sh) b.inputs.files.val.length) := by
  let job := b.job sh lt
  have steady : Steady (fun p g h => job.Does p g h ∧ Seen b.inputs (b.on sh) p g h)
      b.inputs (b.on sh) := fun f a file g s notes out read valid run =>
    ⟨job.steady f a file g s notes out read valid run,sees b.gnu f a file g s notes out read valid run⟩
  obtain ⟨_,_,_,_,_,tracked⟩ := walk_exact (track job.laws (init sh lt)) steady job.plain job.few
    ⟨job.inv,fun n g atG => by rw [job.clear] at atG; cases atG⟩ job.clear job.ran
  rw [← job.view]
  exact tracked

private theorem missingVisit (x : Pair b)
    {q} (place : q ∈ places (b.on (b.route missingRow.name)) b.inputs.files.val.length)
    (sp : spelling b.infos (b.on (b.route missingRow.name)) q = missingRow.name) :
    ∀ o ∈ symbolsOf b.inputs (b.on (b.route missingRow.name))
      (places (b.on (b.route missingRow.name)) b.inputs.files.val.length)
      (nameAt (b.on (b.route missingRow.name)) q), Ordinary o := by
  have occ := b.occurs _ (b.small missingRow.name)
  rw [by_file]
  intro o mem
  obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp mem
  have valid := List.mem_range.mp ha
  have file := List.getElem?_eq_getElem valid
  rw [occ.visits place file] at hv
  obtain ⟨⟨k,t⟩,hc,rfl⟩ := List.mem_map.mp hv
  obtain ⟨ht,test⟩ := List.mem_filter.mp hc
  rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at ht
  simp only [sp,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at test
  have eq := LinkObjects.key_unique (occ.bytes _ _ _ valid ht)
    (occ.bytes _ _ _ x.missing.1 x.missing.2.1) test.2
  have row : t = missingRow := by
    rcases x.all a k t ⟨valid,ht,test.1⟩ with ⟨_,_,rfl⟩ | ⟨_,_,e⟩ | ⟨_,_,rfl⟩
    · exact absurd eq (by decide)
    · exact e
    · exact absurd eq (by decide)
  subst t
  obtain ⟨_,_,_,reads,c,same⟩ := b.rows (b.small missingRow.name) valid file
  obtain ⟨y,hy,r⟩ := reading reads c ht
  simp only [Ordinary,look,hy,Option.getD_some]
  exact ⟨UScalar.eq_of_val_eq r.other,(same _ _ _ hy ht).mp rfl⟩

/-- At the exact pre-settle number for g, both fields follow from its ELF
row and first-use initialization, regardless of shard numbering. -/
theorem beforeFields (x : Pair b) (t : Tables σ b j) (init : Starts b)
    (copy : Copies b t.base t.before) {k : Nat} {g : Assign.Global (σ := σ)}
    (here : t.before[k]? = some g)
    (named : t.spell g.name = missingRow.name) :
    g.visibility = 0#u8 ∧ g.lost_copy = .None := by
  have lt := b.small missingRow.name
  have occ := b.occurs _ lt
  obtain ⟨q,place,_,_,sp⟩ := place_of occ x.missing.1 x.missing.2.1 x.missing.2.2 rfl
  obtain ⟨h,hg,_⟩ := b.missing x.missing x.absent place sp
  obtain ⟨v,atV,_,_,text,_⟩ := t.joined.placed _ _ _ hg
  obtain ⟨w,mem,num,read⟩ := (b.job _ lt).reached.called _ _ hg
  have spellingV := (text.trans read).trans (((occ.numbers w mem q place).mp num).trans sp)
  have slot := (t.tabled missingRow.name _).mpr ⟨v,atV,spellingV⟩
  have slot' := (t.tabled missingRow.name _).mpr ⟨g,here,named⟩
  cases Option.some.inj (slot.symm.trans slot')
  cases Option.some.inj (atV.symm.trans here)
  obtain ⟨vis,loss⟩ := afterWalk init lt _ h hg (missingVisit x place sp)
  obtain ⟨visible,kept⟩ := copy _ _ _ _ hg atV
  exact ⟨visible.symm.trans vis,kept.mp loss⟩

#print axioms initializes
#print axioms beforeFields
end LinkReference.Equivalence.DriverRefusalWork
