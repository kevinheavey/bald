import ShortDefinedProofs
import ShortStorageProofs
import SystemLinkMeaningGrown
import SystemLinkMeaningOwn

/-! The sections of a link are those of the inputs. -/
namespace Short
open SystemLink (InputSymbol Owner Choosing Place Key letters Resolved Atom Contribution Options Fate ObjectFile)
open SystemLink.Meaning
open Relr

variable {c : Case} {x : Inputs} {ch : Choosing} {es : List SystemLink.Entered}

/-- How a section of an input is in the link: as it is, turned around, or with other instructions. -/
structure Taken (r : Resolved) (a : Atom) : Prop where
  place : a.file < r.files.size ∧ a.data.index < r.files[a.file]!.sections.size
  candidate : SystemLink.Live.candidate r a.file a.data.index = true
  same : a.data.name = r.files[a.file]!.sections[a.data.index]!.name ∧ a.data.kind = r.files[a.file]!.sections[a.data.index]!.kind ∧
    a.data.flags = r.files[a.file]!.sections[a.data.index]!.flags ∧ a.data.size = r.files[a.file]!.sections[a.data.index]!.size
  data : a.data = r.files[a.file]!.sections[a.data.index]! ∧ SystemLink.backwards r.files[a.file]!.sections[a.data.index]! = false ∨
    a.data = SystemLink.reversed r.files[a.file]!.sections[a.data.index]! 8 ∧ SystemLink.backwards r.files[a.file]!.sections[a.data.index]! = true ∨
    r.files[a.file]!.sections[a.data.index]!.code = true

/-- An old list of constructors has the same names for both. -/
theorem backwards_same {s : Section} {d : Contribution} (name : s.name = ascii d.name) : s.backwards = SystemLink.backwards d := by
  have one : ∀ p : String, (s.name == p.toList.map Char.toNat || ((p ++ ".").toList.map Char.toNat).isPrefixOf s.name) = (d.name == p || d.name.startsWith (p++".")) := by
    intro p
    rw [name,Bool.eq_iff_iff]
    simp only [Bool.or_eq_true,beq_iff_eq]
    refine or_congr ⟨fun e => ascii_inj e,fun e => by rw [e]; rfl⟩ ⟨fun e => prefix_ascii (p := p++".") e,fun e => ascii_prefix (p := p++".") e⟩
  unfold Section.backwards SystemLink.backwards
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  rw [one,one]

theorem default_alloc (n : Nat) : ((default : ObjectFile).sections[n]!).alloc = false := by
  rw [show (default : ObjectFile).sections = #[] from rfl,getElem!_neg _ _ (by simp)]
  rfl

/-- A section with COMMON storage is ordinary zero-filled data. -/
theorem storage_plain (i a m owner : Nat) : let d : Contribution := ⟨i,".bss",8,3,a,m,0,owner,.empty,#[]⟩
    (d.zero = true ∧ d.tls = false ∧ d.writes = true ∧ d.code = false ∧ Case.whole d = true ∧ Case.settled d = false ∧ SystemLink.outputName d.name = ".bss") ∧
      Case.mergeable d = false ∧ SystemLink.backwards d = false := by
  have merge : Case.mergeable (⟨i,".bss",8,3,a,m,0,owner,.empty,#[]⟩ : Contribution) = false := by show (3 &&& 0x10 != 0) = false; decide
  have tls : (⟨i,".bss",8,3,a,m,0,owner,.empty,#[]⟩ : Contribution).tls = false := by show (3 &&& 0x400 != 0) = false; decide
  have out : SystemLink.outputName ".bss" = ".bss" := by decide
  refine ⟨⟨rfl,tls,by show (3 &&& 1 != 0) = true; decide,by show (3 &&& 4 != 0) = false; decide,?_,?_,out⟩,merge,?_⟩
  · unfold Case.whole
    rw [merge]
    rfl
  · unfold Case.settled
    dsimp only
    rw [tls,out]
    decide
  · unfold SystemLink.backwards
    dsimp only
    decide

/-- The sections of the link are those of the inputs, and COMMON storage. -/
theorem sources {r : Resolved} (link : c.link = SystemLink.Linkage.make r) (files : r.files.size = x.size) (same : ∀ i < x.size, SameObject x[i]! r.files[i]!)
    (lost : ∀ f < x.size, ∀ n, r.dropped[f]!.contains n = dropped x f n) (drops : r.dropped.size = r.files.size)
    (rows : ∀ (k : Nat) (g : SystemLink.Global) (n a : Nat), r.globals[k]? = some g → g.owner = .common n a →
      n = (commonSize x (letters g.name)).1 ∧ a = max 1 (commonSize x (letters g.name)).2)
    (unique : ∀ (k k' : Nat) (g g' : SystemLink.Global), r.globals[k]? = some g → r.globals[k']? = some g' → g.name = g'.name → k = k')
    (taken : ∀ i < c.program.atoms.size, Taken c.link.source c.program.atoms[i]!) (typed : c.typed = true) :
    Sources x c (storageOf c.link x.size) ∧ ∀ q : Nat × Nat, x.size ≤ q.1 → storageOf c.link x.size q = none → (origin_ c q).alloc = false := by
  have source : c.link.source = SystemLink.Linkage.allocate r := by rw [link]; rfl
  have stored := SystemLink.Linkage.allocate_stored r
  have file_ : ∀ f < x.size, c.link.source.files[f]! = r.files[f]! := by
    intro f lt
    rw [source,getElem!_def,getElem!_def,stored.files f (by rwa [files])]
  have plain : ∀ q : Nat × Nat, q.1 < x.size → storageOf c.link x.size q = none := by
    intro q lt
    unfold storageOf
    rw [ite_eq_right (fun h => Nat.ne_of_lt lt h.1)]
  -- The file with COMMON storage, if there is one.
  have store : ∀ q : Nat × Nat, x.size ≤ q.1 → (∃ (k : Nat) (g : SystemLink.Global) (n a owner : Nat), r.globals[k]? = some g ∧ g.owner = .common n a ∧ storageOf c.link x.size q = some (letters g.name) ∧
      origin_ c q = ⟨q.2,".bss",8,3,a,n,0,owner,.empty,#[]⟩ ∧ ∀ q', storageOf c.link x.size q' = some (letters g.name) → q' = q) ∨
      storageOf c.link x.size q = none ∧ (origin_ c q).alloc = false := by
    intro q le
    rcases allocate_added r with e | ⟨last,ks,added⟩
    · right
      have none_ : c.link.source.files[q.1]! = default := by rw [source,e]; exact getElem!_neg _ _ (by rw [files]; exact Nat.not_lt.mpr le)
      refine ⟨?_,by unfold origin_; rw [none_]; exact default_alloc _⟩
      unfold storageOf
      rw [none_,ite_eq_right]
      rintro ⟨_,_,lt⟩
      exact absurd lt (Nat.not_lt_zero _)
    have at_ : c.link.source.files[x.size]! = last := by rw [source,added.files,← files]; exact push_new
    by_cases here : q.1 = x.size ∧ q.2 ≠ 0 ∧ q.2 < last.symbols.size
    · obtain ⟨h1,h2,h3⟩ := here
      left
      obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h2
      have lt : i < ks.length := by rw [hi,added.filled.sizes.2] at h3; exact Nat.lt_of_succ_lt_succ h3
      obtain ⟨_,g,n,a,hg,own,y,owner,s⟩ := added.filled.each i ks[i] (List.getElem?_eq_getElem lt)
      have named : storageOf c.link x.size q = some (letters g.name) := by
        unfold storageOf
        rw [h1,at_,ite_eq_left ⟨rfl,h2,h3⟩,getElem!_def,hi,y]
      refine ⟨_,g,n,a,owner,hg,own,named,?_,?_⟩
      · unfold origin_
        rw [h1,at_,getElem!_def,hi,s]
      · intro q' named'
        unfold storageOf at named'
        split at named'
        · rename_i there
          obtain ⟨g1,g2,g3⟩ := there
          rw [g1,at_] at g3 named'
          obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero g2
          have lt' : j < ks.length := by rw [hj,added.filled.sizes.2] at g3; exact Nat.lt_of_succ_lt_succ g3
          obtain ⟨_,g',n',a',hg',_,y',_⟩ := added.filled.each j ks[j] (List.getElem?_eq_getElem lt')
          rw [getElem!_def,hj,y'] at named'
          have eq := unique _ _ _ _ hg' hg (letters_eq.mp (Option.some.inj named'))
          have : j = i := by
            have once := List.pairwise_iff_getElem.mp added.filled.once
            rcases Nat.lt_trichotomy j i with less | e | less
            · exact absurd eq (once j i lt' lt less)
            · exact e
            · exact absurd eq.symm (once i j lt lt' less)
          exact Prod.ext (g1.trans h1.symm) (hj.trans ((congrArg Nat.succ this).trans hi.symm))
        · cases named'
    · right
      refine ⟨?_,?_⟩
      · unfold storageOf
        rw [ite_eq_right]
        rintro ⟨h1,h2,h3⟩
        rw [h1,at_] at h3
        exact here ⟨h1,h2,h3⟩
      · unfold origin_
        by_cases one : q.1 = x.size
        · rw [one,at_]
          have sizes := added.filled.sizes
          by_cases zero : q.2 = 0
          · rw [zero,getElem!_def,added.filled.first.1]; rfl
          · rw [getElem!_neg _ q.2 (by rw [sizes.1,← sizes.2]; exact fun lt => here ⟨one,zero,lt⟩)]; rfl
        · rw [getElem!_neg _ q.1 (by rw [source,added.files,Array.size_push,files]; exact Nat.not_lt.mpr (Nat.lt_of_le_of_ne le (Ne.symm one)))]; exact default_alloc _
  have count : ∀ f < c.link.source.files.size, x.size ≤ f → c.link.source.files[f]!.path = "<common>" := by
    intro f lt le
    rcases allocate_added r with e | ⟨last,ks,added⟩
    · rw [source,e,files] at lt; exact absurd lt (Nat.not_lt.mpr le)
    · rw [source,added.files] at lt ⊢
      rw [Array.size_push] at lt
      have : f = r.files.size := Nat.le_antisymm (Nat.le_of_lt_succ lt) (by rwa [files])
      rw [this,push_new]
      exact added.path
  have dropped_ : ∀ f < x.size, ∀ n, c.link.source.dropped[f]!.contains n = dropped x f n := by
    intro f lt n
    rw [← lost f lt n,source]
    rcases allocate_added r with e | ⟨last,ks,added⟩
    · rw [e]
    · rw [added.dropped,push_old (by rwa [drops,files])]
  have small : x.size ≤ c.link.source.files.size := by
    rw [source]
    rcases allocate_added r with e | ⟨last,ks,added⟩
    · rw [e,files]; exact Nat.le_refl _
    · rw [added.files,Array.size_push,files]; exact Nat.le_succ _
  -- One section of the link.
  have piece : ∀ i < c.program.atoms.size, Taken c.link.source c.program.atoms[i]! ∧ (c.program.atoms[i]!.data.code = false → c.data i = c.program.atoms[i]!.data) ∧
      (c.program.atoms[i]!.data.code = true → c.data i = origin_ c (from_ c i)) := by
    intro i li
    have t := taken i li
    refine ⟨t,data_plain,fun code => ?_⟩
    unfold Case.data
    dsimp only
    rw [code,ite_eq_right (by simp),ite_eq_left (by rw [← t.same.1,← t.same.2.2.2]; simp)]
  have storage_at : ∀ i < c.program.atoms.size, ∀ n, storageOf c.link x.size (from_ c i) = some n → ∃ (g : SystemLink.Global) (m a : Nat),
      (c.data i = c.program.atoms[i]!.data ∧ ∃ owner, c.data i = ⟨(from_ c i).2,".bss",8,3,a,m,0,owner,.empty,#[]⟩) ∧ n = letters g.name ∧ g.owner = .common m a ∧
        m = (commonSize x (letters g.name)).1 ∧ a = max 1 (commonSize x (letters g.name)).2 := by
    intro i li n own
    have outside : x.size ≤ (from_ c i).1 := Nat.le_of_not_lt fun lt => by rw [plain _ lt] at own; cases own
    rcases store _ outside with ⟨_,g,m,a,owner,hg,common_,named,e,_⟩ | ⟨none_,_⟩
    rotate_left
    · rw [none_] at own; cases own
    obtain ⟨t,still,_⟩ := piece i li
    have bits := t.same.2.2.1
    rw [show c.link.source.files[c.program.atoms[i]!.file]!.sections[c.program.atoms[i]!.data.index]! = _ from e] at bits
    have code : c.program.atoms[i]!.data.code = false := by unfold SystemLink.Contribution.code; rw [bits]; exact (storage_plain _ a m owner).1.2.2.2.1
    refine ⟨g,m,a,⟨still code,owner,?_⟩,Option.some.inj (own.symm.trans named),common_,rows _ g m a hg common_⟩
    rw [still code]
    rcases t.data with ⟨same_,_⟩ | ⟨_,back⟩ | mine
    · exact same_.trans e
    · rw [show c.link.source.files[c.program.atoms[i]!.file]!.sections[c.program.atoms[i]!.data.index]! = _ from e] at back
      rw [(storage_plain _ a m owner).2.2] at back; cases back
    · rw [show c.link.source.files[c.program.atoms[i]!.file]!.sections[c.program.atoms[i]!.data.index]! = _ from e] at mine
      rw [(storage_plain _ a m owner).1.2.2.2.1] at mine; cases mine
  refine ⟨⟨small,fun f lt => by rw [file_ f lt]; exact same f lt,count,dropped_,plain,?_,?_,?_,?_,?_⟩,fun q le none_ => ?_⟩
  · intro i li own
    obtain ⟨t,still,edited⟩ := piece i li
    have h1 : (from_ c i).1 < x.size := by
      apply Classical.byContradiction
      intro no
      rcases store (from_ c i) (Nat.le_of_not_lt no) with ⟨_,_,_,_,_,_,_,named,_⟩ | ⟨_,none_⟩
      · rw [own] at named; cases named
      · have := t.candidate
        unfold SystemLink.Live.candidate at this
        dsimp only at this
        rw [show c.link.source.files[c.program.atoms[i]!.file]!.sections[c.program.atoms[i]!.data.index]!.alloc = false from none_] at this
        cases this
    have ob := same _ h1
    have h2 : (from_ c i).2 < x[(from_ c i).1]!.sections.size := by
      have := t.place.2
      rw [show c.program.atoms[i]!.file = (from_ c i).1 from rfl,file_ _ h1,ob.sections.1] at this
      exact this
    have there : x[(from_ c i).1]!.sections[(from_ c i).2]? = some (x.at_ (from_ c i)) := by
      show _ = some x[(from_ c i).1]!.sections[(from_ c i).2]!
      rw [getElem!_pos x[(from_ c i).1]!.sections _ h2]; exact Array.getElem?_eq_getElem h2
    have row := ob.sections.2 _ _ there
    have ori : origin_ c (from_ c i) = r.files[(from_ c i).1]!.sections[(from_ c i).2]! := by unfold origin_; rw [file_ _ h1]
    have cand := t.candidate
    unfold SystemLink.Live.candidate at cand
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at cand
    have h3 : (x.at_ (from_ c i)).loaded = true := by
      rw [← row.loaded,← ori]; exact cand.1.1
    have h4 : dropped x (from_ c i).1 (from_ c i).2 = false := by
      rw [← dropped_ _ h1]; exact cand.2
    have h5 := t.place
    have good := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp typed c.link.source.files[c.program.atoms[i]!.file]! (by
      rw [getElem!_pos c.link.source.files _ h5.1]; exact Array.getElem_mem h5.1)) c.link.source.files[c.program.atoms[i]!.file]!.sections[c.program.atoms[i]!.data.index]! (by
        rw [getElem!_pos c.link.source.files[c.program.atoms[i]!.file]!.sections _ h5.2]; exact Array.getElem_mem h5.2)
    rw [cand.1.1] at good
    simp only [Bool.not_true,Bool.false_or] at good
    have turned : (x.at_ (from_ c i)).backwards = SystemLink.backwards (origin_ c (from_ c i)) := backwards_same (by rw [ori]; exact row.name.symm)
    have good : (origin_ c (from_ c i)).kind ≠ 0 ∧ (SystemLink.backwards (origin_ c (from_ c i)) = true → (origin_ c (from_ c i)).code = false ∧ (origin_ c (from_ c i)).kind ≠ 8 ∧
        (origin_ c (from_ c i)).size % 8 = 0) := by
      rw [Bool.and_eq_true,bne_iff_ne] at good
      refine ⟨good.1,fun yes => ?_⟩
      have := good.2
      rw [show SystemLink.backwards c.link.source.files[c.program.atoms[i]!.file]!.sections[c.program.atoms[i]!.data.index]! = true from yes] at this
      simpa [and_assoc] using this
    obtain ⟨kind,words⟩ := good
    have kind' : (x.at_ (from_ c i)).kind ≠ 0 := by rw [← row.kind,← ori]; exact kind
    refine ⟨h1,h2,?_,⟨?_,?_,?_,?_⟩,h3,h4⟩
    · cases code : c.program.atoms[i]!.data.code with
      | true =>
        have mine : (origin_ c (from_ c i)).code = true := by
          unfold SystemLink.Contribution.code at code ⊢
          rw [← code,t.same.2.2.1]
        rw [edited code,ori]
        refine contents_same ob there h3 kind' ?_
        rw [turned,Bool.eq_false_iff]
        intro yes
        rw [(words yes).1] at mine; cases mine
      | false =>
        rw [still code]
        rcases t.data with ⟨e,back⟩ | ⟨e,back⟩ | mine
        · rw [e]
          have := contents_same ob there h3 kind' (turned.trans back)
          rw [← ori] at this
          exact this
        · rw [e]
          have := contents_reversed ob there h3 kind' (by rw [← row.kind,← ori]; exact (words back).2.1) (by rw [← row.size,← ori]; exact (words back).2.2) (turned.trans back)
          rw [← ori] at this
          exact this
        · exfalso
          unfold SystemLink.Contribution.code at code mine
          rw [t.same.2.2.1,mine] at code; cases code
    · show (x.at_ (from_ c i)).name = _
      rw [t.same.1,← row.name,← ori]; rfl
    · rw [t.same.2.1]
      exact (congrArg Contribution.kind ori).trans row.kind
    · rw [t.same.2.2.1]
      exact (congrArg Contribution.flags ori).trans (row.flags h3)
    · rw [t.same.2.2.2]
      exact (congrArg Contribution.size ori).trans row.size
  -- COMMON storage.
  · intro i li n own
    obtain ⟨g,m,a,⟨e,owner,data⟩,rfl,_,size,align⟩ := storage_at i li n own
    refine ⟨by rw [← e,data],?_⟩
    rw [data]
    obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := (storage_plain (from_ c i).2 a m owner).1
    exact ⟨size,align,a1,a2,a3,a4,a5,a6,a7⟩
  · intro i li n own
    obtain ⟨_,_,_,⟨_,_,data⟩,_⟩ := storage_at i li n own
    rw [data]
  · intro p q n hp hq
    have outside : x.size ≤ q.1 := Nat.le_of_not_lt fun lt => by rw [plain q lt] at hq; cases hq
    rcases store q outside with ⟨_,_,_,_,_,_,_,named,_,once⟩ | ⟨none_,_⟩
    · rw [hq] at named
      cases named
      exact once p hp
    · rw [none_] at hq; cases hq
  · intro q n hq
    have outside : x.size ≤ q.1 := Nat.le_of_not_lt fun lt => by rw [plain q lt] at hq; cases hq
    rcases store q outside with ⟨_,_,_,_,_,_,_,_,e,_⟩ | ⟨none_,_⟩
    · rw [e]; exact (storage_plain _ _ _ _).2.1
    · rw [none_] at hq; cases hq
  · rcases store q le with ⟨_,_,_,_,_,_,_,named,_⟩ | ⟨_,yes⟩
    · rw [none_] at named; cases named
    · exact yes

/-! ## The sections that the Lean linker chooses -/

open SystemLink.Live (candidate at')

theorem backwards_implicit {d : Contribution} (quiet : SystemLink.Live.implicit d = false) : SystemLink.backwards d = false := by
  rw [Bool.eq_false_iff]
  intro yes
  have : SystemLink.Live.implicit d = true := by
    unfold SystemLink.backwards at yes
    unfold SystemLink.Live.implicit
    simp only [Bool.or_eq_true,beq_iff_eq] at yes
    rw [show ".ctors"++"." = ".ctors." by decide,show ".dtors"++"." = ".dtors." by decide] at yes
    rcases yes with (e | e) | (e | e) <;> simp [e]
  rw [this] at quiet; cases quiet

theorem named_forward {d : Contribution} (named : SystemLink.Frames.named d = true) : SystemLink.backwards d = false := by
  unfold SystemLink.Frames.named at named
  rw [← backwards_same (s := {(default : Section) with name := ascii ".eh_frame"}) (d := d) (by rw [beq_iff_eq.mp named])]
  decide

/-- Each section of a plan is one of its files. Unwind records can be incomplete. -/
theorem plan_atoms {whole : SystemLink.Fate} {number : Std.HashMap String Nat} {inputs : List SystemLink.Input} {fate : SystemLink.Fate} {atoms : List Atom} {source : Resolved}
    (chose : SystemLink.trim inputs whole number = .ok (fate,atoms)) (machine : fate.options.machine = .x86) (script : whole.table = none) (link : source = fate.link.source)
    (index : ∀ f n, candidate source f n = true → (at' source f n).index = n) :
    ∀ a ∈ atoms, Taken source a ∨ SystemLink.Frames.named a.data = true ∧ candidate source a.file a.data.index = true ∧
      SystemLink.Frames.named (at' source a.file a.data.index) = true := by
  obtain ⟨gathered,_,trimmed⟩ := SystemLink.trim_exact chose
  have table : fate.table = none := trimmed.table.trans script
  unfold SystemLink.gather at gathered
  obtain ⟨chosen,selected,gathered⟩ := CoreLink.bind_ok.mp gathered
  obtain ⟨adapted,ha,he⟩ := CoreLink.bind_ok.mp gathered
  obtain ⟨out,list,sel⟩ := SystemLink.Live.select_exact selected
  intro a mem
  obtain ⟨b,hb,edited⟩ := SystemLink.list_mapM he a mem
  obtain ⟨d,hc,fits⟩ := SystemLink.list_mapM ha _ hb
  rw [list] at hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  obtain ⟨at_,there⟩ := sel.files p hp
  obtain ⟨lt,inside⟩ := SystemLink.Live.candidate_place there
  rw [← link] at there lt inside
  have number := index _ _ there
  rw [link] at number
  have shape := (SystemLink.adapt_fitted fits).trans (SystemLink.edit_fitted edited)
  have fl : a.file = p.1.1 := shape.file.trans at_
  cases named : SystemLink.Frames.named (at' fate.link.source p.1.1 p.1.2) with
  | true =>
    right
    obtain ⟨rs,keep,_,_,_,only,_⟩ := sel.frames _ _ (SystemLink.Live.candidate_place (sel.files p hp).2) (sel.files p hp).2 named
    have data : p.2.data = SystemLink.Frames.rebuild (at' fate.link.source p.1.1 p.1.2) rs keep fate.link.source.machine := by rw [only p.2 hp]
    have ix : a.data.index = p.1.2 := by
      rw [shape.index,data]
      exact number
    rw [fl,ix]
    refine ⟨?_,there,by rw [link]; exact named⟩
    unfold SystemLink.Frames.named at named ⊢
    rw [shape.name,data]
    exact named
  | false =>
    left
    have data := sel.copied p hp named
    have ix : a.data.index = p.1.2 := by
      rw [shape.index,data]
      exact number
    have adapted_ : b.data = at' fate.link.source p.1.1 p.1.2 ∧ SystemLink.backwards (at' fate.link.source p.1.1 p.1.2) = false ∨
        b.data = SystemLink.reversed (at' fate.link.source p.1.1 p.1.2) 8 ∧ SystemLink.backwards (at' fate.link.source p.1.1 p.1.2) = true := by
      unfold Fate.adapt at fits
      rw [table,data] at fits
      have word : fate.options.machine.word = 8 := by rw [machine]; rfl
      rw [word] at fits
      dsimp only at fits
      rw [ite_eq_right (by simp [show (SystemLink.Scripted.Storage.ordinary == SystemLink.Scripted.Storage.reserved) = false from rfl])] at fits
      generalize at' fate.link.source p.1.1 p.1.2 = d at fits data ⊢
      cases back : SystemLink.backwards d with
      | false =>
        rw [back,Bool.false_and,ite_eq_right Bool.false_ne_true] at fits
        cases fits
        exact .inl ⟨data,rfl⟩
      | true =>
        have out : [".init_array",".fini_array"].contains (SystemLink.outputName d.name) = true := by
          have : isNamed d.name ".ctors" = true ∨ isNamed d.name ".dtors" = true := by
            unfold SystemLink.backwards at back
            exact Bool.or_eq_true_iff.mp back
          rcases this with e | e
          · rw [outputName_family (by simp) e]; decide
          · rw [outputName_family (by simp) e]; decide
        rw [back,Bool.true_and,out,ite_eq_left rfl] at fits
        cases fits
        exact .inr ⟨rfl,rfl⟩
    have edited_ : (at' fate.link.source p.1.1 p.1.2).code = false → a.data = b.data := by
      intro code
      have code_ : b.data.code = false := by
        rcases adapted_ with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> exact code
      unfold SystemLink.edit at edited
      dsimp only at edited
      obtain ⟨new,run,edited⟩ := CoreLink.bind_ok.mp edited
      cases edited
      have m : fate.options.machine = .x86 := machine
      have same : new = b.data := by
        unfold SystemLink.Edit.run at run
        rw [m] at run
        simp only [beq_self_eq_true,ite_true] at run
        unfold SystemLink.Lower.run SystemLink.Lower.runShed at run
        rw [code_] at run
        simp only [Bool.false_and,Bool.not_false,ite_true] at run
        have each : (if fate.options.alone = true then (Except.ok b.data : SystemLink.Result Contribution) else if fate.link.sheds fate.options = true then .ok b.data else pure b.data) =
            .ok b.data := by split <;> (try split) <;> rfl
        rw [each] at run
        cases run
        rfl
      rw [same]
    have kinds : a.data.kind = (at' fate.link.source p.1.1 p.1.2).kind := by
      have one : a.data.kind = b.data.kind := by
        unfold SystemLink.edit at edited
        obtain ⟨new,run,edited⟩ := CoreLink.bind_ok.mp edited
        cases edited
        rfl
      rw [one]
      rcases adapted_ with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> rfl
    constructor
    · rw [fl,ix]; exact ⟨lt,inside⟩
    · rw [fl,ix]; exact there
    · rw [fl,ix,link]
      exact ⟨shape.name.trans (congrArg Contribution.name data),kinds,shape.flags.trans (congrArg Contribution.flags data),shape.size.trans (congrArg Contribution.size data)⟩
    · rw [fl,ix,link]
      cases code : (at' fate.link.source p.1.1 p.1.2).code with
      | true => exact .inr (.inr (by first | exact code | rfl))
      | false =>
        rw [edited_ code]
        rcases adapted_ with h | h
        · exact .inl h
        · exact .inr (.inl h)

end Short
