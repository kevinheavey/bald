import ShortNamedProofs
import ShortSelectProofs
import SystemLinkResolvedProofs

/-! Where the detailed description takes a name for one that has to exist, the short one finds a symbol of an object that insists on it, or an option. -/
namespace Short
open SystemLink (Choosing Options Resolved Entered ObjectFile referenceName definedNames)
open SystemLink.Meaning
open CoreLink (letters)

/-- The Lean linker chose the objects that the short description chose, in the same order. -/
structure SameObjects (x : Inputs) (ch : Choosing) : Prop where
  size : ch.files.size = (plainObjects x).size
  same : ∀ f < (plainObjects x).size, SameObject (plainObjects x)[f]! ch.files[f]!
  /-- Each file has its place in the order of the command. -/
  listed : ∀ f < ch.files.size, SystemLink.Loaded.object f ∈ ch.order

/-- An object insists on the name: it can't do without it. -/
def Needs (x : Inputs) (n : Name) : Prop := ∃ o ∈ objects x, ∃ s ∈ o.symbols, s.name = n ∧ s.bind ≠ 0 ∧ s.bind ≠ 2

/-- Each object of the search has a file. -/
theorem ordered_file {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} {ch : Choosing} {es : List Entered} (h : ch.History base needs es) {f : Nat}
    (mem : SystemLink.Loaded.object f ∈ ch.order) : f < ch.files.size := by
  obtain ⟨i,lt,at_⟩ := Array.mem_iff_getElem.mp mem
  have at_ : ch.order[i]? = some (.object f) := by rw [Array.getElem?_eq_getElem lt,at_]
  cases i with
  | zero => rw [h.start] at at_; cases at_
  | succ i =>
    have li : i < es.length := by have := h.length; omega
    have entered := h.order i es[i] (List.getElem?_eq_getElem li)
    cases e : es[i] with
    | object a b d =>
      rw [e] at entered
      obtain ⟨g,here,file,_⟩ := entered
      rw [here] at at_
      cases at_
      exact (Array.getElem?_eq_some_iff.mp file).1
    | shared l s =>
      rw [e] at entered
      obtain ⟨k,here,_⟩ := entered
      rw [here] at at_; cases at_

theorem plain_names {n : String} (plain : n.splitOn "@" = [n]) : referenceName n = n ∧ (definedNames n).headD n = n := by
  unfold referenceName SystemLink.splitVersion definedNames
  rw [plain]
  exact ⟨rfl,rfl⟩

/-- Only the undefined and COMMON rows contribute strong notes. Compare their effective
names, allowing references such as f@V and unrelated definitions such as f@@V. -/
structure RequestObject (o : Object) (f : ObjectFile) : Prop where
  count : f.symbols.size = o.symbols.size
  first : ∀ s, o.symbols[0]? = some s → s.bind = 0
  symbols : ∀ i s, o.symbols[i]? = some s → i ≠ 0 → let y := f.symbols[i]!
    y.binding = s.bind ∧
    (y.location = .undefined ↔ s.place = 0) ∧ (y.location = .common ↔ s.common = true) ∧
    (y.location = .undefined → letters (referenceName y.name) = s.name) ∧
    (y.location = .common → letters ((definedNames y.name).headD y.name) = s.name)
  /-- A definition has its name, and `f@@V` also counts for `f@V`. -/
  defines : ∀ i s, o.symbols[i]? = some s → i ≠ 0 → f.symbols[i]!.location ≠ .undefined → ∀ m ∈ definedNames f.symbols[i]!.name,
    letters m = s.name ∨ (splitName (letters m)).2.isSome = true ∧ (splitName (letters m)).1 = s.name

structure RequestObjects (x : Inputs) (files : Array ObjectFile) : Prop where
  size : files.size = (plainObjects x).size
  same : ∀ f < (plainObjects x).size, RequestObject (plainObjects x)[f]! files[f]!

theorem SameObjects.requests {x : Inputs} {ch : Choosing} (h : SameObjects x ch) : RequestObjects x ch.files := by
  refine ⟨h.size,fun f lt => ?_⟩
  have o := h.same f lt
  refine ⟨o.count,fun s at_ => (o.first s at_).1,fun i s row ne => ?_,fun i s row ne _ m mem => ?_⟩
  rotate_left
  · obtain ⟨name,_⟩ := o.symbols i s row ne
    have plain := o.plain i (o.count ▸ (Array.getElem?_eq_some_iff.mp row).1)
    unfold definedNames at mem
    rw [plain] at mem
    exact .inl (by rw [List.mem_singleton.mp mem,name])
  obtain ⟨name,bind,_,_,place⟩ := o.symbols i s row ne
  have plain := plain_names (o.plain i (o.count ▸ (Array.getElem?_eq_some_iff.mp row).1))
  refine ⟨bind,?_,?_,fun _ => by rw [plain.1,name],fun _ => by rw [plain.2,name]⟩
  all_goals
    rcases place with ⟨a,b,d,_⟩ | ⟨a,b,d,_⟩ | ⟨a,b,d,_⟩ | ⟨a,b,d,_⟩ <;> simp [a,b,d]

/-- A symbol that insists on a name does so in both descriptions. A linker only gives storage to a tentative definition that isn't weak. -/
theorem needs_from {x : Inputs} {ch : Choosing} (same : RequestObjects x ch.files) {n : String} {f i : Nat} (inside : f < ch.files.size) (there : Mentioned ch n f i)
    (storage : ∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.common = true → s.bind ≠ 2) (insists : Insists ch n f i) : Needs x (letters n) := by
  have lt : f < (plainObjects x).size := same.size ▸ inside
  have o := same.same f lt
  have li : i < (plainObjects x)[f]!.symbols.size := o.count ▸ there.symbol.2
  have row : (plainObjects x)[f]!.symbols[i]? = some (plainObjects x)[f]!.symbols[i]! := by rw [getElem!_pos _ i li]; exact Array.getElem?_eq_getElem li
  have mo : (plainObjects x)[f]! ∈ plainObjects x := by rw [getElem!_pos _ f lt]; exact Array.getElem_mem lt
  have ms : (plainObjects x)[f]!.symbols[i]! ∈ (plainObjects x)[f]!.symbols := Array.mem_of_getElem? row
  obtain ⟨bind,_,tentative,ref,def_⟩ := o.symbols i _ row (by have := there.symbol.1; omega)
  have global := there.global
  rw [bind] at global
  have found : (plainObjects x)[f]!.symbols[i]!.name = letters n ∧ (plainObjects x)[f]!.symbols[i]!.bind ≠ 2 := by
    rcases insists with ⟨un,firm,called⟩ | ⟨common,called⟩
    · exact ⟨by rw [← ref un,called],bind ▸ firm⟩
    · exact ⟨by rw [← def_ common,called],storage _ mo _ ms (tentative.mp common)⟩
  obtain ⟨k,lk,at_⟩ := Array.mem_iff_getElem.mp mo
  generalize (plainObjects x)[f]! = o at mo ms found global at_
  generalize o.symbols[i]! = s at ms found global
  refine ⟨_,Array.mem_mapIdx.mpr ⟨k,lk,by rw [at_]⟩,_,Array.mem_map_of_mem ms,?_⟩
  unfold Symbol.settled
  split <;> exact ⟨found.1,global,found.2⟩

/-- The objects only refer to the name, or have tentative definitions of it. -/
def OnlyRefers (x : Inputs) (n : Name) : Prop := ∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.name = n → s.bind ≠ 0 → s.place = 0 ∨ s.common = true

/-- Each file of the search is in the order of the command, or one with the same contents. -/
theorem ordered_same {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} {ch : Choosing} {es : List Entered} (h : ch.History base needs es) {f : Nat}
    (lt : f < ch.files.size) : ∃ g, SystemLink.Loaded.object g ∈ ch.order ∧ ch.files[g]! = ch.files[f]! := by
  have mem : ch.files[f]! ∈ ch.files.toList := by rw [getElem!_pos ch.files f lt]; exact Array.mem_toList_iff.mpr (Array.getElem_mem lt)
  rw [h.files] at mem
  obtain ⟨⟨a,b,d⟩,there,same⟩ := List.mem_map.mp mem
  obtain ⟨e,me,object⟩ := List.mem_filterMap.mp there
  obtain ⟨i,li,rfl⟩ := List.getElem_of_mem me
  have entered := h.order i _ (List.getElem?_eq_getElem li)
  cases e : es[i] with
  | shared l s => rw [e] at object; cases object
  | object a' b' d' =>
    rw [e] at object entered
    cases object
    obtain ⟨g,at_,file,_⟩ := entered
    exact ⟨g,Array.mem_of_getElem? at_,by rw [getElem!_def ch.files g,file]; exact same⟩

/-- And back: a symbol that insists in the short description does so in the Lean linker, if it is no definition. -/
theorem insists_from {x : Inputs} {ch : Choosing} (same : RequestObjects x ch.files)
    (listed : ∀ f < ch.files.size, ∃ g, SystemLink.Loaded.object g ∈ ch.order ∧ ch.files[g]! = ch.files[f]!) {n : String} (only : OnlyRefers x (letters n)) (needs : Needs x (letters n)) :
    ∃ f i, Mentioned ch n f i ∧ Insists ch n f i := by
  obtain ⟨_,mo',_,ms',name,global,firm⟩ := needs
  obtain ⟨k,lk,rfl⟩ := Array.mem_mapIdx.mp mo'
  have mo := Array.getElem_mem lk
  generalize (plainObjects x)[k] = o at mo ms'
  obtain ⟨s,ms,rfl⟩ := Array.mem_map.mp ms'
  clear mo' ms'
  have kept : (s.settled x k).name = s.name ∧ (s.settled x k).bind = s.bind := by unfold Symbol.settled; split <;> exact ⟨rfl,rfl⟩
  rw [kept.1] at name
  rw [kept.2] at global firm
  have only := only o mo s ms name global
  obtain ⟨f,lt,rfl⟩ := Array.mem_iff_getElem.mp mo
  obtain ⟨i,li,rfl⟩ := Array.mem_iff_getElem.mp ms
  have o := same.same f lt
  rw [getElem!_pos (plainObjects x) f lt] at o
  have row := Array.getElem?_eq_getElem li
  have ne : i ≠ 0 := by rintro rfl; exact global (o.first _ row)
  have lf : i < ch.files[f]!.symbols.size := by rw [o.count]; exact li
  obtain ⟨bind,un,common,ref,def_⟩ := o.symbols i _ row ne
  obtain ⟨g,order,twin⟩ := listed f (same.size ▸ lt)
  refine ⟨g,i,⟨order,⟨by omega,by rw [twin]; exact lf⟩,by rw [twin,bind]; exact global⟩,?_⟩
  unfold Insists
  rw [twin]
  rcases only with z | z
  · exact .inl ⟨un.mpr z,by rw [bind]; exact firm,SystemLink.letters_injective ((ref (un.mpr z)).trans name)⟩
  · exact .inr ⟨common.mpr z,SystemLink.letters_injective ((def_ (common.mpr z)).trans name)⟩

/-- No object defines the name, not even as the default version `f@@V` of `f@V`. -/
def Clear (x : Inputs) (n : Name) : Prop := ∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.bind ≠ 0 → s.place ≠ 0 →
  s.name ≠ n ∧ ((splitName n).2.isSome = true → s.name ≠ (splitName n).1)

/-- Then no object of the search has a definition for it. -/
theorem no_offer {x : Inputs} {ch : Choosing} (same : RequestObjects x ch.files) {q : SystemLink.Request} {files : List SystemLink.Input} {es : List Entered}
    (chosen : q.Chooses files ch es) (machine : q.machine = .x86) {n : String} (clear : Clear x (letters n)) :
    ∀ a b lost, Entered.object a b lost ∈ es → ∀ o ∈ (a.summary lost).offers, o.name ≠ n := by
  intro a b lost mem offer mo name
  have x86 := chosen.history.machine _ mem
  dsimp only at x86
  rw [chosen.settings.2,machine] at x86
  obtain ⟨before,after,split_⟩ := List.append_of_mem mem
  have tidied := (chosen.history.groups before a b lost after split_).1
  rw [tidy_x86 x86] at tidied
  cases tidied
  have there : a ∈ ch.files.toList := by
    rw [chosen.history.files]
    exact List.mem_map.mpr ⟨_,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,rfl⟩
  obtain ⟨f,lt,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp there)
  have lx : f < (plainObjects x).size := same.size ▸ lt
  have o := same.same f lx
  rw [← getElem!_pos ch.files f lt] at mo
  obtain ⟨i,range,bind,defined,_,called,_⟩ := ((ch.files[f]!.summary_exact lost).1 offer).mp mo
  rw [List.mem_range'_1] at range
  have li : i < (plainObjects x)[f]!.symbols.size := by rw [← o.count]; omega
  have row : (plainObjects x)[f]!.symbols[i]? = some (plainObjects x)[f]!.symbols[i]! := by rw [getElem!_pos _ i li]; exact Array.getElem?_eq_getElem li
  obtain ⟨bind_,un,_⟩ := o.symbols i _ row (by omega)
  have clear := clear _ (by rw [getElem!_pos _ f lx]; exact Array.getElem_mem lx) _ (Array.mem_of_getElem? row) (by rw [← bind_]; exact bind) fun z => defined (un.mpr z)
  rcases o.defines i _ row (by omega) defined _ called with eq | ⟨version,eq⟩
  · exact clear.1 (by rw [← eq,name])
  · rw [name] at version eq
    exact clear.2 version eq.symm

theorem Clear.only {x : Inputs} {n : Name} (h : Clear x n) : OnlyRefers x n := by
  intro o mo s ms name bind
  by_cases z : s.place = 0
  · exact .inl z
  · exact absurd name (h o mo s ms bind z).1

/-- **The Lean linker insists on a name exactly if an object does, or an option of the command.** No option lets it leave out names that are missing. The second part is about
names that no object defines. -/
theorem firm_from {o : Options} {inputs : List SystemLink.Input} {fate : SystemLink.Fate} {index : Std.HashMap String Nat} (ok : SystemLink.settleNames o inputs = .ok (fate,index))
    (strict : o.tolerant = false ∧ o.ignored = []) : ∃ r script m files ch es, SystemLink.resolve o (SystemLink.supplied o inputs) = .ok (r,script) ∧ r.files = ch.files ∧ SystemLink.Searched o inputs files ∧ (SystemLink.asking o m).Chooses files ch es ∧
      fate.link.source.libraries = ch.libraries ∧ fate.link.source.Indexed ∧
      (∀ (k : Nat) g, fate.link.source.globals[k]? = some g → g.excused = false) ∧
      -- What a library needs, and which one the finished link takes for a name.
      (∀ (k : Nat) g, fate.link.source.globals[k]? = some g → g.wanted = true →
        ∃ l ∈ ch.libraries.toList, ∃ y ∈ l.symbols, y.defined = false ∧ y.binding ≠ 2 ∧ y.wanted = g.name) ∧
      (∀ (k : Nat) g, fate.link.source.globals[k]? = some g → (∀ moves, g.owner ≠ .layout moves) → g.name ∉ o.definitions.map (·.name) → ¬SystemLink.Forgone o ch g →
        ∀ l j, g.owner = .shared l j ↔ (ch.owner g.name).1 = .shared l j) ∧
      ∀ {x : Inputs}, RequestObjects x ch.files → (∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.common = true → s.bind ≠ 2) →
        (∀ (k : Nat) (g : SystemLink.Global), fate.link.source.globals[k]? = some g → g.firm = true → g.name ∈ (SystemLink.request o).wanted ∨ Needs x (letters g.name)) ∧
        ∀ n : String, n ∉ o.definitions.map (·.name) → OnlyRefers x (letters n) → n ∈ (SystemLink.request o).wanted ∨ Needs x (letters n) →
          ∃ k g, fate.link.source.index[n]? = some k ∧ fate.link.source.globals[k]? = some g ∧ g.name = n ∧ g.firm = true := by
  obtain ⟨r,script,m,files,ch,es,log,resolved,files_,searched,chosen,libs,⟨marks,exact_,seen⟩,all⟩ := SystemLink.settleNames_resolved ok
  refine ⟨r,script,m,files,ch,es,resolved,files_,searched,chosen,libs,exact_,?_,fun k g row wants => ?_,fun k g row placed free bound l j => ?_,fun same storage => ⟨fun k g at_ firm => ?_,fun n free only needs => ?_⟩⟩
  · intro k g row
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases (all k g row).excused yes with no | no
    · rw [strict.1] at no; cases no
    · rw [strict.2] at no; cases no
  · obtain ⟨m,mem,name,wants⟩ := (all k g row).wanted wants
    obtain ⟨l,_,y,my,rest⟩ := wanted_note.mp ⟨m,(marks m fun e => by rw [e] at wants; cases wants).mp mem,name,wants⟩
    have lt : l < ch.libraries.size := by
      apply Classical.byContradiction
      intro no
      rw [getElem!_neg ch.libraries l no] at my
      exact absurd my (Array.not_mem_empty _)
    exact ⟨_,Array.mem_toList_iff.mpr (by rw [getElem!_pos ch.libraries l lt]; exact Array.getElem_mem lt),y,my,rest⟩
  · exact (all k g row).shared placed free bound l j
  · have settled := all k g at_
    unfold SystemLink.Global.firm at firm
    rcases Bool.or_eq_true_iff.mp firm with strong | excused
    · obtain ⟨m,mem,name,strong⟩ := settled.strong strong
      rcases strong_note.mp ⟨m,(marks m fun e => by rw [e] at strong; cases strong).mp mem,name,strong⟩ with root | ⟨f,i,there,insists⟩
      · exact .inl root
      · exact .inr (needs_from same (ordered_file chosen.history there.file) there storage insists)
    · rcases settled.excused excused with no | no
      · rw [strict.1] at no; cases no
      · rw [strict.2] at no; cases no
  · obtain ⟨m,mem,name,strong⟩ := (strong_note (c := ch)).mpr (needs.imp id (insists_from same (fun _ lt => ordered_same chosen.history lt) only))
    have mem := (marks m fun e => by rw [e] at strong; cases strong).mpr mem
    obtain ⟨k,at_⟩ := Option.isSome_iff_exists.mp (name ▸ seen m mem)
    obtain ⟨g,row,called⟩ := exact_ n k at_
    refine ⟨k,g,at_,row,called,?_⟩
    unfold SystemLink.Global.firm
    rcases (all k g row).needed ⟨m,mem,name.trans called.symm,strong⟩ with yes | (no | no) | no
    · rw [yes]; rfl
    · rw [strict.1] at no; cases no
    · rw [strict.2] at no; cases no
    · exact absurd (called ▸ no) free

/-- The same symbols in a library, for both descriptions. -/
structure SharedAlike (o : Object) (lib : SystemLink.SharedFile) : Prop where
  same : SameLibrary o.rows lib
  usual : ∀ r ∈ o.rows, UsualRow r
  small : ∀ r ∈ o.rows, r.visibility < 4

/-- A name that a library defines is one that the short description finds in a library, with this version or, if the definition isn't hidden, without one. -/
theorem given_supplied {x : Inputs} {libs : List SystemLink.SharedFile} (same : SameLibraries SharedAlike (libraries x) libs) {l : SystemLink.SharedFile} (ml : l ∈ libs)
    {y : SystemLink.SharedSymbol} (my : y ∈ l.symbols) (defined : y.defined = true) {n : Name} (name : letters y.name = n) {v : Option Name}
    (version : v.elim (y.hidden = false) fun w => y.version.map letters = some w) : (supplied x (v.elim n (versioned n))).isSome = true := by
  obtain ⟨o,mo,a⟩ := same.right _ ml
  have found : ∃ r ∈ o.rows, r.defines = true ∧ v.elim n (versioned n) ∈ r.names := by
    cases v with
    | none =>
      obtain ⟨r,mr,_,d,has⟩ := symbol_row a.same a.usual a.small my defined (n := y.name) (.inl ⟨version,rfl⟩)
      exact ⟨r,mr,d,name ▸ has⟩
    | some w =>
      obtain ⟨u,at_,text⟩ := Option.map_eq_some_iff.mp version
      obtain ⟨r,mr,_,d,has⟩ := symbol_row a.same a.usual a.small my defined (.inr ⟨u,at_,rfl⟩)
      rw [letters_versioned,name,text] at has
      exact ⟨r,mr,d,has⟩
  obtain ⟨r,mr,d,has⟩ := found
  unfold supplied
  rw [List.findSome?_isSome_iff]
  refine ⟨o,mo,?_⟩
  rw [Option.isSome_map,List.find?_isSome]
  exact ⟨r,mr,by simp [d,has]⟩

variable {c : Case} {moves : Bool} {ch : Choosing}

/-- What stands before the version. -/
theorem base_name {n : Name} (bare : 64 ∉ n) (v : Name) : (splitName n).1 = n ∧ (splitName (versioned n v)).1 = n := by
  have base : ∀ m : Name, (splitName m).1 = m.takeWhile (· != 64) := by
    intro m
    unfold splitName
    dsimp only
    split <;> rfl
  have all : ∀ a ∈ n, (a != 64) = true := fun a ma => by simp; rintro rfl; exact bare ma
  constructor
  · rw [base]; simpa using List.takeWhile_append_of_pos (l₂ := []) all
  · rw [base]
    unfold versioned
    rw [List.append_assoc,List.takeWhile_append_of_pos all]
    simp

/-- A row that defines a name is one that the loader finds under it. -/
theorem Loaded.defined_found (h : Loaded c moves) (ok : c.hashed = true) (tagged : tags c.bytes ≠ []) (readable : ∀ i < c.places.count, (c.view.symbol c.bytes i).isSome = true)
    {i : Nat} (inside : i < c.places.count) (place : (nameRow c.bytes i).place ≠ 0) : ∃ t ∈ tables c.bytes, i ∈ t (nameRow c.bytes i).name := by
  obtain ⟨s,at_⟩ := Option.isSome_iff_exists.mp (readable i inside)
  have defined : s.defined = true := by
    have := linked_symbol h.mappable h.read at_
    cases tag6 : tag c.bytes 0x6ffffff0 with
    | none => exact (this.2 tag6).2.1.mpr place
    | some _ => obtain ⟨_,row⟩ := this.1 (by rw [tag6]; rfl); exact row.defined.mpr place
  have known : Known c i := ⟨inside,by rw [at_]; simp [defined]⟩
  obtain ⟨some_,rows⟩ := h.table_rows ok tagged (by omega) (.inl ⟨i,known⟩) readable
  obtain ⟨t,mt⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨_,_,low,all⟩ := rows t mt
  exact ⟨t,mt,(all _ _).mpr ⟨low i known,inside,rfl⟩⟩

/-- An input insists on the name, as `Requests.names` has it. -/
def InputInsists (x : Inputs) (r : Request) (n : Name) : Prop := n ∈ r.asked ∨ ∃ o ∈ objects x, ∃ s ∈ o.symbols, s.name = n ∧ s.bind ≠ 0 ∧ s.bind ≠ 2

/-- A name for which the detailed description lets a file insist is one that the short one lets it insist on. `spelt` is the name in the inputs, with the
version of the row or without. -/
theorem insists_base {x : Inputs} {r : Request} {name : Name} (bare : 64 ∉ name) {v : Option Name} {n : Name} (spelt : n = name ∨ ∃ w ∈ v, n = versioned name w)
    (insists : InputInsists x r n) : ∃ n, InputInsists x r n ∧ (splitName n).1 = name := by
  refine ⟨n,insists,?_⟩
  rcases spelt with rfl | ⟨w,_,rfl⟩
  · exact (base_name bare []).1
  · exact (base_name bare w).2

/-- A late call that a library wants is `Idle`, unless a library has the name. -/
theorem late_idle {x : Inputs} {r : Request} {b : ByteArray} {e : Fixup} (program : r.shared = true → "defs" ∈ r.settings) (kind : e.kind = 7) (late : eager b = false)
    (version : (nameRow b e.symbol).version = none) (value : (nameRow b e.symbol).value = 0) {libs : List SystemLink.SharedFile}
    (same : SameLibraries SharedAlike (libraries x) libs) {l : SystemLink.SharedFile} (ml : l ∈ libs) {y : SystemLink.SharedSymbol} (my : y ∈ l.symbols)
    (open_ : y.defined = false) (firm : y.binding ≠ 2) {n : String} (wanted : y.wanted = n) (name : letters n = (nameRow b e.symbol).name) :
    (supplied x (nameRow b e.symbol).name).isSome = true ∨ Idle x r b e := by
  cases has : supplied x (nameRow b e.symbol).name with
  | some _ => exact .inl rfl
  | none =>
    obtain ⟨o,mo,a⟩ := same.right _ ml
    obtain ⟨j,at_⟩ := Array.getElem?_of_mem my
    have lt := (Array.getElem?_eq_some_iff.mp at_).1
    have row : l.symbols[j]! = y := by rw [getElem!_pos _ j lt]; exact (Array.getElem?_eq_some_iff.mp at_).2
    have asks := ((l.summary_exact {}).2 ⟨y.wanted,j,true,false⟩).mpr ⟨j,by simp [List.mem_range'_1,lt],by unfold SystemLink.SharedFile.Asks; rw [row]; exact ⟨open_,firm,rfl⟩⟩
    obtain ⟨q,mq,place,global,strong,there⟩ := (library_asks a.same a.usual).mp ⟨_,asks,wanted⟩
    exact .inr ⟨program,kind,late,version,value,has,o,mo,q,mq,place,global,strong,name ▸ there⟩

theorem jump_kind {code : Nat} (h : SystemLink.Machine.x86.request code = some .jump) : code = 7 := by
  rw [request_known] at h
  by_cases seven : code = 7
  · exact seven
  · rw [ite_eq_right seven] at h
    repeat' split at h
    all_goals cases h

/-- What a search has to do with the names of the detailed description, for `names_row`: where a firm name, a wanted one and the numbers come from. -/
structure Names (x : Inputs) (r : Request) (c : Case) : Prop where
  firm : ∀ i s, i < c.places.count → c.view.symbol c.bytes i = some s → (nameRow c.bytes i).place = 0 →
    ∀ n ∈ (CoreLink.ofLetters s.name :: s.version.toList.map fun v => CoreLink.ofLetters s.name ++ "@" ++ CoreLink.ofLetters v.2), Loaded.Firm c s.version n → InputInsists x r (letters n)
  strict : ∀ (n : String) (k : Nat), c.link.source.index[n]? = some k → c.link.source.globals[k]!.excused = false
  wanted : ∀ (n : String) (k : Nat), c.link.source.index[n]? = some k → c.link.source.globals[k]!.wanted = true →
    ∃ l ∈ c.link.source.libraries.toList, ∃ y ∈ l.symbols, y.defined = false ∧ y.binding ≠ 2 ∧ y.wanted = n
  libraries : SameLibraries SharedAlike (libraries x) c.link.source.libraries.toList
  shared : c.shared = r.shared
  defs : c.options.defs = true ↔ "defs" ∈ r.settings

/-- **The clause `Requests.names` for a row that the file doesn't define**, apart from one thing: that no input insists on a weak row is still said in the words of the
detailed description. -/
theorem Loaded.names_row (h : Loaded c moves) (ok : c.requests = true) (versions_ : c.versioned = true) (loaded : c.loaded = true) (close : Close c.bytes)
    (once : ((versions c.bytes).map (·.number)).Nodup) (low : ∀ e ∈ c.view.versions, 2 ≤ e.1 ∧ e.1 < 2^15) {e : Fixup} (mem : e ∈ entries c.bytes) (some_ : e.symbol ≠ 0)
    (inside : e.symbol < c.places.count) (open_ : (nameRow c.bytes e.symbol).place = 0) (bare : 64 ∉ (nameRow c.bytes e.symbol).name)
    (small : ∀ a ∈ (nameRow c.bytes e.symbol).name, a < 256) {x : Inputs} {r : Request} (names : Names x r c)  :
    let q := nameRow c.bytes e.symbol
    q.visibility = 0 ∧ (q.bind = 2 ∧ ¬Firm c (c.view.symbol c.bytes e.symbol >>= (·.version)) (CoreLink.ofLetters q.name) ∨ q.bind ≠ 2 ∧
      (∃ n, InputInsists x r n ∧ (splitName n).1 = q.name) ∧ ((supplied x (q.version.elim q.name fun v => versioned q.name v.2)).isSome = true ∨
        r.shared = true ∧ "defs" ∉ r.settings ∧ q.version = none ∨ Idle x r c.bytes e)) := by
  obtain ⟨s,at_,name,why,seen,_⟩ := h.requested ok loaded mem some_ inside open_
  have version := h.requested_version versions_ close once low inside open_ at_
  dsimp only at why ⊢
  refine ⟨seen,?_⟩
  have spelt : letters (CoreLink.ofLetters s.name) = s.name := CoreLink.letters_exact (by rw [name]; exact small)
  rcases why with ⟨weak,no⟩ | ⟨strong,⟨n,mn,firm⟩,from_⟩
  · refine .inl ⟨weak,fun f => no ⟨_,List.mem_cons_self ..,?_⟩⟩
    rw [at_,← name] at f
    exact f
  · refine .inr ⟨strong,?_,?_⟩
    · rw [← name] at bare ⊢
      refine insists_base bare (v := s.version.map fun v => letters (CoreLink.ofLetters v.2)) ?_ (names.firm _ s inside at_ open_ n mn firm)
      rcases List.mem_cons.mp mn with rfl | mn
      · exact .inl spelt
      · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mn
        rw [Option.mem_toList] at mv
        exact .inr ⟨_,by rw [mv]; rfl,by rw [letters_versioned,spelt]⟩
    · rw [version,← name]
      rcases from_ with ⟨shared,defs,none_,_⟩ | ⟨none_,k,mk,excused | ⟨wants,value,late,lazy⟩⟩ | given
      · exact .inr (.inl ⟨names.shared ▸ shared,fun d => (by rw [names.defs.mpr d] at defs; cases defs),by rw [none_]; rfl⟩)
      · rw [names.strict _ _ mk] at excused; cases excused
      · by_cases left : r.shared = true ∧ "defs" ∉ r.settings
        · exact .inr (.inl ⟨left.1,left.2,by rw [none_]; rfl⟩)
        · obtain ⟨l,ml,y,my,undefined,firm,called⟩ := names.wanted _ _ mk wants
          have kind : e.kind = 7 := jump_kind (by rw [← (linked_reads h.read).machine]; exact late)
          rcases late_idle (r := r) (fun y => Classical.byContradiction fun no => left ⟨y,no⟩) kind (by rw [← linked_eager h.read]; exact lazy)
            (by rw [version,none_]; rfl) value names.libraries ml my undefined firm called (by rw [spelt,name]) with has | idle
          · exact .inl (by rw [none_]; rw [← name] at has; exact has)
          · exact .inr (.inr idle)
      · obtain ⟨l,ml,y,my,defined,called,versioned_,shown⟩ := provided_from given
        refine .inl ?_
        have := given_supplied names.libraries (Array.mem_toList_iff.mpr ml) my defined called (v := s.version.map (·.2)) ?_
        · cases v : s.version <;> rw [v] at this <;> exact this
        · cases v : s.version with
          | none => exact shown v
          | some w =>
            have := versioned_ w v
            obtain ⟨u,at_u,same⟩ := Option.map_eq_some_iff.mp this
            rw [at_u]
            simp only [Option.map_some,Option.elim]
            rw [← same]

/-- The finished link leads a name that no object defines to the library that the search chose. -/
def LedTo (c : Case) (ch : Choosing) (n : String) (k : Nat) : Prop := match ch.owner n with
  | (.shared l j,_) => c.place k = .shared l j
  | _ => c.version k = none

/-- That follows from the search, unless the layout or an option gives the name an address. -/
theorem led_to {n : String} {k : Nat} {g : SystemLink.Global} (row : c.link.source.globals[k]? = some g) (placed : ∀ moves, g.owner ≠ .layout moves)
    (owner : ∀ l j, g.owner = .shared l j ↔ (ch.owner n).1 = .shared l j) : LedTo c ch n k := by
  have small := (Array.getElem?_eq_some_iff.mp row).1
  have global : c.link.isGlobal k = true := by simpa [SystemLink.Linkage.isGlobal] using small
  have own : c.link.source.globals[k]! = g := by rw [getElem!_def,row]
  have shared : ∀ l j, c.place k = .shared l j ↔ g.owner = .shared l j := by
    intro l j
    unfold Case.place SystemLink.Linkage.place
    rw [global,own]
    simp only [ite_true]
    cases e : g.owner with
    | shared a b => simp
    | layout moves => exact absurd e (placed moves)
    | _ =>
      cases c.link.definition k with
      | none => simp
      | some y =>
        simp only [Option.map_some,Option.getD_some]
        cases y.2.location <;> simp
  unfold LedTo
  split
  · rename_i l j _ e
    exact (shared l j).mpr ((owner l j).mpr (by rw [e]))
  · rename_i other
    unfold Case.version
    split
    · rename_i l j e
      have won := (owner l j).mp ((shared l j).mp e)
      cases pair : ch.owner n with
      | mk w weak => rw [pair] at won; exact (other l j weak (by rw [pair]; exact congrArg (·,weak) won)).elim
    · rfl

/-- **A weak row doesn't stand for a name on which an input insists.** `firm` is the second half of `firm_from`. Only an unresolved name must be plain. No object or
option defines it, and `library` says that the row's version is that of the library which has the name. glibc doesn't compare the libraries. -/
theorem Loaded.weak_row (h : Loaded c moves) (versions_ : c.versioned = true) (close : Close c.bytes) (once : ((versions c.bytes).map (·.number)).Nodup)
    (low : ∀ e ∈ c.view.versions, 2 ≤ e.1 ∧ e.1 < 2^15) {i : Nat} (inside : i < c.places.count) (open_ : (nameRow c.bytes i).place = 0) {s : SystemLink.View.Symbol}
    (at_ : c.view.symbol c.bytes i = some s) {n : String} (weak : ¬Firm c s.version n) {x : Inputs} {r : Request}
    (firm : ∃ k g, c.link.source.index[n]? = some k ∧ c.link.source.globals[k]? = some g ∧ g.name = n ∧ g.firm = true)
    {look : SystemLink.Outlook} {ch : Choosing} (supply : SuppliedAlike n look x ch)
    (leads : ∀ k, c.link.source.index[n]? = some k → LedTo c ch n k) (libs : c.link.source.libraries = ch.libraries)
    (library : ∀ l j lib, ch.owner n = (.shared l j,false) → ch.libraries[l]? = some lib → ∀ v ∈ s.version, lib.symbols[j]!.version.map letters = some v.2 → v.1 = letters lib.soname)
    (plain : supplied x (letters n) = none → splitName (letters n) = (letters n,none)) (own : ownDefinition x (letters n) = none) :
    asked x r [] (letters n) ≠ some ((nameRow c.bytes i).name,(nameRow c.bytes i).version) := by
  intro asks
  apply weak
  obtain ⟨k,g,index,row,_,firm⟩ := firm
  refine ⟨k,index,by rw [getElem!_def,row]; exact firm,?_⟩
  have version := h.requested_version versions_ close once low inside open_ at_
  have leads := leads k index
  unfold asked at asks
  rw [own] at asks
  dsimp only at asks
  split at asks
  · cases asks
  rw [ite_eq_right (by simp)] at asks
  split at asks
  · cases asks
  simp only [Option.some.injEq,Prod.mk.injEq] at asks
  have asks := asks.2.trans version
  unfold LedTo at leads
  rcases supply with ⟨none_,own_⟩ | ⟨o,lib,t,l,j,_,from_,at_l,own_,symbol⟩
  · rw [none_,plain none_] at asks
    rw [own_] at leads
    rw [leads]
    cases v : s.version with
    | none => rfl
    | some w => rw [v] at asks; cases asks
  · rw [from_] at asks
    rw [own_] at leads
    dsimp only at asks leads
    have there : c.link.source.libraries[l]! = lib := by rw [libs,getElem!_def,at_l]
    unfold Case.version
    rw [leads]
    dsimp only
    rw [there]
    have versions_ := symbol.version
    rw [asks] at versions_
    have library := library l j lib own_ at_l
    cases v : s.version with
    | none =>
      rw [v] at versions_
      cases u : lib.symbols[j]!.version with
      | none => rfl
      | some _ => rw [u] at versions_; cases versions_
    | some w =>
      rw [v] at versions_
      have soname := library w v versions_
      obtain ⟨u,at_u,text⟩ := Option.map_eq_some_iff.mp versions_
      rw [at_u,Option.map_some,← soname]
      exact congrArg some (Prod.ext rfl text)

end Short
