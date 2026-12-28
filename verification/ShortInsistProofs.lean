import ShortNamedProofs
import ShortSelectProofs
import SystemLinkPrepareProofs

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
    have li : i < es.length := by rw [h.length] at lt; exact Nat.lt_of_succ_lt_succ lt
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

structure RequestObjects (x : Inputs) (ch : Choosing) : Prop where
  size : ch.files.size = (plainObjects x).size
  same : ∀ f < (plainObjects x).size, RequestObject (plainObjects x)[f]! ch.files[f]!
  listed : ∀ f < ch.files.size, SystemLink.Loaded.object f ∈ ch.order

theorem SameObjects.requests {x : Inputs} {ch : Choosing} (h : SameObjects x ch) : RequestObjects x ch := by
  refine ⟨h.size,fun f lt => ?_,h.listed⟩
  have o := h.same f lt
  refine ⟨o.count,fun s at_ => (o.first s at_).1,fun i s row ne => ?_⟩
  obtain ⟨name,bind,_,_,place⟩ := o.symbols i s row ne
  have plain := plain_names (o.plain i (o.count ▸ (Array.getElem?_eq_some_iff.mp row).1))
  refine ⟨bind,?_,?_,fun _ => by rw [plain.1,name],fun _ => by rw [plain.2,name]⟩
  all_goals
    rcases place with ⟨a,b,d,_⟩ | ⟨a,b,d,_⟩ | ⟨a,b,d,_⟩ | ⟨a,b,d,_⟩ <;> simp [a,b,d]

/-- A symbol that insists on a name does so in both descriptions. A linker only gives storage to a tentative definition that isn't weak. -/
theorem needs_from {x : Inputs} {ch : Choosing} (same : RequestObjects x ch) {n : String} {f i : Nat} (inside : f < ch.files.size) (there : Mentioned ch n f i)
    (storage : ∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.common = true → s.bind ≠ 2) (insists : Insists ch n f i) : Needs x (letters n) := by
  have lt : f < (plainObjects x).size := same.size ▸ inside
  have o := same.same f lt
  have li : i < (plainObjects x)[f]!.symbols.size := o.count ▸ there.symbol.2
  have row : (plainObjects x)[f]!.symbols[i]? = some (plainObjects x)[f]!.symbols[i]! := by rw [getElem!_pos _ i li]; exact Array.getElem?_eq_getElem li
  have mo : (plainObjects x)[f]! ∈ plainObjects x := by rw [getElem!_pos _ f lt]; exact Array.getElem_mem lt
  have ms : (plainObjects x)[f]!.symbols[i]! ∈ (plainObjects x)[f]!.symbols := Array.mem_of_getElem? row
  obtain ⟨bind,_,tentative,ref,def_⟩ := o.symbols i _ row (Nat.ne_of_gt there.symbol.1)
  have global := there.global
  rw [bind] at global
  have found : (plainObjects x)[f]!.symbols[i]!.name = letters n ∧ (plainObjects x)[f]!.symbols[i]!.bind ≠ 2 := by
    rcases insists with ⟨un,firm,called⟩ | ⟨common,called⟩
    · exact ⟨by rw [← ref un,called],bind ▸ firm⟩
    · exact ⟨by rw [← def_ common,called],storage _ mo _ ms (tentative.mp common)⟩
  generalize (plainObjects x)[f]! = o at mo ms found global
  generalize o.symbols[i]! = s at ms found global
  refine ⟨_,Array.mem_map_of_mem mo,_,Array.mem_map_of_mem ms,?_⟩
  unfold Symbol.settled
  split <;> exact ⟨found.1,global,found.2⟩

/-- The objects only refer to the name, or have tentative definitions of it. -/
def OnlyRefers (x : Inputs) (n : Name) : Prop := ∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.name = n → s.bind ≠ 0 → s.place = 0 ∨ s.common = true

/-- And back: a symbol that insists in the short description does so in the Lean linker, if it is no definition. -/
theorem insists_from {x : Inputs} {ch : Choosing} (same : RequestObjects x ch) {n : String} (only : OnlyRefers x (letters n)) (needs : Needs x (letters n)) :
    ∃ f i, Mentioned ch n f i ∧ Insists ch n f i := by
  obtain ⟨_,mo',_,ms',name,global,firm⟩ := needs
  obtain ⟨o,mo,rfl⟩ := Array.mem_map.mp mo'
  obtain ⟨s,ms,rfl⟩ := Array.mem_map.mp ms'
  clear mo' ms'
  have kept : (s.settled x).name = s.name ∧ (s.settled x).bind = s.bind := by unfold Symbol.settled; split <;> exact ⟨rfl,rfl⟩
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
  refine ⟨f,i,⟨same.listed f (same.size ▸ lt),⟨Nat.pos_of_ne_zero ne,lf⟩,by rw [bind]; exact global⟩,?_⟩
  rcases only with z | z
  · exact .inl ⟨un.mpr z,by rw [bind]; exact firm,SystemLink.letters_injective ((ref (un.mpr z)).trans name)⟩
  · exact .inr ⟨common.mpr z,SystemLink.letters_injective ((def_ (common.mpr z)).trans name)⟩

/-- **The Lean linker insists on a name exactly if an object does, or an option of the command.** No option lets it leave out names that are missing. The second part is about
names that no object defines. -/
theorem firm_from {o : Options} {inputs : List SystemLink.Input} {fate : SystemLink.Fate} {index : Std.HashMap String Nat} (ok : SystemLink.settleNames o inputs = .ok (fate,index))
    (strict : o.tolerant = false ∧ o.ignored = []) : ∃ files ch es, SystemLink.Searched o inputs files ∧ (SystemLink.request o).Chooses files ch es ∧
      fate.link.source.libraries = ch.libraries ∧ fate.link.source.Indexed ∧
      (∀ (k : Nat) g, fate.link.source.globals[k]? = some g → g.excused = false) ∧
      ∀ {x : Inputs}, RequestObjects x ch → (∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.common = true → s.bind ≠ 2) →
        (∀ (k : Nat) (g : SystemLink.Global), fate.link.source.globals[k]? = some g → g.firm = true → g.name ∈ (SystemLink.request o).wanted ∨ Needs x (letters g.name)) ∧
        ∀ n : String, n ∉ o.definitions.map (·.name) → OnlyRefers x (letters n) → n ∈ (SystemLink.request o).wanted ∨ Needs x (letters n) →
          ∃ k g, fate.link.source.index[n]? = some k ∧ fate.link.source.globals[k]? = some g ∧ g.name = n ∧ g.firm = true := by
  obtain ⟨files,ch,es,log,searched,chosen,⟨libs,_⟩,⟨marks,exact_,seen⟩,all⟩ := SystemLink.settleNames_exact ok
  refine ⟨files,ch,es,searched,chosen,libs,exact_,?_,fun same storage => ⟨fun k g at_ firm => ?_,fun n free only needs => ?_⟩⟩
  · intro k g row
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases (all k g row).excused yes with no | no
    · rw [strict.1] at no; cases no
    · rw [strict.2] at no; cases no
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
  · obtain ⟨m,mem,name,strong⟩ := (strong_note (c := ch)).mpr (needs.imp id (insists_from same only))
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
theorem given_supplied {x : Inputs} {libs : List SystemLink.SharedFile} (same : Agree SharedAlike (libraries x) libs) {l : SystemLink.SharedFile} (ml : l ∈ libs)
    {y : SystemLink.SharedSymbol} (my : y ∈ l.symbols) (defined : y.defined = true) {n : Name} (name : letters y.name = n) {v : Option Name}
    (version : v.elim (y.hidden = false) fun w => y.version.map letters = some w) : (supplied x (v.elim n (versioned n))).isSome = true := by
  obtain ⟨o,mo,a⟩ := same.mem_right ml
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

variable {c : Case} {moves : Bool}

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
  obtain ⟨some_,rows⟩ := h.table_rows ok tagged known readable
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
    (same : Agree SharedAlike (libraries x) libs) {l : SystemLink.SharedFile} (ml : l ∈ libs) {y : SystemLink.SharedSymbol} (my : y ∈ l.symbols)
    (open_ : y.defined = false) (firm : y.binding ≠ 2) {n : String} (wanted : y.wanted = n) (name : letters n = (nameRow b e.symbol).name) :
    (supplied x (nameRow b e.symbol).name).isSome = true ∨ Idle x r b e := by
  cases has : supplied x (nameRow b e.symbol).name with
  | some _ => exact .inl rfl
  | none =>
    obtain ⟨o,mo,a⟩ := same.mem_right ml
    obtain ⟨j,at_⟩ := Array.getElem?_of_mem my
    have lt := (Array.getElem?_eq_some_iff.mp at_).1
    have row : l.symbols[j]! = y := by rw [getElem!_pos _ j lt]; exact (Array.getElem?_eq_some_iff.mp at_).2
    have asks := ((l.summary_exact {}).2 ⟨y.wanted,j,true,false⟩).mpr ⟨j,by simp [List.mem_range'_1,lt],by unfold SystemLink.SharedFile.Asks; rw [row]; exact ⟨open_,firm,rfl⟩⟩
    obtain ⟨q,mq,place,global,strong,there⟩ := (library_asks a.same a.usual).mp ⟨_,asks,wanted⟩
    exact .inr ⟨program,kind,late,version,value,has,o,mo,q,mq,place,global,strong,name ▸ there⟩

theorem jump_kind {code : Nat} (h : SystemLink.Machine.x86.request code = some .jump) : code = 7 := by
  unfold SystemLink.Machine.request at h
  split at h
  · cases h
  have found := List.find?_some h
  exact (beq_iff_eq.mp found).symm

/-- What a search has to do with the names of the detailed description, for `names_row`: where a firm name, a wanted one and the numbers come from. -/
structure Names (x : Inputs) (r : Request) (c : Case) : Prop where
  firm : ∀ i s, c.view.symbol c.bytes i = some s → (nameRow c.bytes i).place = 0 →
    ∀ n ∈ (CoreLink.ofLetters s.name :: s.version.toList.map fun v => CoreLink.ofLetters s.name ++ "@" ++ CoreLink.ofLetters v.2), Loaded.Firm c s.version n → InputInsists x r (letters n)
  strict : ∀ (n : String) (k : Nat), c.link.source.index[n]? = some k → c.link.source.globals[k]!.excused = false
  wanted : ∀ (n : String) (k : Nat), c.link.source.index[n]? = some k → c.link.source.globals[k]!.wanted = true →
    ∃ l ∈ c.link.source.libraries.toList, ∃ y ∈ l.symbols, y.defined = false ∧ y.binding ≠ 2 ∧ y.wanted = n
  libraries : Agree SharedAlike (libraries x) c.link.source.libraries.toList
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
      refine insists_base bare (v := s.version.map fun v => letters (CoreLink.ofLetters v.2)) ?_ (names.firm _ s at_ open_ n mn firm)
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

/-- **A weak row doesn't stand for a name on which an input insists.** `firm` is the second half of `firm_from`. Only an unresolved name must be plain. No object or
option defines it, and `library` says that the row's version is that of the library which has the name. glibc doesn't compare the libraries. -/
theorem Loaded.weak_row (h : Loaded c moves) (versions_ : c.versioned = true) (close : Close c.bytes) (once : ((versions c.bytes).map (·.number)).Nodup)
    (low : ∀ e ∈ c.view.versions, 2 ≤ e.1 ∧ e.1 < 2^15) {i : Nat} (inside : i < c.places.count) (open_ : (nameRow c.bytes i).place = 0) {s : SystemLink.View.Symbol}
    (at_ : c.view.symbol c.bytes i = some s) {n : String} (weak : ¬Firm c s.version n) {x : Inputs} {r : Request}
    (firm : ∃ k g, c.link.source.index[n]? = some k ∧ c.link.source.globals[k]? = some g ∧ g.name = n ∧ g.firm = true)
    {q : SystemLink.Request} {inputs : List SystemLink.Input} {ch : Choosing} {es : List Entered} (chosen : q.Chooses inputs ch es) (script : n ∉ q.assigned)
    (objects_ : ∀ a b lost, Entered.object a b lost ∈ es → ∀ o ∈ (a.summary lost).offers, o.name ≠ n)
    (same : Agree (Answers n q.supplied) (libraries x) (es.filterMap Entered.library?)) (free : n ∉ q.supplied.supplied)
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
  rcases supplied_same chosen script objects_ same free with ⟨none_,own_⟩ | ⟨o,lib,t,l,j,_,from_,at_l,own_,symbol⟩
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
