import ShortLoaderConditions
import ShortRequestNames

/-! The conditions of `ShortLoaderConditions` with those of the detailed description give what the proofs assume of the tables in a file. -/
namespace Short
open SystemLink (Choosing Entered)
open SystemLink.Meaning
open CoreLink (letters ofLetters)

variable {x : Inputs} {r : Request} {c : Case} {moves : Bool}

/-- What the checker found about the tables of names and versions. -/
structure PlainTables (c : Case) : Prop where
  parts : c.knownParts = true
  rows : c.plainRows = true
  versions : c.plainVersions = true

theorem plain_tables (loaded : c.loaded = true) (ok : ∀ t ∈ c.asking, t.2 = true) : PlainTables c := by
  have each : ∀ {n : String} {v : Bool}, (n,v) ∈ c.asking → v = true := fun mem => ok _ mem
  unfold Case.asking at each
  rw [loaded] at each
  exact ⟨each (n := "known parts") (.head _),each (n := "plain rows") (.tail _ (.head _)),each (n := "plain versions") (.tail _ (.tail _ (.head _)))⟩

namespace PlainTables
variable (t : PlainTables c)
include t

theorem count : c.places.count ≠ 0 := by
  have := t.rows
  unfold Case.plainRows at this
  simp only [Bool.and_eq_true,bne_iff_ne] at this
  exact this.1.1.1

theorem found : Short.tables c.bytes ≠ [] := by
  have := t.rows
  unfold Case.plainRows at this
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at this
  exact this.1.1.2

theorem tagged : tags c.bytes ≠ [] := by
  have := t.parts
  unfold Case.knownParts at this
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at this
  intro none_
  rw [none_] at this
  simp at this

theorem tidy : TidyFile c := by
  have parts := t.parts
  unfold Case.knownParts at parts
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at parts
  obtain ⟨⟨⟨_,tags_⟩,flag⟩,heads⟩ := parts
  refine ⟨fun u mu => List.contains_iff_mem.mp (tags_ u mu),flag,fun h mh no => ?_,fun h mh => ?_,t.count,t.tagged⟩
  · exact (heads h mh).1.resolve_left fun yes => no (List.contains_iff_mem.mp yes)
  · rcases (heads h mh).2 with ((a | a) | a) | a
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr (.inl a))
    · obtain ⟨l,ml,a⟩ := List.any_eq_true.mp a
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
      exact .inr (.inr (.inr ⟨l,ml,a.1.1,a.1.2,a.2⟩))

theorem once : ((Short.versions c.bytes).map (·.number)).Nodup := by
  have := t.versions
  unfold Case.plainVersions at this
  simp only [Bool.and_eq_true,decide_eq_true_eq] at this
  exact this.1.1.1

theorem low : ∀ e ∈ c.view.versions, 2 ≤ e.1 ∧ e.1 < 2^15 := by
  have := t.versions
  unfold Case.plainVersions at this
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at this
  exact this.1.1.2

theorem close : Loaded.Close c.bytes := by
  have := t.versions
  unfold Case.plainVersions at this
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at this
  exact this.1.2

/-- A version that the file defines has a name. -/
theorem named : ∀ v ∈ c.view.own, v.2 ≠ [] := by
  have := t.versions
  unfold Case.plainVersions at this
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at this
  exact this.2

/-- A name that the file asks for has no `@`, and it consists of bytes. -/
theorem ordinary : ∀ i < c.places.count, (nameRow c.bytes i).place = 0 → 64 ∉ (nameRow c.bytes i).name ∧ ∀ a ∈ (nameRow c.bytes i).name, a < 256 := by
  have rows := t.rows
  unfold Case.plainRows at rows
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true'] at rows
  intro i lt open_
  refine ⟨fun mem => ?_,text_small _ _⟩
  have := ((rows.2 i lt).resolve_left (fun no => no open_)).1
  rw [List.contains_iff_mem.mpr mem] at this
  cases this

/-- A name that the file asks for isn't hidden. -/
theorem visible : ∀ i < c.places.count, (nameRow c.bytes i).place = 0 → (nameRow c.bytes i).hidden = false := by
  have rows := t.rows
  unfold Case.plainRows at rows
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true'] at rows
  exact fun i lt open_ => ((rows.2 i lt).resolve_left (fun no => no open_)).2

/-- Each row can be read: the first one by the check, and the others since the detailed description looks at them. -/
theorem readable (loaded : c.loaded = true) (ok : c.requests = true) : ∀ i < c.places.count, (c.view.symbol c.bytes i).isSome = true := by
  intro i lt
  cases i with
  | zero =>
    have rows := t.rows
    unfold Case.plainRows at rows
    simp only [Bool.and_eq_true] at rows
    exact rows.1.2
  | succ i =>
    unfold Case.requests at ok
    simp only [loaded,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at ok
    have ok := List.all_eq_true.mp ok.2 i (List.mem_range.mpr (by omega))
    cases at_ : c.view.symbol c.bytes (i+1) with
    | none => simp [at_] at ok
    | some _ => rfl

end PlainTables

/-- The loader finds the row of each entry in the table. -/
theorem Loaded.rows_inside (h : Loaded c moves) (ok : c.answerable = true) : ∀ e ∈ entries c.bytes, e.symbol ≠ 0 → e.symbol < c.places.count := by
  intro f mem some_
  obtain ⟨e,he,rfl⟩ := h.entry_of mem
  have := List.all_eq_true.mp ok e he
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at this
  exact this.1.2.resolve_left some_

/-- `request_names`, where the checker tests all premises about the file. Left are those about the inputs. -/
theorem Loaded.names_clause (h : Loaded c moves) (o : OrderedCase c) (t : PlainTables c) (marks : RequestMarks x r c)
    {ch : Choosing} (libs : c.link.source.libraries = ch.libraries)
    (search : ∀ i s, i < c.places.count → c.view.symbol c.bytes i = some s → (nameRow c.bytes i).place = 0 → (nameRow c.bytes i).bind = 2 →
      ∀ n, InputInsists x r n → (splitName n).1 = s.name → letters (ofLetters n) = n ∧ WeakSearch x c (ofLetters n) s ch) :
    ∀ e ∈ entries c.bytes, let q := nameRow c.bytes e.symbol
    e.symbol = 0 ∨ e.kind = 5 ∨ q.place ≠ 0 ∧ (∃ t ∈ tables c.bytes, e.symbol ∈ t q.name) ∨ q.place = 0 ∧ q.visibility = 0 ∧
      (q.bind = 2 ∧ (∀ n, InputInsists x r n → asked x r [] n ≠ some (q.name,q.version)) ∨ q.bind ≠ 2 ∧
        (∃ n, InputInsists x r n ∧ (splitName n).1 = q.name) ∧ ((supplied x (q.version.elim q.name fun v => versioned q.name v.2)).isSome = true ∨
          r.shared = true ∧ "defs" ∉ r.settings ∧ q.version = none ∨ Idle x r c.bytes e)) :=
  h.request_names o.requests o.versioned o.loaded t.close t.once t.low o.hashed t.tagged (t.readable o.loaded o.requests)
    (fun e mem some_ _ => h.rows_inside o.answerable e mem some_) t.ordinary marks libs search

/-- What the checker tests for a name gives what `request_names` needs to know about it. -/
theorem weak_search {n : Name} {s : SystemLink.View.Symbol} (ok : c.separate x (lookups x r) n s = true) (marks : RequestMarks x r c) (insists : InputInsists x r n)
    {m : Bool} {files : List SystemLink.Input} {ch : Choosing} {es : List Entered} (same : RequestObjects x ch.files)
    (chosen : (SystemLink.asking c.options m).Chooses files ch es) (libs : c.link.source.libraries = ch.libraries)
    (leads : ∀ (n : String) (k : Nat), c.link.source.index[n]? = some k → (∀ moves, c.link.source.globals[k]!.owner ≠ .layout moves) →
      n ∉ c.options.definitions.map (·.name) → c.link.source.globals[k]!.firm = true → LedTo c ch n k) : letters (ofLetters n) = n ∧ WeakSearch x c (ofLetters n) s ch := by
  unfold Case.separate lookups at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨spelt,free⟩,script⟩,machine⟩,clear⟩,own⟩,plain⟩,outside⟩,placed⟩,one⟩,rows⟩,library⟩ := ok
  have spelt : letters (ofLetters n) = n := beq_iff_eq.mp spelt
  have free : ofLetters n ∉ c.options.definitions.map (·.name) := by
    intro mem; rw [List.contains_iff_mem.mpr mem] at free; cases free
  have clear : Clear x n := by
    intro o mo t mt bind place
    have := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp clear o mo) t mt
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,Option.isNone_iff_eq_none] at this
    obtain ⟨a,b⟩ := (this.resolve_left fun h => h.elim bind place)
    exact ⟨a,fun some_ => b.resolve_left fun none_ => by rw [none_] at some_; cases some_⟩
  have placed : ∀ k, c.link.source.index[ofLetters n]? = some k → ∀ moves, c.link.source.globals[k]!.owner ≠ .layout moves := by
    intro k at_ moves e
    rw [at_] at placed
    simp [e] at placed
  have only : OnlyRefers x (letters (ofLetters n)) := by rw [spelt]; exact clear.only
  have leads : ∀ k, c.link.source.index[ofLetters n]? = some k → LedTo c ch (ofLetters n) k := by
    intro k at_
    obtain ⟨k',g,at',row,_,firm⟩ := marks.required (ofLetters n) free only (by rw [spelt]; exact insists)
    rw [at_] at at'; cases at'
    exact leads (ofLetters n) k at_ (placed k at_) free (by rw [getElem!_def,row]; exact firm)
  refine ⟨spelt,free,only,by rw [spelt]; simpa using own,?_,?_,?_,leads,?_⟩
  · rw [spelt]
    intro none_
    rw [none_] at plain
    simpa using plain
  · rw [spelt]
    intro o t from_ mem
    rw [from_] at plain
    simp only [Option.isNone_some,Bool.false_eq_true,ite_false,Option.all_some,Bool.not_eq_true'] at plain
    rw [List.contains_iff_mem.mpr mem] at plain
    cases plain
  · have none_ : (SystemLink.asking c.options m).assigned = [] := SystemLink.Request.assigned_none (q := SystemLink.asking c.options m) (Option.isNone_iff_eq_none.mp script)
    refine supplied_single (q := SystemLink.asking c.options m) chosen (by rw [none_]; exact List.not_mem_nil) (no_offer same chosen (beq_iff_eq.mp machine) (by rw [spelt]; exact clear)) ?_ ?_ ?_
    · have base := marks.libraries
      rw [libs] at base
      suffices each : ∀ o ∈ libraries x, ∀ l, SharedAlike o l → Answers (ofLetters n) (SystemLink.asking c.options m).supplied o l from
        ⟨fun o mo => (base.left o mo).imp fun l h => ⟨h.1,each o mo l h.2⟩,fun l ml => (base.right l ml).imp fun o h => ⟨h.1,each o h.1 l h.2⟩⟩
      refine fun o mo l a => ⟨a.same,a.usual,a.small,?_,?_⟩
      · intro q mq version mem
        rw [spelt] at mem
        have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows o mo)).2 q mq
        obtain ⟨v1,v2,v3,v4⟩ := version
        simp [v1,v2,v3,v4,mem] at this
      · intro q mq t mt dq dt nq nt
        rw [spelt] at nq nt
        have len := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows o mo)).1
        have i1 : q ∈ o.rows.filter fun q => q.defines && q.names.contains n := List.mem_filter.mpr ⟨mq,by simp [dq,nq]⟩
        have i2 : t ∈ o.rows.filter fun q => q.defines && q.names.contains n := List.mem_filter.mpr ⟨mt,by simp [dt,nt]⟩
        generalize o.rows.filter (fun q => q.defines && q.names.contains n) = us at len i1 i2
        match us, len with
        | [], _ => cases i1
        | [u], _ => rw [List.mem_singleton.mp i1,List.mem_singleton.mp i2]
    · intro mem
      have : (SystemLink.request c.options).supplied.supplied.contains (ofLetters n) = true := mem
      rw [this] at outside
      cases outside
    · rw [spelt]
      have shape : ∀ o : Object, (o.row n).isSome = o.rows.any fun q => q.defines && q.names.contains n := fun o => by
        unfold Object.row; rw [Bool.eq_iff_iff,List.find?_isSome,List.any_eq_true]
      intro o mo u mu yes also
      rw [shape] at yes also
      have := List.all_eq_true.mp (List.all_eq_true.mp one o mo) u mu
      rw [yes,also] at this
      exact beq_iff_eq.mp (by simpa using this)
  · intro l j lib owner at_ v mv same_
    obtain ⟨k,_,at_k,_⟩ := marks.required (ofLetters n) free only (by rw [spelt]; exact insists)
    have led := leads k at_k
    unfold LedTo at led
    rw [owner] at led
    dsimp only at led
    rw [at_k] at library
    simp only [Option.all_some,led] at library
    rw [libs,show ch.libraries[l]! = lib by rw [getElem!_def,at_]] at library
    rw [show s.version = some v from mv] at library
    simpa [same_] using library

/-- A file that asks for no optional name has nothing to test there. -/
theorem separated_none (ok : ((List.range c.places.count).all fun i => (nameRow c.bytes i).place != 0 || (nameRow c.bytes i).bind != 2) = true) {t : Lookups} : c.separated x t = true := by
  unfold Case.separated
  refine List.all_eq_true.mpr fun i mem => ?_
  have := List.all_eq_true.mp ok i mem
  dsimp only
  rw [this]
  rfl

/-- Both descriptions have the same inputs, apart from the choice of the files: the names that objects refer to, the names of the command, and the
symbols of the libraries. `files` are the objects that the Lean linker chose. -/
structure SameLink (x : Inputs) (r : Request) (c : Case) (files : Array SystemLink.ObjectFile) : Prop where
  objects_ : RequestObjects x files
  /-- COMMON storage is never weak. -/
  storage : ∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.common = true → s.bind ≠ 2
  roots : ∀ n, letters n ∈ r.asked → n ∈ (SystemLink.request c.options).wanted
  /-- The Lean linker also looks for the entry point. The file only asks the loader for a name of the command if that is one of `-u`. -/
  command : ∀ i s, i < c.places.count → c.view.symbol c.bytes i = some s → (nameRow c.bytes i).place = 0 →
    ∀ n ∈ (ofLetters s.name :: s.version.toList.map fun v => ofLetters s.name ++ "@" ++ ofLetters v.2), n ∈ (SystemLink.request c.options).wanted → letters n ∈ r.asked
  libraries : SameLibraries SharedAlike (libraries x) c.link.source.libraries.toList
  shared : c.shared = r.shared
  defs : c.options.defs = true ↔ "defs" ∈ r.settings

/-- **What the file asks the loader for**: all of the clause `Requests.names`, from the names that the Lean linker settled, the conditions of the detailed description,
and those that a checker tests. -/
theorem Loaded.names_settled (h : Loaded c moves) (o : OrderedCase c) (t : PlainTables c) {o' : SystemLink.Options} (options : Completed c o') {inputs : List SystemLink.Input} {fate : SystemLink.Fate}
    {index : Std.HashMap String Nat} (settled : SystemLink.settleNames o' inputs = .ok (fate,index)) (source : c.link.source = fate.link.source)
    (strict : c.options.tolerant = false ∧ c.options.ignored = []) (apart : c.separated x (lookups x r) = true)
    {first : SystemLink.Resolved} {script : Option SystemLink.Scripted.Source} (resolved : SystemLink.resolve o' (SystemLink.supplied o' inputs) = .ok (first,script))
    (a : SameLink x r c first.files) :
    ∀ e ∈ entries c.bytes, let q := nameRow c.bytes e.symbol
    e.symbol = 0 ∨ e.kind = 5 ∨ q.place ≠ 0 ∧ (∃ t ∈ tables c.bytes, e.symbol ∈ t q.name) ∨ q.place = 0 ∧ q.visibility = 0 ∧
      (q.bind = 2 ∧ (∀ n, InputInsists x r n → asked x r [] n ≠ some (q.name,q.version)) ∨ q.bind ≠ 2 ∧
        (∃ n, InputInsists x r n ∧ (splitName n).1 = q.name) ∧ ((supplied x (q.version.elim q.name fun v => versioned q.name v.2)).isSome = true ∨
          r.shared = true ∧ "defs" ∉ r.settings ∧ q.version = none ∨ Idle x r c.bytes e)) := by
  obtain ⟨_,_,m,files,ch,es,again,files_,searched,chosen,libs,leads,marks⟩ := request_marks options settled source strict
  cases resolved.symm.trans again
  rw [files_] at a
  have marks := marks a.objects_ a.storage a.roots a.command a.libraries a.shared a.defs
  refine h.names_clause o t marks libs fun i s inside at_ open_ weak n insists base =>
    weak_search ?_ marks insists a.objects_ chosen libs leads
  unfold Case.separated at apart
  have here := List.all_eq_true.mp apart i (List.mem_range.mpr inside)
  simp only [open_,weak,at_,bne_self_eq_false,Bool.false_or,Option.all_some,List.all_eq_true,Bool.or_eq_true,bne_iff_ne] at here
  refine (here n ?_).resolve_left fun no => no base
  rcases insists with root | ⟨o,mo,t,mt,name,global,firm⟩
  · exact List.mem_append_left _ root
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨o,Array.mem_toList_iff.mpr mo,List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr mt,?_⟩,name⟩⟩)
    simp [global,firm]

/-- All of `Orders`, where the checker tests what the detailed description doesn't say. -/
theorem Loaded.orders_checked (h : Loaded c moves) (o : OrderedCase c) (t : PlainTables c) : Orders c.bytes := h.orders o t.tidy

end Short
