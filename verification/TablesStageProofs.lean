import TablesStageJoin
import ClaimStages
import SystemLinkChosenProofs

/-! What `Wanted.Says` gives to the claim about a whole link: the conditions of `Meaning.Means` that are about the dynamic tables. -/
namespace SystemLink.Meaning.Case
open Std SystemLink.Stages
variable {c : Case} {w : Wanted} {r : Rows}

/-- The tables of a file, as the claim reads them. -/
def tables (c : Case) : LoadedTables := ⟨c.bytes,c.view⟩

private theorem part (says : w.Says r c.tables) (i : Nat) {name : String} {b : Bool} (at_ : (w.parts r c.tables)[i]? = some (name,b)) : b = true :=
  says _ (List.mem_of_getElem? at_)

/-- The condition `hash tables`. -/
theorem hashed_of (says : w.Says r c.tables) (count : r.count = c.places.count) : c.hashed = true := by
  have h := part says 5 rfl
  simp only [LoadedTables.finds,Bool.and_eq_true,count] at h
  obtain ⟨size,h⟩ := h
  unfold hashed
  simp only [Bool.or_eq_true,Bool.and_eq_true]
  exact .inr ⟨size,.inr h⟩

/-- The condition `dynamic names`. -/
theorem spelled_of (says : w.Says r c.tables) : c.spelled = true := by
  have h := part says 8 rfl
  unfold spelled
  rw [Bool.or_eq_true]
  exact .inr h

/-- The part of `dynamic section` that the dynamic section itself decides. The type of the file and its interpreter are no part of these tables. -/
def named (c : Case) : Bool :=
  let o := c.options
  let paths := fun new => if o.runpaths.isEmpty || o.newTags != new then [] else [some (letters (":".intercalate o.runpaths))]
  c.link.source.loads (c.strings 1) && c.strings 14 == o.soname.toList.map (fun s => some (letters s)) &&
    c.strings 15 == paths false && c.strings 29 == paths true && o.tags.all fun (tag,s) => (c.strings tag).contains (some (letters s))

/-- What the options say about the names in the dynamic section. -/
structure Names (c : Case) (w : Wanted) : Prop where
  needed : c.link.source.loads (w.needed.map some) = true
  soname : w.soname = c.options.soname.map letters
  paths : w.paths = if c.options.runpaths.isEmpty then none else some (letters (":".intercalate c.options.runpaths),c.options.newTags)
  texts : w.texts = c.options.tags.map fun (n,s) => (n,letters s)

theorem named_of (says : w.Says r c.tables) (asked : Names c w) : c.named = true := by
  have needed := part says 9 rfl
  have soname := part says 10 rfl
  have paths := part says 11 rfl
  have texts := part says 12 rfl
  have same (n : Nat) : c.tables.strings n = c.strings n := rfl
  rw [same,beq_iff_eq] at needed soname
  simp only [same,Bool.and_eq_true,beq_iff_eq] at paths
  simp only [named,Bool.and_eq_true,needed,soname,paths,asked.needed,asked.soname,asked.paths,beq_iff_eq]
  refine ⟨⟨⟨⟨trivial,by cases c.options.soname <;> rfl⟩,?_⟩,?_⟩,?_⟩
  · cases c.options.runpaths.isEmpty <;> cases c.options.newTags <;> rfl
  · cases c.options.runpaths.isEmpty <;> cases c.options.newTags <;> rfl
  · rw [asked.texts,List.all_map] at texts
    exact texts

/-- What the options say about flags. -/
structure Flagged (c : Case) (w : Wanted) : Prop where
  now : w.now = c.options.now
  origin : w.origin = c.options.origin
  shared : w.shared = c.shared
  pie : w.pie = (c.options.kind == .pie)
  symbolic : w.symbolic = (c.options.symbolic == .all && c.shared && !c.options.exportData && c.options.patterns.isEmpty)
  flags1 : w.flags1 = c.options.flags1
  lone : w.lone = c.options.lone

/-- The condition `loader flags`. -/
theorem manners_of (says : w.Says r c.tables) (asked : Flagged c w) : c.manners = true := by
  have now := part says 13 rfl
  have order := part says 14 rfl
  have flags := part says 15 rfl
  simp only [asked.now,asked.origin,asked.shared,asked.pie,asked.symbolic,asked.flags1,Bool.and_eq_true] at now order flags
  unfold manners
  rw [Bool.or_eq_true]
  right
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨by rw [beq_iff_eq] at now ⊢; exact now.symm,?_⟩,flags.1.2⟩,flags.2⟩,?_⟩
  · have either := flags.1.1
    simp only [Bool.or_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at either ⊢
    have one : ∀ x : Nat, x &&& 1 ≠ 1 → x &&& 1 = 0 := fun x h => by rw [Nat.and_one_is_mod] at h ⊢; omega
    exact either.imp_left (one _)
  cases kind : c.shared with
  | false => rfl
  | true => simp only [kind,Bool.and_true,Bool.not_true,Bool.false_or] at order ⊢; exact order

private theorem paired {α : Type} {p : α → Nat → Bool} {xs : List α} {rows : List Nat} (h : Paired p xs rows = true) {i : Nat} {x : α} {row : Nat}
    (hx : xs[i]? = some x) (hr : rows[i]? = some row) : p x row = true := by
  simp only [Paired,Bool.and_eq_true,List.all_eq_true] at h
  exact h.2 (x,row) (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some,hx,hr]))

private theorem letters_empty (s : String) : (letters s).isEmpty = s.isEmpty := by
  rw [Bool.eq_iff_iff]
  simp only [letters,List.isEmpty_iff,List.map_eq_nil_iff,String.isEmpty_iff,String.toList_eq_nil_iff]

private theorem step {b : Bool} {f : Unit → Option Bool} (h : b = true) (rest : (f ()).getD false = true) : ((guard (b = true) >>= f).getD false) = true := by
  subst h; exact rest

private theorem known {α : Type} {o : Option α} {x : α} {f : α → Option Bool} (h : o = some x) (rest : (f x).getD false = true) :
    (o >>= f).getD false = true := by subst h; exact rest

private theorem section_exact {row : Nat} : c.tables.section_ row = (c.view.tags.lookup 6 >>= fun t => c.number (t+24*row+6) 2) := by
  simp only [LoadedTables.section_,LoadedTables.tag,number,near]
  show (List.lookup 6 c.file.view.tags).bind _ = (List.lookup 6 c.file.view.tags).bind _
  cases List.lookup 6 c.file.view.tags with
  | none => rfl
  | some t =>
    show Option.bind (c.file.view.offset c.file.bytes (t+24*row+6) 2) _ = Option.map _ (c.file.view.offset c.file.bytes (t+24*row+6) 2)
    cases c.file.view.offset c.file.bytes (t+24*row+6) 2 <;> rfl

/-- The symbol is in a section of strings or constants that the linker can divide. -/
def merged (c : Case) (k : Key) : Bool := match c.place k with
  | .inside g n _ => !c.link.source.files[g]!.sections[n]!.tls && mergeable c.link.source.files[g]!.sections[n]!
  | _ => false

/-- An indirect function is code of this file. -/
def Code (c : Case) (k : Key) : Prop := ∃ g n off, c.place k = .inside g n off ∧ c.link.source.files[g]!.sections[n]!.tls = false ∧
  mergeable c.link.source.files[g]!.sections[n]! = false

/-- What the claim says about one exported name, from what the symbol says. The PLT entry of an indirect function and the
address of a merged constant are for other stages. -/
theorem exportsName_of {k : Key} {row : Nat} {o : Offer} {entered : Bool} (is : c.offer k entered = some o) (says : c.tables.offers o row = true)
    (code : c.indirect k = true → c.Code k) (own : entered = true → c.indirect k = true)
    (threads : ∀ k g n off, c.place k = .inside g n off → c.link.source.files[g]!.sections[n]!.tls = true →
      mergeable c.link.source.files[g]!.sections[n]! = false)
    (stands : entered = true ∨ c.merged k = true → c.exposes k o.value = true) : c.exportsName k row = true := by
  unfold LoadedTables.offers at says
  simp only [Bool.and_eq_true,bne_iff_ne,ne_eq] at says
  obtain ⟨nonzero,says⟩ := says
  split at says
  case h_2 => cases says
  rename_i s info other size place index hs ha hp hi
  simp only [Bool.and_eq_true,beq_iff_eq] at says
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨name,defined⟩,tag⟩,-⟩,one⟩,binding⟩,kind⟩,look⟩,size_⟩,value⟩,moves⟩ := says
  unfold offer at is
  unfold exportsName
  have hs' : c.view.symbol c.bytes row = some s := hs
  have ha' : c.view.attributes c.bytes row = some (info,other,size) := ha
  have hp' : (c.view.tags.lookup 6 >>= fun t => c.number (t+24*row+6) 2) = some place := section_exact.symm.trans hp
  have hi' : (∀ i, index = some i → ∃ t, c.view.tags.lookup 0x6ffffff0 = some t ∧ c.number (t+2*row) 2 = some i) ∧
      (index = none → c.view.tags.lookup 0x6ffffff0 = none) := by
    simp only [LoadedTables.index,LoadedTables.tag] at hi
    split at hi
    · rename_i none_
      cases hi
      exact ⟨by simp,fun _ => none_⟩
    · rename_i t some_
      obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hi
      refine ⟨fun i e => ⟨t,some_,?_⟩,by simp⟩
      cases e
      simp only [number,near]
      exact Option.map_eq_some_iff.mpr ⟨p,hp,rfl⟩
  have unversioned : index.isNone = (c.view.tags.lookup 0x6ffffff0 == none) := by
    cases index with
    | none => rw [hi'.2 rfl]; rfl
    | some i => obtain ⟨t,e,-⟩ := hi'.1 i rfl; rw [e]; rfl
  obtain ⟨v,worth_,rfl⟩ := Option.map_eq_some_iff.mp is
  have wanted : (Option.filter (fun v : List Nat × Bool => !(v.1.isEmpty && index.isNone)) ((ownVersion c.plan k).map fun t => (letters t.1,t.2))) =
      ((ownVersion c.plan k).filter fun t => !(t.1.isEmpty && c.view.tags.lookup 0x6ffffff0 == none)).map fun t => (letters t.1,t.2) := by
    rw [unversioned]
    cases ownVersion c.plan k with
    | none => rfl
    | some t => simp only [Option.map_some,Option.filter,letters_empty]; split <;> rfl
  replace tag := tag.trans wanted
  rw [wanted,Option.isSome_map] at one
  have versioned : (((ownVersion c.plan k).filter fun t => !(t.1.isEmpty && c.view.tags.lookup 0x6ffffff0 == none)).isSome ||
      (c.view.tags.lookup 0x6ffffff0).all fun t => c.number (t+2*row) 2 == some 1) = true := by
    rw [Bool.or_eq_true] at one ⊢
    refine one.imp id fun one => ?_
    cases index with
    | none => rw [hi'.2 rfl]; rfl
    | some i =>
      obtain ⟨t,e,number_⟩ := hi'.1 i rfl
      rw [e]
      simp only [Option.all_some,beq_iff_eq] at one ⊢
      rw [number_,one]
  refine known hs' (known ha' ?_)
  -- Keep the projections of shown intact until the indirect symbol case.
  dsimp only at name binding kind size_ moves value stands ⊢
  refine step ?_ (step versioned (step ?_ (known hp' (step ?_ ?_))))
  · rw [defined,name,tag]; simp; rfl
  · rw [binding,look]; simp; rfl
  · rw [← kind] at moves
    revert moves
    rw [show (c.view.kind != 2) = !(c.view.kind == 2) from rfl,show (place != 65521) = !(place == 65521) from rfl]
    generalize (c.view.kind == 2) = x
    generalize (info % 16 == 6) = y
    generalize (place == 65521) = z
    cases c.place k <;> dsimp only <;> revert x y z <;> decide
  have kinds : c.indirect k = true → entered = false → info % 16 = 10 := by
    intro indirect no
    obtain ⟨g,n,off,at_,-,-⟩ := code indirect
    simp only [Case.indirect,Bool.and_eq_true,beq_iff_eq] at indirect
    have := indirect.1
    cases hdef : c.link.definition k <;>
      simp only [Plan.kind,Plan.libraryRow,show c.plan.place k = .inside g n off from at_,
        show c.plan.link.definition k = _ from hdef] at this
    all_goals simp only [kind,no,Bool.false_eq_true,ite_false,shown,hdef]
    all_goals first | exact this | cases this
  split
  · rename_i resolver
    simp only [Bool.and_eq_true,beq_iff_eq] at resolver
    obtain ⟨g,n,off,at_,thread,whole⟩ := code resolver.1
    have no : entered = false := by
      cases entered with
      | false => rfl
      | true => rw [resolver.2] at kind; cases kind
    subst no
    simp only [worth,threadLocal,at_,thread,home?,whole,Bool.false_eq_true,ite_false] at worth_
    simp only [at_,worth_,value,pure,Option.getD_some,beq_self_eq_true]
  rename_i plain
  refine step (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inl size_),Bool.or_eq_true_iff.mpr (.inl ?_)⟩))) ?_
  · cases entered with
    | true => simp [kind,own rfl]
    | false => simp [kind]; exact .inl rfl
  · have plain' : entered = true ∨ c.indirect k = false := by
      cases e : entered with
      | true => exact .inl rfl
      | false =>
        right
        cases indirect : c.indirect k with
        | false => rfl
        | true => simp [indirect,kinds indirect e] at plain
    cases at_ : c.place k with
    | missing => simp [worth,threadLocal,home?,at_] at worth_
    | shared l i => simp [worth,threadLocal,home?,at_] at worth_
    | absolute a =>
      have no : entered = false := by
        cases e : entered with
        | false => rfl
        | true => obtain ⟨g,n,off,no,-⟩ := code (own e); rw [no] at at_; cases at_
      simp only [worth,threadLocal,home?,at_,no,Bool.false_eq_true,ite_false,Option.some.injEq] at worth_
      simp [value,worth_]
    | layout m =>
      have no : entered = false := by
        cases e : entered with
        | false => rfl
        | true => obtain ⟨g,n,off,no,-⟩ := code (own e); rw [no] at at_; cases at_
      simp only [worth,threadLocal,home?,at_,no,Bool.false_eq_true,ite_false] at worth_
      simp [value,worth_]
    | inside g n off =>
      dsimp only
      cases thread : c.link.source.files[g]!.sections[n]!.tls with
      | true =>
        have no : entered = false := by
          cases e : entered with
          | false => rfl
          | true => obtain ⟨g',n',off',at',no,-⟩ := code (own e); rw [at_] at at'; cases at'; rw [thread] at no; cases no
        simp only [worth,threadLocal,at_,thread,no,Bool.false_eq_true,ite_false,ite_true] at worth_
        obtain ⟨a,there,inside_⟩ := Option.bind_eq_some_iff.mp worth_
        obtain ⟨t,block,inside_⟩ := Option.bind_eq_some_iff.mp inside_
        split at inside_
        case isFalse => cases inside_
        rename_i after
        cases inside_
        have whole : mergeable c.link.source.files[g]!.sections[n]! = false := threads k g n off at_ thread
        simp only [home?,at_,whole,Bool.false_eq_true,ite_false] at there
        simp only [ite_true,pure,Option.getD_some,block,Option.any_some,there,value,beq_iff_eq,Option.some.injEq]
        omega
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        by_cases either : entered = true ∨ c.merged k = true
        · have : (mergeable c.link.source.files[g]!.sections[n]! || c.indirect k) = true := by
            rcases either with e | e
            · rw [own e,Bool.or_true]
            · simp only [merged,at_,thread,Bool.not_false,Bool.true_and] at e
              rw [e,Bool.true_or]
          rw [this]
          simp only [ite_true,pure,Option.getD_some]
          rw [value]
          exact stands either
        · have no : entered = false := by simpa using fun e => either (.inl e)
          have whole : mergeable c.link.source.files[g]!.sections[n]! = false := by
            have := fun e => either (.inr e)
            simpa [merged,at_,thread] using this
          have direct : c.indirect k = false := plain'.resolve_left (by simp [no])
          simp only [worth,threadLocal,home?,at_,thread,no,whole,Bool.false_eq_true,ite_false] at worth_
          simp [whole,direct,worth_,value]
/-- The stage gets each name that the file exports from the selection, with a value from the layout. The file can leave out one that nobody has to find. -/
structure Exported (c : Case) (w : Wanted) (r : Rows) : Prop where
  all : ∀ k ∈ exported c.options c.link, (c.places.row[k]?).isSome = true
  each : ∀ k ∈ exportable c.options c.link, (c.places.row[k]?).isSome = true → ∃ (i : Nat) (o : Offer) (row : Nat) (entered : Bool), w.offers[i]? = some o ∧ r.offers[i]? = some row ∧ c.places.row[k]? = some row ∧
    c.offer k entered = some o ∧ (entered = true → c.indirect k = true) ∧ (c.indirect k = true → c.Code k) ∧
    -- The PLT entry runs the function, and all references to a constant lead to one copy.
    (entered = true ∨ c.merged k = true → c.exposes k o.value = true)
  threads : ∀ k g n off, c.place k = .inside g n off → c.link.source.files[g]!.sections[n]!.tls = true →
    mergeable c.link.source.files[g]!.sections[n]! = false

/-- The condition `exports`. -/
theorem exports_of (says : w.Says r c.tables) (asked : Exported c w r) : c.exports = true := by
  unfold exports
  rw [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  have one : ∀ k ∈ exportable c.options c.link, ∀ row, c.places.row[k]? = some row → c.exportsName k row = true := by
    intro k mem row there
    obtain ⟨i,o,row',entered,ho,hr,at_,is,own,code,stands⟩ := asked.each k mem (by rw [there]; rfl)
    cases there.symm.trans at_
    exact exportsName_of is (paired (part says 0 rfl) ho hr) code own asked.threads stands
  refine .inr ⟨fun k mem => ?_,fun k mem => ?_⟩
  · obtain ⟨row,at_⟩ := Option.isSome_iff_exists.mp (asked.all k mem)
    rw [at_]
    exact one k (exported_exportable mem) row at_
  · cases at_ : c.places.row[k]? with
    | none => rfl
    | some row => exact one k mem row at_

private theorem rowed {α : Type} {p : α → Nat → Bool} {xs : List α} {rows : List Nat} (h : Paired p xs rows = true) {row : Nat} (mem : row ∈ rows) :
    ∃ x : α, ∃ i : Nat, xs[i]? = some x ∧ rows[i]? = some row ∧ p x row = true := by
  obtain ⟨i,lt,at_⟩ := List.mem_iff_getElem.mp mem
  have same : xs.length = rows.length := by
    simp only [Paired,Bool.and_eq_true,beq_iff_eq] at h; exact h.1
  have here : xs[i]? = some (xs[i]'(same ▸ lt)) := List.getElem?_eq_getElem _
  have there : rows[i]? = some row := by rw [List.getElem?_eq_getElem lt,at_]
  exact ⟨_,i,here,there,paired h here there⟩

/-- The slots decide which variables are copied. Each has its other names in the list too. -/
structure Moved (c : Case) (w : Wanted) (r : Rows) : Prop where
  each : ∀ e ∈ c.view.entries, c.view.machine.request e.code = some .copy → ∃ (i : Nat) (o : Copied), w.copies[i]? = some o ∧ r.copies[i]? = some e.row ∧
    ∀ i < c.link.source.libraries.size, let l := c.link.source.libraries[i]!
      ∀ t ∈ l.symbols, t.defined = true → letters t.name = o.name → o.version = (t.version.map fun v => (letters l.soname,letters v)) →
        ∀ u ∈ l.symbols, u.defined = true → u.value = t.value → u.kind ≤ 1 → u.binding = 1 →
          c.renamed u.name = true ∨ c.link.source.shadowed i u = true ∨ ∃ p ∈ w.copies, p.name = letters u.name ∧ p.value = o.value ∧ (p.hidden = true → u.hidden = true)

/-- Who finds a row without naming a version also finds it with one. -/
private theorem found_more {row : Nat} {a b : Bool} (seen : c.found row a = true) (more : a = true → b = true) : c.found row b = true := by
  unfold found at seen ⊢
  cases a with
  | true => rw [more rfl]; exact seen
  | false =>
    cases b with
    | false => exact seen
    | true =>
      rw [Bool.and_eq_true] at seen ⊢
      refine ⟨seen.1,?_⟩
      have h := seen.2
      cases e : c.view.tags.lookup 0x6ffffff0 with
      | none => rfl
      | some t =>
        rw [e] at h
        simp only [Option.all_some,Bool.false_or,Bool.true_or] at h ⊢
        cases n : c.number (t+2*row) 2 with
        | none => rw [n] at h; cases h
        | some v => rfl

private theorem copied_symbol {o : Copied} {row : Nat} (says : c.tables.copies o row = true) :
    ∃ s, c.view.symbol c.bytes row = some s ∧ s.name = o.name ∧ s.defined = true ∧ s.version = o.version ∧ s.value = o.value ∧ c.found row o.hidden = true := by
  unfold LoadedTables.copies at says
  simp only [Bool.and_eq_true] at says
  obtain ⟨⟨-,seen⟩,says⟩ := says
  split at says
  case h_2 => cases says
  rename_i s info other size index hs ha hi
  simp only [Bool.and_eq_true,beq_iff_eq] at says
  exact ⟨s,hs,says.1.1.1.1.1.1.1,says.1.1.1.1.1.1.2,says.1.1.1.1.1.2,says.2,seen⟩

/-- The condition `copied variables`. -/
theorem aliases_of (says : w.Says r c.tables) (count : r.count = c.places.count) (asked : Moved c w r) : c.aliases = true := by
  have copies := part says 1 rfl
  have rows := part says 4 rfl
  unfold aliases
  rw [List.all_eq_true]
  intro e mem
  rw [Bool.or_eq_true]
  by_cases copy : c.view.machine.request e.code = some .copy
  case neg => exact .inl (by simpa using copy)
  right
  obtain ⟨i,o,ho,hr,others⟩ := asked.each e mem copy
  obtain ⟨s,hs,name,-,version,value,-⟩ := copied_symbol (paired copies ho hr)
  rw [hs]
  simp only [Option.any_some,List.all_eq_true,List.mem_range]
  intro i lt
  rw [← Array.all_toList,List.all_eq_true]
  intro t ht
  rw [Bool.or_eq_true]
  by_cases same : (t.defined && letters t.name == s.name && s.version == t.version.map fun v => (letters c.link.source.libraries[i]!.soname,letters v)) = true
  case neg => exact .inl (by simpa only [Bool.not_eq_true',Bool.not_eq_true] using same)
  right
  simp only [Bool.and_eq_true,beq_iff_eq] at same
  rw [← Array.all_toList,List.all_eq_true]
  intro u hu
  by_cases want : (u.defined && u.value == t.value && decide (u.kind ≤ 1) && u.binding == 1) = true
  case neg =>
    have : (!(u.defined && u.value == t.value && decide (u.kind ≤ 1) && u.binding == 1)) = true := by
      simpa only [Bool.not_eq_true',Bool.not_eq_true] using want
    simp only [this,Bool.true_or]
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at want
  have := others i lt t (by simpa using ht) same.1.1 (same.1.2.trans name) (version.symm.trans same.2) u (by simpa using hu)
    want.1.1.1 want.1.1.2 want.1.2 want.2
  simp only [Bool.or_eq_true]
  rcases this with h | h | ⟨p,mem,called,placed,reserved⟩
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · right
    obtain ⟨j,lt,at_⟩ := List.mem_iff_getElem.mp mem
    have long : r.copies.length = w.copies.length := by
      simp only [Paired,Bool.and_eq_true,beq_iff_eq] at copies; exact copies.1.symm
    have hp : w.copies[j]? = some p := by rw [List.getElem?_eq_getElem lt,at_]
    have hr : r.copies[j]? = some (r.copies[j]'(long ▸ lt)) := List.getElem?_eq_getElem _
    obtain ⟨q,hq,called',defined,-,placed',seen⟩ := copied_symbol (paired copies hp hr)
    unfold shows
    rw [List.any_eq_true]
    refine ⟨r.copies[j]'(long ▸ lt),?_,?_⟩
    · rw [List.mem_range,← count]
      have := List.all_eq_true.mp rows (r.copies[j]'(long ▸ lt)) (by simp)
      simpa using this
    · rw [Bool.and_eq_true]
      refine ⟨found_more seen reserved,?_⟩
      rw [hq]
      simp [defined,called',called,placed',placed,value]

/-- The condition `dynamic symbols`: what a relocation can ask for. -/
def Need (c : Case) (o : Asked) : Prop :=
  let name := ofLetters o.name
  let index := c.link.source.index
  let strong := (name :: o.version.toList.map fun (_,v) => name ++ "@" ++ ofLetters v).any fun n => (index[n]?).any fun k =>
    c.link.source.globals[k]!.firm && c.version k == o.version
  let excused := o.version.isNone && (index[name]?).any fun k => c.link.source.globals[k]!.excused
  -- glibc takes a symbol with a value for a definition if another file looks for the name.
  let given := o.value == 0 || (name :: o.version.toList.map fun (_,v) => name ++ "@" ++ ofLetters v).any fun n =>
    (index[n]?).any fun k => c.plan.function k && c.calls o.value k true
  given = true ∧ (o.optional != strong && (o.optional || excused || c.provided.contains (o.name,o.version) ||
    c.shared && !c.options.defs && o.version.isNone && !o.name.contains 64)) = true

/-- The relocations use only the symbols that they were given, and everything asked for has a reason. The rows of `Places` are those of the exports. -/
structure Requested (c : Case) (w : Wanted) (r : Rows) : Prop where
  /-- In a program without a loader, the startup code can't look for names of this file. -/
  alone : c.loaded = false → ∀ e ∈ c.view.entries, [some LoaderRequest.relative,some .indirect].contains (c.view.machine.request e.code) = false →
    e.row ∈ r.requests
  entries : ∀ e ∈ c.view.entries, ([some LoaderRequest.relative,some .indirect].contains (c.view.machine.request e.code) = true → e.row = 0) ∧
    (e.row = 0 ∨ e.row ∈ r.offers ∨ e.row ∈ r.copies ∨ e.row ∈ r.requests)
  offers : ∀ row ∈ r.offers, ∃ k ∈ exportable c.options c.link, c.places.row[k]? = some row
  copies : ∀ row ∈ r.copies, ∀ s, c.view.symbol c.bytes row = some s → c.alias row s = true
  requests : ∀ o ∈ w.requests, c.Need o
  others : ∀ n ∈ w.others, ∃ f ∈ c.link.source.files, ∃ y ∈ f.symbols, letters y.name = n ∧ y.binding ≠ 0 ∧
    ∃ j, y.location = .inside j ∧ f.sections[j]!.flags &&& 2 = 0

private theorem folded {α : Type} {f : α → Option Nat} {xs : List α} {x : α} {n : Nat} (mem : x ∈ xs) (is : f x = some n) {s : HashSet Nat} :
    (xs.foldl (fun s x => (f x).elim s s.insert) s).contains n = true := by
  have kept : ∀ (xs : List α) (s : HashSet Nat), s.contains n = true → (xs.foldl (fun s x => (f x).elim s s.insert) s).contains n = true := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons y ys ih =>
      intro s h
      refine ih _ ?_
      show ((f y).elim s s.insert).contains n = true
      cases f y with
      | none => exact h
      | some m =>
        show (s.insert m).contains n = true
        rw [HashSet.contains_insert,h,Bool.or_true]
  induction xs generalizing s with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · refine kept ys _ ?_
      show ((f x).elim s s.insert).contains n = true
      rw [is]
      show (s.insert n).contains n = true
      simp
    · exact ih mem

private theorem unfolded {xs : List SystemLink.Entry} {n : Nat} : ∀ {s : HashSet Nat}, (xs.foldl (fun s e => s.insert e.row) s).contains n = true →
    s.contains n = true ∨ ∃ e ∈ xs, e.row = n := by
  induction xs with
  | nil => exact fun h => .inl h
  | cons y ys ih =>
    intro s h
    rcases ih h with h | ⟨e,mem,is⟩
    · rw [HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq] at h
      exact h.elim (fun h => .inr ⟨y,by simp,h⟩) .inl
    · exact .inr ⟨e,by simp [mem],is⟩

private theorem asked_symbol {o : Asked} {row : Nat} (says : c.tables.asks o row = true) :
    ∃ s info other size, c.view.symbol c.bytes row = some s ∧ c.view.attributes c.bytes row = some (info,other,size) ∧ s.name = o.name ∧ s.defined = false ∧
      s.version = o.version ∧ (info/16 == 2) = o.optional ∧ s.value = o.value ∧ [1,2].contains (info/16) = true ∧ (other % 4 == 0) = true := by
  unfold LoadedTables.asks at says
  rw [Bool.and_eq_true] at says
  obtain ⟨-,says⟩ := says
  split at says
  case h_2 => cases says
  rename_i s info other size hs ha
  simp only [Bool.and_eq_true] at says
  obtain ⟨⟨⟨⟨⟨⟨name,no⟩,version⟩,optional⟩,value⟩,seen⟩,open_⟩ := says
  exact ⟨s,info,_,_,hs,ha,by simpa using name,by simpa using no,by simpa using version,by simpa using optional,by simpa using value,seen,open_⟩

/-- A symbol that can be read has a type and a size. -/
private theorem has_attributes {row : Nat} {s : View.Symbol} (hs : c.view.symbol c.bytes row = some s) : ∃ q, c.view.attributes c.bytes row = some q := by
  unfold View.symbol at hs
  unfold View.attributes
  simp only [Option.bind_eq_bind] at hs ⊢
  obtain ⟨t,ht,hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨p,hp,-⟩ := Option.bind_eq_some_iff.mp hs
  rw [ht,Option.bind_some,hp]
  exact ⟨_,rfl⟩

private theorem named_letters (s : String) : ofLetters (letters s) = s := by
  simp only [ofLetters,letters,List.map_map]
  have : (Char.ofNat ∘ Char.toNat) = id := by funext a; simp
  rw [this,List.map_id,String.ofList_toList]

private theorem harmless_incidental {row : Nat} {s : View.Symbol} (own : ∀ v ∈ w.versions, ∃ x ∈ c.view.own, x.2 = v)
    (others : ∀ n ∈ w.others, ∃ f ∈ c.link.source.files, ∃ y ∈ f.symbols, letters y.name = n ∧ y.binding ≠ 0 ∧
      ∃ j, y.location = .inside j ∧ f.sections[j]!.flags &&& 2 = 0)
    (is : c.tables.harmless w.versions (HashSet.ofList w.others) row s = true) : c.incidental row s = true := by
  unfold LoadedTables.harmless at is
  unfold incidental
  simp only [Bool.or_eq_true,Bool.and_eq_true] at is ⊢
  rcases is with ((limit | ⟨named_,kind⟩) | ⟨⟨⟨⟨version,place⟩,tag⟩,zero⟩,info⟩) | other
  · exact .inl (.inl (.inl limit))
  · refine .inl (.inl (.inr ⟨named_,?_⟩))
    cases ha : c.view.attributes c.bytes row with
    | none => simp [show c.tables.attributes row = none from ha] at kind
    | some q => simpa [show c.tables.attributes row = some q from ha] using kind
  · refine .inl (.inr ⟨⟨⟨⟨?_,?_⟩,tag⟩,zero⟩,info⟩)
    · obtain ⟨x,mem,is⟩ := own s.name (by simpa using version)
      exact List.any_eq_true.mpr ⟨x,mem,by simp [is]⟩
    · rw [beq_iff_eq,section_exact] at place
      rw [show ((c.view.tags.lookup 6).bind fun t => c.number (t+24*row+6) 2) = some 0xfff1 from place]
      rfl
  · right
    obtain ⟨f,hf,y,hy,called,global,j,at_,free⟩ := others s.name (by simpa using other)
    rw [← Array.any_toList,List.any_eq_true]
    refine ⟨f,by simpa using hf,?_⟩
    rw [← Array.any_toList,List.any_eq_true]
    refine ⟨y,by simpa using hy,?_⟩
    simp only [← called,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,at_,free]
    exact ⟨⟨(named_letters y.name).symm,global⟩,trivial⟩

/-- The condition `dynamic symbols`. -/
theorem requests_of (says : w.Says r c.tables) (count : r.count = c.places.count) (asked : Requested c w r) : c.requests = true := by
  have offers := part says 0 rfl
  have copies := part says 1 rfl
  have asks := part says 2 rfl
  have rest := part says 3 rfl
  have own := part says 7 rfl
  unfold requests
  cases loaded : c.loaded with
  | false =>
    refine List.all_eq_true.mpr fun e mem => ?_
    split
    · rename_i h
      simp only [beq_iff_eq]
      exact (asked.entries e mem).1 h
    · rename_i h
      obtain ⟨o,_,_,_,says⟩ := rowed asks (asked.alone loaded e mem (by simpa only [Bool.not_eq_true] using h))
      obtain ⟨q,_,_,_,hq,_,_,no,_⟩ := asked_symbol says
      rw [hq]
      simp [no]
  | true =>
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun e mem => ?_,List.all_eq_true.mpr fun i lt => ?_⟩
  · dsimp only
    cases h : [some LoaderRequest.relative,some .indirect].contains (c.view.machine.request e.code) with
    | false => rfl
    | true => simp only [(asked.entries e mem).1 h,beq_self_eq_true,Bool.or_true]
  rw [List.mem_range] at lt
  have here := List.all_eq_true.mp rest (i+1) (by
    rw [count,List.range_eq_range',List.tail_range',List.mem_range'_1]
    omega)
  split at here
  case h_2 => cases here
  rename_i s hs
  have hs : c.view.symbol c.bytes (i+1) = some s := hs
  obtain ⟨⟨info,other,size⟩,ha⟩ := has_attributes hs
  dsimp only
  rw [hs,ha]
  dsimp only
  cases defined : s.defined with
  | true =>
    simp only [defined,ite_true,Bool.or_eq_true] at here ⊢
    rcases here with listed | free
    · rw [HashSet.contains_ofList,List.contains_iff_mem,List.mem_append] at listed
      rcases listed with mem | mem
      · obtain ⟨k,hk,at_⟩ := asked.offers _ mem
        exact .inl (.inl (folded hk at_))
      · exact .inl (.inr (asked.copies _ mem s hs))
    · refine .inr (harmless_incidental (fun v mem => ?_) asked.others free)
      obtain ⟨x,mem,is⟩ := List.any_eq_true.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp own).1 v mem)
      exact ⟨x,mem,by simpa using is⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have answer : i+1 ∈ r.requests → ∃ o, c.Need o ∧ s.name = o.name ∧ s.version = o.version ∧ s.value = o.value ∧ (info/16 == 2) = o.optional ∧
        [1,2].contains (info/16) = true ∧ (other % 4 == 0) = true := by
      intro mem
      obtain ⟨o,j,ho,-,says⟩ := rowed asks mem
      obtain ⟨q,info',_,_,hq,ha',name,-,version,optional,value,seen,open_⟩ := asked_symbol says
      rw [hs] at hq; cases hq
      rw [ha] at ha'; cases ha'
      exact ⟨o,asked.requests o (List.mem_of_getElem? ho),name,version,value,optional,seen,open_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_,?_⟩
    · simp only [defined,Bool.false_eq_true,ite_false,Bool.or_eq_true] at here
      rcases here with mem | zero
      · rw [HashSet.contains_ofList,List.contains_iff_mem] at mem
        obtain ⟨o,need,name,version,value,-⟩ := answer mem
        have need := need.1
        simp only [← name,← version,← value] at need
        exact need
      · rw [zero]; rfl
    split
    · rfl
    rename_i used
    simp only [Bool.not_eq_true',Bool.not_eq_false] at used
    have : i+1 ∈ r.requests := by
      rcases unfolded used with h | ⟨e,mem,is⟩
      · simp at h
      rcases (asked.entries e mem).2 with h | h | h | h
      · omega
      · obtain ⟨o,_,_,_,says⟩ := rowed offers h
        unfold LoadedTables.offers at says
        rw [Bool.and_eq_true,show c.tables.symbol e.row = some s from is ▸ hs] at says
        have yes := says.2
        split at yes
        · rename_i eq _ _ _
          cases eq
          simp [defined] at yes
        · cases yes
      · obtain ⟨o,_,_,_,says⟩ := rowed copies h
        obtain ⟨q,hq,-,yes,-⟩ := copied_symbol says
        rw [is,hs] at hq
        cases hq
        rw [defined] at yes; cases yes
      · exact is ▸ h
    obtain ⟨o,need,name,version,-,optional,seen,open_⟩ := answer this
    have need := need.2
    simp only [← name,← version,← optional] at need
    rw [seen,open_]
    rw [Bool.and_eq_true] at need ⊢
    refine ⟨by simpa using need.1,?_⟩
    have need := need.2
    simp only [Bool.or_eq_true] at need ⊢
    rcases need with ((a | a) | a) | a
    · exact .inl (.inl (.inl a))
    · rw [Bool.and_eq_true] at a
      obtain ⟨k,at_,yes⟩ := (Option.any_eq_true _ _).mp a.2
      exact .inl (.inl (.inr ((Bool.and_eq_true _ _).mpr ⟨a.1,(Option.any_eq_true _ _).mpr ⟨k,at_,by rw [yes]; rfl⟩⟩)))
    · exact .inl (.inr a)
    · exact .inr a

/-- The tags for the work of other stages are those that they gave. -/
theorem settings_of (says : w.Says r c.tables) : ∀ n ∈ Stages.foreign, c.view.tags.lookup n = w.settings.lookup n := by
  have h := part says 16 rfl
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  exact h.1

private theorem chain_same (link : Nat) : ∀ n a, Stages.chain c.tables.number link n a = c.chain link n a
  | 0, _ => rfl
  | 1, _ => rfl
  | n+2, a => by simp only [Stages.chain,chain,chain_same link (n+1)]; rfl

/-- The selection takes each version from a library that defines it. -/
def Supplied (c : Case) (w : Wanted) : Prop :=
  ∀ v ∈ w.features ++ w.copies.filterMap (·.version) ++ w.requests.filterMap (·.version),
    ∃ l ∈ c.link.source.libraries, letters l.soname = v.1 ∧ ∃ t ∈ l.versions, letters t = v.2

/-- The part of the condition `dynamic symbols` about versions. -/
theorem versioned_of (says : w.Says r c.tables) (count : r.count = c.places.count) (supplied : c.Supplied w) : c.versioned = true := by
  have h := part says 18 rfl
  have needed := part says 9 rfl
  have versions := part says 6 rfl
  simp only [LoadedTables.linked,chain_same,count,Bool.and_eq_true] at h
  simp only [Bool.and_eq_true,List.all_eq_true] at versions
  have all : (c.view.versions.all fun (i,library,v) => (c.strings 1).contains (some library) &&
      (c.view.optional.contains i || c.link.source.libraries.any fun l => letters l.soname == library && l.versions.any (letters · == v))) = true := by
    rw [List.all_eq_true]
    rintro ⟨i,library,v⟩ mem
    obtain ⟨want,lib⟩ := versions.1.1 _ mem
    rw [HashSet.contains_ofList,List.contains_iff_mem] at want
    obtain ⟨l,hl,named_,t,ht,is⟩ := supplied _ want
    rw [Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨?_,.inr ?_⟩
    · rw [show c.strings 1 = w.needed.map some from beq_iff_eq.mp needed,List.contains_iff_mem]
      exact List.mem_map_of_mem (List.contains_iff_mem.mp lib)
    · rw [← Array.any_toList,List.any_eq_true]
      refine ⟨l,by simpa using hl,?_⟩
      simp only [Bool.and_eq_true,beq_iff_eq]
      exact ⟨named_,by first | exact List.any_eq_true.mpr ⟨t,ht,by simpa using is⟩ | exact Array.any_eq_true'.mpr ⟨t,ht,by simpa using is⟩⟩
  unfold versioned
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨h.1.1.1.1,h.1.1.1.2⟩,h.1.1.2⟩,all⟩,h.1.2⟩,h.2⟩

/-- The part of the condition `loader flags` about tags. -/
theorem understood_of (says : w.Says r c.tables) (asked : Names c w) (flags : Flagged c w) : c.understood = true := by
  have h := part says 17 rfl
  simp only [asked.texts,flags.lone,List.any_map,Bool.and_eq_true] at h
  unfold understood
  rw [Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨.inr h.1,h.2⟩

/-- What stream 124 needs from the others to deliver its conditions. -/
structure Given (c : Case) (w : Wanted) (r : Rows) : Prop where
  count : r.count = c.places.count
  names : Names c w
  flags : Flagged c w
  /-- 125 and 89 write the type of the file, and `.interp` with its header. -/
  loader : c.directory = c.named
  exports : Exported c w r
  moved : Moved c w r
  requests : Requested c w r
  supplied : c.Supplied w
  /-- 123 knows whether the loader fills in offsets from the thread pointer. -/
  anchored : c.anchored = true
  /-- 125 puts constructors and destructors in order, and gives the places and sizes of their lists. -/
  constructors : (∀ n ∈ Stages.foreign, c.view.tags.lookup n = w.settings.lookup n) → c.startsAndStops = true

open LinkReference.Equivalence (Stage Delivers owner owners every_condition) in
/-- The tables deliver what the join asks of them. -/
theorem delivers (says : w.Says r c.tables) (given : Given c w r) : Delivers Stage.tables c := by
  intro x mem own
  -- Check the closed list of owners separately from the symbolic condition values.
  have stages : (owners.map Prod.fst).map owner = owners.map Prod.snd := by decide +kernel
  have pair : (Stage.tables,x.2) ∈ (owners.map Prod.snd).zip (c.conditions.map Prod.snd) := by
    rw [← stages,← every_condition c,List.zip_map_left,← List.zip_of_prod (xs := c.conditions) rfl rfl,← own]
    exact List.mem_map_of_mem (f := Prod.map owner id) mem
  have selected := (List.mem_filter (p := fun y : Stage × Bool => decide (y.1 = Stage.tables))).mpr
    ⟨pair,decide_eq_true rfl⟩
  have checks : x.2 ∈ [c.startsAndStops,c.directory,c.spelled,c.manners && c.understood && c.anchored,
      c.exports,c.requests && c.versioned,c.aliases,c.hashed] :=
    List.mem_map_of_mem (f := Prod.snd) selected
  rw [given.constructors (settings_of says),given.loader,named_of says given.names,spelled_of says,
    manners_of says given.flags,understood_of says given.names given.flags,given.anchored,exports_of says given.exports,
    requests_of says given.count given.requests,versioned_of says given.count given.supplied,
    aliases_of says given.count given.moved,hashed_of says given.count] at checks
  simpa using checks

/-- If the claim can read the file, the stage reads the same tables from it. -/
theorem read_of_open {b : ByteArray} {f : File} (opened : File.open b none = .ok f) : ∃ s t, f.view.segments.filter (·.kind == 2) = [s] ∧
    LoadedTables.read b f.view.segments s = .ok t ∧ ∀ p places (w : Wanted) (r : Rows), w.parts r t = w.parts r (tables ⟨p,places,f⟩) := by
  unfold File.open at opened
  split at opened
  case h_2 => cases opened
  rename_i v read
  cases opened
  obtain ⟨s,found,tags,versions,machine⟩ := View.read_dynamic read
  obtain ⟨m,_,_,ss,_,_,ts,_,_,_,vs,os,ow⟩ := v
  cases machine
  refine ⟨s,⟨b,{machine := .x86, kind := 0, start := 0, segments := ss, access := [], physical := [], tags := ts, interp := none, entries := [], sites := {}, versions := vs, optional := os, own := ow}⟩,
    found,?_,fun p places w r => ?_⟩
  · exact CoreLink.bind_ok.mpr ⟨_,tags,CoreLink.bind_ok.mpr ⟨_,versions,rfl⟩⟩
  · rfl

/-- Tables that say what was asked for in the stage's reading also say it in the claim's. -/
theorem says_of_open {b : ByteArray} {f : File} {p : Selection} {places : Places} (opened : File.open b none = .ok f) {s : Relr.Mapping.Segment} {t : LoadedTables}
    (one : f.view.segments.filter (·.kind == 2) = [s]) (read : LoadedTables.read b f.view.segments s = .ok t) (says : w.Says r t) :
    w.Says r (tables ⟨p,places,f⟩) := by
  obtain ⟨s',t',one',read',same⟩ := read_of_open opened
  rw [one] at one'
  cases one'
  rw [read] at read'
  cases read'
  unfold Wanted.Says
  rw [← same]
  exact says

#print axioms says_of_open
#print axioms delivers
end SystemLink.Meaning.Case
