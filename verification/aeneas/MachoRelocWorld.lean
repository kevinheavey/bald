import MachoRelocApart
import MachoRelocThreads
import MachoLinkBaldPlaces

/-! What Bald's tables stand for in a link: its records in plain types (`MachoLinkBald`), and through these the claim's files, names and addresses. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open MachoLink (Home ObjectFile Symbol)
open MachoLink.Meaning (Image Seen Choice)
open MachoLink.Bald (Selected Assigned Sense)
namespace MachoRelocWorld
open MachoTargets (Entry Object Def type shared weak lookup entry)
open MachoRelocLookups (targets Tidy)
set_option linter.unusedSimpArgs false

/-- A link of the claim's with an image, and Bald's records of it. `text` says which name each number is. -/
structure World where
  l : MachoLink.Meaning.Link
  sel : Selected
  given : Assigned
  seen : Seen
  im : Image
  text : bald_macho_names.NameId → String

/-- Some symbol of the object is at `v` in its section `q`. -/
def Valid (C : RelocContext) (o : bald_macho_ids.ObjectId) (q : bald_macho_ids.InputSectionId) (v : Std.U64) : Prop :=
  ∃ (x : Object) (i : Nat) (y : Entry), C.objects.val[o.val]? = some x ∧ x.symbols.val[i]? = some y ∧ x.sym_sect.val[i]? = some q ∧ type y = 7 ∧ y.n_value = v

/-- What a definition of the table stands for. `Common` has an address: of tentative storage, or of the Mach header. -/
def Stands (w : World) (d : Def) (h : Sense) : Prop :=
  match d, h with
  | .Section o _ v, Sense.place object address => object = o.val ∧ address = v.val
  | .Absolute v, Sense.number n => n = v.val ∧ v.val < 2^63
  | .Common u, Sense.common called => ∃ i, w.l.pieces.commons[called]? = some i ∧ ∀ b, w.im.at i = some b → u.val = b
  | .Common u, Sense.header => u.val = w.seen.view.base
  | _, _ => False

/-- **The tables of a link.** -/
structure Tables (C : RelocContext) (w : World) : Prop where
  tidy : Tidy C
  fits : w.sel.Fits w.l
  /-- The table has the definition of each name that Bald's records have as one, and an entry for each other image's name. -/
  globals : ∀ id, match lookup (targets C) id with
    | some d => ∃ h, w.sel.names (w.text id) = some h ∧ Stands w d h
    | none => ∀ h, w.sel.names (w.text id) = some h → (∃ origin, h = .import_ origin) ∨ ∃ m, h = .selector m
  imports : ∀ id, ∃ b, bald_macho_name_map.NameSet.contains C.imports.names id = ok b ∧
    (b = true ↔ ∃ origin, w.sel.names (w.text id) = some (.import_ origin))
  symbols : ∀ id o q v, lookup (targets C) id = some (.Section o q v) → Valid C o q v
  /-- Where the layout put a symbol is where the claim's image has its piece. -/
  places : ∀ f o q v k i offset b, w.sel.object f = some o.val → Valid C o q v →
    w.l.pieces.of w.l.job.resolved (.inside f k v.val) = some (i,offset) → w.im.at i = some b → MachoTargets.Put (targets C) (.Section o q v) (b+offset)
  /-- Bald's section of a thread-local descriptor is of that type, and none of the tentative ones or the header is in such a section. -/
  kinds : ∀ f o q v k i offset, w.sel.object f = some o.val → Valid C o q v → w.l.pieces.of w.l.job.resolved (.inside f k v.val) = some (i,offset) →
    (MachoRelocThreads.Threaded C (.Section o q v) ↔ MachoLink.Bald.describes w.l (.inside f k v.val) = true)
  ordinary : ∀ id u, lookup (targets C) id = some (.Common u) → ¬MachoRelocThreads.Threaded C (.Common u)
  low : ∀ h i offset b, w.l.pieces.of w.l.job.resolved h = some (i,offset) → w.im.at i = some b → b+offset < 2^62
  base : w.seen.view.base < 2^62

/-- A symbol of an object, as Bald and the Lean linker read it. -/
structure Same (C : RelocContext) (w : World) (o : bald_macho_ids.ObjectId) (f i : Nat) (y : Entry) (id : bald_macho_names.NameId) (p : ObjectFile) (s : Symbol) : Prop where
  object : w.sel.object f = some o.val
  file : w.l.files[f]? = some p
  symbol : p.symbols[i]? = some s
  external : s.external = true ↔ shared y
  value : s.value = y.n_value.val
  text : w.text id = s.name
  location : match s.location with
    | .inside _ => type y = 7
    | .absolute => type y = 1 ∧ y.n_value.val < 2^63
    | .undefined | .common .. => type y ≠ 7 ∧ type y ≠ 1 ∧ shared y
    | .alias _ => False
  /-- A definition that no other one can replace is the chosen one. -/
  strong : shared y → type y = 7 ∨ type y = 1 → ¬weak y →
    w.l.job.resolved.home (w.l.job.resolved.named s.name) = MachoLink.Resolved.symbolHome f s
  /-- A name that an object defines has an entry. -/
  listed : weak y → lookup (targets C) id ≠ none
  /-- Nothing that is kept refers to a name that dead stripping has taken away. -/
  used : ¬w.sel.dropped s.name

variable {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {f : Nat} {i : Std.U32} {x : Object} {y : Entry} {id : bald_macho_names.NameId}
  {p : ObjectFile} {s : Symbol}

theorem local_is (same : Same C w o f i.val y id p s) (off : ¬shared y) :
    s.external = false ∧ w.l.job.resolved.home (w.l.job.resolved.referent f i.val) = MachoLink.Resolved.symbolHome f s := by
  have out : s.external = false := by simpa using fun h => off (same.external.mp h)
  have file : w.l.job.resolved.files[f]? = some p := same.file
  refine ⟨out,?_⟩
  unfold MachoLink.Resolved.referent
  simp only [file,Option.bind_some,same.symbol]
  have at_ := same.location
  cases place : s.location <;> rw [place] at at_ <;> simp_all [MachoLink.Resolved.home,same.symbol]

theorem named_is (same : Same C w o f i.val y id p s) (out : shared y) :
    w.l.job.resolved.referent f i.val = w.l.job.resolved.named s.name := by
  have file : w.l.job.resolved.files[f]? = some p := same.file
  unfold MachoLink.Resolved.referent
  simp only [file,Option.bind_some,same.symbol]
  have at_ := same.location
  cases place : s.location <;> rw [place] at at_ <;> simp_all [same.external.mpr out]

/-- What `Def` stands for the claim's address of a symbol. -/
def Lands (C : RelocContext) (d : Option Def) : MachoLink.Reloc.Home → Prop
  | .image a => ∃ v n, d = some v ∧ MachoTargets.Put (targets C) v n ∧ a = (n : Int) ∧ n < 2^62
  | .constant a => ∃ v n, d = some v ∧ MachoTargets.Put (targets C) v n ∧ a = (n : Int) ∧ n < 2^63
  | .outside => d = none

/-- **The definition of a symbol.** What Bald takes is what the claim resolves the symbol to. The stub that passes on a selector has its own table. -/
theorem home_is (tables : Tables C w) (same : Same C w o f i.val y id p s) (obj : C.objects.val[o.val]? = some x) (sym : x.symbols.val[i.val]? = some y)
    (sect : type y = 7 → ∃ q, x.sym_sect.val[i.val]? = some q) (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n)) {c : Choice} {via}
    {d : MachoLink.Reloc.Resolved} (known : w.l.resolve w.im w.seen.view.base c (w.l.job.resolved.referent f i.val) via = some d) :
    ∃ t, MachoTargets.Takes (targets C) x o i y id t ∧ Lands C t d.home ∧
      (d.home = .outside ↔ type y ≠ 7 ∧ type y ≠ 1 ∧ ∃ origin, w.sel.names (w.text id) = some (.import_ origin)) ∧
      ∀ v, t = some v → (MachoRelocThreads.Threaded C v ↔ d.descriptor = true) := by
  obtain ⟨-,-,-,-,home⟩ := MachoLink.Bald.resolve_is known
  have at_ := same.location
  -- A definition that counts is the object's own.
  have mine : type y = 7 ∨ type y = 1 → ¬(weak y ∧ shared y) →
      w.l.job.resolved.home (w.l.job.resolved.referent f i.val) = MachoLink.Resolved.symbolHome f s := fun here alone => by
    by_cases out : shared y
    · rw [named_is same out]; exact same.strong out here fun k => alone ⟨k,out⟩
    · exact (local_is same out).2
  by_cases one : type y = 1
  · refine ⟨_,.absolute one,?_⟩
    rw [mine (.inr one) fun k => by have := k.1.1; omega] at home
    cases place : s.location <;> rw [place] at at_ <;> simp only [one] at at_ <;> try (simp at at_; done)
    simp only [MachoLink.Resolved.symbolHome,place] at home
    rw [home.1]
    exact ⟨⟨_,_,rfl,rfl,by rw [same.value],at_.2⟩,by simp [one],by rintro v ⟨⟩; simp [MachoRelocThreads.Threaded,home.2]⟩
  by_cases own : type y = 7 ∧ ¬(weak y ∧ shared y)
  · obtain ⟨seven,alone⟩ := own
    obtain ⟨q,has⟩ := sect seven
    refine ⟨_,.own seven alone has,?_⟩
    rw [mine (.inl seven) alone] at home
    cases place : s.location <;> rw [place] at at_ <;> simp only [seven] at at_ <;> try simp at at_
    simp only [MachoLink.Resolved.symbolHome,place] at home
    obtain ⟨j,offset,b,of_,there,is,kind⟩ := home
    rw [is,kind]
    rw [same.value] at of_
    have valid : Valid C o q y.n_value := ⟨x,i.val,y,obj,sym,has,seven,rfl⟩
    exact ⟨⟨_,b+offset,rfl,tables.places _ _ _ _ _ _ _ _ same.object valid of_ there,rfl,tables.low _ _ _ _ of_ there⟩,
      by simp [seven],by rintro v ⟨⟩; rw [same.value]; exact tables.kinds _ _ _ _ _ _ _ same.object valid of_⟩
  have out : shared y := by
    by_cases seven : type y = 7
    · exact by_contra fun h => own ⟨seven,fun k => h k.2⟩
    · cases place : s.location <;> rw [place] at at_ <;> simp only [seven,one] at at_ <;> simp at at_ <;> exact at_.2.2
  have light : type y = 7 → weak y ∧ lookup (targets C) id ≠ none := fun seven => by
    have := by_contra fun h => own ⟨seven,h⟩
    exact ⟨this.1,same.listed this.1⟩
  refine ⟨_,.table one out light,?_⟩
  have found : w.l.job.resolved.home (w.l.job.resolved.referent f i.val) ≠ .missing := fun h => by rw [h] at home; exact home
  obtain ⟨h,sense,is⟩ := (tables.fits.names f o.val p i.val s same.object same.file same.symbol (same.external.mpr out) found).resolve_left same.used
  have table := tables.globals id
  rw [same.text,sense] at table
  rw [same.text,sense]
  cases has : lookup (targets C) id with
  | none =>
    rw [has] at table
    rcases table h rfl with ⟨origin,rfl⟩ | ⟨n,rfl⟩
    · obtain ⟨provider,at_,-⟩ := is
      rw [at_] at home
      rw [home.1]
      exact ⟨rfl,by simpa using ⟨fun seven => (light seven).2 has,one⟩,nofun⟩
    · exact absurd sense (plain out n)
  | some v =>
    rw [has] at table
    obtain ⟨h',eq,stands⟩ := table
    cases eq
    have image {n : Nat} (put : MachoTargets.Put (targets C) v n) (low : n < 2^62) (at_ : d.home = .image (n : Nat)) (no : ∀ origin, h ≠ .import_ origin)
        (kind : MachoRelocThreads.Threaded C v ↔ d.descriptor = true) :
        Lands C (some v) d.home ∧ (d.home = .outside ↔ type y ≠ 7 ∧ type y ≠ 1 ∧ ∃ origin, some h = some (.import_ origin)) ∧
          ∀ v', some v = some v' → (MachoRelocThreads.Threaded C v' ↔ d.descriptor = true) := by
      rw [at_]
      exact ⟨⟨v,n,rfl,put,rfl,low⟩,by simpa using fun _ _ origin => no origin,by rintro v' ⟨⟩; exact kind⟩
    cases h with
    | place object address =>
      obtain ⟨g,k,obj',is⟩ := is
      cases v with
      | «Section» o' q v =>
        obtain ⟨rfl,rfl⟩ := stands
        rw [is] at home
        obtain ⟨j,offset,b,of_,there,is,kind⟩ := home
        exact image (tables.places _ _ _ _ _ _ _ _ obj' (tables.symbols _ _ _ _ has) of_ there) (tables.low _ _ _ _ of_ there) is nofun
          (by rw [kind]; exact tables.kinds _ _ _ _ _ _ _ obj' (tables.symbols _ _ _ _ has) of_)
      | _ => exact stands.elim
    | number n =>
      cases v with
      | Absolute v =>
        obtain ⟨rfl,small⟩ := stands
        rw [show _ = _ from is] at home
        rw [home.1]
        exact ⟨⟨_,_,rfl,rfl,rfl,small⟩,by simp,by rintro v' ⟨⟩; simp [MachoRelocThreads.Threaded,home.2]⟩
      | _ => exact stands.elim
    | common called =>
      cases v with
      | Common u =>
        obtain ⟨j,listed,at_⟩ := stands
        rw [show _ = _ from is] at home
        obtain ⟨j',offset,b,of_,there,is,kind⟩ := home
        have low := tables.low _ _ _ _ of_ there
        simp only [MachoLink.Pieces.of,listed,Option.map_some,Option.some.injEq,Prod.mk.injEq] at of_
        obtain ⟨rfl,rfl⟩ := of_
        exact image (show _ = _ from (at_ b there).symm) low is nofun (by simpa [kind,MachoLink.Bald.describes] using tables.ordinary _ _ has)
      | _ => exact stands.elim
    | header =>
      cases v with
      | Common u =>
        rw [show _ = _ from is] at home
        exact image (show _ = _ from (show u.val = _ from stands).symm) tables.base home.1 nofun (by simpa [home.2] using tables.ordinary _ _ has)
      | _ => exact stands.elim
    | selector n => cases v <;> exact stands.elim
    | import_ origin => cases v <;> exact stands.elim

theorem import_is (tables : Tables C w) (same : Same C w o f i.val y id p s) (out : shared y) {c : Choice} {via} {d : MachoLink.Reloc.Resolved}
    (known : w.l.resolve w.im w.seen.view.base c (w.l.job.resolved.referent f i.val) via = some d) :
    d.home = .outside ↔ ∃ origin, w.sel.names s.name = some (.import_ origin) := by
  obtain ⟨-,-,-,-,home⟩ := MachoLink.Bald.resolve_is known
  have found : w.l.job.resolved.home (w.l.job.resolved.referent f i.val) ≠ .missing := fun h => by rw [h] at home; exact home
  obtain ⟨h,sense,is⟩ := (tables.fits.names f o.val p i.val s same.object same.file same.symbol (same.external.mpr out) found).resolve_left same.used
  rw [sense]
  cases h with
  | import_ origin =>
    obtain ⟨provider,at_,-⟩ := is
    rw [at_] at home
    simp [home.1]
  | place o a => obtain ⟨g,k,-,at_⟩ := is; rw [at_] at home; obtain ⟨_,_,_,_,_,at_,_⟩ := home; simp [at_]
  | number n => rw [show _ = _ from is] at home; simp [home.1]
  | common n => rw [show _ = _ from is] at home; obtain ⟨_,_,_,_,_,at_,_⟩ := home; simp [at_]
  | header => rw [show _ = _ from is] at home; simp [home.1]
  | selector n => obtain ⟨g,k,a,-,at_,-⟩ := is; rw [at_] at home; obtain ⟨_,_,_,_,_,at_,_⟩ := home; simp [at_]

open Classical in
/-- **The cells and stubs of a link**, as Bald's tables and its records have them. -/
structure Cells (C : RelocContext) (w : World) : Prop where
  stub : ∀ id, w.given.stub (w.text id) = (if ∃ origin, w.sel.names (w.text id) = some (.import_ origin) then entry C.imports.stub id
    else entry C.imports.weak_stub id).map (·.val)
  slot : ∀ id, w.given.slot (.name (w.text id)) = (if ∃ origin, w.sel.names (w.text id) = some (.import_ origin) then entry C.imports.got id
    else entry C.imports.local_got id).map (·.val)
  thread : ∀ id, w.given.thread (.name (w.text id)) = (entry C.imports.tlv id).map (·.val)
  own_slot : ∀ o i, w.given.slot (.own o.val i.val) =
    ((C.imports.local_got_symbol.entries.find? fun e => decide ((⟨o,i⟩ : bald_macho_ids.InputSymbolId) = e.1)).map Prod.snd).map (·.val)
  own_thread : ∀ o i, w.given.thread (.own o.val i.val) =
    ((C.imports.tlv_symbol.entries.find? fun e => decide ((⟨o,i⟩ : bald_macho_ids.InputSymbolId) = e.1)).map Prod.snd).map (·.val)
  selectors : ∀ id, (∀ n, w.sel.names (w.text id) ≠ some (.selector n)) → entry C.imports.objc_stub id = none
  low : ∀ v, (∃ n, w.given.stub n = some v) ∨ (∃ k, w.given.slot k = some v ∨ w.given.thread k = some v) → v < 2^62

/-- What was made ready for a relocation: Bald refuses others, or gives the symbol a cell or a stub first. -/
structure Needs (d : MachoLink.Reloc.Resolved) (reach : MachoLink.Reloc.Reach) (addend : Int) : Prop where
  ordinary : reach ≠ .thread → d.descriptor = false
  stub : reach = .call → d.home = .outside → d.stub.isSome = true
  slot : reach = .slot → d.home = .outside → d.slot.isSome = true
  thread : reach = .thread → d.thread.isSome = true → d.descriptor = true ∨ d.home = .outside
  relaxed : (reach = .slot ∧ d.slot = none ∨ reach = .thread ∧ d.thread = none ∧ d.descriptor = true) →
    d.home ≠ .outside → (∃ a, d.home = .image a) ∧ d.coalesced = false ∧ addend = 0

/-- **Bald's tables answer as the claim asks**, for a symbol that a relocation names. -/
theorem answers_is (tables : Tables C w) (cells : Cells C w) (same : Same C w o f i.val y id p s) (row : MachoKnown.Row (targets C) o x i y)
    (named : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok id) (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n))
    {r : MachoTargets.Info} (ext : MachoTargets.external r) (is : MachoTargets.number r = i.val) {behind : Nat} {d : MachoLink.Reloc.Resolved}
    {reach : MachoLink.Reloc.Reach} {addend : Int}
    (known : (w.l.context w.seen w.im f (w.given.choice (MachoLink.Bald.key s o.val i.val)) behind).symbol i.val = some d) (needs : Needs d reach addend)
    (apart : ∀ a : Std.I64, a ≠ 0#i64 → ∃ u, RelocContext.symbol_plus C o (some i) a = ok u ∧ (∀ v ∈ u, MachoRelocNames.Low v) ∧ match d.home with
      | .image b => (u.map (fun v => (v.val : Int))).getD (b+a.val) =
          (w.l.context w.seen w.im f (w.given.choice (MachoLink.Bald.key s o.val i.val)) behind).offset i.val b a.val
      | _ => u = none)
    (start : (w.l.context w.seen w.im f (w.given.choice (MachoLink.Bald.key s o.val i.val)) behind).apart i.val 0 = none) :
    MachoRelocLookups.Answers C o i y id r (w.l.context w.seen w.im f (w.given.choice (MachoLink.Bald.key s o.val i.val)) behind) i.val d reach addend := by
  have resolve : w.l.resolve w.im w.seen.view.base (w.given.choice (MachoLink.Bald.key s o.val i.val)) (w.l.job.resolved.referent f i.val)
      (w.l.aliased (w.given.choice (MachoLink.Bald.key s o.val i.val)) f i.val) = some d := known
  have sect : type y = 7 → ∃ q, x.sym_sect.val[i.val]? = some q := fun seven => by obtain ⟨k,_,has,_⟩ := row.inside seven; exact ⟨k,has⟩
  obtain ⟨t,takes,lands,outside,threads⟩ := home_is tables same row.object row.entry sect plain resolve
  obtain ⟨-,stub_,slot_,thread_,-⟩ := MachoLink.Bald.resolve_is resolve
  obtain ⟨b,contains,imports⟩ := tables.imports id
  have own : MachoRelocLookups.Own y ↔ ¬shared y := by
    refine ⟨And.right,fun off => ⟨?_,off⟩⟩
    have at_ := same.location
    cases place : s.location <;> rw [place] at at_ <;> simp_all
  have low {u : Std.U64} (h : (∃ n, w.given.stub n = some u.val) ∨ ∃ k, w.given.slot k = some u.val ∨ w.given.thread k = some u.val) :
    MachoRelocNames.Low u := cells.low _ h
  have key (out : shared y) : MachoLink.Bald.key s o.val i.val = .name (w.text id) := by
    unfold MachoLink.Bald.key; rw [ite_eq_left (same.external.mpr out),same.text]
  have key' (off : ¬shared y) : MachoLink.Bald.key s o.val i.val = .own o.val i.val := by
    unfold MachoLink.Bald.key; rw [ite_eq_right fun h => off (same.external.mp h)]
  have reached : d.home = .outside → shared y := fun h => by_contra fun off => by
    have := (own.mpr off).1; have := outside.mp h; omega
  have imported (out : shared y) : (∃ origin, w.sel.names (w.text id) = some (.import_ origin)) ↔ d.home = .outside := by
    rw [same.text]; exact (import_is tables same out resolve).symm
  have target := MachoTargets.symbol_is takes tables.tidy.globals row.object row.entry named ext is
  constructor
  case known => exact known
  case outside => exact ⟨b,contains,by rw [imports]; exact outside⟩
  case home =>
    cases home : d.home with
    | outside =>
      rw [home] at lands
      cases (show t = none from lands)
      exact target
    | image a =>
      rw [home] at lands
      obtain ⟨v,n,rfl,put,rfl,small⟩ := lands
      obtain ⟨u,run,rfl⟩ := target n put
      exact ⟨u,run,rfl,small⟩
    | constant a =>
      rw [home] at lands
      obtain ⟨v,n,rfl,put,rfl,small⟩ := lands
      obtain ⟨u,run,rfl⟩ := target n put
      refine ⟨u,run,?_⟩
      change u.bv.toNat < 2^63 at small
      change u.bv.toInt = (u.bv.toNat : Int)
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  case apart => exact apart
  case start => exact start
  case ordinary => exact needs.ordinary
  case call =>
    intro call
    have some_ := needs.stub call
    rw [stub_] at some_ ⊢
    unfold MachoLink.Bald.Assigned.choice at some_ ⊢
    unfold MachoRelocLookups.stub
    by_cases out : shared y
    · rw [key out] at some_ ⊢
      have given := cells.stub id
      simp only [imported out,out,ite_true] at given some_ ⊢
      refine ⟨cells.selectors id (by rw [same.text]; exact plain out),?_⟩
      split <;> rename_i home <;> simp only [home,ite_true,ite_false] at given
      · have some_ := some_ home
        rw [given] at some_ ⊢
        obtain ⟨u,has⟩ := Option.isSome_iff_exists.mp (by simpa using some_)
        exact ⟨u,has,by rw [has]; rfl,low (.inl ⟨w.text id,by rw [given,has]; rfl⟩)⟩
      · exact ⟨by rw [given,Option.map_map]; rfl,fun u mem => low (.inl ⟨w.text id,by rw [given,show _ = some u from mem]; rfl⟩)⟩
    · rw [key' out]
      simp only [out,ite_false,show d.home ≠ .outside from fun h => out (reached h)]
      exact ⟨trivial,by simp⟩
  case slot =>
    intro slot
    have some_ := needs.slot slot
    rw [slot_] at some_ ⊢
    unfold MachoLink.Bald.Assigned.choice at some_ ⊢
    unfold MachoRelocLookups.cell
    by_cases out : shared y
    · rw [key out] at some_ ⊢
      have given := cells.slot id
      simp only [imported out,own,out,not_true,ite_false] at given some_ ⊢
      split <;> rename_i home <;> simp only [home,ite_true,ite_false] at given
      · have some_ := some_ home
        rw [given] at some_ ⊢
        obtain ⟨u,has⟩ := Option.isSome_iff_exists.mp (by simpa using some_)
        exact ⟨u,has,by rw [has]; rfl,low (.inr ⟨.name (w.text id),.inl (by rw [given,has]; rfl)⟩)⟩
      · exact ⟨by rw [given,Option.map_map]; rfl,fun u mem => low (.inr ⟨.name (w.text id),.inl (by rw [given,show _ = some u from mem]; rfl)⟩)⟩
    · rw [key' out]
      have given := cells.own_slot o i
      simp only [own,out,not_false_eq_true,ite_true,ite_false,show d.home ≠ .outside from fun h => out (reached h)]
      exact ⟨by rw [given,Option.map_map]; rfl,fun u mem => low (.inr ⟨.own o.val i.val,.inl (by rw [given,show _ = some u from mem]; rfl)⟩)⟩
  case thread =>
    intro thread
    refine ⟨?_,?_,needs.thread thread⟩
    · rw [thread_]
      unfold MachoLink.Bald.Assigned.choice MachoRelocLookups.cell
      by_cases out : shared y
      · rw [key out]
        have given := cells.thread id
        simp only [own,out,not_true,ite_false]
        exact ⟨by rw [given,Option.map_map]; rfl,fun u mem => low (.inr ⟨.name (w.text id),.inr (by rw [given,show _ = some u from mem]; rfl)⟩)⟩
      · rw [key' out]
        have given := cells.own_thread o i
        simp only [own,out,not_false_eq_true,ite_true]
        exact ⟨by rw [given,Option.map_map]; rfl,fun u mem => low (.inr ⟨.own o.val i.val,.inr (by rw [given,show _ = some u from mem]; rfl)⟩)⟩
    · obtain ⟨r,run,ok_⟩ := MachoRelocThreads.valid_is tables.tidy row named takes contains (by
        rintro o' k' v rfl
        cases home : d.home with
        | outside => rw [home] at lands; cases lands
        | image a => rw [home] at lands; obtain ⟨_,n,⟨⟩,⟨s,b,has,_⟩,_⟩ := lands; exact ⟨s,has⟩
        | constant a => rw [home] at lands; obtain ⟨_,n,⟨⟩,⟨s,b,has,_⟩,_⟩ := lands; exact ⟨s,has⟩)
      refine ⟨r,run,ok_.trans ?_⟩
      cases t with
      | none =>
        have home : d.home = .outside := by
          cases home : d.home with
          | outside => rfl
          | image a => rw [home] at lands; obtain ⟨_,_,⟨⟩,_⟩ := lands
          | constant a => rw [home] at lands; obtain ⟨_,_,⟨⟩,_⟩ := lands
        have := imports.mpr (outside.mp home).2.2
        simp [home,this]
      | some v =>
        have home : d.home ≠ .outside := fun h => by rw [h] at lands; cases lands
        simp only [threads v rfl,home,ne_eq,not_false_eq_true,and_true]
  case relaxed => exact needs.relaxed

#print axioms home_is
#print axioms answers_is

end MachoRelocWorld
