import WasmChosen
import WasmLinkBald

/-! What archive resolution selects, as `WasmLink.Meaning.Selected` has it for the later stages. Definitions of the linker's own come later. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds
open WasmChosen (Spelled)
open WasmReplay (Setting seenOf isGlobal)
open WasmWinner (Object Row symbol?)
open WasmLink.Meaning (Selected Held Link)
namespace WasmSelected
set_option linter.unusedSectionVars false
variable {σ : Type} [bald_wasm_archive_rounds.Foreign σ] [bald_wasm_archive_rounds.Calls σ]

/-- The kinds of symbols by their number in a file. -/
def kindOf (k : Nat) : WasmLink.SymbolKind := match k with | 0 => .func | 1 => .data | 2 => .global | 3 => .section_ | 4 => .tag | _ => .table

/-- What Bald's symbol stands for. -/
def heldOf (o : Object) (s : WasmWinner.Symbol) : Option Held :=
  if s.flags.val &&& 0x10 ≠ 0 then some (.missing (kindOf s.kind.val))
  else if s.flags.val &&& 0x200 ≠ 0 then some (.number s.offset.val)
  else match s.kind.val with
    | 0 => some (.item .func (s.index.val-o.imports.val.length))
    | 1 => some (.data s.index.val s.offset.val)
    | 2 => some (.item .global (s.index.val-o.globals.val.length))
    | 3 => none
    | 4 => some (.item .tag (s.index.val-o.tag_imports.val.length))
    | _ => some (.item .table (s.index.val-o.tables.val.length))

/-- `resolve_exact` says that `link::resolve` does this. -/
def resolved (os : List Object) (look : Str → Option Row) (r : Row) : Row :=
  match symbol? os r with
  | some s => if s.flags.val &&& 3 = 2 then r else (look s.«name»).getD r
  | none => r

/-- **What Bald selected,** in the terms of the later stages. `order` has the files in Bald's list, and `parsed` those of the link. -/
def selected (os : List Object) (look : Str → Option Row) (order parsed : List Nat) : Selected where
  object b := ((parsed[b]?).map fun f => order.idxOf f).getD 0
  symbol r := do heldOf (← os[r.1]?) (← symbol? os r)
  resolve := resolved os look
  made _ := none

/-- What archive resolution leaves in the table of definitions: `chosen_right` and `nobody_right` prove this. -/
structure Table (g : Setting) (l : Link) (parsed order : List Nat) (look : Str → Option Row) : Prop where
  chosen : ∀ id z a k, id < g.names → Spelled z (g.spell id) → l.chosen[g.spell id]? = some (a,k) →
    ∃ p f, parsed[a]? = some f ∧ order[p]? = some f ∧ look z = some (p,k)
  nobody : ∀ id z, id < g.names → Spelled z (g.spell id) → l.chosen[g.spell id]? = none → l.supplied[g.spell id]? = none → look z = none

theorem laid_right {g : Setting} {l : Link} {parsed listed others : List Nat} {first} {os : Slice Object} {order : List Nat} {calls tab}
    (good : g.Good) (found : g.Found l parsed listed first) (h : WasmChosen.Laid g l parsed listed others os order calls tab)
    (small : order.length ≤ Std.Usize.max) {look look' : Str → Option Row} {notes : List (Std.Usize × Std.Usize)}
    (keep : WasmWinner.Each (WasmWinner.KeepsFirst os) look notes look')
    (noted : ∀ r, r ∈ notes ↔ ∃ f, order[r.1.val]? = some f ∧ ∃ id, (id,f) ∈ first ∧ ∃ sy, (g.file f).symbols[r.2.val]? = some sy ∧ isGlobal sy = true ∧
      WasmReplay.isDefinition sy = true ∧ id < g.names ∧ g.spell id = sy.name)
    (typed : ∀ (c d : Std.Usize × Std.Usize) s a, c ∈ notes → symbol? os.val (WasmWinner.row c) = some s → symbol? os.val (WasmWinner.row d) = some a → s.«name» = a.«name» →
      WasmWinner.Counts os c → WasmWinner.Counts os d → a.kind = s.kind ∧ WasmWinner.Typed os s c d)
    (start : ∀ id z, id < g.names → Spelled z (g.spell id) → look z = tab id) : Table g l parsed order look' where
  chosen id z _ _ lt sp ch := h.chosen_right good found small keep noted typed lt sp (start id z lt sp) ch
  nobody id z lt sp none_ sup := h.nobody_right found keep lt (start id z lt sp) none_ sup

theorem table_right {g : Setting} {l : Link} {parsed listed others : List Nat} {first} {os : Slice Object} {order : List Nat} {syms calls tab}
    (good : g.Good) (found : g.Found l parsed listed first) (h : WasmChosen.Arranged g l parsed listed others os order syms calls tab)
    (small : order.length ≤ Std.Usize.max) {look look' : Str → Option Row} {notes : List (Std.Usize × Std.Usize)}
    (keep : WasmWinner.Each (WasmWinner.KeepsFirst os) look notes look')
    (noted : ∀ r, r ∈ notes ↔ ∃ f, order[r.1.val]? = some f ∧ ∃ id, (id,f) ∈ first ∧
      (WasmFirsts.firstOf (WasmReorder.symsOf syms f) id).map (·.index.val) = some r.2.val)
    (typed : ∀ (c d : Std.Usize × Std.Usize) s a, c ∈ notes → symbol? os.val (WasmWinner.row c) = some s → symbol? os.val (WasmWinner.row d) = some a → s.«name» = a.«name» →
      WasmWinner.Counts os c → WasmWinner.Counts os d → a.kind = s.kind ∧ WasmWinner.Typed os s c d)
    (start : ∀ id z, id < g.names → Spelled z (g.spell id) → look z = tab id) : Table g l parsed order look' where
  chosen id z _ _ lt sp ch := WasmChosen.chosen_right good found h small keep noted typed lt sp (start id z lt sp) ch
  nobody id z lt sp none_ sup := WasmChosen.nobody_right good found h keep lt (start id z lt sp) none_ sup

/-- What `Selected.Fits` asks about files. -/
def Files (l : Link) (x : Selected) : Prop :=
  (∀ a b, a < l.files.size → b < l.files.size → x.object a = x.object b → a = b) ∧
  (∀ f i o s, l.files[f]? = some o → o.symbols[i]? = some s → s.kind ≠ .section_ → x.symbol (x.object f,i) = o.held s) ∧
  (∀ f i s, l.symbol? (f,i) = some s → s.definition = .undefined → x.symbol (x.object f,i) = some (.missing s.kind)) ∧
  (∀ f i s, l.symbol? (f,i) = some s → WasmLink.Meaning.Symbol.isLocal s = true → x.to f i = (x.object f,i)) ∧
  (∀ f i s c, l.symbol? (f,i) = some s → s.kind ≠ .section_ → WasmLink.Meaning.Symbol.isLocal s = false → l.chosen[s.name]? = some c →
    x.to f i = (x.object c.1,c.2)) ∧
  (∀ f i s, l.symbol? (f,i) = some s → s.kind ≠ .section_ → WasmLink.Meaning.Symbol.isLocal s = false → l.chosen[s.name]? = none →
    l.supplied[s.name]? = none → x.to f i = (x.object f,i))

/-- What Bald's table has for the names that files use. -/
def Looked (l : Link) (os : List Object) (look : Str → Option Row) (x : Selected) : Prop :=
  (∀ f < l.files.size, x.object f < os.length) ∧
  (∀ f i s, l.symbol? (f,i) = some s → WasmLink.Meaning.Symbol.isLocal s = true → ∃ y, symbol? os (x.object f,i) = some y ∧ y.flags.val &&& 3 = 2) ∧
  ∀ f i s, l.symbol? (f,i) = some s → s.kind ≠ .section_ → WasmLink.Meaning.Symbol.isLocal s = false → ∃ y, symbol? os (x.object f,i) = some y ∧ Spelled y.«name» s.name ∧ y.flags.val &&& 3 ≠ 2 ∧
    (∀ c, l.chosen[s.name]? = some c → look y.«name» = some (x.object c.1,c.2)) ∧ (l.chosen[s.name]? = none → l.supplied[s.name]? = none → look y.«name» = none)

/-- **That holds of what Bald selected.** `held` is for the reader of objects: each symbol stands for what it
does in the file. Without `--wrap`, a name means itself (`Options.means`). Left for the linker's own definitions are names that no file defines (`rest`), of which this says that Bald has none yet. -/
theorem selected_right {g : Setting} {l : Link} {parsed listed others : List Nat} {first} {os : Slice Object} {order : List Nat} {calls tab}
    (good : g.Good) (found : g.Found l parsed listed first) (h : WasmChosen.Laid g l parsed listed others os order calls tab)
    {look : Str → Option Row} (table : Table g l parsed order look)
    (held : ∀ (p f i : Nat) o s sy, order[p]? = some f → f ∈ parsed → os.val[p]? = some o → o.symbols.val[i]? = some s → (g.file f).symbols[i]? = some sy →
      sy.kind ≠ .section_ ∨ sy.definition = .undefined → heldOf o s = (g.file f).held sy) :
    Files l (selected os.val look order parsed) ∧ Looked l os.val look (selected os.val look order parsed) := by
  let x := selected os.val look order parsed
  -- A file of the link, and its object.
  have files_ : ∀ {b : Nat} {o}, l.files[b]? = some o ↔ ∃ f, parsed[b]? = some f ∧ o = g.file f := by
    intro b o
    rw [← Array.getElem?_toList,found.files,List.getElem?_map]
    cases parsed[b]? <;> simp [eq_comm]
  have place : ∀ {b f : Nat}, parsed[b]? = some f → order[x.object b]? = some f := by
    intro b f hb
    have mem : f ∈ order := by rw [h.order_]; exact List.mem_append_left _ (found.same.mem_iff.mpr (List.mem_of_getElem? hb))
    have : x.object b = order.idxOf f := by simp [x,selected,hb]
    rw [this,List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mem),List.getElem_idxOf]
  have sole : ∀ {p q f : Nat}, order[p]? = some f → order[q]? = some f → p = q := fun hp hq =>
    (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hp).1 h.once).mp (hp.trans hq.symm)
  have symbols_ : ∀ {b i : Nat} {sy}, l.symbol? (b,i) = some sy → ∃ f, parsed[b]? = some f ∧ (g.file f).symbols[i]? = some sy := by
    intro b i sy hs
    obtain ⟨o,ho,hi⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨f,hb,rfl⟩ := files_.mp ho
    exact ⟨f,hb,hi⟩
  -- Bald's symbol for one of the file.
  have there : ∀ {b f i : Nat} {sy}, parsed[b]? = some f → (g.file f).symbols[i]? = some sy → ∃ o s, os.val[x.object b]? = some o ∧
      o.symbols.val[i]? = some s ∧ (sy.kind ≠ .section_ → Spelled s.«name» sy.name) ∧ WasmChosen.SameFlags s.flags.val sy.flags := by
    intro b f i sy hb hy
    obtain ⟨o,ho,all,_⟩ := h.object (place hb) (List.mem_of_getElem? hb)
    obtain ⟨s,hs,a,b⟩ := all i sy hy
    exact ⟨o,s,ho,hs,a,b⟩
  have stands : ∀ {b f i : Nat} {sy}, parsed[b]? = some f → (g.file f).symbols[i]? = some sy → sy.kind ≠ .section_ ∨ sy.definition = .undefined →
      x.symbol (x.object b,i) = (g.file f).held sy := by
    intro b f i sy hb hy c
    obtain ⟨o,s,ho,hs,_⟩ := there hb hy
    rw [← held _ f i o s sy (place hb) (List.mem_of_getElem? hb) ho hs hy c]
    show (do heldOf (← os.val[x.object b]?) (← symbol? os.val (x.object b,i))) = _
    simp [symbol?,ho,hs]
  have to_ : ∀ {b f i : Nat} {sy}, parsed[b]? = some f → (g.file f).symbols[i]? = some sy → ∃ z, (sy.kind ≠ .section_ → Spelled z sy.name) ∧
      x.to b i = if sy.flags &&& 3 = 2 then (x.object b,i) else (look z).getD (x.object b,i) := by
    intro b f i sy hb hy
    obtain ⟨o,s,ho,hs,a,c⟩ := there hb hy
    refine ⟨s.«name»,a,?_⟩
    show resolved os.val look (x.object b,i) = _
    unfold resolved
    simp only [symbol?,ho,Option.bind_some,hs,c.binding]
  -- A name that others see has a number.
  have number : ∀ {b f i : Nat} {sy}, parsed[b]? = some f → (g.file f).symbols[i]? = some sy → sy.kind ≠ .section_ → WasmLink.Meaning.Symbol.isLocal sy = false →
      ∃ id, id < g.names ∧ g.spell id = sy.name := by
    intro b f i sy hb hy kind seen_
    have lt := found.within f (List.mem_of_getElem? hb)
    have m : sy ∈ seenOf (g.file f) := List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy),by simp [isGlobal,kind,seen_]⟩
    obtain ⟨y,my,shows_⟩ := WasmChosen.forall₂_right (good.rows f lt) m
    exact ⟨y.id,good.ids f lt y my,shows_.spells⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,fun b lt => ?_,fun b i s hs loc => ?_,?_⟩
  rotate_right 3
  · obtain ⟨f,hb,_⟩ := files_.mp (Array.getElem?_eq_getElem lt)
    obtain ⟨o,ho,_⟩ := h.object (place hb) (List.mem_of_getElem? hb)
    exact (List.getElem?_eq_some_iff.mp ho).1
  · obtain ⟨f,hb,hy⟩ := symbols_ hs
    obtain ⟨o,y,ho,hj,_,flags_⟩ := there hb hy
    exact ⟨y,by show symbol? os.val (x.object b,i) = _; simp [symbol?,ho,hj],by rw [flags_.binding]; simpa [WasmLink.Meaning.Symbol.isLocal] using loc⟩
  · intro b i s hs kind loc
    obtain ⟨f,hb,hy⟩ := symbols_ hs
    obtain ⟨o,y,ho,hj,sp,flags_⟩ := there hb hy
    have sp := sp kind
    obtain ⟨id,lt,name_⟩ := number hb hy kind loc
    refine ⟨y,by show symbol? os.val (x.object b,i) = _; simp [symbol?,ho,hj],sp,by rw [flags_.binding]; simpa [WasmLink.Meaning.Symbol.isLocal] using loc,fun c ch => ?_,fun ch sup => ?_⟩
    · rw [← name_] at sp ch
      obtain ⟨p,f',hp,hq,found_⟩ := table.chosen id _ c.1 c.2 lt sp ch
      rw [found_,sole hq (place hp)]
    · rw [← name_] at sp ch sup
      exact table.nobody id _ lt sp ch sup
  · intro a b la lb e
    have size : l.files.size = parsed.length := by rw [← Array.length_toList,found.files,List.length_map]
    have ha := place (List.getElem?_eq_getElem (size ▸ la))
    have hb := place (List.getElem?_eq_getElem (size ▸ lb))
    rw [e,hb] at ha
    exact ((List.Nodup.getElem_inj_iff found.once).mp (Option.some.inj ha)).symm
  · intro b i o s ho hs kind
    obtain ⟨f,hb,rfl⟩ := files_.mp ho
    exact stands hb hs (.inl kind)
  · intro b i s hs un
    obtain ⟨f,hb,hy⟩ := symbols_ hs
    rw [stands hb hy (.inr un)]
    simp [WasmLink.ObjectFile.held,un]
  · intro b i s hs loc
    obtain ⟨f,hb,hy⟩ := symbols_ hs
    obtain ⟨z,_,e⟩ := to_ hb hy
    rw [e,ite_eq_left (by simpa [WasmLink.Meaning.Symbol.isLocal] using loc)]
  · intro b i s c hs kind loc ch
    obtain ⟨f,hb,hy⟩ := symbols_ hs
    obtain ⟨z,sp,e⟩ := to_ hb hy
    obtain ⟨id,lt,name_⟩ := number hb hy kind loc
    rw [← name_] at sp ch
    obtain ⟨p,f',hp,hq,found_⟩ := table.chosen id z c.1 c.2 lt (sp kind) ch
    rw [e,ite_eq_right (by simpa [WasmLink.Meaning.Symbol.isLocal] using loc),found_,sole hq (place hp)]; rfl
  · intro b i s hs kind loc ch sup
    obtain ⟨f,hb,hy⟩ := symbols_ hs
    obtain ⟨z,sp,e⟩ := to_ hb hy
    obtain ⟨id,lt,name_⟩ := number hb hy kind loc
    rw [← name_] at sp ch sup
    rw [e,ite_eq_right (by simpa [WasmLink.Meaning.Symbol.isLocal] using loc),table.nobody id z lt (sp kind) ch sup]; rfl

/-- A definition is in one group at most, since each part of a file is. -/
theorem one_group {file : WasmLink.ObjectFile} {o : Object} (stands : WasmChosen.Stands file o) {i : Nat} {s : WasmLink.Symbol} (hs : file.symbols[i]? = some s)
    (seen : isGlobal s = true) (def_ : WasmReplay.isDefinition s = true) {y z : String} (hy : y ∈ WasmReplay.groupsOf file s) (hz : z ∈ WasmReplay.groupsOf file s) : y = z := by
  obtain ⟨x,hx,_⟩ := stands.symbol i s hs
  obtain ⟨c,mc,sc,p,hp,inc⟩ := (stands.member i s x hs hx seen def_ y).mp hy
  obtain ⟨d,md,sd,q,hq,ind⟩ := (stands.member i s x hs hx seen def_ z).mp hz
  rw [hp] at hq; cases hq
  have : c = d := by
    by_contra ne
    rcases List.pairwise_iff_getElem.mp stands.tidy.once with all
    obtain ⟨a,la,ea⟩ := List.getElem_of_mem mc
    obtain ⟨b,lb,eb⟩ := List.getElem_of_mem md
    rcases Nat.lt_trichotomy a b with lt | e | lt
    · exact all a b la lb lt p (ea ▸ inc) (eb ▸ ind)
    · subst e; exact ne (ea.symm.trans eb)
    · exact all b a lb la lt p (eb ▸ ind) (ea ▸ inc)
  subst this
  exact sc.name sd

/-- **A name that a file of the link defines has a definition,** also if a COMDAT group drops this copy. -/
theorem every_right {g : Setting} {l : Link} {parsed listed : List Nat} {first} (good : g.Good) (found : g.Found l parsed listed first) (alone : ∀ z : String, l.supplied[z]? = none)
    (single : ∀ f < g.w.objects, ∀ (i : Nat) s, (g.file f).symbols[i]? = some s → isGlobal s = true → WasmReplay.isDefinition s = true →
      ∀ y ∈ WasmReplay.groupsOf (g.file f) s, ∀ z ∈ WasmReplay.groupsOf (g.file f) s, y = z)
    {f i : Nat} {s} (hs : l.symbol? (f,i) = some s) (kind : s.kind ≠ .section_) (loc : WasmLink.Meaning.Symbol.isLocal s = false) (def_ : s.definition ≠ .undefined) :
    l.chosen[s.name]? ≠ none := by
  intro none_
  obtain ⟨o,ho,hi⟩ := Option.bind_eq_some_iff.mp hs
  rw [← Array.getElem?_toList,found.files,List.getElem?_map] at ho
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp ho
  have lt := found.within e (List.mem_of_getElem? he)
  have seen : isGlobal s = true := by simp [isGlobal,kind,loc]
  have def_ : WasmReplay.isDefinition s = true := by simpa [WasmReplay.isDefinition] using def_
  have m : s ∈ seenOf (g.file e) := List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi),seen⟩
  obtain ⟨x,mx,shows_⟩ := WasmChosen.forall₂_right (good.rows e lt) m
  -- No file offers a definition of the name.
  have no : ∀ {b e j t}, ¬g.Offered parsed l.groups x.id e j t b := by
    intro b e j t offer
    have := found.lacks x.id e j t b (by rw [shows_.spells]; exact none_) offer
    rw [alone] at this; cases this
  by_cases all_ : ∀ z ∈ WasmReplay.groupsOf (g.file e) s, l.groups[z]? = some f
  · exact no ⟨he,hi,seen,def_,shows_.spells.symm,all_⟩
  -- An earlier file has a group of it, and so a copy.
  simp only [not_forall] at all_
  obtain ⟨z,mz,other⟩ := all_
  have has : (g.file e).comdats.any (·.name == z) = true := by
    unfold WasmReplay.groupsOf at mz
    split at mz
    · obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mz
      exact List.any_eq_true.mpr ⟨c,(List.mem_filter.mp mc).1,by simp⟩
    · cases mz
  have who := found.groups z
  obtain ⟨b,hb⟩ : ∃ b, l.groups[z]? = some b := by
    cases c : l.groups[z]? with
    | some b => exact ⟨b,rfl⟩
    | none =>
      rw [c] at who
      have := List.findIdx?_eq_none_iff.mp who.symm e (List.mem_of_getElem? he)
      rw [has] at this; cases this
  rw [hb] at who
  obtain ⟨lb,hd,_⟩ := List.findIdx?_eq_some_iff_getElem.mp who.symm
  have hb' : parsed[b]? = some parsed[b] := List.getElem?_eq_getElem lb
  generalize parsed[b] = d at hb' hd
  have ne : e ≠ d := by
    rintro rfl
    exact other (hb.trans (congrArg some ((List.Nodup.getElem?_inj lb found.once).mp (hb'.trans he.symm))))
  have ld := found.within d (List.mem_of_getElem? hb')
  obtain ⟨c,mc,ec⟩ := List.any_eq_true.mp hd
  obtain ⟨t,mt,tn,tz,_⟩ := (good.agree e d lt ld ne).held s m z mz ⟨c,mc,by simpa using ec⟩
  obtain ⟨mt',seent⟩ := List.mem_filter.mp mt
  obtain ⟨j,hj⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp mt')
  have deft : WasmReplay.isDefinition t = true := by
    unfold WasmReplay.isDefinition
    cases h : t.definition <;> simp
    unfold WasmReplay.groupsOf at tz
    rw [h] at tz
    simp [WasmLink.Meaning.Definition.part?] at tz
  exact no ⟨hb',hj,seent,deft,by rw [shows_.spells,tn],fun y my => by rw [single d ld j t hj seent deft y my z tz]; exact hb⟩

#print axioms laid_right
#print axioms table_right
#print axioms selected_right
#print axioms every_right
end WasmSelected
