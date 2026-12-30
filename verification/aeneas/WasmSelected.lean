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

theorem table_right {g : Setting} {l : Link} {parsed listed others : List Nat} {first} {os : Slice Object} {order : List Nat} {syms calls tab}
    (good : g.Good) (found : g.Found l parsed listed first) (h : WasmChosen.Arranged g l parsed listed others os order syms calls tab)
    (small : order.length ≤ Std.Usize.max) {look look' : Str → Option Row} {notes : List (Std.Usize × Std.Usize)}
    (keep : WasmWinner.Each (WasmWinner.KeepsFirst os) look notes look')
    (noted : ∀ r, r ∈ notes ↔ ∃ f, order[r.1.val]? = some f ∧ ∃ id, (id,f) ∈ first ∧
      (WasmFirsts.firstOf (WasmReorder.symsOf syms f) id).map (·.index.val) = some r.2.val)
    (typed : ∀ (c d : Std.Usize × Std.Usize) s a, symbol? os.val (WasmWinner.row c) = some s → symbol? os.val (WasmWinner.row d) = some a → s.«name» = a.«name» →
      WasmWinner.Counts os c → WasmWinner.Counts os d → a.kind = s.kind ∧ WasmWinner.Typed os s c d)
    (start : ∀ id z, id < g.names → Spelled z (g.spell id) → look z = tab id) : Table g l parsed order look' where
  chosen id z _ _ lt sp ch := WasmChosen.chosen_right good found h small keep noted typed lt sp (start id z lt sp) ch
  nobody id z lt sp none_ sup := WasmChosen.nobody_right good found h keep lt (start id z lt sp) none_ sup

/-- **What `Selected.Fits` asks about files holds of what Bald selected.** `held` is for the reader of objects: each symbol stands for what it
does in the file. Without `--wrap`, a name means itself (`Options.means`). Left for the linker's own definitions are names that no file defines (`rest`), of which this says that Bald has none yet. -/
theorem selected_right {g : Setting} {l : Link} {parsed listed others : List Nat} {first} {os : Slice Object} {order : List Nat} {syms calls tab}
    (good : g.Good) (found : g.Found l parsed listed first) (h : WasmChosen.Arranged g l parsed listed others os order syms calls tab)
    {look : Str → Option Row} (table : Table g l parsed order look)
    (held : ∀ (p f i : Nat) o s sy, order[p]? = some f → f ∈ parsed → os.val[p]? = some o → o.symbols.val[i]? = some s → (g.file f).symbols[i]? = some sy →
      sy.kind ≠ .section_ ∨ sy.definition = .undefined → heldOf o s = (g.file f).held sy) :
    let x := selected os.val look order parsed
    (∀ a b, a < l.files.size → b < l.files.size → x.object a = x.object b → a = b) ∧
    (∀ f i o s, l.files[f]? = some o → o.symbols[i]? = some s → s.kind ≠ .section_ → x.symbol (x.object f,i) = o.held s) ∧
    (∀ f i s, l.symbol? (f,i) = some s → s.definition = .undefined → x.symbol (x.object f,i) = some (.missing s.kind)) ∧
    (∀ f i s, l.symbol? (f,i) = some s → WasmLink.Meaning.Symbol.isLocal s = true → x.to f i = (x.object f,i)) ∧
    (∀ f i s c, l.symbol? (f,i) = some s → s.kind ≠ .section_ → WasmLink.Meaning.Symbol.isLocal s = false → l.chosen[s.name]? = some c →
      x.to f i = (x.object c.1,c.2)) ∧
    (∀ f i s, l.symbol? (f,i) = some s → s.kind ≠ .section_ → WasmLink.Meaning.Symbol.isLocal s = false → l.chosen[s.name]? = none →
      l.supplied[s.name]? = none → x.to f i = (x.object f,i)) := by
  intro x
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
  refine ⟨?_,?_,?_,?_,?_,?_⟩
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

#print axioms table_right
#print axioms selected_right
end WasmSelected
