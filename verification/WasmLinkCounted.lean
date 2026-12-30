import WasmLinkWalked

/-! From lists of kept items to stage `Numbers`. A linker numbers the kept items of a kind by their places in a list. So exactly the items in
the list have a number, and no two have the same. See clanker-docs/wasm-link-claim.md. -/
namespace WasmLink.Meaning

/-- **Items have the numbers of their places in a list,** counted from `base`. Others have none. -/
structure Counted (list : List Row) (base : Nat) (number : Row → Option Nat) : Prop where
  here : ∀ (i : Nat) r, list[i]? = some r → number r = some (base+i)
  other : ∀ r, r ∉ list → number r = none

theorem Counted.mem {list : List Row} {base : Nat} {number : Row → Option Nat} (h : Counted list base number) {r : Row} {n : Nat} (hn : number r = some n) :
    ∃ i : Nat, list[i]? = some r ∧ n = base+i := by
  by_cases mem : r ∈ list
  · obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    have := (h.here i r at_).symm.trans hn
    exact ⟨i, at_, (Option.some.inj this).symm⟩
  · rw [h.other r mem] at hn; cases hn

theorem Counted.isSome {list : List Row} {base : Nat} {number : Row → Option Nat} (h : Counted list base number) (r : Row) : (number r).isSome = true ↔ r ∈ list := by
  constructor
  · intro some_
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨i, at_, _⟩ := h.mem hn
    exact List.mem_of_getElem? at_
  · intro mem
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    rw [h.here i r at_]; rfl

/-- Two items never have one number. -/
theorem Counted.apart {list : List Row} {base : Nat} {number : Row → Option Nat} (h : Counted list base number) {r q : Row} {n : Nat} (hr : number r = some n)
    (hq : number q = some n) : r = q := by
  obtain ⟨i, hi, e⟩ := h.mem hr
  obtain ⟨j, hj, e'⟩ := h.mem hq
  have : i = j := by omega
  subst this
  exact Option.some.inj (hi.symm.trans hj)

/-- **What the numbers of items owe,** given the marks of the walk. Globals and tags are in lists. A table has the number of the marked symbols that name it. -/
structure Assigned.Lists (a : Assigned) (w : Walked) (x : Selected) (live : List Nat) (globals tags : List Row) (globalBase tagBase : Nat) : Prop where
  func : ∀ r, (a.item .func r).isSome = true ↔ w.code r
  global : Counted globals globalBase (a.item .global)
  globals : ∀ r, r ∈ globals ↔ w.global r
  tag : Counted tags tagBase (a.item .tag)
  tags : ∀ r, r ∈ tags ↔ w.tag r
  table : ∀ r, (a.item .table r).isSome = true ↔ ∃ q, w.symbol q ∧ q.1 = r.1 ∧ x.symbol q = some (.item .table r.2)
  tables : ∀ r q n, a.item .table r = some n → a.item .table q = some n → r = q
  live : a.live = live

variable {a : Assigned} {w : Walked} {x : Selected} {l : Link} {live : List Nat} {globals tags : List Row} {globalBase tagBase : Nat}

/-- `Given.items` in the proof of stage `Numbers`. -/
theorem Assigned.Lists.items (h : a.Lists w x live globals tags globalBase tagBase) (kind : SymbolKind) (which : kind = .global ∨ kind = .table ∨ kind = .tag) :
    ∀ r q n, a.item kind r = some n → a.item kind q = some n → r = q := by
  intro r q n hr hq
  rcases which with rfl | rfl | rfl
  · exact h.global.apart hr hq
  · exact h.tables r q n hr hq
  · exact h.tag.apart hr hq

theorem Assigned.number_item {kind : SymbolKind} {f i : Nat} : (Assigned.number.item a x l kind f i).isSome = true ↔
    ∃ o n, l.files[f]? = some o ∧ o.own kind i = some n ∧ (a.item kind (x.object f, n)).isSome = true := by
  unfold Assigned.number.item
  cases l.files[f]? with
  | none => simp
  | some o => cases h : o.own kind i <;> simp [h]

/-- **Exactly the items that stay have a number.** This is `Given.kept` for them. -/
theorem Assigned.Lists.kept (h : a.Lists w x live globals tags globalBase tagBase) (made : String → Prop) (t : Thing)
    (item : match t with | .func .. | .global .. | .table .. | .tag .. => True | _ => False) :
    (((w.marks x l live).kept l made).things t ↔ (a.number x l t).isSome = true) := by
  cases t with
  | func f i => simp [Marks.kept, Marks.has, Walked.marks, Assigned.number, number_item, h.func]
  | global f i => simp [Marks.kept, Marks.has, Walked.marks, Assigned.number, number_item, h.global.isSome, h.globals]
  | tag f i => simp [Marks.kept, Marks.has, Walked.marks, Assigned.number, number_item, h.tag.isSome, h.tags]
  | table f i => simp [Marks.kept, Marks.has, Walked.marks, Assigned.number, number_item, h.table]
  | _ => cases item

/-- **Where a linker puts the functions of files.** `keys` are all of them. The first `signatures` follow `first` functions of the linker's own, and
the others come after `middle` more. The number counts `imported` imports too. -/
def FunctionsAt (keys : List Row) (imported first middle signatures : Nat) (number : Row → Option Nat) : Prop :=
  ∀ r n, number r = some n → ∃ q : Nat, keys[q]? = some r ∧ n = imported+(if q < signatures then first+q else first+middle+q)

#print axioms Assigned.Lists.items
#print axioms Assigned.Lists.kept
end WasmLink.Meaning
