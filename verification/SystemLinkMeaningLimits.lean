import StaticNoDynamic

/-! A file can export a limit of the image such as `_end` although the command does not ask for that, and a file that the program loads later can use it. `Case.requests` accepts such a
row by its name alone. `Case.bounded` asks for the right address of each, and `Tells` is `Means` with it. If the command exports the name, `Case.exports` and `Case.edges` settle its address. -/
namespace SystemLink.Meaning
open Relr Std

namespace Case
variable (c : Case)

/-- The address is right for this name of the linker, by the same test as in `edges`. -/
def edgeAt (name : String) (a : Nat) : Bool := edges {c with places := {c.places with edge := .ofList [(name,a)]}}

/-- `__start_x` and `__stop_x` enclose the sections `x`. The entries of a merged section can take less room than the input. -/
def rangeAt (name : String) (a : Nat) : Bool :=
  let parts := fun (s : String) => c.parts fun d => outputName d.name == s
  match name.dropPrefix? "__start_", name.dropPrefix? "__stop_" with
  | some s, _ => (parts s.toString).any fun l => l.head?.all fun (i,base) => alignUp a (c.data i).align == base
  | _, some s => (parts s.toString).any fun l => l.any (fun (i,_) => mergeable (c.data i)) || l.getLast?.all fun (i,base) => base+(c.data i).size == a
  | _, _ => true

/-- A row of the dynamic symbol table that `incidental` accepts by its name leads to the right address. The loader moves it with the image. -/
def limited (row : Nat) (s : View.Symbol) : Bool :=
  let name := ofLetters s.name
  let moves := c.view.kind == 2 || (c.view.tags.lookup 6 >>= fun t => c.number (t+24*row+6) 2) != some 0xfff1
  let kind := ((c.view.attributes c.bytes row).map (·.1 % 16)).getD 0
  if limits.contains name then moves && c.edgeAt name s.value else
    !((name.startsWith "__start_" || name.startsWith "__stop_") && kind == 0) || moves && c.rangeAt name s.value

/-- **Other files find the limits of the image at the right addresses**, also those that the command does not export. `exports` has the others. -/
def bounded : Bool := !c.loaded ||
  let mine := (exported c.options c.link).foldl (fun s k => (c.places.row[k]?).elim s s.insert) (∅ : HashSet Nat)
  (List.range (c.places.count-1)).all fun i => (c.view.symbol c.bytes (i+1)).all fun s =>
    !s.defined || mine.contains (i+1) || c.alias (i+1) s || c.limited (i+1) s

/-- A file without a loader exports nothing. -/
theorem bounded_unloaded {c : Case} (h : c.loaded = false) : c.bounded = true := by simp [bounded,h]

/-- Without a dynamic section, no row can be found. -/
theorem bounded_untagged {c : Case} (h : c.view.tags = []) : c.bounded = true := by
  have none_ : ∀ i, c.view.symbol c.bytes i = none := fun i => by simp [View.symbol,h]
  simp [bounded,none_]

/-- An address that `edges` accepts for a name is right for a row with that name. -/
theorem edges_at {c : Case} (h : c.edges = true) {name : String} {a : Nat} (at_ : c.places.edge[name]? = some a) (which : name ∈ limits) : c.edgeAt name a = true := by
  have here := List.all_eq_true.mp h (name,a) (HashMap.mem_toList_iff_getElem?_eq_some.mpr at_)
  unfold edgeAt edges
  rw [List.all_eq_true]
  rintro ⟨n,b⟩ mem
  have : (n,b) = (name,a) := by
    have := HashMap.mem_toList_iff_getElem?_eq_some.mp mem
    by_cases e : name = n
    · subst e; rw [HashMap.getElem?_ofList_of_mem (k := name) (v := a) (by simp) (by simp) (by simp)] at this; cases this; rfl
    · rw [HashMap.getElem?_ofList_of_contains_eq_false (by simpa using Ne.symm e)] at this; cases this
  cases this
  simp only [limits,List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact here

end Case

/-- **`Means`, and the file exports the limits of the image with the right addresses.** Both are about the same places. -/
def Tells (p : Selection) (b : ByteArray) : Prop := ∃ (extra : List Section) (w : Places) (f : File),
  p.allows extra = true ∧ File.open b w.startup = .ok f ∧ (∀ c ∈ Case.conditions ⟨p.grown extra,w,f⟩, c.2 = true) ∧ Case.bounded ⟨p.grown extra,w,f⟩ = true

theorem Tells.means {p : Selection} {b : ByteArray} : Tells p b → Means p b := fun ⟨extra,w,f,allowed,opened,all,_⟩ => ⟨extra,w,f,allowed,opened,all⟩

/-- A file whose startup code applies the relocations has no dynamic section, so it exports nothing. -/
theorem Case.bounded_started {p : Selection} {w : Places} {b : ByteArray} {f : File} (opened : File.open b w.startup = .ok f) (started : w.startup.isSome = true) :
    Case.bounded ⟨p,w,f⟩ = true := by
  obtain ⟨⟨first,stop⟩,is⟩ := Option.isSome_iff_exists.mp started
  rw [is] at opened
  exact Case.bounded_untagged (StaticNoDynamic.startup opened).2.1

/-- For such a file, `Means` says it all. -/
theorem Means.tells {p : Selection} {b : ByteArray} {extra : List Section} {w : Places} {f : File} (allowed : p.allows extra = true) (opened : File.open b w.startup = .ok f)
    (all : ∀ c ∈ Case.conditions ⟨p.grown extra,w,f⟩, c.2 = true) (started : w.startup.isSome = true) : Tells p b :=
  ⟨extra,w,f,allowed,opened,all,Case.bounded_started opened started⟩

/-- `failures`, and the names that the file exports. -/
def faults (p : Selection) (w : Places) (b : ByteArray) (extra : List Section := []) : Result (List String) := do
  let bad ← failures p w b extra
  let f ← File.open b w.startup
  return if Case.bounded ⟨p.grown extra,w,f⟩ then bad else bad ++ ["exported limits"]

theorem tells_of_faults {p : Selection} {w : Places} {b : ByteArray} {extra : List Section} (ok : faults p w b extra = .ok []) : Tells p b := by
  unfold faults at ok
  obtain ⟨bad,found,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨f,opened,ok⟩ := CoreLink.bind_ok.mp ok
  simp only [pure,Except.pure,Except.ok.injEq] at ok
  split at ok
  case isFalse => simp at ok
  rename_i right
  subst ok
  unfold failures at found
  obtain ⟨g,again,found⟩ := CoreLink.bind_ok.mp found
  cases opened.symm.trans again
  obtain ⟨_,allowed,found⟩ := CoreLink.bind_ok.mp found
  simp only [pure,Except.pure,Except.ok.injEq,List.map_eq_nil_iff,List.filter_eq_nil_iff] at found
  refine ⟨extra,w,f,?_,opened,fun c mem => by simpa using found c mem,right⟩
  unfold require at allowed
  split at allowed
  · assumption
  · cases allowed

/-- A file without failures only needs right limits besides. -/
theorem no_faults {p : Selection} {w : Places} {b : ByteArray} {extra : List Section} {f : File} (ok : failures p w b extra = .ok []) (opened : File.open b w.startup = .ok f)
    (right : Case.bounded ⟨p.grown extra,w,f⟩ = true) : faults p w b extra = .ok [] := by
  simp [faults,ok,opened,right,bind,Except.bind,pure,Except.pure]

/-- For a file whose startup code applies the relocations, `failures` says it all. -/
theorem tells_of_failures {p : Selection} {w : Places} {b : ByteArray} {extra : List Section} (ok : failures p w b extra = .ok []) (started : w.startup.isSome = true) : Tells p b := by
  have found := ok
  unfold failures at found
  obtain ⟨f,opened,-⟩ := CoreLink.bind_ok.mp found
  exact tells_of_faults (no_faults ok opened (Case.bounded_started opened started))

#print axioms Case.edges_at
#print axioms tells_of_faults
end SystemLink.Meaning
