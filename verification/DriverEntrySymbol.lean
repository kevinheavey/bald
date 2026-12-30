import DriverStages
import DriverEntrySymbolField
import SelectionStage
import ImageStageJoin

/-! Fixed-address static entry resolution. The binding stage supplies a
regular strong owner and Fits. No search among competing definitions or
construction of a layout takes place here. -/
namespace DriverEntrySymbol
open Std SystemLink SystemLink.Meaning SystemLink.Stages LinkRoutes

/-- An actual STB_GLOBAL definition, indexed by object and symbol row.
Undefined references, local symbols and weak definitions do not count. -/
def Strong (p : Selection) (g j : Nat) : Prop :=
  g < p.link.source.files.size ∧
  let ys := p.link.source.files[g]!.symbols
  j < ys.size ∧ ys[j]!.name = "_start" ∧ ys[j]!.binding = 1 ∧ ys[j]!.location ≠ .undefined

/-- The input row and its surviving, ordinary code contribution. -/
structure Input (p : Selection) (g j n i : Nat) : Prop where
  static : p.options.static = true
  entry : p.options.entry.getD "_start" = "_start"
  strong : Strong p g j
  unique : ∀ f s, Strong p f s → f = g ∧ s = j
  ordinary : p.link.source.files[g]!.path ≠ "<common>"
  location : p.link.source.files[g]!.symbols[j]!.location = .inside n
  atom : i < p.atoms.size
  owns : (p.atoms[i]!.file,p.atoms[i]!.data.index) = (g,n)
  wholePart : whole (Slots.source p p.atoms[i]!) = true
  code : (Slots.source p p.atoms[i]!).code = true
  backed : (Slots.source p p.atoms[i]!).zero = false
  inside : p.link.source.files[g]!.symbols[j]!.value < (Slots.source p p.atoms[i]!).size

/-- The result owed by binding, independent of the specified input row. -/
structure Bound (p : Selection) (k : Key) : Prop where
  lookup : p.link.source.index["_start"]? = some k
  global : p.link.isGlobal k = true
  name : p.link.source.globals[k]!.name = "_start"
  owner : ∃ f s, p.link.source.globals[k]!.owner = .regular f s ∧ Strong p f s

/-- Look up Bald's home, checking the numbered file against the section
numbering used by the layout. Refuse missing, absolute and synthetic homes. -/
def resolve (p : Selection) (ch : Chosen) (places : Places) (g : Nat) : Option Nat := do
  guard p.options.static
  let .inside u n off ← ch.homes["_start"]? | none
  guard (u == Chosen.called p g)
  return (← places.base[(g,n)]?) + off

variable {p : Selection} {g j n i : Nat} {k : Key} {ch : Chosen}

theorem binding (a : Input p g j n i) (b : Bound p k) (fits : ch.Fits p) :
    let off := p.link.source.files[g]!.symbols[j]!.value
    p.link.place k = .inside g n off ∧
    ch.homes["_start"]? = some (.inside (Chosen.called p g) n off) ∧
    i ∈ placed p (ch.keeps p) := by
  obtain ⟨f,s,owner,defined⟩ := b.owner
  obtain ⟨rfl,rfl⟩ := a.unique f s defined
  have loc : p.link.place k = .inside f n p.link.source.files[f]!.symbols[s]!.value := by
    simp [Linkage.place,Linkage.definition,b.global,owner,a.location]
  have root : k ∈ Chosen.roots p := by simp [Chosen.roots,a.entry,b.lookup]
  have used : k ∈ ch.used p := List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ root),b.global⟩
  refine ⟨loc,?_,mem_placed.mpr ⟨a.atom,?_,a.wholePart⟩⟩
  · simpa [Chosen.home,Chosen.homeIn,Chosen.called,Linkage.name,b.global,b.name,loc,a.ordinary]
      using fits.home used
  rw [a.owns]
  have known : (Chosen.known p).contains (f,n) = true := by
    rw [Chosen.known,HashSet.ofArray_eq_ofList,HashSet.contains_ofList,List.contains_iff_mem,
      Array.mem_toList_iff,Array.mem_map]
    have hi := a.atom
    exact ⟨p.atoms[i],Array.getElem_mem _,by simpa only [getElem!_pos p.atoms i hi] using a.owns⟩
  have target : (f,n) ∈ Chosen.target p (Chosen.known p) k := by simp [Chosen.target,loc,known]
  have none_ : (ch.lost p).isEmpty = true := fits _
    (List.getElem_mem (l := ch.conditions p) (n := 5) (by simp [Chosen.conditions]))
  have empty := List.isEmpty_iff.mp none_
  unfold Chosen.lost at empty
  have keep := List.filter_eq_nil_iff.mp empty (f,n) (by
    simp only [List.mem_append,List.mem_flatMap]
    exact .inr ⟨k,.inl (.inl root),.inl target⟩)
  simpa [Chosen.keeps] using keep

variable {c : Case} {x : LayoutInput} {l : LayoutResult} {more : List (Nat × Nat)}

/-- A nonzero file-backed piece lies in a load. Its entry offset cannot
overflow an ELF64 address, even with padding before the piece. -/
private theorem bounded {kept} (laid : Laid c kept x l more) {s : Piece} {off : Nat}
    (mem : s ∈ l.pieces) (backed : s.zero = false) (lt : off < s.size) :
    l.address s + off < 2^64 := by
  obtain ⟨r,p,room,place,addr,space,_,zero⟩ := laid.within mem (by omega)
  have nz : r.zero = false := by
    cases h : r.zero with
    | false => rfl
    | true => exact (Bool.false_ne_true (backed.symm.trans (zero h))).elim
  have both : (r,p) ∈ l.image.all l.rooms := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨s.room,?_⟩
    rw [LayoutImage.all,List.getElem?_zip_eq_some]
    exact ⟨by simpa using room,by simpa using place⟩
  have solid : (r,p) ∈ l.image.solid l.rooms :=
    List.mem_filter.mpr ⟨both,by simp [LayoutRoom.ghost,nz]; omega⟩
  obtain ⟨_,_,reach,_,_,_,_,_,_,_,_,_,_,_,paged,_⟩ := LayoutImage.Good.part laid.image
  have access := List.all_eq_true.mp reach _ solid
  simp only [Bool.and_eq_true,List.any_eq_true,LayoutImage.holds,decide_eq_true_eq] at access
  obtain ⟨⟨seg,flags,align⟩,load,_,_,top⟩ := access.1
  have page := List.all_eq_true.mp (Bool.and_eq_true_iff.mp paged).1 _ load
  simp only [Bool.and_eq_true,decide_eq_true_eq] at page
  dsimp only at top
  omega

/-- Resolve before consulting the header. All matching pairs produce
the same address because Laid ties them to the same base lookup. -/
theorem resolved (a : Input c.program g j n i) (b : Bound c.program k)
    (fits : ch.Fits c.program) (laid : Laid c (ch.keeps c.program) x l more) :
    ∃ addr, resolve c.program ch c.places g = some addr ∧ addr < 2^64 ∧
      ∀ z ∈ l.pairs c.program (ch.keeps c.program), z.1 = i →
        addr = l.address z.2 + c.link.source.files[g]!.symbols[j]!.value := by
  obtain ⟨_,home,is⟩ := binding a b fits
  obtain ⟨m,at_⟩ := List.mem_iff_getElem?.mp is
  obtain ⟨s,piece,_⟩ := laid.piece at_
  have mem : (i,s) ∈ l.pairs c.program (ch.keeps c.program) := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨m,?_⟩
    rw [LayoutResult.pairs,List.getElem?_zip_eq_some]
    exact ⟨at_,piece⟩
  obtain ⟨part,_,ms,base⟩ := laid.pair mem
  dsimp only at part base
  rw [a.owns] at base
  refine ⟨l.address s + c.link.source.files[g]!.symbols[j]!.value,?_,?_,?_⟩
  · simp [resolve,a.static,guard,home,base,Case.link]
  · exact bounded laid ms ((congrArg LayoutPart.zero part).trans a.backed)
      (by change _ < s.toLayoutPart.size; rw [part]; exact a.inside)
  · intro z mz eq
    have other := (laid.pair mz).2.2.2
    rw [eq,a.owns,base] at other
    rw [Option.some.inj other]

/-- The header writer owes only its eight stores, conditional on the
resolver succeeding. The conclusion records the actual field and start
in addition to the layout condition, which alone allows a missing name. -/
theorem entry_point (a : Input c.program g j n i) (b : Bound c.program k)
    (fits : ch.Fits c.program) (laid : Laid c (ch.keeps c.program) x l more)
    {old : ByteArray} {ws : Stores}
    (header : ∀ addr, resolve c.program ch c.places g = some addr → WritesEntry ws addr)
    (ok : File.open (write old ws) c.places.startup = .ok c.file) :
    (∃ addr, resolve c.program ch c.places g = some addr ∧
      Relr.Elf.number (write old ws) 24 8 = addr ∧ c.view.start = addr) ∧ c.enters = true := by
  obtain ⟨addr,found,fit,value⟩ := resolved a b fits laid
  obtain ⟨size,read⟩ := opened ok
  have same : (write old ws).size = old.size := by
    clear header ok read size
    induction ws generalizing old with
    | nil => rfl
    | cons w ws ih =>
      change (write (store old w) ws).size = _
      rw [ih]
      exact Array.size_setIfInBounds
  have room : 32 ≤ old.size := by omega
  have encoded := field (header addr found) room fit
  have start : c.view.start = addr := read.trans encoded
  obtain ⟨loc,_,is⟩ := binding a b fits
  refine ⟨⟨addr,found,encoded,start⟩,Stages.entry_point laid ?_ loc is a.owns
    (fun z m eq => start.trans (value z m eq))⟩
  exact a.entry.symm ▸ b.lookup

open LinkReference.Equivalence (Between driven)

/-- Specialize to the actual last header call of the driver pipeline.
The previous writers, including notes and tables, have no entry premise. -/
theorem driver {t : Between} {calls : Calls t.types} {prog : Program t.types}
    {slots : t.Slots} {last : t.Sections × t.Addresses} {out : ByteArray}
    (a : Input c.program g j n i) (b : Bound c.program k)
    (fits : ch.Fits c.program) (laid : Laid c (ch.keeps c.program) x l more)
    (header : ∀ ws, calls.headers prog.settings prog.files prog.binding last.1 last.2 = some ws →
      ∀ addr, resolve c.program ch c.places g = some addr → WritesEntry ws addr)
    (wrote : (driven calls).write prog slots last = some out)
    (ok : File.open out c.places.startup = .ok c.file) :
    (∃ addr, resolve c.program ch c.places g = some addr ∧
      Relr.Elf.number out 24 8 = addr ∧ c.view.start = addr) ∧ c.enters = true := by
  simp only [driven,Stage.headers,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at wrote
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ws,call,rfl⟩ := wrote
  exact entry_point a b fits laid (header ws call) ok

#print axioms driver
#print axioms binding
#print axioms resolved
#print axioms entry_point
end DriverEntrySymbol
