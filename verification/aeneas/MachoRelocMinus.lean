import MachoRelocRuns
import MachoRelocApply
import MachoRelocEnds
import MachoAtomStarts

/-! Differences, from Bald's tables to the claim's context. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
namespace MachoRelocMinus
open MachoTargets (Object Sect Entry type shared external number)
open MachoRelocApart MachoRelocWorld MachoRelocRuns MachoRelocLookups
set_option linter.unusedSimpArgs false

variable {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {f j : Nat} {i : Std.U32} {x : Object} {y : Entry} {id : bald_macho_names.NameId}
  {file : MachoLink.ObjectFile} {s : MachoLink.Symbol}

/-- **The first end of a difference**, `ut`, which is in this image or a number. -/
theorem minuend_is {arm : Bool} (same : Same C w o f j y id file s) (placed : Placed x i.val y file s) (strings : Strings C w o f x) (cut : Cut x)
    (settled : Settled C o x) (row : MachoKnown.Row (targets C) o x i y) {together : Nat → Nat → Prop} (atoms_ : Joins C o together)
    {q : bald_macho_ids.InputSectionId} {source : Sect} (sect_ : x.sections.val[q.val]? = some source) {one two : MachoTargets.Info} (low_ : 0 ≤ one.r_address.val)
    (ext : external two) (is : number two = i.val) {behind : Nat} (small_ : behind < 2^62) (far : ∀ d, Distance x source one d →
      d ≠ 0 ∧ together (spot source one-d) (spot source one) ∧ behind = d ∨ ¬(d ≠ 0 ∧ together (spot source one-d) (spot source one)) ∧ behind = 0)
    {c : MachoLink.Meaning.Choice} {d : MachoLink.Reloc.Resolved} (known : (here w f c behind).symbol j = some d) (ordinary : d.descriptor = false)
    {ut : Std.U64} (home : d.home = .image ut.val ∨ d.home = .constant ut.val) {n : Option bald_macho_ids.SymbolId} {found : Found} :
    MachoRelocDifference.Minuend Names ⟨C,o,two,⟨n,found⟩⟩ (MachoRelocAsks.Link arm) ⟨C,o,q⟩ one two (here w f c behind) j ut := by
  obtain ⟨b,extern,hb⟩ := MachoTargets.extern_is two
  have : b = true := hb.mpr ext
  subst this
  have zero (home' : d.home = .constant ut.val) : ¬Stringy x i.val y := fun stringy => by
    obtain ⟨_,_,_,_,_,_,_,_,_,image⟩ := text_is same placed strings cut stringy known
    rw [image] at home'; cases home'
  have sections_ : type y = 7 → ∃ k p, x.sym_sect.val[i.val]? = some k ∧ x.sections.val[k.val]? = some p := fun seven => by
    obtain ⟨k,p,own,⟨x',ob,at_p⟩,_⟩ := row.inside seven
    cases Option.some.inj (row.object.symm.trans ob)
    exact ⟨k,p,own,at_p⟩
  constructor
  case plain =>
    change bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.section _ = _
    simp [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.section,extern,core.bool.Bool.then]
  case known =>
    refine ⟨d,known,ordinary,home.imp (fun h => h) fun h => ⟨h,fun a => ?_⟩⟩
    have none_ := plain_is same placed strings sections_ (zero h) behind a
    simp only [here,MachoLink.Meaning.Link.context,none_]
    rfl
  case start =>
    simp only [here,MachoLink.Meaning.Link.context]
    rw [show w.l.pieces.apart w.l.job.resolved f j behind 0 = none from MachoLink.Pieces.apart_start ..]
    rfl
  case apart =>
    intro a _
    change ∃ u, RelocContext.symbol_minus C o q one two a = ok u ∧ _
    by_cases stringy : Stringy x i.val y
    · obtain ⟨k,p,b,sc,atoms,first,S,own,text,image⟩ := text_is same placed strings cut stringy known
      have at_ : (ut.val : Int) = S := by
        rcases home with h | h <;> rw [image] at h <;> cases h; rfl
      rw [at_]
      exact minus_offset text row stringy.1 own cut settled atoms_ sect_ low_ is small_ far c a
    · obtain ⟨u,run,_,_,which⟩ := minus_is row cut settled atoms_ sect_ low_ is a
      have out : u = none := by
        cases u with
        | none => rfl
        | some v =>
          obtain ⟨counts,k,p,_,own,at_p,kind,_⟩ := (which v).mp rfl
          exact absurd ⟨counts,k,p,own,at_p,kind⟩ stringy
      subst out
      refine ⟨none,run,by simp,?_⟩
      rw [offset_is,plain_is same placed strings sections_ stringy behind a.val]
      rfl

/-! ### How far the field is from the symbol that is taken away -/

/-- What reading and cutting owe about a difference in piece `source`: the claim has it as fixup `q` of its piece `p`. -/
structure Source (x : Object) (source : Sect) (one : MachoTargets.Info) (file : MachoLink.ObjectFile) (p : MachoLink.Piece) (q : MachoLink.Fixup)
    (sc : MachoLink.Section) : Prop where
  section_ : p.section_ = source.input_section.val
  divided : ∃ (rows : _root_.Array Nat) (atoms : _root_.Array MachoLink.Atom) (n : Nat) (a : MachoLink.Atom),
    MachoLink.Read.divide file p.section_ sc rows = .ok atoms ∧ atoms[n]? = some a ∧
    p.address = sc.address+a.start ∧ p.size = a.size ∧ ∀ i : Nat, i ∈ rows ↔ ∃ m, file.symbols[i]? = some m ∧ m.location = .inside p.section_
  /-- Sections of records have no differences, save `__eh_frame`, which the claim checks by what the unwinder finds. -/
  records : MachoLink.Read.recordCuts sc = .ok none
  place : spot source one = p.address+q.offset
  inside : q.offset < p.size
  atoms : file.atoms = true ↔ ¬x.flags.val/2^13 % 2 = 0
  low : sc.address ≤ source.addr.val ∧ source.addr.val ≤ spot source one
  /-- Bald cuts only where the claim does. -/
  start : source.addr.val = sc.address ∨ file.atoms = true ∧ ∃ (i : Nat) (m : MachoLink.Symbol), file.symbols[i]? = some m ∧ m.location = .inside p.section_ ∧
    MachoLink.Read.Symbol.divides m = true ∧ m.value = source.addr.val
  values : ∀ (i : Nat) (m : MachoLink.Symbol), file.symbols[i]? = some m → m.location = .inside p.section_ → sc.address ≤ m.value
  symbols : ∀ z, sc.address < z → z < sc.address+sc.size → ((∃ y ∈ x.symbols.val, MachoAtomStarts.Starts y ∧ y.n_value.val = z) ↔
    ∃ (i : Nat) (m : MachoLink.Symbol), file.symbols[i]? = some m ∧ m.location = .inside p.section_ ∧ MachoLink.Read.Symbol.divides m = true ∧ m.value = z)
  minus : match q.kind.minus with
    | some (.symbol m) => ∃ (y0 : Entry) (ms : MachoLink.Symbol), external one ∧ x.symbols.val[number one]? = some y0 ∧ file.symbols[m]? = some ms ∧ ms.value = y0.n_value.val ∧
      (ms.location = .inside p.section_ ↔ type y0 = 7 ∧ ∃ (k : bald_macho_ids.InputSectionId) (p0 : Sect), x.sym_sect.val[number one]? = some k ∧
        x.sections.val[k.val]? = some p0 ∧ p0.input_section = source.input_section)
    | _ => ¬external one

/-- What `same_atom` says for this object. -/
def Together (x : Object) (start place : Nat) : Prop := x.flags.val/2^13 % 2 = 0 ∨ ∀ y ∈ x.symbols.val, MachoAtomStarts.Starts y → ¬(start < y.n_value.val ∧ y.n_value.val ≤ place)

theorem joins_is (object : C.objects.val[o.val]? = some x) (objects : C.sections.objects = C.objects) (tables : C.sections.starts.val.length = C.sections.objects.val.length) :
    Joins C o (Together x) := fun start place => MachoAtomStarts.atom_is (by rw [objects]; exact object) tables start place

/-- **Both count from the field in the same cases.** -/
theorem far_is {source : Sect} {one : MachoTargets.Info} {p : MachoLink.Piece} {q : MachoLink.Fixup} {sc : MachoLink.Section} (from_ : Source x source one file p q sc) (d : Nat)
    (distance : Distance x source one d) :
    d ≠ 0 ∧ Together x (spot source one-d) (spot source one) ∧ p.behind file q = d ∨ ¬(d ≠ 0 ∧ Together x (spot source one-d) (spot source one)) ∧ p.behind file q = 0 := by
  obtain ⟨rows,atoms,n,a,divided,at_,address,size,rows_are⟩ := from_.divided
  have place := from_.place
  have inside := from_.inside
  have low := from_.low
  have minus := from_.minus
  have some_ : 0 < sc.size := by
    by_contra h
    have empty : sc.size = 0 := by omega
    have tiles := MachoLink.Read.divide_tiles divided
    rw [empty] at tiles
    have := MachoLink.Read.tiles_in tiles (List.mem_of_getElem? (show (atoms.toList.map fun a => (a.start,a.size))[n]? = some (a.start,a.size) by simp [at_]))
    simp only at this; omega
  have tile : a.start+a.size ≤ sc.size := by
    have := MachoLink.Read.tiles_in (MachoLink.Read.divide_tiles divided) (List.mem_of_getElem? (show (atoms.toList.map fun a => (a.start,a.size))[n]? = some (a.start,a.size) by simp [at_]))
    simpa using this
  obtain ⟨first,none_⟩ := MachoLink.Read.atom_starts divided from_.records some_ at_
  -- No symbol that divides the section is between the start of the claim's piece and the field.
  have between (atoms_ : file.atoms = true) {i : Nat} {m : MachoLink.Symbol} (has : file.symbols[i]? = some m) (here : m.location = .inside p.section_)
      (divides : MachoLink.Read.Symbol.divides m = true) : ¬(p.address < m.value ∧ m.value ≤ spot source one) := by
    have get : file.symbols[i]! = m := by simp [getElem!_def,has]
    have := none_ atoms_ i ((rows_are i).mpr ⟨m,has,here⟩) (by rw [get]; exact divides)
    rw [get] at this
    omega
  -- What `together` says about a place in the claim's piece.
  have apart_ {v : Nat} (low_ : sc.address ≤ v) (le : v ≤ spot source one) : Together x v (spot source one) ↔ p.address ≤ v := by
    constructor
    · intro same
      by_contra before
      rcases first with first | ⟨atoms_,i,i_in,divides,first⟩
      · omega
      · obtain ⟨m,has,here⟩ := (rows_are i).mp i_in
        have get : file.symbols[i]! = m := by simp [getElem!_def,has]
        rw [get] at divides first
        have := from_.values i m has here
        have is : m.value = p.address := by omega
        obtain ⟨y,y_in,starts,e⟩ := (from_.symbols p.address (by omega) (by omega)).mpr ⟨i,m,has,here,divides,is⟩
        rcases same with flag | same
        · exact from_.atoms.mp atoms_ flag
        · exact same y y_in starts ⟨by omega,by omega⟩
    · intro after
      by_cases flag : x.flags.val/2^13 % 2 = 0
      · exact .inl flag
      · refine .inr fun y y_in starts ⟨one_,two_⟩ => ?_
        obtain ⟨i,m,has,here,divides,e⟩ := (from_.symbols y.n_value.val (by omega) (by omega)).mp ⟨y,y_in,starts,rfl⟩
        exact between (from_.atoms.mpr flag) has here divides ⟨by omega,by omega⟩
  -- Bald's piece starts no later than the claim's.
  have wider : source.addr.val ≤ p.address := by
    rcases from_.start with start | ⟨atoms_,i,m,has,here,divides,start⟩
    · omega
    · by_contra before
      exact between atoms_ has here divides ⟨by omega,by omega⟩
  have nothing (zero : p.behind file q = 0) (no : ∀ y, ¬Taken x source one y) : d ≠ 0 ∧ Together x (spot source one-d) (spot source one) ∧ p.behind file q = d ∨
      ¬(d ≠ 0 ∧ Together x (spot source one-d) (spot source one)) ∧ p.behind file q = 0 := by
    rcases distance with ⟨y,taken,_⟩ | ⟨rfl,_⟩
    · exact absurd taken (no y)
    · exact .inr ⟨fun h => h.1 rfl,zero⟩
  cases kind : q.kind.minus with
  | none =>
    rw [kind] at minus
    exact nothing (by simp [MachoLink.Piece.behind,kind]) fun y t => minus t.named
  | some t =>
  cases t with
  | section_ k =>
    rw [kind] at minus
    exact nothing (by simp [MachoLink.Piece.behind,kind]) fun y t => minus t.named
  | symbol m =>
    rw [kind] at minus
    obtain ⟨y0,ms,ext,entry,has,value,location⟩ := minus
    by_cases taken : Taken x source one y0
    · have here := location.mpr ⟨taken.inside,taken.own⟩
      have d_is : d = spot source one-y0.n_value.val := by
        rcases distance with ⟨y,taken',e⟩ | ⟨_,no⟩
        · cases Option.some.inj (entry.symm.trans taken'.entry); exact e
        · exact absurd taken (no y0)
      have low' := taken.low
      have high' := taken.high
      have same := apart_ (v := y0.n_value.val) (by omega) high'
      have behind : p.behind file q = if p.address ≤ y0.n_value.val then d else 0 := by
        simp only [MachoLink.Piece.behind,kind,has,here,value]
        rw [d_is,place]
        by_cases le : p.address ≤ y0.n_value.val
        · simp [le]; omega
        · simp [le]
      by_cases le : p.address ≤ y0.n_value.val
      · rw [behind,ite_eq_left le]
        by_cases zero : d = 0
        · exact .inr ⟨fun h => h.1 zero,zero⟩
        · exact .inl ⟨zero,by rw [show spot source one-d = y0.n_value.val by omega]; exact same.mpr le,rfl⟩
      · refine .inr ⟨fun h => le (same.mp ?_),by rw [behind,ite_eq_right le]⟩
        have := h.2
        rwa [show spot source one-d = y0.n_value.val by omega] at this
    · refine nothing ?_ fun y t => by
        cases Option.some.inj (entry.symm.trans t.entry); exact taken t
      simp only [MachoLink.Piece.behind,kind,has]
      split
      · rename_i k here
        split
        · rename_i h
          obtain ⟨rfl,le,ge⟩ := h
          obtain ⟨seven,own⟩ := location.mp here
          exact absurd ⟨ext,entry,seven,own,by omega,by omega⟩ taken
        · rfl
      · rfl

#print axioms minuend_is
#print axioms far_is

end MachoRelocMinus
