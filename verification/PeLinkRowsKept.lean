import PeLinkKept
import PeLinkRowsFilled

/-! The table of exception rows before the sort, from what Bald marks, where it puts row sections and what it writes there. See clanker-docs/pe-link-claim.md.

A row section stays exactly if one of its functions does, so the table has the rows of all functions that have an address and no others. -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr

/-- If no two fields share a byte, each writer finds the number that was there at first. -/
private theorem olds {ι : Type} {place : ι → Option (Nat × Nat)} {gives : ι → Nat → Nat → Prop} {qs : List ι} {b d : ByteArray} (h : Filled place gives qs b d)
    (apart : (qs.filterMap place).Pairwise CoreLink.Patch.Clear) :
    Filled place (fun q old v => gives q old v ∧ ∀ p n, place q = some (p,n) → old = Elf.number b p n) qs b d := by
  induction h with
  | done => exact .done
  | skip none_ _ ih => exact .skip none_ (ih (by simpa only [List.filterMap_cons,none_] using apart))
  | @field q₀ qs b c d p₀ n₀ v some_ put right _ ih =>
    rw [List.filterMap_cons,some_] at apart
    have apart := List.pairwise_cons.mp apart
    refine .field some_ put ⟨right,fun p n is => by cases some_.symm.trans is; rfl⟩ ((ih apart.2).weaken fun q mem old v h => ⟨h.1,fun p n is => ?_⟩)
    have far := apart.1 (p,n) (List.mem_filterMap.mpr ⟨q,mem,is⟩)
    simp only [CoreLink.Patch.Clear] at far
    exact (h.2 p n is).trans (number_same fun i lo hi => put.others i (by omega))

/-- **How inputs write exception rows,** besides `Link.Rowed`: this is about one section of file `f`. -/
structure Link.RowsTidy (l : Link) (f : Nat) (s : Section) : Prop where
  whole : rowSize l.options.machine ∣ s.data.size
  /-- Each relocation is for one of the numbers of a row, and no two are for the same. -/
  tidy : ∀ q ∈ s.fixups.toList, l.span q = some (q.offset,4) ∧ 4 ∣ q.offset
  apart : (s.fixups.toList.filterMap l.span).Pairwise CoreLink.Patch.Clear
  /-- A row begins with the address of its function. -/
  functions : ∀ i, i < s.data.size/rowSize l.options.machine → ((byOffset s)[rowSize l.options.machine*i]?).isSome = true
  /-- Every relocation is for something in a section. -/
  places : ∀ q ∈ s.fixups.toList, ∃ g k offset, l.referent f q.target = .ok (.place (.part g k) offset)

/-- All row sections of the link are like that. -/
def Link.Tidied (l : Link) : Prop := ∀ (f : Nat) (o : ObjectFile) (n : Nat) (s : Section), l.object? f = some o → o.sections[n]? = some s →
  isRows l.options.job s.name = true → l.resolved.discarded f o n = false → l.RowsTidy f s

/-- **Bald's table** in the file `b`, `used` bytes from `base` on, before the sort: `spot f n` is where section `n` of file `f` begins in it. -/
structure RowTable (l : Link) (x : Selected) (a : Assigned) (m : Marked) (out : Output) (im : Image) (b : ByteArray) (base used rva : Nat)
    (own : List (Nat × Nat × Nat)) (spot : Nat → Nat → Option Nat) : Prop where
  /-- A row section that stays has its place. -/
  each : ∀ f i o n s, x.object f = some i → l.object? f = some o → o.sections[n]? = some s → isRows l.options.job s.name = true →
    l.resolved.discarded f o n = false → m.part i n = true → (spot f n).isSome = true
  /-- Only those have one. -/
  stays : ∀ f n p, spot f n = some p → ∃ i o s, x.object f = some i ∧ l.object? f = some o ∧ o.sections[n]? = some s ∧ isRows l.options.job s.name = true ∧
    l.resolved.discarded f o n = false ∧ m.part i n = true ∧ rowSize l.options.machine ∣ p ∧ p+s.data.size ≤ used ∧
      -- Each field has the number for what Bald takes it to lead to.
      ∃ d, (∀ j, j < s.data.size → b.data[base+p+j]? = d.data[j]?) ∧
        Filled l.span (fun q old v => ∃ m, x.Leads a l f q m ∧ Computed l out im f (rva+p) q m old v) s.fixups.toList s.data d
  /-- No sum leaves the range of addresses. -/
  room : ∀ f n p o s, spot f n = some p → l.object? f = some o → o.sections[n]? = some s → ∀ q ∈ s.fixups.toList, ∀ g k offset v,
    l.referent f q.target = .ok (.place (.part g k) offset) → im.at (.part g k) = some v →
      0 ≤ ((v+offset : Nat) : Int)+Reloc.extend 32 (Elf.number s.data q.offset 4)+q.addend ∧
        ((v+offset : Nat) : Int)+Reloc.extend 32 (Elf.number s.data q.offset 4)+q.addend < 2^32
  /-- Every row of the table is of such a section, or the linker's own. -/
  covered : ∀ i, i < used/rowSize l.options.machine → rowAt l.options.machine b (base+rowSize l.options.machine*i) ∈ own ∨
    ∃ f n p o s, spot f n = some p ∧ l.object? f = some o ∧ o.sections[n]? = some s ∧ p ≤ rowSize l.options.machine*i ∧
      rowSize l.options.machine*i < p+s.data.size

variable {l : Link} {x : Selected} {a : Assigned} {m : Marked} {out : Output} {im : Image} {kept : Thing → Bool} {b : ByteArray} {base used rva : Nat}
  {own : List (Nat × Nat × Nat)} {spot : Nat → Nat → Option Nat}

/-- A row section with a place is in the table as `RowsIn` asks. -/
theorem RowTable.rows_in (h : RowTable l x a m out im b base used rva own spot) (hx : x.Fits l) (ha : a.Fits x l im) (hm : m.Fits x l kept)
    (all : ∀ t, (im.at t).isSome = kept t) (known : l.Known x) (apart : l.Apart) (closed : m.Closed x l.options.machine) (rowed_ : l.Rowed) (tidied : l.Tidied)
    (machine : l.options.machine ≠ .i386) {f n p : Nat} {o : ObjectFile} {s : Section} (at_ : spot f n = some p) (ho : l.object? f = some o)
    (hs : o.sections[n]? = some s) : RowsIn l im b base p f n s ∧ p+s.data.size ≤ used := by
  obtain ⟨i,o',s',hi,ho',hs',rows,chosen,stays,step,fits,d,bytes,filled⟩ := h.stays f n p at_
  cases ho.symm.trans ho'
  cases hs.symm.trans hs'
  obtain ⟨whole,tidy,clear,functions,places⟩ := tidied f o n s ho hs rows chosen
  refine ⟨⟨⟨o,ho,hs,chosen⟩,rows,whole,step,tidy,clear,functions,d,bytes,?_⟩,fits⟩
  -- The old number of a field is that of the input.
  have olds := olds filled clear
  refine olds.weaken fun q mem old v ⟨⟨m',lead,computed⟩,old_⟩ => ?_
  obtain ⟨g,k,offset,hr⟩ := places q mem
  have sec : l.section? f n = some s := by simp [Link.section?,ho,hs]
  have no : l.lists f q = false := by simp [Link.lists,machine]
  have keep := section_leads hx hm known apart closed hi sec stays (.inr rows) mem no hr
  have there : (im.at (.part g k)).isSome = true := (all _).trans keep
  obtain ⟨v',hv⟩ := Option.isSome_iff_exists.mp there
  have rule := (rowed_.kinds f o n s ho hs rows machine chosen q mem).trans (row_rule machine)
  have gives := computed_gives hx ha lead (known.symbols f n s sec q mem) ⟨_,hr,there⟩ computed
  have range := h.room f n p o s at_ ho hs q mem g k offset v' hr hv
  rw [← old_ _ _ (tidy q mem).1] at range
  exact gives_row ha.fresh gives rule no hr hv range

/-- **The table that Bald sorts has the rows of all functions that stay, and no others.** `loose` is about groups that no symbol names, as `strip` leaves them. The roots don't
ask for those, since LLD drops them, but Bald keeps them. -/
theorem RowTable.rowed (h : RowTable l x a m out im b base used rva own spot) (hx : x.Fits l) (ha : a.Fits x l im) (hm : m.Fits x l kept)
    (all : ∀ t, (im.at t).isSome = kept t) (known : l.Known x) (apart : l.Apart) (closed : m.Closed x l.options.machine) (roots : m.Roots x l kept)
    (loose : ∀ f i n s k, x.object f = some i → l.RowOf im f n s k → Section.nameless s = true → m.part i n = true)
    (rowed_ : l.Rowed) (tidied : l.Tidied) (machine : l.options.machine ≠ .i386) : Rowed l im (tableAt l.options.machine b base used) own := by
  refine Meaning.rowed (fun f n s i row => ?_) fun i lt => ?_
  · obtain ⟨o,ho,hs,chosen⟩ := row.file
    obtain ⟨q,g,k,offset,hq,hr,there⟩ := row.function
    obtain ⟨mem,e⟩ := byOffset_some hq
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (known.rows f n s (by simp [Link.section?,ho,hs]) row.rows)
    have stays : m.part j n = true := by
      cases named : Section.nameless s with
      | true => exact loose f j n s i hj row named
      | false => exact roots.rows f j o n s _ q hj ⟨ho,hs,row.rows,machine,chosen,named,mem,e,g,k,offset,hr,(all _).symm.trans there⟩
    obtain ⟨p,at_⟩ := Option.isSome_iff_exists.mp (h.each f j o n s hj ho hs row.rows chosen stays)
    exact ⟨p,h.rows_in hx ha hm all known apart closed rowed_ tidied machine at_ ho hs⟩
  · rcases h.covered i lt with h' | ⟨f,n,p,o,s,at_,ho,hs,lo,hi⟩
    · exact .inl h'
    · exact .inr ⟨f,n,s,p,(h.rows_in hx ha hm all known apart closed rowed_ tidied machine at_ ho hs).1,lo,hi⟩

#print axioms RowTable.rowed
end PeLink.Meaning
