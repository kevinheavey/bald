import PeLinkFields
import PeLinkRowed

/-! The table of exception rows before the sort, from the sections that Bald copies into it. See clanker-docs/pe-link-claim.md.

`RowsIn` is what the places and the writer of the fields owe for one row section. `rowed` makes `Rowed` from it. -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr
open Std

/-! ## Fields by their position -/

private theorem inserted (s : List Fixup) : ∀ (qs : List Fixup) (r : HashMap Nat Fixup) (p : Nat),
    (∀ q, (qs.foldl (fun m q => m.insert q.offset q) r)[p]? = some q → r[p]? = some q ∨ (q ∈ qs ∧ q.offset = p)) ∧
      ((qs.foldl (fun m q => m.insert q.offset q) r)[p]? = none → r[p]? = none ∧ ∀ q ∈ qs, q.offset ≠ p)
  | [], _, _ => ⟨fun _ h => .inl h,fun h => ⟨h,by simp⟩⟩
  | q :: qs, r, p => by
    obtain ⟨one,two⟩ := inserted s qs (r.insert q.offset q) p
    rw [HashMap.getElem?_insert] at one two
    refine ⟨fun q' h => ?_,fun h => ?_⟩
    · rcases one q' h with h | ⟨mem,is⟩
      · split at h
        · rename_i e; cases h; exact .inr ⟨.head _,by simpa using e⟩
        · exact .inl h
      · exact .inr ⟨.tail _ mem,is⟩
    · obtain ⟨none_,rest⟩ := two h
      split at none_
      · cases none_
      · rename_i no
        refine ⟨none_,fun q' mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · simpa using no
        · exact rest q' mem

theorem byOffset_some {s : Section} {p : Nat} {q : Fixup} (h : (byOffset s)[p]? = some q) : q ∈ s.fixups.toList ∧ q.offset = p := by
  unfold byOffset at h
  rw [← Array.foldl_toList] at h
  rcases (inserted [] s.fixups.toList {} p).1 q h with h | h
  · simp at h
  · exact h

theorem byOffset_none {s : Section} {p : Nat} (h : (byOffset s)[p]? = none) : ∀ q ∈ s.fixups.toList, q.offset ≠ p := by
  unfold byOffset at h
  rw [← Array.foldl_toList] at h
  exact ((inserted [] s.fixups.toList {} p).2 h).2

/-! ## The number in a field of a row -/

/-- The type of relocation that rows use. -/
theorem row_rule {l : Link} (machine : l.options.machine ≠ .i386) :
    l.rule? ⟨0,if l.options.machine = .arm64 then 2 else 3,0,0⟩ = .ok (some ⟨.rva,.bytes 4 .either⟩) := by
  unfold Link.rule?
  cases h : l.options.machine with
  | i386 => exact absurd h machine
  | x64 => rfl
  | arm64 => rfl

/-- The field `q` of a row is for what is at `v`. -/
def Link.RowField (l : Link) (im : Image) (f : Nat) (q : Fixup) (old v : Nat) : Prop :=
  ∃ g k offset a, l.referent f q.target = .ok (.place (.part g k) offset) ∧ im.at (.part g k) = some a ∧
    ((a+offset : Nat) : Int)+Reloc.extend 32 old+q.addend = v

/-- **What the contents owe for any field is what a row needs,** if the field leads into a part that has an address and the sum is an address. -/
theorem gives_row {l : Link} {x : Output} {im : Image} (fresh : im.routes = {}) {f at_ : Nat} {q : Fixup} {old v g k offset a : Nat} {fit : Reloc.Fit}
    (gives : l.Gives x im f at_ q old v) (rule : l.rule? q = .ok (some ⟨.rva,.bytes 4 fit⟩)) (own : l.lists f q = false)
    (to : l.referent f q.target = .ok (.place (.part g k) offset)) (there : im.at (.part g k) = some a)
    (room : 0 ≤ ((a+offset : Nat) : Int)+Reloc.extend 32 old+q.addend ∧ ((a+offset : Nat) : Int)+Reloc.extend 32 old+q.addend < 2^32) :
    l.RowField im f q old v := by
  refine ⟨g,k,offset,a,to,there,?_⟩
  obtain h | ⟨r,t,c,hr,ht,holds⟩ := gives
  · rw [own] at h; cases h
  cases rule.symm.trans hr
  have rva : t.rva = ((a+offset : Nat) : Int) := by
    unfold Link.target at ht
    rw [to] at ht
    simp only [bind,Except.bind,reach_at fresh,there,Option.map_some,must,Option.elim,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ht
    rw [← ht.1]
  have none_ : ∀ g : Field, g.rule = ⟨.rva,.bytes 4 fit⟩ → g.calls? x at_ = none := by
    intro g e; unfold Field.calls?; simp [e]
  rcases holds with h | ⟨h,_⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,h,_⟩ | ⟨_,_,_,h,_⟩
  · have ok_ : ∀ {r : Result Nat}, r.toOption = some v → r = .ok v := by intro r h; cases r <;> simp_all [Except.toOption]
    replace h := ok_ h
    simp only [Reloc.Rule.apply,Reloc.Rule.value,Reloc.Formula.compute,Reloc.Rule.constant,Reloc.Field.read,Reloc.Field.write,rva,reduceCtorEq,false_and,ite_false,
      Option.elim] at h
    obtain ⟨n,hn,h⟩ := bind_ok.mp h
    obtain ⟨_,_,hn⟩ := bind_ok.mp hn
    cases hn
    split at h
    · rename_i w hw
      cases h
      obtain ⟨_,_,hw⟩ := bind_ok.mp hw
      cases hw
      unfold Reloc.low
      simp only [show 8*4 = 32 by rfl] at room ⊢
      omega
    · cases h
  · cases h
  · rw [none_ _ rfl] at h; cases h
  · rw [none_ _ rfl] at h; cases h
  · cases h

/-! ## A row section in the table -/

/-- **What is owed for the row section** `n` of file `f`: it is `p` bytes into the table that begins at `base` of the file `b`, and each field got its number. -/
structure RowsIn (l : Link) (im : Image) (b : ByteArray) (base p f n : Nat) (s : Section) : Prop where
  file : ∃ o, l.object? f = some o ∧ o.sections[n]? = some s ∧ l.resolved.discarded f o n = false
  rows : isRows l.options.job s.name = true
  /-- It is made of whole rows, and so is all that is before it. -/
  whole : rowSize l.options.machine ∣ s.data.size
  step : rowSize l.options.machine ∣ p
  /-- Each relocation is for one of the numbers of a row, and no two are for the same. -/
  tidy : ∀ q ∈ s.fixups.toList, l.span q = some (q.offset,4) ∧ 4 ∣ q.offset
  apart : (s.fixups.toList.filterMap l.span).Pairwise CoreLink.Patch.Clear
  /-- A row begins with the address of its function. -/
  functions : ∀ i, i < s.data.size/rowSize l.options.machine → ((byOffset s)[rowSize l.options.machine*i]?).isSome = true
  /-- The table has it with its fields filled in. -/
  is : ∃ d, (∀ j, j < s.data.size → b.data[base+p+j]? = d.data[j]?) ∧ Filled l.span (l.RowField im f) s.fixups.toList s.data d

private theorem size_cases (m : Machine) : (m = .arm64 ∧ rowSize m = 8) ∨ (m ≠ .arm64 ∧ rowSize m = 12) := by
  unfold rowSize; by_cases h : m = .arm64 <;> simp [h]

/-- Each number of a row there is the word that the claim asks for. -/
private theorem word_in {l : Link} {im : Image} {b : ByteArray} {base p f n : Nat} {s : Section} (h : RowsIn l im b base p f n s) {k : Nat}
    (four : 4 ∣ k) (room : k+4 ≤ s.data.size) : l.Word im f s k (Elf.number b (base+p+k) 4) := by
  obtain ⟨d,bytes,filled⟩ := h.is
  have same : Elf.number b (base+p+k) 4 = Elf.number d k 4 := by
    unfold Elf.number
    congr 1
    unfold Store.read
    refine List.map_congr_left fun i mem => ?_
    have lt := List.mem_range.mp mem
    have at_ := bytes (k+i) (by omega)
    rw [← Nat.add_assoc] at at_
    have e : ∀ (d : ByteArray) i, Elf.bytes d i = (d.data[i]?.map UInt8.toNat).getD 0 := by
      intro d i
      unfold Elf.bytes
      split
      · rename_i lt; rw [Array.getElem?_eq_getElem (show i < d.data.size from lt)]; rfl
      · rename_i ge; rw [Array.getElem?_eq_none (Nat.le_of_not_lt ge)]; rfl
    rw [e,e,at_]
  rw [same]
  refine ⟨Elf.number s.data k 4,by unfold CoreLink.field; rw [ite_eq_left_iff.mpr fun h => absurd room h],?_⟩
  cases e : (byOffset s)[k]? with
  | none =>
    refine number_same fun i lo hi => filled.others fun t mem => ?_
    obtain ⟨q,hq,is⟩ := List.mem_filterMap.mp mem
    obtain ⟨span,al⟩ := h.tidy q hq
    cases span.symm.trans is
    have := byOffset_none e q hq
    dsimp only
    omega
  | some q =>
    obtain ⟨hq,rfl⟩ := byOffset_some e
    exact (filled.each h.apart q hq _ _ (h.tidy q hq).1).2

/-- Row `i` of the section is a row of the table. -/
private theorem says_in {l : Link} {im : Image} {b : ByteArray} {base p f n : Nat} {s : Section} (h : RowsIn l im b base p f n s) {i : Nat}
    (lt : i < s.data.size/rowSize l.options.machine) :
    l.Says im f s i (rowAt l.options.machine b (base+p+rowSize l.options.machine*i)) := by
  obtain ⟨c,hc⟩ := h.whole
  have pos : 0 < rowSize l.options.machine := by rcases size_cases l.options.machine with h | h <;> omega
  rw [hc,Nat.mul_div_cancel_left _ pos] at lt
  have room : rowSize l.options.machine*i+rowSize l.options.machine ≤ s.data.size := by
    rw [hc,← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt
  unfold Link.Says rowAt
  rcases size_cases l.options.machine with ⟨m,e⟩ | ⟨m,e⟩
  · rw [e] at room ⊢
    simp only [m,ite_true,true_and]
    refine ⟨word_in h (by omega) (by omega),?_⟩
    have := word_in h (k := 8*i+4) (by omega) (by omega)
    rwa [show base+p+(8*i+4) = base+p+8*i+8-4 by omega] at this
  · rw [e] at room ⊢
    simp only [m,ite_false]
    refine ⟨word_in h (by omega) (by omega),?_,?_⟩
    · have := word_in h (k := 12*i+4) (by omega) (by omega)
      rwa [show base+p+(12*i+4) = base+p+12*i+4 by omega] at this
    · have := word_in h (k := 12*i+8) (by omega) (by omega)
      rwa [show base+p+(12*i+8) = base+p+12*i+12-4 by omega] at this

/-- The rows in the `used` bytes from `base` of a file. -/
def tableAt (m : Machine) (b : ByteArray) (base used : Nat) : List (Nat × Nat × Nat) :=
  (List.range (used/rowSize m)).map fun i => rowAt m b (base+rowSize m*i)

/-- **`Rowed` from the places and the fields.** `each`: a row section with a function that has an address is in the table. `only`: the table is
made of row sections, apart from the linker's `own` rows. -/
theorem rowed {l : Link} {im : Image} {b : ByteArray} {base used : Nat} {own : List (Nat × Nat × Nat)}
    (each : ∀ f n s i, l.RowOf im f n s i → ∃ p, RowsIn l im b base p f n s ∧ p+s.data.size ≤ used)
    (only : ∀ i, i < used/rowSize l.options.machine → rowAt l.options.machine b (base+rowSize l.options.machine*i) ∈ own ∨
      ∃ f n s p, RowsIn l im b base p f n s ∧ p ≤ rowSize l.options.machine*i ∧ rowSize l.options.machine*i < p+s.data.size) :
    Rowed l im (tableAt l.options.machine b base used) own := by
  have pos : 0 < rowSize l.options.machine := by rcases size_cases l.options.machine with h | h <;> omega
  refine ⟨fun f n s i row => ?_,fun r mem => ?_⟩
  · obtain ⟨p,part,fits⟩ := each f n s i row
    refine ⟨_,?_,says_in part row.inside⟩
    obtain ⟨c,rfl⟩ := part.step
    obtain ⟨e,he⟩ := part.whole
    have lt := row.inside
    rw [he,Nat.mul_div_cancel_left _ pos] at lt
    refine List.mem_map.mpr ⟨c+i,List.mem_range.mpr ?_,by rw [Nat.mul_add,Nat.add_assoc]⟩
    refine (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans ?_ fits)
    rw [he,← Nat.mul_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨i,lt,rfl⟩ := List.mem_map.mp mem
    rcases only i (List.mem_range.mp lt) with h | ⟨f,n,s,p,part,lo,hi⟩
    · exact .inr h
    · obtain ⟨c,rfl⟩ := part.step
      have le : c ≤ i := Nat.le_of_mul_le_mul_left lo pos
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
      have inside : j < s.data.size/rowSize l.options.machine := by
        obtain ⟨e,he⟩ := part.whole
        rw [he,Nat.mul_div_cancel_left _ pos]
        rw [he,← Nat.mul_add] at hi
        have := Nat.lt_of_mul_lt_mul_left hi
        omega
      have says := says_in part inside
      refine .inl ⟨f,n,s,j,⟨part.file,part.rows,inside,?_⟩,by rw [Nat.mul_add,← Nat.add_assoc]; exact says⟩
      obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (part.functions j inside)
      obtain ⟨d,_,filled⟩ := part.is
      obtain ⟨mem,at_⟩ := byOffset_some hq
      obtain ⟨_,g,k,offset,a,to,there,_⟩ := filled.each part.apart q mem _ _ (part.tidy q mem).1
      exact ⟨q,g,k,offset,hq,to,by rw [there]; rfl⟩

end PeLink.Meaning
