import SymbolValues
import BaldStageSpots

/-! The values of `SymbolValues` in the terms of stage 85: what a symbol of an
input section gets is the address that `Plan.address` gives its definition. The
two translations have types of their own for the same Rust structures. -/
open Aeneas Aeneas.Std Result
set_option linter.concreteInstances false
namespace SymbolStage
open LinkObjects LinkPlan LinkReference
open BaldStage (Plan Addresses Target)
open bald_layout_assign_symbols bald_layout_assign_symbols.bald_layout_merge_types
open bald_layout_assign_symbols.bald_input_types bald_layout_assign_symbols.bald_layout_placement

/-! ## The place of a definition -/

/-- An output section has this address. -/
def At (a : Addresses) (k address : Nat) : Prop := ∃ o, a.outputs[k]? = some o ∧ o.addr.val = address

theorem base_address {a : Addresses} {g : Plan} {t : Target} (distinct : ((g.layout a t).map Base.id).Nodup) {p : Part}
    (mem : p ∈ g.parts t) {x : Nat} (there : At a (g.place p.block.id).1 x) :
    (atId (g.layout a t) p.block.id).address = x + (g.place p.block.id).2 := by
  obtain ⟨o,here,rfl⟩ := there
  have := lookup_base distinct (List.mem_append_left _ (List.mem_map_of_mem mem) : g.base a p ∈ g.layout a t)
  rw [BaldStage.base_id] at this
  rw [this]
  unfold Plan.base
  rw [here]

/-- A definition in a section that is not divided. -/
theorem address_whole {a : Addresses} {g : Plan} {t : Target} (distinct : ((g.layout a t).map Base.id).Nodup) {c : LinkResolve.Defn}
    (whole : Entities.divided g.entries c.sectionId = false) {p : Part} (mem : p ∈ g.parts t) (own : p.block.id = c.sectionId)
    {x : Nat} (there : At a (g.place c.sectionId).1 x) :
    g.address (g.layout a t) c = some (x + (g.place c.sectionId).2 + c.value) := by
  have here : (g.layout a t).any (·.id == c.sectionId) = true := by
    refine List.any_eq_true.mpr ⟨_,List.mem_append_left _ (List.mem_map_of_mem mem),?_⟩
    rw [BaldStage.base_id,own]
    exact beq_self_eq_true _
  unfold Plan.address
  rw [whole,ite_eq_right Bool.false_ne_true,ite_eq_left here]
  have := base_address distinct mem (own ▸ there)
  rw [own] at this
  simp only [LinkPlan.target,this]

/-! ## Entries and fragments -/

/-- The fragments of a merged section follow each other, and none is empty. -/
structure Chain (frags : List MergeFrag) : Prop where
  live : ∀ f ∈ frags, 0 < f.len.val
  next : ∀ (k : Nat) f h, frags[k]? = some f → frags[k + 1]? = some h → h.in_off.val = f.in_off.val + f.len.val

theorem Chain.after {frags : List MergeFrag} (c : Chain frags) {k : Nat} {f : MergeFrag} (at_ : frags[k]? = some f) :
    ∀ (n : Nat) h, frags[k + 1 + n]? = some h → f.in_off.val + f.len.val ≤ h.in_off.val := by
  intro n
  induction n with
  | zero => intro h at'; exact Nat.le_of_eq (c.next k f h at_ at').symm
  | succ n ih =>
    intro h at'
    have lt : k + 1 + n < frags.length := by have := (List.getElem?_eq_some_iff.mp at').1; omega
    have low := ih _ (List.getElem?_eq_getElem lt)
    have := c.next (k + 1 + n) _ h (List.getElem?_eq_getElem lt) at'
    omega

theorem Chain.sorted {frags : List MergeFrag} (c : Chain frags) : frags.Pairwise fun a b => a.in_off.val < b.in_off.val := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  have := c.after (List.getElem?_eq_getElem hi) (j - i - 1) frags[j] (by
    rw [show i + 1 + (j - i - 1) = j by omega]; exact List.getElem?_eq_getElem hj)
  have := c.live _ (List.getElem_mem hi)
  omega

/-- The table gives this place to every entry of a divided section, and
the entries hold every byte of its fragments. -/
structure Rows (g : Plan) (id k : Nat) (frags : List MergeFrag) : Prop where
  chain : Chain frags
  entry : ∀ e ∈ g.entries, e.owner = id → ∃ (j : Nat) (f : MergeFrag), frags[j]? = some f ∧ f.in_off.val ≤ e.span.start ∧
    e.span.stop ≤ f.in_off.val + f.len.val ∧ g.place e.id = (k,f.out_off.val + (e.span.start - f.in_off.val))
  cover : ∀ f ∈ frags, ∀ v, f.in_off.val ≤ v → v < f.in_off.val + f.len.val → ∃ e ∈ g.entries, e.owner = id ∧ e.span.has v = true

/-- The entry that `Plan.address` chooses lies in the last fragment that starts at or before the value. -/
theorem chosen {g : Plan} {id k : Nat} {frags : List MergeFrag} (rows : Rows g id k frags) {v : Nat} {e : Entities.Entry}
    (pick : ((Entities.find g.entries id v).or (g.entries.find? fun e => e.owner == id && e.span.stop == v)) = some e)
    (span : e.span.start ≤ e.span.stop) :
    e ∈ g.entries ∧ e.span.start ≤ v ∧ ∃ (j : Nat) (f : MergeFrag), SymbolValues.Last frags v j f ∧ f.in_off.val ≤ e.span.start ∧
      (v < f.in_off.val + f.len.val ∨ (v = f.in_off.val + f.len.val ∧ j + 1 = frags.length)) ∧
      g.place e.id = (k,f.out_off.val + (e.span.start - f.in_off.val)) := by
  rcases Option.or_eq_some_iff.mp pick with held | ⟨none_,stop⟩
  · have mem := List.mem_of_find?_eq_some held
    have both := List.find?_some held
    simp only [Entities.Span.has,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at both
    obtain ⟨own,low,high⟩ := both
    obtain ⟨j,f,at_,a,b,place⟩ := rows.entry e mem own
    refine ⟨mem,low,j,f,⟨at_,by omega,fun i h lt at' => ?_⟩,a,.inl (by omega),place⟩
    have := rows.chain.after at_ (i - j - 1) h (by rw [show j + 1 + (i - j - 1) = i by omega]; exact at')
    omega
  · have mem := List.mem_of_find?_eq_some stop
    have both := List.find?_some stop
    simp only [Bool.and_eq_true,beq_iff_eq] at both
    obtain ⟨own,stop⟩ := both
    obtain ⟨j,f,at_,a,b,place⟩ := rows.entry e mem own
    -- No entry holds the byte at the value, so no fragment does.
    have free : ∀ h ∈ frags, h.in_off.val ≤ v → ¬v < h.in_off.val + h.len.val := by
      intro h there low high
      obtain ⟨x,xm,xo,xs⟩ := rows.cover h there v low high
      have := List.find?_eq_none.mp none_ x xm
      rw [xo,xs] at this
      exact this (by simp)
    have end_ := free f (List.mem_of_getElem? at_) (by omega)
    have last : j + 1 = frags.length := by
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      by_contra no
      have at' : frags[j + 1]? = some frags[j + 1] := List.getElem?_eq_getElem (by omega)
      have next := rows.chain.next j f _ at_ at'
      have := rows.chain.live _ (List.mem_of_getElem? at')
      exact free _ (List.mem_of_getElem? at') (by omega) (by omega)
    refine ⟨mem,by omega,j,f,⟨at_,by omega,fun i h lt at' => ?_⟩,a,.inr ⟨by omega,last⟩,place⟩
    have := (List.getElem?_eq_some_iff.mp at').1
    omega

/-- A definition in a divided section. -/
theorem address_entry {a : Addresses} {g : Plan} {t : Target} (distinct : ((g.layout a t).map Base.id).Nodup) {c : LinkResolve.Defn}
    (split : Entities.divided g.entries c.sectionId = true) (parts : ∀ e ∈ g.entries, ∃ p ∈ g.parts t, p.block.id = e.id)
    {k x : Nat} (there : At a k x) {e : Entities.Entry} (mem : e ∈ g.entries) (place : (g.place e.id).1 = k)
    (pick : ((Entities.find g.entries c.sectionId c.value).or
      (g.entries.find? fun e => e.owner == c.sectionId && e.span.stop == c.value)) = some e) :
    g.address (g.layout a t) c = some (x + (g.place e.id).2 + (c.value - e.span.start)) := by
  obtain ⟨p,part,own⟩ := parts e mem
  have := base_address distinct part (x := x) (by rw [own,place]; exact there)
  unfold Plan.address
  rw [split,ite_eq_left rfl,pick,Option.map_some,← own,this]

/-! ## The value in the symbol table -/

variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- A symbol of a section that is copied as a whole gets the address of its definition. -/
theorem whole (obj : ObjectFile) (id : InputSymbolId) (sec : SectionId) (p : Placement) (outs : Slice OutputSection)
    (merge : Slice FragMap) (del : Deletions) {sym : SymbolValues.Sym} (row : obj.symbols.val[id.sym.val]? = some sym)
    (abs : sym.st_shndx.val ≠ 0xfff1) (elf64 : obj.elf32 = false) (still : del.moves_symbols = ok false)
    {o : OutputSectionId} (output : p.out_sec.output_section = ok (some o)) {s : OutputSection}
    (there : outs.val[o.val]? = some s)
    {a : Addresses} {g : Plan} {t : Target} (distinct : ((g.layout a t).map Base.id).Nodup)
    {c : LinkResolve.Defn} (value : c.value = sym.st_value.val) (undivided : Entities.divided g.entries c.sectionId = false)
    {q : Part} (mem : q ∈ g.parts t) (own : q.block.id = c.sectionId)
    (place : g.place c.sectionId = (o.val,p.offset.val)) (same : At a o.val s.addr.val)
    (room : s.addr.val + p.offset.val + sym.st_value.val < 2^64) :
    ∃ v, section_sym_value obj id (some (sec,p)) outs merge del = ok (.Ok v) ∧ g.address (g.layout a t) c = some v.val := by
  obtain ⟨v,run,is⟩ := SymbolValues.placed obj id sec p outs merge del row abs elf64 still output there
  refine ⟨v,run,?_⟩
  rw [address_whole distinct undivided mem own (x := s.addr.val) (by rw [place]; exact same),place,is,Nat.mod_eq_of_lt room,value]

/-- A symbol of a merged section gets the address of its place in the entry that holds it. -/
theorem entry (obj : ObjectFile) (id : InputSymbolId) (sec : SectionId) (p : Placement) (outs : Slice OutputSection)
    (merge : Slice FragMap) (del : Deletions) {sym : SymbolValues.Sym} (row : obj.symbols.val[id.sym.val]? = some sym)
    (abs : sym.st_shndx.val ≠ 0xfff1) {n : MergeMapId} (kind : p.out_sec.val = 2) (named : n.val = p.offset.val)
    {m : FragMap} (map : merge.val[n.val]? = some m) {s : OutputSection} (there : outs.val[m.outsec.val]? = some s)
    {frags : Slice MergeFrag} (table : SymbolValues.Table m frags) (real : sec.val < obj.sections.val.length)
    (room : ∀ f ∈ frags.val, s.addr.val + f.out_off.val + f.len.val < 2^64)
    {a : Addresses} {g : Plan} {t : Target} (distinct : ((g.layout a t).map Base.id).Nodup)
    {c : LinkResolve.Defn} (value : c.value = sym.st_value.val) (split : Entities.divided g.entries c.sectionId = true)
    (parts : ∀ e ∈ g.entries, ∃ p ∈ g.parts t, p.block.id = e.id) (spans : ∀ e ∈ g.entries, e.span.start ≤ e.span.stop)
    (rows : Rows g c.sectionId m.outsec.val frags.val) (same : At a m.outsec.val s.addr.val) {x : Nat}
    (gives : g.address (g.layout a t) c = some x) :
    ∃ v, section_sym_value obj id (some (sec,p)) outs merge del = ok (.Ok v) ∧ v.val = x := by
  obtain ⟨e,pick⟩ : ∃ e, ((Entities.find g.entries c.sectionId c.value).or
      (g.entries.find? fun e => e.owner == c.sectionId && e.span.stop == c.value)) = some e := by
    unfold Plan.address at gives
    rw [split,ite_eq_left rfl] at gives
    obtain ⟨e,h,-⟩ := Option.map_eq_some_iff.mp gives
    exact ⟨e,h⟩
  have mem : e ∈ g.entries := by
    rcases Option.or_eq_some_iff.mp pick with h | ⟨-,h⟩ <;> exact List.mem_of_find?_eq_some h
  obtain ⟨-,low,j,f,last,start,within,place⟩ := chosen rows pick (spans e mem)
  rw [value] at last low within
  obtain ⟨v,run,is⟩ := SymbolValues.merged obj id sec p outs merge del row abs kind named map there table rows.chain.sorted last within
    real (room f (List.mem_of_getElem? last.1))
  refine ⟨v,run,?_⟩
  rw [address_entry distinct split parts same mem (by rw [place]) pick,place,value] at gives
  rw [is _ start low]
  exact Option.some.inj gives

/-- The row of a section, as later stages read it. -/
def row (p : Placement) : bald_output_apply_types.bald_layout_placement.Placement := ⟨p.out_sec,p.offset⟩

theorem row_output (p : Placement) : (row p).out_sec.output_section = p.out_sec.output_section := by
  unfold row bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section PlacementTarget.output_section
  rw [bald_output_apply_types.bald_layout_placement.PlacementTarget.MERGE,PlacementTarget.MERGE]
  rfl

/-- `whole` with the place from the tables of stage 83, for a symbol of any binding. -/
theorem whole_of_spots {τ : Type} [bald_output_apply_types.Foreign τ] {d : BaldStage.Demand} {sizes : List Nat}
    {s : BaldStage.Sections} {m : BaldStage.Match} {b : BaldStage.Binding τ} {a : Addresses} {g : Plan} {t : Target}
    (arranged : BaldStage.Arranged d sizes s m b t g) (numbered : BaldStage.Numbered s m b t.job.source.input)
    (files : (m.slots ++ m.note.toList).Nodup) (distinct : ((g.layout a t).map Base.id).Nodup)
    (obj : ObjectFile) (id : InputSymbolId) (sec : SectionId) (p : Placement) (outs : Slice OutputSection)
    (merge : Slice FragMap) (del : Deletions) {sym : SymbolValues.Sym} (here : obj.symbols.val[id.sym.val]? = some sym)
    (abs : sym.st_shndx.val ≠ 0xfff1) (elf64 : obj.elf32 = false) (still : del.moves_symbols = ok false)
    (count : outs.val.length = s.outputs.length) (same : ∀ (k : Nat) x, outs.val[k]? = some x → At a k x.addr.val)
    (file : id.file.val < m.slots.length) (placed : s.placements id.file.val sec.val = some (row p))
    {c : LinkResolve.Defn} (value : c.value = sym.st_value.val) (own : c.sectionId = m.section id.file.val sec.val)
    (alone : ∀ e ∈ g.entries, e.owner ≠ c.sectionId ∧ e.id ≠ c.sectionId)
    {q : Part} (mem : q ∈ g.parts t) (part : q.block.id = c.sectionId)
    (room : ∀ x ∈ outs.val, x.addr.val + p.offset.val + sym.st_value.val < 2^64) :
    ∃ v, section_sym_value obj id (some (sec,p)) outs merge del = ok (.Ok v) ∧ g.address (g.layout a t) c = some v.val := by
  have undivided : ¬g.divided q.block.id := fun ⟨e,me,eq⟩ => (alone e me).2 (eq.trans part)
  obtain ⟨p',o,there,out,place⟩ := (arranged.spots q mem undivided).of_section numbered files
    (fun e me eq => undivided ⟨e,me,eq⟩) file sec.hBounds (part.trans own)
  obtain rfl : p' = row p := Option.some.inj (there.symm.trans placed)
  obtain ⟨_,found,-⟩ := (arranged.fits q mem undivided).inside
  rw [place] at found
  have lt : o.val < outs.val.length := count ▸ (List.getElem?_eq_some_iff.mp found).1
  have at_ : outs.val[o.val]? = some outs.val[o.val] := List.getElem?_eq_getElem lt
  exact whole obj id sec p outs merge del here abs elf64 still (o := o) (row_output p ▸ out) at_ distinct value
    (List.any_eq_false.mpr fun e me => by simpa using (alone e me).1) mem part (part ▸ place) (same _ _ at_)
    (room _ (List.getElem_mem lt))

#print axioms whole
#print axioms entry
#print axioms whole_of_spots

end SymbolStage
