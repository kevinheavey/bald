import DriverLivePcWitness
import DriverDomainRelaRows
import DriverGnuDomainPositive

/-! The GNU PC32 pair, indexed from both ends of the scan. The index of
an atom is distinct from the section number in its object's directory. -/
namespace LinkReference.Equivalence.DriverLivePair
open SystemLink SystemLink.Stages Relr.Elf Relr.Elf.Objects
open DriverPositiveExample.PC (program files first one one_is a)
open DriverPCNumber.Examples (src dst code target pc32 sourceCode targetCode)
open DriverLivePcWitness (scanInput witness onlyUse)
open DriverDomainRela (Ordered Field decode)
open LinkObjects (rowOffsets)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem atomAt {i j : Nat} {x y : Atom}
    (left : scanInput.atoms[i]? = some x) (right : scanInput.atoms[j]? = some y)
    (file : x.file = y.file) (sec : x.data.index = y.data.index) :
    i = j ∧ x = y := by
  have atoms : scanInput.atoms = program.atoms := by kernel_rfl
  rw [atoms] at left right
  have eq := DriverPCNumber.Examples.uniqueAtom left right (Prod.ext file sec)
  subst j
  exact ⟨rfl,Option.some.inj (left.symm.trans right)⟩

def Use (i : Nat) (x : Atom) (n : Nat) (r : Reloc) : Prop :=
  scanInput.atoms[i]? = some x ∧ (Slots.source scanInput x).relocs[n]? = some r

theorem use_iff {i n : Nat} {x : Atom} {r : Reloc} :
    Use i x n r ↔ i = 0 ∧ x = ⟨0,code⟩ ∧ n = 0 ∧ r = pc32 := by
  obtain ⟨_,_,_,_,_,_,srcAt,_,row,_⟩ := witness
  constructor
  · rintro ⟨slot,read⟩
    have key := onlyUse (Array.mem_of_getElem? slot) read
    simp only [Prod.mk.injEq] at key
    obtain ⟨file,sec,num,rel⟩ := key
    have idx : code.index = 1 := by kernel_rfl
    obtain ⟨pos,eq⟩ := atomAt slot srcAt file (sec.trans idx.symm)
    exact ⟨pos,eq,num,rel⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨srcAt,row⟩

/-- A use determines a unique kept atom and byte within it, even if
another file has the same section number. -/
theorem target_iff {i n j k : Nat} {x y : Atom} {r : Reloc} (use : Use i x n r) :
    (scanInput.atoms[j]? = some y ∧
      scanInput.plan.place (scanInput.link.key x.file r.symbol) =
        .inside y.file y.data.index k) ↔ j = 3 ∧ y = ⟨1,target⟩ ∧ k = 0 := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := use_iff.mp use
  obtain ⟨_,_,_,_,_,_,_,dstAt,_,place,_⟩ := witness
  have idx : target.index = 1 := by kernel_rfl
  constructor
  · rintro ⟨slot,h⟩
    obtain ⟨file,sec,off⟩ := Place.inside.inj (h.symm.trans place)
    obtain ⟨pos,eq⟩ := atomAt slot dstAt file (sec.trans idx.symm)
    exact ⟨pos,eq,off⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨dstAt,by change _ = Place.inside 1 target.index 0; rw [idx]; exact place⟩

private theorem sourceBytes : src.bytes = first :=
  (show src.bytes = one by kernel_rfl).trans one_is

private theorem targetBytes : dst.bytes = LinkShared.second :=
  (show dst.bytes = LinkShared.Run.two by kernel_rfl).trans LinkShared.Run.two_is

/-- Recover the physical RELA record from the directory of the actual
input. Its 24-byte extent and the four-byte destination are separate. -/
theorem sourceRows {f : FileInfo} (h : DriverPCNumber.Direct files program 0 src a f) :
    ∃ s, f.sections[1]? = some s ∧ s.index = 1 ∧ Ordered first f s code ∧
      rowOffsets f s = [168] ∧ Field first 168 ∧ pc32 = decode first 168 ∧
      pc32.offset + 4 ≤ s.size ∧ s.start + pc32.offset = 67 ∧ number first 67 4 = 0 := by
  have reg := DriverGnuDomain.caller
  rw [← sourceBytes] at reg
  obtain ⟨s,slot,idx,rows⟩ := DriverDomainRela.selected reg h.selected sourceCode (.inl DriverPCNumber.Examples.loaded.1)
  rw [sourceBytes] at rows
  have sections := h.selected.retained.decoded.tables.sections
  rw [sourceBytes] at sections
  have offsets : rowOffsets f s = [168] := by
    rw [rowOffsets,LinkObjects.tablesFor,sections,idx]
    kernel_rfl
  obtain ⟨p,hp,field,decoded,_⟩ := rows.atIndex (k := 0) (r := pc32) (by kernel_rfl)
  rw [offsets,List.getElem?_cons_zero] at hp
  cases Option.some.inj hp
  refine ⟨s,slot,idx,rows,offsets,field,decoded,?_,?_,DriverPositiveExample.PC.patched.1⟩
  all_goals
    rw [sections] at slot
    have same : s = Short.row first 1 := Option.some.inj (slot.symm.trans (by kernel_rfl))
    rw [same]
    decide +kernel

theorem targetRows {g : FileInfo}
    (h : DriverPCNumber.Direct files program 1 dst SystemExample.b g) :
    ∃ t, g.sections[1]? = some t ∧ t.index = 1 ∧ Ordered LinkShared.second g t target ∧
      rowOffsets g t = [] := by
  have reg := DriverGnuDomain.callee
  rw [← targetBytes] at reg
  obtain ⟨t,slot,idx,rows⟩ := DriverDomainRela.selected reg h.selected targetCode (.inl DriverPCNumber.Examples.loaded.2)
  rw [targetBytes] at rows
  have empty : target.relocs.toList = [] := by kernel_rfl
  rw [rows.rows,List.map_eq_nil_iff] at empty
  exact ⟨t,slot,idx,rows,empty⟩

/-- For any live lookup the definition's ELF section and value give
exactly the place returned by the scan. The symbol numbers are local
to their respective files. -/
theorem correspondence {i n : Nat} {x : Atom} {r : Reloc} (use : Use i x n r) :
    ∃ f g s t u v,
      DriverPCNumber.Direct files program x.file src a f ∧
      DriverPCNumber.Direct files program 1 dst SystemExample.b g ∧
      f.sections[x.data.index]? = some s ∧ g.sections[1]? = some t ∧
      Ordered first f s (Slots.source scanInput x) ∧ Ordered LinkShared.second g t target ∧
      (rowOffsets f s)[n]? = some 168 ∧ rowOffsets g t = [] ∧ Field first 168 ∧
      r = decode first 168 ∧ r.offset + 4 ≤ s.size ∧ s.start + r.offset = 67 ∧
      number first 67 4 = 0 ∧
      f.symbols[r.symbol]? = some u ∧ g.symbols[1]? = some v ∧
      CoreLink.ofLetters u.name = "f" ∧ CoreLink.ofLetters v.name = "f" ∧
      Short.placed u.sect = .undefined ∧ Short.placed v.sect = .inside t.index ∧
      t.index = target.index ∧ v.value < target.data.size ∧
      scanInput.atoms[3]? = some ⟨1,target⟩ ∧
      scanInput.plan.place (scanInput.link.key x.file r.symbol) = .inside 1 t.index v.value ∧
      Slots.serves scanInput {} DriverNoSlotPC.unchanged x n = true := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := use_iff.mp use
  obtain ⟨f,g,h,d,_,_,_,dstAt,_,place,serves,_⟩ := witness
  obtain ⟨s,hs,_,rows,offsets,field,decoded,fits,start,zero⟩ := sourceRows h
  obtain ⟨t,ht,idx,other,empty⟩ := targetRows d
  obtain ⟨_,_,u,v,_,_,_,_,hu,hv,_,_,un,vn,us,vs⟩ := DriverPCNumber.Examples.symbols h d
  have value : v.value = 0 := by
    have same := d.selected.retained.decoded.symbols 1 v hv (by decide)
    exact same.2.2.2.2.1.symm.trans (by kernel_rfl)
  have original : Slots.source scanInput ⟨0,code⟩ = code := by kernel_rfl
  have sec : code.index = 1 := by kernel_rfl
  refine ⟨f,g,s,t,u,v,h,d,?_,ht,?_,other,?_,empty,field,decoded,fits,start,zero,
    hu,hv,un,vn,us,?_,?_,?_,dstAt,?_,serves⟩
  · change f.sections[code.index]? = some s
    rw [sec,hs]
  · rw [original]; exact rows
  · rw [offsets]; rfl
  · rw [idx]; exact vs
  · rw [idx]; kernel_rfl
  · rw [value]; decide +kernel
  · rw [idx,value]; exact place

open DriverRouteEvidence.Witness (args)

/-- Closed nonvacuity on the actual GNU command and the actual record. -/
theorem positive :
    DriverGnuDomain.Domain files args ∧ AsksSystemFor DriverGnuDomain.inv files args program ∧
    Use 0 ⟨0,code⟩ 0 (decode first 168) ∧
    scanInput.atoms[3]? = some ⟨1,target⟩ ∧
    scanInput.plan.place (scanInput.link.key 0 (decode first 168).symbol) =
      .inside 1 target.index 0 ∧
    Slots.Enough scanInput {} DriverNoSlotPC.unchanged (fun _ => true) := by
  obtain ⟨member,ask,_⟩ := DriverGnuDomain.positive
  have live : Use 0 ⟨0,code⟩ 0 pc32 := use_iff.mpr ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨_,h⟩ := DriverPCNumber.Examples.sourceRead
  obtain ⟨_,_,_,_,_,_,decoded,_⟩ := sourceRows h
  rw [← decoded]
  obtain ⟨slot,place⟩ := (target_iff (j := 3) (y := ⟨1,target⟩) (k := 0) live).mpr ⟨rfl,rfl,rfl⟩
  exact ⟨member,ask,live,slot,place,DriverLivePcWitness.emptySlots⟩

/-- Conversely, start with any physical record for a loaded section
of either selected object. No regularity or scan premise is needed. -/
theorem fromRecord {i j n p : Nat} {o raw : ObjectFile} {f : FileInfo}
    {s : Objects.Section} {d : SystemLink.Contribution}
    (h : DriverPCNumber.Direct files program i o raw f)
    (sec : o.sections[j]? = some d) (loadedSection : d.alloc = true ∨ d.kind = 7)
    (entry : f.sections[j]? = some s) (record : (rowOffsets f s)[n]? = some p) :
    i = 0 ∧ j = 1 ∧ n = 0 ∧ p = 168 ∧ Field o.bytes p ∧
    Use 0 ⟨i,d⟩ n (decode o.bytes p) := by
  have reg : DriverGnuDomain.regular o.bytes = true := by
    have mem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? h.slot)
    have pair : program.link.source.files = #[src,dst] := by kernel_rfl
    rw [pair] at mem
    have either : o = src ∨ o = dst := by simpa using mem
    rcases either with rfl | rfl
    · rw [sourceBytes]; exact DriverGnuDomain.caller
    · rw [targetBytes]; exact DriverGnuDomain.callee
  obtain ⟨t,slot,_,rows⟩ := DriverDomainRela.selected reg h.selected sec loadedSection
  have sameSection := Option.some.inj (slot.symm.trans entry)
  subst t
  have row : d.relocs[n]? = some (decode o.bytes p) := by
    rw [← Array.getElem?_toList,rows.rows,List.getElem?_map,record]
    rfl
  have key := DriverPCNumber.numbered_mem h.slot sec row
  rw [DriverPCNumber.Examples.allRows] at key
  have eq := List.mem_singleton.mp key
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rel⟩ := eq
  have obj := Option.some.inj (h.slot.symm.trans DriverPCNumber.Examples.srcAt)
  subst o
  have same := Option.some.inj (sec.symm.trans sourceCode)
  subst d
  obtain ⟨_,direct⟩ := DriverPCNumber.Examples.sourceRead
  have info := Except.ok.inj (direct.selected.old.symm.trans h.selected.old)
  obtain ⟨u,hu,_,_,offsets,_⟩ := sourceRows direct
  rw [info] at hu offsets
  rw [Option.some.inj (hu.symm.trans entry)] at offsets
  have field := rows.fields p (List.mem_iff_getElem?.mpr ⟨0,record⟩)
  rw [offsets,List.getElem?_cons_zero] at record
  exact ⟨rfl,rfl,rfl,(Option.some.inj record).symm,field,use_iff.mpr ⟨rfl,rfl,rfl,rel⟩⟩

/-- Changing only the symbol byte preserves PC32 but cannot witness
the original command's scan, even at a different atom or index. -/
theorem wrongSymbol :
    (decode (first.set! 180 1) 168).code = 2 ∧
    ∀ i x n, ¬ Use i x n (decode (first.set! 180 1) 168) := by
  refine ⟨by decide +kernel,?_⟩
  intro i x n use
  have eq := (use_iff.mp use).2.2.2
  exact absurd (congrArg Reloc.symbol eq) (by decide +kernel)

#print axioms fromRecord
#print axioms wrongSymbol
#print axioms use_iff
#print axioms target_iff
#print axioms sourceRows
#print axioms targetRows
#print axioms correspondence
#print axioms positive
end LinkReference.Equivalence.DriverLivePair
