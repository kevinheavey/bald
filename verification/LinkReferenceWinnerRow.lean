import LinkReferenceLocal

/-! Recover the physical file and symbol number of a selected definition.
Equal rows may occur more than once. The first matching row has the same
value, size, section and type, the fields needed for address assignment. -/
namespace LinkReference
open LinkObjects LinkLayout LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Winning

structure Row where
  file : Nat
  bytes : ByteArray
  obj : FileInfo
  index : Nat

/-- Script assignments and allocated COMMON storage have no single
ordinary defining symbol. A file-qualified SHN_ABS row is physical. -/
def physical (d : Defn) : Bool :=
  d.sectionId != 0 && d.sectionId % LinkIndex.stride != inputCommon

private def matchesRow (f : FileInfo) (d : Defn) (i : Nat) :=
  f.symbols[i]?.any fun s =>
    decide (s.sect = d.sectionId % LinkIndex.stride ∧ fromSymbol (d.sectionId / LinkIndex.stride) i s = d)

private def slot (f : FileInfo) (d : Defn) :=
  (List.range (min f.symbols.size (2^32))).find? (matchesRow f d)

def locate (r : Request) (d : Defn) : Option Row := do
  let ms ← r.members.toOption
  let idx := d.sectionId / LinkIndex.stride
  let b ← (r.regular ++ ms)[idx]?
  let f ← (readInfoAs 8 1 b).toOption
  let i ← slot f d
  return ⟨idx,b,f,i⟩

private theorem finds {f : FileInfo} {d : Defn} {n : Nat} {s : Objects.Symbol}
    (row : f.symbols[n]? = some s) (small : n < 2^32)
    (sect : s.sect = d.sectionId % LinkIndex.stride)
    (same : fromSymbol (d.sectionId / LinkIndex.stride) n s = d) :
    ∃ i t, slot f d = some i ∧ f.symbols[i]? = some t ∧ i < 2^32 ∧
      t.sect = s.sect ∧ fromSymbol (d.sectionId / LinkIndex.stride) i t = d := by
  unfold slot
  cases h : List.find? _ _ with
  | none =>
    have mem := List.mem_range.mpr (Nat.lt_min.mpr ⟨(Array.getElem?_eq_some_iff.mp row).choose,small⟩)
    exact (List.find?_eq_none.mp h n mem (by simp [matchesRow,row,sect,same])).elim
  | some i =>
    have test := List.find?_some h
    have bound := (Nat.lt_min.mp (List.mem_range.mp (List.mem_of_find?_eq_some h))).2
    unfold matchesRow at test
    cases atRow : f.symbols[i]? with
    | none => simp [atRow] at test
    | some t =>
      simp only [atRow,Option.any_some,decide_eq_true_eq] at test
      exact ⟨i,t,rfl,atRow,bound,test.1.trans sect.symm,test.2⟩

/-- An ordinary winner always identifies an ELF symbol, including
when no relocation uses it. The choice depends only on the inputs. -/
theorem fileRow {r : Request} {j : Job} {k : Nat} {d : Defn}
    (ok : prepare r = .ok j) (win : lookup j.source.input k = some d) (raw : physical d) :
    ∃ ms idx b f i t, r.members = .ok ms ∧ (r.regular ++ ms)[idx]? = some b ∧
      readInfoAs 8 1 b = .ok f ∧ locate r d = some ⟨idx,b,f,i⟩ ∧
      f.symbols[i]? = some t ∧ i < 2^32 ∧ fromSymbol idx i t = d ∧ t.kind ≤ 3 ∧
      defines f t ∧ (t.sect = inputAbs ∨ ∃ sec, f.sections[t.sect]? = some sec ∧
        t.value + t.size ≤ sec.size) := by
  obtain ⟨rfl,origin⟩ := winner_origin ok win
  rcases origin with ⟨x,_,rfl⟩ | ⟨ms,archive,idx,b,f,n,s,member,read,_,row,small,defn,bounds,allocated,rfl⟩ |
      ⟨c,_,rfl⟩
  · simp [physical,Assignment.defn] at raw
  · have regular := regular_section (tables read) (sym := s) allocated
    have kind := (bounds.2 defn).2.1.ordinary regular
    have inside : s.sect < LinkIndex.stride := by
      unfold LinkIndex.stride
      rcases allocated with abs | ⟨_,atSec,_,_⟩
      · rw [abs]; decide
      · have lt := Nat.lt_trans (Array.getElem?_eq_some_iff.mp atSec).choose (tables read).2.1
        omega
    let d := fromSymbol idx n s
    have part : s.sect = d.sectionId % LinkIndex.stride := (LinkIndex.split (i := idx) inside).2.symm
    have index : d.sectionId / LinkIndex.stride = idx := (LinkIndex.split (i := idx) inside).1
    obtain ⟨i,t,hit,slot,fit,sect,same⟩ := finds row small part (by rw [index])
    rw [index] at same
    have value : t.value = s.value := congrArg Defn.value same
    have size : t.size = s.size := congrArg Defn.size same
    have ty : t.kind = s.kind := by
      simpa [d,fromSymbol,sect,regular] using congrArg Defn.kind same
    have bind : t.binding = s.binding := congrArg Defn.binding same
    refine ⟨ms,idx,b,f,i,t,archive,member,read,?_,slot,fit,same,ty ▸ kind,?_,?_⟩
    · change locate r d = _
      simp [locate,Except.toOption,archive,index,member,read,hit]
    · simpa only [defines,sect,bind,ty] using defn
    · rw [sect,value,size]
      exact allocated.imp_right fun ⟨sec,h,_,size⟩ => ⟨sec,h,size⟩
  · simp only [physical,Common.defn,Bool.and_eq_true,bne_iff_ne] at raw
    exact (raw.2 (LinkIndex.split (by decide : inputCommon < LinkIndex.stride)).2).elim

/-- Recover a physical row for any live, file-backed winner. The bounds
are on the address of the definition, even for a size-only use. -/
theorem found {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site} {k : Nat} {d : Defn}
    (ok : prepare r = .ok j) (file : Implements j l out)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (win : lookup j.source.input k = some d) (raw : physical d) :
    ∃ ms idx b f i t, r.members = .ok ms ∧ (r.regular ++ ms)[idx]? = some b ∧
      readInfoAs 8 1 b = .ok f ∧ locate r d = some ⟨idx,b,f,i⟩ ∧
      f.symbols[i]? = some t ∧ i < 2^32 ∧ fromSymbol idx i t = d ∧ t.kind ≤ 3 ∧
      ((t.sect = inputAbs ∧ target l d = t.value) ∨
       (0 < t.sect ∧ t.sect < f.sections.size ∧ target l d + t.size < 2^47)) := by
  obtain ⟨ms,idx,b,f,i,t,archive,member,read,hit,row,fit,same,kind,defn,bounds⟩ :=
    fileRow ok win raw
  obtain ⟨rfl,_⟩ := winner_origin ok win
  subst d
  exact ⟨ms,idx,b,f,i,t,archive,member,read,hit,row,fit,rfl,kind,
    symbol_address ok file archive member read row defn kind bounds live named win⟩

end Winning
end LinkReference
