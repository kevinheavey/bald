import BindLeavesParts
import LinkReferenceSteady

/-! Omitted section numbers for direct objects in input order. The bits come from the
winner walk. In particular we never decide membership by asking whether a part exists. -/
namespace BindLeaves
open LinkObjects LinkReference LinkResolve Relr.Elf.Objects
set_option maxRecDepth 8192

/-- One row per file, one bit per input section. Never let a section carry into another slot. -/
def omitted (bits : List (List Bool)) : List Nat :=
  bits.indexed.flatMap fun (a,row) =>
    row.indexed.filterMap fun (k,bit) => if k < 2^32 ∧ bit then some (k + LinkIndex.stride * a) else none

theorem membership {bits : List (List Bool)} {a k : Nat} (small : k < LinkIndex.stride) :
    (omitted bits).contains (k + LinkIndex.stride * a) = true ↔
      k < 2^32 ∧ ∃ row, bits[a]? = some row ∧ row[k]? = some true := by
  rw [List.contains_iff_mem,omitted,List.mem_flatMap]
  constructor
  · rintro ⟨⟨j,row⟩,file,mem⟩
    obtain ⟨⟨l,b⟩,at_,eq⟩ := List.mem_filterMap.mp mem
    dsimp only at eq
    split at eq
    · rename_i h
      obtain ⟨rfl,rfl⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) small).mp (Option.some.inj eq)
      exact ⟨h.1,row,List.mk_mem_indexed_iff_getElem?.mp file,h.2 ▸ List.mk_mem_indexed_iff_getElem?.mp at_⟩
    · cases eq
  · rintro ⟨low,row,file,at_⟩
    exact ⟨(a,row),List.mk_mem_indexed_iff_getElem?.mpr file,List.mem_filterMap.mpr
      ⟨(k,true),List.mk_mem_indexed_iff_getElem?.mpr at_,by simp [low]⟩⟩

/-- Header correspondence only. There is no condition on winners, parts or missing rows.
Local definitions can occur in `unmasked` too, so include their sections. -/
structure Direct (bits : List (List Bool)) (reg : List ByteArray) : Prop where
  home : ∀ (a : Nat) b f, reg[a]? = some b → readInfoAs 8 1 b = .ok f →
    ∀ (n : Nat) x, f.symbols[n]? = some x → x.sect ≠ 0 → x.sect < 2^32 →
      ∃ s row, f.sections[x.sect]? = some s ∧ Ordinary s ∧ bits[a]? = some row ∧
        row[x.sect]? = some (excluded s)

/-- No dropped followers. Owners may have owners of their own. -/
def Owners (i : Input) (ps : List Part) : Prop :=
  ∀ p ∈ ps, ∀ id, p.block.linkOrder = some id → id ∉ discarded i ∧ ∃ q ∈ ps, q.block.id = id

private theorem Owners.group {i ps} (order : Owners i ps) {id} (lost : Spared.Lost i ps id) :
    id ∈ discarded i := by
  induction lost with
  | group mem => exact mem
  | follower mp link _ ih => exact absurd ih (order _ mp _ link).1
  | orphan mp link missing =>
    obtain ⟨q,mq,eq⟩ := (order _ mp _ link).2
    exact absurd eq (missing q mq)

open private stems index_small from LinkReferenceTargets in
/-- All unmasked definitions, before choosing winners. Absolute and tentative symbols
are outside the range of physical sections. -/
theorem Direct.rows {bits reg opt mode i ps xs} (direct : Direct bits reg)
    (static : Targets.Static mode) (decoded : decodeWith reg [] opt mode = .ok (i,ps,xs))
    (plain : opt.definitions = []) (order : BindLeaves.Owners i ps)
    (d : Defn) (mem : d ∈ unmasked i) :
    (d.common.isSome = true → (omitted bits).contains d.sectionId = false) ∧
    ((omitted bits).contains d.sectionId = true ↔ Spared.Unplaced i ps d) := by
  obtain ⟨inside,kept⟩ := List.mem_filter.mp mem
  have stays : (2^32 ≤ d.sectionId % LinkIndex.stride ∨ ∃ p ∈ ps, p.block.id = d.sectionId) →
      ¬Spared.Unplaced i ps d := by
    rintro h (lost | ⟨low,_,absent_⟩)
    · exact absurd (order.group lost) (by simpa using kept)
    · rcases h with high | ⟨p,mp,eq⟩
      · omega
      · exact absent_ p mp eq
  rcases stems static decoded inside with ⟨_,m,_⟩ | ⟨a,b,f,n,x,file,read,row,_,⟨nz,rfl,_⟩,_⟩
  · simp [plain] at m
  rw [List.append_nil] at file
  change x.sect ≠ 0 at nz
  have small := index_small read row
  have id_ : (fromSymbol a n x).sectionId = x.sect + LinkIndex.stride * a := rfl
  rw [id_,membership small]
  by_cases low : x.sect < 2^32
  · obtain ⟨s,r,at_,ordinary,slot,bit⟩ := direct.home a b f file read n x row nz low
    have idx := Edited.read_sections read at_
    have here : s ∈ f.sections.toList := List.mem_iff_getElem?.mpr ⟨_,by rw [Array.getElem?_toList]; exact at_⟩
    have away := absent static decoded file read here (by omega) ordinary
    rw [idx] at away
    refine ⟨by simp [fromSymbol,LinkIndex.physical low],?_⟩
    simp [low,slot,bit]
    constructor
    · intro gone
      exact .inr ⟨by rw [id_,(LinkIndex.split small).2]; exact low,by rw [id_]; omega,away.mp gone⟩
    · intro missing
      apply away.mpr
      exact fun p mp eq => stays (.inr ⟨p,mp,eq⟩) missing
  · have high : 2^32 ≤ (fromSymbol a n x).sectionId % LinkIndex.stride := by
      rw [id_,(LinkIndex.split small).2]; omega
    have no : (omitted bits).contains (x.sect + LinkIndex.stride * a) = false := by
      rw [← Bool.not_eq_true,membership small]; exact fun h => low h.1
    exact ⟨fun _ => no,iff_of_false (fun h => low h.1) (stays (.inl high))⟩

#print axioms membership
#print axioms Direct.rows
end BindLeaves
