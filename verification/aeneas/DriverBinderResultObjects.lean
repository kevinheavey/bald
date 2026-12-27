import DriverBinderResultWalk
import BindDefinition

/-! Use the same Together witness and ordinary global section bound as
DriverResolvedStrong.DirectRows. Either require global-suffix numbering or
rule out the two reference COMMON encodings on local symbols. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk.DriverBinderResult
open Relr.Elf.Objects (FileInfo)
variable {ω α T : Type} [Foreign ω] [bald_output_apply_types.Foreign α]
  {inputs : Inputs (σ := ω)} {on : Contents} {us : List (BaldStage.Parsed α)}
  {m : BaldStage.Match} {held : List ByteArray} {infos : Nat → FileInfo}
  {inst : Table (σ := ω) T}

private theorem atIndex {A : Type} {s : Slice A} {i : Std.Usize} {x : A}
    (read : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  by_cases inside : i.val < s.val.length
  · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec s i inside)
    have eq : x = y := by simpa using read.symm.trans run
    rw [eq,is,List.getElem?_eq_getElem inside]
  · simp [Slice.index_usize,inside] at read

/-- A raw SHN_COMMON encountered by the walker can come from either
reference section encoding. SHN_XINDEX cannot trigger that test. -/
private theorem special {v : bald_input_types.ObjectFile (σ := ω)} {u : BaldStage.Parsed α}
    {old new : ByteArray} {info after : FileInfo} {place symbol idx lost mask leaves}
    (one : OneObject v u old new info after place symbol idx lost mask leaves)
    {i : Nat} {x} (atX : v.symbols.val[i]? = some x) (common : x.st_shndx.val = 0xfff2) :
    ∃ z, info.symbols[i]? = some z ∧
      (z.sect = LinkIndex.inputCommon ∨ z.sect = LinkIndex.inputLargeCommon) := by
  have small : i < info.symbols.size := by
    rw [← one.reads.symbols.1,one.carried.symbols,List.length_map]
    exact (List.getElem?_eq_some_iff.mp atX).1
  have atZ := Array.getElem?_eq_getElem small
  obtain ⟨_,atY,row⟩ := reading one.reads one.carried atZ
  cases Option.some.inj (atY.symm.trans atX)
  refine ⟨_,atZ,?_⟩
  rcases placed one.carried atY row with ⟨eq,_⟩ | ⟨_,_,_,h | ⟨h,_⟩⟩ | ⟨lt,_⟩
  · omega
  · left; unfold LinkIndex.inputCommon; omega
  · exact .inr h
  · omega

variable (same : Together inputs on us m held [] infos infos)
  (plain : ∀ f < inputs.files.val.length, ∀ j : Nat, ∀ z, (infos f).symbols[j]? = some z →
    z.binding ≠ 0 → z.sect < 0xff00)

include same plain

/-- A table-number condition on the input indices, independent of
selection, prevailing definition and final COMMON flag. The ordinary
bound is the last projection of Rows.plain. -/
theorem numberedOfRows
    (ordered : ∀ f < inputs.files.val.length, LinkObjects.orderedBindings (infos f) = true)
    (suffix : ∀ (file : Std.Usize) u, us[file.val]? = some u →
      ∀ t a occ t', inst.number t file a = ok (occ,t') → u.file.first_global.val ≤ occ.symbol.val) :
    Numbered inst inputs := by
  intro file f read t a occ t' numbered x got
  have atFile := atIndex read
  have lt := (List.getElem?_eq_some_iff.mp atFile).1
  have slot : file.val < m.slots.length := by rw [same.length]; exact lt
  obtain ⟨u,_,_,atU,_,_,_,one⟩ := same.file file.val _ _ (List.getElem?_eq_getElem slot) atFile
  have atX := atIndex got
  intro common
  obtain ⟨z,atZ,which⟩ := special one atX common
  have glob := (one.reads.globals (ordered file.val lt) _ _ atZ).not.mpr
    (Nat.not_lt.mpr (suffix file u atU t a occ t' numbered))
  have low := plain _ lt _ _ atZ glob
  unfold LinkIndex.inputCommon LinkIndex.inputLargeCommon at which
  omega

/-- A file-level alternative without any table invariant. Locals can be
absolute or use extended indices. Only the two COMMON encodings matter. -/
theorem allRows (locals : ∀ f < inputs.files.val.length, ∀ j : Nat, ∀ z,
    (infos f).symbols[j]? = some z → z.binding = 0 →
    z.sect ≠ LinkIndex.inputCommon ∧ z.sect ≠ LinkIndex.inputLargeCommon) :
    NoCommon inputs := by
  intro v hv x hx common
  obtain ⟨i,atV⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨j,atX⟩ := List.mem_iff_getElem?.mp hx
  have lt := (List.getElem?_eq_some_iff.mp atV).1
  have slot : i < m.slots.length := by rw [same.length]; exact lt
  obtain ⟨_,_,_,_,_,_,_,one⟩ := same.file i _ _ (List.getElem?_eq_getElem slot) atV
  obtain ⟨z,atZ,which⟩ := special one atX common
  by_cases localRow : z.binding = 0
  · obtain ⟨h,k⟩ := locals i lt j z atZ localRow
    exact which.elim h k
  have low := plain i lt j z atZ localRow
  unfold LinkIndex.inputCommon LinkIndex.inputLargeCommon at which
  omega

#print axioms allRows
#print axioms numberedOfRows
end bald_resolve_walk.DriverBinderResult
