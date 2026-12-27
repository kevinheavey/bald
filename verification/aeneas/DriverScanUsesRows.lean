import DriverResolvedStrong
import CoreLinkSplit

/-! Extract the two symbol records by input position. The undefined
reference and its provider need not be in the same object. -/
namespace LinkReference.Equivalence.DriverScanUses
open Aeneas Aeneas.Std
open BaldStage (Binding Parsed Match)
open DriverResolvedStrong
open Relr.Elf.Objects (FileInfo)
open bald_resolve_walk (called rowOf rowOf_look called_small reading)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {δ ω σ : Type} [bald_output_apply_types.Foreign σ] [bald_resolve_assign.Foreign δ] [bald_resolve_walk.Foreign ω]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := δ) → List Nat}
  {inputs : bald_resolve_walk.Inputs (σ := ω)} {on : Nat → bald_resolve_walk.Contents}
  {infos : Nat → FileInfo} {route : List Nat → Nat}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ω) → List Nat}
  {shown : Nat → Nat → Option (BindFinish.Walk.Global (σ := ω))}
  {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ}
  {fs : Array SystemLink.ObjectFile} {a i f j : Nat} {y : Relr.Elf.Objects.Symbol}

/-- Read a nonlocal symbol through the walk's object and the carried
object. In particular XINDEX cannot encode SHN_UNDEF on this path. -/
theorem record {sh} (d : DirectRows inputs sh infos us m raw fs)
    (valid : a < fs.size) (use : (infos a).symbols[i]? = some y)
    (global : y.binding ≠ 0) :
    ∃ u x, us[a]? = some u ∧ u.file.symbols.val[i]? = some x ∧
      x.st_info.val = y.info ∧ (x.st_shndx = 0#u16 ↔ y.sect = 0) ∧ 64 ∉ y.name := by
  have slot : m.slots[a]? = some a := by
    rw [d.slots,List.getElem?_range (by rw [← d.length,← d.rows.size]; exact valid)]
  have inside : a < inputs.files.val.length := d.size ▸ valid
  obtain ⟨u,_,_,parsed,_,_,few,one⟩ := d.together.file _ _ _ slot (List.getElem?_eq_getElem inside)
  obtain ⟨x,row,same⟩ := reading one.reads one.carried use
  have hit : (i,y) ∈ called (infos a) (LinkObjects.key y.name) :=
    List.mem_filter.mpr ⟨List.mk_mem_indexed_iff_getElem?.mpr (by rwa [Array.getElem?_toList]),by simp [global]⟩
  have file := one.same (a := a) (k := LinkObjects.key y.name) (row := rowOf m.slots infos m.symbol)
    (fun _ _ h => rowOf_look (lt_of_lt_of_le inside d.together.few) (called_small few h) slot)
  refine ⟨u,bald_resolve_walk.sym x,parsed,?_,same.info,?_,one.unversioned.1 _ _ ⟨use,global⟩⟩
  · rw [one.carried.symbols,List.getElem?_map,row]; rfl
  · have zero := file.shndx _ _ hit
    simp only [bald_resolve_walk.look,row,Option.getD_some] at zero
    rw [UScalar.eq_equiv]
    exact zero

open private aux from CoreLinkSplit in
theorem unversioned (small : ∀ c ∈ y.name, c < 256) (no : 64 ∉ y.name) :
    SystemLink.referenceName (CoreLink.ofLetters y.name) = CoreLink.ofLetters y.name := by
  let n := CoreLink.ofLetters y.name
  have absent : '@' ∉ n.toList := by
    intro mem
    have h : 64 ∈ CoreLink.letters n := List.mem_map.mpr ⟨_,mem,rfl⟩
    rw [show CoreLink.letters n = y.name from CoreLink.letters_exact small] at h
    exact no h
  have split_ : n.splitOn "@" = [n] := by
    rw [String.splitOn,ite_eq_right (by decide)]
    exact aux n "@" '@' rfl (by decide) absent 0
  change SystemLink.referenceName n = n
  rw [SystemLink.referenceName,SystemLink.splitVersion,split_]

/-- Output of resolution at this use, and the provider's type byte.
Membership in the finished table comes from Run.cover, never from a
global-ID assumption. GNU boundary overwrites are not section targets. -/
theorem walked (run : Run spell inputs on infos route read shown raw us m b fs)
    (valid : a < fs.size) (use : (infos a).symbols[i]? = some y) (global : y.binding ≠ 0)
    (free : CoreLink.ofLetters y.name ∉ SystemLink.Resolved.assignedNames)
    (strong : DriverStrongHome.Strong fs (CoreLink.ofLetters y.name) f j)
    (unique : ∀ g k, DriverStrongHome.Strong fs (CoreLink.ofLetters y.name) g k → g = f ∧ k = j) :
    ∃ x s u z, b.of us a i = some x ∧ x.def = .Section s ∧ s.file.val = f ∧ s.sym.val = j ∧
      us[f]? = some u ∧ u.file.symbols.val[j]? = some z ∧
      z.st_info.val % 16 = fs[f]!.symbols[j]!.kind := by
  have d := run.direct 0 (by decide)
  have occ := run.occurs 0 (by decide)
  obtain ⟨v,row,one,defn,_,sp,_⟩ := d.rows.provider strong
  have small := occ.bytes _ _ _ (d.size ▸ valid) use
  have eq := congrArg CoreLink.letters sp
  rw [CoreLink.letters_exact small,CoreLink.letters_exact (occ.bytes _ _ _ (d.size ▸ strong.file) row)] at eq
  rw [sp] at unique
  obtain ⟨x,hit,_,_,_,src⟩ := run.cover strong.file row one defn unique valid use global eq
  rw [← eq] at src
  obtain ⟨_,s,sec,hf,hj⟩ := src.resolve_left (fun h => free ((image small).mp h.1))
  have nonlocal_ : v.binding ≠ 0 := by rw [one]; decide
  obtain ⟨u,z,file,atZ,info,_⟩ := record d strong.file row nonlocal_
  obtain ⟨_,_,_,_,read_,x86,old,copy⟩ := d.rows.reads f strong.file
  have pos := (d.rows.plain f strong.file j _ row nonlocal_).1
  have kind := ((SystemLink.Reader.retained read_ x86 old).decoded.symbols _ _ row pos).2.2.1
  refine ⟨x,s,u,z,hit,sec,hf,hj,file,atZ,?_⟩
  rw [copy,kind,info]; rfl

#print axioms record
#print axioms unversioned
#print axioms walked
end LinkReference.Equivalence.DriverScanUses
