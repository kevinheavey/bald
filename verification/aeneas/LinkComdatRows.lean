import LinkComdatMask
import LinkReferenceGroups
import LinkTargetPhysical

/-! Recover the section count and member numbers for each selected
object. Each id in a group belongs to one file, so indexing the Rust
mask by a checked 32-bit section number cannot alias another file's section. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.Comdat
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def width (r : Request) (file : Nat) : Option Nat := do
  let ms ← r.members.toOption
  let b ← (r.regular ++ ms)[file]?
  let f ← (readInfoAs 8 1 b).toOption
  return f.sections.size

def numberOf (id : Nat) : Member := scalar (id % LinkIndex.stride)

theorem number_ok (id : Nat) (small : id % LinkIndex.stride < 2^32) : (numberOf id).val = id % LinkIndex.stride := by
  change (BitVec.ofNat 32 (id % LinkIndex.stride)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

def block (g : Group) (fit : g.sections.length ≤ Std.Usize.max) : Slice Member :=
  Slice.from (g.sections.map numberOf) (by simpa using fit)

def Valid (r : Request) (g : Group) :=
  g.sections.length ≤ Std.Usize.max ∧
    ∃ file n, width r file = some n ∧ n ≤ Std.Usize.max ∧ n ≤ 2^32 ∧
      ∀ id ∈ g.sections, id / LinkIndex.stride = file ∧ id % LinkIndex.stride < n

theorem valid {r : Request} {j : Job} (ready : prepare r = .ok j) (host : Binding.InMemory r)
    {g : Group} (mem : g ∈ (select j.source.input).flatMap Object.groups) :
    Valid r g := by
  obtain ⟨ms,archive,inputs⟩ := input_declarations ready
  have trace := (select_exact j.source.input _).mp rfl
  obtain ⟨file,b,f,sec,slot,read,table,_,row⟩ := inputs.group trace mem
  obtain ⟨_,_,_,_,extent,_,_,length,members⟩ := id row
  have limit := host ms archive b (List.mem_iff_getElem?.mpr ⟨file,slot⟩)
  have small := table.2.1
  have room : 2^32 - 1 ≤ Std.Usize.max := by agrind
  refine ⟨by omega,file,f.sections.size,?_,by omega,by omega,?_⟩
  · simp [width,Except.toOption,archive,slot,read]
  intro sid m
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨_,value,_,index⟩ := members i sid hit
  unfold LinkIndex.stride at *
  omega

abbrev Masks := Nat → Option Mask

def Sized (r : Request) (t : Masks) :=
  ∀ file m, t file = some m → width r file = some m.val.length

def lost (t : Masks) (id : Nat) : Bool :=
  ((t (id / LinkIndex.stride)).bind fun m => m.val[id % LinkIndex.stride]?).getD false

def emptyMask (n : Nat) (small : n ≤ Std.Usize.max) : Mask :=
  Slice.from (List.replicate n false) (by simpa using small)

def put (t : Masks) (file : Nat) (m : Mask) : Masks :=
  fun i => if i = file then some m else t i

/-- Materialize the mask only for a file with a losing group. -/
def add (r : Request) (t : Masks) (g : Group) : Result Masks :=
  match g.sections.head? with
  | none => ok t
  | some first =>
    let file := first / LinkIndex.stride
    match width r file with
    | none => fail .panic
    | some n =>
      if fits : n ≤ Std.Usize.max then
        if len : g.sections.length ≤ Std.Usize.max then do
          let m := (t file).getD (emptyMask n fits)
          let (good,u) ← ComdatMask.mark_members m (block g len)
          if good then ok (put t file u) else fail .panic
        else fail .panic
      else fail .panic

private theorem empty (n : Nat) (small : n ≤ Std.Usize.max) (k : Nat) :
    ¬ Contains (emptyMask n small) k := by
  by_cases hit : k < n <;> simp [Contains,emptyMask,hit]

private theorem sized {r : Request} {t : Masks} (ok : Sized r t)
    {file n : Nat} (read : width r file = some n) {u : Mask} (len : u.val.length = n) :
    Sized r (put t file u) := by
  intro i m h
  by_cases eq : i = file
  · subst i
    simp [put] at h
    subst m
    exact len.symm ▸ read
  · exact ok i m (by simpa [put,eq] using h)

theorem added {r : Request} {t : Masks} (ok : Sized r t) {g : Group} (row : Valid r g) :
    ∃ u, add r t g = Result.ok u ∧ Sized r u ∧
      ∀ id, lost u id ↔ lost t id ∨ id ∈ g.sections := by
  obtain ⟨fit,file,n,read,small,limit,within⟩ := row
  have exactNumber : ∀ id ∈ g.sections, (numberOf id).val = id % LinkIndex.stride :=
    fun id h => number_ok id (Nat.lt_of_lt_of_le (within id h).2 limit)
  cases parts : g.sections.head? with
  | none =>
    have nil : g.sections = [] := by simpa using parts
    exact ⟨t,by rw [add,parts],ok,by simp [nil]⟩
  | some first =>
    have member : first ∈ g.sections := List.mem_of_mem_head? parts
    have owner := (within first member).1
    let m := (t file).getD (emptyMask n small)
    have size : m.val.length = n := by
      cases h : t file with
      | none => simp [m,h,emptyMask]
      | some old => simpa [m,h] using Option.some.inj ((ok file old h).symm.trans read)
    have bound : ∀ x ∈ (block g fit).val, x.val < m.val.length := by
      simp only [block,Slice.from_val,List.forall_mem_map,size]
      exact fun id h => (exactNumber id h).symm ▸ (within id h).2
    obtain ⟨u,run,len,bits⟩ := success m _ bound
    refine ⟨put t file u,?_,sized ok read (len.trans size),?_⟩
    · simp only [add,parts,owner,read,dite_eq_left small,dite_eq_left fit]
      rw [run,bind_ok]
      rfl
    intro sid
    by_cases same : sid / LinkIndex.stride = file
    · have mem : sid % LinkIndex.stride ∈ (block g fit).val.map UScalar.val ↔ sid ∈ g.sections := by
        simp only [block,Slice.from_val,List.map_map,Function.comp_def,List.mem_map]
        constructor
        · rintro ⟨id,hit,eq⟩
          have := (within id hit).1
          rw [exactNumber id hit] at eq
          have : sid = id := by
            rw [← Nat.mod_add_div sid LinkIndex.stride, ← Nat.mod_add_div id LinkIndex.stride,eq,same,this]
          exact this.symm ▸ hit
        · exact fun hit => ⟨sid,hit,exactNumber sid hit⟩
      have old : Contains m (sid % LinkIndex.stride) ↔ lost t sid := by
        unfold lost
        rw [same]
        cases h : t file with
        | none => simp [m,h,empty]
        | some prev =>
          cases val : prev.val[sid % LinkIndex.stride]? <;> simp [m,h,Contains,val]
      have result := bits (sid % LinkIndex.stride)
      rw [mem,old] at result
      rw [← result]
      simp only [lost,put,same,ite_true,Option.bind_some,Contains]
      cases u.val[sid % LinkIndex.stride]? <;> simp
    · have no : sid ∉ g.sections := fun h => same (within sid h).1
      simp [lost,put,same,no]

end LinkReference.Comdat
