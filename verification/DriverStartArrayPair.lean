import DriverStaticTableJoin
import DriverStartupWords
import DynOrderSort
import SystemLinkMeaningOwn

/-! Static ELF64. Use the priority sort from SystemLink.collect and recover the
reader's parts from the base map. The input traversal must respect file order. -/
namespace SystemLink.Meaning.DriverStartArrayPair
open DriverCtorOrder LinkReference.Equivalence

def rank (c : Case) (i : Nat) := priority c.program.atoms[i]!.data.name

def ordered (c : Case) (name : String) :=
  (inputs c name).mergeSort fun i j => decide (rank c i ≤ rank c j)

def part (c : Case) (i : Nat) : DriverCtorOrder.Part := (i,(address c i).getD 0)

variable {c : Case} {name : String} {a z : Nat} {b : ByteArray}

/-- Equal priorities retain input order, including distinct spellings. -/
theorem stable (files : (inputs c name).Pairwise fun i j =>
    c.program.atoms[i]!.file ≤ c.program.atoms[j]!.file) :
    ((ordered c name).map (part c)).Pairwise (Earlier c) := by
  let cmp := fun i j => decide (rank c i ≤ rank c j)
  have trans : ∀ i j k, cmp i j → cmp j k → cmp i k := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have sorted := List.pairwise_mergeSort trans
    (fun i j => by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; omega) (inputs c name)
  have indices : (inputs c name).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  apply List.pairwise_map.mpr
  refine List.pairwise_iff_forall_sublist.mpr fun {i j} two => ?_
  have le : rank c i ≤ rank c j :=
    of_decide_eq_true (List.pairwise_iff_forall_sublist.mp sorted two)
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact .inl lt
  let p := fun k => decide (rank c k = rank c i)
  have keep := Relr.Dynamic.Order.stable_sort (inputs c name) p cmp trans
    (by simp only [cmp,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]; intros; omega)
    (by simp only [p,cmp,decide_eq_true_eq]; intros; omega)
  have ties := (files.and indices).filter p
  rw [← keep,List.pairwise_filter] at ties
  obtain ⟨f,h⟩ := List.pairwise_iff_forall_sublist.mp ties two (by simp [p]) (by simp [p,eq])
  exact .inr ⟨eq,(Nat.lt_or_eq_of_le f).imp_right fun same => ⟨same,h⟩⟩

structure Layout (c : Case) (name : String) (a : Nat) : Prop where
  first : c.places.edge[s!"__{name}_start"]? = some a
  last : c.places.edge[s!"__{name}_end"]? = some (a + 8*(inputs c name).length)
  aligned : a % 8 = 0
  files : (inputs c name).Pairwise fun i j => c.program.atoms[i]!.file ≤ c.program.atoms[j]!.file
  shape : ∀ i ∈ inputs c name, (c.data i).size = 8 ∧ (c.data i).align = 8
  base : ∀ k (hk : k < (ordered c name).length), address c (ordered c name)[k] = some (a+8*k)

theorem Layout.placed (h : Layout c name a) :
    Placed c name ((ordered c name).map (part c)) a (a + 8*(inputs c name).length) := by
  have perm : (ordered c name).Perm (inputs c name) := List.mergeSort_perm _ _
  refine ⟨h.first,h.last,?_,?_,?_,h.aligned,?_,?_⟩
  · simpa [List.map_map,Function.comp_def,part] using perm.symm
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
    simp [part,h.base k hk]
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact h.shape i (perm.subset hi)
  · intro k hk
    rw [List.getElem_map]
    simp [part,h.base k (by simpa using hk)]
  · rw [List.length_map,perm.length_eq]

theorem Layout.covered (h : Layout c name a) : Covered c name :=
  ⟨_,_,_,h.placed,stable h.files⟩

/-- Read the actual mapped slots in ascending address order. -/
def pointers (c : Case) (a n : Nat) : List (Option Nat) :=
  (List.range n).map fun k => (c.near (a+8*k) 8).map fun off => Short.num c.bytes off 8

theorem Layout.contents (h : Layout c name a) (value : Nat → Nat)
    (stored : ∀ i ∈ inputs c name, ∀ addr, address c i = some addr →
      ∃ off, c.near addr 8 = some off ∧ Short.num c.bytes off 8 = value i) :
    pointers c a (inputs c name).length = (ordered c name).map (fun i => some (value i)) := by
  have perm : (ordered c name).Perm (inputs c name) := List.mergeSort_perm _ _
  apply List.ext_getElem
  · simp [pointers,perm.length_eq]
  intro k hk hk'
  have lt : k < (ordered c name).length := by simpa using hk'
  obtain ⟨off,mapped,word⟩ := stored _ (perm.subset (List.getElem_mem lt)) _ (h.base k lt)
  simp only [pointers,List.getElem_map,List.getElem_range,mapped,Option.map_some,word]

/-- For literal pointers the writer need only preserve the individual
input bytes. In particular the equality of the decoded lists is derived. -/
theorem Layout.copied (h : Layout c name a)
    (copy : ∀ i ∈ inputs c name, ∀ addr, address c i = some addr →
      ∃ off, c.near addr 8 = some off ∧ (c.data i).data.size = 8 ∧
        ∀ j < (c.data i).data.size, Short.byte c.bytes (off+j) = Short.byte (c.data i).data j) :
    pointers c a (inputs c name).length =
      (ordered c name).map (fun i => some (Short.num (c.data i).data 0 8)) := by
  apply h.contents (fun i => Short.num (c.data i).data 0 8)
  intro i mem addr hit
  obtain ⟨off,mapped,size,same⟩ := copy i mem addr hit
  refine ⟨off,mapped,?_⟩
  have bytes : (List.range 8).map (fun j => Short.byte c.bytes (off+j)) =
      (List.range 8).map (fun j => Short.byte (c.data i).data (0+j)) := by
    apply List.map_congr_left
    intro j hj
    rw [Nat.zero_add]
    exact same j (size.symm ▸ List.mem_range.mp hj)
  simpa only [Short.num,List.foldr_map] using
    congrArg (List.foldr (fun i v : Nat => i + 256*v) 0) bytes

structure Pair (c : Case) : Prop where
  tables : Delivers Stage.tables c
  constructors : c.startsAndStops = true
  applied : c.applied = true
  written : (c.fillable && c.bindable && c.counted && c.answerable) = true

/-- Use one read of r_info for both owners. Empty ranges need no edge lookups. -/
theorem pair (static : c.options.static = true) (opened : File.open b c.places.startup = .ok c.file)
    (range : c.places.startup = some (a,z)) (kind : Relr.Elf.number b 16 2 = 2)
    (bare : DriverNoInterpreter.NoInterp b) (count : c.places.count = 0)
    (arrays : StaticNoDynamic.EmptyArrays c ∨ DriverCtorOrder.Arrays c)
    (live : a ≠ z → c.places.edge["__rela_iplt_start"]? = some a ∧
      c.places.edge["__rela_iplt_end"]? = some z ∧ DriverStartupWords.Rows b a z) : Pair c := by
  have read := opened
  rw [range] at read
  obtain ⟨_,tags,_,empty⟩ := StaticNoDynamic.startup read
  have ctors : c.startsAndStops = true := arrays.elim (StaticNoDynamic.constructors tags)
    (DriverCtorOrder.constructors tags)
  have tables := fun rows => (DriverStaticTableJoin.tables_iff static opened range).mpr
    ⟨kind,bare,count,rows,ctors⟩
  by_cases eq : a = z
  · subst z
    have nil : c.view.entries = [] := empty rfl
    exact ⟨tables (by simp [DriverStaticTableJoin.records]),ctors,
      by simp [Case.applied,range,nil],DriverWrittenWords.empty range opened⟩
  obtain ⟨lo,hi,rows⟩ := live eq
  obtain ⟨d,_,app,words⟩ := DriverStartupWords.contents range eq opened lo hi rows
  refine ⟨tables ((DriverStaticTableJoin.reads (c := c) read).2.mp ?_),ctors,app,words⟩
  intro e mem
  obtain ⟨code,row,_⟩ := d.each e mem
  exact ⟨.inr code,row⟩

#print axioms stable
#print axioms Layout.covered
#print axioms Layout.contents
#print axioms Layout.copied
#print axioms pair
end SystemLink.Meaning.DriverStartArrayPair
