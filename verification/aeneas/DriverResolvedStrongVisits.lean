import DriverResolvedStrongWalk

/-! Invert and construct visits in the translated shard. The argument
uses the input rows, including the original ELF symbol numbers. -/
namespace DriverResolvedStrong
open Aeneas Aeneas.Std Result bald_resolve_walk
open Relr.Elf.Objects (FileInfo Symbol)
open BaldStage (Parsed Match)
open LinkObjects (key)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {ρ α : Type} [Foreign ρ] [bald_output_apply_types.Foreign α]
  {inputs : Inputs (σ := ρ)} {on : Contents} {infos : Nat → FileInfo}
  {route : List Nat → Nat} {sh : Nat} {m : Match} {us : List (Parsed α)} {raw : List ByteArray}
  {fs : Array SystemLink.ObjectFile} {f j : Nat} {z : Symbol}

structure DirectRows (inputs : Inputs (σ := ρ)) (on : Contents) (infos : Nat → FileInfo)
    (us : List (Parsed α)) (m : Match) (raw : List ByteArray) (fs : Array SystemLink.ObjectFile) : Prop where
  rows : Rows fs raw infos
  slots : m.slots = List.range us.length
  length : raw.length = us.length
  together : Together inputs on us m raw [] infos infos

theorem DirectRows.size (d : DirectRows inputs on infos us m raw fs) :
    fs.size = inputs.files.val.length := by
  rw [d.rows.size,d.length,← d.together.length,d.slots,List.length_range]

theorem DirectRows.visit (d : DirectRows inputs on infos us m raw fs)
    {v} (file : inputs.files.val[f]? = some v) {k}
    (mem : (j,z) ∈ called (infos f) k) :
    let o := look v (maskOf inputs f) (on.leaves f) f j
    (show Std.U32 from o.source.file).val = f ∧ (show Std.U32 from o.source.sym).val = j ∧
    (o.strong = true ↔ z.binding = 1 ∧ z.sect ≠ 0) := by
  have lt := (List.getElem?_eq_some_iff.mp file).1
  have idx : f < fs.size := d.size.symm ▸ lt
  have slot : m.slots[f]? = some f := by
    rw [d.slots,List.getElem?_range (by rw [← d.length,← d.rows.size]; exact idx)]
  obtain ⟨_,_,_,_,_,_,few,one⟩ := d.together.file f _ _ slot file
  have hf := lt_of_lt_of_le lt d.together.few
  have hj := called_small few mem
  have same := one.same (a := f) (k := k) (row := rowOf m.slots infos m.symbol)
    (fun _ _ m' => rowOf_look hf (called_small few m') slot)
  obtain ⟨atRow,test⟩ := List.mem_filter.mp mem
  rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at atRow
  simp only [Bool.and_eq_true,bne_iff_ne] at test
  have glob : z.binding ≠ 0 := test.1
  obtain ⟨_,bind,low⟩ := d.rows.plain f idx j z atRow glob
  obtain ⟨x,xrow,read⟩ := reading one.reads one.carried atRow
  have info : (look v (maskOf inputs f) (on.leaves f) f j).sym.st_info.val / 16 = z.binding := by
    simp only [look,xrow,Option.getD_some,Relr.Elf.Objects.Symbol.binding]
    rw [← read.info]; rfl
  have common : (look v (maskOf inputs f) (on.leaves f) f j).sym.st_shndx.val ≠ 0xfff2 := by
    simp only [look,xrow,Option.getD_some]
    rcases placed one.carried xrow read with ⟨eq,_⟩ | ⟨_,_,_,h | ⟨h,_⟩⟩ | ⟨_,h⟩
    · omega
    · omega
    · unfold LinkIndex.inputLargeCommon at h; omega
    · omega
  refine ⟨?_,?_,?_⟩
  · change (BitVec.ofNat 32 f).toNat = f
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hf]
  · change (BitVec.ofNat 32 j).toNat = j
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj]
  · simp only [Visit.strong,Visit.live,Bool.and_eq_true,bne_iff_ne,info,ne_eq,same.shndx j z mem]
    constructor
    · rintro ⟨⟨⟨nz,_⟩,_⟩,ne⟩
      exact ⟨bind.resolve_right ne,nz⟩
    · rintro ⟨one_,nz⟩
      rw [same.gone j z mem nz]
      exact ⟨⟨⟨nz,rfl⟩,common⟩,by omega⟩

/-- At any occurrence, including an undefined use in a different object,
the walked global retains the sole strong provider's exact indices. -/
theorem DirectRows.walk (d : DirectRows inputs on infos us m raw fs)
    (occ : Occurs inputs on infos route sh) {read table}
    (reached_ : Reached inputs on infos read table)
    (gnu : inputs.policy.lld_duplicates = false)
    {p} (place : p ∈ places on inputs.files.val.length)
    (atRow : (infos f).symbols[j]? = some z) (sp : spelling infos on p = z.name)
    (one : z.binding = 1) (defined : z.sect ≠ 0) (lt : f < fs.size)
    (sole : ∀ a i, DriverStrongHome.Strong fs (CoreLink.ofLetters z.name) a i → a = f ∧ i = j) :
    ∃ h s, table (nameAt on p) = some h ∧ h.rank = 3#u8 ∧ h.def = .Section s ∧
      (show Std.U32 from s.file).val = f ∧ (show Std.U32 from s.sym).val = j := by
  obtain ⟨_,every⟩ := reached_.steps
  rcases every (nameAt on p) with ⟨no,_⟩ | ⟨h,c,_,found,holds,steps,_,unique,_⟩
  · exact absurd rfl (no _ place)
  rw [by_file] at steps
  have bound : f < inputs.files.val.length := d.size ▸ lt
  have file := List.getElem?_eq_getElem bound
  have mem : (j,z) ∈ called (infos f) (key (spelling infos on p)) :=
    List.mem_filter.mpr ⟨List.mk_mem_indexed_iff_getElem?.mpr (by rwa [Array.getElem?_toList]),by simp [sp,one]⟩
  have yes := (d.visit file mem).2.2.mpr ⟨one,defined⟩
  have rank := (strongSteps steps).1 ⟨_,List.mem_flatMap.mpr ⟨f,List.mem_range.mpr bound,by
    rw [occ.visits place file]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩⟩,yes⟩
  obtain ⟨o,in_,strong,defn⟩ := (strongSteps steps).2 rank
  have three : h.rank = 3#u8 := by
    rcases holds.2 with ⟨eq,_⟩ | ⟨_,_,mark⟩
    · exact UScalar.eq_of_val_eq (eq.trans rank)
    · exact absurd (unique mark).1 (by simp [gnu])
  refine ⟨h,o.source,found,three,holds.1.trans defn,?_⟩
  obtain ⟨a,inside,visit⟩ := List.mem_flatMap.mp in_
  have ha := List.mem_range.mp inside
  have here := List.getElem?_eq_getElem ha
  rw [occ.visits place here] at visit
  obtain ⟨⟨i,y⟩,called_,rfl⟩ := List.mem_map.mp visit
  obtain ⟨fa,si,test⟩ := d.visit here called_
  obtain ⟨bind,nz⟩ := test.mp strong
  obtain ⟨row,eq⟩ := List.mem_filter.mp called_
  rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at row
  have spell : y.name = z.name := by
    rw [sp] at eq
    exact LinkObjects.key_unique (occ.bytes _ _ _ ha row) (occ.bytes _ _ _ bound atRow)
      (beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ eq).2)
  have idx : a < fs.size := d.size.symm ▸ ha
  obtain ⟨pos,_,small⟩ := d.rows.plain _ idx _ _ row (by rw [bind]; decide)
  obtain ⟨valid,nm,binding,_,_,loc⟩ := d.rows.symbol idx row pos
  rw [fa,si]
  exact sole _ _ ⟨idx,valid,by rw [nm,spell],binding.trans bind,.inl ⟨_,loc nz small⟩⟩

#print axioms DirectRows.visit
#print axioms DirectRows.walk
end DriverResolvedStrong
