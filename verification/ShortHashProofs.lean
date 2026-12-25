import ShortReadProofs
import DynHash

/-! Both descriptions find the same rows for a name in the hash tables of a file. The detailed one reads a table once and tests that it is valid
(`Table.valid`), and the short one follows it like a loader. -/
namespace Short
open SystemLink (View)
open CoreLink (bind_ok)
open Relr Relr.Dynamic
open Relr.Dynamic.HashIndex (Table)

theorem gnuHash_same (n : List Nat) : HashIndex.gnuHash n = gnuHash n := rfl

theorem sysvHash_same (n : List Nat) : HashIndex.sysvHash n = sysvHash n := by
  unfold HashIndex.sysvHash sysvHash
  congr 1
  funext h c
  show ((16*h+c) % 2^32 % 2^28) ^^^ (16*((16*h+c) % 2^32 / 2^28)) = (((16*h+c) % 2^32) ^^^ ((16*h+c) % 2^32) / 2^28*16) % 2^28
  have small : (16*h+c) % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  generalize (16*h+c) % 2^32 = v at small
  have low : v/2^28*16 % 2^28 = v/2^28*16 := Nat.mod_eq_of_lt (by omega)
  rw [Nat.xor_mod_two_pow,low,Nat.mul_comm 16]

variable {b : ByteArray} {v : View} {moves : Bool}

private theorem mapped_ok {ss : List Mapping.Segment} {p n off : Nat} (ok : (do
    let some off := Mapping.mapRange ss b.size p n | throw "unmapped hash table"
    return off : Except String Nat) = .ok off) : Mapping.mapRange ss b.size p n = some off := by
  split at ok
  · cases ok; assumption
  · cases ok

private def words_ (b : ByteArray) (off n width : Nat) : Array Nat := ((List.range n).map fun i => Elf.number b (off+width*i) width).toArray

/-- Words of a table in one piece, by their addresses. -/
private theorem words_at (k : Mappable moves b) (r : Reads b v) {p off all : Nat} (at_ : Mapping.mapRange v.segments b.size p all = some off) {start n width : Nat}
    (fits : start+width*n ≤ all) (wide : 0 < width) : words_ b (off+start) n width = ((List.range n).map fun i => numberAt b (p+start+width*i) width).toArray := by
  unfold words_
  congr 1
  apply List.map_congr_left
  intro i mem
  have lt := List.mem_range.mp mem
  have small : width*i+width ≤ width*n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt
  rw [num_eq]
  unfold numberAt
  rw [Nat.add_assoc p,range_stored k r at_ (.inl (by omega)),Nat.add_assoc]

/-- What the reader of a DT_GNU_HASH table finds. -/
structure GnuTable (b : ByteArray) (p count : Nat) (t : Table) : Prop where
  blooms : t.format = .gnu ((List.range (numberAt b (p+8) 4)).map fun i => numberAt b (p+16+8*i) 8).toArray (numberAt b (p+12) 4)
  heads : t.heads = ((List.range (numberAt b p 4)).map fun i => numberAt b (p+16+8*numberAt b (p+8) 4+4*i) 4).toArray
  sizes : 0 < numberAt b p 4 ∧ 0 < numberAt b (p+4) 4 ∧ 0 < numberAt b (p+8) 4 ∧ numberAt b (p+8) 4 &&& (numberAt b (p+8) 4 - 1) = 0
  chains : t.heads.all (· == 0) = true ∧ t.first = count ∧ t.chains = #[] ∨
    t.first = numberAt b (p+4) 4 ∧ t.first ≤ count ∧ t.chains = ((List.range (count-t.first)).map fun i => numberAt b (p+16+8*numberAt b (p+8) 4+4*numberAt b p 4+4*i) 4).toArray

theorem gnu_table (k : Mappable moves b) (r : Reads b v) {p count : Nat} {t : Table} (ok : HashIndex.readGnu b v.segments p count = .ok t) : GnuTable b p count t := by
  unfold HashIndex.readGnu at ok
  obtain ⟨h,at_,ok⟩ := bind_ok.mp ok
  have at_ := mapped_ok at_
  dsimp only at ok
  obtain ⟨_,shape,ok⟩ := bind_ok.mp ok
  obtain ⟨off,at_2,ok⟩ := bind_ok.mp ok
  have at_2 := mapped_ok at_2
  have there : ∀ i < 16, numberAt b (p+i) 4 = Elf.number b (h+i) 4 := fun i lt => by
    unfold numberAt; rw [range_stored k r at_ (.inl lt),num_eq]
  have there0 := there 0 (by omega)
  simp only [Nat.add_zero] at there0
  rw [← there0,← there 4 (by omega),← there 8 (by omega),← there 12 (by omega)] at shape ok
  rw [← there0,← there 8 (by omega)] at at_2
  have shape := checked (reason := "invalid GNU hash dimensions") shape
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at shape
  unfold HashIndex.gnuPrefixSize at at_2 ok
  have blooms := words_at k r at_2 (start := 16) (n := numberAt b (p+8) 4) (width := 8) (by omega) (by omega)
  have heads := words_at k r at_2 (start := 16+8*numberAt b (p+8) 4) (n := numberAt b p 4) (width := 4) (by omega) (by omega)
  simp only [← Nat.add_assoc] at heads
  split at ok
  · rename_i empty
    cases ok
    exact ⟨by rw [← blooms]; rfl,heads,⟨shape.1.1.1.1.1,shape.1.1.1.1.2,shape.1.1.2,shape.1.2⟩,.inl ⟨empty,rfl,rfl⟩⟩
  · obtain ⟨base,at_3,ok⟩ := bind_ok.mp ok
    have at_3 := mapped_ok at_3
    cases ok
    have chains := words_at k r at_3 (start := 16+8*numberAt b (p+8) 4+4*numberAt b p 4) (n := count-numberAt b (p+4) 4) (width := 4) (by omega) (by omega)
    simp only [← Nat.add_assoc] at chains
    exact ⟨by rw [← blooms]; rfl,heads,⟨shape.1.1.1.1.1,shape.1.1.1.1.2,shape.1.1.2,shape.1.2⟩,.inr ⟨rfl,shape.1.1.1.2,by rw [← chains]; simp only [← Nat.add_assoc]; rfl⟩⟩

/-! ## Rows of a name -/

/-- The walk from each bucket of a valid table ends. -/
theorem valid_path {t : Table} {names : List Name} {exports : List Nat} (valid : t.valid names exports = true) (j : Nat) (lt : j < t.heads.size) :
    ∃ rows, t.path j = some rows := by
  have ok := valid
  unfold Table.valid at ok
  simp only [Bool.and_eq_true,List.all_eq_true] at ok
  have one := ok.1.1 j (List.mem_range.mpr lt)
  cases h : t.path j with
  | some rows => exact ⟨rows,rfl⟩
  | none =>
    have : (match t.path j with | none => false | some rows => rows.all fun i => match names[i]? with | none => false | some n => t.bucket n == j && t.bloomOK n && t.fingerprint n i) = true := one
    rw [h] at this; cases this

theorem path_range {t : Table} {names : List Name} {exports : List Nat} (valid : t.valid names exports = true) {j : Nat} (lt : j < t.heads.size) {path : List Nat}
    (walked : t.path j = some path) : ∀ i ∈ path, t.first ≤ i ∧ i < t.limit := by
  intro i mem
  have : i ∈ (List.range t.heads.size).flatMap fun j => (t.path j).getD [] := List.mem_flatMap.mpr ⟨_,List.mem_range.mpr lt,by rw [walked]; exact mem⟩
  obtain ⟨j,lt,rfl⟩ := List.mem_range'.mp ((HashIndex.walks valid).mem_iff.mp this)
  unfold Table.limit
  omega

private theorem chain_entry {p count : Nat} {t : Table} (g : GnuTable b p count t) {j e : Nat} (at_ : t.chains[j]? = some e) :
    t.first = numberAt b (p+4) 4 ∧ e = numberAt b (p+16+8*numberAt b (p+8) 4+4*numberAt b p 4+4*j) 4 := by
  rcases g.chains with ⟨_,_,none_⟩ | ⟨first,_,all⟩
  · rw [none_] at at_; simp at at_
  · refine ⟨first,?_⟩
    rw [all] at at_
    simp only [List.getElem?_toArray,List.getElem?_map,Option.map_eq_some_iff,List.getElem?_eq_some_iff,List.getElem_range] at at_
    obtain ⟨_,⟨_,rfl⟩,rfl⟩ := at_
    rfl

/-- The walk of the short description takes the rows of the detailed one that have the hash and the name. -/
private theorem walk_same {p count : Nat} {t : Table} (g : GnuTable b p count t) (n : Name) : ∀ (fuel i more : Nat) {rows : List Nat}, fuel ≤ more → i ≠ 0 →
    t.walk fuel i = some rows → gnuRows.walk b p n (fun a => numberAt b a 4) (gnuHash n) (p+16+8*numberAt b (p+8) 4) more i =
      rows.filter fun i => t.fingerprint n i && (nameRow b i).name == n
  | 0, 0, _, _, _, no, _ => absurd rfl no
  | 0, i+1, _, _, _, _, ok => by cases ok
  | fuel+1, 0, _, _, _, no, _ => absurd rfl no
  | fuel+1, i+1, 0, _, le, _, _ => absurd le (by omega)
  | fuel+1, i+1, more+1, rows, le, _, ok => by
    rw [Table.walk] at ok
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i inside
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,g.blooms,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨e,at_,rest,next,rfl⟩ := ok
      obtain ⟨first,here⟩ := chain_entry g at_
      have print : t.fingerprint n (i+1) = (e/2 == gnuHash n/2) := by
        unfold Table.fingerprint
        rw [g.blooms]
        simp only [Array.getD_eq_getD_getElem?,at_,Option.getD_some]
        rfl
      rw [gnuRows.walk,List.filter_cons,print]
      rw [← first,← here]
      have tail : (if e % 2 = 1 then [] else gnuRows.walk b p n (fun a => numberAt b a 4) (gnuHash n) (p+16+8*numberAt b (p+8) 4) more (i+1+1)) =
          rest.filter fun i => t.fingerprint n i && (nameRow b i).name == n := by
        by_cases odd : e % 2 = 1
        · simp only [odd,beq_self_eq_true,ite_true] at next ⊢
          have : rest = [] := by cases fuel <;> (rw [Table.walk] at next; cases next; rfl)
          rw [this]; rfl
        · simp only [beq_iff_eq,odd,ite_false] at next ⊢
          exact walk_same g n fuel (i+1+1) more (by omega) (by omega) next
      rw [tail]
      by_cases yes : e/2 = gnuHash n/2 ∧ (nameRow b (i+1)).name = n
      · simp [yes]
      · have : (e/2 == gnuHash n/2 && (nameRow b (i+1)).name == n) = false := by
          simpa only [Bool.and_eq_false_iff,beq_eq_false_iff_ne,ne_eq,Decidable.not_and_iff_not_or_not] using yes
        simp [yes,this]

/-- For each name, the table has the rows of the hashed part of the table of names that have it. -/
theorem gnu_rows {p count : Nat} {t : Table} (g : GnuTable b p count t) {names : List Name} {exports : List Nat} (valid : t.valid names exports = true)
    (named : ∀ i < count, names[i]? = some (nameRow b i).name) (small : t.chains.size ≤ b.size) (n : Name) (i : Nat) :
    i ∈ gnuRows b p n ↔ t.first ≤ i ∧ i < t.limit ∧ (nameRow b i).name = n := by
  have size : t.heads.size = numberAt b p 4 := by rw [g.heads]; simp
  have some_ : 0 < t.heads.size := by rw [size]; exact g.sizes.1
  have within : t.limit ≤ count := by
    unfold Table.limit
    rcases g.chains with ⟨_,first,none_⟩ | ⟨_,le,all⟩
    · rw [first,none_]; simp
    · rw [all]; simp; omega
  have head : t.heads[t.bucket n]? = some (numberAt b (p+16+8*numberAt b (p+8) 4+4*(gnuHash n % numberAt b p 4)) 4) := by
    have : t.bucket n = gnuHash n % numberAt b p 4 := by unfold Table.bucket; rw [g.blooms,size]; rfl
    rw [this,g.heads]
    simp [Nat.mod_lt _ g.sizes.1]
  have bloom : t.bloomOK n = ((numberAt b (p+16+8*(gnuHash n/64 &&& (numberAt b (p+8) 4-1))) 8).testBit (gnuHash n % 64) &&
      (numberAt b (p+16+8*(gnuHash n/64 &&& (numberAt b (p+8) 4-1))) 8).testBit ((gnuHash n >>> numberAt b (p+12) 4) % 64)) := by
    obtain ⟨m,power⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt g.sizes.2.2.1)).mp g.sizes.2.2.2
    have cut : gnuHash n/64 &&& (numberAt b (p+8) 4-1) = gnuHash n/64 % numberAt b (p+8) 4 := by rw [power]; exact Nat.and_two_pow_sub_one_eq_mod _ _
    unfold Table.bloomOK
    rw [g.blooms,cut]
    simp only [List.size_toArray,List.length_map,List.length_range,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map]
    rw [List.getElem?_range (Nat.mod_lt _ g.sizes.2.2.1)]
    rfl
  have bucket : t.bucket n < t.heads.size := by unfold Table.bucket; exact Nat.mod_lt _ some_
  obtain ⟨path,walked⟩ := valid_path valid _ bucket
  have all := path_range valid bucket walked
  have rows : gnuRows b p n = if t.bloomOK n then path.filter fun i => t.fingerprint n i && (nameRow b i).name == n else [] := by
    rw [bloom]
    unfold gnuRows
    dsimp only
    have walked := walked
    unfold Table.path at walked
    rw [head] at walked
    simp only [Option.bind_eq_bind,Option.bind_some] at walked
    by_cases zero : numberAt b (p+16+8*numberAt b (p+8) 4+4*(gnuHash n % numberAt b p 4)) 4 = 0
    · rw [zero] at walked
      have : path = [] := by cases h : t.chains.size <;> (rw [h,Table.walk] at walked; cases walked; rfl)
      simp [this,zero]
    · have same := walk_same g n _ _ b.size small zero walked
      have yes : (numberAt b (p+16+8*numberAt b (p+8) 4+4*(gnuHash n % numberAt b p 4)) 4 != 0) = true := by simpa using zero
      simp only [yes,Bool.and_true,same]
  constructor
  · intro mem
    rw [rows] at mem
    split at mem
    · obtain ⟨mem,is⟩ := List.mem_filter.mp mem
      simp only [Bool.and_eq_true,beq_iff_eq] at is
      exact ⟨(all i mem).1,(all i mem).2,is.2⟩
    · cases mem
  · rintro ⟨low,high,name⟩
    obtain ⟨m,found,at_,flag,print,there,mem⟩ := HashIndex.reaches valid i low high
    rw [named i (by omega),name] at at_
    obtain rfl := Option.some.inj at_
    rw [walked] at there
    obtain rfl := Option.some.inj there
    rw [rows,flag]
    simp [mem,print,name]

/-! ## DT_HASH -/

/-- What the reader of a DT_HASH table finds. -/
structure SysvTable (b : ByteArray) (p : Nat) (t : Table) : Prop where
  format : t.format = .sysv
  first : t.first = 1
  sizes : 0 < numberAt b p 4 ∧ 0 < numberAt b (p+4) 4
  heads : t.heads = ((List.range (numberAt b p 4)).map fun i => numberAt b (p+4*(2+i)) 4).toArray
  chains : t.chains = ((List.range (numberAt b (p+4) 4-1)).map fun i => numberAt b (p+4*(2+numberAt b p 4+(i+1))) 4).toArray

theorem sysv_table (k : Mappable moves b) (r : Reads b v) {p : Nat} {t : Table} (ok : HashIndex.readSysv b v.segments p = .ok t) : SysvTable b p t := by
  unfold HashIndex.readSysv at ok
  obtain ⟨h,at_,ok⟩ := bind_ok.mp ok
  have at_ := mapped_ok at_
  dsimp only at ok
  obtain ⟨_,shape,ok⟩ := bind_ok.mp ok
  obtain ⟨off,at_2,ok⟩ := bind_ok.mp ok
  have at_2 := mapped_ok at_2
  have there : ∀ i < 8, numberAt b (p+i) 4 = Elf.number b (h+i) 4 := fun i lt => by
    unfold numberAt; rw [range_stored k r at_ (.inl lt),num_eq]
  have there0 := there 0 (by omega)
  simp only [Nat.add_zero] at there0
  rw [← there0,← there 4 (by omega)] at shape ok at_2
  have shape := checked (reason := "invalid SysV hash dimensions") shape
  simp only [Bool.and_eq_true,decide_eq_true_eq] at shape
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  have heads := words_at k r at_2 (start := 8) (n := numberAt b p 4) (width := 4) (by omega) (by omega)
  have chains := words_at k r at_2 (start := 8+4*numberAt b p 4+4) (n := numberAt b (p+4) 4-1) (width := 4) (by omega) (by omega)
  cases ok
  refine ⟨rfl,rfl,shape,heads.trans ?_,Eq.trans ?_ (chains.trans ?_)⟩
  · exact congrArg List.toArray (List.map_congr_left fun i _ => congrArg (numberAt b · 4) (by omega))
  · exact congrArg (fun q => words_ b q (numberAt b (p+4) 4-1) 4) (show off+8+4*numberAt b p 4+4 = off+(8+4*numberAt b p 4+4) by omega)
  · exact congrArg List.toArray (List.map_congr_left fun i _ => congrArg (numberAt b · 4) (by omega))

private theorem chain_walk {p : Nat} {t : Table} (g : SysvTable b p t) : ∀ (fuel i more : Nat) {rows : List Nat}, fuel ≤ more →
    t.walk fuel i = some rows → sysvRows.walk (fun i => numberAt b (p+4*i) 4) more i = rows
  | 0, 0, more, rows, _, ok => by cases ok; cases more <;> rfl
  | 0, i+1, _, _, _, ok => by cases ok
  | fuel+1, 0, more, rows, _, ok => by cases ok; cases more <;> rfl
  | fuel+1, i+1, 0, _, le, _ => absurd le (by omega)
  | fuel+1, i+1, more+1, rows, le, ok => by
    rw [Table.walk] at ok
    dsimp only at ok
    split at ok
    · cases ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,g.format,g.first,Option.pure_def,Option.some.injEq,Nat.add_sub_cancel] at ok
      obtain ⟨e,at_,rest,next,rfl⟩ := ok
      rw [g.chains] at at_
      simp only [List.getElem?_toArray,List.getElem?_map,Option.map_eq_some_iff,List.getElem?_eq_some_iff,List.getElem_range] at at_
      obtain ⟨_,⟨_,rfl⟩,rfl⟩ := at_
      rw [sysvRows.walk]
      simp only [Nat.add_one_ne_zero,ite_false]
      have := chain_walk g fuel _ more (by omega) next
      simp only [Nat.mul_zero,Nat.add_zero]
      rw [this]

/-- For each name, a table of the kind DT_HASH has all rows but the first that have it. -/
theorem sysv_rows {p : Nat} {t : Table} (g : SysvTable b p t) {names : List Name} {exports : List Nat} (valid : t.valid names exports = true)
    (named : ∀ i < numberAt b (p+4) 4, names[i]? = some (nameRow b i).name) (n : Name) (i : Nat) :
    i ∈ sysvRows b p n ↔ 1 ≤ i ∧ i < numberAt b (p+4) 4 ∧ (nameRow b i).name = n := by
  have size : t.heads.size = numberAt b p 4 := by rw [g.heads]; simp
  have some_ : 0 < t.heads.size := by rw [size]; exact g.sizes.1
  have limit : t.limit = numberAt b (p+4) 4 := by
    unfold Table.limit
    have := g.sizes.2
    rw [g.first,g.chains]; simp; omega
  have at_ : t.bucket n = sysvHash n % numberAt b p 4 := by unfold Table.bucket; rw [g.format,size]; simp only [sysvHash_same]
  have head : t.heads[t.bucket n]? = some (numberAt b (p+4*(2+sysvHash n % numberAt b p 4)) 4) := by
    rw [at_,g.heads]
    simp [Nat.mod_lt _ g.sizes.1]
  obtain ⟨path,walked⟩ := valid_path valid _ (by unfold Table.bucket; exact Nat.mod_lt _ some_ : t.bucket n < t.heads.size)
  have all := path_range valid (by unfold Table.bucket; exact Nat.mod_lt _ some_) walked
  have rows : sysvRows b p n = path.filter fun i => (nameRow b i).name == n := by
    unfold sysvRows
    dsimp only
    have walked := walked
    unfold Table.path at walked
    rw [head] at walked
    simp only [Option.bind_eq_bind,Option.bind_some] at walked
    have small : t.chains.size ≤ numberAt b (p+4*1) 4 := by rw [g.chains]; simp
    simp only [Nat.mul_zero,Nat.add_zero]
    rw [chain_walk g _ _ _ small walked]
  rw [rows,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨mem,name⟩
    have := all i mem
    rw [g.first,limit] at this
    exact ⟨this.1,this.2,name⟩
  · rintro ⟨low,high,name⟩
    obtain ⟨m,found,at_,_,_,there,mem⟩ := HashIndex.reaches valid i (by rw [g.first]; exact low) (by rw [limit]; exact high)
    rw [named i high,name] at at_
    obtain rfl := Option.some.inj at_
    rw [walked] at there
    obtain rfl := Option.some.inj there
    exact ⟨mem,name⟩

#print axioms gnu_rows
#print axioms sysv_rows
end Short
