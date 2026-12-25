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

/-! ## A search ends -/

/-- Part of a range that the reader finds in one piece is in memory. -/
theorem range_present (r : Reads b v) {p n off : Nat} (at_ : Mapping.mapRange v.segments b.size p n = some off) {start size : Nat} (fits : start+size ≤ n) :
    Present b (p+start) size := by
  obtain ⟨h,mem,low,_,high,_,_⟩ := offset_header r at_
  exact .inr ⟨h,mem,by omega,by omega⟩

private theorem walk_last {t : Table} {blooms : Array Nat} {shift : Nat} (gnu : t.format = .gnu blooms shift) : ∀ (fuel i : Nat) {rows : List Nat}, i ≠ 0 → t.walk fuel i = some rows →
    ∃ last e, i ≤ last ∧ t.first ≤ i ∧ t.chains[last-t.first]? = some e ∧ e % 2 = 1
  | _, 0, _, no, _ => absurd rfl no
  | 0, i+1, _, _, ok => by cases ok
  | fuel+1, i+1, rows, _, ok => by
    rw [Table.walk] at ok
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i inside
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,gnu,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨e,at_,rest,next,rfl⟩ := ok
      by_cases odd : e % 2 = 1
      · exact ⟨i+1,e,Nat.le_refl _,by omega,at_,odd⟩
      · simp only [beq_iff_eq,odd,ite_false] at next
        obtain ⟨last,e',a,_,c,d⟩ := walk_last gnu fuel (i+1+1) (by omega) next
        exact ⟨last,e',by omega,by omega,c,d⟩

/-- `Searchable.gnu` for a valid table. -/
theorem gnu_searchable (k : Mappable moves b) (r : Reads b v) {p count : Nat} {t : Table} (ok : HashIndex.readGnu b v.segments p count = .ok t)
    {names : List Name} {exports : List Nat} (valid : t.valid names exports = true) : let word := fun a => numberAt b a 4
    let buckets := p+16+8*word (p+8)
    let hash := fun i => buckets+4*word p+4*(i-word (p+4))
    0 < word p ∧ 0 < word (p+8) ∧ Present b p (16+8*word (p+8)+4*word p) ∧ ∀ k < word p, let first := word (buckets+4*k)
      first = 0 ∨ word (p+4) ≤ first ∧ ∃ last ≥ first, word (hash last) % 2 = 1 ∧ Present b (hash first) (4*(last-first+1)) := by
  have g := gnu_table k r ok
  have extent : (∃ off, Mapping.mapRange v.segments b.size p (16+8*numberAt b (p+8) 4+4*numberAt b p 4) = some off) ∧
      (t.heads.all (· == 0) = true ∨ ∃ off, Mapping.mapRange v.segments b.size p (16+8*numberAt b (p+8) 4+4*numberAt b p 4+4*(count-numberAt b (p+4) 4)) = some off) := by
    unfold HashIndex.readGnu at ok
    obtain ⟨h,at_,ok⟩ := bind_ok.mp ok
    have at_ := mapped_ok at_
    dsimp only at ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨off,at_2,ok⟩ := bind_ok.mp ok
    have at_2 := mapped_ok at_2
    have there : ∀ i < 16, numberAt b (p+i) 4 = Elf.number b (h+i) 4 := fun i lt => by
      unfold numberAt; rw [range_stored k r at_ (.inl lt),num_eq]
    have there0 := there 0 (by omega)
    simp only [Nat.add_zero] at there0
    rw [← there0,← there 4 (by omega),← there 8 (by omega),← there 12 (by omega)] at ok
    rw [← there0,← there 8 (by omega)] at at_2
    refine ⟨⟨off,at_2⟩,?_⟩
    split at ok
    · rename_i empty; cases ok; exact .inl empty
    · obtain ⟨base,at_3,_⟩ := bind_ok.mp ok
      exact .inr ⟨base,mapped_ok at_3⟩
  obtain ⟨⟨off,front⟩,rest⟩ := extent
  refine ⟨g.sizes.1,g.sizes.2.2.1,by simpa using range_present r front (start := 0) (size := 16+8*numberAt b (p+8) 4+4*numberAt b p 4) (by omega),fun j lt => ?_⟩
  have lt : j < numberAt b p 4 := lt
  have size : t.heads.size = numberAt b p 4 := by rw [g.heads]; simp
  have head : t.heads[j]? = some (numberAt b (p+16+8*numberAt b (p+8) 4+4*j) 4) := by rw [g.heads]; simp [lt]
  dsimp only
  by_cases zero : numberAt b (p+16+8*numberAt b (p+8) 4+4*j) 4 = 0
  · exact .inl zero
  right
  rcases rest with empty | ⟨off,all⟩
  · rw [Array.all_eq_true] at empty
    have := empty j (by omega)
    rw [Array.getElem?_eq_getElem (by omega),Option.some.injEq] at head
    rw [head] at this
    exact absurd (by simpa using this) zero
  obtain ⟨path,walked⟩ := valid_path valid j (by omega)
  unfold Table.path at walked
  rw [head] at walked
  obtain ⟨last,e,le,low,at_,odd⟩ := walk_last g.blooms _ _ zero walked
  obtain ⟨first,here⟩ := chain_entry g at_
  have small : last-t.first < t.chains.size := (Array.getElem?_eq_some_iff.mp at_).1
  have length : t.chains.size ≤ count-numberAt b (p+4) 4 := by
    rcases g.chains with ⟨_,_,none_⟩ | ⟨_,_,all⟩
    · rw [none_]; simp
    · rw [all,first]; simp
  rw [first] at low small here
  refine ⟨low,last,le,by rw [← here]; exact odd,?_⟩
  have := range_present r all (start := 16+8*numberAt b (p+8) 4+4*numberAt b p 4+4*(numberAt b (p+16+8*numberAt b (p+8) 4+4*j) 4-numberAt b (p+4) 4))
    (size := 4*(last-numberAt b (p+16+8*numberAt b (p+8) 4+4*j) 4+1)) (by omega)
  simpa only [← Nat.add_assoc] using this

private theorem chain_ends {p : Nat} {t : Table} (g : SysvTable b p t) : ∀ (fuel i : Nat) {rows : List Nat}, t.walk fuel i = some rows →
    (i ≠ 0 → i < numberAt b (p+4) 4) ∧ ∃ n, Nat.repeat (fun i => numberAt b (p+4*(2+numberAt b p 4+i)) 4) n i = 0
  | _, 0, _, _ => ⟨fun no => absurd rfl no,0,rfl⟩
  | 0, i+1, _, ok => by cases ok
  | fuel+1, i+1, rows, ok => by
    rw [Table.walk] at ok
    dsimp only at ok
    split at ok
    · cases ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,g.format,g.first,Option.pure_def,Option.some.injEq,Nat.add_sub_cancel] at ok
      obtain ⟨e,at_,rest,next,rfl⟩ := ok
      rw [g.chains] at at_
      simp only [List.getElem?_toArray,List.getElem?_map,Option.map_eq_some_iff,List.getElem?_eq_some_iff,List.getElem_range] at at_
      obtain ⟨_,⟨small,rfl⟩,rfl⟩ := at_
      rw [List.length_range] at small
      obtain ⟨_,n,ends⟩ := chain_ends g fuel _ next
      refine ⟨fun _ => by omega,n+1,?_⟩
      have move : ∀ (f : Nat → Nat) (n i : Nat), Nat.repeat f (n+1) i = Nat.repeat f n (f i) := by
        intro f n
        induction n with
        | zero => intro i; rfl
        | succ n ih => intro i; show f (Nat.repeat f (n+1) i) = f (Nat.repeat f n (f i)); rw [ih]
      rw [move]
      exact ends

private theorem chain_next {p : Nat} {t : Table} (g : SysvTable b p t) : ∀ (fuel i : Nat) {rows : List Nat}, t.walk fuel i = some rows → ∀ j ∈ rows,
    ∃ fuel' rows', t.walk fuel' (numberAt b (p+4*(2+numberAt b p 4+j)) 4) = some rows'
  | 0, 0, _, ok, _, mem => by cases ok; cases mem
  | fuel+1, 0, _, ok, _, mem => by cases ok; cases mem
  | 0, i+1, _, ok, _, _ => by cases ok
  | fuel+1, i+1, rows, ok, j, mem => by
    rw [Table.walk] at ok
    dsimp only at ok
    split at ok
    · cases ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,g.format,g.first,Option.pure_def,Option.some.injEq,Nat.add_sub_cancel] at ok
      obtain ⟨e,at_,rest,next,rfl⟩ := ok
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [g.chains] at at_
        simp only [List.getElem?_toArray,List.getElem?_map,Option.map_eq_some_iff,List.getElem?_eq_some_iff,List.getElem_range] at at_
        obtain ⟨_,⟨_,rfl⟩,rfl⟩ := at_
        exact ⟨fuel,rest,next⟩
      · exact chain_next g fuel _ next j mem

/-- `Searchable.sysv` for a valid table. -/
theorem sysv_searchable (k : Mappable moves b) (r : Reads b v) {p : Nat} {t : Table} (ok : HashIndex.readSysv b v.segments p = .ok t)
    {names : List Name} {exports : List Nat} (valid : t.valid names exports = true) : let word := fun i => numberAt b (p+4*i) 4
    let next := fun i => word (2+word 0+i)
    0 < word 0 ∧ Present b p (4*(2+word 0+word 1)) ∧ (∀ i < word 0+word 1, word (2+i) < word 1) ∧ ∀ k < word 0, ∃ n, Nat.repeat next n (word (2+k)) = 0 := by
  have g := sysv_table k r ok
  have extent : (∃ off, Mapping.mapRange v.segments b.size p (8+4*(numberAt b p 4+numberAt b (p+4) 4)) = some off) ∧ numberAt b (p+4*(2+numberAt b p 4+0)) 4 = 0 := by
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
    rw [← there0,← there 4 (by omega)] at ok at_2
    obtain ⟨_,zero,ok⟩ := bind_ok.mp ok
    have zero := checked (reason := "invalid SysV hash null chain") zero
    rw [beq_iff_eq,num_eq] at zero
    have some_ := g.sizes.2
    refine ⟨⟨off,at_2⟩,?_⟩
    unfold numberAt at zero ⊢
    rw [range_stored k r at_2 (i := 4*(2+num b (stored b p) 4+0)) (.inl (by unfold numberAt at *; omega)),← zero]
    congr 1; omega
  obtain ⟨⟨off,front⟩,null⟩ := extent
  have size : t.heads.size = numberAt b p 4 := by rw [g.heads]; simp
  have from_ : ∀ j < numberAt b p 4, ∃ rows, t.walk t.chains.size (numberAt b (p+4*(2+j)) 4) = some rows ∧ t.path j = some rows := by
    intro j lt
    obtain ⟨path,walked⟩ := valid_path valid j (by omega)
    refine ⟨path,?_,walked⟩
    unfold Table.path at walked
    rw [show t.heads[j]? = some (numberAt b (p+4*(2+j)) 4) by rw [g.heads]; simp [lt]] at walked
    exact walked
  have small : ∀ {fuel i rows}, t.walk fuel i = some rows → i < numberAt b (p+4) 4 := by
    intro fuel i rows walked
    have := (chain_ends g fuel i walked).1
    have := g.sizes.2
    omega
  dsimp only
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at null ⊢
  refine ⟨g.sizes.1,?_,fun i lt => ?_,fun j lt => ?_⟩
  · have := range_present r front (start := 0) (size := 8+4*(numberAt b p 4+numberAt b (p+4) 4)) (by omega)
    rw [Nat.add_zero] at this
    rwa [show 4*(2+numberAt b p 4+numberAt b (p+4) 4) = 8+4*(numberAt b p 4+numberAt b (p+4) 4) by omega]
  · by_cases head : i < numberAt b p 4
    · obtain ⟨rows,walked,_⟩ := from_ i head
      exact small walked
    · obtain ⟨j,rfl⟩ : ∃ j, i = numberAt b p 4+j := ⟨i-numberAt b p 4,by omega⟩
      by_cases first : j = 0
      · subst first
        rw [show 2+(numberAt b p 4+0) = 2+numberAt b p 4 by omega,null]
        exact g.sizes.2
      · have limit : t.limit = numberAt b (p+4) 4 := by
          unfold Table.limit
          have := g.sizes.2
          rw [g.first,g.chains]; simp; omega
        obtain ⟨m,found,_,_,_,there,mem⟩ := HashIndex.reaches valid j (by rw [g.first]; omega) (by rw [limit]; omega)
        have bucket : t.bucket m < numberAt b p 4 := by rw [← size]; unfold Table.bucket; exact Nat.mod_lt _ (by rw [size]; exact g.sizes.1)
        obtain ⟨rows,walked,same⟩ := from_ _ bucket
        rw [same] at there
        obtain rfl := Option.some.inj there
        obtain ⟨fuel,rows',next⟩ := chain_next g _ _ walked j mem
        have := small next
        rwa [show 2+(numberAt b p 4+j) = 2+numberAt b p 4+j by omega]
  · obtain ⟨rows,walked,_⟩ := from_ j lt
    exact (chain_ends g _ _ walked).2

#print axioms sysv_searchable
#print axioms gnu_rows
#print axioms sysv_rows
#print axioms gnu_searchable
end Short
