import SystemLinkVersionBytes
import SystemLinkSymbolRows

/-! A loader that goes from record to record in the version tables of `Writer.needs` and `Writer.defs` finds as many as the counts say, and stops at the last. -/
namespace SystemLink.VersionBytes
open Relr Relr.Mapping Relr.Dynamic Relr.Dynamic.Writer SystemLink.Stages
open SystemLink.SymbolRows (Stored row_read)

variable {t : LoadedTables}

/-- Records at the places `at_ 0` to `at_ (n-1)`, each with the distance to the next one, are a chain. -/
theorem chained {link n : Nat} {at_ : Nat → Nat} (rise : ∀ j, j+1 < n → at_ j < at_ (j+1))
    (steps : ∀ j < n, t.number (at_ j+link) 4 = some (if j+1 = n then 0 else at_ (j+1) - at_ j)) :
    ∀ k s, 0 < k → s+k = n → chain t.number link k (at_ s) = some ((List.range' s k).map at_)
  | 1, s, _, is => by
    have := steps s (by omega)
    rw [ite_eq_left (by omega)] at this
    simp [chain,this]
  | k+2, s, _, is => by
    have step := steps s (by omega)
    rw [ite_eq_right (by omega)] at step
    have up := rise s (by omega)
    have rest := chained rise steps (k+1) (s+1) (by omega) (by omega)
    have next : at_ s + (at_ (s+1) - at_ s) = at_ (s+1) := by omega
    simp only [chain,step,bind,Option.bind,guard,next,rest]
    rw [ite_eq_left (by simp; omega)]
    simp [List.range'_succ,pure]

/-- The file has these bytes at the address `a`. -/
def Loaded (t : LoadedTables) (a : Nat) (data : List Nat) : Prop := ∀ pre field post x n, data = pre ++ field ++ post → field = octets n x → 0 < n → x < 256^n →
  t.number (a+pre.length) n = some x

theorem loaded {a off : Nat} {data : List Nat} (layout : layoutOk t.view.segments t.bytes.size = true)
    (mapped : mapRange t.view.segments t.bytes.size a data.length = some off) (has : Has t.bytes off data) : Loaded t a data := by
  rintro pre field post x n eq rfl some_ small
  have len := congrArg List.length eq
  simp only [List.length_append,octets_length] at len
  have at_ := mapRange_subrange layout mapped pre.length n (by omega) (by omega)
  have value : Elf.number t.bytes (off+pre.length) n = x := (Has.part (by rw [← eq]; exact has)).value small
  simp only [LoadedTables.number,View.offset,at_,Option.map_some,value]

/-- The table of needed versions: every record and every version in it has its successor, and the numbers of both are right. -/
theorem needs_linked {first : Nat} {l : List VerNeed} (some_ : l ≠ []) (full : ∀ v ∈ l, v.auxes ≠ [] ∧ v.auxes.length < 2^16) (small : room l < 2^32)
    (file : Loaded t first (Writer.needs l)) :
    ∃ as, chain t.number 12 l.length first = some as ∧ ∀ p ∈ as, ∃ m x, t.number (p+2) 2 = some m ∧ t.number (p+8) 4 = some x ∧ (chain t.number 12 m (p+x)).isSome := by
  let at_ : Nat → Nat := fun j => first + room (l.take j)
  have positive : 0 < l.length := List.length_pos_iff.mpr some_
  have up : ∀ j (lt : j < l.length), at_ (j+1) = at_ j + (16+16*l[j].auxes.length) := by
    intro j lt
    simp only [at_,take_room (List.getElem?_eq_getElem lt)]; omega
  have steps : ∀ j < l.length, t.number (at_ j+12) 4 = some (if j+1 = l.length then 0 else at_ (j+1) - at_ j) := by
    intro j lt
    obtain ⟨pre,post,eq,long⟩ := needs_at (List.getElem?_eq_getElem lt)
    have rl := requirements_length l[j].auxes
    have most := room_le l (j+1)
    have room_ := take_room (List.getElem?_eq_getElem lt)
    have := file (pre ++ (octets 2 1 ++ octets 2 l[j].auxes.length ++ octets 4 l[j].file ++ octets 4 16)) _
      (requirements l[j].auxes ++ post) (if (j+1 == l.length) = true then 0 else 16 + (requirements l[j].auxes).length) 4
      (by rw [eq]; simp only [headBytes,List.append_assoc]) rfl (by decide) (by split <;> omega)
    simp only [List.length_append,octets_length,long] at this
    simp only [at_,Nat.add_assoc] at this ⊢
    rw [this,room_]
    congr 1
    by_cases last : j+1 = l.length <;> simp [last,rl] <;> omega
  refine ⟨_,(chained (fun j lt => by rw [up j (by omega)]; omega) steps l.length 0 positive (by omega)).symm.trans (by simp [at_,room]) |>.symm,fun p m => ?_⟩
  obtain ⟨j,j_,rfl⟩ := List.mem_map.mp m
  have lt : j < l.length := by simpa [List.mem_range'_1] using j_
  obtain ⟨pre,post,eq,long⟩ := needs_at (List.getElem?_eq_getElem lt)
  obtain ⟨some',few⟩ := full l[j] (List.getElem_mem lt)
  have rl := requirements_length l[j].auxes
  have most := room_le l (j+1)
  have room_ := take_room (List.getElem?_eq_getElem lt)
  have count := file (pre ++ octets 2 1) (octets 2 l[j].auxes.length) (octets 4 l[j].file ++ octets 4 16 ++ octets 4 (if (j+1 == l.length) = true then 0 else 16 + (requirements l[j].auxes).length) ++
      requirements l[j].auxes ++ post) l[j].auxes.length 2
    (by rw [eq]; simp only [headBytes,List.append_assoc]) rfl (by decide) (by omega)
  have start := file (pre ++ (octets 2 1 ++ octets 2 l[j].auxes.length ++ octets 4 l[j].file)) (octets 4 16) (octets 4 (if (j+1 == l.length) = true then 0 else 16 + (requirements l[j].auxes).length) ++
      requirements l[j].auxes ++ post) 16 4
    (by rw [eq]; simp only [headBytes,List.append_assoc]) rfl (by decide) (by decide)
  simp only [List.length_append,octets_length,long] at count start
  refine ⟨l[j].auxes.length,16,by simpa only [at_,Nat.add_assoc] using count,by simpa only [at_,Nat.add_assoc] using start,?_⟩
  let in_ : Nat → Nat := fun k => at_ j + 16 + 16*k
  have links : ∀ k < l[j].auxes.length, t.number (in_ k+12) 4 = some (if k+1 = l[j].auxes.length then 0 else in_ (k+1) - in_ k) := by
    intro k lt'
    obtain ⟨pre',post',eq',long'⟩ := requirements_at (List.getElem?_eq_getElem lt')
    have := file (pre ++ (headBytes l[j] (j+1 == l.length) ++ (pre' ++ (octets 4 l[j].auxes[k].hash ++ octets 2 l[j].auxes[k].flags ++ octets 2 l[j].auxes[k].index ++ octets 4 l[j].auxes[k].name)))) _
      (post' ++ post) (if (k+1 == l[j].auxes.length) = true then 0 else 16) 4
      (by rw [eq]; conv => { lhs; rw [eq'] }; simp only [auxBytes,List.append_assoc]) rfl (by decide) (by split <;> decide)
    simp only [List.length_append,octets_length,long,long',headBytes_length] at this
    simp only [in_,at_,Nat.add_assoc] at this ⊢
    rw [this]
    congr 1
    by_cases last : k+1 = l[j].auxes.length <;> simp [last] <;> omega
  have := chained (fun k _ => by simp only [in_]; omega) links l[j].auxes.length 0 ((List.length_pos_iff.mpr some')) (by omega)
  simp only [in_,Nat.mul_zero,Nat.add_zero] at this
  rw [this]; rfl

theorem names_at : ∀ {l : List Nat} {j : Nat} {v : Nat}, l[j]? = some v →
    ∃ pre post, Writer.names l = pre ++ (octets 4 v ++ octets 4 (if (j+1 == l.length) = true then 0 else 8)) ++ post ∧ pre.length = 8*j
  | x :: l, 0, v, is => by
    obtain rfl : x = v := by simpa using is
    refine ⟨[],Writer.names l,?_,rfl⟩
    cases l <;> simp [Writer.names]
  | x :: l, j+1, v, is => by
    obtain ⟨pre,post,eq,long⟩ := names_at (l := l) (j := j) (v := v) (by simpa using is)
    refine ⟨octets 4 x ++ octets 4 (if l.isEmpty then 0 else 8) ++ pre,post,?_,by simp [octets_length,long]; omega⟩
    simp only [Writer.names,eq,List.length_cons]
    simp

/-- The table of defined versions, in the same way. -/
theorem defs_linked {first : Nat} {l : List VerDef} (some_ : l ≠ []) (few : ∀ v ∈ l, v.parents.length+1 < 2^16) (small : space l < 2^32)
    (file : Loaded t first (Writer.defs l)) :
    ∃ as, chain t.number 16 l.length first = some as ∧ ∀ p ∈ as, ∃ m x, t.number (p+6) 2 = some m ∧ t.number (p+12) 4 = some x ∧ (chain t.number 4 m (p+x)).isSome := by
  let at_ : Nat → Nat := fun j => first + space (l.take j)
  have positive : 0 < l.length := List.length_pos_iff.mpr some_
  have up : ∀ j (lt : j < l.length), at_ (j+1) = at_ j + (28+8*l[j].parents.length) := by
    intro j lt
    simp only [at_,take_space (List.getElem?_eq_getElem lt)]; omega
  have steps : ∀ j < l.length, t.number (at_ j+16) 4 = some (if j+1 = l.length then 0 else at_ (j+1) - at_ j) := by
    intro j lt
    obtain ⟨pre,post,eq,long⟩ := defs_at (List.getElem?_eq_getElem lt)
    have rl := names_length (l[j].name :: l[j].parents)
    rw [List.length_cons] at rl
    have most := space_le l (j+1)
    have room_ := take_space (List.getElem?_eq_getElem lt)
    have := file (pre ++ (octets 2 1 ++ octets 2 l[j].flags ++ octets 2 l[j].ndx ++ octets 2 (l[j].parents.length+1) ++ octets 4 l[j].hash ++ octets 4 20)) _
      (Writer.names (l[j].name :: l[j].parents) ++ post) (if (j+1 == l.length) = true then 0 else 20 + (Writer.names (l[j].name :: l[j].parents)).length) 4
      (by rw [eq]; simp only [recordBytes,List.append_assoc]) rfl (by decide) (by split <;> omega)
    simp only [List.length_append,octets_length,long] at this
    simp only [at_,Nat.add_assoc] at this ⊢
    rw [this,room_]
    congr 1
    by_cases last : j+1 = l.length <;> simp [last,rl] <;> omega
  refine ⟨_,(chained (fun j lt => by rw [up j (by omega)]; omega) steps l.length 0 positive (by omega)).symm.trans (by simp [at_,space]) |>.symm,fun p m => ?_⟩
  obtain ⟨j,j_,rfl⟩ := List.mem_map.mp m
  have lt : j < l.length := by simpa [List.mem_range'_1] using j_
  obtain ⟨pre,post,eq,long⟩ := defs_at (List.getElem?_eq_getElem lt)
  have few' := few l[j] (List.getElem_mem lt)
  have rl := names_length (l[j].name :: l[j].parents)
  rw [List.length_cons] at rl
  have count := file (pre ++ (octets 2 1 ++ octets 2 l[j].flags ++ octets 2 l[j].ndx)) (octets 2 (l[j].parents.length+1)) (octets 4 l[j].hash ++ octets 4 20 ++
      octets 4 (if (j+1 == l.length) = true then 0 else 20 + (Writer.names (l[j].name :: l[j].parents)).length) ++ Writer.names (l[j].name :: l[j].parents) ++ post) (l[j].parents.length+1) 2
    (by rw [eq]; simp only [recordBytes,List.append_assoc]) rfl (by decide) (by omega)
  have start := file (pre ++ (octets 2 1 ++ octets 2 l[j].flags ++ octets 2 l[j].ndx ++ octets 2 (l[j].parents.length+1) ++ octets 4 l[j].hash)) (octets 4 20)
      (octets 4 (if (j+1 == l.length) = true then 0 else 20 + (Writer.names (l[j].name :: l[j].parents)).length) ++ Writer.names (l[j].name :: l[j].parents) ++ post) 20 4
    (by rw [eq]; simp only [recordBytes,List.append_assoc]) rfl (by decide) (by decide)
  simp only [List.length_append,octets_length,long] at count start
  refine ⟨l[j].parents.length+1,20,by simpa only [at_,Nat.add_assoc] using count,by simpa only [at_,Nat.add_assoc] using start,?_⟩
  let in_ : Nat → Nat := fun k => at_ j + 20 + 8*k
  have links : ∀ k < l[j].parents.length+1, t.number (in_ k+4) 4 = some (if k+1 = l[j].parents.length+1 then 0 else in_ (k+1) - in_ k) := by
    intro k lt'
    have here : (l[j].name :: l[j].parents)[k]? = some ((l[j].name :: l[j].parents)[k]'(by simpa using lt')) := List.getElem?_eq_getElem _
    generalize (l[j].name :: l[j].parents)[k]'(by simpa using lt') = v at here
    obtain ⟨pre',post',eq',long'⟩ := names_at here
    have := file (pre ++ (recordBytes l[j] (j+1 == l.length) ++ (pre' ++ octets 4 v))) _
      (post' ++ post) (if (k+1 == (l[j].name :: l[j].parents).length) = true then 0 else 8) 4
      (by rw [eq]; conv => { lhs; rw [eq'] }; simp only [List.append_assoc]) rfl (by decide) (by split <;> decide)
    simp only [List.length_append,octets_length,long,long',recordBytes_length,List.length_cons] at this
    simp only [in_,at_,Nat.add_assoc] at this ⊢
    rw [this]
    congr 1
    by_cases last : k = l[j].parents.length <;> simp [last] <;> omega
  have := chained (fun k _ => by simp only [in_]; omega) links (l[j].parents.length+1) 0 (by omega) (by omega)
  simp only [in_,Nat.mul_zero,Nat.add_zero] at this
  rw [this]; rfl

/-- Where a file has a table: the tag of its address, that of its number of records, and the bytes. A file without records has neither tag. -/
def Table (t : LoadedTables) (place number count : Nat) (data : List Nat) : Prop :=
  if count = 0 then t.view.tags.lookup place = none ∧ t.view.tags.lookup number = none
  else ∃ first off, t.view.tags.lookup place = some first ∧ t.view.tags.lookup number = some count ∧
    mapRange t.view.segments t.bytes.size first data.length = some off ∧ Has t.bytes off data

theorem needs_right {l : List VerNeed} (layout : layoutOk t.view.segments t.bytes.size = true) (table : Table t 0x6ffffffe 0x6fffffff l.length (Writer.needs l))
    (full : ∀ v ∈ l, v.auxes ≠ [] ∧ v.auxes.length < 2^16) (small : room l < 2^32) : t.linked 0x6ffffffe 0x6fffffff 12 2 8 12 = true := by
  unfold Table at table
  unfold LoadedTables.linked LoadedTables.tag
  split at table
  · rw [table.1,table.2]
  · rename_i some_
    obtain ⟨first,off,one,two,mapped,has⟩ := table
    obtain ⟨as,go,each⟩ := needs_linked (List.length_pos_iff.1 (Nat.pos_of_ne_zero some_)) full small (loaded layout mapped has)
    rw [one,two]
    simp only [go,Option.any_some,List.all_eq_true]
    intro p mem
    obtain ⟨m,x,count,step,rest⟩ := each p mem
    simpa only [count,step,Option.bind_eq_bind,Option.bind_some] using rest

theorem defs_right {l : List VerDef} (layout : layoutOk t.view.segments t.bytes.size = true) (table : Table t 0x6ffffffc 0x6ffffffd l.length (Writer.defs l))
    (few : ∀ v ∈ l, v.parents.length+1 < 2^16) (small : space l < 2^32) : t.linked 0x6ffffffc 0x6ffffffd 16 6 12 4 = true := by
  unfold Table at table
  unfold LoadedTables.linked LoadedTables.tag
  split at table
  · rw [table.1,table.2]
  · rename_i some_
    obtain ⟨first,off,one,two,mapped,has⟩ := table
    obtain ⟨as,go,each⟩ := defs_linked (List.length_pos_iff.1 (Nat.pos_of_ne_zero some_)) few small (loaded layout mapped has)
    rw [one,two]
    simp only [go,Option.any_some,List.all_eq_true]
    intro p mem
    obtain ⟨m,x,count,step,rest⟩ := each p mem
    simpa only [count,step,Option.bind_eq_bind,Option.bind_some] using rest

set_option linter.unusedSimpArgs false in
/-- The condition "records of versions". Both tables are chains, each version number has a record, only a name that the file defines has one of the
file's own versions, and symbol 0 is local. -/
theorem records_right {rows : List SymbolRows.Row} {names : Nat → Option (List Nat)} {numbers : List Nat} (h : Stored t rows names numbers) (w : Wanted) (q : Rows)
    (count : q.count = rows.length) (small : ∀ r ∈ rows, r.Small) (named : ∀ r ∈ rows, (names r.name).isSome) (each : ∀ n ∈ numbers, n < 2^16)
    (needs : t.linked 0x6ffffffe 0x6fffffff 12 2 8 12 = true) (defs : t.linked 0x6ffffffc 0x6ffffffd 16 6 12 4 = true)
    (recorded : ∀ (i : Nat) n r, numbers[i]? = some n → rows[i]? = some r → n % 0x8000 ≤ 1 ∨ n < 0x8000 ∧ (t.view.versions.lookup (n % 0x8000)).isSome = true ∨
      (t.view.own.lookup (n % 0x8000)).isSome = true ∧ r.place ≠ 0)
    (packed : (t.tag 36).isNone = true ∨ some (letters "libc.so.6") ∉ t.strings 1 ∨ ∃ i, (i,letters "libc.so.6",letters "GLIBC_ABI_DT_RELR") ∈ t.view.versions)
    (empty : ∀ r, rows[0]? = some r → r.info/16 = 0) : ("records of versions",true) ∈ w.parts q t := by
  refine List.mem_of_getElem? (i := 18) ?_
  refine congrArg (fun b => some ("records of versions",b)) ?_
  have read {i : Nat} (lt : i < rows.length) : ∃ r name, rows[i]? = some r ∧ names r.name = some name ∧ r.Small := by
    have at_ := List.getElem?_eq_getElem lt
    have mem := List.mem_of_getElem? at_
    obtain ⟨name,name_⟩ := Option.isSome_iff_exists.1 (named _ mem)
    exact ⟨_,name,at_,name_,small _ mem⟩
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨⟨⟨needs,defs⟩,?_⟩,?_⟩,?_⟩
  · unfold LoadedTables.tag
    rcases h.versions with ⟨-,none_⟩ | ⟨same,a,off,tag_,room_,has⟩
    · rw [none_]; rfl
    · rw [tag_,Option.all_some,List.all_eq_true]
      intro i mem
      have lt : i < rows.length := by rw [← count]; exact List.mem_range.1 mem
      obtain ⟨r,name,at_,name_,small_⟩ := read lt
      have at_n := List.getElem?_eq_getElem (show i < numbers.length by omega)
      generalize numbers[i]'(by omega) = n at at_n
      have found : t.number (a+2*i) 2 = some n := number_read _ h.layout room_ has at_n (each n (List.mem_of_getElem? at_n))
      rw [found,Option.any_some,(row_read h at_ small_ name_ each).1,Option.any_some]
      rcases recorded i n r at_n at_ with a | ⟨low,b⟩ | ⟨c,d⟩
      · simp [a]
      · simp [low,b]
      · simp [c,d]
  · simp only [Bool.or_eq_true,Bool.not_eq_true']
    rcases packed with a | b | ⟨i,c⟩
    · exact .inl (.inl a)
    · exact .inl (.inr (by simpa [List.contains_iff_mem] using b))
    · exact .inr (List.any_eq_true.2 ⟨_,c,by simp⟩)
  · rw [Bool.or_eq_true,beq_iff_eq,count]
    by_cases zero : rows.length = 0
    · exact .inl zero
    · obtain ⟨r,name,at_,name_,small_⟩ := read (i := 0) (by omega)
      right
      rw [(row_read h at_ small_ name_ each).2.1,Option.any_some,beq_iff_eq]
      exact empty r at_

#print axioms needs_right
#print axioms defs_right
#print axioms records_right
#print axioms needs_linked
#print axioms defs_linked
end SystemLink.VersionBytes
