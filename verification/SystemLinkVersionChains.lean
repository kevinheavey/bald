import SystemLinkVersionBytes
import SystemLinkMeaning

/-! A loader that goes from record to record in the version tables of `Writer.needs` and `Writer.defs` finds as many as the counts say, and stops at the last. -/
namespace SystemLink.VersionBytes
open Relr Relr.Mapping Relr.Dynamic Relr.Dynamic.Writer CoreLink SystemLink.Meaning

variable {c : Case}

/-- Records at the places `at_ 0` to `at_ (n-1)`, each with the distance to the next one, are a chain. -/
theorem chained {link n : Nat} {at_ : Nat → Nat} (rise : ∀ j, j+1 < n → at_ j < at_ (j+1))
    (steps : ∀ j < n, c.number (at_ j+link) 4 = some (if j+1 = n then 0 else at_ (j+1) - at_ j)) :
    ∀ k s, 0 < k → s+k = n → c.chain link k (at_ s) = some ((List.range' s k).map at_)
  | 1, s, _, is => by
    have := steps s (by omega)
    rw [ite_eq_left (by omega)] at this
    simp [Case.chain,this]
  | k+2, s, _, is => by
    have step := steps s (by omega)
    rw [ite_eq_right (by omega)] at step
    have up := rise s (by omega)
    have rest := chained rise steps (k+1) (s+1) (by omega) (by omega)
    have next : at_ s + (at_ (s+1) - at_ s) = at_ (s+1) := by omega
    simp only [Case.chain,step,bind,Option.bind,guard,next,rest]
    rw [ite_eq_left (by simp; omega)]
    simp [List.range'_succ,pure]

/-- The file has these bytes at the address `a`. -/
def Loaded (c : Case) (a : Nat) (data : List Nat) : Prop := ∀ pre field post x n, data = pre ++ field ++ post → field = octets n x → 0 < n → x < 256^n →
  c.number (a+pre.length) n = some x

theorem loaded {a off : Nat} {data : List Nat} (layout : layoutOk c.view.segments c.bytes.size = true)
    (mapped : mapRange c.view.segments c.bytes.size a data.length = some off) (has : Has c.bytes off data) : Loaded c a data := by
  rintro pre field post x n eq rfl some_ small
  have len := congrArg List.length eq
  simp only [List.length_append,octets_length] at len
  have at_ := mapRange_subrange layout mapped pre.length n (by omega) (by omega)
  have value : Elf.number c.bytes (off+pre.length) n = x := (Has.part (by rw [← eq]; exact has)).value small
  simp only [Case.number,Case.near,View.offset,at_,Option.map_some,value]

/-- The table of needed versions: every record and every version in it has its successor, and the numbers of both are right. -/
theorem needs_linked {first : Nat} {l : List VerNeed} (some_ : l ≠ []) (full : ∀ v ∈ l, v.auxes ≠ [] ∧ v.auxes.length < 2^16) (small : room l < 2^32)
    (file : Loaded c first (Writer.needs l)) :
    ∃ as, c.chain 12 l.length first = some as ∧ ∀ p ∈ as, ∃ m x, c.number (p+2) 2 = some m ∧ c.number (p+8) 4 = some x ∧ (c.chain 12 m (p+x)).isSome := by
  let at_ : Nat → Nat := fun j => first + room (l.take j)
  have positive : 0 < l.length := List.length_pos_iff.mpr some_
  have up : ∀ j (lt : j < l.length), at_ (j+1) = at_ j + (16+16*l[j].auxes.length) := by
    intro j lt
    simp only [at_,take_room (List.getElem?_eq_getElem lt)]; omega
  have steps : ∀ j < l.length, c.number (at_ j+12) 4 = some (if j+1 = l.length then 0 else at_ (j+1) - at_ j) := by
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
  have links : ∀ k < l[j].auxes.length, c.number (in_ k+12) 4 = some (if k+1 = l[j].auxes.length then 0 else in_ (k+1) - in_ k) := by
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
    (file : Loaded c first (Writer.defs l)) :
    ∃ as, c.chain 16 l.length first = some as ∧ ∀ p ∈ as, ∃ m x, c.number (p+6) 2 = some m ∧ c.number (p+12) 4 = some x ∧ (c.chain 4 m (p+x)).isSome := by
  let at_ : Nat → Nat := fun j => first + space (l.take j)
  have positive : 0 < l.length := List.length_pos_iff.mpr some_
  have up : ∀ j (lt : j < l.length), at_ (j+1) = at_ j + (28+8*l[j].parents.length) := by
    intro j lt
    simp only [at_,take_space (List.getElem?_eq_getElem lt)]; omega
  have steps : ∀ j < l.length, c.number (at_ j+16) 4 = some (if j+1 = l.length then 0 else at_ (j+1) - at_ j) := by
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
  have links : ∀ k < l[j].parents.length+1, c.number (in_ k+4) 4 = some (if k+1 = l[j].parents.length+1 then 0 else in_ (k+1) - in_ k) := by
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

#print axioms needs_linked
#print axioms defs_linked
end SystemLink.VersionBytes
