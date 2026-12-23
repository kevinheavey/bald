import MachoChainWhole

/-! The reference reads the table back to the same pointers. -/
open CoreLink (Region)
open MachoLink (Pointer)
open MachoLink.Tables
open MachoLink.Tables.Chain hiding format
namespace MachoChainRead
open MachoChainRecord (raw raw_record)
open MachoChainTable MachoChainWhole
set_option linter.unusedSimpArgs false

/-- Page starts whose chains in `whole` are the pointers `here` of segment `s`. -/
def Covers (image : Image) (imports : Array Import) (whole : ByteArray) (s : Region) (here : List Pointer)
    (x : Nat × List Nat) : Prop :=
  (x.2 = [] ∧ here = []) ∨
  (x.2 ≠ [] ∧ image.base + x.1 = s.address ∧ ∃ slots,
    readStarts whole (Chain.format image) (pageSize image) s.offset x.2 = .ok slots ∧
    slots.mapM (unplace (Chain.format image) imports s) = .ok here)

/-- Numbers that fit their fields. -/
def Fits (x : Nat × List Nat) : Prop := x.1 < 2 ^ 64 ∧ x.2.length < 2 ^ 16 ∧ ∀ v ∈ x.2, v < 2 ^ 16

private theorem one {image : Image} {imports : Array Import} {b whole : ByteArray} {s : Region} {here : List Pointer}
    {x : Nat × List Nat} {p : Nat} (page : pageSize image < 2 ^ 16) (fit : Fits x) (some_ : x.2 ≠ [])
    (cover : Covers image imports whole s here x)
    (at_ : Holds b p (info (pageSize image) (Chain.format image).code x.1 x.2)) :
    readSegment image imports b whole s p = .ok here := by
  rcases cover with ⟨h,_⟩ | ⟨_,base,slots,chains,back⟩
  · exact absurd h some_
  obtain ⟨known,_⟩ := format_known image
  obtain ⟨offset,count,each⟩ := fit
  have code : (Chain.format image).code < 2 ^ 16 := by unfold Chain.format; split <;> simp
  have at_ := (holds_append.mp at_).1
  have hi := raw_record (l := [(4,22+2*x.2.length),(2,pageSize image),(2,(Chain.format image).code),(8,x.1),(4,0),
    (2,x.2.length)] ++ x.2.map (2,·)) (by
      intro y hy
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.mem_map] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | ⟨v,hv,rfl⟩ <;> simp only [Nat.reducePow] at *
      any_goals omega
      exact each v hv)
  obtain ⟨_,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f1,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f2,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f3,_,hi,at_⟩ := record_read hi at_
  obtain ⟨_,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f5,_,hi,at_⟩ := record_read hi at_
  have list := readMany_holds hi at_
  simp only [Nat.add_assoc,Nat.reduceAdd] at f2 f3 f5 list
  simp [readSegment,f1,f2,f3,f5,known,list,chains,base,back]

theorem segments_read {image : Image} {imports : Array Import} {b whole : ByteArray} {start : Nat}
    (page : pageSize image < 2 ^ 16) : ∀ {l : List (Nat × List Nat)} {ps : List (Region × List Pointer)} {at_ p : Nat},
    List.Forall₂ (fun q x => Covers image imports whole q.1 q.2 x) ps l → (∀ x ∈ l, Fits x) → 0 < at_ →
    at_ + l.length*131136 < 2 ^ 32 →
    Holds b p (raw ((lay (pageSize image) (Chain.format image).code at_ l).1.map (4,·))) →
    Holds b (start+at_) (lay (pageSize image) (Chain.format image).code at_ l).2 →
    readSegments image imports b whole start p (ps.map (·.1)) = .ok (ps.map (·.2)).flatten
  | [], _, _, _, .nil, _, _, _, _, _ => rfl
  | x :: l, (s,here) :: ps, at_, p, .cons cover rest, fit, pos, room, table, infos => by
    have one_ := fit x (List.mem_cons_self ..)
    have later : ∀ x ∈ l, Fits x := fun y h => fit y (List.mem_cons_of_mem _ h)
    rw [List.length_cons,Nat.succ_mul] at room
    have below : at_ + l.length*131136 < 2 ^ 32 := Nat.lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _) room
    obtain ⟨o,starts⟩ := x
    by_cases none_ : starts = []
    · subst none_
      rw [lay,ite_eq_left rfl] at table infos
      have ⟨a,b_⟩ := holds_append.mp table
      have f := field_le a (by decide)
      rw [le_length] at b_
      have := segments_read page rest later pos below b_ infos
      obtain rfl : here = [] := by
        rcases cover with h | h
        · exact h.2
        · exact absurd rfl h.1
      simp [readSegments,f,this]
    · rw [lay,ite_eq_right none_] at table infos
      have ⟨a,b_⟩ := holds_append.mp table
      have f := field_le a (by simp only [Nat.reducePow]; omega)
      rw [le_length] at b_
      have ⟨c,d⟩ := holds_append.mp infos
      have first := one page one_ none_ cover c
      have size := info_length (pageSize image) (Chain.format image).code o starts
      have few : starts.length < 2 ^ 16 := one_.2.1
      rw [Nat.add_assoc] at d
      have := segments_read page rest later (by omega) (by omega) b_ d
      simp [readSegments,f,show at_ ≠ 0 by omega,first,this]

/-- The names that the imports' places point at. -/
def Named (names : List UInt8) (l : List (Nat × Import)) : Prop :=
  ∀ x ∈ l, ∃ n, nameBytes x.2.name = .ok n ∧ Holds (file names) x.1 (n ++ [0])

theorem imports_read {k pool : Nat} (known : k = 1 ∨ k = 2 ∨ k = 3) {b : ByteArray} :
    ∀ {l : List (Nat × Import)} {p m}, importBytes k l = .ok m → Holds b p m →
      (∀ x ∈ l, ∃ n, nameBytes x.2.name = .ok n ∧ Holds b (pool+x.1) (n ++ [0])) →
      readImports b k pool l.length p = .ok (l.map (·.2))
  | [], _, _, _, _, _ => rfl
  | (place,i) :: r, p, m, h, at_, names => by
    simp only [importBytes,CoreLink.bind_ok,pure_ok] at h
    obtain ⟨f,hf,here,hr,rest,ht,rfl⟩ := h
    obtain ⟨n,hn,c⟩ := names _ (List.mem_cons_self ..)
    have ⟨a,at_⟩ := holds_append.mp at_
    have ⟨size,first⟩ := readImport_holds known hf hr a hn c
    rw [size] at at_
    have := imports_read known ht at_ fun x hx => names x (List.mem_cons_of_mem _ hx)
    simp [readImports,first,this]

/-- Bytes inside a held range are held where the range puts them. -/
theorem holds_within {names : List UInt8} {b : ByteArray} {q : Nat} (a : Holds b q names) :
    ∀ {l p}, Holds (file names) p l → Holds b (q+p) l
  | [], p, h => by
    have := a.end
    simp only [Holds,file_size] at h ⊢; omega
  | c :: l, p, h => by
    have size := a.end
    obtain ⟨less,byte,rest⟩ := h
    have inside : p < names.length := by simpa using less
    rw [file_byte inside] at byte
    refine ⟨by omega,?_,by rw [Nat.add_assoc]; exact holds_within a rest⟩
    rw [byte_getElem (by omega),holds_getElem a p inside]
    exact byte

/-- The reference's reader finds the pointers in a table with these parts. -/
theorem laid_reads {image : Image} {k : Nat} {l : List (Nat × List Nat)} {ps : List (Region × List Pointer)}
    {pairs : List (Nat × Import)} {m names : List UInt8} {whole : ByteArray} (known : k = 1 ∨ k = 2 ∨ k = 3)
    (segments : ps.map (·.1) = image.segments) (few : l.length ≤ 2 ^ 13) (small : pairs.length ≤ 2 ^ 24)
    (fit : ∀ x ∈ l, Fits x)
    (cover : List.Forall₂ (fun q x => Covers image (pairs.map (·.2)).toArray whole q.1 q.2 x) ps l)
    (made : importBytes k pairs = .ok m) (named : Named names pairs) :
    readFixups image (file (laid k pairs.length (starts (pageSize image) (Chain.format image).code l) m names)) whole =
      .ok (ps.map (·.2)).flatten := by
  have count : image.segments.length = l.length := by rw [← segments,List.length_map,cover.length_eq]
  have page : pageSize image < 2 ^ 16 := by unfold pageSize; split <;> decide
  have wide : width l.length = 8*((4+4*l.length+7)/8) := rfl
  have short := lay_bound (pageSize image) (Chain.format image).code l (width l.length) fun x h => (fit x h).2.1
  have long := starts_length (pageSize image) (Chain.format image).code l
  have ms := importBytes_length known made
  have w3 : importSize k ≤ 16 := by rcases known with h | h | h <;> simp [h,importSize]
  have w4 : importSize k * pairs.length ≤ 16 * 2 ^ 24 := Nat.mul_le_mul w3 (by omega)
  have all := holds_file (laid k pairs.length (starts (pageSize image) (Chain.format image).code l) m names)
  generalize file (laid ..) = b at all ⊢
  unfold laid at all
  have ⟨all,_⟩ := holds_append.mp all
  have ⟨all,h5⟩ := holds_append.mp all
  have ⟨all,h4⟩ := holds_append.mp all
  have ⟨h1,h2⟩ := holds_append.mp all
  simp only [List.length_append,MachoChainTable.raw_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,
    Nat.zero_add] at h2 h4 h5
  have hh := raw_record (l := [(4,0),(4,32),(4,32+(starts (pageSize image) (Chain.format image).code l).length),
    (4,32+(starts (pageSize image) (Chain.format image).code l).length+m.length),(4,pairs.length),(4,k),(4,0),(4,0)]) (by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] <;> omega)
  obtain ⟨f0,_,e,h1⟩ := record_read hh h1
  obtain ⟨f1,_,e,h1⟩ := record_read e h1
  obtain ⟨f2,_,e,h1⟩ := record_read e h1
  obtain ⟨f3,_,e,h1⟩ := record_read e h1
  obtain ⟨f4,_,e,h1⟩ := record_read e h1
  obtain ⟨f5,_,e,h1⟩ := record_read e h1
  obtain ⟨f6,_,_,_⟩ := record_read e h1
  simp only [Nat.zero_add,Nat.reduceAdd] at f0 f1 f2 f3 f4 f5 f6
  have list := imports_read known made h4 fun x hx => by
    obtain ⟨n,a,c⟩ := named x hx
    exact ⟨n,a,holds_within h5 c⟩
  unfold starts at h2
  have ⟨h2,h3⟩ := holds_append.mp h2
  have ⟨h2,_⟩ := holds_append.mp h2
  have many := many_size 4 (lay (pageSize image) (Chain.format image).code (width l.length) l).1
  rw [List.length_append,MachoChainTable.raw_length,List.map_cons,List.sum_cons,many,lay_length,List.length_replicate,
    show 4+4*l.length+(width l.length-(4+4*l.length)) = width l.length by omega] at h3
  have ⟨c,h2⟩ := holds_append.mp h2
  have c := field_le c (by simp only [Nat.reducePow]; omega)
  rw [le_length] at h2
  have read := segments_read page cover fit (by omega) (by omega) h2 h3
  rw [segments] at read
  simp [readFixups,f0,f1,f2,f3,f4,f5,f6,list,c,count,read]

#print axioms laid_reads

end MachoChainRead
