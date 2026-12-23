import MachoLinkTablesUnwind

/-! `__unwind_info` with pages of either kind, divided in any way. The
writer in `MachoLinkTablesUnwind` uses only regular pages, but linkers
choose for themselves. A table laid out like this reads back as its rows,
so a linker's own choices need no trust. -/
namespace MachoLink.Tables.Unwinding
open CoreLink

/-- Numbers of the given widths in bytes. -/
def bytes (r : List (Nat × Nat)) : List UInt8 := r.flatMap fun x => le x.1 x.2

theorem bytes_cons : bytes ((n,v) :: r) = le n v ++ bytes r := rfl

theorem bytes_append : bytes (r ++ s) = bytes r ++ bytes s := List.flatMap_append

theorem record_bytes : ∀ {r : List (Nat × Nat)}, (∀ x ∈ r, x.2 < 256^x.1) → record r = .ok (bytes r)
  | [], _ => rfl
  | (n,v) :: r, h => by
    have fit : v < 256^n := h (n,v) (by simp)
    simp only [record,record_bytes (r := r) fun x m => h x (by simp [m]),bind_ok,require_ok,pure_ok]
    exact ⟨(),by simpa using fit,_,rfl,rfl⟩

inductive Page where
  | regular
  /-- The page's own encodings, and the number of each row's encoding. -/
  | compressed (own numbers : List Nat)

/-- The rows of a page and its kind. -/
abbrev Group := List Stored × Page

/-- A row of a compressed page that starts at `start`. -/
def short (start : Nat) (x : Stored × Nat) : Nat × Nat := (4,x.2*2^24+(x.1.start-start))

def Group.fields : Group → List (Nat × Nat)
  | (g,.regular) => pageFields g
  | (g,.compressed own numbers) =>
    [(4,3),(2,12),(2,g.length),(2,12+4*g.length),(2,own.length)] ++
      ((g.zip numbers).map (short (first g)) ++ own.map (4,·))

/-- The page can hold its rows, and names the encoding of each. -/
def Group.Fits (common : List Nat) : Group → Prop
  | (g,.regular) => g.length < 2^16
  | (g,.compressed own numbers) =>
    numbers.length = g.length ∧ 12+4*g.length < 2^16 ∧ own.length < 2^16 ∧ (∀ c ∈ own, c < 2^32) ∧
      ∀ x ∈ g.zip numbers, x.2 < 2^8 ∧ (common ++ own)[x.2]? = some x.1.code ∧
        first g ≤ x.1.start ∧ x.1.start-first g < 2^24

/-- Every number of a row fits its field. -/
def Stored.Fits (r : Stored) : Prop := r.start < 2^32 ∧ r.code < 2^32 ∧ ∀ a ∈ r.lsda, a < 2^32

/-- The index entries, where the first page is at `page` and its LSDA list at `lsda`. -/
def heads (finish : Nat) : Nat → Nat → List Group → List (Nat × Nat)
  | _, lsda, [] => [(4,finish),(4,0),(4,lsda)]
  | page, lsda, g :: r => [(4,first g.1),(4,page),(4,lsda)] ++
    heads finish (page+(bytes g.fields).length) (lsda+(bytes (lsdaFields g.1)).length) r

def rowsOf (groups : List Group) : List Stored := groups.flatMap (·.1)

/-- The whole table, in the order of its parts. -/
def table (common personalities : List Nat) (finish : Nat) (groups : List Group) : List UInt8 :=
  let names := 28+4*common.length
  let index := names+4*personalities.length
  let lsda := index+12*(groups.length+1)
  bytes [(4,1),(4,28),(4,common.length),(4,names),(4,personalities.length),(4,index),(4,groups.length+1)] ++
    (bytes (common.map (4,·)) ++ (bytes (personalities.map (4,·)) ++
      (bytes (heads finish (lsda+(bytes (lsdaFields (rowsOf groups))).length) lsda groups) ++
        (bytes (lsdaFields (rowsOf groups)) ++ groups.flatMap fun g => bytes g.fields))))

theorem bytes_length : ∀ r : List (Nat × Nat), (bytes r).length = (r.map (·.1)).sum
  | [] => rfl
  | (n,v) :: r => by simp [bytes_cons,bytes_length r]

theorem heads_length : ∀ (groups : List Group) (page lsda : Nat),
    (bytes (heads finish page lsda groups)).length = 12*(groups.length+1)
  | [], _, _ => by simp [heads,bytes_length]
  | g :: r, page, lsda => by
    rw [heads,bytes_append,List.length_append,heads_length r]
    simp [bytes_length]; omega

theorem lsda_fit : ∀ {g : List Stored}, (∀ r ∈ g, r.Fits) → ∀ x ∈ lsdaFields g, x.2 < 256^x.1 := by
  intro g ok x mem
  simp only [lsdaFields,List.mem_flatMap] at mem
  obtain ⟨r,hr,mem⟩ := mem
  have ⟨a,_,c⟩ := ok r hr
  cases e : r.lsda with
  | none => simp [e] at mem
  | some l =>
    simp only [e,List.mem_cons,List.not_mem_nil,or_false] at mem
    have := c l (by simp [e])
    rcases mem with rfl | rfl <;> simp <;> omega

theorem regular_fit {g : List Stored} (ok : ∀ r ∈ g, r.Fits) (n : g.length < 2^16) :
    ∀ x ∈ pageFields g, x.2 < 256^x.1 := by
  intro x mem
  simp only [pageFields,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at mem
  rcases mem with (rfl | rfl | rfl) | ⟨r,hr,rfl | rfl⟩
  · simp
  · simp
  · simpa using n
  · simpa using (ok r hr).1
  · simpa using (ok r hr).2.1

/-- A row's number leads to its encoding. -/
theorem readCompressed_holds {common own : List Nat} {start at_ : Nat}
    (named : ∀ i (h : i < own.length), field b (at_+4*i) 4 = .ok own[i]) :
    ∀ {l : List (Stored × Nat)} {p}, (∀ x ∈ l, x.2 < 2^8 ∧ (common ++ own)[x.2]? = some x.1.code ∧
      start ≤ x.1.start ∧ x.1.start-start < 2^24) → Holds b p (bytes (l.map (short start))) →
    readCompressed b common.toArray start at_ own.length l.length p = .ok (l.map fun x => (x.1.start,x.1.code))
  | [], _, _, _ => rfl
  | (r,i) :: l, p, ok, h => by
    obtain ⟨small,code,low,near⟩ := ok (r,i) (by simp)
    simp only at small code low near
    rw [List.map_cons,show short start (r,i) = (4,i*2^24+(r.start-start)) from rfl,bytes_cons] at h
    have ⟨h,rest⟩ := holds_append.mp h
    rw [le_length] at rest
    have word := field_le h (by omega)
    have rest := readCompressed_holds named (fun x m => ok x (by simp [m])) rest
    have high : (i*2^24+(r.start-start))/2^24 = i := by omega
    have low' : (i*2^24+(r.start-start))%2^24 = r.start-start := by omega
    have back : start+(r.start-start) = r.start := by omega
    by_cases inside : i < common.length
    · rw [List.getElem?_append_left inside] at code
      simp [readCompressed,word,high,low',back,code,rest]
    · rw [List.getElem?_append_right (by omega)] at code
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp code
      have none : common[i]? = none := by simp; omega
      simp [readCompressed,word,high,low',back,none,rest,lt,named _ lt,is]

theorem words_field : ∀ {vs : List Nat} {p}, (∀ c ∈ vs, c < 2^32) → Holds b p (bytes (vs.map (4,·))) →
    ∀ i (h : i < vs.length), field b (p+4*i) 4 = .ok vs[i]
  | v :: vs, p, ok, h, i, lt => by
    rw [List.map_cons,bytes_cons] at h
    have ⟨h,rest⟩ := holds_append.mp h
    rw [le_length] at rest
    cases i with
    | zero => exact field_le h (by simpa using ok v (by simp))
    | succ i =>
      have := words_field (fun c m => ok c (by simp [m])) rest i (by simpa using lt)
      rw [show p+4*(i+1) = p+4+4*i by omega]
      simpa using this

theorem readPage_group {common : List Nat} : ∀ {g : Group}, (∀ r ∈ g.1, r.Fits) → g.Fits common →
    Holds b p (bytes g.fields) →
    readPage b common.toArray (first g.1) p = .ok (g.1.map fun r => (r.start,r.code))
  | (g,.regular), ok, fit, h => readPage_holds (record_bytes (regular_fit ok fit)) h
  | (g,.compressed own numbers), ok, ⟨same,room,few,small,rows⟩, h => by
    simp only [Group.fields,bytes_append] at h
    have ⟨h,rest⟩ := holds_append.mp h
    have ⟨rowsAt,ownAt⟩ := holds_append.mp rest
    have pairs : (g.zip numbers).length = g.length := by simp [same]
    have size : (bytes ((g.zip numbers).map (short (first g)))).length = 4*g.length := by
      rw [bytes_length,List.map_map,show (Prod.fst ∘ short (first g)) = fun _ => 4 from rfl]
      rw [List.map_const',List.sum_replicate_nat,pairs,Nat.mul_comm]
    simp only [size,bytes_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,
      Nat.add_assoc] at rowsAt ownAt
    obtain ⟨a,_,k,h⟩ := record_read (record_bytes (by simp; omega)) h
    obtain ⟨c,_,k,h⟩ := record_read k h
    obtain ⟨d,_,k,h⟩ := record_read k h
    obtain ⟨e,_,k,h⟩ := record_read k h
    obtain ⟨f,_,k,h⟩ := record_read k h
    simp only [Nat.add_assoc,Nat.reduceAdd] at d e f
    have read := readCompressed_holds (words_field small ownAt) rows rowsAt
    rw [pairs] at read
    have codes : ((g.zip numbers).map fun x => (x.1.start,x.1.code)) = g.map fun r => (r.start,r.code) := by
      rw [show (fun x : Stored × Nat => (x.1.start,x.1.code)) = (fun r => (r.start,r.code)) ∘ Prod.fst from rfl,
        ← List.map_map,List.map_fst_zip (by omega)]
    rw [codes] at read
    simp [readPage,a,c,d,e,f,read]

theorem readPages_groups {common : List Nat} : ∀ {groups : List Group} {page lsda p : Nat},
    (∀ g ∈ groups, (∀ r ∈ g.1, r.Fits ∧ r.lsda.isSome = hasLsda r.code) ∧ g.Fits common) → finish < 2^32 →
    page+(groups.flatMap fun g => bytes g.fields).length < 2^32 →
    lsda+(bytes (lsdaFields (rowsOf groups))).length < 2^32 →
    Holds b p (bytes (heads finish page lsda groups)) → Holds b lsda (bytes (lsdaFields (rowsOf groups))) →
    Holds b page (groups.flatMap fun g => bytes g.fields) →
    field b (p+8) 4 = .ok lsda ∧
      readPages b common.toArray groups.length p lsda = .ok (rowsOf groups,finish)
  | [], page, lsda, p, _, end_, _, l32, h, _, _ => by
    have l32 : lsda < 2^32 := by omega
    obtain ⟨a,_,k,h⟩ := record_read (record_bytes (by simp; omega)) h
    obtain ⟨_,_,k,h⟩ := record_read k h
    obtain ⟨c,_,k,h⟩ := record_read k h
    simp only [Nat.add_assoc,Nat.reduceAdd] at c
    simp [readPages,a,c,rowsOf]
  | g :: r, page, lsda, p, ok, end_, p32, l32, h, l, pg => by
    have ⟨rows,fit⟩ := ok g (by simp)
    have split : lsdaFields (rowsOf (g :: r)) = lsdaFields g.1 ++ lsdaFields (rowsOf r) := by
      simp [rowsOf,lsdaFields]
    rw [split,bytes_append] at l l32
    rw [List.flatMap_cons] at pg p32
    rw [List.length_append] at l32 p32
    rw [heads,bytes_append] at h
    have ⟨h,h'⟩ := holds_append.mp h
    have ⟨l,l'⟩ := holds_append.mp l
    have ⟨pg,pg'⟩ := holds_append.mp pg
    simp only [bytes_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd] at h'
    simp only [← bytes_length] at h'
    have later := (readPages_groups (fun g m => ok g (by simp [m])) end_ (by omega) (by omega) h' l' pg').2
    have start : first g.1 < 2^32 := by
      unfold first
      cases e : g.1 with
      | nil => simp
      | cons s _ => simpa using (rows s (by simp [e])).1.1
    obtain ⟨a,_,k,h⟩ := record_read (record_bytes (by simp; omega)) h
    obtain ⟨c,_,k,h⟩ := record_read k h
    obtain ⟨d,_,k,h⟩ := record_read k h
    simp only [Nat.add_assoc,Nat.reduceAdd] at d
    refine ⟨d,?_⟩
    have page := readPage_group (fun r m => (rows r m).1) fit pg
    have lists := attach_holds (fun r m => (rows r m).2) (record_bytes (lsda_fit fun r m => (rows r m).1)) l
    simp [readPages,a,c,d,page,lists]
    exact ⟨_,_,⟨rfl,rfl⟩,rfl,by simp [later,rowsOf]⟩

end Unwinding
open Unwinding

/-- A table laid out in pages of either kind reads back as the rows that its
groups hold. -/
theorem readUnwind_table {common personalities : List Nat} {groups : List Group} {rows : List Unwind}
    (small : (table common personalities finish groups).length < 2^32) (end_ : finish < 2^32)
    (commons : ∀ c ∈ common, c < 2^32) (names : ∀ p ∈ personalities, p < 2^32)
    (ok : ∀ g ∈ groups, (∀ r ∈ g.1, r.Fits ∧ r.lsda.isSome = hasLsda r.code) ∧ g.Fits common)
    (loaded : (rowsOf groups).mapM (load base (personalities.map (base+·))) = .ok rows)
    (sorted : ordered (base+finish) rows = true) :
    readUnwind base (file (table common personalities finish groups)) = .ok ⟨rows,base+finish⟩ := by
  have at_ := holds_file (table common personalities finish groups)
  generalize file _ = b at at_ ⊢
  simp only [table,List.length_append,heads_length] at small
  simp only [table] at at_
  have ⟨h1,at_⟩ := holds_append.mp at_
  have ⟨h2,at_⟩ := holds_append.mp at_
  have ⟨h3,at_⟩ := holds_append.mp at_
  have ⟨h4,at_⟩ := holds_append.mp at_
  have ⟨h5,h6⟩ := holds_append.mp at_
  have words : ∀ vs : List Nat, (bytes (vs.map (4,·))).length = 4*vs.length := fun vs => by
    rw [bytes_length,many_size]
  have head : ∀ r : List (Nat × Nat), (bytes r).length = (r.map (·.1)).sum := bytes_length
  rw [heads_length] at h5 h6
  rw [words] at h3 h4 h5 h6 small
  rw [words] at h4 h5 h6 small
  rw [head [_,_,_,_,_,_,_]] at h2 h3 h4 h5 h6 small
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.zero_add] at h2 h3 h4 h5 h6 small
  have ⟨start,all⟩ := readPages_groups ok end_ (by omega) (by omega) h4 h5 h6
  have fitting : ∀ {vs : List Nat}, (∀ v ∈ vs, v < 2^32) → ∀ x ∈ vs.map (4,·), x.2 < 256^x.1 := by
    intro vs h x m
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
    simpa using h v mem
  have cs := readMany_holds (record_bytes (fitting commons)) h2
  have ps := readMany_holds (record_bytes (fitting names)) h3
  obtain ⟨f0,_,k,h1⟩ := record_read (record_bytes (by simp; omega)) h1
  obtain ⟨f1,_,k,h1⟩ := record_read k h1
  obtain ⟨f2,_,k,h1⟩ := record_read k h1
  obtain ⟨f3,_,k,h1⟩ := record_read k h1
  obtain ⟨f4,_,k,h1⟩ := record_read k h1
  obtain ⟨f5,_,k,h1⟩ := record_read k h1
  obtain ⟨f6,_,_,_⟩ := record_read k h1
  simp only [Nat.zero_add,Nat.reduceAdd] at f0 f1 f2 f3 f4 f5 f6
  simp [readUnwind,f0,f1,f2,f3,f4,f5,f6,cs,ps,start,all]
  exact ⟨_,_,⟨rfl,rfl⟩,_,loaded,by simp [sorted]⟩

end MachoLink.Tables
