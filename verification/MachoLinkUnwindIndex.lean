import MachoLinkRuntimeUnwind
import MachoLinkTablesUnwindPages

/-! libunwind's own search in `__unwind_info` finds the rows that a table was made of, however it is divided into pages.
`MachoLinkTablesUnwindPages` says the same of a reader that takes the whole table apart. -/
namespace MachoLink.Tables.Unwinding
open CoreLink
open MachoLink.Runtime (Found ascending exact_)
open MachoLink.Runtime.Compact (Index Row personalityIndex)

/-! ## Numbers at their places -/

theorem number_word {b : ByteArray} {p n v : Nat} {r : List (Nat × Nat)} (h : Holds b p (bytes ((n,v) :: r))) (fit : v < 256^n) :
    Relr.Elf.number b p n = v ∧ Holds b (p+n) (bytes r) := by
  rw [bytes_cons] at h
  have ⟨a,c⟩ := holds_append.mp h
  rw [le_length] at c
  exact ⟨number_le a fit,c⟩

/-- Entry `i` of a list whose entries all take `w` bytes. -/
theorem holds_nth {α : Type} {f : α → List (Nat × Nat)} {w : Nat} (size : ∀ x, (bytes (f x)).length = w) :
    ∀ {l : List α} {b p}, Holds b p (bytes (l.flatMap f)) → ∀ i (h : i < l.length), Holds b (p+w*i) (bytes (f l[i]))
  | x :: l, b, p, h, i, lt => by
    rw [List.flatMap_cons,bytes_append] at h
    have ⟨a,c⟩ := holds_append.mp h
    rw [size] at c
    cases i with
    | zero => exact a
    | succ i =>
      have := holds_nth size c i (by simpa using lt)
      rwa [show p+w*(i+1) = p+w+w*i by rw [Nat.mul_succ]; omega]

theorem holds_part {α : Type} {f : α → List UInt8} : ∀ {l : List α} {b p}, Holds b p (l.flatMap f) → ∀ i (h : i < l.length),
    Holds b (p+((l.take i).flatMap f).length) (f l[i])
  | x :: l, b, p, h, i, lt => by
    rw [List.flatMap_cons] at h
    have ⟨a,c⟩ := holds_append.mp h
    cases i with
    | zero => exact a
    | succ i =>
      have := holds_part c i (by simpa using lt)
      simpa [Nat.add_assoc] using this

theorem holds_map {α : Type} {f : α → Nat × Nat} {w : Nat} (size : ∀ x, (f x).1 = w) {l : List α} {b p}
    (h : Holds b p (bytes (l.map f))) (i : Nat) (lt : i < l.length) : Holds b (p+w*i) (bytes [f l[i]]) := by
  refine holds_nth (f := fun x => [f x]) (fun x => by simp [bytes_length,size]) ?_ i lt
  rwa [show l.flatMap (fun x => [f x]) = l.map f by clear h lt; induction l <;> simp_all [List.flatMap_cons]]

theorem flat_split {α β : Type} (f : α → List β) (l : List α) (i : Nat) (h : i < l.length) :
    l.flatMap f = (l.take i).flatMap f ++ (f l[i] ++ (l.drop (i+1)).flatMap f) := by
  rw [← List.flatMap_cons,← List.drop_eq_getElem_cons h,← List.flatMap_append,List.take_append_drop]

/-- What the index says of each page, and of the end. -/
theorem heads_at {finish : Nat} (end_ : finish < 2^32) : ∀ {groups : List Group} {b page lsda q}, (∀ g ∈ groups, first g.1 < 2^32) →
    page+(groups.flatMap fun g => bytes g.fields).length < 2^32 → lsda+(bytes (lsdaFields (rowsOf groups))).length < 2^32 →
    Holds b q (bytes (heads finish page lsda groups)) → ∀ p, p ≤ groups.length →
      Relr.Elf.number b (q+12*p) 4 = ((groups[p]?).map fun g => first g.1).getD finish ∧
      (p < groups.length → Relr.Elf.number b (q+12*p+4) 4 = page+((groups.take p).flatMap fun g => bytes g.fields).length) ∧
      Relr.Elf.number b (q+12*p+8) 4 = lsda+(bytes (lsdaFields (rowsOf (groups.take p)))).length
  | [], b, page, lsda, q, _, _, l32, h, p, le => by
    obtain rfl : p = 0 := by simpa using le
    have l32 : lsda < 2^32 := by omega
    obtain ⟨a,h⟩ := number_word h (by simpa using end_)
    obtain ⟨_,h⟩ := number_word h (by simp)
    obtain ⟨c,_⟩ := number_word h (by simpa using l32)
    exact ⟨a,by simp,by simpa [rowsOf,lsdaFields,bytes,Nat.add_assoc] using c⟩
  | g :: r, b, page, lsda, q, small, p32, l32, h, p, le => by
    have split : ∀ r, lsdaFields (rowsOf (g :: r)) = lsdaFields g.1 ++ lsdaFields (rowsOf r) := by simp [rowsOf,lsdaFields]
    rw [split,bytes_append,List.length_append] at l32
    rw [List.flatMap_cons,List.length_append] at p32
    rw [heads,bytes_append] at h
    have ⟨h,later⟩ := holds_append.mp h
    cases p with
    | zero =>
      obtain ⟨a,h⟩ := number_word h (by simpa using small g (by simp))
      obtain ⟨c,h⟩ := number_word h (by simp; omega)
      obtain ⟨d,_⟩ := number_word h (by simp; omega)
      exact ⟨a,fun _ => by simpa using c,by simpa [rowsOf,lsdaFields,bytes,Nat.add_assoc] using d⟩
    | succ p =>
      have twelve : (bytes [(4,first g.1),(4,page),(4,lsda)]).length = 12 := by simp [bytes_length]
      rw [twelve] at later
      obtain ⟨a,c,d⟩ := heads_at end_ (fun g m => small g (by simp [m])) (by omega) (by omega) later p (by simpa using le)
      rw [show q+12*(p+1) = q+12+12*p by omega]
      refine ⟨by simpa using a,fun lt => ?_,?_⟩
      · rw [c (by simpa using lt)]; simp [Nat.add_assoc]
      · rw [d,List.take_succ_cons,split,bytes_append,List.length_append,Nat.add_assoc]

/-! ## The search for an exception table -/

theorem exact_eq {key : Nat → Nat} {n i : Nat} (step : ∀ i j, i < j → j < n → key i < key j) (lt : i < n) :
    ∀ fuel lo hi, hi-lo ≤ fuel → lo ≤ i → i < hi → hi ≤ n → exact_ key (key i) fuel lo hi = some i := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro lo hi enough a b c
    unfold exact_
    rw [ite_eq_left (by omega)]
    simp only
    rcases Nat.lt_trichotomy ((lo+hi)/2) i with less | eq | more
    · have := step _ _ less lt
      rw [ite_eq_right (by omega),ite_eq_left this]
      exact ih _ _ (by omega) (by omega) b c
    · rw [eq,ite_eq_left rfl]
    · have := step _ _ more (by omega)
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact ih _ _ (by omega) a (by omega) (by omega)

/-- The rows with an exception table. -/
def tabled (g : List Stored) : List (Nat × Nat) := g.filterMap fun r => r.lsda.map (r.start,·)

theorem lsda_pairs (g : List Stored) : lsdaFields g = (tabled g).flatMap fun x => [(4,x.1),(4,x.2)] := by
  induction g with
  | nil => rfl
  | cons r g ih =>
    have : lsdaFields (r :: g) = lsdaFields [r] ++ lsdaFields g := by simp [lsdaFields]
    rw [this,ih]
    cases h : r.lsda <;> simp [lsdaFields,tabled,h]

theorem pairs_length (l : List (Nat × Nat)) : (bytes (l.flatMap fun x => [(4,x.1),(4,x.2)])).length = 8*l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,bytes_append,List.length_append,ih]; simp [bytes_length]; omega

/-- Each row starts after the one before it. -/
def Rising (l : List Stored) : Prop := l.Pairwise fun a b => a.start < b.start

theorem tabled_rising {g : List Stored} (h : Rising g) : (tabled g).Pairwise fun a b => a.1 < b.1 := by
  unfold tabled
  rw [List.pairwise_filterMap]
  refine h.imp fun {a b} lt x hx y hy => ?_
  simp only [Option.map_eq_some_iff] at hx hy
  obtain ⟨_,_,rfl⟩ := hx
  obtain ⟨_,_,rfl⟩ := hy
  exact lt

/-! ## The rows that the search finds -/

/-- What a table is made of. -/
structure Made (common personalities : List Nat) (finish : Nat) (groups : List Group) : Prop where
  small : (table common personalities finish groups).length < 2^32
  end_ : finish < 2^32
  commons : common.length ≤ 127 ∧ ∀ c ∈ common, c < 2^32
  names : ∀ p ∈ personalities, p < 2^32
  pages : ∀ g ∈ groups, (∀ r ∈ g.1, r.Fits ∧ r.lsda.isSome = hasLsda r.code) ∧ g.Fits common ∧ g.1 ≠ []
  rising : Rising (rowsOf groups)
  ends : ∀ r ∈ rowsOf groups, r.start ≤ finish

/-- What the unwinder learns from a row. -/
def foundIn (base : Nat) (personalities : List Nat) (r : Stored) : Found :=
  ⟨base+r.start,r.code,if personalityIndex r.code = 0 then none else (personalities[personalityIndex r.code-1]?).map (base+·),
    r.lsda.map (base+·),none⟩

theorem hasLsda_eq (code : Nat) : Runtime.Compact.hasLsda code = hasLsda code := by
  have : hasLsda code = decide (code/2^30%2 = 1) := by
    simp only [hasLsda,codeWidths,unpack,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq]
    congr 2
    omega
  rw [this,Runtime.Compact.hasLsda,Bool.beq_eq_decide_eq]

/-- Where the parts of a table start. -/
def indexOf (b : ByteArray) (t : Runtime.Table) (base : Nat) (common personalities : List Nat) (groups : List Group) : Index :=
  ⟨b,t,base,28,common.length,28+4*common.length,personalities.length,28+4*common.length+4*personalities.length,groups.length+1⟩

def lsdasAt (common personalities : List Nat) (groups : List Group) : Nat :=
  28+4*common.length+4*personalities.length+12*(groups.length+1)

def pagesAt (common personalities : List Nat) (groups : List Group) : Nat :=
  lsdasAt common personalities groups+(bytes (lsdaFields (rowsOf groups))).length

/-- What the search needs of page `p`. -/
structure Paged (b : ByteArray) (t : Runtime.Table) (x : Index) (g : Group) (p : Nat) : Prop where
  first : x.first p = first g.1
  holds : Holds b (t.offset+x.page p) (bytes g.fields)
  room : x.page p+(bytes g.fields).length ≤ t.size
  lsdas : x.lsdas (p+1) = x.lsdas p+8*(tabled g.1).length
  lists : Holds b (t.offset+x.lsdas p) (bytes ((tabled g.1).flatMap fun x => [(4,x.1),(4,x.2)]))
  listed : x.lsdas (p+1) ≤ t.size

variable {b : ByteArray} {t : Runtime.Table} {base finish : Nat} {common personalities : List Nat} {groups : List Group}

theorem words_length (l : List Nat) : (bytes (l.map (4,·))).length = 4*l.length := by rw [bytes_length,many_size]

theorem table_parts (h : Holds b t.offset (table common personalities finish groups)) :
    Holds b t.offset (bytes [(4,1),(4,28),(4,common.length),(4,28+4*common.length),(4,personalities.length),
      (4,28+4*common.length+4*personalities.length),(4,groups.length+1)]) ∧
    Holds b (t.offset+28) (bytes (common.map (4,·))) ∧
    Holds b (t.offset+(28+4*common.length)) (bytes (personalities.map (4,·))) ∧
    Holds b (t.offset+(28+4*common.length+4*personalities.length))
      (bytes (heads finish (pagesAt common personalities groups) (lsdasAt common personalities groups) groups)) ∧
    Holds b (t.offset+lsdasAt common personalities groups) (bytes (lsdaFields (rowsOf groups))) ∧
    Holds b (t.offset+pagesAt common personalities groups) (groups.flatMap fun g => bytes g.fields) := by
  simp only [table] at h
  have ⟨h1,h⟩ := holds_append.mp h
  have ⟨h2,h⟩ := holds_append.mp h
  have ⟨h3,h⟩ := holds_append.mp h
  have ⟨h4,h⟩ := holds_append.mp h
  have ⟨h5,h6⟩ := holds_append.mp h
  rw [heads_length] at h5 h6
  rw [words_length] at h3 h4 h5 h6
  rw [words_length] at h4 h5 h6
  rw [bytes_length [_,_,_,_,_,_,_]] at h2 h3 h4 h5 h6
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.add_assoc] at h1 h2 h3 h4 h5 h6
  refine ⟨by simpa only [Nat.add_assoc] using h1,h2,h3,by simpa only [pagesAt,lsdasAt,Nat.add_assoc] using h4,
    by simpa only [lsdasAt,Nat.add_assoc] using h5,by simpa only [pagesAt,lsdasAt,Nat.add_assoc] using h6⟩

theorem table_length_eq : (table common personalities finish groups).length =
    pagesAt common personalities groups+(groups.flatMap fun g => bytes g.fields).length := by
  simp only [table,List.length_append,heads_length,words_length,pagesAt,lsdasAt]
  rw [bytes_length [_,_,_,_,_,_,_]]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd]
  omega

theorem rows_split (groups : List Group) (p : Nat) (h : p < groups.length) :
    rowsOf groups = rowsOf (groups.take p) ++ (groups[p].1 ++ rowsOf (groups.drop (p+1))) := by
  exact flat_split _ _ _ h

theorem lsda_append (g r : List Stored) : lsdaFields (g ++ r) = lsdaFields g ++ lsdaFields r := by simp [lsdaFields]

theorem lsdas_length (g : List Stored) : (bytes (lsdaFields g)).length = 8*(tabled g).length := by rw [lsda_pairs,pairs_length]

theorem paged (m : Made common personalities finish groups) (h : Holds b t.offset (table common personalities finish groups))
    (room : (table common personalities finish groups).length ≤ t.size) (p : Nat) (lt : p < groups.length) :
    Paged b t (indexOf b t base common personalities groups) groups[p] p := by
  obtain ⟨-,-,-,h4,h5,h6⟩ := table_parts h
  have small := m.small
  rw [table_length_eq] at room small
  have p32 : pagesAt common personalities groups = lsdasAt common personalities groups+(bytes (lsdaFields (rowsOf groups))).length := rfl
  have starts : ∀ g ∈ groups, first g.1 < 2^32 := fun g mem => by
    unfold first
    cases e : g.1 with
    | nil => simp
    | cons s _ => simpa using ((m.pages g mem).1 s (by simp [e])).1.1
  have here := heads_at m.end_ starts small (by omega) h4 p (Nat.le_of_lt lt)
  have next := heads_at m.end_ starts small (by omega) h4 (p+1) lt
  have at_ : ∀ k, t.offset+(28+4*common.length+4*personalities.length)+k = t.offset+(28+4*common.length+4*personalities.length+k) := fun _ => by omega
  have split := rows_split groups p lt
  have whole : groups.flatMap (fun g => bytes g.fields) = ((groups.take p).flatMap fun g => bytes g.fields) ++
      (bytes groups[p].fields ++ (groups.drop (p+1)).flatMap fun g => bytes g.fields) := flat_split _ _ _ lt
  have page : (indexOf b t base common personalities groups).page p = pagesAt common personalities groups+((groups.take p).flatMap fun g => bytes g.fields).length := by
    rw [← here.2.1 lt]; simp only [Index.page,Index.word,indexOf]; congr 1; omega
  have lsdas : (indexOf b t base common personalities groups).lsdas p = lsdasAt common personalities groups+(bytes (lsdaFields (rowsOf (groups.take p)))).length := by
    rw [← here.2.2]; simp only [Index.lsdas,Index.word,indexOf]; congr 1; omega
  have lsdas' : (indexOf b t base common personalities groups).lsdas (p+1) = lsdasAt common personalities groups+(bytes (lsdaFields (rowsOf (groups.take (p+1))))).length := by
    rw [← next.2.2]; simp only [Index.lsdas,Index.word,indexOf]; congr 1; omega
  have more : rowsOf (groups.take (p+1)) = rowsOf (groups.take p) ++ groups[p].1 := by
    rw [List.take_succ_eq_append_getElem lt]; simp only [rowsOf,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [more,lsda_append,bytes_append,List.length_append,← Nat.add_assoc,← lsdas,lsdas_length groups[p].1] at lsdas'
  have total := congrArg (fun l => (bytes (lsdaFields l)).length) split
  simp only [lsda_append,bytes_append,List.length_append,lsdas_length groups[p].1] at total
  have total' := congrArg List.length whole
  simp only [List.length_append] at total'
  rw [split,lsda_append,lsda_append,bytes_append,bytes_append] at h5
  have h5 := (holds_append.mp (holds_append.mp h5).2).1
  refine ⟨?_,?_,by omega,lsdas',?_,by omega⟩
  · have := here.1
    rw [List.getElem?_eq_getElem lt] at this
    simp only [Option.map_some,Option.getD_some] at this
    rw [← this]; simp only [Index.first,Index.word,indexOf]; congr 1; omega
  · rw [page,← Nat.add_assoc]; exact holds_part h6 p lt
  · rw [lsdas,← lsda_pairs,← Nat.add_assoc]; exact h5

/-- What the search finds in page `p`. -/
structure Rowed (x : Index) (g : Group) (p : Nat) : Prop where
  count : x.count p = g.1.length
  inside : x.inside p = true
  key : ∀ e (h : e < g.1.length), x.key p e = g.1[e].start
  code : ∀ e (h : e < g.1.length), x.encoding p e = some g.1[e].code

theorem holds_word {b : ByteArray} {t : Runtime.Table} {x : Index} (hb : x.bytes = b) (ht : x.table = t) {p v : Nat}
    (h : Holds b (t.offset+p) (bytes [(4,v)])) (fit : v < 2^32) : x.word p = v := by
  subst hb ht; exact (number_word h (by simpa using fit)).1

theorem fields_length (g : List Stored) : (bytes (g.flatMap fun r => [(4,r.start),(4,r.code)])).length = 8*g.length := by
  induction g with
  | nil => rfl
  | cons r g ih => rw [List.flatMap_cons,bytes_append,List.length_append,ih,List.length_cons]; simp [bytes_length]; omega

theorem rowed {x : Index} (hb : x.bytes = b) (ht : x.table = t) (own : ∀ i (h : i < common.length), x.word (x.common+4*i) = common[i])
    (count : x.commonCount = common.length) {p : Nat} {g : Group} (page : Paged b t x g p) (rows : ∀ r ∈ g.1, r.Fits)
    (fit : g.Fits common) (some_ : g.1 ≠ []) : Rowed x g p := by
  have pos : 0 < g.1.length := List.length_pos_iff.mpr some_
  have half : ∀ {q v r}, Holds b (t.offset+q) (bytes ((2,v) :: r)) → v < 2^16 → x.half q = v ∧ Holds b (t.offset+(q+2)) (bytes r) := by
    intro q v r h lt
    have := number_word h (by simpa using lt)
    exact ⟨by subst hb ht; exact this.1,by rw [← Nat.add_assoc]; exact this.2⟩
  have word : ∀ {q v r}, Holds b (t.offset+q) (bytes ((4,v) :: r)) → v < 2^32 → x.word q = v ∧ Holds b (t.offset+(q+4)) (bytes r) := by
    intro q v r h lt
    have := number_word h (by simpa using lt)
    exact ⟨by subst hb ht; exact this.1,by rw [← Nat.add_assoc]; exact this.2⟩
  have h := page.holds
  have room := page.room
  have ts : x.table.size = t.size := by rw [ht]
  obtain ⟨g,kind⟩ := g
  cases kind with
  | regular =>
    simp only [Group.fields,Group.Fits,pageFields] at h fit room pos rows
    rw [bytes_append,List.length_append] at room
    simp only [List.cons_append,List.nil_append] at h
    obtain ⟨a,h⟩ := word h (by decide)
    obtain ⟨c,h⟩ := half h (by decide)
    obtain ⟨d,h⟩ := half h fit
    have eight : ∀ r : Stored, (bytes [(4,r.start),(4,r.code)]).length = 8 := fun r => by simp [bytes_length]
    have total := fields_length g
    rw [total] at room
    simp only [bytes_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd] at room
    have entries : x.entries p = x.page p+8 := by rw [Index.entries,c]
    have count' : x.count p = g.length := d
    have plain : x.compressed p = false := by simp [Index.compressed,a]
    have at_ : ∀ e (lt : e < g.length), x.word (x.entries p+8*e) = g[e].start ∧ x.word (x.entries p+8*e+4) = g[e].code := by
      intro e lt
      have := holds_nth eight h e lt
      have fits := rows g[e] (List.getElem_mem lt)
      rw [show t.offset+(x.page p+4+2+2)+8*e = t.offset+(x.page p+8+8*e) by omega] at this
      obtain ⟨k,this⟩ := word this fits.1
      obtain ⟨c,_⟩ := word this fits.2.1
      rw [entries]; exact ⟨k,c⟩
    refine ⟨count',?_,fun e lt => ?_,fun e lt => ?_⟩
    · simp only [Index.inside,a,count',entries,ts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Nat.reduceEqDiff,ite_false,true_and]
      omega
    · simp only [Index.key,plain,Bool.false_eq_true,ite_false,(at_ e lt).1]
    · simp only [Index.encoding,plain,Bool.false_eq_true,ite_false,(at_ e lt).2]
  | compressed locals numbers =>
    obtain ⟨same,wide,few,small,named⟩ := fit
    simp only [Group.fields] at h room pos rows same wide few named
    rw [bytes_append,bytes_append,List.length_append,List.length_append] at room
    rw [bytes_append,bytes_append] at h
    have ⟨h,rest⟩ := holds_append.mp h
    have ⟨h1,h2⟩ := holds_append.mp rest
    have pairs : (g.zip numbers).length = g.length := by simp [same]
    have size : (bytes ((g.zip numbers).map (short (Unwinding.first g)))).length = 4*g.length := by
      rw [bytes_length,List.map_map,show (Prod.fst ∘ short (Unwinding.first g)) = fun _ => 4 from rfl]
      rw [List.map_const',List.sum_replicate_nat,pairs,Nat.mul_comm]
    have size' := words_length locals
    rw [size] at h2 room
    rw [size'] at room
    simp only [bytes_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.add_assoc] at h1 h2 room
    obtain ⟨a,h⟩ := word h (by decide)
    obtain ⟨c,h⟩ := half h (by decide)
    obtain ⟨d,h⟩ := half h (by omega)
    obtain ⟨e',h⟩ := half h wide
    obtain ⟨f,_⟩ := half h few
    have entries : x.entries p = x.page p+12 := by rw [Index.entries,c]
    have count' : x.count p = g.length := d
    have packed : x.compressed p = true := by simp [Index.compressed,a]
    have at_ : ∀ e (lt : e < g.length) (lt' : e < numbers.length), x.word (x.entries p+4*e) = numbers[e]*2^24+(g[e].start-Unwinding.first g) := by
      intro e lt lt'
      have := holds_map (f := short (Unwinding.first g)) (w := 4) (fun _ => rfl) h1 e (by omega)
      rw [List.getElem_zip] at this
      have fits := named (g[e],numbers[e]) (by rw [List.mem_iff_getElem]; exact ⟨e,by omega,by rw [List.getElem_zip]⟩)
      rw [entries]
      refine (word (r := []) ?_ ?_).1
      · rw [show t.offset+(x.page p+12+4*e) = t.offset+(x.page p+12)+4*e by omega]; exact this
      · have := fits.1; have := fits.2.2.2; simp only at *; omega
    have fits : ∀ e (lt : e < g.length) (lt' : e < numbers.length), _ := fun e lt lt' =>
      named (g[e],numbers[e]) (by rw [List.mem_iff_getElem]; exact ⟨e,by omega,by rw [List.getElem_zip]⟩)
    refine ⟨count',?_,fun e lt => ?_,fun e lt => ?_⟩ <;> try change e < g.length at lt
    · simp only [Index.inside,a,count',entries,ts,e',f,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,ite_true]
      omega
    · obtain ⟨_,_,low,near⟩ := fits e lt (by omega)
      have := at_ e lt (by omega)
      simp only at low near
      simp only [Index.key,packed,ite_true,this,page.first]
      omega
    · obtain ⟨one,code,low,near⟩ := fits e lt (by omega)
      have := at_ e lt (by omega)
      simp only at low near code one
      have high : (numbers[e]*2^24+(g[e].start-Unwinding.first g))/2^24 = numbers[e] := by omega
      simp only [Index.encoding,packed,ite_true,this,high,count,f,e']
      by_cases inside : numbers[e] < common.length
      · rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside] at code
        rw [ite_eq_left inside,own _ inside,Option.some.inj code]
      · rw [List.getElem?_append_right (by omega)] at code
        obtain ⟨lt',is⟩ := List.getElem?_eq_some_iff.mp code
        rw [ite_eq_right inside,ite_eq_left lt',← is]
        congr 1
        refine holds_word hb ht ?_ (small _ (List.getElem_mem lt'))
        have := holds_map (f := fun v => (4,v)) (w := 4) (fun _ => rfl) h2 _ lt'
        rwa [show t.offset+(x.page p+(12+4*g.length)+4*(numbers[e]-common.length)) =
          t.offset+(x.page p+(12+4*g.length))+4*(numbers[e]-common.length) by omega]

/-- The exception table of a row. -/
theorem lsda_found {x : Index} (hb : x.bytes = b) (ht : x.table = t) {p : Nat} {g : Group} (page : Paged b t x g p) (rows : ∀ r ∈ g.1, r.Fits)
    (rising : Rising g.1) {r : Stored} (mem : r ∈ g.1) {a : Nat} (is : r.lsda = some a) : x.lsda p r.start = some (x.base+a) := by
  have inside : (r.start,a) ∈ tabled g.1 := List.mem_filterMap.mpr ⟨r,mem,by simp [is]⟩
  obtain ⟨i,lt,at_⟩ := List.mem_iff_getElem.mp inside
  have word : ∀ j (lt : j < (tabled g.1).length), x.word (x.lsdas p+8*j) = (tabled g.1)[j].1 ∧ x.word (x.lsdas p+8*j+4) = (tabled g.1)[j].2 := by
    intro j lt
    have := holds_nth (f := fun x : Nat × Nat => [(4,x.1),(4,x.2)]) (w := 8) (fun x => by simp [bytes_length]) page.lists j lt
    obtain ⟨s,ms,hs⟩ := List.mem_filterMap.mp (List.getElem_mem lt)
    obtain ⟨c,hc,e⟩ := Option.map_eq_some_iff.mp hs
    have fits := rows s ms
    rw [← e] at this ⊢
    have ⟨k,this⟩ := number_word this (by simpa using fits.1)
    have ⟨l,_⟩ := number_word this (by simpa using fits.2.2 c (by simp [hc]))
    subst hb ht
    exact ⟨by rw [Index.word,← k]; congr 1; omega,by rw [Index.word,← l]; congr 1; omega⟩
  have more := page.lsdas
  have listed := page.listed
  have search : exact_ (fun i => x.word (x.lsdas p+8*i)) r.start (tabled g.1).length 0 (tabled g.1).length = some i := by
    have key : r.start = (fun i => x.word (x.lsdas p+8*i)) i := by simp only [(word i lt).1,at_]
    rw [key]
    refine exact_eq (fun j k l m => ?_) lt _ _ _ (by omega) (Nat.zero_le _) lt (Nat.le_refl _)
    simp only [(word j (by omega)).1,(word k m).1]
    exact List.pairwise_iff_getElem.mp (tabled_rising rising) j k (by omega) m l
  have count : (x.lsdas (p+1)-x.lsdas p)/8 = (tabled g.1).length := by omega
  have ok : x.lsdas p ≤ x.lsdas (p+1) ∧ x.lsdas (p+1) ≤ x.table.size ∧ (x.lsdas (p+1)-x.lsdas p)%8 = 0 := by rw [ht]; omega
  simp only [Index.lsda,guard,ok,and_self,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some,count,search,(word i lt).2,at_]

/-- Row `i` with the place where the next one starts. -/
def nextOf (finish : Nat) (rows : List Stored) (i : Nat) : Nat := ((rows[i+1]?).map (·.start)).getD finish

/-- The page of a row. -/
theorem page_of : ∀ {groups : List Group} {i : Nat}, i < (rowsOf groups).length →
    ∃ p, ∃ lt : p < groups.length, ∃ e, e < groups[p].1.length ∧ i = (rowsOf (groups.take p)).length+e
  | [], i, lt => by simp [rowsOf] at lt
  | g :: r, i, lt => by
    simp only [rowsOf,List.flatMap_cons,List.length_append] at lt
    by_cases here : i < g.1.length
    · exact ⟨0,by simp,i,here,by simp [rowsOf]⟩
    · obtain ⟨p,lp,e,le,is⟩ := page_of (groups := r) (i := i-g.1.length) (by simp only [rowsOf]; omega)
      refine ⟨p+1,by simpa using lp,e,by simpa using le,?_⟩
      simp only [rowsOf,List.take_succ_cons,List.flatMap_cons,List.length_append] at is ⊢
      omega

/-- **libunwind finds each row of a table**, from its start to the next one's. -/
theorem searched (m : Made common personalities finish groups) (h : Holds b t.offset (table common personalities finish groups))
    (room : (table common personalities finish groups).length ≤ t.size) : ∃ x, Runtime.Compact.read b t base = .ok x ∧ x.Ordered ∧
      ∀ i (lt : i < (rowsOf groups).length), personalityIndex (rowsOf groups)[i].code ≤ personalities.length →
        some ⟨foundIn base personalities (rowsOf groups)[i],base+nextOf finish (rowsOf groups) i⟩ ∈ x.all := by
  let x := indexOf b t base common personalities groups
  have hb : x.bytes = b := rfl
  have ht : x.table = t := rfl
  obtain ⟨h1,h2,h3,h4,_,_⟩ := table_parts h
  have small := m.small
  have size := table_length_eq (common := common) (personalities := personalities) (finish := finish) (groups := groups)
  have p32 : pagesAt common personalities groups = lsdasAt common personalities groups+(bytes (lsdaFields (rowsOf groups))).length := rfl
  have l32 : lsdasAt common personalities groups = 28+4*common.length+4*personalities.length+12*(groups.length+1) := rfl
  have own : ∀ i (h : i < common.length), x.word (x.common+4*i) = common[i] := fun i lt => by
    refine holds_word hb ht ?_ (m.commons.2 _ (List.getElem_mem lt))
    rw [← Nat.add_assoc]; exact holds_map (f := fun v => (4,v)) (fun _ => rfl) h2 i lt
  have names : ∀ i (h : i < personalities.length), x.word (x.personalities+4*i) = personalities[i] := fun i lt => by
    refine holds_word hb ht ?_ (m.names _ (List.getElem_mem lt))
    rw [← Nat.add_assoc]; exact holds_map (f := fun v => (4,v)) (fun _ => rfl) h3 i lt
  have pages : ∀ p (lt : p < groups.length), Paged b t x groups[p] p ∧ Rowed x groups[p] p := fun p lt => by
    have page := paged (base := base) m h room p lt
    have ⟨rows,fit,some_⟩ := m.pages _ (List.getElem_mem lt)
    exact ⟨page,rowed hb ht own rfl page (fun r mem => (rows r mem).1) fit some_⟩
  -- The place of a page's rows in the whole list.
  have place : ∀ p (lt : p < groups.length) e (le : e < groups[p].1.length), (rowsOf groups)[(rowsOf (groups.take p)).length+e]? = some groups[p].1[e] := by
    intro p lt e le
    rw [rows_split groups p lt,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left le,List.getElem?_eq_getElem le]
  have after : ∀ p (lt : p < groups.length), (rowsOf groups)[(rowsOf (groups.take p)).length+groups[p].1.length]? = (rowsOf (groups.drop (p+1)))[0]? := by
    intro p lt
    conv => lhs; rw [rows_split groups p lt]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  -- The index says where the next page starts.
  have top : ∀ p, p ≤ groups.length → x.first p = ((groups[p]?).map fun g => first g.1).getD finish := fun p le => by
    have starts : ∀ g ∈ groups, first g.1 < 2^32 := fun g mem => by
      unfold first
      cases e : g.1 with
      | nil => simp
      | cons s _ => simpa using ((m.pages g mem).1 s (by simp [e])).1.1
    rw [← (heads_at m.end_ starts (by omega) (by omega) h4 p le).1]
    simp only [Index.first,Index.word,x,indexOf]; congr 1; omega
  have begins : ∀ g ∈ groups, ∀ r, first (g.1 ++ r) = first g.1 ∧ (g.1 ++ r)[0]? = g.1[0]? ∧ (g.1[0]?).map (·.start) = some (first g.1) := by
    intro g mem r
    have := (m.pages g mem).2.2
    cases e : g.1 with
    | nil => exact absurd e this
    | cons s l => simp [first]
  have stop : ∀ p (lt : p < groups.length) e, e < groups[p].1.length →
      x.stop p e = nextOf finish (rowsOf groups) ((rowsOf (groups.take p)).length+e) := by
    intro p lt e le
    obtain ⟨_,row⟩ := pages p lt
    unfold Index.stop nextOf
    rw [row.count]
    split
    · next more => rw [row.key _ more,Nat.add_assoc,place p lt _ more]; rfl
    · next last =>
      rw [show (rowsOf (groups.take p)).length+e+1 = (rowsOf (groups.take p)).length+groups[p].1.length by omega,after p lt,top (p+1) lt]
      by_cases more : p+1 < groups.length
      · rw [List.drop_eq_getElem_cons more,List.getElem?_eq_getElem more]
        have := begins _ (List.getElem_mem more) (rowsOf (groups.drop (p+1+1)))
        rw [show rowsOf (groups[p+1] :: groups.drop (p+1+1)) = groups[p+1].1 ++ rowsOf (groups.drop (p+1+1)) from rfl,this.2.1,this.2.2]
        rfl
      · rw [List.drop_eq_nil_of_le (by omega),List.getElem?_eq_none (by omega)]; rfl
  have rising : ∀ p (lt : p < groups.length), Rising groups[p].1 := fun p lt => by
    have := m.rising
    rw [rows_split groups p lt] at this
    exact (List.pairwise_append.mp (List.pairwise_append.mp this).2.1).1
  have before : ∀ (i j : Nat) (r s : Stored), (rowsOf groups)[i]? = some r → (rowsOf groups)[j]? = some s → i < j → r.start < s.start := by
    intro i j r s hr hs lt
    obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp hr
    obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp hs
    exact List.pairwise_iff_getElem.mp m.rising i j li lj lt
  have ordered : x.Ordered := ⟨fun p lt => by
    replace lt : p < groups.length := lt
    obtain ⟨page,row⟩ := pages p lt
    have pos := List.length_pos_iff.mpr (m.pages _ (List.getElem_mem lt)).2.2
    refine ⟨row.inside,?_,fun e le => ?_,?_⟩
    · rw [row.key 0 pos,page.first]
      have := (begins _ (List.getElem_mem lt) []).2.2
      rw [List.getElem?_eq_getElem pos] at this
      exact Option.some.inj this
    · rw [row.count] at le
      rw [row.key e (by omega),row.key (e+1) (by omega)]
      exact Nat.le_of_lt (List.pairwise_iff_getElem.mp (rising p lt) _ _ _ _ (Nat.lt_succ_self e))
    · rw [row.count]
      have := stop p lt (groups[p].1.length-1) (by omega)
      rw [Index.stop,row.count,ite_eq_right (by omega)] at this
      rw [this,row.key _ (by omega)]
      have here := place p lt (groups[p].1.length-1) (by omega)
      unfold nextOf
      cases e : (rowsOf groups)[(rowsOf (groups.take p)).length+(groups[p].1.length-1)+1]? with
      | none => exact m.ends _ (List.mem_of_getElem? here)
      | some s => exact Nat.le_of_lt (before _ _ _ _ here e (Nat.lt_succ_self _))⟩
  refine ⟨x,?_,ordered,fun i lt known => ?_⟩
  · have word : ∀ {q v r}, Holds b (t.offset+q) (bytes ((4,v) :: r)) → v < 2^32 → Relr.Elf.number b (t.offset+q) 4 = v ∧ Holds b (t.offset+(q+4)) (bytes r) := by
      intro q v r h lt
      have := number_word h (by simpa using lt)
      exact ⟨this.1,by rw [← Nat.add_assoc]; exact this.2⟩
    obtain ⟨a0,h1⟩ := word (q := 0) h1 (by decide)
    obtain ⟨a1,h1⟩ := word h1 (by decide)
    obtain ⟨a2,h1⟩ := word h1 (by omega)
    obtain ⟨a3,h1⟩ := word h1 (by omega)
    obtain ⟨a4,h1⟩ := word h1 (by omega)
    obtain ⟨a5,h1⟩ := word h1 (by omega)
    obtain ⟨a6,_⟩ := word h1 (by omega)
    simp only [Nat.zero_add,Nat.add_zero,Nat.reduceAdd] at a0 a1 a2 a3 a4 a5 a6
    have := m.commons.1
    have arrays : (28+4*common.length ≤ t.size ∧ 28+4*common.length+4*personalities.length ≤ t.size) ∧
      28+4*common.length+4*personalities.length+12*(groups.length+1) ≤ t.size := by omega
    simp [Runtime.Compact.read,a0,a1,a2,a3,a4,a5,a6,this,arrays,show 28 ≤ t.size by omega,x,indexOf]
  · have := page_of lt
    obtain ⟨p,lp,e,le,rfl⟩ := this
    obtain ⟨page,row⟩ := pages p lp
    have ⟨good,_,_⟩ := m.pages _ (List.getElem_mem lp)
    have here := place p lp e le
    have same := (List.getElem?_eq_some_iff.mp here).2
    rw [same] at known ⊢
    have mem := List.getElem_mem le
    simp only [Index.all,Index.rows,List.mem_flatMap,List.mem_map,List.mem_range]
    refine ⟨p,lp,e,by rw [row.count]; exact le,?_⟩
    rw [Option.map_eq_some_iff]
    refine ⟨_,?_,by rw [stop p lp e le]; rfl⟩
    have lsda : (if Runtime.Compact.hasLsda groups[p].1[e].code then (x.lsda p groups[p].1[e].start).map some else some none) =
        some (groups[p].1[e].lsda.map (base+·)) := by
      have flag := (good _ mem).2
      rw [hasLsda_eq,← flag]
      cases is : groups[p].1[e].lsda with
      | none => rfl
      | some a => rw [lsda_found hb ht page (fun r m => (good r m).1) (rising p lp) mem is]; rfl
    have person : x.personality groups[p].1[e].code = some (if personalityIndex groups[p].1[e].code = 0 then none
        else (personalities[personalityIndex groups[p].1[e].code-1]?).map (base+·)) := by
      unfold Index.personality
      cases k : personalityIndex groups[p].1[e].code with
      | zero => rfl
      | succ k' =>
        rw [k] at known
        have less : k' < personalities.length := by omega
        simp [less,names k' less,show x.personalityCount = personalities.length from rfl,show x.base = base from rfl]
    simp only [Index.entry,row.code e le,row.key e le,Option.bind_some,lsda,person,Option.map_some]
    rfl

#print axioms searched

end MachoLink.Tables.Unwinding
