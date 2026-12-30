import MachoChainRead
import MachoLinkBaldChained

/-! What dyld finds in the whole table: the pointers of all segments. -/
open CoreLink (Region field)
open MachoLink (Pointer View)
open MachoLink.Tables
open MachoLink.Tables.Chain (Slot pageStarts importSize)
open MachoLink.Image (chains segmentPointers readImport Format)
open MachoLink.Bald.Chained
namespace MachoChainedReads
open MachoChainRecord (raw raw_record)
open MachoChainTable MachoChainWhole
set_option linter.unusedSimpArgs false

/-- What a segment's page starts are: none if it has no pointers, or those of chains that say `ps`. -/
structure Part (b : ByteArray) (f : Format) (base page : Nat) (imports : Array MachoLink.Image.Import) (r : Region) (x : Nat × List Nat) (ps : List Pointer) : Prop where
  none_ : x.2 = [] → ps = []
  some_ : x.2 ≠ [] → base+x.1 = r.address ∧ x.1 < 2^64 ∧ x.2.length < 2^16 ∧ x.2.length*page < r.size+page ∧
    ∃ (cf : Chain.Format) (groups : List (List (Nat × Slot))) (words : List Write) (pss : List (List Pointer)),
      cf.arm64e = signs f ∧ cf.stride = f.stride ∧ groups.length = x.2.length ∧
      pageStarts cf page r.offset groups = .ok (x.2,words) ∧ (∀ w ∈ words, Holds b w.position w.bytes) ∧ (∀ g ∈ groups, ∀ x ∈ g, Stored f r x) ∧
      groups.map (fun g => g.map (fun x => told f base imports (addressOf r x.1) x.2)) = pss.map (·.map some) ∧ pss.flatten = ps

private theorem starts_length' {cf : Chain.Format} {page : Nat} : ∀ {groups : List (List (Nat × Slot))} {start starts words},
    pageStarts cf page start groups = .ok (starts,words) → (∀ v ∈ starts, v < 2^16)
  | [], _, _, _, h => by simp only [pageStarts,Except.ok.injEq,Prod.mk.injEq] at h; simp [← h.1]
  | g :: groups, start, _, _, h => by
    simp only [pageStarts,CoreLink.bind_ok,pure_ok,Prod.mk.injEq] at h
    obtain ⟨first,hf,_,_,⟨_,_⟩,hr,rfl,rfl⟩ := h
    intro v m
    rcases List.mem_cons.mp m with rfl | m
    · cases g with
      | nil => simp only [Chain.firstStart,Except.ok.injEq,Chain.noStart] at hf; omega
      | cons x g =>
        obtain ⟨p,s⟩ := x
        simp only [Chain.firstStart,CoreLink.bind_ok,CoreLink.require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hf
        obtain ⟨_,⟨_,_⟩,rfl⟩ := hf; omega
    · exact starts_length' hr v m

/-- **One segment.** -/
theorem part_reads {b : ByteArray} {v : View} {f : Format} {code : Nat} {imports : Array MachoLink.Image.Import} {s : MachoLink.Segment}
    {x : Nat × List Nat} {ps : List Pointer} {stop p : Nat} (known : Format.ofNumber v.arch code = .ok f) (wide : digits f = 16 ∨ digits f = 24)
    (part : Part b f v.base v.arch.page imports s.region x ps) (some_ : x.2 ≠ []) (at_ : Holds b p (info v.arch.page code x.1 x.2))
    (room : p+22+2*x.2.length ≤ stop) (low : code < 2^16) :
    segmentPointers b v imports stop p s = .ok (code,ps) := by
  obtain ⟨start,offset,count,pages,cf,groups,words,pss,signed,by_,long,made,held,stored,tells,rfl⟩ := part.some_ some_
  have small : v.arch.page ≤ 0xffff ∧ 0 < v.arch.page := by cases v.arch <;> decide
  have each := starts_length' made
  have at_ := (holds_append.mp at_).1
  have hi := raw_record (l := [(4,22+2*x.2.length),(2,v.arch.page),(2,code),(8,x.1),(4,0),(2,x.2.length)] ++ x.2.map (2,·)) (by
      intro y hy
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.mem_map] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | ⟨u,hv,rfl⟩ <;> simp only [Nat.reducePow] at *
      any_goals omega
      exact each u hv)
  obtain ⟨f0,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f1,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f2,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f3,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f4,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f5,_,hi,at_⟩ := record_read hi at_
  simp only [Nat.add_assoc,Nat.reduceAdd] at f1 f2 f3 f4 f5 at_
  have table : ∀ k u, x.2[k]? = some u → field b (p+22+2*(0+k)) 2 = .ok u := by
    have go : ∀ (us : List Nat) (q : Nat) (m : List UInt8), record (us.map (2,·)) = .ok m → Holds b q m → ∀ k u, us[k]? = some u → field b (q+2*k) 2 = .ok u := by
      intro us
      induction us with
      | nil => intro _ _ _ _ k u h; simp at h
      | cons a us ih =>
        intro q m h held k u at_
        obtain ⟨f,_,h,held⟩ := record_read h held
        cases k with
        | zero => simp at at_; subst at_; simpa using f
        | succ k => have := ih _ _ h held k u (by simpa using at_); rwa [show q+2+2*k = q+2*(k+1) by omega] at this
    intro k u h
    have := go _ _ _ hi at_ k u h
    rwa [show p+22+2*(0+k) = p+22+2*k by omega]
  have all := pages_read (b := b) (f := f) (base := v.base) (imports := imports) signed by_ wide (page := v.arch.page) (p := p) small.1 (i := 0) (groups := groups) (pss := pss)
    (by simpa using made) held table stored tells
  rw [long,← List.range_eq_range'] at all
  unfold segmentPointers
  have e1 : p+22+2*x.2.length ≤ stop ∧ 22+2*x.2.length ≤ 22+2*x.2.length := ⟨room,Nat.le_refl _⟩
  have e2 : x.2.length*v.arch.page < s.region.size+v.arch.page := pages
  have body : (List.range x.2.length).mapM (pageOf b f s.region v.base v.arch.page p imports) = .ok pss := all
  unfold pageOf at body
  simp only [f5,f0,f1,f2,f3,f4,known,CoreLink.require]
  simp [room,Nat.le_refl,start.symm,e2]
  rw [← start] at body
  exact ⟨f,known,pss,by simpa [CoreLink.require] using body,rfl⟩
#print axioms part_reads

/-- What `chains` does with each segment. `start` is the position of the segments' table. -/
def partOf (b : ByteArray) (v : View) (imports : Array MachoLink.Image.Import) (start stop : Nat) (x : MachoLink.Segment × Nat) : CoreLink.Result (Option (Nat × List Pointer)) := do
  let offset ← field b (start+4+4*x.2) 4
  if offset = 0 then return none
  return some (← segmentPointers b v imports stop (start+offset) x.1)

/-- **All segments**, from number `i` on. -/
theorem parts_read {b : ByteArray} {v : View} {f : Format} {code start stop : Nat} {imports : Array MachoLink.Image.Import} (known : Format.ofNumber v.arch code = .ok f)
    (wide : digits f = 16 ∨ digits f = 24) (low : code < 2^16) :
    ∀ {l : List (Nat × List Nat)} {ps : List (MachoLink.Segment × List Pointer)} {at_ i : Nat},
    List.Forall₂ (fun q x => Part b f v.base v.arch.page imports q.1.region x q.2) ps l → 0 < at_ → at_ + l.length*131136 < 2 ^ 32 →
    Holds b (start+4+4*i) (raw ((lay v.arch.page code at_ l).1.map (4,·))) →
    Holds b (start+at_) (lay v.arch.page code at_ l).2 → start+at_+(lay v.arch.page code at_ l).2.length ≤ stop →
    ((ps.map (·.1)).zipIdx i).mapM (partOf b v imports start stop) = .ok (List.zipWith (fun q x => if x.2 = [] then none else some (code,q.2)) ps l)
  | [], _, _, _, .nil, _, _, _, _, _ => rfl
  | x :: l, (s,here) :: ps, at_, i, .cons part rest, pos, room, table, infos, inside => by
    rw [List.length_cons,Nat.succ_mul] at room
    have below : at_ + l.length*131136 < 2 ^ 32 := Nat.lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _) room
    obtain ⟨o,starts⟩ := x
    have on : start+4+4*i+4 = start+4+4*(i+1) := by omega
    by_cases none_ : starts = []
    · subst none_
      rw [lay,ite_eq_left rfl] at table infos inside
      have ⟨a,b_⟩ := holds_append.mp table
      have f0 := field_le a (by decide)
      rw [le_length,on] at b_
      have := parts_read known wide low rest pos below b_ infos inside
      simp [List.zipIdx_cons,partOf,f0,this]
    · rw [lay,ite_eq_right none_] at table infos inside
      have ⟨a,b_⟩ := holds_append.mp table
      have f0 := field_le a (by simp only [Nat.reducePow]; omega)
      rw [le_length,on] at b_
      have ⟨c,d⟩ := holds_append.mp infos
      have size := info_length v.arch.page code o starts
      have few : starts.length < 2 ^ 16 := (part.some_ none_).2.2.1
      simp only [List.length_append] at inside
      have first := part_reads known wide part none_ c (stop := stop) (by simp only; omega) low
      rw [Nat.add_assoc] at d
      have := parts_read (at_ := at_+(info v.arch.page code o starts).length) (stop := stop) known wide low rest (by omega) (by omega) b_ d (by omega)
      simp [List.zipIdx_cons,partOf,f0,show at_ ≠ 0 by omega,first,this,none_]
#print axioms parts_read

/-- The imports, with their names in the pool at `pool`. -/
theorem imports_all {b : ByteArray} {k pool stop : Nat} (known : k = 1 ∨ k = 2 ∨ k = 3) :
    ∀ {l : List (Nat × Chain.Import)} {p i m}, importBytes k l = .ok m → Holds b (p+i*importSize k) m →
      (∀ x ∈ l, ∃ n, nameBytes x.2.name = .ok n ∧ Holds b (pool+x.1) (n ++ [0]) ∧ pool+x.1+n.length < stop) →
      (List.range' i l.length).mapM (fun i => readImport b k pool stop (p+i*importSize k)) = .ok (l.map fun x => ⟨x.2.origin,x.2.name,x.2.addend,x.2.optional⟩)
  | [], _, _, _, _, _, _ => rfl
  | (place,i) :: r, p, j, m, h, at_, names => by
    simp only [importBytes,CoreLink.bind_ok,pure_ok] at h
    obtain ⟨f,hf,here,hr,rest,ht,rfl⟩ := h
    obtain ⟨n,hn,c,fit⟩ := names _ (List.mem_cons_self ..)
    have ⟨a,at_⟩ := holds_append.mp at_
    have size := (Chain.readImport_holds known hf hr a hn c).1
    have first := import_read known hf hr a hn c fit
    rw [size,show p+j*importSize k+importSize k = p+(j+1)*importSize k by rw [Nat.succ_mul]; omega] at at_
    have := imports_all known ht at_ fun x hx => names x (List.mem_cons_of_mem _ hx)
    simp [List.range'_succ,first,this]
#print axioms imports_all

/-- The pointers of the segments, each with the number of their format. -/
private theorem kept {code : Nat} : ∀ {ps : List (MachoLink.Segment × List Pointer)} {l : List (Nat × List Nat)}, ps.length = l.length →
    (∀ (q : MachoLink.Segment × List Pointer) x, (q,x) ∈ ps.zip l → x.2 = [] → q.2 = []) →
    let used := (List.zipWith (fun q x => if x.2 = [] then none else some (code,q.2)) ps l).filterMap id
    (∀ u ∈ used, u.1 = code) ∧ used.flatMap (·.2) = (ps.map (·.2)).flatten
  | [], [], _, _ => by simp
  | q :: ps, x :: l, long, none_ => by
    obtain ⟨a,c⟩ := kept (ps := ps) (l := l) (code := code) (by simpa using long) fun q x m => none_ q x (List.mem_cons_of_mem _ m)
    by_cases h : x.2 = []
    · have := none_ q x (List.mem_cons_self ..) h
      simp only [List.zipWith_cons_cons,h,ite_true,List.filterMap_cons,id,List.map_cons,this,List.flatten_cons,List.nil_append]
      exact ⟨a,c⟩
    · simp only [List.zipWith_cons_cons,h,ite_false]
      rw [List.filterMap_cons_some (f := id) (b := (code,q.2)) rfl]
      refine ⟨fun u m => ?_,?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · rfl
        · exact a u m
      · rw [List.flatMap_cons,List.map_cons,List.flatten_cons,c]

private theorem one_format {β : Type} {code : Nat} {found : List (Option (Nat × β))} (same_ : ∀ u ∈ found.filterMap id, u.1 = code) :
    ∀ x ∈ found, (match x with
      | some u => u.1 == (List.findSome? ((Option.map fun x => x.1) ∘ fun x => x) found).getD 0
      | none => true) = true := by
  intro x m
  cases x with
  | none => rfl
  | some u =>
    have here := same_ u (List.mem_filterMap.mpr ⟨_,m,rfl⟩)
    cases h : List.findSome? ((Option.map fun x => x.1) ∘ fun x => x) found with
    | none => have := List.findSome?_eq_none_iff.mp h _ m; simp at this
    | some c =>
      obtain ⟨y,my,is⟩ := List.exists_of_findSome?_eq_some h
      cases y with
      | none => simp at is
      | some w =>
        have := same_ w (List.mem_filterMap.mpr ⟨_,my,rfl⟩)
        have is : w.1 = c := by simpa using is
        simp [here,← is,this]

/-- **The whole table.** dyld finds the pointers of each segment. -/
theorem chains_read {b : ByteArray} {v : View} {t : MachoLink.Table} {f : Format} {code k : Nat} {l : List (Nat × List Nat)}
    {ps : List (MachoLink.Segment × List Pointer)} {pairs : List (Nat × Chain.Import)} {m names : List UInt8}
    (known : k = 1 ∨ k = 2 ∨ k = 3) (format : Format.ofNumber v.arch code = .ok f) (wide : digits f = 16 ∨ digits f = 24) (low : code < 2^16)
    (table : Holds b t.offset (laid k pairs.length (starts v.arch.page code l) m names))
    (size : (laid k pairs.length (starts v.arch.page code l) m names).length ≤ t.size) (inside : t.offset+t.size ≤ b.size)
    (segments : ps.map (·.1) = v.segments.toList) (few : l.length ≤ 2 ^ 13) (small : pairs.length ≤ 2 ^ 24)
    (parts : List.Forall₂ (fun q x => Part b f v.base v.arch.page ((pairs.map fun x => (⟨x.2.origin,x.2.name,x.2.addend,x.2.optional⟩ : MachoLink.Image.Import)).toArray)
      q.1.region x q.2) ps l)
    (made : importBytes k pairs = .ok m) (named : MachoChainRead.Named names pairs) :
    chains b v t = .ok (ps.map (·.2)).flatten.toArray := by
  have count : v.segments.toList.length = l.length := by rw [← segments,List.length_map,parts.length_eq]
  have wide_ : width l.length = 8*((4+4*l.length+7)/8) := rfl
  have short : (lay v.arch.page code (width l.length) l).2.length ≤ l.length*131136 := lay_bound _ _ l _ fun x h => by
    obtain ⟨q,m⟩ : ∃ q, (q,x) ∈ ps.zip l := by
      obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem h
      have lt' : i < ps.length := by rw [parts.length_eq]; exact lt
      exact ⟨ps[i],List.mem_iff_getElem.mpr ⟨i,by simp [lt,lt'],by simp⟩⟩
    have part := (List.forall₂_iff_zip.mp parts).2 m
    by_cases none_ : x.2 = []
    · simp [none_]
    · exact (part.some_ none_).2.2.1
  have long := starts_length v.arch.page code l
  have ms := importBytes_length known made
  have w3 : importSize k ≤ 16 := by rcases known with h | h | h <;> simp [h,importSize]
  have w4 : importSize k * pairs.length ≤ 16 * 2 ^ 24 := Nat.mul_le_mul w3 (by omega)
  have total : (laid k pairs.length (starts v.arch.page code l) m names).length = 32+(starts v.arch.page code l).length+m.length+names.length+
      (MachoChainRecord.pad (32+(starts v.arch.page code l).length+m.length+names.length)).length := by
    unfold laid
    simp only [List.length_append,MachoChainTable.raw_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.zero_add]
  rw [total] at size
  unfold laid at table
  have ⟨all,_⟩ := holds_append.mp table
  have ⟨all,h5⟩ := holds_append.mp all
  have ⟨all,h4⟩ := holds_append.mp all
  have ⟨h1,h2⟩ := holds_append.mp all
  simp only [List.length_append,MachoChainTable.raw_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd] at h2 h4 h5
  have hh := raw_record (l := [(4,0),(4,32),(4,32+(starts v.arch.page code l).length),
    (4,32+(starts v.arch.page code l).length+m.length),(4,pairs.length),(4,k),(4,0),(4,0)]) (by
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
  simp only [Nat.add_assoc,Nat.reduceAdd] at f0 f1 f2 f3 f4 f5 f6
  have pool : Holds b (t.offset+(32+(starts v.arch.page code l).length+m.length)) names := by simpa [Nat.add_assoc] using h5
  have list := imports_all (stop := t.offset+t.size) (pool := t.offset+(32+(starts v.arch.page code l).length+m.length)) (p := t.offset+(32+(starts v.arch.page code l).length))
    (i := 0) known made (by simpa using h4) fun x hx => by
    obtain ⟨n,a,c⟩ := named x hx
    have := c.end
    simp only [List.length_append,List.length_singleton,file_size] at this
    exact ⟨n,a,MachoChainRead.holds_within pool c,by omega⟩
  unfold starts at h2
  have ⟨h2,h3⟩ := holds_append.mp h2
  have ⟨h2,_⟩ := holds_append.mp h2
  have many := many_size 4 (lay v.arch.page code (width l.length) l).1
  rw [List.length_append,MachoChainTable.raw_length,List.map_cons,List.sum_cons,many,lay_length,List.length_replicate,
    show 4+4*l.length+(width l.length-(4+4*l.length)) = width l.length by omega] at h3
  have ⟨c,h2⟩ := holds_append.mp h2
  have c := field_le c (by simp only [Nat.reducePow]; omega)
  rw [le_length] at h2
  have read := parts_read (i := 0) (start := t.offset+32) (stop := t.offset+(32+(starts v.arch.page code l).length)) format wide low parts (by omega) (by omega) (by rw [Nat.mul_zero,Nat.add_zero]; exact h2) h3 (by omega)
  rw [segments] at read
  obtain ⟨same_,flat⟩ := kept (code := code) parts.length_eq fun q x m none_ => ((List.forall₂_iff_zip.mp parts).2 m).none_ none_
  have more : 28 ≤ t.size := by omega
  have fits : t.offset+32 ≤ t.offset+(32+(starts v.arch.page code l).length) ∧
      t.offset+(32+(starts v.arch.page code l).length)+pairs.length*importSize k ≤ t.offset+(32+(starts v.arch.page code l).length+m.length) ∧
      t.offset+(32+(starts v.arch.page code l).length+m.length) ≤ t.offset+t.size := by
    rw [Nat.mul_comm pairs.length,← ms]; omega
  have sizes : MachoLink.Image.importSize k = importSize k := by rcases known with rfl | rfl | rfl <;> rfl
  have c : field b (t.offset+32) 4 = .ok v.segments.toList.length := by rw [count]; exact c
  unfold partOf at read
  rw [← List.range_eq_range'] at list
  unfold chains
  simp only [Nat.mul_zero,Nat.reduceMul,Nat.add_zero,Nat.mul_one,f0,f1,f2,f3,f4,f5,f6,CoreLink.require]
  simp [inside,more,fits.1,fits.2.1,fits.2.2,sizes,c]
  have m1 := fits.2.1
  rw [Nat.add_assoc 32] at m1 list
  refine ⟨m1,by omega,_,list,_,by simpa using read,?_,?_⟩
  · intro x m
    have := one_format same_ x m
    cases x <;> exact this
  · exact flat.symm
#print axioms chains_read

end MachoChainedReads
