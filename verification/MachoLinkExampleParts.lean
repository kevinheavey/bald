import MachoLinkExample
import MachoLinkBaldUnwind
import MachoLinkCompact

/-! The two objects of the small link as Bald has them. Nothing asks it to cut a section here. -/
open MachoLink CoreLink MachoLink.Meaning MachoLink.Bald MachoLink.Read
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
namespace MachoLink.Small

/-- An object that is not cut. -/
def whole (h : Held) (home : List Nat) : Parts := ⟨h,h.sections.mapIdx fun k s => [(0,s.size,k)],home⟩

theorem whole_at {h : Held} {home : List Nat} {k : Nat} {ps : List Bald.Piece} (at_ : (whole h home).pieces[k]? = some ps) : ∃ s, h.sections[k]? = some s ∧ ps = [(0,s.size,k)] := by
  simp only [whole,List.getElem?_mapIdx,Option.map_eq_some_iff] at at_
  obtain ⟨s,hs,rfl⟩ := at_; exact ⟨s,hs,rfl⟩

theorem uncut {h : Held} {home : List Nat} (records : h.records.length = h.sections.length)
    (full : ∀ s ∈ h.sections, s.data.size = if zeroFilled s.flags then 0 else s.size)
    (homes : home.length = h.rows.length ∧ ∀ (i : Nat) (r : Row) (n : Nat), h.rows[i]? = some r → r.stab = false → r.kind = 0xe → r.sect ≠ 0 → home[i]? = some n → n = r.sect-1) :
    CutFrom h (fun _ _ => False) (whole h home) where
  arch := rfl
  atoms := rfl
  rows := rfl
  count := by simp [whole]
  numbers := by
    have : ∀ (l : List Section) (m : Nat), ((l.mapIdx fun k s => [((0 : Nat),s.size,k+m)]).flatten.map (·.2.2)) = List.range' m l.length := by
      intro l
      induction l with
      | nil => intro m; rfl
      | cons s l ih =>
        intro m
        rw [List.mapIdx_cons]
        have := ih (m+1)
        simp only [List.flatten_cons,List.map_cons,List.length_cons,List.range'_succ,Nat.zero_add,List.cons_append,List.nil_append,List.cons.injEq,true_and]
        rw [← this]; congr 3; funext k s; simp; omega
    have := this h.sections 0
    simpa [whole,List.range_eq_range'] using this
  records := records
  follow k s ps hs hps := by
    obtain ⟨s',hs',rfl⟩ := whole_at hps
    rw [hs] at hs'; cases hs'
    exact ⟨by simp,rfl,Nat.zero_le _,rfl⟩
  cuts k ps hps q hq no := by
    obtain ⟨s',_,rfl⟩ := whole_at hps
    simp at hq; subst hq; exact absurd rfl no
  parts k s ps hs hps q hq := by
    obtain ⟨s',hs',rfl⟩ := whole_at hps
    rw [hs] at hs'; cases hs'
    simp at hq; subst hq
    refine ⟨s,hs,rfl,rfl,rfl,rfl,rfl,?_,Nat.dvd_refl _,fun no => absurd rfl no⟩
    have := full s (List.mem_of_getElem? hs)
    split
    · next z => rw [z] at this; exact ByteArray.ext (Array.eq_empty_of_size_eq_zero this)
    · next z => simp only [z] at this; rw [← show s.data.size = s.size from this]; simp
  moved k s rs ps hs hrs hps := by
    obtain ⟨s',hs',rfl⟩ := whole_at hps
    refine ⟨rs,?_,fun q hq => by simp at hq; subst hq; simpa [whole] using hrs⟩
    have same : ∀ r, Renamed h (whole h home).pieces s r r := fun r => ⟨rfl,fun _ => rfl,fun _ some_ ps t hp _ => by
      obtain ⟨_,_,rfl⟩ := whole_at hp
      exact ⟨some_,⟨_,_,List.mem_singleton.mpr rfl⟩,.inl ⟨_,_,rfl⟩⟩⟩
    clear hrs
    induction rs with
    | nil => exact .nil
    | cons r rs ih => exact .cons (same r) ih
  clear k rs _ before r after _ _ _ ps hps many := by
    obtain ⟨_,_,rfl⟩ := whole_at hps
    exact absurd rfl many
  home := ⟨homes.1,fun i r n hr stab kind sect hn ps s hps hs => by
    obtain ⟨s',hs',rfl⟩ := whole_at hps
    rw [hs] at hs'; cases hs'
    rw [homes.2 i r n hr stab kind sect hn]
    exact ⟨0,s.size,List.mem_singleton.mpr rfl,Nat.zero_le _,.inr rfl⟩⟩
  empty k s ps _ hps _ := by
    obtain ⟨_,_,rfl⟩ := whole_at hps
    rfl

def heldOf (f : ObjectFile) (records : List (List Reloc.Record)) (rows : List Row) : Held := ⟨f.arch,f.atoms,f.sections.toList.map fun s => { s with fixups := #[] },records,rows⟩
def mainRecords : List (List Reloc.Record) := [[⟨10,2,true,2,true,2⟩,⟨5,3,true,2,true,2⟩],[⟨32,1,false,3,false,0⟩,⟨0,1,false,3,false,0⟩],[]]
def mainRows : List Row := [⟨"_main",15,1,0,0,none⟩,⟨"_other",15,1,0,16,none⟩,⟨"_puts",1,0,0,0,none⟩,⟨"_work",1,0,0,0,none⟩]
def workRecords : List (List Reloc.Record) := [[],[],[⟨24,2,false,3,false,0⟩,⟨16,1,false,3,true,0⟩,⟨0,1,false,3,false,0⟩],[⟨19,1,true,2,true,4⟩]]
def workRows : List Row := [⟨"_work",15,1,0,0,none⟩,⟨"___gxx_personality_v0",1,0,0,0,none⟩]

noncomputable def mainHeld : Held := heldOf mainFile mainRecords mainRows
noncomputable def workHeld : Held := heldOf workFile workRecords workRows

theorem means_of {f : ObjectFile} {records : List (List Reloc.Record)} {rows : List Row} (count : records.length = f.sections.size)
    (fixups : ∀ n < records.length, joined f.arch (heldOf f records rows).target none ((records[n]?.getD []).map raw) = .ok (f.sections[n]!).fixups.toList)
    (symbols : ∀ k < rows.length, ∃ r s i, rows[k]? = some r ∧ (heldOf f records rows).number k = some i ∧ f.symbols[i]? = some s ∧ readSymbol r (heldOf f records rows).sections.toArray = .ok s)
    (total : f.symbols.size = (rows.filter (!·.stab)).length) : (heldOf f records rows).Means f where
  arch := rfl
  atoms := rfl
  count := by simp [heldOf]
  records := by simpa [heldOf] using count
  sections n s p hs hp := by
    simp only [heldOf,List.getElem?_map,Array.getElem?_toList,hp,Option.map_some,Option.some.injEq] at hs
    subst hs
    exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Nat.dvd_refl _,fun _ => rfl⟩
  fixups n rs p hrs hp _ := by
    have hrs : records[n]? = some rs := hrs
    have := fixups n (List.getElem?_eq_some_iff.mp hrs).1
    rw [hrs,getElem!_def,hp] at this; exact this
  symbols k r hr _ := by
    have hr : rows[k]? = some r := hr
    obtain ⟨r',s,i,hr',a,b,c⟩ := symbols k (List.getElem?_eq_some_iff.mp hr).1
    rw [hr] at hr'; cases hr'
    exact ⟨i,s,a,b,c⟩
  total := total

theorem mainMeans : mainHeld.Means mainFile := by
  refine means_of (records := mainRecords) (rows := mainRows) (by cbv) ?_ ?_ (by cbv)
  · intro n h
    match n, h with
    | 0, _ => cbv
    | 1, _ => cbv
    | 2, _ => cbv
  · intro k h
    match k, h with
    | 0, _ => exact ⟨_,mainFile.symbols[0]!,0,rfl,by cbv,by cbv,by cbv⟩
    | 1, _ => exact ⟨_,mainFile.symbols[1]!,1,rfl,by cbv,by cbv,by cbv⟩
    | 2, _ => exact ⟨_,mainFile.symbols[2]!,2,rfl,by cbv,by cbv,by cbv⟩
    | 3, _ => exact ⟨_,mainFile.symbols[3]!,3,rfl,by cbv,by cbv,by cbv⟩
theorem workMeans : workHeld.Means workFile := by
  refine means_of (records := workRecords) (rows := workRows) (by cbv) ?_ ?_ (by cbv)
  · intro n h
    match n, h with
    | 0, _ => cbv
    | 1, _ => cbv
    | 2, _ => cbv
    | 3, _ => cbv
  · intro k h
    match k, h with
    | 0, _ => exact ⟨_,workFile.symbols[0]!,0,rfl,by cbv,by cbv,by cbv⟩
    | 1, _ => exact ⟨_,workFile.symbols[1]!,1,rfl,by cbv,by cbv,by cbv⟩
theorem mainMore : mainFile.explicit = .ok job.resolved.files[0]! := by cbv
theorem workMore : workFile.explicit = .ok job.resolved.files[1]! := by cbv
theorem mainGrown : mainFile.Grown job.resolved.files[0]! := ObjectFile.explicit_grown mainMore
theorem workGrown : workFile.Grown job.resolved.files[1]! := ObjectFile.explicit_grown workMore
theorem mainWell : mainFile.WellFormed := by decide +kernel
theorem workWell : workFile.WellFormed := by decide +kernel
theorem mainWell' : (job.resolved.files[0]!).WellFormed := by decide +kernel
theorem workWell' : (job.resolved.files[1]!).WellFormed := by decide +kernel

noncomputable def mainOut : ObjectFile := job.resolved.files[0]!
noncomputable def workOut : ObjectFile := job.resolved.files[1]!
theorem mainThere : job.resolved.files[0]? = some mainOut := by cbv
theorem workThere : job.resolved.files[1]? = some workOut := by cbv

theorem homes {rows : List Row} {home : List Nat} (h : home.length = rows.length ∧ ∀ i < rows.length, (rows[i]!.kind = 0xe → home[i]! = rows[i]!.sect-1)) :
    home.length = rows.length ∧ ∀ (i : Nat) (r : Row) (n : Nat), rows[i]? = some r → r.stab = false → r.kind = 0xe → r.sect ≠ 0 → home[i]? = some n → n = r.sect-1 :=
  ⟨h.1,fun i r n hr _ kind _ hn => by
    have := h.2 i (List.getElem?_eq_some_iff.mp hr).1
    rw [getElem!_def,hr,getElem!_def,hn] at this; exact this kind⟩

noncomputable def mainParts : Parts := whole mainHeld [0,0,0,0]
noncomputable def workParts : Parts := whole workHeld [0,0]

theorem mainStands : Bald.Object job.resolved pieces 0 mainOut mainHeld (fun _ _ => False) mainParts where
  there := mainThere
  means := ⟨mainFile,mainMeans,mainWell,mainGrown⟩
  well := mainWell'
  cut := uncut rfl (by decide +kernel) (homes (rows := mainRows) (by decide +kernel))
  laid := Pieces.laid made 0 (by decide +kernel)
  aligned _ _ _ _ no := no.elim
  wide := by decide +kernel
  low := by decide +kernel
theorem workStands : Bald.Object job.resolved pieces 1 workOut workHeld (fun _ _ => False) workParts where
  there := workThere
  means := ⟨workFile,workMeans,workWell,workGrown⟩
  well := workWell'
  cut := uncut rfl (by decide +kernel) (homes (rows := workRows) (by decide +kernel))
  laid := Pieces.laid made 1 (by decide +kernel)
  aligned _ _ _ _ no := no.elim
  wide := by decide +kernel
  low := by decide +kernel

/-- The compact records. -/
noncomputable def mainCompact : Section := mainOut.sections[1]!
noncomputable def workCompact : Section := workOut.sections[2]!
theorem mainOnly : ∀ p ∈ mainOut.sections, isUnwind p = true → p = mainCompact := by
  have : mainOut.sections.toList.filter isUnwind = [mainCompact] := by cbv
  intro p hp h
  have := this ▸ List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hp,h⟩
  simpa using this
theorem workOnly : ∀ p ∈ workOut.sections, isUnwind p = true → p = workCompact := by
  have : workOut.sections.toList.filter isUnwind = [workCompact] := by cbv
  intro p hp h
  have := this ▸ List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hp,h⟩
  simpa using this

/-- What a pointer of a section leads to. -/
def aim (f : ObjectFile) (s : Section) (y : Fixup) : Option (Nat × Nat) := do
  let w ← (field s.data y.offset 8).toOption
  match y.target with
  | .section_ k => some (k,((w : Int)+y.addend).toNat)
  | .symbol j => match (f.symbols[j]!).location with
    | .inside k => some (k,((w : Int)+y.addend+(f.symbols[j]!).value).toNat)
    | _ => none
theorem points_aim {f : ObjectFile} {s : Section} {i k v : Nat} (h : s.Points f i k v) : (s.at i).bind (aim f s) = some (k,v) := by
  obtain ⟨y,w,hy,_,_,read,to⟩ := h
  have : y.offset = i := by
    unfold Section.at at hy
    rw [← Array.find?_toList] at hy
    simpa using List.find?_some hy
  subst this
  rw [hy,Option.bind_some]; unfold aim; rw [read]
  rcases to with ⟨to,rfl⟩ | ⟨j,to,inside,rfl⟩
  · simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,to]
  · simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,to,inside]
theorem aim_points {f : ObjectFile} {s : Section} {i k v : Nat} (h : (s.at i).bind (aim f s) = some (k,v)) (plain : ∀ y ∈ s.at i, y.offset = i ∧ y.kind.code = 0 ∧ y.kind.minus = none) : s.Points f i k v := by
  obtain ⟨y,hy,h'⟩ := Option.bind_eq_some_iff.mp h
  clear h
  obtain ⟨rfl,code,minus⟩ := plain y hy
  unfold aim at h'
  have h := h'
  clear h'
  obtain ⟨w,read,h⟩ := Option.bind_eq_some_iff.mp h
  have read : field s.data y.offset 8 = .ok w := by
    cases e : field s.data y.offset 8 with
    | error => rw [e] at read; cases read
    | ok => rw [e] at read; cases read; rfl
  refine ⟨y,w,hy,code,minus,read,?_⟩
  split at h
  · next to => cases h; exact .inl ⟨to,rfl⟩
  · next j to =>
    split at h
    · next inside => cases h; exact .inr ⟨j,to,inside,rfl⟩
    · cases h
/-- The place that a pointer leads to has bytes, and lies in its section. -/
def solid (x : Pieces) (r : Resolved) (file : Nat) (f : ObjectFile) (q : Nat × Nat) : Bool :=
  match x.locate r file q.1 q.2, f.sections[q.1]? with
  | some (m,_), some s => (x.all[m]!).size != 0 && decide (q.2 < s.address+s.size) && !zeroFilled s.flags
  | _, _ => false
theorem tidy_of {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {p : Section} (plain : p.flags%256 = 0) (wide : ∀ y ∈ p.fixups, 0 < y.kind.width)
    (all : ∀ y ∈ p.fixups, ∀ q ∈ aim f p y, solid x r file f q = true) : x.Tidy r file f p where
  plain := plain
  wide := wide
  inside i k v h := by
    obtain ⟨y,hy,to⟩ := Option.bind_eq_some_iff.mp (points_aim h)
    have := all y (by unfold Section.at at hy; exact Array.mem_of_find?_eq_some hy) _ to
    unfold solid at this
    split at this
    · next m off s found hs =>
      simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,Bool.not_eq_true'] at this
      exact ⟨m,off,s,found,this.1.1,hs,this.1.2,this.2⟩
    · cases this
theorem mainTidy : pieces.Tidy job.resolved 0 mainOut mainCompact := tidy_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem workTidy : pieces.Tidy job.resolved 1 workOut workCompact := tidy_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! What the records say -/
theorem says_of {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {s : Section} {c : Nat} {g : Function} (own : g.file = file)
    (simple : ∀ y ∈ s.fixups, y.kind.code = 0 ∧ y.kind.minus = none)
    (function : ∃ q ∈ (s.at c).bind (aim f s), x.locate r file q.1 q.2 = some g.place) (length : field s.data (c+8) 4 = .ok g.length)
    (encoding : ∃ e, field s.data (c+12) 4 = .ok e ∧ g.encoding = e%2^28)
    (person : match s.at (c+16) with
      | none => g.personality = none
      | some y => y.addend = 0 ∧ field s.data (c+16) 8 = .ok 0 ∧ ∃ j, y.target = .symbol j ∧ g.personality = some (r.referent file j))
    (table : match s.at (c+24) with
      | none => g.lsda = none
      | some y => ∃ q p, aim f s y = some q ∧ x.locate r file q.1 q.2 = some p ∧ g.lsda = some p) (plain : g.frame = none) : x.Says r file f s c g := by
  have each_ : ∀ i, ∀ y ∈ s.at i, y.offset = i ∧ y.kind.code = 0 ∧ y.kind.minus = none := fun i y hy => by
    have hy : s.at i = some y := hy
    unfold Section.at at hy
    exact ⟨by rw [← Array.find?_toList] at hy; simpa using List.find?_some hy,simple y (Array.mem_of_find?_eq_some hy)⟩
  obtain ⟨⟨k,v⟩,to,found⟩ := function
  refine ⟨own,⟨k,v,aim_points to (each_ _),found⟩,length,encoding,person,?_,plain⟩
  revert table
  cases e : s.at (c+24) with
  | none => exact id
  | some y =>
    rintro ⟨⟨k,v⟩,p,to,found,is⟩
    exact ⟨k,v,p,aim_points (by rw [e]; exact to) (each_ _),found,is⟩

def mainFirst : Function := ⟨0,0,0,16,0x01000000,none,none,none⟩
def mainSecond : Function := ⟨0,1,0,3,0x04000000,none,none,none⟩
def workOnlyOne : Function := ⟨1,5,0,6,0x01000000,some (.global "___gxx_personality_v0"),some (6,0),none⟩
theorem mainSays0 : pieces.Says job.resolved 0 mainOut mainCompact 0 mainFirst :=
  says_of rfl (by decide +kernel) ⟨(0,0),by cbv,by cbv⟩ (by cbv) ⟨0x01000000,by cbv,rfl⟩ (by cbv) (by cbv) rfl
theorem mainSays1 : pieces.Says job.resolved 0 mainOut mainCompact 32 mainSecond :=
  says_of rfl (by decide +kernel) ⟨(0,16),by cbv,by cbv⟩ (by cbv) ⟨0x04000000,by cbv,rfl⟩ (by cbv) (by cbv) rfl
theorem workSays : pieces.Says job.resolved 1 workOut workCompact 0 workOnlyOne :=
  says_of rfl (by decide +kernel) ⟨(0,0),by cbv,by cbv⟩ (by cbv) ⟨0x41000000,by cbv,rfl⟩
    (by
      have e : workCompact.at 16 = some ⟨16,⟨0,8,false,none⟩,.symbol 1,0⟩ := by cbv
      rw [Nat.zero_add,e]
      exact ⟨rfl,by cbv,1,rfl,by cbv⟩)
    (by
      have e : workCompact.at 24 = some ⟨24,⟨0,8,false,none⟩,.section_ 1,0⟩ := by cbv
      rw [Nat.zero_add,e]
      exact ⟨(1,8),(6,0),by cbv,by cbv,rfl⟩) rfl

/-- What the records of `main.o` and `work.o` say, and nothing else. -/
theorem mainAll {j : Nat} {y : Function} (h : j < mainCompact.size/32) (says : pieces.Says job.resolved 0 mainOut mainCompact (32*j) y) : j = 0 ∧ y = mainFirst ∨ j = 1 ∧ y = mainSecond := by
  have : mainCompact.size/32 = 2 := by cbv
  rw [this] at h
  match j, h with
  | 0, _ => exact .inl ⟨rfl,says.same mainSays0⟩
  | 1, _ => exact .inr ⟨rfl,says.same mainSays1⟩
theorem workAll {j : Nat} {y : Function} (h : j < workCompact.size/32) (says : pieces.Says job.resolved 1 workOut workCompact (32*j) y) : j = 0 ∧ y = workOnlyOne := by
  have : workCompact.size/32 = 1 := by cbv
  rw [this] at h
  match j, h with
  | 0, _ => exact ⟨rfl,says.same workSays⟩
theorem mainOnce : pieces.Once job.resolved 0 mainOut := by
  intro p q i j y z hp hq up uq hi hj sy sz same
  obtain rfl := mainOnly p hp up
  obtain rfl := mainOnly q hq uq
  rcases mainAll hi sy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rcases mainAll hj sz with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> first | rfl | exact absurd same (by decide)
theorem workOnce : pieces.Once job.resolved 1 workOut := by
  intro p q i j y z hp hq up uq hi hj sy sz same
  obtain rfl := workOnly p hp up
  obtain rfl := workOnly q hq uq
  rw [(workAll hi sy).2,(workAll hj sz).2]

/-- The two kinds of records agree about how long functions are. -/
theorem agree_of {file : Nat} {f : ObjectFile} {l : List (Nat × Nat × Nat)} (frames : (f.frames.toList.filterMap fun z => (pieces.readFrame job.resolved file f z).toOption.map fun v => (v.piece,v.offset,v.length)) = l)
    {y g : Function} (says : ∀ n, (y.piece,y.offset,n) ∈ l → n = y.length) (there : ∃ z ∈ f.frames, pieces.readFrame job.resolved file f z = .ok g) (same : g.place = y.place) : g.length = y.length := by
  obtain ⟨z,mz,run⟩ := there
  have : (g.piece,g.offset,g.length) ∈ l := frames ▸ List.mem_filterMap.mpr ⟨z,Array.mem_toList_iff.mpr mz,by rw [run]; rfl⟩
  simp only [Function.place,Prod.mk.injEq] at same
  rw [same.1,same.2] at this
  exact says _ this
theorem mainAgree (p : Section) (r : Nat) (y g : Function) (hp : p ∈ mainOut.sections) (unwind : isUnwind p = true) (hr : r < p.size/32) (says : pieces.Says job.resolved 0 mainOut p (32*r) y)
    (there : ∃ z ∈ mainOut.frames, pieces.readFrame job.resolved 0 mainOut z = .ok g) (same : g.place = y.place) : g.length = y.length := by
  obtain rfl := mainOnly p hp unwind
  refine agree_of (l := [(0,0,16),(1,0,3)]) (by cbv) ?_ there same
  rcases mainAll hr says with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [mainFirst,mainSecond]
theorem workAgree (p : Section) (r : Nat) (y g : Function) (hp : p ∈ workOut.sections) (unwind : isUnwind p = true) (hr : r < p.size/32) (says : pieces.Says job.resolved 1 workOut p (32*r) y)
    (there : ∃ z ∈ workOut.frames, pieces.readFrame job.resolved 1 workOut z = .ok g) (same : g.place = y.place) : g.length = y.length := by
  obtain rfl := workOnly p hp unwind
  refine agree_of (l := [(5,0,6)]) (by cbv) ?_ there same
  obtain ⟨_,rfl⟩ := workAll hr says
  simp [workOnlyOne]
/-! Where things are -/
theorem mainRooms : mainHeld.sections.map (fun s => (s.address,s.size)) = [(0,19),(24,64),(88,96)] := by cbv
theorem workRooms : workHeld.sections.map (fun s => (s.address,s.size)) = [(0,6),(8,4),(16,32),(48,80)] := by cbv
theorem rows : pieces.all.toList.map (fun p => (p.file,p.section_,p.address)) = [(some 0,0,0),(some 0,0,16),(some 0,2,88),(some 0,2,112),(some 0,2,152),(some 1,0,0),(some 1,1,8),(some 1,3,48),(some 1,3,80)] := by cbv
theorem row {m : Nat} {p : Piece} (h : pieces.all[m]? = some p) :
    [(some 0,0,0),(some 0,0,16),(some 0,2,88),(some 0,2,112),(some 0,2,152),(some 1,0,0),(some 1,1,8),(some 1,3,48),(some 1,3,80)][m]? = some (p.file,p.section_,p.address) := by
  rw [← rows,List.getElem?_map,Array.getElem?_toList,h]; rfl
theorem mainPut {m c : Nat} {p : Piece} (h : pieces.all[m]? = some p) (file : p.file = some 0) (there : found.at m = some c) :
    p.section_ = 0 ∧ (p.address = 0 ∧ c = 4294968488 ∨ p.address = 16 ∧ c = 4294968504) := by
  have r := row h
  rw [at_] at there
  split at there <;> cases there <;> simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Prod.mk.injEq,file] at r <;> simp [← r.2.1,← r.2.2] <;> cases r.1
theorem workPut {m c : Nat} {p : Piece} (h : pieces.all[m]? = some p) (file : p.file = some 1) (there : found.at m = some c) :
    p.section_ = 0 ∧ p.address = 0 ∧ c = 4294968507 ∨ p.section_ = 1 ∧ p.address = 8 ∧ c = 4294968704 := by
  have r := row h
  rw [at_] at there
  split at there <;> cases there <;> simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Prod.mk.injEq,file] at r <;> simp [← r.2.1,← r.2.2] <;> cases r.1

/-! The cell of the personality function -/
theorem named_person : job.resolved.referent 1 1 = .global "___gxx_personality_v0" := by cbv
attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.getD Std.HashMap.emptyWithCapacity
attribute [local cbv_eval] Std.HashMap.getD_insert Std.HashMap.getD_emptyWithCapacity Std.HashMap.getD_empty
theorem person_sorted : Pointer.sorted view.pointers.toList = view.pointers.toList := by cbv
theorem person_words : x.words 4294971400 = [(0,.name (.library "/usr/lib/libSmall.dylib") "___gxx_personality_v0" 0 false)] := by
  show ((Pointer.sorted view.pointers.toList).reverse.foldl (init := ({} : Std.HashMap Nat Words)) fun m p => m.insert p.address ((p.stage.rank,Meaning.word view p) :: m.getD p.address [])).getD 4294971400 [] = _
  rw [person_sorted]
  cbv
theorem person_asks : link.asks found view.base (.global "___gxx_personality_v0") 0 none = [[(0,.name (.library "/usr/lib/libSmall.dylib") "___gxx_personality_v0" 0 false)]] := by cbv
theorem person_cell : link.Cell x found (.global "___gxx_personality_v0") 4294971400 := by
  have home : ∀ v, job.resolved.home (.global "___gxx_personality_v0") ≠ .absolute v := by
    have : job.resolved.home (.global "___gxx_personality_v0") = .outside ⟨.library 0,false,false⟩ := by cbv
    intro v; rw [this]; intro h; cases h
  refine ⟨by show (view.sections.find? _).any _ = true; cbv,?_⟩
  split
  · next v h => exact absurd h (home v)
  · rw [person_words]; exact (congrArg (_ ∈ ·) person_asks).mpr (.head _)

/-! Pointers of the compact records lead to pieces that stay -/
noncomputable def stays (file : Nat) (f : ObjectFile) (s : Section) : Bool := s.fixups.toList.all fun y => match (aim f s y).bind fun q => pieces.locate job.resolved file q.1 q.2 with
  | some (j,_) => (found.at j).isSome
  | none => true
theorem stays_run {file : Nat} {f : ObjectFile} {s : Section} (all : stays file f s = true) {i k v j off : Nat} (points : s.Points f i k v) (is : pieces.locate job.resolved file k v = some (j,off)) :
    (found.at j).isSome = true := by
  obtain ⟨y,hy,to_⟩ := Option.bind_eq_some_iff.mp (points_aim points)
  have := List.all_eq_true.mp all y (by unfold Section.at at hy; exact Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hy))
  simpa [to_,is] using this
theorem mainStays : stays 0 mainOut mainCompact = true := by cbv
theorem workStays : stays 1 workOut workCompact = true := by cbv
theorem mainNoPerson : (mainCompact.at 16,mainCompact.at 48) = (none,none) := by cbv
theorem workPerson : workCompact.at 16 = some ⟨16,⟨0,8,false,none⟩,.symbol 1,0⟩ := by cbv
#print axioms person_cell
#print axioms mainOnce
#print axioms workOnce
#print axioms mainStands
#print axioms workStands
end MachoLink.Small
