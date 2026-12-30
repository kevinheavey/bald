import MachoLinkBaldPointers
import MachoLinkMade
import MachoLinkBaldFields
import MachoLinkBaldCuts

/-! Which fields of the claim's pieces dyld fills in, by their relocations. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning Read

private theorem constant_is {l : Link} {im : Image} {base : Nat} {c : Choice} {r : Referent} {via} {d : Reloc.Resolved} (h : l.resolve im base c r via = some d) {v : Int}
    (is : d.home = .constant v) : ∃ v, l.job.resolved.home r = .absolute v := by
  unfold Link.resolve at h
  split at h
  · cases h
  · cases h; cases is
  · rename_i v e; exact ⟨v,e⟩
  · cases h; cases is
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨z,_,a,_,h⟩ := h
    cases h; cases is

/-- The other way round from `pointer_is`: **a plain relocation of eight bytes gives a pointer**, unless it is for a number or for an offset in thread-local data. -/
theorem pointer_made {l : Link} {x : Seen} {im : Image} {p : MachoLink.Piece} {file a : Nat} {q : Fixup} {c : Choice} {o : Reloc.Output}
    (run : l.field x im p file a q c = .ok o) (code : q.kind.code = 0) (width : q.kind.width = 8) (minus : q.kind.minus = none)
    (number : ∀ i v, q.target = .symbol i → l.job.resolved.home (l.job.resolved.referent file i) ≠ .absolute v)
    (thread : p.flags%256 = 0x13 → ∃ i u, q.target = .symbol i ∧ l.job.resolved.home (l.job.resolved.referent file i) = .outside u) : ∃ y, o = .pointer y := by
  have arch (b : Nat) : (l.context x im file c b).arch = l.job.arch := rfl
  unfold Link.field Reloc.apply at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨stored,get,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,aim⟩,aimed,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  have rule_ : Reloc.rule (l.context x im file c (p.behind l.files[file]! q)).arch q.kind = some ⟨.address,.number 8,false⟩ := by
    rw [arch]; unfold Reloc.rule; rw [code]; cases l.job.arch <;> simp [width]
  unfold Reloc.aim at aimed
  rw [rule_] at aimed
  simp only [minus] at aimed
  have kinds : r.form = .number 8 ∧ ((∃ i n, aim = .bound i n) ∨ (∃ v, aim = .address v false) ∧ p.flags%256 ≠ 0x13) := by
    split at aimed
    · rename_i k target
      obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
      obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
      obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
      cases aimed
      refine ⟨rfl,.inr ⟨⟨_,rfl⟩,fun t => ?_⟩⟩
      obtain ⟨i,_,sym,_⟩ := thread t
      rw [target] at sym; cases sym
    · rename_i i target
      split at aimed
      · rename_i d found
        obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
        have home := home_is found
        cases e : d.home with
        | outside => simp only [e] at aimed; cases aimed; exact ⟨rfl,.inl ⟨_,_,rfl⟩⟩
        | constant v =>
          exfalso
          have := constant_is found e
          obtain ⟨v,h⟩ := this
          exact number i v target h
        | image a =>
          simp only [e] at aimed
          split at aimed
          · cases aimed; exact ⟨rfl,.inl ⟨_,_,rfl⟩⟩
          · cases aimed
            refine ⟨rfl,.inr ⟨⟨_,rfl⟩,fun t => ?_⟩⟩
            obtain ⟨j,u,sym,out⟩ := thread t
            rw [target] at sym; cases sym
            have := home.1.mpr ⟨u,out⟩
            rw [e] at this; cases this
      · cases aimed
  obtain ⟨form,kinds⟩ := kinds
  unfold Reloc.emit at run
  rw [form] at run
  rcases kinds with ⟨i,n,rfl⟩ | ⟨⟨v,rfl⟩,flat⟩
  · obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases run; exact ⟨_,rfl⟩
  · have none_ : (p.flags%256 == 0x13) = false := by simpa using flat
    simp only [none_,Bool.false_eq_true,ite_false,Reloc.Site.within,Option.bind_none] at run
    have slides : (l.context x im file c (p.behind l.files[file]! q)).slides = true := rfl
    simp only [slides,Bool.true_or,ite_true] at run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases run; exact ⟨_,rfl⟩

/-! ## From the pieces of the claim to the sections of an object -/

private theorem tiles_in {size : Nat} : ∀ {xs : List (Nat × Nat)} {p : Nat} {x}, Tiles size p xs → x ∈ xs → p ≤ x.1 ∧ x.1+x.2 ≤ size
  | y :: ys, p, x, h, m => by
    obtain ⟨start,rest⟩ := h
    have ends : ∀ {ys : List (Nat × Nat)} {p : Nat}, Tiles size p ys → p ≤ size := by
      intro ys
      induction ys with
      | nil => intro p h; exact Nat.le_of_eq h
      | cons y ys ih => intro p h; have := ih h.2; omega
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨Nat.le_of_eq start.symm,by have := ends rest; omega⟩
    · have := tiles_in rest m; omega

/-- **A piece is an atom of a section, and has the section's fixups there.** -/
theorem piece_atom {r : Resolved} {pieces : Pieces} (made : Pieces.make r = .ok pieces) (wide : ∀ f ∈ r.files.toList, ∀ s ∈ f.sections.toList, ∀ y ∈ s.fixups.toList, 0 < y.kind.width) {i file : Nat} {p : MachoLink.Piece} (at_ : pieces.all[i]? = some p)
    (own : p.file = some file) : ∃ (k : Nat) (o : ObjectFile) (s : Section) (t : Atom), r.files[file]? = some o ∧ o.sections[k]? = some s ∧ p = MachoLink.Piece.ofAtom file k s t ∧ t.start+t.size ≤ s.size ∧ ¬debug s ∧
      ∀ q, q ∈ p.fixups.toList ↔ ∃ y ∈ s.fixups.toList, starts t.start (t.start+t.size) y = true ∧ q = from_ t.start y := by
  obtain ⟨k,m,j,o,s,a,t,lt,file_,sec,atoms,first,there,_,rfl⟩ := (Pieces.make_lists made).only i p file at_ own
  obtain ⟨a',ran,at_'⟩ := (Pieces.make_lists made).atoms file o lt file_
  cases atoms.symm.trans at_'
  obtain ⟨as,rows,ka,one,_⟩ := divided ran sec
  have is : a[k]! = as := by simp [getElem!_def,ka]
  rw [is] at there
  have broad := wide o (List.mem_of_getElem? (by simpa using file_)) s (List.mem_of_getElem? (by simpa using sec))
  obtain ⟨fixups,_⟩ := atom_fixups one broad there
  refine ⟨k,o,s,t,file_,sec,rfl,?_,fun d => ?_,fun q => ?_⟩
  · have tiles := divide_tiles one
    exact (tiles_in tiles (List.mem_map.mpr ⟨t,by simpa using Array.mem_of_getElem? there,rfl⟩)).2
  · have := ((Pieces.make_lists made).loaded file k m o s file_ sec first).1
    unfold Section.dropped at this
    rw [show s.segment = "__DWARF" from d] at this
    simp at this
  · show q ∈ t.fixups.toList ↔ _
    rw [fixups]
    simp only [List.mem_map,List.mem_filter]
    exact ⟨fun ⟨y,⟨m,on⟩,e⟩ => ⟨y,m,on,e.symm⟩,fun ⟨y,m,on,e⟩ => ⟨y,⟨m,on⟩,e.symm⟩⟩

/-- An offset in a section is in one of Bald's pieces of it. -/
theorem follow_at {size o : Nat} : ∀ {ps : List Piece} {p : Nat}, Follow size p ps → p ≤ o → o < size → ∃ a b n, (a,b,n) ∈ ps ∧ a ≤ o ∧ o < b
  | [], p, f, lo, hi => by have : p = size := f; omega
  | (a,b,n) :: ps, p, f, lo, hi => by
    obtain ⟨rfl,_,rest⟩ := f
    by_cases h : o < b
    · exact ⟨a,b,n,List.mem_cons_self,lo,h⟩
    · obtain ⟨a,b,n,m,x,y⟩ := follow_at rest (by omega) hi
      exact ⟨a,b,n,List.mem_cons_of_mem _ m,x,y⟩

private theorem pair_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Pairs R xs ys) {y} (m : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases m
  | cons one _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨x,m,r⟩ := ih m; exact ⟨x,List.mem_cons_of_mem _ m,r⟩
private theorem pair_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Pairs R xs ys) {x} (m : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases m
  | cons one _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨y,m,r⟩ := ih m; exact ⟨y,List.mem_cons_of_mem _ m,r⟩

/-- **A fixup of a section is one of the piece that Bald has there**, and each of the piece's is one of the section. -/
theorem cut_fixup {h : Held} {allowed} {x : Parts} (cut : CutFrom h allowed x) {f : ObjectFile} (means : h.Means f) (well : f.WellFormed) {k : Nat} {s : Section} {ps : List Piece}
    (sec : f.sections[k]? = some s) (used : ¬debug s) (hs : x.pieces[k]? = some ps) {y : Fixup} (m : y ∈ s.fixups.toList) (wide : 0 < y.kind.width) :
    ∃ a b n rs fs z, (a,b,n) ∈ ps ∧ a ≤ y.offset ∧ y.offset < b ∧ x.held.records[n]? = some rs ∧ joined x.held.arch x.held.target none (rs.map raw) = .ok fs ∧
      z ∈ fs ∧ SameFixup f s x.pieces a z y := by
  have lt := (Array.getElem?_eq_some_iff.mp sec).1
  obtain ⟨s0,at_⟩ : ∃ s0, h.sections[k]? = some s0 := ⟨_,List.getElem?_eq_getElem (by rw [← means.count]; exact lt)⟩
  have same := means.sections k s0 s at_ sec
  have fits := (well.sections s (Array.mem_of_getElem? sec)).2
  have room : y.offset < s0.size := by
    have a := (fits.2 y (by simpa using m)).1
    have b := fits.1
    rw [← same.size]
    split at b <;> omega
  obtain ⟨a,b,n,mp,lo,hi⟩ := follow_at (cut.follow k s0 ps at_ hs).2 (Nat.zero_le _) room
  obtain ⟨rs,fs,recs,join,pairs⟩ := piece_fixups cut means well sec used hs mp
  obtain ⟨z,mz,z_⟩ := pair_left pairs (List.mem_filter.mpr ⟨m,by simp [lo,hi]⟩)
  exact ⟨a,b,n,rs,fs,z,mp,lo,hi,recs,join,mz,z_⟩

theorem fixup_cut {h : Held} {allowed} {x : Parts} (cut : CutFrom h allowed x) {f : ObjectFile} (means : h.Means f) (well : f.WellFormed) {k : Nat} {s : Section} {ps : List Piece}
    (sec : f.sections[k]? = some s) (used : ¬debug s) (hs : x.pieces[k]? = some ps) {a b n : Nat} (mp : (a,b,n) ∈ ps) {rs fs} (recs : x.held.records[n]? = some rs)
    (join : joined x.held.arch x.held.target none (rs.map raw) = .ok fs) {z : Fixup} (m : z ∈ fs) : ∃ y ∈ s.fixups.toList, a ≤ y.offset ∧ y.offset < b ∧ SameFixup f s x.pieces a z y := by
  obtain ⟨rs',fs',recs',join',pairs⟩ := piece_fixups cut means well sec used hs mp
  cases recs.symm.trans recs'
  cases join.symm.trans join'
  obtain ⟨y,my,y_⟩ := pair_right pairs m
  obtain ⟨my,on⟩ := List.mem_filter.mp my
  simp only [Bool.and_eq_true,decide_eq_true_eq] at on
  exact ⟨y,my,on.1,on.2,y_⟩

/-- What Bald has of a file of the link, once it has cut the sections. -/
structure Cuts (l : Link) (file : Nat) (h : Held) (allowed : Nat → Nat → Prop) (c : Parts) (f : ObjectFile) : Prop where
  file : l.files[file]? = some f
  means : h.Means f
  cut : CutFrom h allowed c
  well : f.WellFormed

/-- **Where a pointer of the claim is in Bald's sections.** It is fixup `z` of section `n`, which starts at `a` in section `k` of the file. -/
structure InCut (l : Link) (i file : Nat) (q : Fixup) (c : Parts) (f : ObjectFile) (k : Nat) (s : Section) (t : Atom) (a b n : Nat) (fs : List Fixup) (y z : Fixup) : Prop where
  sec : f.sections[k]? = some s
  used : ¬debug s
  piece : l.pieces.all[i]? = some (MachoLink.Piece.ofAtom file k s t)
  inside : ∃ ps, c.pieces[k]? = some ps ∧ (a,b,n) ∈ ps
  records : ∃ rs, c.held.records[n]? = some rs ∧ joined c.held.arch c.held.target none (rs.map raw) = .ok fs
  mem : z ∈ fs
  own : y ∈ s.fixups.toList
  atom : t.start ≤ y.offset ∧ y.offset < t.start+t.size
  range : a ≤ y.offset ∧ y.offset < b
  same : SameFixup f s c.pieces a z y
  from_ : q = from_ t.start y

theorem piece_cut {l : Link} {h : Held} {allowed} {c : Parts} {f : ObjectFile} {file i : Nat} (cuts : Cuts l file h allowed c f)
    (made : Pieces.make l.job.resolved = .ok l.pieces) (wide : ∀ f ∈ l.job.resolved.files.toList, ∀ s ∈ f.sections.toList, ∀ y ∈ s.fixups.toList, 0 < y.kind.width)
    {p : MachoLink.Piece} (here_ : l.pieces.all[i]? = some p) (own : p.file = some file) {q : Fixup} (mem : q ∈ p.fixups.toList) :
    ∃ k s t a b n fs v w, InCut l i file q c f k s t a b n fs v w := by
  obtain ⟨k,o,s,t,file_,sec,rfl,_,used,fixups⟩ := piece_atom made wide here_ own
  cases (show l.job.resolved.files[file]? = some f from cuts.file).symm.trans file_
  obtain ⟨y0,my,on,rfl⟩ := (fixups q).mp mem
  have some_ : ∃ ps, c.pieces[k]? = some ps := ⟨_,List.getElem?_eq_getElem (by
    rw [cuts.cut.count,← cuts.means.count]; exact (Array.getElem?_eq_some_iff.mp sec).1)⟩
  obtain ⟨ps,hs⟩ := some_
  have positive := wide f (by simpa using Array.mem_of_getElem? file_) s (by simpa using Array.mem_of_getElem? sec) y0 my
  obtain ⟨a,b,n,rs,fs,w,mp,lo,hi,recs,join,mw,same⟩ := cut_fixup cuts.cut cuts.means cuts.well sec used hs my positive
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq] at on
  exact ⟨k,s,t,a,b,n,fs,y0,w,sec,used,here_,⟨ps,hs,mp⟩,⟨rs,recs,join⟩,mw,my,on,⟨lo,hi⟩,same,rfl⟩

/-- A piece is in the image, or the layout has put an entry of it into a table. -/
def InImage (im : Image) (places : Nat → MachoLink.Piece × Nat × Fixup → Prop) (i file : Nat) (p : MachoLink.Piece) : Prop :=
  (im.at i).isSome = true ∨ ∃ z q, places z (p,file,q)

/-- The piece that a pointer of the claim is in. -/
theorem site_piece {l : Link} {x : Seen} {im : Image} {places} {z file : Nat} {q : Fixup} {y : Reloc.Pointer} {stored : Nat} (h : Site l x im places z file q y stored) :
    ∃ (i : Nat) (p : MachoLink.Piece), l.pieces.all[i]? = some p ∧ p.file = some file ∧ q ∈ p.fixups.toList ∧ CoreLink.field p.data q.offset 8 = .ok stored ∧ InImage im places i file p := by
  cases h with
  | field is =>
    rename_i i
    obtain ⟨b0,at_,_,j,ch,mem,_,_⟩ := is.kept
    cases e : l.pieces.all[i]? with
    | none =>
      have : l.pieces.all[i]! = default := by simp [getElem!_def,e]
      rw [this] at mem; cases mem
    | some p =>
      have here_ : l.pieces.all[i]! = p := by simp [getElem!_def,e]
      refine ⟨i,p,e,by rw [← here_]; exact is.file,?_,by rw [← here_]; exact is.stored,.inl (by rw [at_]; rfl)⟩
      rw [← here_]; exact List.fst_mem_of_mem_zipIdx mem
  | @entry p at_ runs _ _ _ stored =>
    have of_ : ∀ type, (p,file,q) ∈ l.runs type → p ∈ l.pieces.all.toList ∧ p.file = some file ∧ q ∈ p.fixups.toList := by
      intro type m
      obtain ⟨p',mp,m⟩ := List.mem_flatMap.mp m
      split at m
      · rename_i file' own
        split at m
        · obtain ⟨q',mq,e⟩ := List.mem_map.mp m
          cases e
          exact ⟨mp,own,(List.mergeSort_perm ..).mem_iff.mp mq⟩
        · cases m
      · cases m
    obtain ⟨mp,own,mq⟩ : p ∈ l.pieces.all.toList ∧ p.file = some file ∧ q ∈ p.fixups.toList := by
      rcases List.mem_append.mp runs with m | m
      · exact of_ _ m
      · exact of_ _ m
    obtain ⟨i,at_i⟩ := List.mem_iff_getElem?.mp mp
    exact ⟨i,p,by simpa using at_i,own,mq,stored,.inr ⟨_,_,at_⟩⟩

private theorem tiles_at {size o : Nat} : ∀ {xs : List (Nat × Nat)} {p : Nat}, Tiles size p xs → p ≤ o → o < size → ∃ x ∈ xs, x.1 ≤ o ∧ o < x.1+x.2
  | [], p, h, lo, hi => by have : p = size := h; omega
  | x :: xs, p, h, lo, hi => by
    obtain ⟨start,rest⟩ := h
    by_cases i : o < p+x.2
    · exact ⟨x,List.mem_cons_self,by omega,by omega⟩
    · obtain ⟨y,m,a,b⟩ := tiles_at rest (by omega) hi
      exact ⟨y,List.mem_cons_of_mem _ m,a,b⟩

/-- **The other way round:** each fixup of a section that has pieces is a field of one of them. -/
theorem fixup_piece {r : Resolved} {pieces : Pieces} (made : Pieces.make r = .ok pieces) (wide : ∀ f ∈ r.files.toList, ∀ s ∈ f.sections.toList, ∀ y ∈ s.fixups.toList, 0 < y.kind.width)
    {file k m : Nat} {f : ObjectFile} {s : Section} (file_ : r.files[file]? = some f) (well : f.WellFormed) (sec : f.sections[k]? = some s)
    (first : ((pieces.first[file]?).bind (·[k]?)).join = some m) {y : Fixup} (my : y ∈ s.fixups.toList) :
    ∃ (i : Nat) (t : Atom), pieces.all[i]? = some (MachoLink.Piece.ofAtom file k s t) ∧ t.start ≤ y.offset ∧ y.offset < t.start+t.size ∧ from_ t.start y ∈ t.fixups.toList := by
  have lt := (Array.getElem?_eq_some_iff.mp file_).1
  obtain ⟨a,ran,atoms⟩ := (Pieces.make_lists made).atoms file f lt file_
  obtain ⟨as,rows,ka,one,_⟩ := divided ran sec
  have is : a[k]! = as := by simp [getElem!_def,ka]
  have broad := wide f (by simpa using Array.mem_of_getElem? file_) s (by simpa using Array.mem_of_getElem? sec)
  have room : y.offset < s.size := by
    have fits := (well.sections s (Array.mem_of_getElem? sec)).2
    have a := (fits.2 y (by simpa using my)).1
    have b := fits.1
    have := broad y my
    split at b <;> omega
  obtain ⟨u,mu,lo,hi⟩ := tiles_at (divide_tiles one) (Nat.zero_le _) room
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mu
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mt
  replace at_ : as[j]? = some t := by simpa using at_
  refine ⟨m+j,t,(Pieces.make_lists made).each file k m f s a file_ sec atoms first j t (by rw [is]; exact at_),lo,hi,?_⟩
  rw [(atom_fixups one broad at_).1]
  exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨my,by simp only [starts,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨lo,hi⟩⟩,rfl⟩

/-- The symbol of a row that isn't for debuggers. -/
theorem row_symbol {h : Held} {f : ObjectFile} (means : h.Means f) {k i : Nat} (number : ((numbering h.rows 0).toArray[k]?).join = some i) :
    ∃ r y, h.rows[k]? = some r ∧ r.stab = false ∧ f.symbols[i]? = some y ∧ readSymbol r f.sections = .ok y := by
  have at_ : (numbering h.rows 0)[k]? = some (some i) := by
    rw [List.getElem?_toArray] at number
    cases e : (numbering h.rows 0)[k]? with
    | none => rw [e] at number; cases number
    | some x => rw [e] at number; exact congrArg some number
  obtain ⟨_,r,row,plain,_⟩ := numbering_kept at_
  obtain ⟨j,y,number',sym,read⟩ := means.symbols k r row plain
  have : j = i := by
    unfold Held.number at number'
    rw [at_] at number'; exact (Option.some.inj number').symm
  subst this
  refine ⟨r,y,row,plain,sym,symbol_same (by simp [means.count]) (fun n a p at_ there => ?_) read⟩
  have same := means.sections n a p (by simpa using at_) there
  exact ⟨same.address,same.size⟩

/-- **A plain relocation of eight bytes in a piece of the image is a pointer of the claim.** -/
theorem field_made {l : Link} {x : Seen} {im : Image} (fields : l.Fields x im) {i a file : Nat} {p : MachoLink.Piece} (at_ : im.at i = some a) (here_ : l.pieces.all[i]? = some p) (own : p.file = some file)
    {q : Fixup} (mem : q ∈ p.fixups.toList) (code : q.kind.code = 0) (width : q.kind.width = 8) (minus : q.kind.minus = none)
    (number : ∀ i v, q.target = .symbol i → l.job.resolved.home (l.job.resolved.referent file i) ≠ .absolute v)
    (thread : p.flags%256 = 0x13 → ∃ i u, q.target = .symbol i ∧ l.job.resolved.home (l.job.resolved.referent file i) = .outside u) :
    ∃ y stored, Field l x im i (a+q.offset) file q y stored := by
  have is : l.pieces.all[i]! = p := by simp [getElem!_def,here_]
  obtain ⟨outs,run⟩ := fields i a at_
  obtain ⟨k,at_k⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨o,_,one⟩ := outputs_at (by rw [is]; exact own) run (by rw [is]; exact at_k)
  rw [is] at one
  obtain ⟨y,rfl⟩ := pointer_made one code width minus number thread
  have stored : ∃ v, field p.data q.offset 8 = .ok v := by
    unfold Link.field Reloc.apply at one
    obtain ⟨_,_,one⟩ := bind_ok.mp one
    obtain ⟨v,got,_⟩ := bind_ok.mp one
    exact ⟨v,by rw [← width]; exact got⟩
  obtain ⟨v,got⟩ := stored
  exact ⟨y,v,⟨a,at_,rfl,k,_,by rw [is]; exact List.mem_zipIdx_iff_getElem?.mpr at_k,rfl,by rw [is]; exact one⟩,by rw [is]; exact own,by rw [is]; exact got⟩

/-- A field that names a symbol can only be filled in if that has a meaning. -/
theorem field_present {l : Link} {x : Seen} {im : Image} {p : MachoLink.Piece} {file a i : Nat} {q : Fixup} {c : Choice} {o : Reloc.Output}
    (run : l.field x im p file a q c = .ok o) (minus : q.kind.minus = none) (target : q.target = .symbol i) : l.job.resolved.home (l.job.resolved.referent file i) ≠ .missing := by
  intro gone
  unfold Link.field Reloc.apply at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,aimed,_⟩ := bind_ok.mp run
  have none_ : (l.context x im file c (p.behind l.files[file]! q)).symbol i = none := by
    show l.resolve im x.view.base c _ _ = none
    unfold Link.resolve; rw [gone]
  unfold Reloc.aim at aimed
  rw [minus,target] at aimed
  simp only [none_] at aimed
  split at aimed <;> cases aimed

/-- A local symbol that is defined in its file is its own. -/
theorem stands_own {x : Selected} {l : Link} {file i : Nat} {r : Row} (h : Stands x l file i r) (local_ : r.external = false) :
    l.job.resolved.referent file i = .own file i ∧ ∀ v, l.job.resolved.home (.own file i) = .absolute v → r.kind = 2 := by
  obtain ⟨p,s,file_,at_,read⟩ := h.symbol
  obtain ⟨_,_,ext,_,_,abs_,ins,_⟩ := readSymbol_is read
  have there : ((l.job.resolved.files[file]?).bind (·.symbols[i]?)) = some s := by
    rw [show l.job.resolved.files[file]? = some p from file_]; exact at_
  have out : s.external = false := ext.trans local_
  constructor
  · unfold Resolved.referent
    rw [there]
    rcases h.local_ local_ with kind | kind
    · simp only [abs_.mp kind,out]; rfl
    · obtain ⟨m,loc⟩ := ins.mp kind
      simp only [loc,out]; rfl
  · intro v home
    unfold Resolved.home at home
    simp only [there] at home
    rcases h.local_ local_ with kind | kind
    · exact kind
    · obtain ⟨m,loc⟩ := ins.mp kind
      unfold Resolved.symbolHome at home
      rw [loc] at home; cases home

/-! ## What a field holds -/

private theorem number_extract {d : ByteArray} {a b o n : Nat} (room : a+o+n ≤ b) (size : a+o+n ≤ d.size) : Relr.Elf.number (d.extract a b) o n = Relr.Elf.number d (a+o) n := by
  unfold Relr.Elf.number Relr.Store.read
  refine congrArg _ (List.map_congr_left fun i m => ?_)
  have := List.mem_range.mp m
  unfold Relr.Elf.bytes
  have long : (d.extract a b).size = min b d.size-a := ByteArray.size_extract
  rw [dite_eq_left (show o+i < (d.extract a b).size by omega),dite_eq_left (show a+o+i < d.size by omega)]
  refine congrArg _ ?_
  have := ByteArray.getElem_extract (b := d) (start := a) (stop := b) (i := o+i) (by omega)
  change (d.extract a b)[o+i] = d[a+o+i]
  rw [this]
  simp only [Nat.add_assoc]

theorem field_extract {d : ByteArray} {a b o n v : Nat} (got : field (d.extract a b) o n = .ok v) (positive : 0 < n) : field d (a+o) n = .ok v ∧ a+o+n ≤ b := by
  unfold field at got ⊢
  have long : (d.extract a b).size = min b d.size-a := ByteArray.size_extract
  split at got
  · rename_i room
    rw [ite_eq_left (show a+o+n ≤ d.size by omega)]
    rw [number_extract (by omega) (by omega)] at got
    exact ⟨got,by omega⟩
  · cases got

theorem extract_field {d : ByteArray} {a b p n v : Nat} (got : field d p n = .ok v) (lo : a ≤ p) (hi : p+n ≤ b) : field (d.extract a b) (p-a) n = .ok v := by
  unfold field at got ⊢
  have long : (d.extract a b).size = min b d.size-a := ByteArray.size_extract
  split at got
  · rename_i room
    by_cases zero : n = 0
    · subst zero
      rw [ite_eq_left (by omega)]
      cases got; rfl
    · rw [ite_eq_left (by omega),number_extract (by omega) (by omega),show a+(p-a) = p by omega]
      exact got
  · cases got

/-- **The field in Bald's section holds what the claim's piece does.** `fits` says that it is in the section, which the Lean linker checks for each relocation. -/
theorem stored_cut {l : Link} {file i : Nat} {h : Held} {allowed} {c : Parts} {f : ObjectFile} (cuts : Cuts l file h allowed c f) {q : Fixup} {k s t a b n fs v w}
    (is : InCut l i file q c f k s t a b n fs v w) {s' : Section} (held : c.held.sections[n]? = some s') (fits : w.offset+8 ≤ s'.size)
    {p : MachoLink.Piece} (here_ : l.pieces.all[i]? = some p) {stored : Nat} (got : field p.data q.offset 8 = .ok stored) :
    zeroFilled s'.flags = false ∧ field s'.data w.offset 8 = .ok stored := by
  cases here_.symm.trans is.piece
  obtain ⟨ps,hps,mp⟩ := is.inside
  have lt := (Array.getElem?_eq_some_iff.mp is.sec).1
  obtain ⟨s0,at_⟩ : ∃ s0, h.sections[k]? = some s0 := ⟨_,List.getElem?_eq_getElem (by rw [← cuts.means.count]; exact lt)⟩
  have same := cuts.means.sections k s0 s at_ is.sec
  obtain ⟨s1,there,of_⟩ := cuts.cut.parts k s0 ps at_ hps _ mp
  cases held.symm.trans there
  rw [is.from_] at got
  simp only [MachoLink.Piece.ofAtom] at got
  split at got
  · rename_i zero
    unfold field at got
    split at got
    · rename_i h; simp at h
    · cases got
  · rename_i some_
    have some_ : zeroFilled s0.flags = false := by rw [← same.flags]; simpa using some_
    have data : s.data = s0.data := same.data fun ⟨d,_⟩ => is.used d
    refine ⟨by rw [of_.flags]; exact some_,?_⟩
    obtain ⟨got,_⟩ := field_extract got (by decide)
    have lo := is.atom.1
    rw [show t.start+(from_ t.start v).offset = v.offset from Nat.add_sub_cancel' lo] at got
    rw [of_.data,ite_eq_right (by simp [some_])]
    have off := is.same.offset
    have size := of_.size
    simp only at size off
    have := extract_field (a := a) (b := b) (data ▸ got) is.range.1 (by have := is.range; omega)
    rwa [show v.offset-a = w.offset by omega] at this

#print axioms field_present
#print axioms stands_own
#print axioms field_made
/-- A cut section keeps its type. -/
theorem flags_cut {l : Link} {file i : Nat} {h : Held} {allowed} {c : Parts} {f : ObjectFile} (cuts : Cuts l file h allowed c f) {q : Fixup} {k s t a b n fs v w}
    (is : InCut l i file q c f k s t a b n fs v w) {s' : Section} (held : c.held.sections[n]? = some s') : s'.flags = s.flags := by
  obtain ⟨ps,hps,mp⟩ := is.inside
  have lt := (Array.getElem?_eq_some_iff.mp is.sec).1
  obtain ⟨s0,at_⟩ : ∃ s0, h.sections[k]? = some s0 := ⟨_,List.getElem?_eq_getElem (by rw [← cuts.means.count]; exact lt)⟩
  obtain ⟨s1,there,of_⟩ := cuts.cut.parts k s0 ps at_ hps _ mp
  cases held.symm.trans there
  rw [of_.flags,(cuts.means.sections k s0 s at_ is.sec).flags]

#print axioms stored_cut
#print axioms row_symbol
#print axioms fixup_piece
#print axioms piece_cut
#print axioms site_piece
#print axioms cut_fixup
#print axioms fixup_cut
#print axioms pointer_made
#print axioms piece_atom
end MachoLink.Bald
