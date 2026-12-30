import MachoLinkPointed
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
structure InCut (l : Link) (im : Image) (i file : Nat) (q : Fixup) (c : Parts) (f : ObjectFile) (k : Nat) (s : Section) (t : Atom) (a b n : Nat) (fs : List Fixup) (y z : Fixup) : Prop where
  sec : f.sections[k]? = some s
  piece : l.pieces.all[i]! = MachoLink.Piece.ofAtom file k s t
  inside : ∃ ps, c.pieces[k]? = some ps ∧ (a,b,n) ∈ ps
  records : ∃ rs, c.held.records[n]? = some rs ∧ joined c.held.arch c.held.target none (rs.map raw) = .ok fs
  mem : z ∈ fs
  own : y ∈ s.fixups.toList
  atom : t.start ≤ y.offset ∧ y.offset < t.start+t.size
  range : a ≤ y.offset ∧ y.offset < b
  same : SameFixup f s c.pieces a z y
  from_ : q = from_ t.start y

theorem field_cut {l : Link} {x : Seen} {im : Image} {h : Held} {allowed} {c : Parts} {f : ObjectFile} {file i : Nat} (cuts : Cuts l file h allowed c f)
    (made : Pieces.make l.job.resolved = .ok l.pieces) (wide : ∀ f ∈ l.job.resolved.files.toList, ∀ s ∈ f.sections.toList, ∀ y ∈ s.fixups.toList, 0 < y.kind.width)
    {z : Nat} {q : Fixup} {y : Reloc.Pointer} {stored : Nat} (field : Field l x im i z file q y stored) :
    ∃ k s t a b n fs v w, InCut l im i file q c f k s t a b n fs v w := by
  obtain ⟨b0,at_,_,j,ch,mem,_,_⟩ := field.kept
  have piece_ : ∃ p, l.pieces.all[i]? = some p := by
    cases e : l.pieces.all[i]? with
    | some p => exact ⟨p,rfl⟩
    | none =>
      have : l.pieces.all[i]! = default := by simp [getElem!_def,e]
      rw [this] at mem; cases mem
  obtain ⟨p,here_⟩ := piece_
  have is : l.pieces.all[i]! = p := by simp [getElem!_def,here_]
  have own := field.file
  rw [is] at own mem
  obtain ⟨k,o,s,t,file_,sec,rfl,_,used,fixups⟩ := piece_atom made wide here_ own
  cases (show l.job.resolved.files[file]? = some f from cuts.file).symm.trans file_
  obtain ⟨y0,my,on,rfl⟩ := (fixups q).mp (List.fst_mem_of_mem_zipIdx mem)
  have some_ : ∃ ps, c.pieces[k]? = some ps := ⟨_,List.getElem?_eq_getElem (by
    rw [cuts.cut.count,← cuts.means.count]; exact (Array.getElem?_eq_some_iff.mp sec).1)⟩
  obtain ⟨ps,hs⟩ := some_
  have positive := wide f (by simpa using Array.mem_of_getElem? file_) s (by simpa using Array.mem_of_getElem? sec) y0 my
  obtain ⟨a,b,n,rs,fs,w,mp,lo,hi,recs,join,mw,same⟩ := cut_fixup cuts.cut cuts.means cuts.well sec used hs my positive
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq] at on
  exact ⟨k,s,t,a,b,n,fs,y0,w,sec,is,⟨ps,hs,mp⟩,⟨rs,recs,join⟩,mw,my,on,⟨lo,hi⟩,same,rfl⟩

#print axioms field_cut
#print axioms cut_fixup
#print axioms fixup_cut
#print axioms pointer_made
#print axioms piece_atom
end MachoLink.Bald
