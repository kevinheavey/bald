import MachoLinkBaldPieces
import MachoLinkPieces
import MachoLinkGrown

/-! Compact unwind records in Bald's words. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink Read

/-- Every record is a pointer of its own, as compilers write them for compact unwinding. -/
structure Pointers (rs : List Reloc.Record) : Prop where
  plain : ∀ r ∈ rs, r.code = 0 ∧ r.length = 3 ∧ r.pcrel = false
  once : rs.Pairwise fun r q => r.offset ≠ q.offset

/-- Record `r` is fixup `y`. -/
structure Alone (resolve : Raw → Result Target) (r : Reloc.Record) (y : Fixup) : Prop where
  offset : y.offset = r.offset
  code : y.kind.code = 0
  width : y.kind.width = 8
  minus : y.kind.minus = none
  pcrel : y.kind.pcrel = false
  addend : y.addend = 0
  target : resolve (raw r) = .ok y.target

theorem joined_alone {arch : Arch} {resolve : Raw → Result Target} : ∀ {rs : List Reloc.Record} {fs : List Fixup}, (∀ r ∈ rs, r.code = 0 ∧ r.length = 3 ∧ r.pcrel = false) →
    joined arch resolve none (rs.map raw) = .ok fs → Pairs (Alone resolve) rs fs
  | [], fs, _, run => by
    simp only [List.map_nil,joined] at run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases run; exact .nil
  | r :: rs, fs, plain, run => by
    obtain ⟨code,length,pcrel⟩ := plain r List.mem_cons_self
    have a : (some (raw r).code == addendCode arch) = false := by
      rw [show (raw r).code = 0 from code]; cases arch <;> rfl
    have b : ((raw r).code == subtractorCode arch) = false := by
      rw [show (raw r).code = 0 from code]; cases arch <;> rfl
    simp only [List.map_cons,joined,joinRecord,a,b,Bool.false_eq_true,ite_false] at run
    obtain ⟨j,step,run⟩ := bind_ok.mp run
    obtain ⟨_,_,step⟩ := bind_ok.mp step
    obtain ⟨_,_,step⟩ := bind_ok.mp step
    obtain ⟨t,to,step⟩ := bind_ok.mp step
    cases step
    obtain ⟨tail,rest,run⟩ := bind_ok.mp run
    cases run
    refine .cons ⟨rfl,code,?_,rfl,pcrel,rfl,to⟩ (joined_alone (fun q m => plain q (List.mem_cons_of_mem _ m)) rest)
    show 2^r.length = 8
    rw [length]

/-- Two lists that go together by a key: what one has at a key, the other has too. -/
theorem Pairs.found {α β : Type} {R : α → β → Prop} {p : α → Nat} {q : β → Nat} (key : ∀ a b, R a b → p a = q b) {i : Nat} : ∀ {as : List α} {bs : List β}, Pairs R as bs →
    (as.Pairwise fun a c => p a ≠ p c) → match bs.find? (q · == i) with
      | none => ∀ a ∈ as, p a ≠ i
      | some b => ∃ a ∈ as, p a = i ∧ R a b ∧ ∀ c ∈ as, p c = i → c = a
  | [], [], .nil, _ => fun _ h => by simp at h
  | a :: as, b :: bs, .cons here more, once => by
    obtain ⟨apart,once⟩ := List.pairwise_cons.mp once
    have ih := more.found (i := i) key once
    have same := key a b here
    rw [List.find?_cons]
    by_cases e : q b = i
    · have t : (q b == i) = true := by simpa using e
      simp only [t]
      refine ⟨a,List.mem_cons_self,same.trans e,here,fun c m is => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · rfl
      · exact absurd ((same.trans e).trans is.symm) (apart c m)
    · have t : (q b == i) = false := by simpa using e
      simp only [t]
      split
      · next none_ =>
        rw [none_] at ih
        intro c m
        rcases List.mem_cons.mp m with rfl | m
        · exact fun h => e (same.symm.trans h)
        · exact ih c m
      · next b' some_ =>
        rw [some_] at ih
        obtain ⟨c,m,is,r,only⟩ := ih
        refine ⟨c,List.mem_cons_of_mem _ m,is,r,fun d m' is' => ?_⟩
        rcases List.mem_cons.mp m' with rfl | m'
        · exact absurd (same.symm.trans is') e
        · exact only d m' is'

/-- Record `r` of Bald's cut object and fixup `y` of the Lean linker's section `p`, for a pointer. -/
structure Told (x : Parts) (f : ObjectFile) (p : Section) (r : Reloc.Record) (y : Fixup) : Prop where
  offset : r.offset = y.offset
  code : y.kind.code = 0
  minus : y.kind.minus = none
  addend : y.addend = 0
  target : ∃ t, x.held.target (raw r) = .ok t ∧
    Same f x.pieces (fun v => ∃ j w, y.target = .section_ j ∧ field p.data y.offset 8 = .ok w ∧ w < 2^63 ∧ v = w) t y.target

theorem pointers_told {h : Held} {allowed} {x : Parts} (cut : CutFrom h allowed x) {f : ObjectFile} (means : h.Means f) (well : f.WellFormed) {k n : Nat} {p : Section}
    (hp : f.sections[k]? = some p) (used : ¬debug p) (one : x.pieces[k]? = some [(0,p.size,n)]) {rs : List Reloc.Record} (records : x.held.records[n]? = some rs)
    (pointers : ∀ r ∈ rs, r.code = 0 ∧ r.length = 3 ∧ r.pcrel = false) (wide : ∀ y ∈ p.fixups, 0 < y.kind.width) : Pairs (Told x f p) rs p.fixups.toList := by
  obtain ⟨rs',fs,at_,joins,same⟩ := piece_fixups cut means well hp used one List.mem_cons_self
  rw [records] at at_
  cases at_
  have alone := joined_alone pointers joins
  have whole := (well.sections p (Array.mem_of_getElem? hp))
  have inside : ∀ y ∈ p.fixups.toList, (decide (0 ≤ y.offset) && decide (y.offset < p.size)) = true := fun y m => by
    have m : y ∈ p.fixups := by simpa using m
    have := whole.2.2 y m
    have size := whole.2.1
    have := wide y m
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    split at size <;> omega
  simp only at same
  rw [List.filter_eq_self.mpr inside] at same
  refine alone.trans (fun r z y a s => ?_) same
  have width : y.kind.width = 8 := by rw [← s.width,a.width]
  have minus : y.kind.minus = none := by
    have := s.minus
    rw [a.minus] at this
    cases e : y.kind.minus with
    | none => rfl
    | some _ => rw [e] at this; cases this
  have code : y.kind.code = 0 := by rw [← s.code,a.code]
  have addend : y.addend = 0 := by rw [← s.addend,a.addend]
  refine ⟨by rw [s.offset,a.offset]; omega,code,minus,addend,z.target,a.target,?_⟩
  have to := s.target
  revert to
  cases z.target <;> cases e : y.target <;> simp only [Same] <;> intro to
  · exact to
  · exact to
  · exact to
  · obtain ⟨ps,at_,to⟩ := to
    refine ⟨ps,at_,to.imp id fun near v t wanted => near v t ?_⟩
    obtain ⟨j,w,is,read,small,rfl⟩ := wanted
    refine ⟨j,is,?_⟩
    have form : Reloc.rule f.arch y.kind = some ⟨.address,.number 8,false⟩ := by
      unfold Reloc.rule; rw [code,width]; cases f.arch <;> rfl
    have signed_ : (BitVec.ofNat (8*8) w).toInt = w := by
      change (BitVec.ofNat 64 w).toInt = w
      have small' : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [small']; omega),small']
    unfold ends
    simp only [form,minus,e,width,read,Reloc.implicit,code,addend,Option.map_some,Option.getD_some,Except.toOption]
    simp [signed_]

/-- Section `n` and address `a` of the object are what record `r` names, whose field holds `stored`. -/
def Which (h : Held) (home : List Nat) (r : Reloc.Record) (stored n a : Nat) : Prop :=
  if r.external = true then ∃ y, h.rows[r.number]? = some y ∧ y.kind = 0xe ∧ home[r.number]? = some n ∧ a = y.value+stored else r.number = n+1 ∧ a = stored

/-- **Where a pointer of Bald's object leads**: field `i` of section `n` to address `t` of the image, if `went k w` says that section `k` went to `w`. -/
def Goes (h : Held) (home : List Nat) (went : Nat → Nat → Prop) (n i t : Nat) : Prop := ∃ s rs r stored k a q w, h.sections[n]? = some s ∧ h.records[n]? = some rs ∧
  r ∈ rs ∧ r.offset = i ∧ field s.data i 8 = .ok stored ∧
  Which h home r stored k a ∧ h.sections[k]? = some q ∧ went k w ∧ (t : Int) = ((w : Int)+a-q.address)%2^64 ∧ (¬ r.external = true → q.address ≤ a ∧ w+a-q.address < 2^64)

/-- An atom that starts where Bald cuts, or before, holds what is at a place in Bald's piece. -/
theorem atom_in {atoms : Array Atom} {off j : Nat} {size : Nat} (tiles : Tiles size 0 (atoms.toList.map fun a => (a.start,a.size))) (found : atomAt atoms off = some j)
    {start : Nat} (cut : start = 0 ∨ ∃ a ∈ atoms, a.start = start) (le : start ≤ off) : ∃ a, atoms[j]? = some a ∧ start ≤ a.start ∧ a.start ≤ off ∧ off ≤ a.start+a.size ∧ a.start+a.size ≤ size := by
  obtain ⟨a,at_,low,high⟩ := atomAt_contains found
  obtain ⟨bounds,apart⟩ := tiles.apart
  have lt := (Array.getElem?_eq_some_iff.mp at_).1
  have is := (Array.getElem?_eq_some_iff.mp at_).2
  have top := (bounds (a.start,a.size) (List.mem_map.mpr ⟨a,by simpa using Array.mem_of_getElem? at_,rfl⟩)).2
  refine ⟨a,at_,?_,low,high,top⟩
  rcases cut with rfl | ⟨c,m,rfl⟩
  · exact Nat.zero_le _
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp m
  have rises : ∀ i j, i ≤ j → j < atoms.size → (atoms[i]!).start ≤ (atoms[j]!).start := fun i j le lt => by
    rcases Nat.eq_or_lt_of_le le with rfl | less
    · exact Nat.le_refl _
    have := List.pairwise_iff_getElem.mp apart i j (by simpa using Nat.lt_trans less lt) (by simpa using lt) less
    simp only [List.getElem_map,Array.getElem_toList] at this
    rw [getElem!_pos atoms i (by omega),getElem!_pos atoms j lt]; omega
  have first : (atoms[0]!).start ≤ off := Nat.le_trans (rises 0 i (Nat.zero_le _) hi) (by rw [getElem!_pos atoms i hi]; exact le)
  have search := lastBefore_is (start := fun k => (atoms[k]!).start) (p := off) rises (by omega : 0 < atoms.size) first
  have last : j = lastBefore (fun k => (atoms[k]!).start) atoms.size off := by
    unfold atomAt at found
    simp only at found
    split at found
    · split at found
      · exact (Option.some.inj found).symm
      · cases found
    · cases found
  rw [← last] at search
  have : i ≤ j := by
    by_cases more : j < i
    · have := search.2.2 i more hi
      simp only [getElem!_pos atoms i hi] at this; omega
    · omega
  have := rises i j this lt
  rw [getElem!_pos atoms i hi,getElem!_pos atoms j lt,is] at this
  exact this

/-- An object of the link, as Bald has it after cutting. -/
structure Object (l : Resolved) (pcs : Pieces) (file : Nat) (f : ObjectFile) (h : Held) (allowed : Nat → Nat → Prop) (x : Parts) : Prop where
  there : l.files[file]? = some f
  /-- Bald's record stands for the file as it was read. After that, the Lean linker gives the records of `__eh_frame` relocations and symbols. -/
  means : ∃ g : ObjectFile, h.Means g ∧ g.WellFormed ∧ g.Grown f
  well : f.WellFormed
  cut : CutFrom h allowed x
  laid : pcs.Laid l file
  /-- Bald only cuts where the Lean linker does, but for ends of sections and zeros (`Proposed.starts`). -/
  aligned : ∀ (k c : Nat) (s : Section) (atoms : Array Atom), allowed k c → f.sections[k]? = some s → c < s.size → zeroFilled s.flags = false →
    (pcs.atoms[file]!)[k]? = some atoms → ∃ a ∈ atoms, a.start = c
  wide : ∀ s ∈ f.sections, ∀ y ∈ s.fixups, 0 < y.kind.width
  /-- Addresses in an object are small. -/
  low : ∀ s ∈ f.sections, s.address+s.size < 2^63

/-- The section before the cut. -/
theorem Object.old {l : Resolved} {pcs : Pieces} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {x : Parts} (o : Object l pcs file f h allowed x) {k : Nat} {p : Section}
    (hp : f.sections[k]? = some p) : ∃ s, h.sections[k]? = some s ∧ p.flags = s.flags ∧ p.address = s.address ∧ p.size = s.size ∧ (isFrames p = false → SameSection s p) := by
  obtain ⟨g,means,_,grown⟩ := o.means
  have lt : k < g.sections.size := by rw [← grown.count]; exact (Array.getElem?_eq_some_iff.mp hp).1
  have at_ := Array.getElem?_eq_getElem lt
  obtain ⟨is,same⟩ := grown.sections k _ p at_ hp
  have lt' : k < h.sections.length := by rw [← means.count]; exact lt
  have ss := means.sections k _ _ (List.getElem?_eq_getElem lt') at_
  refine ⟨_,List.getElem?_eq_getElem lt',by rw [is]; exact ss.flags,by rw [is]; exact ss.address,by rw [is]; exact ss.size,fun plain => ?_⟩
  rw [same (by rw [is] at plain; exact plain)]; exact ss

theorem Pairs.imp {α β : Type} {R S : α → β → Prop} (to_ : ∀ a b, R a b → S a b) : ∀ {as : List α} {bs : List β}, Pairs R as bs → Pairs S as bs
  | _, _, .nil => .nil
  | _, _, .cons here more => .cons (to_ _ _ here) (more.imp to_)

/-- The records of a section of pointers are its fixups. -/
theorem Object.told {l : Resolved} {pcs : Pieces} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {x : Parts} (o : Object l pcs file f h allowed x) {k n : Nat} {p : Section}
    (hp : f.sections[k]? = some p) (used : ¬debug p) (plain : isFrames p = false) (one : x.pieces[k]? = some [(0,p.size,n)]) {rs : List Reloc.Record}
    (records : x.held.records[n]? = some rs) (pointers : ∀ r ∈ rs, r.code = 0 ∧ r.length = 3 ∧ r.pcrel = false) : Pairs (Told x f p) rs p.fixups.toList := by
  obtain ⟨g,means,well,grown⟩ := o.means
  have back : ∀ (j : Nat) t, f.sections[j]? = some t → ∃ u, g.sections[j]? = some u ∧ t.address = u.address ∧ t.size = u.size ∧ (isFrames t = false → t = u) := fun j t ht => by
    have lt : j < g.sections.size := by rw [← grown.count]; exact (Array.getElem?_eq_some_iff.mp ht).1
    obtain ⟨is,same⟩ := grown.sections j _ t (Array.getElem?_eq_getElem lt) ht
    exact ⟨_,Array.getElem?_eq_getElem lt,by rw [is],by rw [is],fun no => same (by rw [is] at no; exact no)⟩
  obtain ⟨u,hu,_,_,same⟩ := back k p hp
  obtain rfl := same plain
  refine (pointers_told o.cut means well hu used one records pointers (o.wide p (Array.mem_of_getElem? hp))).imp fun r y t => ⟨t.offset,t.code,t.minus,t.addend,?_⟩
  obtain ⟨z,to,at_⟩ := t.target
  refine ⟨z,to,?_⟩
  revert at_
  cases z <;> cases y.target <;> simp only [Same] <;> intro at_
  · exact at_
  · exact at_
  · exact at_
  · obtain ⟨ps,hps,near⟩ := at_
    refine ⟨ps,hps,near.imp id fun near v t wanted ht low high => ?_⟩
    obtain ⟨t',ht',address,size,_⟩ := back _ t ht
    rw [address] at low high ⊢; rw [size] at high
    exact near v t' wanted ht' low high

/-- What `locate` finds. -/
theorem located {l : Resolved} {pcs : Pieces} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {x : Parts} (o : Object l pcs file f h allowed x) {k v m off : Nat}
    (found : pcs.locate l file k v = some (m,off)) : ∃ s atoms j a, f.sections[k]? = some s ∧ (pcs.atoms[file]!)[k]? = some atoms ∧ s.address ≤ v ∧
      atomAt atoms (v-s.address) = some j ∧ atoms[j]? = some a ∧ off = v-s.address-a.start ∧ pcs.all[m]? = some (Pieces.ofAtom file k s a) ∧
      Tiles s.size 0 (atoms.toList.map fun a => (a.start,a.size)) := by
  have own : l.files[file]! = f := by rw [getElem!_def,o.there]
  obtain ⟨as,first,divide,has,firsts,size,each_⟩ := o.laid.all
  rw [own] at divide size each_
  unfold Pieces.locate at found
  simp only [Option.bind_eq_bind,o.there,Option.bind_some,has,firsts] at found
  obtain ⟨s,hs,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨n,hn,found⟩ := Option.bind_eq_some_iff.mp found
  split at found
  · cases found
  next low =>
  obtain ⟨atoms,ha,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨j,hj,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨a,hat,found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  have lt := (Array.getElem?_eq_some_iff.mp hs).1
  have secs : f.sections[k]! = s := by rw [getElem!_def,hs]
  have ats : as[k]! = atoms := by rw [getElem!_def,ha]
  obtain ⟨q,hq,placed⟩ := each_ k lt
  rw [secs,ats] at placed
  rw [hq] at hn
  have hn : q = some n := by simpa using hn
  subst hn
  unfold Pieces.Placed at placed
  split at placed
  · cases placed
  obtain ⟨n',e,put⟩ := placed
  cases e
  obtain ⟨as',rows,hk,run⟩ := (Pieces.divided_file divide).2 k s hs
  rw [ha] at hk
  cases hk
  exact ⟨s,atoms,j,a,hs,by rw [getElem!_def,has]; exact ha,by omega,hj,hat,rfl,put j a hat,divide_tiles run⟩

theorem Follow.bounds {size : Nat} : ∀ {p : Nat} {ps : List Piece}, Follow size p ps → p ≤ size ∧ (∀ q ∈ ps, p ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ size) ∧ ∀ q, ps.getLast? = some q → q.2.1 = size
  | p, [], h => ⟨Nat.le_of_eq h,fun _ m => by simp at m,fun _ m => by simp at m⟩
  | p, (a,b,n) :: ps, ⟨start,le,rest⟩ => by
    subst start
    obtain ⟨top,bounds,last⟩ := Follow.bounds rest
    refine ⟨by omega,fun q m => ?_,fun q m => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨Nat.le_refl _,le,top⟩
      · have := bounds q m; exact ⟨by omega,this.2⟩
    · cases ps with
      | nil => cases m; exact rest
      | cons c ps => rw [List.getLast?_cons_cons] at m; exact last q m

/-- **What the claim finds for a pointer is what Bald's record names.** -/
theorem reach {l : Resolved} {pcs : Pieces} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {x : Parts}
    (o : Object l pcs file f h allowed x) {k0 n0 : Nat} {p : Section} (hp : f.sections[k0]? = some p) (used : ¬debug p) (plain : isFrames p = false)
    (one : x.pieces[k0]? = some [(0,p.size,n0)]) {rs : List Reloc.Record} (records : x.held.records[n0]? = some rs) (pointers : Pointers rs)
    -- A pointer to a symbol has no number of its own.
    (bare : ∀ r ∈ rs, r.external = true → field p.data r.offset 8 = .ok 0)
    {i k v m off : Nat} (points : p.Points f i k v) (found : pcs.locate l file k v = some (m,off)) (solid : (pcs.all[m]!).size ≠ 0)
    (inner : ∀ s, f.sections[k]? = some s → v < s.address+s.size ∧ zeroFilled s.flags = false) :
    ∃ s0 r stored n q ps a b y, x.held.sections[n0]? = some s0 ∧ r ∈ rs ∧ r.offset = i ∧ field s0.data i 8 = .ok stored ∧ Which x.held x.home r stored n v ∧ x.held.sections[n]? = some q ∧
      x.pieces[k]? = some ps ∧ (a,b,n) ∈ ps ∧ pcs.all[m]? = some y ∧ y.file = some file ∧ y.section_ = k ∧ y.size ≠ 0 ∧ q.address ≤ y.address ∧ y.address < q.address+q.size ∧
      y.address ≤ v ∧ v ≤ q.address+q.size ∧ off = v-y.address := by
  obtain ⟨y,stored,hy,-,-,read,to⟩ := points
  have cut := o.cut
  -- Both read the same number.
  obtain ⟨s0,hs0,read'⟩ : ∃ s0, x.held.sections[n0]? = some s0 ∧ field s0.data i 8 = .ok stored := by
    obtain ⟨sec,hsec,_,_,_,ss⟩ := o.old hp
    have ss := ss plain
    obtain ⟨p',hp',piece⟩ := cut.parts k0 sec _ hsec one _ List.mem_cons_self
    simp only at hp' piece
    refine ⟨p',hp',?_⟩
    have data := ss.data fun b => used b.1
    have sized := (o.well.sections p (Array.mem_of_getElem? hp)).2.1
    have is := piece.data
    rw [← ss.flags,← data] at is
    split at is
    · next z =>
      rw [ite_eq_left z] at sized
      unfold field at read
      rw [sized] at read
      simp at read
    · next z =>
      rw [ite_eq_right z] at sized
      have whole : p.data.extract 0 p.size = p.data := by rw [← sized]; simp
      rw [is,whole]; exact read
  -- The record is the fixup.
  have pairs := o.told hp used plain one records pointers.plain
  have found_ := pairs.found (p := (·.offset)) (q := (·.offset)) (i := i) (fun _ _ h => h.offset) pointers.once
  unfold Section.at at hy
  rw [← Array.find?_toList] at hy
  rw [hy] at found_
  obtain ⟨r,mr,at_i,told,-⟩ := found_
  obtain ⟨s,atoms,j,atom,hs,hatoms,low,hj,hatom,rfl,hall,tiles⟩ := located o found
  obtain ⟨sec,hsec,_,address,size,_⟩ := o.old hs
  have small := o.low s (Array.mem_of_getElem? hs)
  have fits : v ≤ s.address+s.size := by
    obtain ⟨b,hb,_,le⟩ := atomAt_contains hj
    rw [hatom] at hb; cases hb
    have := (tiles.apart.1 (atom.start,atom.size) (List.mem_map.mpr ⟨atom,by simpa using Array.mem_of_getElem? hatom,rfl⟩)).2
    simp only at this; omega
  -- Bald's piece is the one around the address.
  obtain ⟨n,ps,hps,which,around⟩ : ∃ n ps, x.pieces[k]? = some ps ∧ Which x.held x.home r stored n v ∧ ((∃ b c, ps = [(b,c,n)]) ∨ Around ps (v-s.address) n) := by
    obtain ⟨t',to',target⟩ := told.target
    unfold Held.target Raw.target at to'
    have number : (raw r).number = r.number := rfl
    have external : (raw r).external = r.external := rfl
    rw [external,number] at to'
    unfold Which
    by_cases ext : r.external = true
    · rw [ite_eq_left ext] at to'
      simp only [ext,ite_true]
      rw [cut.rows] at to' ⊢
      obtain ⟨idx,at_row⟩ : ∃ idx, (numbering h.rows 0)[r.number]? = some (some idx) := by
        cases e : (numbering h.rows 0)[r.number]? with
        | none => simp only [List.getElem?_toArray,e] at to'; cases to'
        | some o => cases o with
          | none => simp only [List.getElem?_toArray,e] at to'; cases to'
          | some idx => exact ⟨idx,rfl⟩
      simp only [List.getElem?_toArray,at_row] at to'
      cases to'
      obtain ⟨_,row,hrow,stab,_⟩ := numbering_kept at_row
      obtain ⟨_,means,_,grown⟩ := o.means
      obtain ⟨i',sym,num,hsym,reads⟩ := means.symbols _ row hrow stab
      have hsym := grown.symbols _ _ hsym
      have : i' = idx := by
        unfold Held.number at num; rw [at_row] at num; exact (Option.some.inj num).symm
      subst this
      rcases to with ⟨to,_⟩ | ⟨j',to,inside,rfl⟩
      · rw [to] at target; cases target
      rw [to] at target
      have : i' = j' := target
      subst this
      have symbol : f.symbols[i']! = sym := by rw [getElem!_def,hsym]
      rw [symbol] at inside ⊢
      unfold readSymbol at reads
      obtain ⟨loc,locates,reads⟩ := bind_ok.mp reads
      obtain ⟨_,_,reads⟩ := bind_ok.mp reads
      obtain ⟨_,_,reads⟩ := bind_ok.mp reads
      cases reads
      simp only at inside ⊢
      subst inside
      unfold symbolLocation at locates
      split at locates
      · split at locates <;> cases locates
      · cases locates
      · cases locates
      · next kind =>
        split at locates
        case h_2 => cases locates
        obtain ⟨_,sect,locates⟩ := bind_ok.mp locates
        obtain ⟨_,_,locates⟩ := bind_ok.mp locates
        cases locates
        have sect : row.sect ≠ 0 := by simpa using require_ok.mp sect
        have zero : stored = 0 := by
          have := bare r mr ext
          rw [at_i,read] at this; cases this; rfl
        subst zero
        have lt : row.sect-1 < x.pieces.length := by rw [cut.count]; exact (List.getElem?_eq_some_iff.mp hsec).1
        have homes : r.number < x.home.length := by rw [cut.home.1]; exact (List.getElem?_eq_some_iff.mp hrow).1
        have := cut.home.2 _ row _ hrow stab kind sect (List.getElem?_eq_getElem homes) _ sec (List.getElem?_eq_getElem lt) hsec
        refine ⟨_,_,List.getElem?_eq_getElem lt,⟨row,hrow,kind,List.getElem?_eq_getElem homes,by rw [told.addend]; simp⟩,.inr ?_⟩
        rw [told.addend,address]
        simpa using this
      · cases locates
    · rw [ite_eq_right ext] at to'
      simp only [ext,ite_false,Bool.false_eq_true]
      obtain ⟨_,test,to'⟩ := bind_ok.mp to'
      have test := require_ok.mp test
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      cases to'
      rcases to with ⟨to,rfl⟩ | ⟨j',to,_⟩
      · rw [to] at target
        obtain ⟨ps,hps,target⟩ := target
        rw [told.addend] at low fits ⊢
        simp only [Int.add_zero,Int.toNat_natCast] at low fits ⊢
        refine ⟨r.number-1,ps,hps,⟨by omega,trivial⟩,target.imp id fun each_ => ?_⟩
        have := each_ stored s ⟨k,stored,rfl,by rw [← told.offset,at_i]; exact read,by omega,rfl⟩ hs (by omega) (by omega)
        rw [show ((stored : Int)-s.address).toNat = stored-s.address by omega] at this
        exact this
      · rw [to] at target; cases target
  obtain ⟨nonempty,follow⟩ := cut.follow k sec ps hsec hps
  obtain ⟨_,bounds,last⟩ := follow.bounds
  have around : Around ps (v-s.address) n := by
    rcases around with ⟨b,c',rfl⟩ | around
    · have := bounds (b,c',n) (by simp)
      have b0 : b = 0 := follow.1
      exact ⟨b,c',by simp,by omega,.inr rfl⟩
    · exact around
  obtain ⟨a0,b0,mp,above,below⟩ := around
  have ⟨_,_,top⟩ := bounds _ mp
  have under : v-s.address ≤ b0 := by
    rcases below with lt | is
    · omega
    · have := last _ is; simp only at this; omega
  obtain ⟨atom',hatom',cutlow,startlow,_,atomtop⟩ := atom_in tiles hj (start := a0) (by
    by_cases z : a0 = 0
    · exact .inl z
    · exact .inr (o.aligned k a0 s atoms (cut.cuts k ps hps _ mp z) hs (by have := (inner s hs).1; omega) (inner s hs).2 hatoms)) above
  rw [hatom] at hatom'
  cases hatom'
  obtain ⟨q,hq,piece⟩ := cut.parts k sec ps hsec hps _ mp
  simp only at hq piece
  have solid : atom.size ≠ 0 := by
    rw [getElem!_def,hall] at solid; exact solid
  have qa := piece.address
  have qs := piece.size
  have inb : atom.start < b0 := by
    rcases below with lt | is
    · omega
    · have := last _ is; simp only at this; omega
  refine ⟨s0,r,stored,n,q,ps,a0,b0,_,hs0,mr,at_i,read',which,hq,hps,mp,hall,rfl,rfl,solid,?_,?_,?_,by omega,?_⟩ <;> simp only [Pieces.ofAtom] <;> omega

/-- **What stays when Bald gives out addresses.** Section `n` went to `w` if `went n w`. -/
structure Sits (pcs : Pieces) (at_ : Nat → Option Nat) (file : Nat) (x : Parts) (went : Nat → Nat → Prop) (wanted : Nat → Prop) : Prop where
  /-- What the image has of a piece is where its section puts it. -/
  put : ∀ (k n a b w m c : Nat) (q : Section) (ps : List Piece) (p : MachoLink.Piece), x.pieces[k]? = some ps → (a,b,n) ∈ ps → x.held.sections[n]? = some q → went n w →
    pcs.all[m]? = some p → p.file = some file → p.section_ = k → p.size ≠ 0 → q.address ≤ p.address → p.address < q.address+q.size → at_ m = some c → c = w+(p.address-q.address)
  /-- What the image has, went somewhere. The Lean linker may find a place for something that nothing needs, so this is only about the pieces `wanted`. -/
  goes : ∀ (k n a b m c : Nat) (q : Section) (ps : List Piece) (p : MachoLink.Piece), wanted m → x.pieces[k]? = some ps → (a,b,n) ∈ ps → x.held.sections[n]? = some q →
    pcs.all[m]? = some p → p.file = some file → p.section_ = k → p.size ≠ 0 → q.address ≤ p.address → p.address < q.address+q.size → at_ m = some c → ∃ w, went n w
  room : ∀ (n w : Nat) (q : Section), x.held.sections[n]? = some q → went n w → w+q.size < 2^64

theorem Which.same {h : Held} {home : List Nat} {r : Reloc.Record} {stored n a n' a' : Nat} (one : Which h home r stored n a) (two : Which h home r stored n' a') : n = n' ∧ a = a' := by
  unfold Which at one two
  split at one
  · next ext =>
    rw [ite_eq_left ext] at two
    obtain ⟨y,hy,_,hn,rfl⟩ := one
    obtain ⟨y',hy',_,hn',rfl⟩ := two
    rw [hy] at hy'; cases hy'
    rw [hn] at hn'; cases hn'
    exact ⟨rfl,rfl⟩
  · next ext => rw [ite_eq_right ext] at two; exact ⟨by omega,by omega⟩

/-- **Pointers lead to the same place.** Bald leads field `i` to `t` exactly if the claim finds it there. -/
theorem goes_iff {l : Resolved} {pcs : Pieces} {at_ : Nat → Option Nat} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {x : Parts} {went : Nat → Nat → Prop} {wanted : Nat → Prop}
    (o : Object l pcs file f h allowed x) (sits : Sits pcs at_ file x went wanted) {k0 n0 : Nat} {p : Section} (hp : f.sections[k0]? = some p) (used : ¬debug p) (plain : isFrames p = false)
    (one : x.pieces[k0]? = some [(0,p.size,n0)]) {rs : List Reloc.Record} (records : x.held.records[n0]? = some rs) (pointers : Pointers rs)
    (bare : ∀ r ∈ rs, r.external = true → field p.data r.offset 8 = .ok 0)
    {i k v m off c : Nat} (points : p.Points f i k v) (found : pcs.locate l file k v = some (m,off)) (there : at_ m = some c) (want : wanted m) (solid : (pcs.all[m]!).size ≠ 0)
    (inner : ∀ s, f.sections[k]? = some s → v < s.address+s.size ∧ zeroFilled s.flags = false) (t : Nat) :
    Goes x.held x.home went n0 i t ↔ t = c+off := by
  obtain ⟨s0,r,stored,n,q,ps,a,b,y,hs0,mr,at_i,read,which,hq,hps,mp,hall,file_,sect,some_,low,high,below,top,rfl⟩ := reach o hp used plain one records pointers bare points found solid inner
  constructor
  · rintro ⟨s',rs',r',stored',n',a',q',w,hs',hrs,mr',at_i',read',which',hq',hw,ht,_⟩
    rw [hs0] at hs'; cases hs'
    rw [records] at hrs; cases hrs
    rw [read] at read'; cases read'
    have : r' = r := by
      obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp mr
      obtain ⟨z,hz,rfl⟩ := List.mem_iff_getElem.mp mr'
      have pairs := List.pairwise_iff_getElem.mp pointers.once
      rcases Nat.lt_trichotomy u z with lt | rfl | lt
      · exact absurd (at_i.trans at_i'.symm) (pairs u z hu hz lt)
      · rfl
      · exact absurd (at_i'.trans at_i.symm) (pairs z u hz hu lt)
    subst this
    obtain ⟨rfl,rfl⟩ := which.same which'
    rw [hq] at hq'; cases hq'
    have := sits.put k n a b w m c q ps y hps mp hq hw hall file_ sect some_ low high there
    have := sits.room n w q hq hw
    omega
  · rintro rfl
    obtain ⟨w,hw⟩ := sits.goes k n a b m c q ps y want hps mp hq hall file_ sect some_ low high there
    have := sits.put k n a b w m c q ps y hps mp hq hw hall file_ sect some_ low high there
    have := sits.room n w q hq hw
    exact ⟨s0,rs,r,stored,n,v,q,w,hs0,records,mr,at_i,read,which,hq,hw,by omega,fun _ => ⟨by omega,by omega⟩⟩

#print axioms goes_iff

end MachoLink.Bald
