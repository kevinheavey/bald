import MachoLinkWalked
import MachoLinkBaldUnwind
import MachoLinkCompact

/-! What `-dead_strip` keeps for unwinding: the exception table and the personality function of each kept function with a compact record. See
clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink Read Meaning

/-- Record `r` of an object is about atom `n` of it: that of its symbol, or the one that it names. -/
def Parts.Leads (q : Parts) (r : Reloc.Record) (n : Nat) : Prop :=
  if r.external = true then ∃ y, q.held.rows[r.number]? = some y ∧ y.kind = 0xe ∧ q.home[r.number]? = some n else r.number = n+1

/-- Atom `n` of an object holds its compact records, `rs`. -/
structure Parts.Compact (q : Parts) (n : Nat) (s : Section) (rs : List Reloc.Record) : Prop where
  there : q.held.sections[n]? = some s
  «name» : s.name = "__compact_unwind"
  records : q.held.records[n]? = some rs
  /-- A field has one record. -/
  once : rs.Pairwise fun r r' => r.offset ≠ r'.offset

/-- **The edges that Bald makes for compact records**, by object: an atom with a function leads to the exception table of its record, and to a personality
function that others can't see. -/
def Edged (parts : Nat → Option Parts) (edge : Nat → Nat → Nat → Prop) : Prop := ∀ o q n s rs, parts o = some q → q.Compact n s rs → ∀ j, (j+1)*32 ≤ s.size →
  ∀ f ∈ rs, f.offset = 32*j → ∀ m, q.Leads f m → ∀ r ∈ rs, (r.offset = 32*j+24 ∨ r.offset = 32*j+16 ∧ (r.external = true → ∀ y, q.held.rows[r.number]? = some y → y.external = false)) →
    ∀ t, q.Leads r t → edge o m t

/-- **How the walk treats compact records.** Personality functions that others can see have names, and the section with the records is a root, so the names are always
used. -/
structure Walked.Unwinds (w : Walked) (edge : Nat → Nat → Nat → Prop) : Prop where
  edges : Edged w.parts edge
  follows : ∀ o n m, w.live o n → edge o n m → w.live o m
  roots : ∀ o q n s rs, w.parts o = some q → q.Compact n s rs → w.live o n
  names : ∀ o q n s rs, w.parts o = some q → q.Compact n s rs → w.live o n → ∀ r ∈ rs, r.offset%32 ≠ 0 → r.external = true → ∀ y, q.held.rows[r.number]? = some y →
    y.external = true → w.uses y.name

/-- Bald has the records of section `p` of a file in one piece, `n`. -/
structure UnwindTable (q : Parts) (g : ObjectFile) (p : Section) (n : Nat) (s : Section) (rs : List Reloc.Record) : Prop extends q.Compact n s rs where
  size : s.size = p.size
  told : Pairs (Told q g p) rs p.fixups.toList
  plain : ∀ r ∈ rs, carries q.held.arch r = false
  /-- A pointer to a symbol has no number of its own. -/
  bare : ∀ r ∈ rs, r.external = true → field p.data r.offset 8 = .ok 0

/-- That follows from cutting an object as the file says. -/
theorem table_of {h : Held} {allowed : Nat → Nat → Prop} {q : Parts} (cut : CutFrom h allowed q) {g : ObjectFile} (means : h.Means g) (well : g.WellFormed) {k n : Nat} {p : Section}
    (hp : g.sections[k]? = some p) (unwind : isUnwind p = true) (one : q.pieces[k]? = some [(0,p.size,n)]) {rs : List Reloc.Record} (records : q.held.records[n]? = some rs)
    (pointers : Pointers rs) (bare : ∀ r ∈ rs, r.external = true → field p.data r.offset 8 = .ok 0) (wide : ∀ y ∈ p.fixups, 0 < y.kind.width) : ∃ s, UnwindTable q g p n s rs := by
  unfold isUnwind at unwind
  simp only [Bool.and_eq_true,beq_iff_eq] at unwind
  have lt : k < h.sections.length := by rw [← means.count]; exact (Array.getElem?_eq_some_iff.mp hp).1
  have hs := List.getElem?_eq_getElem lt
  have same := means.sections k _ p hs hp
  obtain ⟨s,there,piece⟩ := cut.parts k _ _ hs one _ List.mem_cons_self
  refine ⟨s,⟨there,?_,records,pointers.once⟩,?_,?_,fun r mem => ?_,bare⟩
  · rw [piece.name,← same.name]; exact unwind.2
  · rw [piece.size]; rfl
  · exact pointers_told cut means well hp (by unfold debug; rw [unwind.1]; decide) one records pointers.plain wide
  · unfold carries
    rw [(pointers.plain r mem).1]
    simp [Reloc.ADDEND]

/-- Every section with compact records is in an object that Bald has. -/
def Walked.Tables (w : Walked) (l : Link) (x : Selected) : Prop := ∀ file g, l.job.resolved.files[file]? = some g → ∀ p ∈ g.sections, isUnwind p = true →
  ∃ o q n s rs, x.object file = some o ∧ w.parts o = some q ∧ UnwindTable q g p n s rs

/-- The fixup at a place, and its record. -/
theorem UnwindTable.record {q : Parts} {g : ObjectFile} {p : Section} {n : Nat} {s : Section} {rs : List Reloc.Record} (table : UnwindTable q g p n s rs) {i : Nat} {y : Fixup}
    (h : p.at i = some y) : ∃ r ∈ rs, r.offset = i ∧ Told q g p r y := by
  unfold Section.at at h
  have mem := Array.mem_of_find?_eq_some h
  have is := Array.find?_some h
  obtain ⟨r,mr,told⟩ := partner table.told y (by simpa using mem)
  exact ⟨r,mr,told.offset.trans (by simpa using is),told⟩

variable {l : Link} {x : Selected} {w : Walked}

/-- The record of a symbol. -/
theorem symbol_row {q : Parts} {g : ObjectFile} {p : Section} {r : Reloc.Record} {y : Fixup} (told : Told q g p r y) {i : Nat} (is : y.target = .symbol i) :
    r.external = true ∧ q.held.number r.number = some i := by
  obtain ⟨t,to,same⟩ := told.target
  rw [is] at same
  cases t with
  | section_ => exact same.elim
  | symbol i' =>
  cases same
  rcases target_cases to with ⟨symbolic,_,hrow,e⟩ | ⟨_,_,_,e⟩
  · cases e
    exact ⟨symbolic,by unfold Held.number; rw [← List.getElem?_toArray,hrow]; rfl⟩
  · cases e

/-- The piece around an offset inside the section isn't empty. -/
theorem holds_inside {size off n : Nat} {ps : List Piece} (follow : Follow size 0 ps) (around : Around ps off n) (lt : off < size) : Holds ps off n := by
  obtain ⟨a,b,mem,le,inside⟩ := around
  refine ⟨a,b,mem,le,inside,.inl ?_⟩
  rcases inside with h | last
  · exact Nat.lt_of_le_of_lt le h
  · have := last_end follow last
    dsimp only at this ⊢; omega

/-- **What a pointer in a compact record leads to**: its record names the atom of Bald that has the piece. -/
theorem pointer_has (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) (reads : w.Reads l x) {file o : Nat} {g : ObjectFile} {q : Parts}
    (there : l.job.resolved.files[file]? = some g) (object : x.object file = some o) (parts : w.parts o = some q) (low : ∀ s ∈ g.sections, s.address+s.size < 2^63)
    {p s : Section} {n : Nat} {rs : List Reloc.Record} (table : UnwindTable q g p n s rs) {i k v t off : Nat} (points : p.Points g i k v)
    (found : l.pieces.locate l.job.resolved file k v = some (t,off)) (inner : ∀ s, g.sections[k]? = some s → v < s.address+s.size) :
    ∃ r ∈ rs, r.offset = i ∧ ∃ m, q.Leads r m ∧ ∃ p', l.pieces.all[t]? = some p' ∧ w.Has x p' o m := by
  obtain ⟨y,stored,hy,-,-,holds,to⟩ := points
  obtain ⟨r,mr,at_i,told⟩ := table.record hy
  obtain ⟨q',parts',read⟩ := reads.files file o g object there
  cases parts.symm.trans parts'
  refine ⟨r,mr,at_i,?_⟩
  obtain ⟨g',s',_,_,_,_,hg',hs',_,_,_,_,_,above,_,loaded,info⟩ := located_atom lists found
  cases there.symm.trans hg'
  have small := low s' (Array.mem_of_getElem? hs')
  have inside_ := inner s' hs'
  -- It is enough to know Bald's piece around the address.
  have known : ∀ {ps : List Piece} {m : Nat}, q.pieces[k]? = some ps → Around ps (v-s'.address) m → ∃ p', l.pieces.all[t]? = some p' ∧ w.Has x p' o m := by
    intro ps m hps around
    refine located_has lists reads found object fun g2 q2 s2 ps2 hg2 hq2 hs2 hps2 => ?_
    cases there.symm.trans hg2
    cases parts.symm.trans hq2
    cases hs'.symm.trans hs2
    cases hps.symm.trans hps2
    obtain ⟨_,hps3,_,follow⟩ := read.follow k s' hs' loaded (by rw [← Bool.not_eq_true]; exact fun h => reads.own file o object (info h))
    cases hps.symm.trans hps3
    exact holds_inside follow around (by omega)
  have addend := told.addend
  rcases to with ⟨is,rfl⟩ | ⟨i',is,inside,rfl⟩
  · -- The record names a section.
    obtain ⟨u,to,same⟩ := told.target
    rw [is] at same
    cases u with
    | symbol => exact same.elim
    | section_ m =>
    obtain ⟨ps,hps,either⟩ := same
    have : r.external = false ∧ r.number = m+1 := by
      rcases target_cases to with ⟨_,_,_,e⟩ | ⟨a,b,c,e⟩
      · cases e
      · cases e; exact ⟨a,by omega⟩
    obtain ⟨plain,number⟩ := this
    refine ⟨m,by unfold Parts.Leads; rw [ite_eq_right (by simp [plain])]; exact number,known hps ?_⟩
    rcases either with ⟨a,b,rfl⟩ | around
    · obtain ⟨_,hps3,_,follow⟩ := read.follow k s' hs' loaded (by rw [← Bool.not_eq_true]; exact fun h => reads.own file o object (info h))
      cases hps.symm.trans hps3
      exact ⟨a,b,List.mem_singleton_self _,by rw [follow.1]; exact Nat.zero_le _,.inr rfl⟩
    · rw [addend] at above inside_ ⊢
      simp only [Int.add_zero,Int.toNat_natCast] at above inside_ ⊢
      have at_y : y.offset = i := told.offset.symm.trans at_i
      have := around (stored : Int) s' ⟨k,stored,rfl,by rw [at_y]; exact holds,by omega,rfl⟩ hs' (by omega) (by omega)
      rwa [show ((stored : Int)-s'.address).toNat = stored-s'.address by omega] at this
  · -- It names a symbol.
    obtain ⟨symbolic,number⟩ := symbol_row told is
    obtain ⟨z,y1,hz,hy1,-,-,-,-,home⟩ := read.rows _ _ number
    have : g.symbols[i']! = y1 := by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hy1]; rfl
    rw [this] at inside known inside_ above
    obtain ⟨kind,s2,ps2,m,hs2,hps2,hm,around⟩ := home k inside
    cases hs'.symm.trans hs2
    have zero : stored = 0 := by
      have := table.bare r mr symbolic
      rw [at_i,holds] at this; cases this; rfl
    refine ⟨m,by unfold Parts.Leads; rw [ite_eq_left symbolic]; exact ⟨z,hz,kind,hm⟩,known hps2 ?_⟩
    rw [zero,addend]
    simpa using around

/-- If Bald keeps a piece, then the atom that has it is live. -/
theorem kept_live (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) (reads : w.Reads l x) {t o m : Nat} {p : MachoLink.Piece}
    (at_ : l.pieces.all[t]? = some p) (has : w.Has x p o m) (kept : w.Keeps l x t) : w.live o m := by
  unfold Walked.Keeps at kept
  have e : l.pieces.all[t]! = p := by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,at_]; rfl
  rw [e] at kept
  obtain ⟨f',_,_,_,_,own,object',_⟩ := id has
  rw [own] at kept
  dsimp only at kept
  rw [object'] at kept
  obtain ⟨n',has',live⟩ := kept
  obtain ⟨_,rfl⟩ := has_one lists reads at_ has has'
  exact live

/-- **The personality function that a record names stays**: by its name, or as an atom of the object if others can't see it. -/
theorem person_kept (closed : w.Closed) (agrees : w.Agrees l x) (reads : w.Reads l x) (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces)
    {file o i n : Nat} {g : ObjectFile} {q : Parts} {r : Reloc.Record} {rs : List Reloc.Record}
    (there : l.job.resolved.files[file]? = some g) (object : x.object file = some o) (parts : w.parts o = some q) (symbolic : r.external = true) (number : q.held.number r.number = some i)
    (records : q.held.records[n]? = some rs) (mr : r ∈ rs) (plain : carries q.held.arch r = false)
    (uses : ∀ y, q.held.rows[r.number]? = some y → y.external = true → w.uses y.name)
    (live : ∀ m, q.Leads r m → (∀ y, q.held.rows[r.number]? = some y → y.external = false) → w.live o m)
    {z : Nat × Nat} (hz : l.pieces.of l.job.resolved (l.job.resolved.home (l.job.resolved.referent file i)) = some z) : ∀ j, Through l x z.1 j → w.Keeps l x j := by
  obtain ⟨q',parts',read⟩ := reads.files file o g object there
  cases parts.symm.trans parts'
  obtain ⟨row,y1,hrow,hy1,«name»,visible,alias_,common_,home⟩ := read.rows _ _ number
  have ref : l.job.resolved.referent file i = if y1.external then l.job.resolved.named y1.name else .own file i := by
    unfold Resolved.referent
    rw [there,Option.bind_some,hy1]
    cases loc : y1.location with
    | alias t => simp only [loc]; rw [alias_ t loc,ite_eq_left rfl]; exact reads.aliases file o g i y1 t object there hy1 loc
    | _ => simp [loc]
  rw [ref] at hz
  cases ext : y1.external with
  | true =>
    rw [ext,ite_eq_left rfl] at hz
    have uses := uses row hrow (visible.trans ext)
    rw [«name»] at uses
    exact closed.name agrees reads lists uses (by rw [hz]; rfl)
  | false =>
    rw [ext,ite_eq_right (by simp)] at hz
    have at_home : l.job.resolved.home (.own file i) = Resolved.symbolHome file y1 := by unfold Resolved.home; dsimp only; rw [there,Option.bind_some,hy1]
    rw [at_home] at hz
    cases loc : y1.location with
    | alias t => rw [alias_ t loc] at ext; cases ext
    | common size align => rw [common_ size align loc] at ext; cases ext
    | undefined => simp only [Resolved.symbolHome,loc] at hz; cases hz
    | absolute => simp only [Resolved.symbolHome,loc] at hz; cases hz
    | inside k' =>
      obtain ⟨kind,s2,ps2,m,hs2,hps2,hm,around⟩ := home k' loc
      simp only [Resolved.symbolHome,loc] at hz
      have alone : ¬(row.external = true ∧ row.weak = true) := by rw [visible,ext]; simp
      obtain ⟨a,b,mem_,le,inside⟩ := id around
      have refers : Refers q (fun _ _ => False) n (.inl m) := .own records mr plain symbolic hrow kind alone hm (read.known k' ps2 hps2 _ mem_)
      obtain ⟨p',all',has'⟩ := located_has lists reads (show l.pieces.locate l.job.resolved file k' y1.value = some (z.1,z.2) from hz) object fun g2 q2 s3 ps3 hg2 hq2 hs3 hps3 => by
        cases there.symm.trans hg2
        cases parts.symm.trans hq2
        cases hs2.symm.trans hs3
        cases hps2.symm.trans hps3
        exact ⟨a,b,mem_,le,inside,read.firm n m refers k' ps2 hps2 a b mem_⟩
      exact kept_here all' has' (live m (by unfold Parts.Leads; rw [ite_eq_left symbolic]; exact ⟨row,hrow,kind,hm⟩)
        fun y hy => by rw [hrow] at hy; cases hy; exact visible.trans ext)

/-- **The exception table and the personality function of a function with a compact record stay if the function does.** -/
theorem Walked.Closed.compact (closed : w.Closed) (agrees : w.Agrees l x) (reads : w.Reads l x) (made : Pieces.make l.job.resolved = .ok l.pieces) {edge} (unwinds : w.Unwinds edge)
    (tables : w.Tables l x) (low : ∀ g ∈ l.job.resolved.files, ∀ s ∈ g.sections, s.address+s.size < 2^63)
    (tidy : ∀ file g, l.job.resolved.files[file]? = some g → ∀ p ∈ g.sections, isUnwind p = true → Pieces.Tidy l.pieces l.job.resolved file g p)
    {f : Function} (mem : f ∈ l.pieces.functions) (bare : f.frame = none) (kept : w.Keeps l x f.piece) : ∀ t ∈ l.handlers f, ∀ j, Through l x t j → w.Keeps l x j := by
  have lists := Pieces.make_lists made
  obtain ⟨file,g,k,p,j,there,hp,unwind,lt,says⟩ := Pieces.function_record made tidy mem bare
  have mp := Array.mem_of_getElem? hp
  obtain ⟨o,q,n,s,rs,object,parts,table⟩ := tables file g there p mp unwind
  have low := low g (Array.mem_of_getElem? there)
  have tidy := tidy file g there p mp unwind
  have inner : ∀ {i k v}, p.Points g i k v → ∀ s, g.sections[k]? = some s → v < s.address+s.size := fun points s hs => by
    obtain ⟨_,_,s',_,_,hs',h,_⟩ := tidy.inside _ _ _ points
    cases hs.symm.trans hs'; exact h
  -- The function itself.
  obtain ⟨k0,v0,points0,found0⟩ := says.function
  obtain ⟨r0,m0,at0,a0,leads0,p0,all0,has0⟩ := pointer_has lists reads there object parts low table points0 (t := f.piece) (off := f.offset) found0 (inner points0)
  have live0 : w.live o a0 := kept_live lists reads all0 has0 kept
  have fits : (j+1)*32 ≤ s.size := by
    rw [table.size]
    exact (Nat.le_div_iff_mul_le (by decide)).mp lt
  have edge := fun r mr place t leads => unwinds.follows o a0 t live0 (unwinds.edges o q n s rs parts table.toCompact j fits r0 m0 at0 a0 leads0 r mr place t leads)
  intro t ht
  unfold Link.handlers at ht
  rcases List.mem_append.mp ht with ht | ht
  · -- The exception table.
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ht)
    have has := says.table
    split at has
    · rw [has] at hz; cases hz
    · obtain ⟨k,v,z',points,found,is⟩ := has
      rw [is] at hz; cases hz
      obtain ⟨r,mr,at_,m,leads,p',all',has'⟩ := pointer_has lists reads there object parts low table points found (inner points)
      exact kept_here all' has' (edge r mr (.inl at_) m leads)
  · -- The personality function.
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ht)
    obtain ⟨e,he,hz⟩ := Option.bind_eq_some_iff.mp hz
    have has := says.person
    split at has
    · rw [has] at he; cases he
    next y hy =>
    obtain ⟨_,_,i,is,person⟩ := has
    rw [person] at he; cases he
    obtain ⟨r,mr,at_,told⟩ := table.record hy
    obtain ⟨symbolic,number⟩ := symbol_row told is
    exact person_kept closed agrees reads lists there object parts symbolic number table.records mr (table.plain r mr)
      (fun row hrow others => unwinds.names o q n s rs parts table.toCompact (unwinds.roots o q n s rs parts table.toCompact) r mr (by omega) symbolic row hrow others)
      (fun m leads own => edge r mr (.inr ⟨at_,fun _ => own⟩) m leads) hz

#print axioms Walked.Closed.compact
end MachoLink.Bald
