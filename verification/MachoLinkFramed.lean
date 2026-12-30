import MachoLinkHandlers

/-! What `-dead_strip` keeps for functions with a record in `__eh_frame`: their exception table and their personality function. See
clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink Read Meaning

/-- **How the walk treats frames.** `framed o n r` says that atom `n` of an object goes by record `r` of its frames as well. -/
structure Walked.Follows (w : Walked) (framed : Nat → Nat → Reloc.Record → Prop) : Prop where
  own : ∀ o q n r m, w.parts o = some q → w.live o n → framed o n r → q.Leads r m → (r.external = true → ∀ y, q.held.rows[r.number]? = some y → y.external = false) → w.live o m
  names : ∀ o q n r y, w.parts o = some q → w.live o n → framed o n r → r.external = true → q.held.rows[r.number]? = some y → y.external = true → w.uses y.name

/-- Atom `m` holds the place of symbol `i`. -/
def Parts.Has (q : Parts) (g : ObjectFile) (i m : Nat) : Prop := ∃ y k s ps, g.symbols[i]? = some y ∧ y.location = .inside k ∧ g.sections[k]? = some s ∧ q.pieces[k]? = some ps ∧
  Holds ps (y.value-s.address) m

/-- **What Bald has of a record in `__eh_frame`**: its function goes by the relocations of the record and of its CIE. -/
def Framed (q : Parts) (g : ObjectFile) (framed : Nat → Reloc.Record → Prop) (z : FrameRecord) : Prop := ∃ m, q.Has g z.function m ∧
  (∀ i, z.personality = some i → ∃ (n : Nat) (rs : List Reloc.Record), q.held.records[n]? = some rs ∧ ∃ r ∈ rs, framed m r ∧ r.external = true ∧ q.held.number r.number = some i ∧ carries q.held.arch r = false) ∧
  ∀ i, z.lsda = some i → ∃ r t, framed m r ∧ q.Leads r t ∧ (r.external = true → ∀ y, q.held.rows[r.number]? = some y → y.external = false) ∧ q.Has g i t

variable {l : Link} {x : Selected} {w : Walked}

/-- What the place of a symbol leads to. -/
theorem placed_has (lists : Pieces.Lists l.job.resolved l.job.resolved.files.size l.pieces) (reads : w.Reads l x) {file o i m : Nat} {g : ObjectFile} {q : Parts}
    (there : l.job.resolved.files[file]? = some g) (object : x.object file = some o) (parts : w.parts o = some q) (has : q.Has g i m) {t off : Nat}
    (found : l.pieces.of l.job.resolved (Resolved.symbolHome file g.symbols[i]!) = some (t,off)) : ∃ p, l.pieces.all[t]? = some p ∧ w.Has x p o m := by
  obtain ⟨y,k,s,ps,hy,inside,hs,hps,holds⟩ := has
  have : g.symbols[i]! = y := by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hy]; rfl
  rw [this] at found
  simp only [Resolved.symbolHome,inside] at found
  refine located_has lists reads (show l.pieces.locate l.job.resolved file k y.value = some (t,off) from found) object fun g2 q2 s2 ps2 hg2 hq2 hs2 hps2 => ?_
  cases there.symm.trans hg2
  cases parts.symm.trans hq2
  cases hs.symm.trans hs2
  cases hps.symm.trans hps2
  exact holds

/-- A compact record is no record of `__eh_frame`. -/
theorem compact_bare {pcs : Pieces} {r : Resolved} {file : Nat} {g : ObjectFile} {a : Atom} {data : ByteArray} {f : Function} (run : Pieces.readFunction pcs r file g a data = .ok (some f)) :
    f.frame = none := by
  unfold Pieces.readFunction at run
  simp only at run
  repeat' (first | (obtain ⟨_,_,run⟩ := bind_ok.mp run) | split at run)
  all_goals first | (cases run; rfl) | cases run

/-- **The exception table and the personality function of a function with a record in `__eh_frame` stay if the function does.** -/
theorem Walked.Closed.framed (closed : w.Closed) (agrees : w.Agrees l x) (reads : w.Reads l x) (made : Pieces.make l.job.resolved = .ok l.pieces)
    {framed : Nat → Nat → Reloc.Record → Prop} (follows : w.Follows framed)
    (told : ∀ file g, l.job.resolved.files[file]? = some g → ∀ z ∈ g.frames, ∃ o q, x.object file = some o ∧ w.parts o = some q ∧ Framed q g (framed o) z)
    {f : Function} (mem : f ∈ l.pieces.functions) (some_ : f.frame ≠ none) (kept : w.Keeps l x f.piece) : ∀ t ∈ l.handlers f, ∀ j, Through l x t j → w.Keeps l x j := by
  have lists := Pieces.make_lists made
  obtain ⟨parts_,len,has,adds⟩ := Pieces.made made
  obtain ⟨fs,mfs,mf⟩ := (has f).mp mem
  obtain ⟨file,lt,rfl⟩ := List.mem_iff_getElem.mp mfs
  obtain ⟨compact,frames,join,hcompact,_,hframes⟩ := (adds file _ (List.getElem?_eq_getElem lt)).all
  have lt' : file < l.job.resolved.files.size := by omega
  have there : l.job.resolved.files[file]? = some l.job.resolved.files[file]! := by rw [getElem!_pos l.job.resolved.files file lt']; exact Array.getElem?_eq_getElem lt'
  generalize l.job.resolved.files[file]! = g at *
  have mf : f ∈ frames := by
    rcases ((Pieces.combined join).2 f).mp mf with ⟨mc,_⟩ | ⟨mf,_⟩
    · exfalso
      obtain ⟨_,_,_,a,_,_,ran⟩ := (hcompact f).mp mc
      exact some_ (compact_bare ran)
    · exact mf
  obtain ⟨z,mz,ran⟩ : ∃ z ∈ g.frames, Pieces.readFrame l.pieces l.job.resolved file g z = .ok f := by
    have list : g.frames.toList.mapM (Pieces.readFrame l.pieces l.job.resolved file g) = .ok frames.toList := by
      rw [← Array.toList_mapM,hframes]; rfl
    obtain ⟨z,mz,h⟩ := Pieces.from_mapM list f (by simpa using mf)
    exact ⟨z,by simpa using mz,h⟩
  obtain ⟨o,q,object,parts,m,at_,person,table⟩ := told file g there z mz
  -- What the record says.
  obtain ⟨place,personality,lsda⟩ : l.pieces.of l.job.resolved (Resolved.symbolHome file g.symbols[z.function]!) = some (f.piece,f.offset) ∧
      f.personality = z.personality.map (l.job.resolved.referent file) ∧
      ∀ p, f.lsda = some p → ∃ i, z.lsda = some i ∧ l.pieces.of l.job.resolved (Resolved.symbolHome file g.symbols[i]!) = some p := by
    unfold Pieces.readFrame at ran
    simp only at ran
    split at ran
    case h_2 => cases ran
    next piece offset found =>
    split at ran
    case h_2 => cases ran
    split at ran
    · obtain ⟨_,none_,ran⟩ := bind_ok.mp ran
      cases none_; cases ran
      exact ⟨found,rfl,fun _ h => nomatch h⟩
    · next i hi =>
      split at ran
      · next p hp =>
        obtain ⟨_,some_,ran⟩ := bind_ok.mp ran
        cases some_; cases ran
        exact ⟨found,rfl,fun _ h => by cases h; exact ⟨i,hi,hp⟩⟩
      · cases ran
  obtain ⟨p0,all0,has0⟩ := placed_has lists reads there object parts at_ place
  have live := kept_live lists reads all0 has0 kept
  intro t ht
  unfold Link.handlers at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ht)
    obtain ⟨i,hi,found⟩ := lsda p hp
    obtain ⟨r,t,goes,leads,own,at_⟩ := table i hi
    obtain ⟨p',all',has'⟩ := placed_has lists reads there object parts at_ (t := p.1) (off := p.2) found
    exact kept_here all' has' (follows.own o q m r t parts live goes leads own)
  · obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ht)
    obtain ⟨e,he,hp⟩ := Option.bind_eq_some_iff.mp hp
    rw [personality] at he
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨n,rs,records,r,mr,goes,symbolic,number,plain⟩ := person i hi
    exact person_kept closed agrees reads lists there object parts symbolic number records mr plain (fun y hy others => follows.names o q m r y parts live goes symbolic hy others)
      (fun t leads own => follows.own o q m r t parts live goes leads fun _ => own) hp

/-- **Whatever a kept function needs to unwind stays** (`Starts.handlers`). -/
theorem Walked.Closed.handlers (closed : w.Closed) (agrees : w.Agrees l x) (reads : w.Reads l x) (made : Pieces.make l.job.resolved = .ok l.pieces) {edge} (unwinds : w.Unwinds edge)
    (tables : w.Tables l x) (low : ∀ g ∈ l.job.resolved.files, ∀ s ∈ g.sections, s.address+s.size < 2^63)
    (tidy : ∀ file g, l.job.resolved.files[file]? = some g → ∀ p ∈ g.sections, isUnwind p = true → Pieces.Tidy l.pieces l.job.resolved file g p)
    {framed : Nat → Nat → Reloc.Record → Prop} (follows : w.Follows framed)
    (told : ∀ file g, l.job.resolved.files[file]? = some g → ∀ z ∈ g.frames, ∃ o q, x.object file = some o ∧ w.parts o = some q ∧ Framed q g (framed o) z) :
    ∀ f ∈ l.pieces.functions, f.length ≠ 0 → w.Keeps l x f.piece → ∀ t ∈ l.handlers f, ∀ j, Through l x t j → w.Keeps l x j := by
  intro f mem _ kept
  by_cases bare : f.frame = none
  · exact closed.compact agrees reads made unwinds tables low tidy mem bare kept
  · exact closed.framed agrees reads made follows told mem bare kept

#print axioms Walked.Closed.handlers
end MachoLink.Bald
