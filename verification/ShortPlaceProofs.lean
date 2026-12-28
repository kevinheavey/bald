import ShortLayoutProofs

/-! Each section of the inputs is where the detailed description has it: in one piece, by its constants or by its unwind records. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {common : Nat × Nat → Option Name} {changed : Nat → Nat → Nat → Option Nat}

theorem data_plain {i : Nat} (code : c.program.atoms[i]!.data.code = false) : c.data i = c.program.atoms[i]!.data := by
  unfold Case.data
  simp [code]

/-- The detailed description has the sections that have to be there. -/
theorem complete_atom (src : Sources x c common) (ok : c.complete = true) {q : Nat × Nat} (h1 : q.1 < x.size) (h2 : q.2 < x[q.1]!.sections.size)
    (h3 : (x.at_ q).loaded = true) (h4 : dropped x q.1 q.2 = false) (own : (x.at_ q).replaced = false)
    (why : (x.at_ q).size ≠ 0 ∧ c.tabled (origin_ c q) = true ∨ SystemLink.Frames.named (origin_ c q) = true) : ∃ i < c.program.atoms.size, from_ c i = q := by
  have same := src.at_ h1 h2
  have h2' : q.2 < c.link.source.files[q.1]!.sections.size := by rw [(src.objects q.1 h1).sections.1]; exact h2
  unfold Case.complete at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  have mine := List.all_eq_true.mp (List.all_eq_true.mp ok.2 q.1 (List.mem_range.mpr (Nat.lt_of_lt_of_le h1 src.small))) q.2 (List.mem_range.mpr h2')
  have away : ∀ n ∈ [".note.gnu.property",".note.gnu.build-id",".sframe"], (origin_ c q).name ≠ n := by
    intro n mem e
    have : (x.at_ q).replaced = true := by
      unfold Section.replaced
      rw [List.any_eq_true]
      exact ⟨n,mem,by rw [← same.name,e]; exact beq_iff_eq.mpr rfl⟩
    rw [this] at own; cases own
  have candidate : SystemLink.Live.candidate c.link.source q.1 q.2 = true := by
    unfold SystemLink.Live.candidate SystemLink.Live.consumed
    dsimp only
    have alloc : c.link.source.files[q.1]!.sections[q.2]!.alloc = true := same.loaded.trans h3
    have one : (c.link.source.files[q.1]!.sections[q.2]!.name == SystemLink.propertyName) = false := beq_eq_false_iff_ne.mpr (away _ (by simp [SystemLink.propertyName]))
    have two : (c.link.source.files[q.1]!.sections[q.2]!.name == ".note.gnu.build-id") = false := beq_eq_false_iff_ne.mpr (away _ (by simp))
    have three : SystemLink.Traces.named c.link.source.files[q.1]!.sections[q.2]! = false := by
      unfold SystemLink.Traces.named
      rw [beq_eq_false_iff_ne.mpr (away _ (by simp)),Bool.false_and]
    rw [alloc,one,two,three,src.lost q.1 h1,h4]
    simp
  have names : [".note.gnu.property",".note.gnu.build-id",".sframe"].contains (origin_ c q).name = false := by
    rw [Bool.eq_false_iff]
    intro yes
    exact away _ (List.contains_iff_mem.mp yes) rfl
  change (!SystemLink.Live.candidate c.link.source q.1 q.2 || (origin_ c q).size == 0 && !SystemLink.Frames.named (origin_ c q) || _ || _ ||
    _ && !c.tabled (origin_ c q) && !SystemLink.Frames.named (origin_ c q)) = true at mine
  refine sections_atom ?_
  cases no : c.program.sections.contains q with
  | true => rfl
  | false =>
  exfalso
  rw [candidate,show [".note.gnu.property",".note.gnu.build-id",".sframe"].contains c.link.source.files[q.1]!.sections[q.2]!.name = false from names,
    show c.program.sections.contains (q.1,q.2) = false from no] at mine
  rcases why with ⟨some_,tabled⟩ | named
  · rw [tabled,show ((origin_ c q).size == 0) = false by rw [same.size]; simpa using some_] at mine
    simp at mine
  · rw [named] at mine
    simp at mine

theorem recordWith_of {o : Object} {s i : Nat} {d : SystemLink.Contribution} {rs : Array SystemLink.Frames.Record} (read : recordsOf c i = some rs) (same : Alike o s d rs)
    {r : SystemLink.Frames.Record} (mr : r ∈ rs) {j : Nat} (lt : j < r.size) : recordWith c i (r.start+j) = some r := by
  unfold recordWith
  rw [read,Option.bind_some]
  cases e : rs.toList.find? fun r' => decide (r'.start ≤ r.start+j) && decide (r.start+j < r'.start+r'.size) with
  | none =>
    have := List.find?_eq_none.mp e r (Array.mem_toList_iff.mpr mr)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at this
    exact (this ⟨Nat.le_add_right _ _,Nat.add_lt_add_left lt _⟩).elim
  | some r' =>
    have here := List.find?_some e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at here
    rcases same.apart r mr r' (Array.mem_toList_iff.mp (List.mem_of_find?_eq_some e)) with e | e | e
    · rw [e]
    · exact (Nat.not_lt_of_ge (Nat.le_trans e here.1) (Nat.add_lt_add_left lt _)).elim
    · exact (Nat.not_lt_of_ge (Nat.le_trans e (Nat.le_add_right _ _)) here.2).elim

theorem recordWith_none {i j : Nat} {rs : Array SystemLink.Frames.Record} (read : recordsOf c i = some rs) (behind : ∀ r ∈ rs, r.start+r.size ≤ j) :
    recordWith c i j = none := by
  unfold recordWith
  rw [read,Option.bind_some,List.find?_eq_none]
  intro r mr
  have := behind r (Array.mem_toList_iff.mp mr)
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact fun h => Nat.not_lt_of_ge this h.2

theorem named_frames (src : Sources x c common) {q : Nat × Nat} (h1 : q.1 < x.size) (h2 : q.2 < x[q.1]!.sections.size) :
    (x.at_ q).frames = SystemLink.Frames.named (origin_ c q) := by
  unfold Section.frames SystemLink.Frames.named
  rw [← (src.at_ h1 h2).name,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  exact ⟨fun e => ascii_inj e,fun e => by rw [e]; rfl⟩

theorem named_contents {o : Object} {s : Nat} {d : SystemLink.Contribution} (k : Titled o s d) : SystemLink.Frames.named d = o.sections[s]!.frames := by
  unfold Section.frames SystemLink.Frames.named
  rw [k.name,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  exact ⟨fun e => by rw [e]; rfl,fun e => ascii_inj e⟩

theorem named_plain (tidy : c.tidy = true) {i : Nat} (li : i < c.program.atoms.size) (named : SystemLink.Frames.named c.program.atoms[i]!.data = true) :
    c.program.atoms[i]!.data.code = false := by
  have := Array.all_eq_true_iff_forall_mem.mp tidy c.program.atoms[i]! (by rw [getElem!_pos c.program.atoms i li]; exact Array.getElem_mem li)
  rw [named] at this
  simp only [Bool.not_true,Bool.false_or] at this
  split at this
  · cases this
  simp only [Bool.and_eq_true,beq_iff_eq] at this
  unfold SystemLink.Contribution.code
  rw [show c.program.atoms[i]!.data.flags &&& 4 = 0 by rw [show 4 = 0x415 &&& 4 by decide,← Nat.and_assoc,this.1.1.1.1,Nat.zero_and]]
  rfl

/-- A section with unwind records is there record by record. -/
theorem laid (src : Sources x c common) (once : Once c) (tidy : c.tidy = true) (ok : c.complete = true) (listed : c.listed = true) (marked : c.marked = true) {q : Nat × Nat}
    (h1 : q.1 < x.size) (h2 : q.2 < x[q.1]!.sections.size) (h3 : (x.at_ q).loaded = true) (h4 : dropped x q.1 q.2 = false)
    (frames : (x.at_ q).frames = true) (still : ∀ n, changed q.1 q.2 n = none) :
    ∃ i < c.program.atoms.size, from_ c i = q ∧ SystemLink.Frames.named c.program.atoms[i]!.data = true ∧ ∃ rs, recordsOf c i = some rs ∧
      (∀ r ∈ rs, c.described c.program.atoms[i]! r = true) ∧ Tidy x[q.1]!.sections[q.2]! c.program.atoms[i]!.data ∧ c.data i = c.program.atoms[i]!.data ∧
      Laid x (layoutOf x c common changed) c q i rs (placeOf c i) := by
  have own : (x.at_ q).replaced = false := by
    unfold Section.frames at frames
    unfold Section.replaced
    rw [beq_iff_eq.mp frames]
    decide
  obtain ⟨i,li,e⟩ := complete_atom src ok h1 h2 h3 h4 own (.inr (by rw [← named_frames src h1 h2]; exact frames))
  subst e
  have none_ := src.plain _ h1
  obtain ⟨_,_,kd,t,_,_⟩ := src.own i li none_
  have named : SystemLink.Frames.named c.program.atoms[i]!.data = true := (named_contents t).trans frames
  have plain : c.data i = c.program.atoms[i]!.data := data_plain (named_plain tidy li named)
  have k : Contents x[(from_ c i).1]! (from_ c i).2 c.program.atoms[i]!.data := plain ▸ kd
  obtain ⟨rs,read,ti,described⟩ := tidy_spec tidy li named k
  have like := alike k frames ti read
  have read' : recordsOf c i = some rs := by unfold recordsOf; rw [read]; rfl
  refine ⟨i,li,rfl,named,rs,read',described,ti,plain,?_⟩
  rw [← plain] at like
  have fine := good once read' like
  have merges : (x.at_ (from_ c i)).merges = false := ti.merges
  cases at_ : c.places.base[from_ c i]? with
  | some b =>
    obtain ⟨j,lj,same,mem⟩ := base_atom ok listed at_
    cases atom_once ok lj li same
    have empty := List.all_eq_true.mp (Bool.and_eq_true_iff.mp marked).2 _ mem
    dsimp only at empty
    rw [named] at empty
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at empty
    have size : (x.at_ (from_ c i)).size = 0 := k.size.symm.trans empty.1
    have gone : ∀ r ∈ rs, False := by
      intro r mr
      have := like.long r mr
      rw [plain,empty.1] at this
      have small := Nat.le_trans (Nat.le_add_left _ _) this.2
      exact Nat.not_le_of_gt (by decide : 0 < 8) (Nat.le_trans this.1 small)
    exact {
      file := rfl, alike := like, good := fine
      place := fun r mr => (gone r mr).elim, omits := fun r mr => (gone r mr).elim
      rest := fun j _ => ⟨by rw [(place_whole merges at_ (j+1)).1,(place_whole merges at_ j).1]; rfl,fun some_ => absurd size some_⟩
      bare := fun _ => by rw [plain]; exact Array.isEmpty_iff.mp empty.2
      changed := still }
  | none =>
    have there := numbered_of ok li
    have none_ : ∀ j, (∀ r ∈ rs, r.start+r.size ≤ j) → recordAt c i j = j ∧ recordOut c i j = true := by
      intro j behind
      unfold recordAt recordOut
      rw [recordWith_none read' behind]
      exact ⟨rfl,rfl⟩
    exact {
      file := rfl, alike := like, good := fine
      place := fun r mr j lt => by
        rw [(place_record merges at_ there _).1]
        unfold recordAt
        rw [recordWith_of read' like mr lt]
        dsimp only
        rw [Nat.add_sub_cancel_left]
      omits := fun r mr j lt => by
        rw [(place_record merges at_ there _).2]
        unfold recordOut
        rw [recordWith_of read' like mr lt]
        dsimp only
        rw [Nat.add_sub_cancel_left]
      rest := fun j behind => ⟨by
        rw [(place_record merges at_ there _).1,(place_record merges at_ there _).1,(none_ j behind).1,(none_ (j+1) fun r mr => Nat.le_succ_of_le (behind r mr)).1],
        fun _ => (place_record merges at_ there _).2.trans (none_ j behind).2⟩
      bare := by
        intro size
        rw [plain]
        have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp marked).1 i (List.mem_range.mpr li)
        dsimp only at this
        rw [named,k.size,show x[(from_ c i).1]!.sections[(from_ c i).2]!.size = 0 from size] at this
        simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true] at this
        exact Array.isEmpty_iff.mp (by simpa using this.1)
      changed := still }

/-- Where a section of the detailed description comes from: a section of the inputs, or COMMON storage. -/
def originOf (c : Case) (common : Nat × Nat → Option Name) (i : Nat) : (Nat × Nat) ⊕ Name := match common (from_ c i) with
  | some n => .inr n
  | none => .inl (from_ c i)

/-- If a linker can join a constant with written sections, some input has such a section for the short description, too. -/
theorem joins_of (src : Sources x c common) (stems : c.stems = true) {i : Nat} (li : i < c.program.atoms.size) (own : common (from_ c i) = none)
    (join : c.joined (c.data i) = true) : Joins x (x.at_ (from_ c i)) := by
  obtain ⟨h1,h2,k,_,loaded,_⟩ := src.own i li own
  have there : ∀ {f : Nat} (_ : f < x.size) {s : SystemLink.Contribution}, s ∈ c.link.source.files[f]!.sections → s.alloc = true → s.writes = true →
      Case.stem s.name = (x.at_ (from_ c i)).stem → Joins x (x.at_ (from_ c i)) := by
    intro f lf s ms alloc writes stem
    obtain ⟨n,ln,rfl⟩ := Array.getElem_of_mem ms
    have ln' : n < x[f]!.sections.size := by rw [← (src.objects f lf).sections.1]; exact ln
    have same : SameSection x[f]!.bytes n (x.at_ (f,n)) c.link.source.files[f]!.sections[n] := by
      have := src.at_ (q := (f,n)) lf ln'
      unfold origin_ at this
      dsimp only at this
      rw [getElem!_pos c.link.source.files[f]!.sections n ln] at this
      exact this
    have live : (x.at_ (f,n)).loaded = true := same.loaded.symm.trans alloc
    refine ⟨x[f]!,by rw [getElem!_pos x f lf]; exact Array.getElem_mem lf,x.at_ (f,n),
      by show x[f]!.sections[n]! ∈ _; rw [getElem!_pos x[f]!.sections n ln']; exact Array.getElem_mem ln',live,?_,?_⟩
    · unfold Section.writes; rw [← same.flags live]; exact writes
    · unfold Section.stem at stem ⊢
      rw [← same.name,← stem]
      rfl
  have mine := List.all_eq_true.mp stems i (List.mem_range.mpr li)
  simp only [Bool.or_eq_true] at mine
  rcases mine with (writes | none_) | some_
  · refine ⟨x[(from_ c i).1]!,by rw [getElem!_pos x _ h1]; exact Array.getElem_mem h1,x.at_ (from_ c i),
      by show x[(from_ c i).1]!.sections[(from_ c i).2]! ∈ _; rw [getElem!_pos x[(from_ c i).1]!.sections _ h2]; exact Array.getElem_mem h2,loaded,k.writes.symm.trans writes,rfl⟩
  · exfalso
    unfold Case.joined at join
    dsimp only at join
    rw [List.any_eq_true] at join
    obtain ⟨f,mf,join⟩ := join
    obtain ⟨s,ms,yes⟩ := Array.any_eq_true'.mp join
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    rw [Bool.not_eq_true',← Bool.not_eq_true,Std.HashSet.contains_ofList,List.contains_iff_mem] at none_
    refine none_ (List.mem_map.mpr ⟨s.name,List.mem_flatMap.mpr ⟨c.link.source.files[f]!,?_,List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr ms,?_⟩,rfl⟩⟩,yes.1.2⟩)
    · rw [getElem!_pos c.link.source.files f (List.mem_range.mp mf)]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
    · rw [yes.1.1.1,yes.1.1.2]; rfl
  · rw [Std.HashSet.contains_ofList,List.contains_iff_mem] at some_
    obtain ⟨n,mem,e⟩ := List.mem_map.mp some_
    obtain ⟨f,mf,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨mf,real⟩ := List.mem_filter.mp mf
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ms,flags⟩ := List.mem_filter.mp ms
    simp only [Bool.and_eq_true] at flags
    obtain ⟨g,lg,rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mf)
    have small : g < x.size := by
      apply Classical.byContradiction
      intro no
      have := src.others g lg (Nat.le_of_not_lt no)
      rw [getElem!_pos _ g lg] at this
      rw [this] at real
      cases real
    refine there small (s := s) (by rw [getElem!_pos _ g lg]; exact Array.mem_toList_iff.mp ms) flags.1 flags.2 (e.trans ?_)
    unfold Section.stem Case.stem
    rw [show (x.at_ (from_ c i)).name = ascii (c.data i).name from k.name]
    rfl

/-- A section in one piece. -/
theorem whole_at (src : Sources x c common) (ok : c.complete = true) (listed : c.listed = true) (sections : c.sections = true) (stems : c.stems = true)
    {q : Nat × Nat} (mq : q ∈ keptIn x c) (merges : (x.at_ q).merges = false) (frames : (x.at_ q).frames = false) :
    ∃ i, (i,(layoutOf x c common changed).start q) ∈ c.present ∧ from_ c i = q ∧ Whole x (layoutOf x c common changed) c q i ∧ Case.whole (c.data i) = true := by
  obtain ⟨h1,h2,h3,h4,why⟩ := mem_kept.mp mq
  rw [merges,frames] at why
  obtain ⟨b,at_⟩ := Option.isSome_iff_exists.mp (why.resolve_right (by simp))
  obtain ⟨i,li,rfl,mem⟩ := base_atom ok listed at_
  have own := src.plain _ h1
  obtain ⟨_,_,k,_,_,_⟩ := src.own i li own
  have start : (layoutOf x c common changed).start (from_ c i) = b := (place_whole merges at_ 0).1
  have one : Case.whole (c.data i) = true := by
    unfold Case.whole Case.mergeable
    rw [named_contents k.titled,k.flags]
    have : (x[(from_ c i).1]!.sections[(from_ c i).2]!.flags &&& 0x10 != 0) = false := merges
    rw [this,show x[(from_ c i).1]!.sections[(from_ c i).2]!.frames = false from frames]
    rfl
  rw [start]
  refine ⟨i,mem,rfl,⟨⟨li,rfl⟩,?_,k,merges,frames,fun j => ?_,fun j => (place_whole merges at_ j).2,joins_of src stems li own⟩,one⟩
  · rw [start]
    have := List.all_eq_true.mp sections _ mem
    dsimp only at this
    rw [one] at this
    simpa using this
  · rw [start]; exact (place_whole merges at_ j).1

theorem places (src : Sources x c common) (ok : c.complete = true) (listed : c.listed = true) (sections : c.sections = true) (stems : c.stems = true) :
    Placed x (layoutOf x c common changed) c (originOf c common) where
  once := by
    refine ⟨nodup_all.sublist List.filter_sublist,?_⟩
    refine List.Pairwise.filterMap _ ?_ (present_nodup (c := c) |>.imp_of_mem (S := fun p r => ∀ n, common (from_ c p.1) = some n → common (from_ c r.1) = some n → False) ?_)
    · intro p r no n hn m hm e
      subst e
      exact no n hn hm
    · intro p r mp mr lt n hn hm
      have := atom_once ok (mem_present.mp mp).1 (mem_present.mp mr).1 (src.distinct _ _ n hn hm)
      exact Nat.ne_of_lt lt this
  section_ := by
    intro q mq merges frames
    obtain ⟨i,mem,rfl,w,one⟩ := whole_at (common := common) (changed := changed) src ok listed sections stems mq merges frames
    exact ⟨i,mem,by unfold originOf; rw [src.plain _ (mem_kept.mp mq).1],w,one⟩
  common := by
    intro n mn
    obtain ⟨⟨i,b⟩,mem,own⟩ := List.mem_filterMap.mp mn
    obtain ⟨li,at_⟩ := mem_present.mp mem
    have := (common_at (changed := changed) src ok listed own at_).1
    exact ⟨i,by rw [this]; exact mem,by unfold originOf; rw [own],(src.storage i li n own).2⟩

/-- Constants are there one by one. -/
theorem entries_at {q : Nat × Nat} (merges : (x.at_ q).merges = true) : Entries_ (layoutOf x c common changed) c q (origin_ c q) where
  place := fun i lt => by rw [(place_constant merges i).1,ite_eq_left lt]; rfl
  omits := fun i lt => by rw [(place_constant merges i).2,ite_eq_left lt]; rfl
  last := fun i e => by
    have last : ¬ i+1 < (origin_ c q).data.size := Nat.not_lt_of_ge (Nat.le_of_eq e.symm)
    have inside : i < (origin_ c q).data.size := e ▸ Nat.lt_succ_self i
    rw [(place_constant merges (i+1)).1,(place_constant merges (i+1)).2,ite_eq_right last,ite_eq_right last,(place_constant merges i).1,(place_constant merges i).2,
      ite_eq_left inside,ite_eq_left inside]
    exact ⟨rfl,rfl⟩

end Short
