import ChunkMarks

/-! `ChunkLookup::place`, the whole of what a file's sections ask of its
chunks. The sections of one output name stay in input order: those that go to
the same run follow each other there, and the others go to later runs. So the
serial pass, which takes the runs in order, places them as one pass over all
sections would (`RunPacking.placeAll_exact`). -/
open Aeneas Aeneas.Std Result bald_layout_bin_chunks
namespace ChunkPlaces
open ChunkTypes (together merged)
open ChunkKeys (Rank)
open ChunkOwners ChunkSearch ChunkTable ChunkRuns AlignUp
open RunPacking (Item pack up)

/-- The sections of one run. -/
def inside (log : List Entry) (i : Nat) : List Entry := log.filter fun e => decide (e.run = i)

/-- The latest run of a name, from its first one. -/
def newest (first : Nat) (c : Chunk) : Nat := (c.latest.map fun n => n.inner.val.val).getD first

/-- The run holds its sections back to back, or is new and empty. -/
def Filled (log : List Entry) (fresh : Prop) (i : Nat) (c : Chunk) : Prop :=
  (Holds c ((inside log i).map (·.item)) ∧ (pack 0 ((inside log i).map (·.item))).1 = (inside log i).map (·.offset)) ∨
    fresh ∧ inside log i = [] ∧ c.size.val = 0

/-- The chunks after these sections. `head` gives the first run of a run's name. -/
structure Placed (look : lookup.ChunkLookup) (cs : List Chunk) (log : List Entry) (head : Nat → Nat) (fresh : Nat → Prop) : Prop where
  ready : Ready look cs
  power : ∀ (i : Nat) (c : Chunk), cs[i]? = some c → Power c.align
  filled : ∀ (i : Nat) (c : Chunk), cs[i]? = some c → Filled log (fresh i) i c
  heads : ∀ (i : Nat) (c : Chunk), cs[i]? = some c → head i ≤ i ∧ (c.continued = false → head i = i) ∧
    ∃ h : Chunk, cs[head i]? = some h ∧ h.continued = false ∧ Joins look h (ChunkTable.ask c)
  newest : ∀ (i : Nat) (c : Chunk), cs[i]? = some c → c.continued = false →
    newest i c < cs.length ∧ head (newest i c) = i ∧ ∀ j < cs.length, head j = i → j ≤ newest i c
  owned : ∀ e ∈ log, e.run < cs.length ∧ Owner look cs e.ask (head e.run)
  /-- Runs of one name follow the order of the sections. -/
  order : log.Pairwise fun a b => head a.run = head b.run → a.run ≤ b.run
  marks : Marks look cs log

/-! ## One more section in a run -/

private theorem set_get {cs : List Chunk} {i j : Nat} {t c : Chunk} (lt : i < cs.length) (h : (cs.set i t)[j]? = some c) :
    (j = i ∧ c = t) ∨ (j ≠ i ∧ cs[j]? = some c) := by
  rw [List.getElem?_set] at h
  split at h
  · rename_i e
    simp at h
    exact .inl ⟨e.symm,h.symm⟩
  · rename_i e
    exact .inr ⟨fun x => e x.symm,h⟩

theorem alike_set {look : lookup.ChunkLookup} {cs : List Chunk} {i : Nat} {r t : Chunk} (here : cs[i]? = some r)
    (l : Like look r t) : Alike look cs (cs.set i t) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp here
  refine ⟨by simp,fun j c d cj dj => ?_⟩
  rcases set_get lt dj with ⟨rfl,rfl⟩ | ⟨_,dj⟩
  · rw [here] at cj
    cases cj
    exact l
  · rw [cj] at dj
    cases dj
    exact Like.refl look c

private theorem inside_snoc (log : List Entry) (e : Entry) (i : Nat) :
    inside (log ++ [e]) i = if e.run = i then inside log i ++ [e] else inside log i := by
  unfold inside
  rw [List.filter_append]
  split <;> simp [*]

/-- The section `e` goes to the end of run `i`, the latest of its name. -/
theorem settle {look : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} {head : Nat → Nat} {fresh : Nat → Prop}
    (p : Placed look cs log head fresh) (e : Entry) {r t : Chunk} (here : cs[e.run]? = some r)
    (own : Owner look cs e.ask (head e.run)) (last_ : ∀ j < cs.length, head j = head e.run → j ≤ e.run)
    (sole : ∀ j, fresh j → j = e.run) (like : Like look r t) (align : t.align = r.align) (latest : t.latest = r.latest)
    (holds : Holds t ((inside log e.run).map (·.item) ++ [e.item]))
    (offset : (pack 0 ((inside log e.run).map (·.item) ++ [e.item])).1 = (inside log e.run).map (·.offset) ++ [e.offset])
    (joins : Joins look r e.ask) (flags : t.first_flags = r.first_flags) (kind : t.sh_type = merged look.lld r.sh_type e.ask.kind)
    (wx : t.wx.bv = r.wx.bv ||| e.wx.bv) (one : tls e.ask.flags = tls r.first_flags) :
    Placed look (cs.set e.run t) (log ++ [e]) head fun _ => False := by
  have a := alike_set here like
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp here
  refine ⟨ready_alike p.ready a,?_,?_,?_,?_,?_,?_,marks_settle p.marks e here like joins flags kind wx one⟩
  · intro i c h
    rcases set_get lt h with ⟨rfl,rfl⟩ | ⟨_,h⟩
    · rw [align]
      exact p.power _ r here
    · exact p.power i c h
  · intro i c h
    unfold Filled
    rw [inside_snoc]
    rcases set_get lt h with ⟨rfl,rfl⟩ | ⟨ne,h⟩
    · rw [ite_eq_left rfl]
      exact .inl ⟨by simpa using holds,by simpa using offset⟩
    · rw [ite_eq_right (Ne.symm ne)]
      rcases p.filled i c h with f | ⟨f,_⟩
      · exact .inl f
      · exact absurd (sole i f) ne
  · intro i d h
    obtain ⟨c,h',l⟩ := a.back h
    obtain ⟨le,start,b,hb,bf,j⟩ := p.heads i c h'
    obtain ⟨b',hb',lb⟩ := a.on hb
    exact ⟨le,fun f => start (l.continued ▸ f),b',hb',lb.continued.trans bf,(joins_ask l).mpr ((lb.joins _).mpr j)⟩
  · intro i d h f
    rw [List.length_set]
    rcases set_get lt h with ⟨rfl,rfl⟩ | ⟨_,h⟩
    · have := p.newest _ r here (like.continued ▸ f)
      unfold ChunkPlaces.newest at this ⊢
      rw [latest]
      exact this
    · exact p.newest i d h f
  · intro x m
    rw [List.length_set]
    rcases List.mem_append.mp m with m | m
    · exact ⟨(p.owned x m).1,(a.owner _ _).mpr (p.owned x m).2⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨lt,(a.owner _ _).mpr own⟩
  · refine List.pairwise_append.mpr ⟨p.order,List.pairwise_singleton _ _,?_⟩
    intro x m y my same
    obtain rfl := List.mem_singleton.mp my
    exact last_ x.run (p.owned x m).1 same

/-! ## Another run -/

private theorem outside {log : List Entry} {i : Nat} (h : ∀ e ∈ log, e.run < i) : inside log i = [] := by
  refine List.filter_eq_nil_iff.mpr fun e m => ?_
  have := h e m
  simp only [decide_eq_true_eq]
  omega

/-- A stricter section starts another run, which its name's first run then knows as the latest. -/
theorem extend {look : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} {head : Nat → Nat}
    (p : Placed look cs log head fun _ => False) {h : Nat} {c r new : Chunk} (here : cs[h]? = some c) (start : c.continued = false)
    (there : cs[newest h c]? = some r) (n : core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner)
    (nv : n.inner.val.val = cs.length) (power : Power new.align) (empty : new.size.val = 0) (next : new.continued = true)
    (same : ChunkTable.ask new = ChunkTable.ask r) (wx : new.wx = r.wx) :
    Placed look ((cs ++ [new]).set h {c with latest := some n}) log (fun i => if i = cs.length then h else head i)
      fun i => i = cs.length := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp here
  have long : (cs ++ [new]).length = cs.length + 1 := by simp
  have lt' : h < (cs ++ [new]).length := by omega
  have a : Alike look (cs ++ [new]) ((cs ++ [new]).set h {c with latest := some n}) :=
    alike_set (kept here) ⟨rfl,rfl,rfl,.inr (together_refl _ _ _)⟩
  obtain ⟨_,back,all⟩ := p.newest h c here start
  obtain ⟨_,_,c',at_,_,j⟩ := p.heads _ r there
  rw [back,here] at at_
  cases at_
  rw [← same] at j
  have ready : Ready look (cs ++ [new]) := ready_continued p.ready new next ⟨h,c,here,start,j.1,j.2.1⟩
  refine ⟨ready_alike ready a,?_,?_,?_,?_,?_,?_,
    marks_extend p.marks (fun e m => (p.owned e m).1) here there same wx (c' := {c with latest := some n}) rfl rfl⟩
  · intro i d hd
    rcases set_get lt' hd with ⟨rfl,rfl⟩ | ⟨_,hd⟩
    · exact p.power _ c here
    · rcases snoc hd with hd | ⟨_,rfl⟩
      · exact p.power i d hd
      · exact power
  · intro i d hd
    rcases set_get lt' hd with ⟨rfl,rfl⟩ | ⟨_,hd⟩
    · rcases p.filled _ c here with ⟨⟨x,y,z⟩,f⟩ | ⟨f,_⟩
      · exact .inl ⟨⟨x,y,z⟩,f⟩
      · exact f.elim
    · rcases snoc hd with hd | ⟨rfl,rfl⟩
      · rcases p.filled i d hd with f | ⟨f,_⟩
        · exact .inl f
        · exact f.elim
      · exact .inr ⟨rfl,outside fun e m => (p.owned e m).1,empty⟩
  · intro i d hd
    obtain ⟨d',hd',l⟩ := a.back hd
    rcases snoc hd' with old | ⟨rfl,rfl⟩
    · obtain ⟨li,_⟩ := List.getElem?_eq_some_iff.mp old
      obtain ⟨le,own,b,hb,bf,jb⟩ := p.heads i d' old
      obtain ⟨b',hb',lb⟩ := a.on (kept (c := new) hb)
      simp only [Nat.ne_of_lt li,ite_false]
      exact ⟨le,fun f => own (l.continued ▸ f),b',hb',lb.continued.trans bf,(joins_ask l).mpr ((lb.joins _).mpr jb)⟩
    · obtain ⟨b',hb',lb⟩ := a.on (kept (c := d') here)
      simp only [ite_true]
      refine ⟨Nat.le_of_lt lt,fun f => ?_,b',hb',lb.continued.trans start,(joins_ask l).mpr ((lb.joins _).mpr j)⟩
      rw [l.continued,next] at f
      cases f
  · intro i d hd f
    rw [List.length_set,long]
    rcases set_get lt' hd with ⟨rfl,rfl⟩ | ⟨ne,hd⟩
    · simp only [ChunkPlaces.newest,Option.map_some,Option.getD_some,nv,ite_true,true_and]
      exact ⟨Nat.lt_succ_self _,fun k lk _ => by omega⟩
    · rcases snoc hd with old | ⟨rfl,rfl⟩
      · obtain ⟨ln,is,most⟩ := p.newest i d old f
        refine ⟨by omega,by simp only [Nat.ne_of_lt ln,ite_false]; exact is,fun k lk e => ?_⟩
        split at e
        · exact absurd e.symm ne
        · exact most k (by omega) e
      · rw [next] at f
        cases f
  · intro e m
    obtain ⟨le,b,hb,bf,jb⟩ := p.owned e m
    rw [List.length_set,long]
    refine ⟨by omega,(a.owner _ _).mpr ?_⟩
    simp only [Nat.ne_of_lt le,ite_false]
    exact ⟨b,kept hb,bf,jb⟩
  · refine List.Pairwise.imp_of_mem ?_ p.order
    intro x y mx my o
    simp only [Nat.ne_of_lt (p.owned x mx).1,Nat.ne_of_lt (p.owned y my).1,ite_false]
    exact o

/-- Other options of the table with the same meaning. -/
theorem Placed.keep {look new : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} {head : Nat → Nat} {fresh : Nat → Prop}
    (p : Placed look cs log head fresh) (k : Kept look new) (r : Ready new cs) : Placed new cs log head fresh :=
  ⟨r,p.power,p.filled,fun i c h => by
      obtain ⟨le,start,b,hb,bf,j⟩ := p.heads i c h
      exact ⟨le,start,b,hb,bf,(k.joins _ _).mpr j⟩,
    p.newest,fun e m => ⟨(p.owned e m).1,(k.owner _ _ _).mpr (p.owned e m).2⟩,p.order,marks_keep p.marks k⟩

/-- The first section of a name starts a run at offset 0. -/
theorem open_ {look new : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} {head : Nat → Nat}
    (p : Placed look cs log head fun _ => False) (k : Kept look new) (e : Entry) {c : Chunk} (ready : Ready new (cs ++ [c]))
    (at_ : e.run = cs.length) (asked : ChunkTable.ask c = e.ask) (power : Power c.align) (start : c.continued = false)
    (latest : c.latest = none) (holds : Holds c [e.item]) (offset : (pack 0 [e.item]).1 = [e.offset])
    (wx : c.wx = e.wx) :
    Placed new (cs ++ [c]) (log ++ [e]) (fun i => if i = cs.length then cs.length else head i) fun _ => False := by
  have long : (cs ++ [c]).length = cs.length + 1 := by simp
  have last_ : (cs ++ [c])[cs.length]? = some c := by simp
  have none_ : inside log cs.length = [] := outside fun e m => (p.owned e m).1
  refine ⟨ready,?_,?_,?_,?_,?_,?_,marks_open (marks_keep p.marks k) e (fun x m => (p.owned x m).1) at_ asked wx⟩
  · intro i d hd
    rcases snoc hd with hd | ⟨_,rfl⟩
    · exact p.power i d hd
    · exact power
  · intro i d hd
    unfold Filled
    rw [inside_snoc]
    rcases snoc hd with hd | ⟨rfl,rfl⟩
    · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hd
      rw [ite_eq_right (by omega)]
      exact p.filled i d hd
    · rw [ite_eq_left at_,none_]
      exact .inl ⟨holds,offset⟩
  · intro i d hd
    rcases snoc hd with hd | ⟨rfl,rfl⟩
    · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hd
      obtain ⟨le,own,b,hb,bf,j⟩ := p.heads i d hd
      simp only [Nat.ne_of_lt lt,ite_false]
      exact ⟨le,own,b,kept hb,bf,(k.joins _ _).mpr j⟩
    · simp only [ite_true]
      exact ⟨Nat.le_refl _,fun _ => trivial,d,last_,start,joins_self new d⟩
  · intro i d hd f
    rw [long]
    rcases snoc hd with hd | ⟨rfl,rfl⟩
    · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hd
      obtain ⟨ln,is,most⟩ := p.newest i d hd f
      refine ⟨by omega,by simp only [Nat.ne_of_lt ln,ite_false]; exact is,fun n ln' e => ?_⟩
      split at e
      · omega
      · exact most n (by omega) e
    · simp only [ChunkPlaces.newest,latest,Option.map_none,Option.getD_none,ite_true,true_and]
      exact ⟨Nat.lt_succ_self _,fun n ln _ => by omega⟩
  · intro x m
    rw [long]
    rcases List.mem_append.mp m with m | m
    · obtain ⟨lt,b,hb,bf,j⟩ := p.owned x m
      refine ⟨by omega,?_⟩
      simp only [Nat.ne_of_lt lt,ite_false]
      exact ⟨b,kept hb,bf,(k.joins _ _).mpr j⟩
    · obtain rfl := List.mem_singleton.mp m
      simp only [at_,ite_true]
      exact ⟨Nat.lt_succ_self _,c,last_,start,asked ▸ joins_self new c⟩
  · refine List.pairwise_append.mpr ⟨?_,List.pairwise_singleton _ _,?_⟩
    · refine List.Pairwise.imp_of_mem ?_ p.order
      intro x y mx my o
      simp only [Nat.ne_of_lt (p.owned x mx).1,Nat.ne_of_lt (p.owned y my).1,ite_false]
      exact o
    · intro x m y my _
      obtain rfl := List.mem_singleton.mp my
      rw [at_]
      exact Nat.le_of_lt (p.owned x m).1

/-! ## The translated code -/

private theorem mut_exact (cs : Slice Chunk) (i : Std.Usize) {c : Chunk} (h : cs.val[i.val]? = some c) :
    ∃ back, Slice.index_mut_usize cs i = ok (c,back) ∧ ∀ d, (back d).val = cs.val.set i.val d := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨⟨x,back⟩,run,value⟩ := Straight.result (Slice.index_mut_usize_spec cs i lt)
  have value' : x = cs.val[i.val] ∧ back = cs.set i := value
  exact ⟨back,by rw [run,value'.1,is],fun d => by rw [value'.2]; simp⟩

private theorem number_exact (n : Std.Usize) (small : n.val < 2^32) (pos : n.val ≠ 0) :
    ∃ i x, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok i) ∧
      core.num.nonzero.NonZero.new core.num.nonzero.ZeroablePrimitiveU32 i = ok (some x) ∧ x.inner.val.val = n.val := by
  obtain ⟨r,run,yes,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  obtain ⟨x,rfl,xv⟩ := yes (by scalar_tac)
  have nz : ¬x.val = 0 := fun h => pos (by rw [← xv,h])
  refine ⟨x,⟨⟨x,by simpa using nz⟩⟩,run,?_,xv⟩
  simp [core.num.nonzero.NonZero.new,nz]

/-- The run for a section aligned to `a` of the name whose first run is `h`, and the chunks with it. `place` does the same in two
branches, so that it reads the chunks only once if the latest run will do. -/
def run_for (cs : Slice Chunk) (h : Std.Usize) (a : Std.U64) : Result (Std.Usize × Slice Chunk) := do
  let (latest,next) ← choose_run cs h a
  match next with
  | none => ok (latest,cs)
  | some run => Chunks.continue_run cs h run

theorem run_for_exact {look : lookup.ChunkLookup} {cs : Slice Chunk} {log : List Entry} {head : Nat → Nat}
    (p : Placed look cs.val log head fun _ => False) (h : Std.Usize) (a : Std.U64) (power : Power a) {c : Chunk}
    (here : cs.val[h.val]? = some c) (start : c.continued = false) (few : cs.val.length < 2^32) (room : cs.val.length < Std.Usize.max) :
    ∃ i ds head' fresh, run_for cs h a = ok (i,ds) ∧ Placed look ds.val log head' fresh ∧ head' i.val = h.val ∧
      (∀ j < ds.val.length, head' j = h.val → j ≤ i.val) ∧ (∀ j, fresh j → j = i.val) ∧
      (∃ r, ds.val[i.val]? = some r ∧ a.val ≤ r.align.val ∧ (fresh i.val → r.align = a)) ∧
      ∀ q, Owner look cs.val q h.val → Owner look ds.val q h.val := by
  obtain ⟨lt,back,most⟩ := p.newest h.val c here start
  have there : cs.val[newest h.val c]? = some (cs.val[newest h.val c]'lt) := List.getElem?_eq_getElem lt
  generalize cs.val[newest h.val c]'lt = r at there
  obtain ⟨l,run,lv⟩ := choose_exact cs h a here there
  replace lv : l.val = newest h.val c := lv
  unfold run_for
  simp only [bind_ok,run,uncurry]
  by_cases strict : r.align.val < a.val
  swap
  · simp only [strict,ite_false]
    exact ⟨l,cs,head,fun _ => False,rfl,p,by rw [lv]; exact back,fun j lj e => by rw [lv]; exact most j lj e,
      fun _ f => f.elim,⟨r,by rw [lv]; exact there,by omega,fun f => f.elim⟩,fun _ own => own⟩
  simp only [strict,ite_true]
  let new : Chunk := {r with size := 0#u64, align := a, latest := none, continued := true}
  change ∃ i ds head' fresh, Chunks.continue_run cs h new = ok (i,ds) ∧ _
  obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨count,cv,is⟩ : ∃ count : Std.Usize, count.val = cs.val.length ∧ ∀ h, Usize.ofNatCore cs.val.length h = count :=
    ⟨Usize.ofNatCore cs.val.length (by scalar_tac),by simp,fun _ => rfl⟩
  obtain ⟨small,n,narrow,number,nv⟩ := number_exact count (by omega) (by omega)
  let more : Slice Chunk := .from (cs.val ++ [new]) (by simp; omega)
  have grown : more.val = cs.val ++ [new] := by simp [more]
  have here' : more.val[h.val]? = some c := by rw [grown]; exact kept here
  obtain ⟨put,fetch,puts⟩ := mut_exact more h here'
  have q := extend p here start there n (nv.trans cv) (new := new) power rfl rfl rfl rfl
  rw [← grown,← puts] at q
  refine ⟨count,put {c with latest := some n},_,_,?_,q,?_,?_,?_,?_,?_⟩
  · unfold Chunks.continue_run
    have pushed : Chunks.push cs new = ok (count,more) := by
      unfold Chunks.push
      rw [dite_eq_left room,is]
    simp only [pushed,bind_ok,uncurry,narrow,number,Chunks.as_mut_slice,fetch]
  · simp [cv]
  · intro j lj _
    rw [puts,List.length_set,grown,List.length_append] at lj
    rw [cv]
    exact Nat.le_of_lt_succ lj
  · intro j f
    exact f.trans cv.symm
  · refine ⟨new,?_,Nat.le_refl _,fun _ => rfl⟩
    rw [puts,grown,cv,List.getElem?_set_ne (by omega)]
    simp
  · intro q own
    rw [puts]
    have a : Alike look more.val (more.val.set h.val {c with latest := some n}) :=
      alike_set here' ⟨rfl,rfl,rfl,.inr (together_refl _ _ _)⟩
    refine (a.owner q _).mpr ?_
    obtain ⟨b,hb,rest⟩ := own
    rw [grown]
    exact ⟨b,kept hb,rest⟩

private theorem up_zero {a : Nat} (pos : 0 < a) : up a 0 = 0 :=
  Nat.le_antisymm (RunPacking.up_least pos (Nat.le_refl 0) (Nat.zero_mod _)) (Nat.zero_le _)

/-- The end of `place`, once the section has its run. -/
private theorem tail {look : lookup.ChunkLookup} {ds : Slice Chunk} {log : List Entry} {head : Nat → Nat} {fresh : Nat → Prop}
    (p : Placed look ds.val log head fresh) (q : Ask) (a advance : Std.U64) (power : Power a) (i : Std.Usize)
    (own : Owner look ds.val q (head i.val)) (most : ∀ j < ds.val.length, head j = head i.val → j ≤ i.val)
    (sole : ∀ j, fresh j → j = i.val) {r : Chunk} (there : ds.val[i.val]? = some r) (le : a.val ≤ r.align.val)
    (exact_ : fresh i.val → r.align = a) (put : Chunk → Slice Chunk) (puts : ∀ d, (put d).val = ds.val.set i.val d)
    (w wx : Std.U64) (wide : w.bv = r.wx.bv ||| wx.bv) (one : tls q.flags = tls r.first_flags) :
    ∃ res t, look.merge_type {r with wx := w} ⟨q.name,q.kind⟩ = ok t ∧ ∃ t', t.reserve a advance = ok (res,t') ∧
      ∀ o, res = .Ok o → Placed look (put t').val (log ++ [⟨q,⟨a.val,advance.val⟩,i.val,o.val,wx⟩]) head fun _ => False := by
  let t : Chunk := {r with wx := w, sh_type := ChunkTypes.merged look.lld r.sh_type q.kind}
  obtain ⟨res,t',ran,value⟩ := reserve_exact t a advance power
  refine ⟨res,t,ChunkTypes.merge_exact look _ _,t',ran,fun o good => ?_⟩
  subst good
  split at value
  swap
  · obtain ⟨_,no⟩ := value
    cases no
  obtain ⟨o',same,start,shape,size⟩ := value
  cases same
  rw [puts]
  have pr := p.power _ r there
  have joins : Joins look r q := by
    obtain ⟨_,_,b,hb,_,jb⟩ := p.heads _ r there
    obtain ⟨b',hb',_,jq⟩ := own
    rw [hb] at hb'
    cases hb'
    obtain ⟨n,k,c⟩ := joined jb jq
    exact ⟨n,k,c.imp (fun f => n ▸ f) id⟩
  have like : Like look r t' := by
    rw [shape]
    exact ⟨rfl,rfl,rfl,joins.2.2.imp (fun f => joins.1 ▸ f) merged_class⟩
  have both : Holds t' ((inside log i.val).map (·.item) ++ [⟨a.val,advance.val⟩]) ∧
      (pack 0 ((inside log i.val).map (·.item) ++ [⟨a.val,advance.val⟩])).1 = (inside log i.val).map (·.offset) ++ [o.val] := by
    rcases p.filled _ r there with ⟨h,offsets⟩ | ⟨f,none_,zero⟩
    · have := holds_next (c := t) ⟨h.run,h.align,h.size⟩ pr power le ran
      rw [offsets] at this
      exact this
    · rw [none_]
      have al : t'.align = a := by rw [shape]; exact exact_ f
      have oz : o.val = 0 := by
        rw [start]
        change up a.val r.size.val = 0
        rw [zero,up_zero power.pos]
      have := holds_first t' advance (UScalar.eq_of_val_eq (by rw [size,oz,Nat.zero_add])) (by rw [al]; exact power.pos)
      rw [al] at this
      exact ⟨this,by simp [pack,up_zero power.pos,oz]⟩
  exact settle p ⟨q,⟨a.val,advance.val⟩,i.val,o.val,wx⟩ there own most sole like (by rw [shape]) (by rw [shape]) both.1 both.2
    joins (by rw [shape]) (by rw [shape]) (by rw [shape]; exact wide) one

/-- `place` succeeds or refuses the section, and keeps the order. -/
theorem place_exact {look : lookup.ChunkLookup} {cs : Slice Chunk} {log : List Entry} {head : Nat → Nat}
    (p : Placed look cs.val log head fun _ => False) (q : Ask) (wx a advance : Std.U64) (power : Power a)
    (wide : ∀ e ∈ log, e.ask.flags = q.flags → e.wx = wx) (seen total : Std.Usize) (few : cs.val.length < 2^32) (room : cs.val.length < Std.Usize.max) :
    ∃ r new ds, look.place cs ⟨⟨q.name,q.kind⟩,q.rank,q.flags,wx,a,advance⟩ seen total = ok (r,new,ds) ∧ Kept look new ∧
      ∀ i o, r = .Ok (i,o) → ∃ head',
        Placed new ds.val (log ++ [⟨q,⟨a.val,advance.val⟩,i.val,o.val,wx⟩]) head' fun _ => False := by
  obtain ⟨o,mid,ran,k,ready,is⟩ := first_run_exact look cs p.ready q
  have p' := p.keep k ready
  unfold lookup.ChunkLookup.place
  simp only [ran,bind_ok,uncurry]
  cases o with
  | none =>
    let c : Chunk := ⟨q.name,q.rank,q.flags,wx,q.kind,advance,a,none,false⟩
    let more : Slice Chunk := .from (cs.val ++ [c]) (by simp; omega)
    have grown : more.val = cs.val ++ [c] := by simp [more]
    obtain ⟨count,cv,same⟩ : ∃ count : Std.Usize, count.val = cs.val.length ∧ ∀ h, Usize.ofNatCore cs.val.length h = count :=
      ⟨Usize.ofNatCore cs.val.length (by scalar_tac),by simp,fun _ => rfl⟩
    have pushed : Chunks.push cs c = ok (count,more) := by
      unfold Chunks.push
      rw [dite_eq_left room,same]
    have none_ : ∀ i, ¬Owner mid cs.val (ChunkTable.ask c) i := by
      intro i own
      have := (is i).mpr ((k.owner _ _ _).mp own)
      cases this
    obtain ⟨new,insert,k',ready'⟩ := inserted_exact mid more cs.val c count seen total ready rfl none_ grown cv
    refine ⟨.Ok (count,0#u64),new,more,?_,⟨k'.1.trans k.1,k'.2.trans k.2⟩,?_⟩
    · have first : Chunk.first ⟨q.name,q.kind⟩ q.rank q.flags wx advance a = ok c := by
        simp only [Chunk.first,bald_layout_bin_names.FoldedSection.parts,bind_ok,uncurry]
        rfl
      simp only [first,pushed,bind_ok,uncurry,insert]
    · intro i o e
      cases e
      rw [grown] at ready' ⊢
      exact ⟨_,open_ p' k' _ ready' cv rfl power rfl rfl (holds_first c advance rfl power.pos)
        (by simp [pack,up_zero power.pos]) rfl⟩
  | some h =>
    obtain ⟨c,here,start,j⟩ := (k.owner cs.val q h.val).mpr ((is h.val).mp rfl)
    obtain ⟨i,ds,head',fresh,went,q',hi,most,sole,⟨r,there,le,ex⟩,owns⟩ := run_for_exact p' h a power here start few room
    obtain ⟨put,fetch,puts⟩ := mut_exact ds i there
    have own := owns q ⟨c,here,start,j⟩
    rw [← hi] at own most
    have ending := tail q' q a advance power i own most sole there le ex put puts
    -- Both branches go on with the run in the same way.
    have joined_ : ∀ (k : Std.Usize → Slice Chunk → Result ((core.result.Result (Std.Usize × Std.U64) lookup.Refused) × lookup.ChunkLookup × Slice Chunk)),
        (do
          let (latest,next) ← choose_run cs h a
          match next with
          | none => k latest cs
          | some run => do
            let (index,more) ← Chunks.continue_run cs h run
            k index more) = k i ds := fun k => by
      obtain ⟨lt,_,_⟩ := p'.newest h.val c here start
      obtain ⟨l,o,run⟩ : ∃ l o, choose_run cs h a = ok (l,o) := by
        obtain ⟨l,run,_⟩ := choose_exact cs h a here (List.getElem?_eq_getElem lt); exact ⟨l,_,run⟩
      unfold run_for at went
      simp only [run,bind_ok,uncurry] at went ⊢
      cases o with
      | none =>
        obtain ⟨rfl,rfl⟩ : l = i ∧ cs = ds := by simpa using went
        rfl
      | some next => simp only [went,bind_ok,uncurry]
    simp only [Chunks.as_mut_slice,bind_ok,uncurry]
    suffices go : ∃ r' new ds', (do
        let (c,back) ← Slice.index_mut_usize ds i
        let (r,c1) ← mid.fill c i ⟨⟨q.name,q.kind⟩,q.rank,q.flags,wx,a,advance⟩
        ok (r,mid,back c1)) = ok (r',new,ds') ∧ Kept look new ∧
          ∀ i o, r' = .Ok (i,o) → ∃ head', Placed new ds'.val (log ++ [⟨q,⟨a.val,advance.val⟩,i.val,o.val,wx⟩]) head' fun _ => False by
      obtain ⟨r',new,ds',run,rest⟩ := go
      exact ⟨r',new,ds',(joined_ fun i ds => do
        let (c,back) ← Slice.index_mut_usize ds i
        let (r,c1) ← mid.fill c i ⟨⟨q.name,q.kind⟩,q.rank,q.flags,wx,a,advance⟩
        ok (r,mid,back c1)).trans run,rest⟩
    simp only [fetch,bind_ok,uncurry]
    unfold lookup.ChunkLookup.fill
    have mask : bald_elf_types.SHF_TLS = ok 1024#u64 := by
      simp only [bald_elf_types.SHF_TLS]
      rfl
    have finish (w : Std.U64) (wide : w.bv = r.wx.bv ||| wx.bv) (one : tls q.flags = tls r.first_flags) : ∃ r' new ds', (do
        let (res,c1) ← (do
          let chunk ← lookup.ChunkLookup.merge_type mid {r with wx := w} ⟨q.name,q.kind⟩
          let (res,c1) ← Chunk.reserve chunk a advance
          match res with
          | .Ok start => ok (core.result.Result.Ok (i,start),c1)
          | .Err reason => ok (.Err (lookup.Refused.Overflow reason),c1))
        ok (res,mid,put c1)) = ok (r',new,ds') ∧ Kept look new ∧
          ∀ i o, r' = .Ok (i,o) → ∃ head', Placed new ds'.val (log ++ [⟨q,⟨a.val,advance.val⟩,i.val,o.val,wx⟩]) head' fun _ => False := by
      obtain ⟨res,t,merge,t',reserve,done_⟩ := ending w wx wide one
      simp only [merge,bind_ok,reserve,uncurry]
      cases res with
      | Ok start =>
        refine ⟨.Ok (i,start),mid,put t',by simp only [bind_ok,uncurry],k,fun i' o e => ?_⟩
        cases e
        exact ⟨head',done_ start rfl⟩
      | Err reason => exact ⟨.Err (.Overflow reason),mid,put t',by simp only [bind_ok,uncurry],k,fun _ _ e => by cases e⟩
    split
    · simp only [lift,bind_ok,mask]
      split
      · exact ⟨.Err (.Tls i),mid,put r,by simp only [bind_ok,uncurry],k,fun _ _ e => by cases e⟩
      · rename_i alike_
        refine finish _ rfl ?_
        have zero : (r.first_flags.bv ^^^ q.flags.bv) &&& 1024#64 = 0#64 := by
          simpa [UScalar.eq_equiv_bv_eq] using alike_
        unfold tls
        ext i h
        have := congrArg (·[i]) zero
        simp only [BitVec.getElem_and,BitVec.getElem_xor,BitVec.getElem_zero] at this ⊢
        revert this
        generalize r.first_flags.bv[i] = a
        generalize q.flags.bv[i] = b
        generalize (1024#64)[i] = c
        revert a b c
        decide
    · rename_i same
      refine finish r.wx ?_ (by rw [show r.first_flags = q.flags from UScalar.eq_of_val_eq (by simpa using same)])
      -- The section with these flags that the run took first gave it these bits.
      obtain ⟨e,me,f,c⟩ := q'.marks.first _ r there
      rw [wide e me (f.trans (UScalar.eq_of_val_eq (by simpa using same)))] at c
      apply BitVec.eq_of_getLsbD_eq
      intro b _
      rw [BitVec.getLsbD_or]
      cases bit : wx.bv.getLsbD b with
      | true => rw [c b bit]; rfl
      | false => simp

/-! ## What this says about a file -/

/-- Of two sections that one first run could hold, the later one never gets an earlier run. -/
theorem in_order {look : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} {head : Nat → Nat} {fresh : Nat → Prop}
    (p : Placed look cs log head fresh) : log.Pairwise fun a b => Together look a.ask b.ask → a.run ≤ b.run := by
  refine List.Pairwise.imp_of_mem ?_ p.order
  intro a b ma mb o t
  refine o (owner_unique p.ready (p.owned a ma).2 ?_)
  obtain ⟨c,here,start,cn,cr,cc⟩ := (p.owned b mb).2
  refine ⟨c,here,start,cn.trans t.1.symm,cr.trans t.2.1.symm,?_⟩
  rcases t.2.2 with f | f
  · exact .inl f
  · rcases cc with g | g
    · exact .inl (by rw [t.1]; exact g)
    · exact .inr (together_trans g (together_symm f))

set_option linter.unusedSimpArgs false in
private theorem filtered {α : Type} (key : α → Nat) (n : Nat) (xs : List α) (sorted : xs.Pairwise fun a b => key a ≤ key b) :
    xs.filter (fun x => decide (key x < n)) ++ xs.filter (fun x => decide (key x = n)) =
      xs.filter fun x => decide (key x ≤ n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    rcases Nat.lt_trichotomy (key x) n with lt | eq | gt
    · simp [List.filter_cons,lt,Nat.ne_of_lt lt,Nat.le_of_lt lt,ih rest]
    · have none_ : xs.filter (fun y => decide (key y < n)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun y m => ?_
        have := first y m
        simp only [decide_eq_true_eq]
        omega
      have := ih rest
      rw [none_] at this
      rw [List.nil_append] at this
      simp [List.filter_cons,eq,none_,this]
    · have none_ (m : Nat) (le : m ≤ n) : xs.filter (fun y => decide (key y = m)) = [] ∧ xs.filter (fun y => decide (key y < m)) = [] := by
        constructor <;> refine List.filter_eq_nil_iff.mpr fun y m => ?_ <;> have := first y m <;>
          simp only [decide_eq_true_eq] <;> omega
      have last_ : xs.filter (fun y => decide (key y ≤ n)) = [] := by
        rw [← ih rest,(none_ n (Nat.le_refl n)).1,(none_ n (Nat.le_refl n)).2]
        rfl
      have a : ¬key x < n := by omega
      have b : ¬key x = n := by omega
      have c : ¬key x ≤ n := by omega
      simp [List.filter_cons,a,b,c,none_ n (Nat.le_refl n),last_]

theorem grouped {α : Type} (key : α → Nat) (n : Nat) (xs : List α) (sorted : xs.Pairwise fun a b => key a ≤ key b) :
    (List.range n).flatMap (fun i => xs.filter fun x => decide (key x = i)) = xs.filter fun x => decide (key x < n) := by
  induction n with
  | zero => simp
  | succ n ih => 
    have := filtered key n xs sorted
    simp only [Nat.lt_succ_iff,← this,List.range_succ,List.flatMap_append,ih]
    simp

/-- The serial pass places the runs of a name one after the other. From any
offset, that gives every section the place that it gets if they go there one
by one, in input order. -/
theorem one_pass {look : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} {head : Nat → Nat}
    (p : Placed look cs log head fun _ => False) (h n : Nat) :
    let runs := (List.range cs.length).filter fun i => decide (head i = h)
    RunPacking.placeAll n (runs.map fun i => (inside log i).map (·.item)) =
      pack n ((log.filter fun e => decide (head e.run = h)).map (·.item)) := by
  intro runs
  have sorted : (log.filter fun e => decide (head e.run = h)).Pairwise fun a b => a.run ≤ b.run := by
    refine List.Pairwise.imp_of_mem ?_ (p.order.sublist List.filter_sublist)
    intro a b ma mb o
    have ha := (List.mem_filter.mp ma).2
    have hb := (List.mem_filter.mp mb).2
    simp only [decide_eq_true_eq] at ha hb
    exact o (ha.trans hb.symm)
  have all := grouped Entry.run cs.length _ sorted
  have within : (log.filter fun e => decide (head e.run = h)).filter (fun e => decide (e.run < cs.length)) =
      log.filter fun e => decide (head e.run = h) :=
    List.filter_eq_self.mpr fun e m => by simpa using (p.owned e (List.mem_filter.mp m).1).1
  rw [within] at all
  have flat : (runs.map fun i => (inside log i).map (·.item)).flatten =
      (log.filter fun e => decide (head e.run = h)).map (·.item) := by
    rw [← all,List.map_flatMap,← List.flatMap_def]
    have (is : List Nat) : (is.filter fun i => decide (head i = h)).flatMap (fun i => (inside log i).map (·.item)) =
        is.flatMap fun i => ((log.filter fun e => decide (head e.run = h)).filter fun e => decide (e.run = i)).map (·.item) := by
      induction is with
      | nil => rfl
      | cons i is ih =>
        rw [List.flatMap_cons,← ih,List.filter_filter]
        by_cases e : head i = h
        · have : (log.filter fun a => decide (a.run = i) && decide (head a.run = h)) = inside log i := by
            unfold inside
            refine List.filter_congr fun a _ => ?_
            by_cases b : a.run = i <;> simp [b,e]
          simp [e,this]
        · have : (log.filter fun a => decide (a.run = i) && decide (head a.run = h)) = [] := by
            refine List.filter_eq_nil_iff.mpr fun a _ => ?_
            by_cases b : a.run = i <;> simp [b,e]
          simp [e,this]
    exact this _
  rw [← flat]
  refine RunPacking.placeAll_exact n _ fun r m => ?_
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  have lt : i < cs.length := by simpa using (List.mem_filter.mp mi).1
  rcases p.filled i cs[i] (List.getElem?_eq_getElem lt) with ⟨holds,_⟩ | ⟨f,_⟩
  · exact holds.run
  · exact f.elim

/-- A file starts with no chunks and no table. -/
theorem placed_empty (lld default_ : Bool) (mode : default_ = true → lld = false) :
    Placed ⟨lld,default_,none⟩ [] [] id fun _ => False :=
  ⟨⟨mode,by simp,by simp,by simp,by simp⟩,by simp,by simp,by simp,by simp,by simp,.nil,
    ⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩

#print axioms in_order
#print axioms one_pass
#print axioms placed_empty
#print axioms place_exact
end ChunkPlaces
