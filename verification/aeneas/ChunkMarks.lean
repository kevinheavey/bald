import ChunkTable
import ChunkRuns

/-! What the runs of a file say of their sections, apart from the offsets: the flags and the type of each run, and the order in
which the file brings its output names. -/
open Aeneas Aeneas.Std Result bald_layout_bin_chunks
namespace ChunkPlaces
open ChunkTypes (together merged nobits)
open ChunkOwners ChunkSearch ChunkTable
open RunPacking (Item)

/-- A section that got a place: what it asked, its size, its run, its offset there and the flags that its output gets. -/
structure Entry where
  ask : Ask
  item : Item
  run : Nat
  offset : Nat
  wx : Std.U64

/-- Two sections that the same first run could hold. -/
def Together (look : lookup.ChunkLookup) (q r : Ask) : Prop :=
  q.name = r.name ∧ q.rank = r.rank ∧ (Plain look q.name ∨ together look.lld q.flags q.kind r.flags r.kind = true)

theorem together_ask {look : lookup.ChunkLookup} {q r : Ask} (h : Together look q r) : Together look r q :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.elim (fun p => .inl (h.1 ▸ p)) fun t => .inr (together_symm t)⟩

/-- Two sections that one first run holds. -/
theorem joined {look : lookup.ChunkLookup} {c : Chunk} {q r : Ask} (a : Joins look c q) (b : Joins look c r) : Together look q r := by
  refine ⟨a.1.symm.trans b.1,a.2.1.symm.trans b.2.1,?_⟩
  rcases a.2.2 with p | s
  · exact .inl p
  · rcases b.2.2 with p | t
    · exact .inl (by rw [← a.1.symm.trans b.1] at p; exact p)
    · exact .inr (together_trans (together_symm s) t)

/-- `a` has the bits of `b`. -/
def Covers (a b : Std.U64) : Prop := ∀ i, b.bv.getLsbD i = true → a.bv.getLsbD i = true

/-- SHF_TLS. -/
def tls (f : Std.U64) : BitVec 64 := f.bv &&& 1024#64

structure Marks (look : lookup.ChunkLookup) (cs : List Chunk) (log : List Entry) : Prop where
  /-- A run has the flags that its sections ask for, and stores bytes if one of them does. -/
  given : ∀ e ∈ log, ∀ c, cs[e.run]? = some c → Covers c.wx e.wx ∧ (c.sh_type = nobits → e.ask.kind = nobits)
  first : ∀ (i : Nat) (c : Chunk), cs[i]? = some c → ∃ e ∈ log, e.ask.flags = c.first_flags ∧ Covers c.wx e.wx
  /-- It has them from sections with its name and class. A run that follows another one starts with its flags and type. -/
  asked : ∀ (i : Nat) (c : Chunk), cs[i]? = some c → ∀ b, c.wx.bv.getLsbD b = true →
    ∃ e ∈ log, Joins look c e.ask ∧ e.wx.bv.getLsbD b = true
  stored : ∀ (i : Nat) (c : Chunk), cs[i]? = some c → c.sh_type ≠ nobits → ∃ e ∈ log, Joins look c e.ask ∧ e.ask.kind ≠ nobits
  /-- The runs bring their keys in the order in which the sections do. -/
  seen : ∀ (K : Type) (_ : DecidableEq K) (key : Ask → K), (∀ q r, Together look q r → key q = key r) →
    (cs.map fun c => key (ChunkTable.ask c)).eraseDups = (log.map (key ·.ask)).eraseDups
  /-- The sections of a run are all thread-local, or none is. -/
  alike : ∀ e ∈ log, ∀ c, cs[e.run]? = some c → tls e.ask.flags = tls c.first_flags
  /-- The flags that a run collects say the same, if those of its sections do. -/
  clean : (∀ e ∈ log, tls e.wx = tls e.ask.flags) → ∀ (i : Nat) (c : Chunk), cs[i]? = some c → tls c.wx = tls c.first_flags

theorem dups_snoc {K : Type} [DecidableEq K] (l : List K) (x : K) :
    (l ++ [x]).eraseDups = if x ∈ l then l.eraseDups else l.eraseDups ++ [x] := by
  have one : [x].eraseDups = [x] := by simp [List.eraseDups_cons]
  rw [List.eraseDups_append]
  split <;> simp_all [List.removeAll]

private theorem set_same {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : l.set i x = l := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self lt

theorem marks_keep {look new : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} (m : Marks look cs log) (k : Kept look new) :
    Marks new cs log := by
  refine ⟨m.given,m.first,fun i c h b hb => ?_,fun i c h s => ?_,fun K d key ok_ => m.seen K d key fun q r t => ok_ q r ?_,m.alike,m.clean⟩
  · obtain ⟨e,me,j,x⟩ := m.asked i c h b hb; exact ⟨e,me,(k.joins _ _).mpr j,x⟩
  · obtain ⟨e,me,j,x⟩ := m.stored i c h s; exact ⟨e,me,(k.joins _ _).mpr j,x⟩
  · unfold Together Plain at t ⊢
    rw [k.1,k.2]; exact t

/-- The first section of a name starts a run with its own flags and type. -/
theorem marks_open {look : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} (m : Marks look cs log) (e : Entry) {c : Chunk}
    (inside : ∀ x ∈ log, x.run < cs.length) (at_ : e.run = cs.length) (asks : ChunkTable.ask c = e.ask) (wx : c.wx = e.wx) :
    Marks look (cs ++ [c]) (log ++ [e]) := by
  have flags : c.first_flags = e.ask.flags := by rw [← asks]; rfl
  have kind : c.sh_type = e.ask.kind := by rw [← asks]; rfl
  have self : Joins look c e.ask := asks ▸ joins_self look c
  have last_ : e ∈ log ++ [e] := by simp
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x mx d hd
    rcases List.mem_append.mp mx with mx | mx
    · rcases snoc hd with hd | ⟨e',_⟩
      · exact m.given x mx d hd
      · exact absurd (inside x mx) (by omega)
    · obtain rfl := List.mem_singleton.mp mx
      rcases snoc hd with hd | ⟨_,rfl⟩
      · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hd; omega
      · exact ⟨fun i h => wx ▸ h,fun h => kind ▸ h⟩
  · intro i d hd
    rcases snoc hd with hd | ⟨_,rfl⟩
    · obtain ⟨x,mx,rest⟩ := m.first i d hd; exact ⟨x,by simp [mx],rest⟩
    · exact ⟨e,last_,flags.symm,fun i h => wx ▸ h⟩
  · intro i d hd b hb
    rcases snoc hd with hd | ⟨_,rfl⟩
    · obtain ⟨x,mx,rest⟩ := m.asked i d hd b hb; exact ⟨x,by simp [mx],rest⟩
    · exact ⟨e,last_,self,wx ▸ hb⟩
  · intro i d hd s
    rcases snoc hd with hd | ⟨_,rfl⟩
    · obtain ⟨x,mx,rest⟩ := m.stored i d hd s; exact ⟨x,by simp [mx],rest⟩
    · exact ⟨e,last_,self,kind ▸ s⟩
  · intro K same_ key ok_
    have old := m.seen K same_ key ok_
    have same : ∀ x, x ∈ cs.map (fun c => key (ChunkTable.ask c)) ↔ x ∈ log.map (key ·.ask) := fun x => by
      rw [← List.mem_eraseDups,old,List.mem_eraseDups]
    simp only [List.map_append,List.map_cons,List.map_nil,dups_snoc,old,asks,same]
  · intro x mx d hd
    rcases List.mem_append.mp mx with mx | mx
    · rcases snoc hd with hd | ⟨e',_⟩
      · exact m.alike x mx d hd
      · exact absurd (inside x mx) (by omega)
    · obtain rfl := List.mem_singleton.mp mx
      rcases snoc hd with hd | ⟨_,rfl⟩
      · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hd; omega
      · rw [flags]
  · intro all i d hd
    rcases snoc hd with hd | ⟨_,rfl⟩
    · exact m.clean (fun x mx => all x (by simp [mx])) i d hd
    · rw [wx,flags]; exact all e last_

/-- Another run of a name copies the flags and the type of the one before it. -/
theorem marks_extend {look : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} (m : Marks look cs log)
    (inside : ∀ x ∈ log, x.run < cs.length) {h l : Nat} {c c' r new : Chunk} (here : cs[h]? = some c) (there : cs[l]? = some r)
    (same : ChunkTable.ask new = ChunkTable.ask r) (wx : new.wx = r.wx) (same' : ChunkTable.ask c' = ChunkTable.ask c) (wx' : c'.wx = c.wx) :
    Marks look ((cs ++ [new]).set h c') log := by
  -- Each run copies one that was there.
  have old : ∀ {i d}, ((cs ++ [new]).set h c')[i]? = some d →
      ∃ (j : Nat) (b : Chunk), cs[j]? = some b ∧ ChunkTable.ask d = ChunkTable.ask b ∧ d.wx = b.wx ∧ (i < cs.length → j = i) := by
    intro i d hd
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp here
    rw [List.getElem?_set] at hd
    split at hd
    · rename_i e
      obtain rfl : d = c' := by simpa [show h < cs.length + 1 by omega] using hd.symm
      exact ⟨h,c,here,same',wx',fun _ => e⟩
    · rcases snoc hd with hd | ⟨e,rfl⟩
      · exact ⟨i,d,hd,rfl,rfl,fun _ => rfl⟩
      · exact ⟨l,r,there,same,wx,fun lt => by omega⟩
  have joins : ∀ {b d : Chunk} {q : Ask}, ChunkTable.ask d = ChunkTable.ask b → Joins look b q → Joins look d q := by
    intro b d q e j
    unfold ChunkTable.ask at e
    obtain ⟨n,k,f,t⟩ := (Ask.mk.injEq ..).mp e
    unfold Joins at j ⊢
    rw [n,k,f,t]; exact j
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro e me d hd
    obtain ⟨j,b,hb,a,w,is⟩ := old hd
    obtain rfl := is (inside e me)
    have := m.given e me b hb
    rw [w,show d.sh_type = b.sh_type from congrArg Ask.kind a]; exact this
  · intro i d hd
    obtain ⟨j,b,hb,a,w,_⟩ := old hd
    rw [w,show d.first_flags = b.first_flags from congrArg Ask.flags a]
    exact m.first j b hb
  · intro i d hd x hx
    obtain ⟨j,b,hb,a,w,_⟩ := old hd
    obtain ⟨e,me,je,xe⟩ := m.asked j b hb x (w ▸ hx)
    exact ⟨e,me,joins a je,xe⟩
  · intro i d hd s
    obtain ⟨j,b,hb,a,w,_⟩ := old hd
    obtain ⟨e,me,je,xe⟩ := m.stored j b hb (by rw [← show d.sh_type = b.sh_type from congrArg Ask.kind a]; exact s)
    exact ⟨e,me,joins a je,xe⟩
  · intro K same_ key ok_
    rw [← m.seen K same_ key ok_]
    have maps : ((cs ++ [new]).set h c').map (fun c => key (ChunkTable.ask c)) =
        cs.map (fun c => key (ChunkTable.ask c)) ++ [key (ChunkTable.ask r)] := by
      rw [List.map_set,List.map_append,List.map_singleton,same,same']
      apply set_same
      simp [List.getElem?_append_left (show h < (cs.map (fun c => key (ChunkTable.ask c))).length by
        simpa using (List.getElem?_eq_some_iff.mp here).1),here]
    rw [maps,dups_snoc,ite_eq_left (List.mem_map.mpr ⟨r,List.mem_of_getElem? there,rfl⟩)]
  · intro e me d hd
    obtain ⟨j,b,hb,a,_,is⟩ := old hd
    obtain rfl := is (inside e me)
    rw [show d.first_flags = b.first_flags from congrArg Ask.flags a]
    exact m.alike e me b hb
  · intro all i d hd
    obtain ⟨j,b,hb,a,w,_⟩ := old hd
    rw [w,show d.first_flags = b.first_flags from congrArg Ask.flags a]
    exact m.clean all j b hb

/-- A section joins a run. -/
theorem marks_settle {look : lookup.ChunkLookup} {cs : List Chunk} {log : List Entry} (m : Marks look cs log) (e : Entry) {r t : Chunk}
    (here : cs[e.run]? = some r) (like : Like look r t) (own : Joins look r e.ask) (flags : t.first_flags = r.first_flags)
    (kind : t.sh_type = merged look.lld r.sh_type e.ask.kind) (wx : t.wx.bv = r.wx.bv ||| e.wx.bv)
    (one : tls e.ask.flags = tls r.first_flags) :
    Marks look (cs.set e.run t) (log ++ [e]) := by
  have last_ : e ∈ log ++ [e] := by simp
  have at_ : ∀ {i d}, (cs.set e.run t)[i]? = some d → (i = e.run ∧ d = t) ∨ i ≠ e.run ∧ cs[i]? = some d := by
    intro i d hd
    rw [List.getElem?_set] at hd
    split at hd
    · rename_i h; simp at hd; exact .inl ⟨h.symm,hd.2.symm⟩
    · rename_i h; exact .inr ⟨fun x => h x.symm,hd⟩
  have more : Covers t.wx r.wx := fun i h => by rw [wx,BitVec.getLsbD_or,h]; rfl
  have mine : Covers t.wx e.wx := fun i h => by rw [wx,BitVec.getLsbD_or,h]; simp
  have empty : t.sh_type = nobits → r.sh_type = nobits ∧ e.ask.kind = nobits := by
    rw [kind]; unfold merged
    split
    · rename_i s; intro h; exact ⟨h,s ▸ h⟩
    · split
      · intro h; cases h
      · split
        · intro h; exact ⟨by assumption,h⟩
        · intro h; contradiction
  have self : Joins look t e.ask := (like.joins _).mpr own
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x mx d hd
    rcases at_ hd with ⟨eq,rfl⟩ | ⟨ne,hd⟩
    · rcases List.mem_append.mp mx with mx | mx
      · obtain ⟨a,b⟩ := m.given x mx r (eq ▸ here)
        exact ⟨fun i h => more i (a i h),fun h => b (empty h).1⟩
      · obtain rfl := List.mem_singleton.mp mx
        exact ⟨mine,fun h => (empty h).2⟩
    · rcases List.mem_append.mp mx with mx | mx
      · exact m.given x mx d hd
      · obtain rfl := List.mem_singleton.mp mx
        exact absurd rfl ne
  · intro i d hd
    rcases at_ hd with ⟨_,rfl⟩ | ⟨_,hd⟩
    · obtain ⟨x,mx,f,c⟩ := m.first _ r here
      exact ⟨x,by simp [mx],f.trans flags.symm,fun i h => more i (c i h)⟩
    · obtain ⟨x,mx,rest⟩ := m.first i d hd; exact ⟨x,by simp [mx],rest⟩
  · intro i d hd b hb
    rcases at_ hd with ⟨_,rfl⟩ | ⟨_,hd⟩
    · rw [wx,BitVec.getLsbD_or,Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · obtain ⟨x,mx,j,h⟩ := m.asked _ r here b hb
        exact ⟨x,by simp [mx],(like.joins _).mpr j,h⟩
      · exact ⟨e,last_,self,hb⟩
    · obtain ⟨x,mx,rest⟩ := m.asked i d hd b hb; exact ⟨x,by simp [mx],rest⟩
  · intro i d hd s
    rcases at_ hd with ⟨_,rfl⟩ | ⟨_,hd⟩
    · by_cases old : r.sh_type = nobits
      · refine ⟨e,last_,self,fun h => s ?_⟩
        rw [kind,old,h]; simp [merged]
      · obtain ⟨x,mx,j,h⟩ := m.stored _ r here old
        exact ⟨x,by simp [mx],(like.joins _).mpr j,h⟩
    · obtain ⟨x,mx,rest⟩ := m.stored i d hd s; exact ⟨x,by simp [mx],rest⟩
  · intro K same_ key ok_
    have old := m.seen K same_ key ok_
    have one : key (ChunkTable.ask t) = key (ChunkTable.ask r) := ok_ _ _ (joined (joins_self look t) ((like.joins _).mpr (joins_self look r)))
    have two : key e.ask = key (ChunkTable.ask r) := ok_ _ _ (joined own (joins_self look r))
    have maps : (cs.set e.run t).map (fun c => key (ChunkTable.ask c)) = cs.map (fun c => key (ChunkTable.ask c)) := by
      rw [List.map_set,one]
      apply set_same
      simp [here]
    have among : key e.ask ∈ log.map (key ·.ask) := by
      rw [← List.mem_eraseDups,← old,List.mem_eraseDups,two]
      exact List.mem_map.mpr ⟨r,List.mem_of_getElem? here,rfl⟩
    rw [maps,old,List.map_append,List.map_singleton,dups_snoc,ite_eq_left among]
  · intro x mx d hd
    rcases at_ hd with ⟨eq,rfl⟩ | ⟨ne,hd⟩
    · rw [flags]
      rcases List.mem_append.mp mx with mx | mx
      · exact m.alike x mx r (eq ▸ here)
      · obtain rfl := List.mem_singleton.mp mx; exact one
    · rcases List.mem_append.mp mx with mx | mx
      · exact m.alike x mx d hd
      · obtain rfl := List.mem_singleton.mp mx; exact absurd rfl ne
  · intro all i d hd
    have old := m.clean fun x mx => all x (by simp [mx])
    rcases at_ hd with ⟨_,rfl⟩ | ⟨_,hd⟩
    · have mine := (all e last_).trans one
      have before_ := old _ r here
      unfold tls at mine before_ ⊢
      rw [flags,wx,BitVec.and_comm,BitVec.and_or_distrib_left,BitVec.and_comm _ r.wx.bv,BitVec.and_comm _ e.wx.bv,mine,before_,BitVec.or_self]
    · exact old i d hd

end ChunkPlaces
