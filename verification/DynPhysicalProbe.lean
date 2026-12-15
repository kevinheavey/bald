import DynFastProbe

/-! The production growth order starts at bucket zero. A wrapped
cluster can change the order of aligned copies. Prove safety and
completeness of lookup without assuming a fixed winner among them. -/
namespace Relr.Dynamic.Shard.Physical
open Pool Probe

def reserveZero (h : Tag) (t : Table) :=
  if (allRows t).length ≥ t.length * 2 / 3 then grow h 0 t else t

def Tracks (h : Tag) (t : Table) (s : Store) :=
  16 ≤ t.length ∧ (allRows t).length < t.length ∧
    ∃ order, Valid h t order ∧ ∀ r, r ∈ order ↔ r ∈ Probe.owners s

theorem rows {h t order} (v : Valid h t order) (r : Entry) :
    r ∈ allRows t ↔ r ∈ order := by
  let k := key h r
  have e := (v k).2
  have eq : r ∈ allRows (home k t) ↔ r ∈ order := by
    have a := congrArg (fun l => r ∈ l) e
    simpa [List.mem_filter,keep,k] using a
  have both := congrArg (fun u => r ∈ allRows u) (List.take_append_drop (k%t.length) t)
  simp only [allRows,List.filterMap_append,List.mem_append] at both
  simpa [home,turn,allRows,← both,or_comm] using eq

theorem rebuilt {h t s} (tr : Tracks h t s) :
    let u := reserveZero h t
    16 ≤ u.length ∧ (allRows u).length + 1 < u.length ∧
      ∃ order, Valid h u order ∧ ∀ r, r ∈ order ↔ r ∈ Probe.owners s := by
  obtain ⟨size,space,order,v,same⟩ := tr
  dsimp only [reserveZero]
  split
  · have cap : (blank (2*t.length)).length = 2*t.length := List.length_replicate _ _
    have zero : allRows (blank (2*t.length)) = [] := by
      generalize 2*t.length = n
      clear cap
      induction n with
      | zero => rfl
      | succ n ih => simp [blank,List.replicate_succ,allRows] at ih ⊢
    have room : (allRows (blank (2*t.length))).length + (allRows t).length ≤
        (blank (2*t.length)).length := by rw [zero,cap,List.length_nil]; omega
    obtain ⟨l,c,w⟩ := rebuild (fresh h _) _ room
    rw [zero,List.length_nil,Nat.zero_add] at c
    simp only [grow,turn,List.drop_zero,List.take_zero,List.append_nil]
    exact ⟨by omega,by omega,_,w,fun r => (rows v r).trans (same r)⟩
  · exact ⟨size,by omega,order,v,same⟩

/-- The guarded condition only needs to hold for owners in this input. -/
theorem selection {h g input t s} (sep : Fast.separated h g input)
    (tr : Tracks h t s) (past : ∀ r ∈ s.entries, r.fragment ∈ input)
    {x} (hx : x ∈ input) :
    ∃ order : List Entry, (∀ r, r ∈ order ↔ r ∈ Probe.owners s) ∧
      Fast.inspect h g t x = order.find? (accept x) := by
  obtain ⟨size,space,order,v,same⟩ := tr
  have old (r) (hr : r ∈ order) := List.mem_filter.mp ((same r).mp hr)
  have owned : Probe.owners ⟨s.data,order⟩ = order :=
    List.filter_eq_self.mpr (fun r hr => (old r hr).2)
  rw [← owned] at v
  have inv : Ready h t ⟨s.data,order⟩ := ⟨size,space,v⟩
  have good := Fast.safe sep inv (fun r hr => past _ (old r hr).1) hx
  exact ⟨order,same,((Fast.exact_iff h g t x).mp good).trans (first v x _ (by simp))⟩

theorem miss {h g input t s} (sep : Fast.separated h g input)
    (tr : Tracks h t s) (past : ∀ r ∈ s.entries, r.fragment ∈ input)
    {x} (hx : x ∈ input) :
    Fast.inspect h g t x = none ↔ ∀ r ∈ s.entries, ¬accept x r := by
  obtain ⟨order,same,found⟩ := selection sep tr past hx
  rw [found,List.find?_eq_none]
  constructor
  · intro absent r mem yes
    have own : r.owned := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp yes).1).1
    exact absent r ((same r).mpr (List.mem_filter.mpr ⟨mem,own⟩)) yes
  · intro absent r mem
    exact absent r (List.mem_filter.mp ((same r).mp mem)).1

def next (h g : Tag) (st : Table × Store) (x : Fragment) : Table × Store :=
  let (t,s) := st
  match Fast.inspect h g t x with
  | some r => (t,⟨s.data,s.entries ++ [⟨x,r.pos,false⟩]⟩)
  | none =>
    let data := s.data ++ pad s.data x.align
    let owner : Entry := ⟨x,data.length,true⟩
    (put h (reserveZero h t) owner,⟨data ++ x.bytes,s.entries ++ [owner]⟩)

theorem advance {h g input t s} (sep : Fast.separated h g input)
    (tr : Tracks h t s) (ok : Pool.sound s) (past : ∀ r ∈ s.entries, r.fragment ∈ input)
    {x} (hx : x ∈ input) :
    let (u,z) := next h g (t,s) x
    Tracks h u z ∧ Pool.sound z ∧ ∃ r, z.entries = s.entries ++ [r] ∧ r.fragment = x := by
  have extend {r : Entry} {suffix : List Nat} (a) (ha : a ∈ s.entries) :
      Pool.readable ⟨s.data ++ suffix,s.entries ++ [r]⟩ a := by
    obtain ⟨m,⟨l,b,k,d⟩,o,ho,own,pos,e⟩ := ok a ha
    exact ⟨m,⟨l,b ++ suffix,k,by simp [d]⟩,o,List.mem_append_left _ ho,own,pos,e⟩
  dsimp only [next]
  cases f : Fast.inspect h g t x with
  | some r =>
    obtain ⟨order,same,found⟩ := selection sep tr past hx
    rw [found] at f
    have hr := (List.mem_filter.mp ((same r).mp (List.mem_of_find?_eq_some f))).1
    obtain ⟨⟨own,m⟩,e⟩ := (show (r.owned = true ∧ r.pos % x.align = 0) ∧
        r.fragment.bytes = x.bytes by simpa [accept] using List.find?_some f)
    refine ⟨?_,?_,_,rfl,rfl⟩
    · obtain ⟨size,space,os,v,mem⟩ := tr
      refine ⟨size,space,os,v,?_⟩
      simpa [Probe.owners,List.filter_append] using mem
    · intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with old|rfl
      · simpa using extend (r := ⟨x,r.pos,false⟩) (suffix := []) a old
      · obtain ⟨l,b,k,d⟩ := (ok r hr).2.1
        exact ⟨m,⟨l,b,k,by simp [d,e]⟩,r,List.mem_append_left _ hr,own,rfl,e⟩
  | none =>
    let r : Entry := ⟨x,(s.data ++ pad s.data x.align).length,true⟩
    obtain ⟨size,room,order,v,same⟩ := rebuilt tr
    obtain ⟨l,c,w⟩ := Probe.insert v (by omega) r
    change Tracks h (put h (reserveZero h t) r) _ ∧ _
    refine ⟨⟨by omega,by omega,_,w,?_⟩,?_,_,rfl,rfl⟩
    · intro a
      simp only [List.mem_append,same,Probe.owners,List.filter_append]
      rfl
    · intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with old|rfl
      · simpa [List.append_assoc,r] using extend (r := r) (suffix := pad s.data x.align ++ x.bytes) a old
      · have pos : 0 < x.align := Nat.pow_pos (by decide)
        refine ⟨?_,⟨s.data ++ pad s.data x.align,[],rfl,by simp⟩,r,by simp [r],rfl,rfl,rfl⟩
        simp only [padded _ _ pos]
        exact (Place.aligned _ _ pos).2.1

theorem production {h g input} (sep : Fast.separated h g input)
    {cap : Nat} (initial : 16 ≤ cap) :
    let out := input.foldl (next h g) (blank cap,Pool.empty)
    Tracks h out.1 out.2 ∧ Pool.sound out.2 ∧ out.2.entries.map Entry.fragment = input := by
  have go (xs : List Fragment) (future : ∀ x ∈ xs, x ∈ input)
      (t : Table) (s : Store) (tr : Tracks h t s) (ok : Pool.sound s)
      (past : ∀ r ∈ s.entries, r.fragment ∈ input) :
      let out := xs.foldl (next h g) (t,s)
      Tracks h out.1 out.2 ∧ Pool.sound out.2 ∧
        out.2.entries.map Entry.fragment = s.entries.map Entry.fragment ++ xs := by
    induction xs generalizing t s with
    | nil => exact ⟨tr,ok,by simp⟩
    | cons x xs ih =>
      have hx := future x (by simp)
      obtain ⟨v,z,r,es,k⟩ := advance sep tr ok past hx
      change (next h g (t,s) x).2.entries = s.entries ++ [r] at es
      change Tracks h (next h g (t,s) x).1 (next h g (t,s) x).2 at v
      have mem : ∀ a ∈ (next h g (t,s) x).2.entries, a.fragment ∈ input := by
        simp only [es,List.mem_append,List.mem_singleton]
        rintro a (old|rfl)
        · exact past a old
        · exact k.symm ▸ hx
      obtain ⟨v',z',endEq⟩ := ih (fun y hy => future y (by simp [hy])) _ _ v z mem
      exact ⟨v',z',by simpa [es,k] using endEq⟩
  have inv : Ready h (blank cap) Pool.empty := Probe.ready initial h []
  exact go input (fun _ mem => mem) _ _
    ⟨inv.1,inv.2.1,_,inv.2.2,fun _ => Iff.rfl⟩ Pool.init (by simp [Pool.empty])

/-- A growth with no double collision changes which aligned copy wins. -/
def wrapped (stable : Bool) :=
  let h : Tag := fun _ => 15
  let g : Tag := fun b => b.headD 0
  let x : Fragment := ⟨[0,0,0],0,15,0⟩
  let batch := [x,{x with exp := 3}] ++
    (List.range 9).map (fun k => (⟨List.replicate 3 (k+1),0,15,k+1⟩ : Fragment))
  let action := if stable then Fast.direct h g else next h g
  let st := batch.foldl action (blank 16,⟨[0],[]⟩)
  ((Fast.inspect h g st.1 x).map Entry.pos,st.2.data.length)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem wrapped_priority : wrapped false = (some 8,38) ∧ wrapped true = (some 1,38) := by
  decide

end Relr.Dynamic.Shard.Physical
