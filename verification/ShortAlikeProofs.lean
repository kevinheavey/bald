import ShortUnwindProofs
import ShortRelocProofs

/-! The Lean linker and the short description find the same unwind records in an object file. -/
namespace Short
open SystemLink (View Key Place)
open Relr

/-- The record at `u` as the Lean linker reads it, apart from its relocations. -/
structure At (b : ByteArray) (r : SystemLink.Frames.Record) : Prop where
  size : r.size = 4+num b r.start 4
  long : 8 ≤ r.size ∧ r.start+r.size ≤ b.size
  cie : r.cie = if num b (r.start+4) 4 = 0 then none else some (r.start+4-num b (r.start+4) 4)
  low : num b (r.start+4) 4 ≤ r.start+4
  relocs : ∀ s ∈ r.relocs.toList, r.start+8 ≤ s.offset ∧ s.offset < r.start+r.size

/-- What is known of the records so far, when the Lean linker has read up to `p` and used the first `next` relocations. -/
structure Sofar (d : SystemLink.Contribution) (out : Array SystemLink.Frames.Record) (p next : Nat) : Prop where
  inside : p ≤ d.data.size
  each : ∀ r ∈ out, At d.data r ∧ r.start+r.size ≤ p
  order : out.toList.Pairwise fun r t => r.start+r.size ≤ t.start
  used : next ≤ d.relocs.size ∧ ∀ i < next, ∃ r ∈ out, d.relocs[i]! ∈ r.relocs
  own : ∀ r ∈ out, ∀ s ∈ r.relocs, s ∈ d.relocs
  chain : Chain d.data 0 (out.toList.map (·.start)) p

theorem relocsIn_spec {d : SystemLink.Contribution} {first stop : Nat} : ∀ {left next m : Nat} {acc rs : Array SystemLink.Reloc}, d.relocs.size-next ≤ left →
    next ≤ d.relocs.size → SystemLink.Frames.relocsIn d first stop next acc = .ok (rs,m) →
    next ≤ m ∧ m ≤ d.relocs.size ∧ (∀ s ∈ acc, s ∈ rs) ∧ (∀ i, next ≤ i → i < m → d.relocs[i]! ∈ rs) ∧
      ∀ t ∈ rs, t ∈ acc ∨ t ∈ d.relocs ∧ first ≤ t.offset ∧ t.offset < stop := by
  intro left
  induction left with
  | zero =>
    intro next m acc rs none_ le ok
    unfold SystemLink.Frames.relocsIn at ok
    rw [dite_eq_right (by omega)] at ok
    cases ok
    exact ⟨Nat.le_refl _,le,fun _ h => h,fun i a b => by omega,fun _ h => .inl h⟩
  | succ left ih =>
    intro next m acc rs enough le ok
    unfold SystemLink.Frames.relocsIn at ok
    split at ok
    · rename_i more
      obtain ⟨_,behind,ok⟩ := CoreLink.bind_ok.mp ok
      have behind := of_decide_eq_true (CoreLink.require_ok.mp behind)
      obtain ⟨h1,h2,h3,h4,h5⟩ := ih (by omega) more.1 ok
      refine ⟨by omega,h2,fun s ms => h3 s (Array.mem_push_of_mem _ ms),fun i a b => ?_,fun t mt => ?_⟩
      · by_cases e : i = next
        · subst e; exact h3 _ Array.mem_push_self
        · exact h4 i (by omega) b
      · rcases h5 t mt with mt | h
        · rcases Array.mem_push.mp mt with mt | rfl
          · exact .inl mt
          · exact .inr ⟨by rw [getElem!_pos d.relocs next more.1]; exact Array.getElem_mem _,behind,more.2⟩
        · exact .inr h
    · cases ok
      exact ⟨Nat.le_refl _,le,fun _ h => h,fun i a b => by omega,fun _ h => .inl h⟩

theorem ordered_spec {d : SystemLink.Contribution} : ∀ {left low next : Nat}, d.relocs.size-next ≤ left → SystemLink.Frames.ordered d low next = true →
    ∀ i, next ≤ i → i < d.relocs.size → low ≤ d.relocs[i]!.offset := by
  intro left
  induction left with
  | zero => intro low next none_ _ i a b; omega
  | succ left ih =>
    intro low next enough ok i a b
    unfold SystemLink.Frames.ordered at ok
    rw [dite_eq_left (by omega),Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases e : i = next
    · subst e; exact ok.1
    · exact Nat.le_trans ok.1 (ih (by omega) ok.2 i (by omega) b)

theorem from_spec {d : SystemLink.Contribution} : ∀ {left p next : Nat} {out rs : Array SystemLink.Frames.Record}, d.data.size-p ≤ left → Sofar d out p next →
    SystemLink.Frames.recordsFrom d .x86 p next out = .ok rs →
    ∃ q m, Sofar d rs q m ∧ (num d.data q 4 = 0 ∧ q+4 ≤ d.data.size ∨ d.data.size ≤ q) ∧ ∀ i, m ≤ i → i < d.relocs.size → q ≤ d.relocs[i]!.offset := by
  intro left
  induction left with
  | zero =>
    intro p next out rs none_ known ok
    unfold SystemLink.Frames.recordsFrom at ok
    rw [dite_eq_right (by omega)] at ok
    obtain ⟨_,all,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    have := beq_iff_eq.mp (CoreLink.require_ok.mp all)
    exact ⟨p,next,known,.inr (by omega),fun i a b => by omega⟩
  | succ left ih =>
    intro p next out rs enough known ok
    unfold SystemLink.Frames.recordsFrom at ok
    split at ok
    · dsimp only at ok
      simp only [machine_read] at ok
      obtain ⟨_,fits,ok⟩ := CoreLink.bind_ok.mp ok
      have fits := of_decide_eq_true (CoreLink.require_ok.mp fits)
      split at ok
      · rename_i zero
        obtain ⟨_,sorted,ok⟩ := CoreLink.bind_ok.mp ok
        cases ok
        exact ⟨p,next,known,.inl ⟨beq_iff_eq.mp zero,fits⟩,ordered_spec (Nat.le_refl _) (CoreLink.require_ok.mp sorted)⟩
      · rename_i some_
        obtain ⟨_,shape,ok⟩ := CoreLink.bind_ok.mp ok
        obtain ⟨_,low,ok⟩ := CoreLink.bind_ok.mp ok
        obtain ⟨⟨acc,m⟩,inner,ok⟩ := CoreLink.bind_ok.mp ok
        have shape := CoreLink.require_ok.mp shape
        have low := of_decide_eq_true (CoreLink.require_ok.mp low)
        simp only [Bool.and_eq_true,decide_eq_true_eq] at shape
        obtain ⟨g1,g2,_,g3,g4⟩ := relocsIn_spec (Nat.le_refl _) known.used.1 inner
        have g4 : ∀ t ∈ acc, t ∈ d.relocs ∧ p+8 ≤ t.offset ∧ t.offset < p+4+num d.data p 4 := fun t mt => by
          rcases g4 t mt with h | h
          · simp at h
          · exact h
        dsimp only at ok
        refine ih (by omega) ⟨by omega,fun r mr => ?_,?_,⟨g2,fun i lt => ?_⟩,fun r mr => ?_,?_⟩ ok
        · rcases Array.mem_push.mp mr with mr | rfl
          · exact ⟨(known.each r mr).1,Nat.le_trans (known.each r mr).2 (by omega)⟩
          · refine ⟨⟨rfl,by dsimp only; omega,?_,low,fun s ms => ?_⟩,by dsimp only; omega⟩
            · dsimp only
              split <;> rename_i h
              · rw [ite_eq_left (beq_iff_eq.mp h)]
              · rw [ite_eq_right (by simpa using h)]
            · have := (g4 s (Array.mem_toList_iff.mp ms)).2
              dsimp only
              omega
        · rw [Array.toList_push,List.pairwise_append]
          refine ⟨known.order,List.pairwise_singleton _ _,fun r mr t mt => ?_⟩
          rw [List.mem_singleton.mp mt]
          exact (known.each r (Array.mem_toList_iff.mp mr)).2
        · by_cases old : i < next
          · obtain ⟨r,mr,h⟩ := known.used.2 i old
            exact ⟨r,Array.mem_push_of_mem _ mr,h⟩
          · exact ⟨_,Array.mem_push_self,g3 i (by omega) lt⟩
        · rcases Array.mem_push.mp mr with mr | rfl
          · exact known.own r mr
          · exact fun s ms => (g4 s ms).1
        · have some_ : num d.data p 4 ≠ 0 := by simpa using some_
          rw [Array.toList_push,List.map_append]
          exact known.chain.snoc some_
    · obtain ⟨_,all,ok⟩ := CoreLink.bind_ok.mp ok
      cases ok
      have := beq_iff_eq.mp (CoreLink.require_ok.mp all)
      exact ⟨p,next,known,.inr (by omega),fun i a b => by omega⟩

theorem records_spec {d : SystemLink.Contribution} {rs : Array SystemLink.Frames.Record} (ok : SystemLink.Frames.records d = .ok rs) :
    (∃ q m, Sofar d rs q m ∧ (num d.data q 4 = 0 ∧ q+4 ≤ d.data.size ∨ d.data.size ≤ q) ∧ ∀ i, m ≤ i → i < d.relocs.size → q ≤ d.relocs[i]!.offset) ∧
      ∀ r ∈ rs, ∀ a, r.cie = some a → ∃ t ∈ rs, t.start = a ∧ t.cie = none := by
  unfold SystemLink.Frames.records at ok
  obtain ⟨out,read,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,headers,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  constructor
  · exact from_spec (Nat.le_refl _) ⟨Nat.zero_le _,by simp,.nil,by simp,by simp,.nil⟩ read
  · intro r mr a cie
    rw [← Array.forIn_toList] at headers
    have := CoreLink.loop_ok (P := fun before (_ : PUnit) => ∀ r ∈ before, ∀ a, r.cie = some a → ∃ t ∈ rs, t.start = a ∧ t.cie = none) headers nofun
      fun before r after _ res _ known step => ?_
    · exact this r (Array.mem_toList_iff.mpr mr) a cie
    · split at step
      · rename_i a' cie'
        obtain ⟨_,found,step⟩ := CoreLink.bind_ok.mp step
        cases step
        refine ⟨_,rfl,fun r' mr' a e => ?_⟩
        rcases List.mem_append.mp mr' with mr' | mr'
        · exact known r' mr' a e
        · rw [List.mem_singleton.mp mr',cie'] at e
          cases e
          obtain ⟨t,mt,h⟩ := Array.any_eq_true'.mp (CoreLink.require_ok.mp found)
          simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
          exact ⟨t,mt,h⟩
      · rename_i no
        obtain ⟨_,_,step⟩ := CoreLink.bind_ok.mp step
        cases step
        refine ⟨_,rfl,fun r' mr' a e => ?_⟩
        rcases List.mem_append.mp mr' with mr' | mr'
        · exact known r' mr' a e
        · rw [List.mem_singleton.mp mr'] at e
          exact absurd e (no a)

namespace Chain
variable {b : ByteArray}

theorem cover {p q : Nat} {us : List Nat} (h : Chain b p us q) : ∀ i, p ≤ i → i < q → ∃ u ∈ us, u ≤ i ∧ i < u+4+num b u 4 := by
  induction h with
  | nil => intro i a b; omega
  | @cons p q us _ _ ih =>
    intro i low high
    by_cases here : i < p+4+num b p 4
    · exact ⟨p,List.mem_cons_self,low,here⟩
    · obtain ⟨u,mu,h⟩ := ih i (by omega) high
      exact ⟨u,List.mem_cons_of_mem _ mu,h⟩

theorem last {p q : Nat} {us : List Nat} (h : Chain b p us q) : p = q ∨ ∃ u ∈ us, q = u+4+num b u 4 := by
  induction h with
  | nil => exact .inl rfl
  | @cons p q us _ _ ih =>
    rcases ih with e | ⟨u,mu,e⟩
    · exact .inr ⟨p,List.mem_cons_self,e.symm⟩
    · exact .inr ⟨u,List.mem_cons_of_mem _ mu,e⟩

end Chain

/-- The record at `u` as the short description reads it. -/
def frameAt (b : ByteArray) (u : Nat) : Frame := ⟨u,u+4+num b u 4,if num b (u+4) 4 = 0 then none else some (u+4-num b (u+4) 4)⟩

theorem framesIn_chain {b e : ByteArray} {base : Nat} (same : ∀ u n, u+n ≤ e.size → num b (base+u) n = num e u n) {u z : Nat} {us : List Nat}
    (k : Chain e u us z) (inside : z ≤ e.size) (ends : num e z 4 = 0 ∨ e.size < z+4) (long : ∀ u ∈ us, 4 ≤ num e u 4 ∧ num e (u+4) 4 ≤ u+4) :
    ∀ fuel, e.size-u ≤ fuel → framesIn b base (base+e.size) fuel (base+u) = us.map (frameAt e) := by
  induction k with
  | @nil z =>
    intro fuel _
    cases fuel with
    | zero => rfl
    | succ fuel =>
      unfold framesIn
      dsimp only
      rw [ite_eq_left]
      · rfl
      · rcases ends with e' | e'
        · by_cases room : z+4 ≤ e.size
          · exact .inr (.inl (by rw [same _ _ room]; exact e'))
          · exact .inl (by omega)
        · exact .inl (by omega)
  | @cons p q us some_ k ih =>
    intro fuel enough
    have := k.le
    obtain ⟨l1,l2⟩ := long p List.mem_cons_self
    obtain ⟨fuel,rfl⟩ : ∃ n, fuel = n+1 := ⟨fuel-1,by omega⟩
    unfold framesIn
    dsimp only
    rw [same p 4 (by omega),ite_eq_right (by omega),Nat.add_assoc base p 4,same (p+4) 4 (by omega)]
    rw [show base+(p+4)+num e p 4 = base+(p+4+num e p 4) by omega,ih inside ends (fun u mu => long u (List.mem_cons_of_mem _ mu)) fuel (by omega),List.map_cons]
    congr 1
    unfold frameAt
    congr 1
    · omega
    · omega
    · split
      · rfl
      · congr 1; omega

theorem zero_bytes {b : ByteArray} {p : Nat} (zero : num b p 4 = 0) : ∀ i < 4, byte b (p+i) = 0 := by
  simp only [num,List.range,List.range.loop,List.foldr] at zero
  intro i lt
  match i,lt with
  | 0,_ | 1,_ | 2,_ | 3,_ => omega

/-- What compilers and assemblers make sure of in a section with unwind records. -/
structure Tidy (s : Section) (d : SystemLink.Contribution) : Prop where
  merges : s.merges = false
  stored : s.zeros = false
  writes : s.writes = false
  code : s.code = false
  threads : s.threads = false
  /-- They only store addresses and distances. -/
  codes : ∀ r ∈ d.relocs, r.code ∈ [1,2,10,24] ∧ 0 ≤ r.addend
  ascend : ∀ i j, i < j → j < d.relocs.size → d.relocs[i]!.offset < d.relocs[j]!.offset

/-- **Both read the same unwind records.** -/
theorem alike {o : Object} {s : Nat} {d : SystemLink.Contribution} {rs : Array SystemLink.Frames.Record} (same : Contents o s d)
    (named : o.sections[s]!.frames = true) (tidy : Tidy o.sections[s]! d) (ok : SystemLink.Frames.records d = .ok rs) : Alike o s d rs := by
  obtain ⟨⟨z,m,known,z_,late⟩,headers⟩ := records_spec ok
  have forward : o.sections[s]!.backwards = false := by
    unfold Section.frames at named
    unfold Section.backwards
    rw [beq_iff_eq.mp named]
    decide
  have length := same.length tidy.stored
  have bytes : ∀ u, u < d.data.size → byte o.bytes (o.sections[s]!.offset+u) = byte d.data u := by
    intro u lt
    rw [← byte_eq d.data,same.data tidy.stored u]
    unfold Object.byteAt Section.source
    dsimp only
    rw [ite_eq_left (by rw [← same.size]; omega),forward]
    rfl
  have nums : ∀ u n, u+n ≤ d.data.size → num o.bytes (o.sections[s]!.offset+u) n = num d.data u n := by
    intro u n fits
    unfold num
    have all : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) → xs.foldr (fun i v => byte o.bytes (o.sections[s]!.offset+u+i)+256*v) 0 = xs.foldr (fun i v => byte d.data (u+i)+256*v) 0 := by
      intro xs h
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        rw [List.foldr_cons,List.foldr_cons,ih fun i m => h i (List.mem_cons_of_mem _ m),Nat.add_assoc,bytes _ (by have := h i List.mem_cons_self; omega)]
    exact all _ fun i m => List.mem_range.mp m
  have k := known.chain
  generalize starts : rs.toList.map (·.start) = us at k
  have to_ : ∀ r ∈ rs, r.start ∈ us := fun r mr => by rw [← starts]; exact List.mem_map.mpr ⟨r,Array.mem_toList_iff.mpr mr,rfl⟩
  have of_ : ∀ u ∈ us, ∃ r ∈ rs, r.start = u := fun u mu => by
    rw [← starts] at mu
    obtain ⟨r,mr,e⟩ := List.mem_map.mp mu
    exact ⟨r,Array.mem_toList_iff.mp mr,e⟩
  have z_ : z ≤ d.data.size ∧ (num d.data z 4 = 0 ∨ d.data.size < z+4) := ⟨known.inside,by omega⟩
  have frames : o.sections[s]!.records o = us.map (frameAt d.data) := by
    unfold Section.records
    rw [ite_eq_left named,← same.size,← length]
    refine framesIn_chain nums k z_.1 z_.2 (fun u mu => ?_) _ (by omega)
    obtain ⟨r,mr,rfl⟩ := of_ u mu
    have a := (known.each r mr).1
    exact ⟨by have := a.long; have := a.size; omega,a.low⟩
  have matches_ : ∀ r ∈ rs, Matches r (frameAt d.data r.start) := fun r mr => by
    have a := (known.each r mr).1
    exact ⟨rfl,by unfold frameAt; dsimp only; rw [a.size]; omega,a.cie.symm⟩
  refine ⟨same,named,tidy.merges,tidy.stored,tidy.writes,tidy.code,forward,fun r mr => ?_,fun f mf => ?_,fun r mr => ?_,fun r mr cie j low high => ?_,
    ⟨z,?_,fun r mr => ?_,fun i lt => ?_⟩,fun r mr a cie => ?_,?_,fun t mt => ?_,fun r mr t mt => ?_,fun r mr => (tidy.codes r mr).1⟩
  · rw [frames]
    exact ⟨_,List.mem_map.mpr ⟨_,to_ r mr,rfl⟩,matches_ r mr⟩
  · rw [frames] at mf
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mf
    obtain ⟨r,mr,rfl⟩ := of_ u mu
    exact ⟨r,mr,matches_ r mr⟩
  · have a := (known.each r mr).1.long
    exact ⟨a.1,by omega⟩
  · have a := (known.each r mr).1.cie
    rw [cie] at a
    split at a
    · rename_i zero
      have := zero_bytes zero (j-4) (by omega)
      rw [byte_eq]
      rwa [show r.start+4+(j-4) = r.start+j by omega] at this
    · cases a
  · rcases k.last with e | ⟨u,mu,e⟩
    · exact .inl e.symm
    · obtain ⟨r,mr,rfl⟩ := of_ u mu
      exact .inr ⟨r,mr,by rw [(known.each r mr).1.size]; omega⟩
  · have := (k.inside _ (to_ r mr)).2.2
    have := (known.each r mr).1.size
    omega
  · obtain ⟨u,mu,h⟩ := k.cover i (Nat.zero_le _) lt
    obtain ⟨r,mr,rfl⟩ := of_ u mu
    exact ⟨r,mr,h.1,by rw [(known.each r mr).1.size]; omega⟩
  · obtain ⟨t,mt,h,_⟩ := headers r mr a cie
    exact ⟨t,mt,h⟩
  · intro r mr t mt
    obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem mr
    obtain ⟨j,hj,rfl⟩ := Array.getElem_of_mem mt
    have order := List.pairwise_iff_getElem.mp known.order
    rcases Nat.lt_trichotomy i j with lt | rfl | lt
    · exact .inr (.inl (order i j hi hj lt))
    · exact .inl rfl
    · exact .inr (.inr (order j i hj hi lt))
  · obtain ⟨i,lt,e⟩ := Array.getElem_of_mem mt
    by_cases used : i < m
    · obtain ⟨r,mr,h⟩ := known.used.2 i used
      rw [getElem!_pos d.relocs i lt,e] at h
      exact .inl ⟨r,mr,Array.mem_toList_iff.mpr h⟩
    · have := late i (by omega) lt
      rw [getElem!_pos d.relocs i lt,e] at this
      exact .inr fun r mr => Nat.le_trans (known.each r mr).2 this
  · exact ⟨known.own r mr t (Array.mem_toList_iff.mp mt),(known.each r mr).1.relocs t mt⟩

end Short
