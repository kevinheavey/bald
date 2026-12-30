import StoreGnu
import ImagePacking

/-! The contents of Bald's output sections in the words of the claim about the layout (`SystemLink.Stages.LayoutRooms`). Stream 83 proves that each
section holds its inputs packed one after the other (`StoreLink.Laid`). So they fit, don't overlap, and leave no gaps besides those for alignment. A later sort
gives the inputs of a section a new order, which is packed in the same way (`OffsetAssign`). -/
open Aeneas Aeneas.Std Result
namespace LayoutContents
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection)
open StoreInput StoreLink
open SystemLink.Stages (LayoutRoom Piece)
open SystemLink.Stages.LayoutRooms (Chain Packed)

theorem up_same {a : Nat} (pos : 0 < a) (n : Nat) : RunPacking.up a n = SystemLink.alignUp n a := by
  unfold RunPacking.up SystemLink.alignUp
  rw [ite_eq_right (by omega)]
  congr 2
  omega

/-- `piece` says of a stored input what the claim says of it. `at_` numbers the rooms. The inputs of a room start at `front`, behind what the linker puts there first. -/
structure Shows (at_ : Nat → Nat) (piece : Place → Piece) (m : Place) (front : Nat → Nat := fun _ => 0) : Prop where
  room : (piece m).room = at_ m.2.1
  offset : (piece m).offset = front (at_ m.2.1) + m.2.2
  size : (piece m).size = m.1.room.val
  align : (piece m).align = m.1.align.val

theorem up_shift {a d : Nat} (pos : 0 < a) (dvd : a ∣ d) (n : Nat) : SystemLink.alignUp (d+n) a = d + SystemLink.alignUp n a := by
  obtain ⟨e,rfl⟩ := dvd
  unfold SystemLink.alignUp
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show a*e+n+a-1 = n+a-1+a*e by omega,Nat.add_mul_div_left _ _ pos,Nat.add_mul,Nat.add_comm,Nat.mul_comm e a]

/-- Packing in the words of the claim, from `d` on. -/
theorem chain {at_ : Nat → Nat} {piece : Place → Piece} {front : Nat → Nat} {d : Nat} : ∀ (mine : List Place) (n stop : Nat),
    (∀ m ∈ mine, Shows at_ piece m front ∧ front (at_ m.2.1) = d ∧ m.1.align.val ∣ d) →
    (mine.map (·.2.2),stop) = RunPacking.pack n (mine.map (·.1.item)) → Chain (d+n) (mine.map piece) (d+stop)
  | [],n,stop,_,h => by
    simp only [List.map_nil,RunPacking.pack,Prod.mk.injEq,true_and] at h
    subst h; exact .nil _
  | m::mine,n,stop,all,h => by
    obtain ⟨s,rfl,dvd⟩ := all m (by simp)
    simp only [List.map_cons,RunPacking.pack,Prod.mk.injEq,List.cons.injEq] at h
    have e : m.2.2 = SystemLink.alignUp n m.1.align.val := by rw [h.1.1]; exact up_same m.1.power.pos n
    refine .cons (by rw [s.offset,s.align,up_shift m.1.power.pos dvd]; exact congrArg _ e) ?_
    rw [s.offset,s.size,Nat.add_assoc]
    refine chain mine _ stop (fun q mq => all q (by simp [mq])) ?_
    rw [Prod.mk.injEq]
    exact ⟨by rw [h.1.1]; exact h.1.2,by rw [h.1.1]; exact h.2⟩

/-- A section of the finished layout has what the binners stored there, in an order that a later step may have chosen. -/
structure Finished (at_ : Nat → Nat) (rooms : Array LayoutRoom) (last : OutSecs) (all : List Place) (mine : Nat → List Place) (front : Nat → Nat := fun _ => 0) : Prop where
  sorted : ∀ k, (all.filter (·.2.1 == k)).Perm (mine k)
  packed : ∀ (k : Nat) s, last.secs.val[k]? = some s → ∃ r, rooms[at_ k]? = some r ∧ ∃ stop, front (at_ k) + stop ≤ r.size ∧ ((mine k).map (·.2.2),stop) = RunPacking.pack 0 ((mine k).map (·.1.item))
  align : ∀ (k : Nat) s r, last.secs.val[k]? = some s → rooms[at_ k]? = some r → s.align.val ∣ r.align
  /-- What the linker puts first keeps the inputs aligned. -/
  start : ∀ (k : Nat) s, last.secs.val[k]? = some s → s.align.val ∣ front (at_ k)
  /-- Each section of the binners has a room of its own, and the other rooms have nothing from them. -/
  one : ∀ j k, j < last.secs.val.length → k < last.secs.val.length → at_ j = at_ k → j = k

/-- The alignment of a section is a multiple of that of each input. -/
theorem holds_align {kind : Item → Std.U32} {s : OutputSection} {mine : List Place} (h : Holds kind s mine) {a : Place} (ma : a ∈ mine) :
    a.1.align.val ∣ s.align.val := by
  have power {a b : Nat} (ha : ∃ i, a = 2^i) (hb : ∃ i, b = 2^i) : a ∣ max a b ∧ b ∣ max a b ∧ ∃ i, max a b = 2^i := by
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    rcases Nat.le_total i j with le | le
    · have := Nat.pow_le_pow_right (n := 2) (by decide) le
      rw [Nat.max_eq_right this]
      exact ⟨Nat.pow_dvd_pow 2 le,Nat.dvd_refl _,j,rfl⟩
    · have := Nat.pow_le_pow_right (n := 2) (by decide) le
      rw [Nat.max_eq_left this]
      exact ⟨Nat.dvd_refl _,Nat.pow_dvd_pow 2 le,i,rfl⟩
  have fold : ∀ (xs : List Nat) (n : Nat), (∃ i, n = 2^i) → (∀ x ∈ xs, ∃ i, x = 2^i) →
      n ∣ xs.foldl max n ∧ ∀ x ∈ xs, x ∣ xs.foldl max n := by
    intro xs
    induction xs with
    | nil => exact fun n _ _ => ⟨Nat.dvd_refl _,by simp⟩
    | cons x xs ih =>
      intro n hn all
      obtain ⟨a,b,c⟩ := power hn (all x (by simp))
      obtain ⟨d,e⟩ := ih (max n x) c fun y m => all y (by simp [m])
      exact ⟨Nat.dvd_trans a d,fun y m => by
        rcases List.mem_cons.mp m with rfl|m
        · exact Nat.dvd_trans b d
        · exact e y m⟩
  rw [h.align]
  exact (fold _ 1 ⟨0,rfl⟩ fun x m => by
    obtain ⟨p,-,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,-,e⟩ := p.1.power
    exact ⟨i,e⟩).2 _ (List.mem_map_of_mem ma)

/-- **The binners' sections are packed rooms.** -/
theorem packed {r : Lookup} {last : OutSecs} {all : List Place} (L : Laid r last all) {at_ : Nat → Nat} {rooms : Array LayoutRoom} {mine : Nat → List Place}
    {front : Nat → Nat} (F : Finished at_ rooms last all mine front) {piece : Place → Piece} (shows_ : ∀ m ∈ all, Shows at_ piece m front) :
    ∃ (mine' : Nat → List Piece) (front' : Nat → Nat), Packed rooms (all.map piece) mine' front' ∧
      ∀ k < last.secs.val.length, mine' (at_ k) = (mine k).map piece ∧ front' (at_ k) = front (at_ k) := by
  classical
  have low {m : Place} (h : m ∈ all) : m.2.1 < last.secs.val.length := by
    obtain ⟨-,s,at',-⟩ := L.inside m h
    exact (List.getElem?_eq_some_iff.mp at').1
  let mine' : Nat → List Piece := fun n => if h : ∃ k < last.secs.val.length, at_ k = n then (mine h.choose).map piece else []
  have eq : ∀ k < last.secs.val.length, mine' (at_ k) = (mine k).map piece := fun k lt => by
    have h : ∃ j < last.secs.val.length, at_ j = at_ k := ⟨k,lt,rfl⟩
    have := F.one _ _ h.choose_spec.1 lt h.choose_spec.2
    show (if h : ∃ j < last.secs.val.length, at_ j = at_ k then (mine h.choose).map piece else []) = _
    rw [dite_eq_left h,this]
  let front' : Nat → Nat := fun n => if ∃ k < last.secs.val.length, at_ k = n then front n else 0
  have eq' : ∀ k < last.secs.val.length, front' (at_ k) = front (at_ k) := fun k lt => ite_eq_left ⟨k,lt,rfl⟩
  have member {k : Nat} {m : Place} (h : m ∈ mine k) : m ∈ all ∧ m.2.1 = k := by
    have := List.mem_filter.mp ((F.sorted k).mem_iff.mpr h)
    simpa using this
  have rows (n : Nat) : ((all.map piece).filter (·.room == n)) = (all.filter fun m => at_ m.2.1 == n).map piece := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun m h => by simp [(shows_ m h).room]
  refine ⟨mine',front',⟨fun n => ?_,fun p mp => ?_,fun n r' is => ?_,fun p mp r' is => ?_⟩,fun k lt => ⟨eq k lt,eq' k lt⟩⟩
  · rw [rows]
    by_cases h : ∃ k < last.secs.val.length, at_ k = n
    · obtain ⟨k,lt,rfl⟩ := h
      rw [eq k lt]
      have : (all.filter fun m => at_ m.2.1 == at_ k) = all.filter (·.2.1 == k) := List.filter_congr fun m h => by
        by_cases e : m.2.1 = k
        · simp [e]
        · have no : at_ m.2.1 ≠ at_ k := fun x => e (F.one _ _ (low h) lt x)
          rw [beq_eq_false_iff_ne.mpr no,beq_eq_false_iff_ne.mpr e]
      rw [this]
      exact (F.sorted k).map piece
    · show List.Perm _ (if h : ∃ k < last.secs.val.length, at_ k = n then (mine h.choose).map piece else [])
      rw [dite_eq_right h,List.filter_eq_nil_iff.mpr]
      · exact .nil
      · intro m mm e
        exact h ⟨_,low mm,by simpa using e⟩
  · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mp
    obtain ⟨-,s,at',-⟩ := L.inside m mm
    obtain ⟨r',is,-⟩ := F.packed _ s at'
    exact ⟨r',by rw [(shows_ m mm).room]; exact is⟩
  · by_cases h : ∃ k < last.secs.val.length, at_ k = n
    · obtain ⟨k,lt,rfl⟩ := h
      rw [eq k lt,eq' k lt]
      obtain ⟨r'',is',stop,le,pack⟩ := F.packed k _ (List.getElem?_eq_getElem lt)
      obtain rfl := Option.some.inj (is.symm.trans is')
      refine ⟨_,le,chain (at_ := at_) (front := front) _ 0 stop (fun m h => ?_) pack⟩
      obtain ⟨ma,rfl⟩ := member h
      exact ⟨shows_ m ma,rfl,Nat.dvd_trans (holds_align (L.holds _ _ (List.getElem?_eq_getElem lt)) (List.mem_filter.mpr ⟨ma,by simp⟩)) (F.start _ _ (List.getElem?_eq_getElem lt))⟩
    · refine ⟨0,Nat.zero_le _,?_⟩
      show Chain (if ∃ k < last.secs.val.length, at_ k = n then front n else 0) (if h : ∃ k < last.secs.val.length, at_ k = n then (mine h.choose).map piece else []) 0
      rw [ite_eq_right h,dite_eq_right h]; exact .nil _
  · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mp
    have s := shows_ m mm
    obtain ⟨-,t,at',-⟩ := L.inside m mm
    rw [s.room] at is
    refine ⟨by rw [s.align]; exact Nat.ne_of_gt m.1.power.pos,?_⟩
    rw [s.align]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (holds_align (L.holds _ t at') (List.mem_filter.mpr ⟨mm,by simp⟩)) (F.align _ t r' at' is))

#print axioms packed
end LayoutContents
