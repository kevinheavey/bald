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

/-- An input where the binners stored it, with what the claim says of it. The claim has its final offset, which a sort can change. Two objects can both have an empty
`.data`, which the binners store at the same place, so the piece is not a function of the place. -/
abbrev Row := Place × Piece

/-- The claim says this of the stored input. `at_` numbers the rooms. -/
structure Shows (at_ : Nat → Nat) (m : Row) : Prop where
  room : m.2.room = at_ m.1.2.1
  size : m.2.size = m.1.1.room.val
  align : m.2.align = m.1.1.align.val

theorem up_shift {a d : Nat} (pos : 0 < a) (dvd : a ∣ d) (n : Nat) : SystemLink.alignUp (d+n) a = d + SystemLink.alignUp n a := by
  obtain ⟨e,rfl⟩ := dvd
  unfold SystemLink.alignUp
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show a*e+n+a-1 = n+a-1+a*e by omega,Nat.add_mul_div_left _ _ pos,Nat.add_mul,Nat.add_comm,Nat.mul_comm e a]

/-- The pieces have the offsets that packing gives them in this order, from `d` on. -/
def Stands (d stop : Nat) (mine : List Row) : Prop :=
  ∃ offsets, (offsets,stop) = RunPacking.pack 0 (mine.map (·.1.1.item)) ∧ mine.map (·.2.offset) = offsets.map (d + ·)

/-- Packing in the words of the claim, from `d` on. -/
theorem chain {at_ : Nat → Nat} {d : Nat} : ∀ (mine : List Row) (offsets : List Nat) (n stop : Nat),
    (∀ m ∈ mine, Shows at_ m ∧ m.1.1.align.val ∣ d) → (offsets,stop) = RunPacking.pack n (mine.map (·.1.1.item)) →
    mine.map (·.2.offset) = offsets.map (d + ·) → Chain (d+n) (mine.map (·.2)) (d+stop)
  | [],offsets,n,stop,_,h,_ => by
    simp only [List.map_nil,RunPacking.pack,Prod.mk.injEq] at h
    obtain ⟨-,rfl⟩ := h; exact .nil _
  | m::mine,offsets,n,stop,all,h,o => by
    obtain ⟨s,dvd⟩ := all m (by simp)
    simp only [List.map_cons,RunPacking.pack,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp only [List.map_cons,List.cons.injEq] at o
    have e : m.2.offset = d + SystemLink.alignUp n m.1.1.align.val := by rw [o.1]; exact congrArg _ (up_same m.1.1.power.pos n)
    refine .cons (by rw [s.align,up_shift m.1.1.power.pos dvd]; exact e) ?_
    rw [o.1,s.size,Nat.add_assoc]
    exact chain mine _ _ _ (fun q mq => all q (by simp [mq])) rfl o.2

/-- A section of the finished layout has what the binners stored there, in an order that a later step may have chosen. -/
structure Finished (at_ : Nat → Nat) (rooms : Array LayoutRoom) (last : OutSecs) (all : List Row) (mine : Nat → List Row) (front : Nat → Nat := fun _ => 0) : Prop where
  sorted : ∀ k, (all.filter (·.1.2.1 == k)).Perm (mine k)
  packed : ∀ (k : Nat) s, last.secs.val[k]? = some s → ∃ r, rooms[at_ k]? = some r ∧ ∃ stop, front (at_ k) + stop ≤ r.size ∧ Stands (front (at_ k)) stop (mine k)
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
theorem packed {r : Lookup} {last : OutSecs} {all : List Row} (L : Laid r last (all.map (·.1))) {at_ : Nat → Nat} {rooms : Array LayoutRoom} {mine : Nat → List Row}
    {front : Nat → Nat} (F : Finished at_ rooms last all mine front) (shows_ : ∀ m ∈ all, Shows at_ m) :
    ∃ (mine' : Nat → List Piece) (front' : Nat → Nat), Packed rooms (all.map (·.2)) mine' front' ∧
      ∀ k < last.secs.val.length, mine' (at_ k) = (mine k).map (·.2) ∧ front' (at_ k) = front (at_ k) := by
  classical
  have low {m : Row} (h : m ∈ all) : m.1.2.1 < last.secs.val.length := by
    obtain ⟨-,s,at',-⟩ := L.inside _ (List.mem_map_of_mem h)
    exact (List.getElem?_eq_some_iff.mp at').1
  let mine' : Nat → List Piece := fun n => if h : ∃ k < last.secs.val.length, at_ k = n then (mine h.choose).map (·.2) else []
  have eq : ∀ k < last.secs.val.length, mine' (at_ k) = (mine k).map (·.2) := fun k lt => by
    have h : ∃ j < last.secs.val.length, at_ j = at_ k := ⟨k,lt,rfl⟩
    have := F.one _ _ h.choose_spec.1 lt h.choose_spec.2
    show (if h : ∃ j < last.secs.val.length, at_ j = at_ k then (mine h.choose).map (·.2) else []) = _
    rw [dite_eq_left h,this]
  let front' : Nat → Nat := fun n => if ∃ k < last.secs.val.length, at_ k = n then front n else 0
  have eq' : ∀ k < last.secs.val.length, front' (at_ k) = front (at_ k) := fun k lt => ite_eq_left ⟨k,lt,rfl⟩
  have member {k : Nat} {m : Row} (h : m ∈ mine k) : m ∈ all ∧ m.1.2.1 = k := by
    have := List.mem_filter.mp ((F.sorted k).mem_iff.mpr h)
    simpa using this
  have rows (n : Nat) : ((all.map (·.2)).filter (·.room == n)) = (all.filter fun m => at_ m.1.2.1 == n).map (·.2) := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun m h => by simp [(shows_ m h).room]
  refine ⟨mine',front',⟨fun n => ?_,fun p mp => ?_,fun n r' is => ?_,fun p mp r' is => ?_⟩,fun k lt => ⟨eq k lt,eq' k lt⟩⟩
  · rw [rows]
    by_cases h : ∃ k < last.secs.val.length, at_ k = n
    · obtain ⟨k,lt,rfl⟩ := h
      rw [eq k lt]
      have : (all.filter fun m => at_ m.1.2.1 == at_ k) = all.filter (·.1.2.1 == k) := List.filter_congr fun m h => by
        by_cases e : m.1.2.1 = k
        · simp [e]
        · have no : at_ m.1.2.1 ≠ at_ k := fun x => e (F.one _ _ (low h) lt x)
          rw [beq_eq_false_iff_ne.mpr no,beq_eq_false_iff_ne.mpr e]
      rw [this]
      exact (F.sorted k).map (·.2)
    · show List.Perm _ (if h : ∃ k < last.secs.val.length, at_ k = n then (mine h.choose).map (·.2) else [])
      rw [dite_eq_right h,List.filter_eq_nil_iff.mpr]
      · exact .nil
      · intro m mm e
        exact h ⟨_,low mm,by simpa using e⟩
  · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mp
    obtain ⟨-,s,at',-⟩ := L.inside _ (List.mem_map_of_mem mm)
    obtain ⟨r',is,-⟩ := F.packed _ s at'
    exact ⟨r',by rw [(shows_ m mm).room]; exact is⟩
  · by_cases h : ∃ k < last.secs.val.length, at_ k = n
    · obtain ⟨k,lt,rfl⟩ := h
      rw [eq k lt,eq' k lt]
      obtain ⟨r'',is',stop,le,offsets,pack,o⟩ := F.packed k _ (List.getElem?_eq_getElem lt)
      obtain rfl := Option.some.inj (is.symm.trans is')
      refine ⟨_,le,chain (at_ := at_) _ offsets 0 stop (fun m h => ?_) pack o⟩
      obtain ⟨ma,rfl⟩ := member h
      exact ⟨shows_ m ma,Nat.dvd_trans (holds_align (L.holds _ _ (List.getElem?_eq_getElem lt)) (List.mem_filter.mpr ⟨List.mem_map_of_mem ma,by simp⟩)) (F.start _ _ (List.getElem?_eq_getElem lt))⟩
    · refine ⟨0,Nat.zero_le _,?_⟩
      show Chain (if ∃ k < last.secs.val.length, at_ k = n then front n else 0) (if h : ∃ k < last.secs.val.length, at_ k = n then (mine h.choose).map (·.2) else []) 0
      rw [ite_eq_right h,dite_eq_right h]; exact .nil _
  · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mp
    have s := shows_ m mm
    obtain ⟨-,t,at',-⟩ := L.inside _ (List.mem_map_of_mem mm)
    rw [s.room] at is
    refine ⟨by rw [s.align]; exact Nat.ne_of_gt m.1.1.power.pos,?_⟩
    rw [s.align]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (holds_align (L.holds _ t at') (List.mem_filter.mpr ⟨List.mem_map_of_mem mm,by simp⟩)) (F.align _ t r' at' is))

#print axioms packed
end LayoutContents
