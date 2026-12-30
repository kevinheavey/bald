import ImageStage
import ImagePlacesProofs

/-! Parts that a linker puts into its output sections one after the other, each at the next place with its alignment. This gives the conditions of the
layout about contents (`LayoutRooms`): places, overlaps, and tables without gaps. -/
namespace SystemLink.Stages.LayoutRooms

/-- The parts lie one after the other from `start` to `stop`. -/
inductive Chain : Nat → List Piece → Nat → Prop where
  | nil (n : Nat) : Chain n [] n
  | cons {n stop : Nat} {p : Piece} {ps : List Piece} : p.offset = alignUp n p.align → Chain (p.offset+p.size) ps stop → Chain n (p::ps) stop

theorem le_up (n a : Nat) : n ≤ alignUp n a := CoreLink.Layout.le_alignUp n a

theorem Chain.le {n stop : Nat} {ps : List Piece} (h : Chain n ps stop) : n ≤ stop := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons n stop p ps e _ ih =>
    have first : n ≤ p.offset := e.symm ▸ le_up n p.align
    exact Nat.le_trans first (Nat.le_trans (Nat.le_add_right ..) ih)

/-- Each part is behind the start and before the end. -/
theorem Chain.inside {n stop : Nat} {ps : List Piece} (h : Chain n ps stop) : ∀ p ∈ ps, n ≤ p.offset ∧ p.offset+p.size ≤ stop := by
  induction h with
  | nil => simp
  | @cons n stop p ps e rest ih =>
    intro q m
    have first : n ≤ p.offset := e.symm ▸ le_up n p.align
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨first,rest.le⟩
    · obtain ⟨lo,hi⟩ := ih q m
      exact ⟨Nat.le_trans first (Nat.le_trans (Nat.le_add_right ..) lo),hi⟩

/-- Each part ends before the next one starts. -/
theorem Chain.apart {n stop : Nat} {ps : List Piece} (h : Chain n ps stop) : ps.Pairwise fun p q => p.offset+p.size ≤ q.offset := by
  induction h with
  | nil => exact .nil
  | cons e rest ih => exact List.pairwise_cons.mpr ⟨fun q m => (rest.inside q m).1,ih⟩

theorem Chain.aligned {n stop : Nat} {ps : List Piece} (h : Chain n ps stop) : ∀ p ∈ ps, p.align ≠ 0 → p.offset % p.align = 0 := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    intro q m z
    rcases List.mem_cons.mp m with rfl|m
    · rw [e]; unfold alignUp; rw [ite_eq_right z]; exact Nat.mul_mod_left ..
    · exact ih q m z

/-- What the link stores in its rooms. `mine k` has the parts of room `k` in their order. They start at `front k`, behind what the linker puts first, such as copies of variables. -/
structure Packed (rooms : Array LayoutRoom) (ps : List Piece) (mine : Nat → List Piece) (front : Nat → Nat := fun _ => 0) : Prop where
  perm : ∀ k, (ps.filter (·.room == k)).Perm (mine k)
  /-- Each part has a room, with room for more behind the parts. -/
  homes : ∀ p ∈ ps, ∃ r, rooms[p.room]? = some r
  /-- They come one after the other. -/
  chain : ∀ k r, rooms[k]? = some r → ∃ stop ≤ r.size, Chain (front k) (mine k) stop
  /-- The alignment of a room covers those of its parts. -/
  align : ∀ p ∈ ps, ∀ r, rooms[p.room]? = some r → p.align ≠ 0 ∧ r.align % p.align = 0

variable {rooms : Array LayoutRoom} {ps : List Piece} {mine : Nat → List Piece} {front : Nat → Nat}

theorem Packed.member (h : Packed rooms ps mine front) {p : Piece} {k : Nat} : p ∈ mine k ↔ p ∈ ps ∧ p.room = k := by
  rw [← (h.perm k).mem_iff,List.mem_filter,beq_iff_eq]

theorem Packed.fits (h : Packed rooms ps mine front) : fits rooms ps = true := by
  refine List.all_eq_true.mpr fun p m => ?_
  obtain ⟨r,is⟩ := h.homes p m
  obtain ⟨stop,le,c⟩ := h.chain p.room r is
  have own := h.member.mpr ⟨m,rfl⟩
  obtain ⟨z,d⟩ := h.align p m r is
  have := c.inside p own
  simp only [is,Option.any_some,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨z,d⟩,c.aligned p own z⟩,Nat.le_trans this.2 le⟩

/-- The parts of a room as `row` finds them. -/
theorem Packed.row (h : Packed rooms ps mine front) {k : Nat} {r : LayoutRoom} (is : rooms[k]? = some r) :
    row ps k = (mine k).filter (·.size != 0) := by
  obtain ⟨stop,-,c⟩ := h.chain k r is
  unfold LayoutRooms.row
  have split : (ps.filter fun p => p.room == k && p.size != 0) = (ps.filter (·.room == k)).filter (·.size != 0) := by
    rw [List.filter_filter]; exact List.filter_congr fun p _ => Bool.and_comm _ _
  have perm : ((ps.filter fun p => p.room == k && p.size != 0).mergeSort fun p s => p.offset ≤ s.offset).Perm ((mine k).filter (·.size != 0)) := by
    refine (List.mergeSort_perm _ _).trans ?_
    rw [split]; exact (h.perm k).filter _
  have sorted := List.pairwise_mergeSort (le := fun p s : Piece => decide (p.offset ≤ s.offset))
    (fun _ _ _ h k => decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true k)))
    (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total ..) (ps.filter fun p => p.room == k && p.size != 0)
  have strict : ((mine k).filter (·.size != 0)).Pairwise fun p q => p.offset < q.offset := by
    rw [List.pairwise_filter]
    refine c.apart.imp fun {a b} h x y => ?_
    simp only [bne_iff_ne] at x
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero x)) h
  -- Two orders of the same parts by strictly growing offsets are one.
  refine perm.eq_of_pairwise (le := fun p q => p.offset ≤ q.offset) (fun a b ma mb h₁ h₂ => ?_) (sorted.imp of_decide_eq_true) (strict.imp Nat.le_of_lt)
  have ma := perm.subset ma
  obtain ⟨x,hx,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨y,hy,rfl⟩ := List.mem_iff_getElem.mp mb
  rcases Nat.lt_trichotomy x y with l|rfl|l
  · exact False.elim (Nat.not_lt_of_ge h₂ (List.pairwise_iff_getElem.mp strict x y hx hy l))
  · rfl
  · exact False.elim (Nat.not_lt_of_ge h₁ (List.pairwise_iff_getElem.mp strict y x hy hx l))

theorem Packed.separate (h : Packed rooms ps mine front) {es : List (Extra × Nat × Nat)} (own : ∀ e ∈ es, ∀ p ∈ ps, p.room = e.2.1 → p.offset+p.size ≤ e.2.2 ∨ e.2.2+e.1.size ≤ p.offset)
    (one : es.Pairwise fun d e => d.2.1 = e.2.1 → d.2.2+d.1.size ≤ e.2.2 ∨ e.2.2+e.1.size ≤ d.2.2) : separate rooms ps es = true := by
  refine List.all_eq_true.mpr fun k mk => LayoutImage.pairs_apart ?_
  have is := Array.getElem?_eq_getElem (List.mem_range.mp mk)
  obtain ⟨stop,-,c⟩ := h.chain k _ is
  rw [h.row is]
  refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
  · rw [List.pairwise_map]
    exact (c.apart.sublist List.filter_sublist).imp fun h => .inl h
  · rw [List.pairwise_filterMap]
    refine one.imp fun {d e} ne x ex y ey => ?_
    obtain ⟨d,m,o⟩ := d
    obtain ⟨e,n,o'⟩ := e
    simp only [Option.ite_none_right_eq_some,beq_iff_eq,Option.some.injEq] at ex ey
    obtain ⟨rfl,rfl⟩ := ex
    obtain ⟨same,rfl⟩ := ey
    exact (ne same.symm).imp_right .inl
  · intro x mx y my
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mx
    obtain ⟨⟨e,n,o⟩,me,ey⟩ := List.mem_filterMap.mp my
    simp only [Option.ite_none_right_eq_some,beq_iff_eq,Option.some.injEq] at ey
    have := h.member.mp (List.mem_filter.mp mp).1
    rw [← ey.2]
    exact (own _ me p this.1 (this.2.trans ey.1.symm)).imp_right .inl

/-- An empty part takes no place, not even for its alignment. -/
def calm : Nat → List Piece → Prop
  | _, [] => True
  | n, p::ps => (p.size = 0 → p.offset = n) ∧ calm (p.offset+p.size) ps

/-- So the others fill the room without gaps, except for alignment. -/
theorem Chain.fills {n stop : Nat} {ps : List Piece} (h : Chain n ps stop) (quiet : calm n ps) : fills (ps.filter (·.size != 0)) n stop = true := by
  induction h with
  | nil n => simp [LayoutRooms.fills]
  | @cons n stop p ps e _ ih =>
    have rest := ih quiet.2
    by_cases z : p.size = 0
    · have at_ := quiet.1 z
      rw [List.filter_cons_of_neg (by simp [z])]
      rwa [z,Nat.add_zero,at_] at rest
    · rw [List.filter_cons_of_pos (by simp [z])]
      unfold LayoutRooms.fills at rest ⊢
      rw [List.foldl_cons]
      have first : (do guard (p.offset == alignUp n p.align); return p.offset+p.size : Option Nat) = some (p.offset+p.size) := by
        simp [← e,guard]
      exact (congrArg (fun x => List.foldl _ x _ == some stop) first).trans rest

theorem up_idem {a n : Nat} (z : a ≠ 0) (h : n % a = 0) : alignUp n a = n := by
  unfold alignUp
  rw [ite_eq_right z]
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have pos := Nat.pos_of_ne_zero z
  rw [Nat.add_sub_assoc pos,Nat.mul_add_div pos,Nat.div_eq_of_lt (Nat.sub_lt pos (Nat.zero_lt_succ 0)),Nat.add_zero,Nat.mul_comm]

/-- That is so if all sizes are multiples of all alignments. -/
theorem Chain.even {a n stop : Nat} {ps : List Piece} (h : Chain n ps stop) (start : a ∣ n)
    (all : ∀ p ∈ ps, p.align ≠ 0 ∧ p.align ∣ a ∧ a ∣ p.size) : calm n ps := by
  induction h with
  | nil => trivial
  | @cons n stop p ps e _ ih =>
    obtain ⟨z,d,m⟩ := all p (by simp)
    have on := e.trans (up_idem z (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d start)))
    exact ⟨fun _ => on,ih (by rw [on]; exact Nat.dvd_add start m) fun q mq => all q (by simp [mq])⟩

/-- A room with one name for exactly the parts with that name. -/
theorem Packed.whole (h : Packed rooms ps mine front) {name : String} {holds : List Piece → LayoutRoom → Bool} {k : Nat} {r : LayoutRoom} (is : rooms[k]? = some r)
    (called : r.name = name) (single : (rooms.toList.filter (·.name == name)).length ≤ 1)
    (parts : ∀ p ∈ ps, p.size ≠ 0 → (outputName p.name = name ↔ p.room = k)) (good : (mine k).filter (·.size != 0) ≠ [] → holds ((mine k).filter (·.size != 0)) r = true) :
    whole rooms ps name holds = true := by
  unfold LayoutRooms.whole
  have own : (ps.filter fun p => p.size != 0 && outputName p.name == name) = ps.filter fun p => p.room == k && p.size != 0 :=
    List.filter_congr fun p m => by
      by_cases z : p.size = 0
      · simp [z]
      · have := parts p m z
        by_cases y : p.room = k
        · simp [y,this.mpr y]
        · have no : (outputName p.name == name) = false := by simpa using mt this.mp y
          rw [no,beq_eq_false_iff_ne.mpr y,Bool.and_false,Bool.false_and]
  simp only [own]
  cases e : ps.filter fun p => p.room == k && p.size != 0 with
  | nil => rfl
  | cons p l =>
    have mem : p ∈ ps.filter fun p => p.room == k && p.size != 0 := by rw [e]; simp
    have home : p.room = k := by have := (List.mem_filter.mp mem).2; simp at this; exact this.1
    simp only [home,Bool.and_eq_true,decide_eq_true_eq,is,Option.any_some,beq_iff_eq]
    refine ⟨⟨List.all_eq_true.mpr fun q mq => ?_,single⟩,called,?_⟩
    · rw [← e] at mq
      have := (List.mem_filter.mp mq).2; simp at this; simp [this.1]
    · have row_ : LayoutRooms.row ps k = (p::l).mergeSort fun p s => p.offset ≤ s.offset := by unfold LayoutRooms.row; rw [e]
      exact ⟨by rw [row_,List.length_mergeSort],by rw [h.row is]; exact good (by rw [← h.row is,row_]; intro e; have := congrArg List.length e; simp at this)⟩

/-- A room has the flags that its parts ask for, and is writable only for one of them. -/
structure Toned (ps : List Piece) (p : Piece) (r : LayoutRoom) : Prop where
  code : p.code = true → r.code = true
  zero : r.zero = true → p.zero = true
  thread : p.thread = r.thread
  note : p.note = true → r.note = true
  head : r.head = 0
  /-- When the room can change follows from its name, as for its parts. -/
  change : r.change = .never ∧ p.writes = false ∨ r.change = LayoutRooms.change {p.toLayoutPart with writes := true} ∧
    ∃ s ∈ ps, s.room = p.room ∧ outputName s.name = outputName p.name ∧ s.thread = p.thread ∧ s.writes = true

theorem change_same {p s : LayoutPart} (name_ : outputName s.name = outputName p.name) (thread : s.thread = p.thread) (w : s.writes = true) :
    change s = change {p with writes := true} := by
  unfold LayoutRooms.change
  simp only [name_,thread,w]

/-- **Each part is in a room of its kind.** -/
theorem alike_of (homes : ∀ p ∈ ps, p.size ≠ 0 → ∃ r, rooms[p.room]? = some r ∧ Toned ps p r) : alike rooms ps = true := by
  refine List.all_eq_true.mpr fun p m => ?_
  by_cases z : p.size = 0
  · simp [z]
  obtain ⟨r,is,t⟩ := homes p m z
  refine Bool.or_eq_true _ _ |>.mpr (.inr ?_)
  simp only [is,Option.any_some,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,t.thread⟩,?_⟩,?_⟩,t.head⟩
  · cases c : p.code
    · exact .inl rfl
    · exact .inr (t.code c)
  · cases c : r.zero
    · exact .inr rfl
    · exact .inl (t.zero c)
  · cases c : p.note
    · exact .inl rfl
    · exact .inr (t.note c)
  · rcases t.change with ⟨c,w⟩|⟨c,s,ms,room,name_,thread,w⟩
    · left; rw [c]; unfold LayoutRooms.change; simp [w]
    · cases w' : p.writes with
      | true => left; rw [c]; exact change_same rfl rfl w'
      | false =>
        right
        unfold drawn
        simp only [w',Bool.not_false,Bool.true_and]
        refine List.any_eq_true.mpr ⟨s,ms,?_⟩
        simp only [room,name_,w,change_same name_ thread w,c,beq_self_eq_true,Bool.and_self]

/-! ## Order -/

theorem inTurn_iff {before : Piece → Piece → Bool} : ∀ {l : List Piece}, inTurn before l = true ↔ l.Pairwise fun p q => before q p = false
  | [] => by simp [inTurn]
  | p::l => by
    unfold inTurn
    rw [Bool.and_eq_true,inTurn_iff,List.pairwise_cons,List.all_eq_true]
    simp only [Bool.not_eq_true']

/-- The parts of a room come in this order, apart from empty ones. -/
theorem inTurn_filter {before : Piece → Piece → Bool} {l : List Piece} (h : l.Pairwise fun p q => p.size ≠ 0 → q.size ≠ 0 → before q p = false) :
    inTurn before (l.filter (·.size != 0)) = true := by
  rw [inTurn_iff,List.pairwise_filter]
  exact h.imp fun h x y => h (by simpa using x) (by simpa using y)

/-- What a named room has to have for the program to find its parts. -/
structure Table (rooms : Array LayoutRoom) (ps : List Piece) (name : String) (k : Nat) (r : LayoutRoom) : Prop where
  room : rooms[k]? = some r
  called : r.name = name
  single : (rooms.toList.filter (·.name == name)).length ≤ 1
  parts : ∀ p ∈ ps, p.size ≠ 0 → (outputName p.name = name ↔ p.room = k)

/-- There are no parts with the name, or there is a room for exactly these. -/
def Kept (rooms : Array LayoutRoom) (ps : List Piece) (name : String) (good : Nat → LayoutRoom → Prop) : Prop :=
  (∀ p ∈ ps, p.size ≠ 0 → outputName p.name ≠ name) ∨ ∃ k r, Table rooms ps name k r ∧ good k r

theorem Packed.kept (h : Packed rooms ps mine front) {name : String} {holds : List Piece → LayoutRoom → Bool}
    (k : Kept rooms ps name fun k r => (mine k).filter (·.size != 0) ≠ [] → holds ((mine k).filter (·.size != 0)) r = true) : LayoutRooms.whole rooms ps name holds = true := by
  rcases k with none_|⟨k,r,t,good⟩
  · unfold LayoutRooms.whole
    have : (ps.filter fun p => p.size != 0 && outputName p.name == name) = [] := List.filter_eq_nil_iff.mpr fun p m => by
      by_cases z : p.size = 0
      · simp [z]
      · simp [none_ p m z]
    simp only [this]
  · exact h.whole t.room t.called t.single t.parts good

/-- Constructors before others of a higher number, and then in the order of the command. -/
def sooner (p s : Piece) : Bool := priority p.name < priority s.name ||
  priority p.name == priority s.name && (p.name == s.name || priority s.name == 65536) && ordered p s

/-- **Constructors**: the arrays are full, and in order. -/
theorem Packed.constructors (h : Packed rooms ps mine front) (all : ∀ name ∈ [".preinit_array",".init_array",".fini_array"],
    Kept rooms ps name fun k r => Chain 0 (mine k) r.size ∧ calm 0 (mine k) ∧ (mine k).Pairwise fun p q => p.size ≠ 0 → q.size ≠ 0 → sooner q p = false) :
    LayoutRooms.constructors rooms ps = true := by
  refine List.all_eq_true.mpr fun name m => h.kept ?_
  rcases all name m with none_|⟨k,r,t,c,q,o⟩
  · exact .inl none_
  · exact .inr ⟨k,r,t,fun _ => (Bool.and_eq_true _ _).mpr ⟨c.fills q,inTurn_filter o⟩⟩

/-- **Startup routines** come in the order of the command. -/
theorem Packed.routines (h : Packed rooms ps mine front) (all : ∀ name ∈ [".init",".fini"],
    Kept rooms ps name fun k _ => (mine k).Pairwise fun p q => p.size ≠ 0 → q.size ≠ 0 → ordered q p = false) : LayoutRooms.routines rooms ps = true := by
  refine List.all_eq_true.mpr fun name m => h.kept ?_
  rcases all name m with none_|⟨k,r,t,o⟩
  · exact .inl none_
  · exact .inr ⟨k,r,t,fun _ => inTurn_filter o⟩

/-! ## Tables that a program walks -/

theorem Chain.split {n stop : Nat} {a b : List Piece} (h : Chain n (a++b) stop) : ∃ m, Chain n a m ∧ Chain m b stop := by
  induction a generalizing n with
  | nil => exact ⟨n,.nil n,h⟩
  | cons p a ih =>
    cases h with
    | cons e rest =>
      obtain ⟨m,x,y⟩ := ih rest
      exact ⟨m,.cons e x,y⟩

/-- The parts from the first one on, which has its alignment, fill the place up to the end of the last one. -/
theorem Chain.run {n stop : Nat} {ps : List Piece} (h : Chain n ps stop) : LayoutRooms.fills ps n stop = true := by
  induction h with
  | nil n => simp [LayoutRooms.fills]
  | @cons n stop p ps e _ ih =>
    unfold LayoutRooms.fills at ih ⊢
    rw [List.foldl_cons]
    have first : (do guard (p.offset == alignUp n p.align); return p.offset+p.size : Option Nat) = some (p.offset+p.size) := by
      simp [← e,guard]
    exact (congrArg (fun x => List.foldl _ x _ == some stop) first).trans ih

theorem Chain.last {n stop : Nat} {ps : List Piece} (h : Chain n ps stop) : ∀ s, ps.getLast? = some s → stop = s.offset+s.size := by
  induction h with
  | nil => simp
  | @cons n stop p ps e rest ih =>
    intro s l
    cases ps with
    | nil => cases rest; simp at l; rw [l]
    | cons q ps => exact ih s (by rwa [List.getLast?_cons_cons] at l)

/-- **Tables of the startup files** lie together: a room has these parts, one after the other in the order of the link. -/
theorem Packed.walked (h : Packed rooms ps mine front) (all : ∀ name ∈ [".tm_clone_table",".ctors",".dtors",".jcr"],
    (∀ p ∈ ps, p.name ≠ name) ∨ ∃ k before after, (∃ r, rooms[k]? = some r) ∧ mine k = before ++ (ps.filter (·.name == name) ++ after)) :
    LayoutRooms.walked ps = true := by
  refine List.all_eq_true.mpr fun name m => ?_
  rcases all name m with none_|⟨k,before,after,⟨r,is⟩,e⟩
  · have : ps.filter (·.name == name) = [] := List.filter_eq_nil_iff.mpr fun p m => by simpa using none_ p m
    simp only [this]
  cases l : ps.filter (·.name == name) with
  | nil => rfl
  | cons p rest =>
    rw [l] at e
    obtain ⟨stop,-,c⟩ := h.chain k r is
    rw [e] at c
    obtain ⟨a,-,c⟩ := c.split
    obtain ⟨b,c,-⟩ := c.split
    have own : ∀ q ∈ p::rest, q ∈ ps ∧ q.room = k := fun q m => h.member.mp (by rw [e]; simp only [List.mem_append]; exact .inr (.inl m))
    have home := (own p (by simp)).2
    have z := (h.align p (own p (by simp)).1 r (home ▸ is)).1
    simp only [Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun q m => by simp [(own q m).2,home],?_⟩
    have at_ := c.aligned p (by simp) z
    have c' : Chain p.offset (p::rest) b := by
      cases c with
      | cons _ rest => exact .cons (up_idem z at_).symm rest
    have := c'.run
    cases s : (p::rest).getLast? with
    | none => simp at s
    | some s' =>
      rw [c'.last s' s] at this
      simpa using this

/-- A room with bytes has a part with bytes, if it has nothing else. -/
theorem Chain.idle {n stop : Nat} {ps : List Piece} (h : Chain n ps stop) (zero : n = 0) (none_ : ∀ p ∈ ps, p.size = 0) : stop = 0 := by
  induction h with
  | nil => exact zero
  | @cons n stop p ps e _ ih =>
    subst zero
    refine ih ?_ fun q m => none_ q (by simp [m])
    have : p.offset = 0 := by
      by_cases z : p.align = 0
      · simp [e,alignUp,z]
      · exact e.trans (up_idem z (Nat.zero_mod _))
    rw [this,none_ p (by simp)]

/-- What the linker adds has a room, and the room is of its kind. -/
structure Seat (q : Setting) (rooms : Array LayoutRoom) (e : Extra) (k offset : Nat) (r : LayoutRoom) : Prop where
  room : rooms[k]? = some r
  align : e.align ≠ 0 ∧ e.align ∣ r.align ∧ e.align ∣ offset
  size : offset+e.size ≤ r.size
  kind : e.size ≠ 0 → e.table.code = r.code ∧ (r.zero = true → e.table.zero = true) ∧ r.thread = false ∧ (e.table.note = true → r.note = true) ∧
    e.table.change q = r.change ∧ (r.head = 0 ∨ e.table.head q = r.head ∧ offset = 0)
  /-- A header leads to the whole room. -/
  whole : e.table.header.isSome = true → offset = 0 ∧ e.size = r.size

theorem seated_of {q : Setting} {es : List (Extra × Nat × Nat)} (all : ∀ e ∈ es, ∃ r, Seat q rooms e.1 e.2.1 e.2.2 r) : seated q rooms es = true := by
  refine List.all_eq_true.mpr fun (e,k,offset) m => ?_
  obtain ⟨r,s⟩ := all _ m
  simp only [s.room,Option.any_some,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨s.align.1,Nat.mod_eq_zero_of_dvd s.align.2.1⟩,Nat.mod_eq_zero_of_dvd s.align.2.2⟩,s.size⟩,?_⟩,?_⟩
  · by_cases z : e.size = 0
    · exact .inl z
    obtain ⟨a,b,c,d,f,g⟩ := s.kind z
    refine .inr ⟨⟨⟨⟨⟨a,?_⟩,by rw [c]; rfl⟩,?_⟩,f⟩,g⟩
    · cases h : r.zero
      · exact .inr rfl
      · exact .inl (b h)
    · cases h : e.table.note
      · exact .inl rfl
      · exact .inr (d h)
  · cases h : e.table.header with
    | none => exact .inl rfl
    | some _ => exact .inr (s.whole (by rw [h]; rfl))

/-- What the binners, the sort of constructors and the linker's own sections give, for the contents of all rooms. -/
structure Stored (q : Setting) (rooms : Array LayoutRoom) (ps : List Piece) (es : List (Extra × Nat × Nat)) (mine : Nat → List Piece) (front : Nat → Nat := fun _ => 0) : Prop where
  packed : Packed rooms ps mine front
  toned : ∀ p ∈ ps, p.size ≠ 0 → ∃ r, rooms[p.room]? = some r ∧ Toned ps p r
  seats : ∀ e ∈ es, ∃ r, Seat q rooms e.1 e.2.1 e.2.2 r
  /-- Most slots and tables have a room for themselves. GNU ld and Bald put copies before the inputs of their room, one after the other, and LLD puts them behind. -/
  own : ∀ e ∈ es, ∀ p ∈ ps, p.room = e.2.1 → p.offset+p.size ≤ e.2.2 ∨ e.2.2+e.1.size ≤ p.offset
  one : es.Pairwise fun d e => d.2.1 = e.2.1 → d.2.2+d.1.size ≤ e.2.2 ∨ e.2.2+e.1.size ≤ d.2.2
  sorted : ∀ name ∈ [".preinit_array",".init_array",".fini_array"],
    Kept rooms ps name fun k r => Chain 0 (mine k) r.size ∧ calm 0 (mine k) ∧ (mine k).Pairwise fun p q => p.size ≠ 0 → q.size ≠ 0 → sooner q p = false
  startup : ∀ name ∈ [".init",".fini"], Kept rooms ps name fun k _ => (mine k).Pairwise fun p q => p.size ≠ 0 → q.size ≠ 0 → ordered q p = false
  tables : ∀ name ∈ [".tm_clone_table",".ctors",".dtors",".jcr"],
    (∀ p ∈ ps, p.name ≠ name) ∨ ∃ k before after, (∃ r, rooms[k]? = some r) ∧ mine k = before ++ (ps.filter (·.name == name) ++ after)

/-- **The contents of the rooms** are right. -/
theorem Stored.parts {q : Setting} {es : List (Extra × Nat × Nat)} (h : Stored q rooms ps es mine front) : ∀ c ∈ LayoutRooms.parts q rooms ps es, c.2 = true := by
  unfold LayoutRooms.parts
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨h.packed.fits,alike_of h.toned,seated_of h.seats,h.packed.separate h.own h.one,h.packed.constructors h.sorted,h.packed.routines h.startup,
    h.packed.walked h.tables⟩

#print axioms Stored.parts

end SystemLink.Stages.LayoutRooms

namespace SystemLink.Stages.LayoutResult
open LayoutRooms
variable {l : LayoutResult} {mine : Nat → List Piece} {front : Nat → Nat}

/-- What the rooms that C can name need. A room with merged constants can also have parts, but nobody walks it. -/
structure Named (l : LayoutResult) (mine : Nat → List Piece) (k : Nat) (r : LayoutRoom) : Prop where
  chain : Chain 0 (mine k) r.size
  quiet : calm 0 (mine k)
  place : ∃ p, l.image.places[k]? = some p ∧ p.size = r.size
  /-- The order of the command, or that of the sections that they describe. -/
  order : ((mine k).any (fun s => s.size != 0 && (l.owner s).isSome) = false ∧
      (mine k).Pairwise fun p q => p.size ≠ 0 → q.size ≠ 0 → ordered q p = false) ∨
    let row := (mine k).filter (·.size != 0)
    row.any (fun s => (l.owner s).isSome) = true ∧ ∀ e ∈ row.zip (row.drop 1), (l.owner e.1).getD 0 ≤ (l.owner e.2).getD (2^64)

/-- **Section ranges**: `__start_x` and `__stop_x` enclose the parts that C puts into `x`, in order. -/
theorem ranges_of (h : Packed l.rooms l.pieces mine front)
    (all : ∀ p ∈ l.pieces, p.size ≠ 0 → spoken (outputName p.name) = true →
      ∃ k r, LayoutRooms.Table l.rooms l.pieces (outputName p.name) k r ∧ (r.pool = true ∨ Named l mine k r))
    (rest : ∀ (k : Nat) r p, (l.image.all l.rooms)[k]? = some (r,p) → p.size ≠ 0 → r.pool = false → spoken r.name = true →
      Chain 0 (mine k) p.size ∧ ∀ s ∈ mine k, outputName s.name = r.name) : l.ranges = true := by
  unfold LayoutResult.ranges
  rw [Bool.and_eq_true]
  constructor
  · refine List.all_eq_true.mpr fun name m => h.kept ?_
    have m := List.mem_eraseDups.mp m
    obtain ⟨-,sp⟩ := List.mem_filter.mp m
    rcases Classical.em (∃ p ∈ l.pieces, p.size ≠ 0 ∧ outputName p.name = name) with ⟨p,mp,z,rfl⟩|none_
    case inr => exact .inl fun p mp z e => none_ ⟨p,mp,z,e⟩
    obtain ⟨k,r,t,good⟩ := all p mp z sp
    refine .inr ⟨k,r,t,fun full => ?_⟩
    rcases good with pool|n
    · rw [pool]; rfl
    refine Bool.or_eq_true _ _ |>.mpr (.inr ?_)
    obtain ⟨pl,is,size⟩ := n.place
    cases row : (mine k).filter (·.size != 0) with
    | nil => exact absurd row full
    | cons s rest =>
      have home : s.room = k := (h.member.mp (List.mem_filter.mp (by rw [row]; simp : s ∈ (mine k).filter (·.size != 0))).1).2
      simp only [List.head?_cons,Option.bind_some,home,is,Option.any_some,Bool.and_eq_true]
      rw [← row]
      refine ⟨by rw [size]; exact n.chain.fills n.quiet,?_⟩
      rcases n.order with ⟨none_,o⟩|⟨some_,o⟩
      · rw [List.any_filter,none_]
        exact inTurn_filter o
      · rw [some_]
        exact List.all_eq_true.mpr fun e me => decide_eq_true (o e me)
  · refine List.all_eq_true.mpr fun (r,p) m => ?_
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp m
    by_cases z : p.size = 0
    · simp [z]
    cases po : r.pool with
    | true => simp [po]
    | false =>
      cases sp : spoken r.name with
      | false => simp [sp]
      | true =>
        obtain ⟨c,own⟩ := rest k r p at_ z po sp
        have : ∃ s ∈ mine k, s.size ≠ 0 := Classical.byContradiction fun no => z (c.idle rfl fun s ms => Classical.byContradiction fun n => no ⟨s,ms,n⟩)
        obtain ⟨s,ms,n⟩ := this
        refine Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨s,(h.member.mp ms).1,?_⟩))
        simp [n,own s ms]

#print axioms ranges_of
end SystemLink.Stages.LayoutResult
#print axioms SystemLink.Stages.LayoutRooms.Packed.walked
#print axioms SystemLink.Stages.LayoutRooms.seated_of
