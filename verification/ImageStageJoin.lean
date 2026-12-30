import ImageStageProofs
import SlotStage

/-! From the claim about the layout to the conditions of `Means` that the layout owes: `addresses`, `kept sections` (`keeps`), `overlaps`,
`section ranges`, `startup tables` and `entry point`. `ImageStageProofs` has `pages` and `program headers`. `LayoutInput.of` makes the input from what the
command selects, the sections that Bald keeps, and the slots and tables. `LayoutResult.base` has the addresses of the sections, as `Places` wants them. -/
namespace SystemLink.Stages
open Std Meaning Relr

/-! ## The input and the places -/

/-- Its contents stay together, and somebody can find them by the address of the section. -/
def whole (d : Contribution) : Bool := !Case.mergeable d && !Frames.named d

/-- The number of each section that gets a place. -/
def placed (p : Selection) (kept : Section → Bool) : List Nat := (List.range p.atoms.size).filter fun i =>
  kept (p.atoms[i]!.file,p.atoms[i]!.data.index) && whole (Slots.source p p.atoms[i]!)

def LayoutPart.of (p : Selection) (i : Nat) : LayoutPart :=
  let a := p.atoms[i]!
  let d := Slots.source p a
  {file := a.file,index := a.data.index,named := p.named.contains a.file,name := d.name,size := d.size,align := d.align,code := d.code,writes := d.writes
   zero := d.zero,thread := d.tls,note := d.kind == 7,owner := if d.flags &&& 0x80 != 0 then some d.link else none}

/-- An object that says nothing about the stack (`Case.silent`). -/
def silent (p : Selection) : Bool := p.link.source.files.any fun f => !f.path.startsWith "<" && !f.sections.any (·.name == ".note.GNU-stack")

def Setting.of (p : Selection) (still : Bool) : Setting :=
  {shared := p.options.kind == .shared,moves := p.options.kind != .exec,page := p.options.pageSize,relro := p.options.relro,now := p.options.now,still
   stack := if silent p && !p.options.execStack then none else some p.options.execStack}

/-- The slots and tables come from the stages for these. -/
def LayoutInput.of (p : Selection) (kept : Section → Bool) (still : Bool) (extras : List Extra) (names : List String) : LayoutInput :=
  {setting := .of p still,parts := (placed p kept).map (.of p),extras,names}

/-- The sections with their numbers and addresses. -/
def LayoutResult.rows (p : Selection) (kept : Section → Bool) (l : LayoutResult) : List (Nat × Nat) :=
  ((placed p kept).zip l.pieces).map fun (i,s) => (i,l.address s)

/-- The same by file and number in the file. -/
def bases (p : Selection) (rows : List (Nat × Nat)) : HashMap Section Nat :=
  HashMap.ofList (rows.map fun (i,a) => ((p.atoms[i]!.file,p.atoms[i]!.data.index),a))

/-- What the layout says about a file with this program. `more` has addresses that other stages give to sections with merged constants or unwind records. -/
structure Laid (c : Case) (kept : Section → Bool) (x : LayoutInput) (l : LayoutResult) (more : List (Nat × Nat)) : Prop where
  serves : l.Serves x
  parts : x.parts = (placed c.program kept).map (.of c.program)
  base : c.places.base = bases c.program (l.rows c.program kept ++ more)
  others : (more.map (·.1)).Nodup ∧ ∀ r ∈ more, r.1 < c.program.atoms.size ∧ whole (Slots.source c.program c.program.atoms[r.1]!) = false
  edge : c.places.edge = HashMap.ofList l.names
  /-- No section is there twice. -/
  distinct : ((List.range c.program.atoms.size).map fun i => (c.program.atoms[i]!.file,c.program.atoms[i]!.data.index)).Nodup

/-! ## Lemmas about the statement -/

variable {c : Case} {kept : Section → Bool} {x : LayoutInput} {l : LayoutResult} {more : List (Nat × Nat)}

theorem data_source (c : Case) (i : Nat) : c.data i = Slots.source c.program c.program.atoms[i]! := by
  unfold Case.data Slots.source
  show _ = _
  cases h : (c.program.atoms[i]!).data.code <;> simp [h,Case.link]

theorem Laid.conditions (h : Laid c kept x l more) {n : String} {b : Bool} (mem : (n,b) ∈ l.conditions x) : b = true := h.serves _ mem

theorem Laid.contents (h : Laid c kept x l more) : l.pieces.map (·.toLayoutPart) = x.parts := by
  have := h.conditions (n := "contents") (by unfold LayoutResult.conditions; exact List.mem_cons_self)
  simp only [Bool.and_eq_true,beq_iff_eq] at this
  exact this.1

theorem Laid.rooms (h : Laid c kept x l more) : ∀ y ∈ LayoutRooms.parts x.setting l.rooms l.pieces (x.extras.zip l.seats), y.2 = true := fun y mem =>
  h.serves y (by unfold LayoutResult.conditions; exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))))

theorem Laid.image (h : Laid c kept x l more) : ∀ y ∈ l.image.parts x.setting l.rooms (l.lead x), y.2 = true := fun y mem =>
  h.serves y (by unfold LayoutResult.conditions; exact List.mem_append_right _ mem)

theorem Laid.length (h : Laid c kept x l more) : l.pieces.length = (placed c.program kept).length := by
  have := congrArg List.length h.contents
  simpa [h.parts] using this

/-- The piece of each section. -/
theorem Laid.piece (h : Laid c kept x l more) {k i : Nat} (at_ : (placed c.program kept)[k]? = some i) :
    ∃ s, l.pieces[k]? = some s ∧ s.toLayoutPart = .of c.program i := by
  have lt : k < l.pieces.length := by rw [h.length]; exact (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨l.pieces[k],List.getElem?_eq_getElem lt,?_⟩
  have := congrArg (·[k]?) h.contents
  simp only [h.parts,List.getElem?_map,at_,List.getElem?_eq_getElem lt,Option.map_some,Option.some.injEq] at this
  exact this

theorem placed_nodup (p : Selection) (kept : Section → Bool) : (placed p kept).Nodup := List.nodup_range.filter _

theorem mem_placed {p : Selection} {kept : Section → Bool} {i : Nat} : i ∈ placed p kept ↔ i < p.atoms.size ∧
    kept (p.atoms[i]!.file,p.atoms[i]!.data.index) = true ∧ whole (Slots.source p p.atoms[i]!) = true := by
  simp [placed]

theorem Laid.numbers (h : Laid c kept x l more) : (l.rows c.program kept).map (·.1) = placed c.program kept := by
  unfold LayoutResult.rows
  rw [List.map_map]
  exact List.map_fst_zip (by rw [h.length]; exact Nat.le_refl _)

/-- Each section is there once. -/
theorem Laid.once (h : Laid c kept x l more) : ((l.rows c.program kept ++ more).map (·.1)).Nodup := by
  rw [List.map_append,h.numbers,List.nodup_append]
  refine ⟨placed_nodup _ _,h.others.1,fun i mi j mj e => ?_⟩
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mj
  have := (h.others.2 r mr).2
  rw [← e,(mem_placed.mp mi).2.2] at this
  cases this

theorem Laid.small (h : Laid c kept x l more) : ∀ r ∈ l.rows c.program kept ++ more, r.1 < c.program.atoms.size := by
  intro r mem
  rcases List.mem_append.mp mem with m|m
  · have : r.1 ∈ placed c.program kept := by rw [← h.numbers]; exact List.mem_map.mpr ⟨r,m,rfl⟩
    exact (mem_placed.mp this).1
  · exact (h.others.2 r m).1

/-- Sections with one name are one. -/
theorem Laid.same (h : Laid c kept x l more) {i j : Nat} (hi : i < c.program.atoms.size) (hj : j < c.program.atoms.size)
    (e : ((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section) = (c.program.atoms[j]!.file,c.program.atoms[j]!.data.index)) : i = j := by
  refine (List.Nodup.getElem?_inj (by simpa using hi) h.distinct).mp ?_
  simp only [List.getElem?_map,List.getElem?_range hi,List.getElem?_range hj,Option.map_some,Option.some.injEq]
  exact e

theorem Laid.keys (h : Laid c kept x l more) : ((l.rows c.program kept ++ more).map fun (i,a) =>
    (((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section),a)).Pairwise fun a b => (a.1 == b.1) = false := by
  rw [List.pairwise_map]
  refine (List.pairwise_map.mp h.once).imp_of_mem fun {r t} mr mt ne => ?_
  exact beq_eq_false_iff_ne.mpr fun e => ne (h.same (h.small r mr) (h.small t mt) e)

theorem Laid.found (h : Laid c kept x l more) {i a : Nat} (mem : (i,a) ∈ l.rows c.program kept ++ more) :
    c.places.base[((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section)]? = some a := by
  rw [h.base]
  exact HashMap.getElem?_ofList_of_mem (k := (c.program.atoms[i]!.file,c.program.atoms[i]!.data.index)) (by simp) h.keys (List.mem_map.mpr ⟨(i,a),mem,rfl⟩)

/-- Only these sections have an address. -/
theorem Laid.only (h : Laid c kept x l more) {i a : Nat} (lt : i < c.program.atoms.size)
    (is : c.places.base[((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section)]? = some a) : (i,a) ∈ l.rows c.program kept ++ more := by
  by_cases yes : i ∈ (l.rows c.program kept ++ more).map (·.1)
  · obtain ⟨⟨j,b⟩,mem,rfl⟩ := List.mem_map.mp yes
    have := h.found mem
    simp only at is
    rw [is] at this
    exact Option.some.inj this ▸ mem
  · rw [h.base] at is
    unfold bases at is
    rw [HashMap.getElem?_ofList_of_contains_eq_false] at is
    · cases is
    rw [Bool.eq_false_iff]
    intro no
    simp only [List.contains_eq_mem,decide_eq_true_eq,List.mem_map] at no
    obtain ⟨-,⟨⟨j,b⟩,mem,rfl⟩,e⟩ := no
    exact yes (List.mem_map.mpr ⟨_,mem,h.same (h.small _ mem) lt e⟩)

/-- What `present` lists. -/
theorem Laid.present (h : Laid c kept x l more) {i a : Nat} : (i,a) ∈ c.present ↔ (i,a) ∈ l.rows c.program kept ++ more := by
  unfold Case.present
  simp only [List.mem_filterMap,List.mem_range,Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨j,lt,b,at_,rfl,rfl⟩
    exact h.only lt at_
  · exact fun mem => ⟨i,h.small _ mem,a,h.found mem,rfl,rfl⟩

/-- A section that stays in one piece has its piece. -/
theorem Laid.row (h : Laid c kept x l more) {i a : Nat} (mem : (i,a) ∈ c.present) (one : whole (Slots.source c.program c.program.atoms[i]!) = true) :
    ∃ (k : Nat) (s : Piece), (placed c.program kept)[k]? = some i ∧ l.pieces[k]? = some s ∧ a = l.address s := by
  rcases List.mem_append.mp (h.present.mp mem) with m|m
  · unfold LayoutResult.rows at m
    obtain ⟨⟨j,s⟩,m,e⟩ := List.mem_map.mp m
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp m
    rw [List.getElem?_zip_eq_some] at at_
    cases e
    exact ⟨k,s,at_.1,at_.2,rfl⟩
  · have := (h.others.2 _ m).2
    simp only at this
    rw [one] at this; cases this

/-- The piece of a kept section gives its address. -/
theorem Laid.rowed (_ : Laid c kept x l more) {k i : Nat} {s : Piece} (is : (placed c.program kept)[k]? = some i) (piece : l.pieces[k]? = some s) :
    (i,l.address s) ∈ l.rows c.program kept ++ more := by
  refine List.mem_append_left _ (List.mem_map.mpr ⟨(i,s),List.mem_iff_getElem?.mpr ⟨k,?_⟩,rfl⟩)
  rw [List.getElem?_zip_eq_some]
  exact ⟨is,piece⟩

/-! ## The conditions -/

theorem addresses (h : Laid c kept x l more) : c.listed = true := by
  have numbers : c.present.map (·.1) |>.Nodup := by
    unfold Case.present List.Nodup
    rw [List.pairwise_map,List.pairwise_filterMap]
    refine List.nodup_range.imp fun {i j} ne s hs t ht => ?_
    obtain ⟨a,-,rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨b,-,rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ne
  have perm : c.present.Perm (l.rows c.program kept ++ more) :=
    (List.perm_ext_iff_of_nodup ((List.pairwise_map.mp numbers).imp fun ne e => ne (congrArg _ e)) ((List.pairwise_map.mp h.once).imp fun ne e => ne (congrArg _ e))).mpr fun r => h.present
  unfold Case.listed
  rw [h.base,beq_iff_eq,perm.length_eq]
  unfold bases
  rw [HashMap.size_ofList h.keys,List.length_map]

/-- 122 keeps what the program needs without a reference. Merged constants and unwind records go by names and flags, which the linker does not change. -/
theorem keeps (h : Laid c kept x l more) (same : ∀ a ∈ c.program.atoms, whole (Slots.source c.program a) = whole a.data)
    (roots : ∀ a ∈ c.program.atoms, a.data.size ≠ 0 → a.data.zero = false → (Live.implicit a.data = true ∨
      ∃ name ∈ c.options.undefined, ∃ k off, c.link.source.index[name]? = some k ∧ c.place k = .inside a.file a.data.index off) →
      kept (a.file,a.data.index) = true) : c.required = true := by
  unfold Case.required
  simp only [Array.all_eq_true_iff_forall_mem,Bool.or_eq_true,beq_iff_eq]
  intro a mem
  by_cases z : a.data.size = 0
  · exact .inl (.inl (.inl (.inl z)))
  by_cases zero : a.data.zero = true
  · exact .inl (.inl (.inl (.inr zero)))
  by_cases w : Case.whole a.data = true
  case neg => exact .inl (.inl (.inr (by simpa using w)))
  by_cases k : kept (a.file,a.data.index) = true
  · refine .inr ?_
    obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
    have get : c.program.atoms[i]! = c.program.atoms[i] := getElem!_pos ..
    have mi : i ∈ placed c.program kept := mem_placed.mpr ⟨lt,by rw [get]; exact k,by rw [get,same _ mem]; exact w⟩
    obtain ⟨n,is⟩ := List.mem_iff_getElem?.mp mi
    obtain ⟨s,piece,-⟩ := h.piece is
    have := h.found (h.rowed is piece)
    rw [get] at this
    rw [HashMap.contains_eq_isSome_getElem?,this]; rfl
  · refine .inl (.inr ?_)
    have no := fun need => k (roots a mem z (by simpa using zero) need)
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff]
    refine ⟨by simpa using fun e => no (.inl e),?_⟩
    rw [Bool.eq_false_iff]
    intro yes
    refine no (.inr ?_)
    rw [HashSet.contains_ofList] at yes
    simp only [List.contains_eq_mem,decide_eq_true_eq,List.mem_filterMap] at yes
    obtain ⟨name,mn,is⟩ := yes
    cases at_ : c.link.source.index[name]? with
    | none => simp [at_] at is
    | some key =>
      simp only [at_,Option.bind_eq_bind,Option.bind_some] at is
      split at is
      · next f n off e => cases is; exact ⟨name,mn,key,off,at_,e⟩
      · cases is

/-- Ranges that don't share a byte follow each other once they are sorted. -/
theorem follow {spans : List (Nat × Nat)} (full : ∀ s ∈ spans, s.2 ≠ 0) (h : spans.Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) :
    ((spans.mergeSort fun s t => s.1 ≤ t.1).zip ((spans.mergeSort fun s t => s.1 ≤ t.1).drop 1)).all (fun (s,t) => s.1+s.2 ≤ t.1) = true := by
  have perm := List.mergeSort_perm spans fun s t => s.1 ≤ t.1
  have sorted : (spans.mergeSort fun s t => s.1 ≤ t.1).Pairwise fun s t => decide (s.1 ≤ t.1) = true :=
    List.pairwise_mergeSort (le := fun s t : Nat × Nat => decide (s.1 ≤ t.1)) (fun _ _ _ a b => decide_eq_true (Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
      (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total ..) _
  have apart := (List.Perm.pairwise_iff (fun h => h.symm) perm.symm).mp h
  generalize (spans.mergeSort fun s t => s.1 ≤ t.1) = m at perm sorted apart
  rw [List.all_eq_true]
  intro st mem
  obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_zip_eq_some,List.getElem?_drop] at at_
  obtain ⟨hs,es⟩ := List.getElem?_eq_some_iff.mp at_.1
  obtain ⟨ht,et⟩ := List.getElem?_eq_some_iff.mp at_.2
  have a := List.pairwise_iff_getElem.mp sorted n (1+n) hs ht (by rw [Nat.add_comm]; exact Nat.lt_succ_self _)
  have b := List.pairwise_iff_getElem.mp apart n (1+n) hs ht (by rw [Nat.add_comm]; exact Nat.lt_succ_self _)
  rw [es,et] at a b
  have f := full st.2 (perm.mem_iff.mp (et ▸ List.getElem_mem ht))
  simp only [decide_eq_true_eq] at a ⊢
  exact b.resolve_right (Nat.not_le_of_lt (Nat.lt_of_le_of_lt a (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero f))))

theorem of_any {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ y, o = some y ∧ f y = true := by
  cases o with
  | none => cases h
  | some y => exact ⟨y,rfl,h⟩

theorem Laid.kept_rooms (h : Laid c kept x l more) {k : Nat} {r : LayoutRoom} (is : l.rooms[k]? = some r) :
    ∃ p, l.image.places[k]? = some p ∧ (r,p) ∈ l.image.all l.rooms ∧ p.addr % r.align = 0 ∧ r.size ≤ p.size := by
  have good := LayoutImage.Good.part h.image
  have kept_ := good.1
  have aligned := good.2.1
  unfold LayoutImage.kept at kept_
  unfold LayoutImage.aligned at aligned
  simp only [Bool.and_eq_true,beq_iff_eq] at kept_
  have lt : k < l.rooms.size := (Array.getElem?_eq_some_iff.mp is).1
  have lt' : k < l.image.places.size := kept_.1.symm ▸ lt
  have mem : (r,l.image.places[k]) ∈ l.image.all l.rooms := by
    unfold LayoutImage.all
    refine List.mem_iff_getElem?.mpr ⟨k,?_⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨by simpa using is,by simp⟩
  refine ⟨_,Array.getElem?_eq_getElem lt',mem,?_,?_⟩
  · have := List.all_eq_true.mp aligned _ mem
    simp only [Bool.and_eq_true,beq_iff_eq] at this
    exact this.2
  · have := List.all_eq_true.mp kept_.2 _ mem
    simp only at this
    split at this
    · exact of_decide_eq_true this
    · exact Nat.le_of_eq (beq_iff_eq.mp this).symm

/-- A piece with contents is inside a room with memory of its kind. -/
theorem Laid.within (h : Laid c kept x l more) {s : Piece} (mem : s ∈ l.pieces) (full : s.size ≠ 0) :
    ∃ r p, l.rooms[s.room]? = some r ∧ l.image.places[s.room]? = some p ∧ l.address s = p.addr+s.offset ∧ s.offset+s.size ≤ p.size ∧
      s.thread = r.thread ∧ (r.zero = true → s.zero = true) := by
  have fits := h.rooms (_,_) (List.mem_cons_self ..)
  have alike := h.rooms (_,_) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have a := List.all_eq_true.mp fits s mem
  have b := List.all_eq_true.mp alike s mem
  obtain ⟨r,is,a⟩ := of_any a
  rw [is] at b
  simp only [Option.any_some,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at a b
  have b := b.resolve_left full
  obtain ⟨p,hp,-,-,size⟩ := h.kept_rooms is
  refine ⟨r,p,is,hp,?_,Nat.le_trans a.2 size,b.1.1.1.2,?_⟩
  · unfold LayoutResult.address
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp hp
    rw [getElem!_pos l.image.places s.room lt,eq]
  · intro z
    rcases b.1.1.1.1.2 with y|y
    · exact y
    · simp [z] at y

/-- Rooms don't share memory: those with memory of the image, and those with thread-local contents. -/
theorem Laid.rooms_apart (h : Laid c kept x l more) {m n : Nat} (ne : m ≠ n) {r t : LayoutRoom} {p o : Place} (hr : l.rooms[m]? = some r)
    (ht : l.rooms[n]? = some t) (hp : l.image.places[m]? = some p) (ho : l.image.places[n]? = some o) (fp : p.size ≠ 0) (fo : o.size ≠ 0)
    (both : r.ghost = false ∧ t.ghost = false ∨ r.thread = true ∧ t.thread = true) : p.addr+p.size ≤ o.addr ∨ o.addr+o.size ≤ p.addr := by
  have separate := (LayoutImage.Good.part h.image).2.2.2.2.2.1
  unfold LayoutImage.separate at separate
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp separate
  have seats {k : Nat} {r : LayoutRoom} {p : Place} (a : l.rooms[k]? = some r) (b : l.image.places[k]? = some p) :
      (l.image.all l.rooms)[k]? = some (r,p) := by
    unfold LayoutImage.all
    rw [List.getElem?_zip_eq_some]
    exact ⟨by simpa using a,by simpa using b⟩
  have pick {keep : LayoutRoom × Place → Bool} (sep : LayoutImage.apart (((l.image.all l.rooms).filter keep).map fun (_,p) => (p.addr,p.size)) = true)
      (kr : keep (r,p) = true) (kt : keep (t,o) = true) : p.addr+p.size ≤ o.addr ∨ o.addr+o.size ≤ p.addr := by
    have pairs := List.pairwise_filter.mp (List.pairwise_map.mp (LayoutImage.apart_pairs sep))
    obtain ⟨hm,em⟩ := List.getElem?_eq_some_iff.mp (seats hr hp)
    obtain ⟨hn,en⟩ := List.getElem?_eq_some_iff.mp (seats ht ho)
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · have := List.pairwise_iff_getElem.mp pairs m n hm hn lt
      rw [em,en] at this
      have := this kr kt
      exact this.imp_right fun h => h.resolve_right (not_or.mpr ⟨fp,fo⟩)
    · have := List.pairwise_iff_getElem.mp pairs n m hn hm gt
      rw [em,en] at this
      have := this kt kr
      exact (this.imp_right fun h => h.resolve_right (not_or.mpr ⟨fo,fp⟩)).symm
  rcases both with ⟨a,b⟩|⟨a,b⟩
  · exact pick (keep := fun (r,p) => p.size != 0 && !r.ghost) one (by simp [fp,a]) (by simp [fo,b])
  · exact pick (keep := fun (r,p) => p.size != 0 && r.thread) two (by simp [fp,a]) (by simp [fo,b])

/-- Two pieces of a room don't share bytes. -/
theorem Laid.pieces_apart (h : Laid c kept x l more) {m n : Nat} (lt : m < n) {s t : Piece} (hs : l.pieces[m]? = some s) (ht : l.pieces[n]? = some t)
    (fs : s.size ≠ 0) (ft : t.size ≠ 0) (room : s.room = t.room) : s.offset+s.size ≤ t.offset ∨ t.offset+t.size ≤ s.offset := by
  have separate := h.rooms (_,_) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  obtain ⟨r,-,is,-⟩ := h.within (List.mem_of_getElem? hs) fs
  have here := List.all_eq_true.mp separate s.room (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp is).1)
  have pairs := (List.pairwise_append.mp (LayoutImage.apart_pairs here)).1
  rw [List.pairwise_map] at pairs
  unfold LayoutRooms.row at pairs
  have pairs := (List.Perm.pairwise_iff (fun h => by
    rcases h with a | b | zero
    · exact .inr (.inl a)
    · exact .inl b
    · exact .inr (.inr zero.symm)) (List.mergeSort_perm _ _)).mp pairs
  rw [List.pairwise_filter] at pairs
  obtain ⟨hm,em⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨hn,en⟩ := List.getElem?_eq_some_iff.mp ht
  have := List.pairwise_iff_getElem.mp pairs m n hm hn lt
  rw [em,en] at this
  have := this (by simp [fs]) (by simp [ft,room])
  exact this.imp_right fun h => h.resolve_right (not_or.mpr ⟨fs,ft⟩)

private theorem room_nonempty {a b n : Nat} (pos : b ≠ 0) (fits : a+b ≤ n) : n ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero pos) (Nat.le_trans (Nat.le_add_left ..) fits))

/-- Two sections that are in the file don't share memory, unless one has only the zeros of thread-local storage. -/
theorem Laid.sections_apart (h : Laid c kept x l more) {i j a b : Nat} (ne : i ≠ j) (mi : (i,a) ∈ c.present) (mj : (j,b) ∈ c.present)
    (wi : whole (c.data i) = true) (wj : whole (c.data j) = true)
    (fi : (c.data i).size ≠ 0) (fj : (c.data j).size ≠ 0)
    (kinds : ((c.data i).zero && (c.data i).tls) = false ∧ ((c.data j).zero && (c.data j).tls) = false ∨ (c.data i).tls = true ∧ (c.data j).tls = true) :
    a+(c.data i).size ≤ b ∨ b+(c.data j).size ≤ a := by
  rw [data_source] at wi wj
  obtain ⟨m,s,im,sm,rfl⟩ := h.row mi wi
  obtain ⟨n,t,jn,tn,rfl⟩ := h.row mj wj
  have diff : m ≠ n := fun e => ne (Option.some.inj (im.symm.trans (e ▸ jn)))
  obtain ⟨s',es,part⟩ := h.piece im
  obtain rfl := Option.some.inj (sm.symm.trans es)
  obtain ⟨t',et,part'⟩ := h.piece jn
  obtain rfl := Option.some.inj (tn.symm.trans et)
  simp only [data_source] at fi fj kinds ⊢
  have size : s.size = (Slots.source c.program c.program.atoms[i]!).size := congrArg LayoutPart.size part
  have size' : t.size = (Slots.source c.program c.program.atoms[j]!).size := congrArg LayoutPart.size part'
  have zero : s.zero = (Slots.source c.program c.program.atoms[i]!).zero := congrArg LayoutPart.zero part
  have zero' : t.zero = (Slots.source c.program c.program.atoms[j]!).zero := congrArg LayoutPart.zero part'
  have tls : s.thread = (Slots.source c.program c.program.atoms[i]!).tls := congrArg LayoutPart.thread part
  have tls' : t.thread = (Slots.source c.program c.program.atoms[j]!).tls := congrArg LayoutPart.thread part'
  rw [← size] at fi ⊢
  rw [← size'] at fj ⊢
  rw [← zero,← tls,← zero',← tls'] at kinds
  obtain ⟨r,p,hr,hp,at_,inside,th,ze⟩ := h.within (List.mem_of_getElem? sm) fi
  obtain ⟨u,o,hu,ho,at',inside',th',ze'⟩ := h.within (List.mem_of_getElem? tn) fj
  rw [at_,at',Nat.add_assoc,Nat.add_assoc o.addr]
  by_cases room : s.room = t.room
  · have : p = o := Option.some.inj (hp.symm.trans (room ▸ ho))
    subst this
    have disjoint := (Nat.lt_or_gt_of_ne diff).elim
      (fun lt => h.pieces_apart lt sm tn fi fj room) (fun gt => (h.pieces_apart gt tn sm fj fi room.symm).symm)
    exact disjoint.imp (Nat.add_le_add_left · _) (Nat.add_le_add_left · _)
  · have apart := h.rooms_apart room hr hu hp ho (room_nonempty fi inside) (room_nonempty fj inside') (by
      unfold LayoutRoom.ghost
      rw [← th,← th']
      rcases kinds with ⟨a,b⟩|both
      · refine .inl ⟨?_,?_⟩
        · cases z : r.zero
          · rfl
          · rw [ze z] at a; simpa using a
        · cases z : u.zero
          · rfl
          · rw [ze' z] at b; simpa using b
      · exact .inr both)
    exact apart.imp
      (fun le => Nat.le_trans (Nat.add_le_add_left inside _) (Nat.le_trans le (Nat.le_add_right ..)))
      (fun le => Nat.le_trans (Nat.add_le_add_left inside' _) (Nat.le_trans le (Nat.le_add_right ..)))

theorem overlaps (h : Laid c kept x l more) : c.apart = true := by
  have numbers : c.present.Pairwise fun s t => s.1 ≠ t.1 := by
    unfold Case.present
    rw [List.pairwise_filterMap]
    refine List.nodup_range.imp fun {i j} ne s hs t ht => ?_
    obtain ⟨a,-,rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨b,-,rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ne
  have pairs (keep : Contribution → Bool) (kinds : ∀ d e : Contribution, keep d = true → keep e = true →
      ((d.zero && d.tls) = false ∧ (e.zero && e.tls) = false) ∨ (d.tls = true ∧ e.tls = true)) :
      (((c.present.filterMap fun (i,base) => let d := c.data i; if d.size != 0 && Case.whole d && keep d then some (base,d.size) else none).mergeSort
        fun s t => s.1 ≤ t.1).zip (((c.present.filterMap fun (i,base) => let d := c.data i; if d.size != 0 && Case.whole d && keep d then some (base,d.size) else none).mergeSort
        fun s t => s.1 ≤ t.1).drop 1)).all (fun (s,t) => s.1+s.2 ≤ t.1) = true := by
    refine follow (fun s mem => ?_) ?_
    · obtain ⟨⟨i,a⟩,-,is⟩ := List.mem_filterMap.mp mem
      simp only at is
      split at is
      · next t => cases is; simp only [Bool.and_eq_true,bne_iff_ne] at t; exact t.1.1
      · cases is
    · rw [List.pairwise_filterMap]
      refine numbers.imp_of_mem fun {s t} ms mt ne u hu v hv => ?_
      simp only at hu hv
      split at hu
      case isFalse => cases hu
      next tu =>
      split at hv
      case isFalse => cases hv
      next tv =>
      cases hu; cases hv
      simp only [Bool.and_eq_true,bne_iff_ne] at tu tv
      exact h.sections_apart ne ms mt tu.1.2 tv.1.2 tu.1.1 tv.1.1 (kinds _ _ tu.2 tv.2)
  exact Bool.and_eq_true_iff.mpr ⟨pairs (fun d => !(d.zero && d.tls)) fun d e hd he => .inl ⟨Bool.not_eq_true' _ |>.mp hd,Bool.not_eq_true' _ |>.mp he⟩,
    pairs (·.tls) fun d e hd he => .inr ⟨hd,he⟩⟩

/-! ### Tables that somebody walks -/

theorem source_same (p : Selection) (a : Atom) : (Slots.source p a).size = a.data.size ∧ (Slots.source p a).name = a.data.name := by
  unfold Slots.source
  dsimp only
  split
  · next t => simp only [Bool.and_eq_true,beq_iff_eq] at t; exact ⟨t.1.2,t.2⟩
  · exact ⟨rfl,rfl⟩

/-- The sections with their pieces, by number. -/
def LayoutResult.pairs (p : Selection) (kept : Section → Bool) (l : LayoutResult) : List (Nat × Piece) := (placed p kept).zip l.pieces

theorem Laid.pair (h : Laid c kept x l more) {z : Nat × Piece} (mem : z ∈ l.pairs c.program kept) : z.2.toLayoutPart = .of c.program z.1 ∧
    z.1 ∈ placed c.program kept ∧ z.2 ∈ l.pieces ∧ c.places.base[((c.program.atoms[z.1]!.file,c.program.atoms[z.1]!.data.index) : Section)]? = some (l.address z.2) := by
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
  unfold LayoutResult.pairs at at_
  rw [List.getElem?_zip_eq_some] at at_
  obtain ⟨s,is,part⟩ := h.piece at_.1
  obtain rfl := Option.some.inj (at_.2.symm.trans is)
  exact ⟨part,List.mem_of_getElem? at_.1,List.mem_of_getElem? at_.2,h.found (h.rowed at_.1 at_.2)⟩

theorem mapM_pairs {α β γ : Type} (f : α → Option γ) (g : α × β → γ) : ∀ zs : List (α × β), (∀ z ∈ zs, f z.1 = some (g z)) →
    (zs.map (·.1)).mapM f = some (zs.map g)
  | [],_ => by simp
  | z::zs,all => by
    rw [List.map_cons,List.mapM_cons,all z (by simp),mapM_pairs f g zs fun y m => all y (by simp [m])]
    rfl

/-- The pairs whose sections have contents and belong to an output section. -/
def member (name : String) (z : Nat × Piece) : Bool := z.2.size != 0 && outputName z.2.name == name

theorem Laid.members (h : Laid c kept x l more) (name : String)
    (all : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → outputName c.program.atoms[i]!.data.name = name → i ∈ placed c.program kept) :
    (List.range c.program.atoms.size).filter (fun i => let d := c.program.atoms[i]!.data; d.size != 0 && outputName d.name == name) =
      ((l.pairs c.program kept).filter (member name)).map (·.1) := by
  have firsts : (l.pairs c.program kept).map (·.1) = placed c.program kept := List.map_fst_zip (by rw [h.length]; exact Nat.le_refl _)
  have one : (l.pairs c.program kept).filter (member name) = (l.pairs c.program kept).filter
      ((fun i => let d := c.program.atoms[i]!.data; d.size != 0 && outputName d.name == name) ∘ (·.1)) := by
    refine List.filter_congr fun z mem => ?_
    have part := (h.pair mem).1
    have a : z.2.size = _ := congrArg LayoutPart.size part
    have b : z.2.name = _ := congrArg LayoutPart.name part
    obtain ⟨sz,nm⟩ := source_same c.program c.program.atoms[z.1]!
    simp only [member,Function.comp]
    rw [a,b]
    simp only [LayoutPart.of,sz,nm]
  rw [one,← List.filter_map,firsts]
  unfold placed
  rw [List.filter_filter]
  refine List.filter_congr fun i mem => ?_
  dsimp only
  cases t : (c.program.atoms[i]!.data.size != 0 && outputName c.program.atoms[i]!.data.name == name) with
  | false => simp
  | true =>
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at t
    have := mem_placed.mp (all i (List.mem_range.mp mem) t.1 t.2)
    simp [this.2.1,this.2.2]

/-- The parts of a room in order, with the numbers of their sections. -/
def ordered (zs : List (Nat × Piece)) : List (Nat × Piece) := zs.mergeSort fun a b => a.2.offset ≤ b.2.offset

theorem aligned_step {a off n : Nat} (d : a % n = 0) : alignUp (a+off) n = a+alignUp off n := by
  by_cases z : n = 0
  · simp [alignUp,CoreLink.Layout.alignUp,z]
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero d
  simp only [alignUp,CoreLink.Layout.alignUp,z,ite_false]
  have pos := Nat.pos_of_ne_zero z
  rw [Nat.add_assoc,Nat.add_sub_assoc (Nat.le_trans pos (Nat.le_add_left ..)),Nat.mul_add_div pos,
    Nat.add_mul,Nat.mul_comm k n]

/-- Parts that fill a room fill the memory from its start to its end. -/
theorem filled {base : Nat} : ∀ (zs : List (Nat × Piece)) (at_ stop : Nat), (∀ z ∈ zs, l.address z.2 = base+z.2.offset ∧ base % z.2.align = 0 ∧
      z.2.size = (c.data z.1).size ∧ z.2.align = (c.data z.1).align) →
    ((zs.map (·.2)).foldl (fun (at_ : Option Nat) p => do guard (p.offset == alignUp (← at_) p.align); return p.offset+p.size) (some at_)) = some stop →
    ((zs.map fun z => (z.1,l.address z.2)).foldl (fun (at_ : Option Nat) (i,b) => do
      let d := c.data i
      guard (b == alignUp (← at_) d.align)
      return b+d.size) (some (base+at_))) = some (base+stop)
  | [],at_,stop,_,h => by simpa using h
  | z::zs,at_,stop,all,h => by
    obtain ⟨a,d,sz,al⟩ := all z (by simp)
    simp only [List.map_cons,List.foldl_cons] at h ⊢
    by_cases ok : z.2.offset = alignUp at_ z.2.align
    · have up := aligned_step (off := at_) d
      rw [← ok] at up
      have here : (do
          let d := c.data z.1
          guard (l.address z.2 == alignUp (← some (base+at_)) d.align)
          return l.address z.2+d.size : Option Nat) = some (base+(z.2.offset+z.2.size)) := by
        simp [← al,← sz,a,up,Nat.add_assoc,guard]
      rw [here]
      have there : (do guard (z.2.offset == alignUp (← some at_) z.2.align); return z.2.offset+z.2.size : Option Nat) = some (z.2.offset+z.2.size) := by
        simp [← ok,guard]
      rw [there] at h
      exact filled zs _ _ (fun y m => all y (by simp [m])) h
    · have there : (do guard (z.2.offset == alignUp (← some at_) z.2.align); return z.2.offset+z.2.size : Option Nat) = none := by
        simp [ok,guard]
      rw [there] at h
      exfalso
      clear all
      induction zs with
      | nil => simp at h
      | cons y zs ih => exact ih (by simpa using h)

/-- The parts of an output section, as `Case.parts` finds them. -/
theorem Laid.parts_of (h : Laid c kept x l more) (name : String) {k : Nat}
    (all : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → outputName c.program.atoms[i]!.data.name = name → i ∈ placed c.program kept)
    (here : ∀ z ∈ l.pairs c.program kept, member name z = true → z.2.room = k) :
    c.parts (fun d => outputName d.name == name) = some ((ordered ((l.pairs c.program kept).filter (member name))).map fun z => (z.1,l.address z.2)) := by
  unfold Case.parts
  rw [h.members name all]
  show ((((l.pairs c.program kept).filter (member name)).map (·.1)).mapM (fun i =>
    (c.places.base[((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section)]?).map (i,·)) >>= fun found =>
      pure (found.mergeSort fun a b => a.2 ≤ b.2)) = _
  rw [mapM_pairs _ (fun z => (z.1,l.address z.2)) _ fun z mem => by
    rw [(h.pair (List.mem_filter.mp mem).1).2.2.2]; rfl]
  show some _ = _
  unfold ordered
  rw [List.map_mergeSort]
  intro a ma b mb
  have ra := here a (List.mem_filter.mp ma).1 (List.mem_filter.mp ma).2
  have rb := here b (List.mem_filter.mp mb).1 (List.mem_filter.mp mb).2
  unfold LayoutResult.address
  rw [ra,rb]
  simp

/-- The parts of a room with only one kind of contents are its row. -/
theorem Laid.row_of (h : Laid c kept x l more) {name : String} {k : Nat} (here : ∀ s ∈ l.pieces, (s.size != 0 && outputName s.name == name) = true → s.room = k)
    (count : (LayoutRooms.row l.pieces k).length = (l.pieces.filter fun s => s.size != 0 && outputName s.name == name).length) :
    LayoutRooms.row l.pieces k = (ordered ((l.pairs c.program kept).filter (member name))).map (·.2) := by
  have seconds : (l.pairs c.program kept).map (·.2) = l.pieces := List.map_snd_zip (by rw [h.length]; exact Nat.le_refl _)
  have inside : (l.pieces.filter fun s => s.size != 0 && outputName s.name == name).Sublist (l.pieces.filter fun s => s.room == k && s.size != 0) := by
    have : (l.pieces.filter fun s => s.size != 0 && outputName s.name == name) =
        (l.pieces.filter fun s => s.room == k && s.size != 0).filter fun s => s.size != 0 && outputName s.name == name := by
      rw [List.filter_filter]
      refine List.filter_congr fun s mem => ?_
      cases t : (s.size != 0 && outputName s.name == name) with
      | false => simp
      | true =>
        have r := here s mem t
        simp only [Bool.and_eq_true] at t
        simp [r,t.1]
    rw [this]; exact List.filter_sublist
  unfold LayoutRooms.row at count ⊢
  rw [List.length_mergeSort] at count
  rw [← inside.eq_of_length count.symm]
  unfold ordered
  rw [List.map_mergeSort (s := fun p s : Piece => decide (p.offset ≤ s.offset)) fun _ _ _ _ => rfl]
  congr 1
  conv => lhs; rw [← seconds]
  rw [List.filter_map]
  rfl

theorem turns {before : Nat → Nat → Bool} {mine : Piece → Piece → Bool} {l : LayoutResult} : ∀ zs : List (Nat × Piece),
    (∀ a ∈ zs, ∀ b ∈ zs, before a.1 b.1 = mine a.2 b.2) → LayoutRooms.inTurn mine (zs.map (·.2)) = true →
    Case.inTurn before (zs.map fun z => (z.1,l.address z.2)) = true
  | [],_,_ => rfl
  | z::zs,same,h => by
    simp only [List.map_cons,LayoutRooms.inTurn,Case.inTurn,Bool.and_eq_true,List.all_eq_true,List.mem_map,Bool.not_eq_true',
      forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] at h ⊢
    exact ⟨fun y m => by rw [same y (by simp [m]) z (by simp)]; exact h.1 y m,turns zs (fun a ma b mb => same a (by simp [ma]) b (by simp [mb])) h.2⟩

theorem only_one {α : Type} {q : α → Bool} : ∀ {l : List α} {m n : Nat} {a b : α}, (few : (l.filter q).length ≤ 1) → l[m]? = some a → l[n]? = some b →
    q a = true → q b = true → m = n
  | [],m,_,_,_,_,hm,_,_,_ => by simp at hm
  | y::l,m,n,a,b,few,hm,hn,qa,qb => by
    have none_ : ∀ {k : Nat} {e : α}, q y = true → l[k]? = some e → q e = true → False := fun qy hk qe => by
      rw [List.filter_cons,ite_eq_left qy,List.length_cons] at few
      have : _ ∈ l.filter q := List.mem_filter.mpr ⟨List.mem_of_getElem? hk,qe⟩
      have := List.length_pos_of_mem this
      omega
    cases m with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => obtain rfl := Option.some.inj (hm : some y = some a); exact (none_ qa hn qb).elim
    | succ m =>
      cases n with
      | zero => obtain rfl := Option.some.inj (hn : some y = some b); exact (none_ qb hm qa).elim
      | succ n =>
        have : (l.filter q).length ≤ 1 := by
          rw [List.filter_cons] at few
          split at few
          · rw [List.length_cons] at few; omega
          · exact few
        exact congrArg _ (only_one this hm hn qa qb)

/-- What `whole` says of the parts of a named output section. -/
theorem Laid.home (h : Laid c kept x l more) {name : String} {holds : List Piece → LayoutRoom → Bool}
    (one : LayoutRooms.whole l.rooms l.pieces name holds = true) {s : Piece} (mem : s ∈ l.pieces) (full : s.size ≠ 0) (own : outputName s.name = name) :
    ∃ r p, l.rooms[s.room]? = some r ∧ l.image.places[s.room]? = some p ∧ r.name = name ∧ p.addr % r.align = 0 ∧ r.size ≤ p.size ∧
      (∀ t ∈ l.pieces, (t.size != 0 && outputName t.name == name) = true → t.room = s.room) ∧
      (LayoutRooms.row l.pieces s.room).length = (l.pieces.filter fun s => s.size != 0 && outputName s.name == name).length ∧
      holds (LayoutRooms.row l.pieces s.room) r = true ∧ (p.size ≠ 0 → l.called name = some p) := by
  unfold LayoutRooms.whole at one
  have here : s ∈ l.pieces.filter fun s => s.size != 0 && outputName s.name == name := by simp [mem,full,own]
  dsimp only at one
  generalize parts : (l.pieces.filter fun s => s.size != 0 && outputName s.name == name) = ps at one here
  cases ps with
  | nil => cases here
  | cons f ps =>
    simp only [Bool.and_eq_true] at one
    obtain ⟨⟨all,few⟩,one⟩ := one
    obtain ⟨r,is,one⟩ := of_any one
    simp only [Bool.and_eq_true,beq_iff_eq] at one
    have same := beq_iff_eq.mp (List.all_eq_true.mp all s here)
    rw [same]
    obtain ⟨p,at_,inside,al,le⟩ := h.kept_rooms is
    refine ⟨r,p,is,at_,one.1,al,le,fun t mt k => ?_,one.2.1,one.2.2,fun big => ?_⟩
    · exact beq_iff_eq.mp (List.all_eq_true.mp all t (by rw [← parts]; exact List.mem_filter.mpr ⟨mt,k⟩))
    · unfold LayoutResult.called
      -- Only this room has the name.
      cases got : (l.image.all l.rooms).find? fun (r,p) => r.name == name && p.size != 0 with
      | none =>
        have := List.find?_eq_none.mp got _ inside
        simp [one.1,big] at this
      | some rp =>
        obtain ⟨u,o⟩ := rp
        have yes := List.find?_some got
        have m := List.mem_of_find?_eq_some got
        simp only [Bool.and_eq_true,beq_iff_eq] at yes
        obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp m
        unfold LayoutImage.all at hn
        rw [List.getElem?_zip_eq_some] at hn
        simp only [Array.getElem?_toList] at hn
        have : n = f.room := by
          refine only_one (few := of_decide_eq_true few) (a := u) (b := r) (by simpa using hn.1) (by simpa using is) ?_ ?_
          · simp [yes.1]
          · simp [one.1]
        subst this
        simp only [Option.map_some]
        exact hn.2.symm.trans at_

theorem lookup_mem {l : List (String × Nat)} (once : (l.map (·.1)).Nodup) {n : String} {a : Nat} (mem : (n,a) ∈ l) : l.lookup n = some a := by
  induction l with
  | nil => cases mem
  | cons y l ih =>
    obtain ⟨m,b⟩ := y
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp mem with e|mem
    · cases e; simp
    · have ne : (n == m) = false := beq_eq_false_iff_ne.mpr fun e => once.1 (e ▸ List.mem_map.mpr ⟨_,mem,rfl⟩)
      rw [List.lookup_cons,ne]
      exact ih once.2 mem

theorem Laid.owned (h : Laid c kept x l more) {z : Nat × Piece} (mem : z ∈ l.pairs c.program kept)
    (plain : ∀ r ∈ more, (c.program.atoms[r.1]!.file,c.program.atoms[r.1]!.data.index) ≠ ((c.program.atoms[z.1]!.file,(c.data z.1).link) : Section)) :
    l.owner z.2 = (c.places.base[((c.program.atoms[z.1]!.file,(c.data z.1).link) : Section)]?).filter fun _ => (c.data z.1).flags &&& 0x80 != 0 := by
  have part := (h.pair mem).1
  have o : z.2.owner = _ := congrArg LayoutPart.owner part
  have f : z.2.file = _ := congrArg LayoutPart.file part
  rw [data_source] at plain ⊢
  simp only [LayoutPart.of] at o f
  unfold LayoutResult.owner
  rw [o,f]
  by_cases flag : (Slots.source c.program c.program.atoms[z.1]!).flags &&& 0x80 != 0
  case neg => simp [flag]
  simp only [flag,ite_true,Option.bind_some]
  generalize (Slots.source c.program c.program.atoms[z.1]!).link = n at plain ⊢
  cases got : l.pieces.find? fun t => t.file == c.program.atoms[z.1]!.file && t.index == n with
  | some t =>
    have yes := List.find?_some got
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some got)
    have lt : k < (placed c.program kept).length := by rw [← h.length]; exact (List.getElem?_eq_some_iff.mp at_).1
    have is := List.getElem?_eq_getElem lt
    obtain ⟨t',at',part'⟩ := h.piece is
    obtain rfl := Option.some.inj (at_.symm.trans at')
    have e : t.file = _ := congrArg LayoutPart.file part'
    have e' : t.index = _ := congrArg LayoutPart.index part'
    simp only [LayoutPart.of] at e e'
    rw [← yes.1,← yes.2,e,e',h.found (h.rowed is at_)]
    rfl
  | none =>
    symm
    simp only [Option.map_none]
    cases b : c.places.base[((c.program.atoms[z.1]!.file,n) : Section)]? with
    | none => rfl
    | some a =>
      exfalso
      have b' := b
      rw [h.base] at b'
      unfold bases at b'
      by_cases yes : (((l.rows c.program kept ++ more).map fun (i,a) => (((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section),a)).map Prod.fst).contains
          (c.program.atoms[z.1]!.file,n) = true
      · simp only [List.contains_eq_mem,decide_eq_true_eq,List.mem_map] at yes
        obtain ⟨-,⟨⟨j,d⟩,mj,rfl⟩,e⟩ := yes
        simp only at e
        rcases List.mem_append.mp mj with m|m
        · have pres := h.present.mpr mj
          have one : whole (Slots.source c.program c.program.atoms[j]!) = true := by
            have : j ∈ placed c.program kept := by rw [← h.numbers]; exact List.mem_map.mpr ⟨_,m,rfl⟩
            exact (mem_placed.mp this).2.2
          obtain ⟨k,t,is,at_,-⟩ := h.row pres one
          obtain ⟨t',at',part'⟩ := h.piece is
          obtain rfl := Option.some.inj (at_.symm.trans at')
          have e1 : t.file = _ := congrArg LayoutPart.file part'
          have e2 : t.index = _ := congrArg LayoutPart.index part'
          simp only [LayoutPart.of] at e1 e2
          have := List.find?_eq_none.mp got t (List.mem_of_getElem? at_)
          simp only [Prod.mk.injEq] at e
          simp [e1,e2,e.1,e.2] at this
        · exact plain _ m e
      · rw [HashMap.getElem?_ofList_of_contains_eq_false (Bool.eq_false_iff.mpr yes)] at b'; cases b'

/-- What 122 and 84 know about the inputs of a table between `__start_x` and `__stop_x`. -/
structure Asked (c : Case) (kept : Section → Bool) (l : LayoutResult) (more : List (Nat × Nat)) (name : String) : Prop where
  spoken : LayoutRooms.spoken name = true
  /-- All its parts are kept. -/
  there : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → outputName c.program.atoms[i]!.data.name = name →
    (Case.mergeable (c.data i) = false ∧ i ∈ placed c.program kept) ∨ Case.mergeable (c.data i) = true
  /-- A room with merged constants has a part with constants. -/
  pools : ∀ r ∈ l.rooms, r.name = name → r.pool = true →
    ∃ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 ∧ outputName c.program.atoms[i]!.data.name = name ∧ Case.mergeable (c.data i) = true
  /-- 84 gives each merged part a place, the first at the start. -/
  merged : (∃ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 ∧ outputName c.program.atoms[i]!.data.name = name ∧ Case.mergeable (c.data i) = true) →
    ∃ parts, c.parts (fun d => outputName d.name == name) = some parts ∧ parts.any (fun (i,_) => Case.mergeable (c.data i)) = true ∧
      ∀ start, c.places.edge["__start_"++name]? = some start → c.places.edge["__stop_"++name]? = none →
        (parts.head?.map (·.2)).all (alignUp start (c.data (parts.headD (0,0)).1).align == ·) = true
  /-- No part describes a merged section. -/
  plain : ∀ z ∈ l.pairs c.program kept, member name z = true → ∀ r ∈ more,
    (c.program.atoms[r.1]!.file,c.program.atoms[r.1]!.data.index) ≠ ((c.program.atoms[z.1]!.file,(c.data z.1).link) : Section)

/-- The first part of a filled room is at the first aligned place. -/
theorem fills_head {p : Piece} {ps : List Piece} {stop : Nat} (h : LayoutRooms.fills (p::ps) 0 stop = true) : p.offset = alignUp 0 p.align := by
  unfold LayoutRooms.fills at h
  by_cases e : p.offset = alignUp 0 p.align
  · exact e
  have none_ : ∀ l : List Piece, l.foldl (fun (at_ : Option Nat) p => do guard (p.offset == alignUp (← at_) p.align); return p.offset+p.size) none = none := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons]; exact ih
  rw [List.foldl_cons] at h
  have : (do guard (p.offset == alignUp (← some 0) p.align); return p.offset+p.size : Option Nat) = none := by simp [e,guard]
  rw [this,none_] at h
  simp at h

/-- The address of a piece, and the contribution that it is for. -/
theorem Laid.pair_place (h : Laid c kept x l more) {y : Nat × Piece} {k : Nat} {r : LayoutRoom} {p : Place}
    (mp : y ∈ l.pairs c.program kept) (same : y.2.room = k) (ir : l.rooms[k]? = some r)
    (ip : l.image.places[k]? = some p) (al : p.addr % r.align = 0) :
    l.address y.2 = p.addr+y.2.offset ∧ p.addr % y.2.align = 0 ∧ y.2.size = (c.data y.1).size ∧ y.2.align = (c.data y.1).align := by
  have part := (h.pair mp).1
  have fits := List.all_eq_true.mp (h.rooms ("places in the rooms",LayoutRooms.fits l.rooms l.pieces) (List.mem_cons_self ..)) y.2 (h.pair mp).2.2.1
  obtain ⟨u,iu,fits⟩ := of_any fits
  rw [same,ir] at iu
  obtain rfl := Option.some.inj iu
  simp only [Bool.and_eq_true,beq_iff_eq] at fits
  refine ⟨?_,?_,?_,?_⟩
  · unfold LayoutResult.address
    obtain ⟨lt,e⟩ := Array.getElem?_eq_some_iff.mp ip
    rw [same,getElem!_pos l.image.places k lt,e]
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero fits.1.1.2) (Nat.dvd_of_mod_eq_zero al))
  · rw [data_source]; exact congrArg LayoutPart.size part
  · rw [data_source]; exact congrArg LayoutPart.align part

/-- The command puts two pieces in the same order as their sections. -/
theorem Laid.turned (h : Laid c kept x l more) (orderly : ∀ i j, i < c.program.atoms.size → j < c.program.atoms.size → c.program.atoms[i]!.file = c.program.atoms[j]!.file →
      (i < j ↔ c.program.atoms[i]!.data.index < c.program.atoms[j]!.data.index)) {a b : Nat × Piece} (ma : a ∈ l.pairs c.program kept) (mb : b ∈ l.pairs c.program kept) :
    c.ordered a.1 b.1 = LayoutRooms.ordered a.2 b.2 := by
  have pa := h.pair ma
  have pb := h.pair mb
  have fa : a.2.file = _ := congrArg LayoutPart.file pa.1
  have fb : b.2.file = _ := congrArg LayoutPart.file pb.1
  have xa : a.2.index = _ := congrArg LayoutPart.index pa.1
  have xb : b.2.index = _ := congrArg LayoutPart.index pb.1
  have na : a.2.named = _ := congrArg LayoutPart.named pa.1
  have nb : b.2.named = _ := congrArg LayoutPart.named pb.1
  simp only [LayoutPart.of] at fa fb xa xb na nb
  unfold Case.ordered LayoutRooms.ordered
  rw [fa,fb,xa,xb,na,nb]
  by_cases same : c.program.atoms[a.1]!.file = c.program.atoms[b.1]!.file
  · have := orderly a.1 b.1 (mem_placed.mp pa.2.1).1 (mem_placed.mp pb.2.1).1 same
    simp only [same,beq_self_eq_true,ite_true]
    exact decide_eq_decide.mpr this
  · simp [same]

theorem section_ranges (h : Laid c kept x l more) (names : (l.names.map (·.1)).Nodup)
    (orderly : ∀ i j, i < c.program.atoms.size → j < c.program.atoms.size → c.program.atoms[i]!.file = c.program.atoms[j]!.file →
      (i < j ↔ c.program.atoms[i]!.data.index < c.program.atoms[j]!.data.index))
    (asked : ∀ name start s k m, (name,start) ∈ l.names → name.dropPrefix? "__start_" = some s → c.link.source.index[name]? = some k →
      c.place k = .layout m → name = "__start_"++s.toString ∧ Asked c kept l more s.toString) : c.ranges = true := by
  unfold Case.ranges
  rw [List.all_eq_true]
  rintro ⟨name,start⟩ mem
  have edge {n : String} {a : Nat} (at_ : c.places.edge[n]? = some a) : (n,a) ∈ l.names := by
    rw [h.edge] at at_
    by_cases yes : (l.names.map (·.1)).contains n = true
    · obtain ⟨⟨m,b⟩,mb,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
      simp only at e; subst e
      rw [HashMap.getElem?_ofList_of_mem (k := m) (by simp) ((List.pairwise_map.mp names).imp fun ne => beq_eq_false_iff_ne.mpr ne) mb] at at_
      cases at_; exact mb
    · rw [HashMap.getElem?_ofList_of_contains_eq_false (Bool.eq_false_iff.mpr yes)] at at_; cases at_
  have is := edge (HashMap.mem_toList_iff_getElem?_eq_some.mp mem)
  dsimp only
  cases pre : name.dropPrefix? "__start_" with
  | none => rfl
  | some s =>
  dsimp only
  split
  · rfl
  next used =>
  obtain ⟨k,m,has,def_⟩ : ∃ k m, c.link.source.index[name]? = some k ∧ c.place k = .layout m := by
    cases e : c.link.source.index[name]? with
    | none => simp [e] at used
    | some k =>
      simp only [e,Option.all_some] at used
      cases e' : c.place k with
      | layout m => exact ⟨k,m,rfl,e'⟩
      | _ => simp [e'] at used
  obtain ⟨spelled,ask⟩ := asked name start s k m is pre has def_
  have good := h.conditions (n := "names of the linker") (b := l.named x) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold LayoutResult.named at good
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 _ is
  simp only [pre] at good
  generalize s.toString = nm at spelled ask good ⊢
  subst spelled
  have at_ : c.places.edge["__start_"++nm]? = some start := HashMap.mem_toList_iff_getElem?_eq_some.mp mem
  by_cases merged : ∃ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 ∧ outputName c.program.atoms[i]!.data.name = nm ∧ Case.mergeable (c.data i) = true
  · obtain ⟨parts,are,one,first⟩ := ask.merged merged
    rw [are]
    cases stop : c.places.edge["__stop_"++nm]? with
    | none => exact first start at_ stop
    | some b => exact Bool.or_eq_true_iff.mpr (.inl one)
  -- Every part is a piece now.
  have there : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → outputName c.program.atoms[i]!.data.name = nm → i ∈ placed c.program kept :=
    fun i lt sz nm_ => (ask.there i lt sz nm_).elim (·.2) fun m => absurd ⟨i,lt,sz,nm_,m⟩ merged
  have fine := h.conditions (n := "section ranges") (b := l.ranges) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  unfold LayoutResult.ranges at fine
  obtain ⟨byname,byroom⟩ := Bool.and_eq_true_iff.mp fine
  have firsts : (l.pairs c.program kept).map (·.2) = l.pieces := List.map_snd_zip (by rw [h.length]; exact Nat.le_refl _)
  have stops {b : Nat} (e : c.places.edge["__stop_"++nm]? = some b) : l.names.lookup ("__stop_"++nm) = some b := lookup_mem names (edge e)
  cases own : (l.pairs c.program kept).filter (member nm) with
  | nil =>
    -- No room has the name.
    have none_ : l.called nm = none := by
      unfold LayoutResult.called
      rw [Option.map_eq_none_iff,List.find?_eq_none]
      intro rp mr yes
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at yes
      have := List.all_eq_true.mp byroom rp mr
      simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',yes.1,ask.spoken,yes.2,false_or,Bool.true_eq_false,or_false] at this
      rcases this with pool|piece
      · have : rp.1 ∈ l.rooms := by
          unfold LayoutImage.all at mr
          exact Array.mem_toList_iff.mp (List.of_mem_zip mr).1
        exact merged (ask.pools _ this yes.1 pool)
      · obtain ⟨t,mt,k⟩ := List.any_eq_true.mp piece
        rw [← firsts] at mt
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mt
        have : z ∈ (l.pairs c.program kept).filter (member nm) := List.mem_filter.mpr ⟨mz,k⟩
        rw [own] at this; cases this
    have parts := h.parts_of nm (k := 0) there fun z mz k => by
      have : z ∈ (l.pairs c.program kept).filter (member nm) := List.mem_filter.mpr ⟨mz,k⟩
      rw [own] at this; cases this
    rw [own] at parts
    rw [parts]
    unfold LayoutResult.bounds at good
    rw [none_] at good
    cases stop : c.places.edge["__stop_"++nm]? with
    | none => simp [ordered]
    | some b =>
      rw [stops stop] at good
      have := beq_iff_eq.mp good
      subst this
      simp [ordered,Case.fills,Case.inTurn]
  | cons z zs =>
    have mz := List.mem_filter.mp (show z ∈ (l.pairs c.program kept).filter (member nm) by rw [own]; simp)
    have kz := mz.2
    unfold member at kz
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at kz
    have piece := (h.pair mz.1).2.2.1
    have asks := List.all_eq_true.mp byname nm (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,piece,kz.2⟩,ask.spoken⟩))
    obtain ⟨r,p,ir,ip,nr,al,le,home,count,holds,called⟩ := h.home asks piece kz.1 kz.2
    obtain ⟨r',p',ir',ip',-,big,-,-⟩ := h.within piece kz.1
    obtain rfl := Option.some.inj (ip.symm.trans ip')
    have full : p.size ≠ 0 := room_nonempty kz.1 big
    have member_ : ∀ y ∈ l.pairs c.program kept, member nm y = true → y.2.room = z.2.room := fun y my k => home y.2 (h.pair my).2.2.1 k
    rw [h.parts_of nm there member_]
    rw [h.row_of (fun s ms k => home s ms k) count] at holds
    generalize sorted : ordered ((l.pairs c.program kept).filter (member nm)) = zs at holds ⊢
    have inside : ∀ y ∈ zs, y ∈ l.pairs c.program kept ∧ member nm y = true := fun y my => by
      rw [← sorted] at my
      exact List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp my)
    have parts : ∀ y ∈ zs, l.address y.2 = p.addr+y.2.offset ∧ p.addr % y.2.align = 0 ∧ y.2.size = (c.data y.1).size ∧ y.2.align = (c.data y.1).align := by
      intro y my
      obtain ⟨mp,k⟩ := inside y my
      exact h.pair_place mp (member_ y mp k) ir ip al
    -- A room with only merged constants would have a merged part.
    have pool : r.pool = false := by
      cases e : r.pool with
      | false => rfl
      | true => exact absurd (ask.pools r (Array.mem_of_getElem? ir) nr e) merged
    simp only [pool,Bool.false_or] at holds
    obtain ⟨o,io,holds⟩ := of_any holds
    have some_ : zs ≠ [] := by
      rw [← sorted]; intro e
      have := (List.mergeSort_perm ((l.pairs c.program kept).filter (member nm)) fun a b => decide (a.2.offset ≤ b.2.offset)).length_eq
      unfold ordered at e
      rw [e,own] at this; simp at this
    cases zs with
    | nil => exact absurd rfl some_
    | cons y ys =>
    have : o = p := by
      have hy := inside y (by simp)
      simp only [List.map_cons,List.head?_cons,Option.bind_some,member_ y hy.1 hy.2,ip,Option.some.injEq] at io
      exact io.symm
    subst this
    obtain ⟨fill,order⟩ := Bool.and_eq_true_iff.mp holds
    unfold LayoutResult.bounds at good
    rw [called full] at good
    simp only [Bool.and_eq_true,beq_iff_eq] at good
    obtain ⟨rfl,last⟩ := good
    cases stop : c.places.edge["__stop_"++nm]? with
    | none =>
      have f := fills_head (by simpa using fill)
      obtain ⟨a,d,-,al'⟩ := parts y (by simp)
      have up := aligned_step (off := 0) d
      rw [← f,Nat.add_zero] at up
      simp [← al',up,a]
    | some b =>
      rw [stops stop] at last
      obtain rfl := beq_iff_eq.mp last
      have whole_ : c.fills ((y::ys).map fun z => (z.1,l.address z.2)) o.addr (o.addr+o.size) = true := by
        unfold Case.fills
        unfold LayoutRooms.fills at fill
        exact beq_iff_eq.mpr (filled (y::ys) 0 o.size parts (beq_iff_eq.mp fill))
      have own_ : ∀ w ∈ y::ys, ((c.places.base[((c.program.atoms[w.1]!.file,(c.data w.1).link) : Section)]?).filter fun _ => (c.data w.1).flags &&& 0x80 != 0) = l.owner w.2 :=
        fun w mw => (h.owned (inside w mw).1 (ask.plain w (inside w mw).1 (inside w mw).2)).symm
      simp only [Bool.or_eq_true]
      refine .inr (Bool.and_eq_true_iff.mpr ⟨whole_,?_⟩)
      have any_ : (((y::ys).map fun z => (z.1,l.address z.2)).any fun (i,_) =>
          ((c.places.base[((c.program.atoms[i]!.file,(c.data i).link) : Section)]?).filter fun _ => (c.data i).flags &&& 0x80 != 0).isSome) =
          (((y::ys).map (·.2)).any fun s => (l.owner s).isSome) := by
        rw [List.any_map,List.any_map,Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
        exact exists_congr fun w => and_congr_right fun mw => by simp only [Function.comp,own_ w mw]
      dsimp only at any_ ⊢
      rw [any_]
      split at order
      · next t =>
        rw [ite_eq_left t]
        rw [← List.map_drop,List.zip_map,List.all_map,List.all_eq_true] at order ⊢
        intro w mw
        have := order w mw
        have a := own_ w.1 (List.of_mem_zip mw).1
        have b := own_ w.2 (List.mem_of_mem_drop (List.of_mem_zip mw).2)
        simp only [Function.comp,Prod.map] at this ⊢
        simp only [a,b]
        exact this
      · next t =>
        rw [ite_eq_right t]
        exact turns _ (fun a ma b mb => h.turned orderly (inside a ma).1 (inside b mb).1) order

/-- GCC's tables between its own symbols. 122 keeps all parts or none, and nobody merges them. -/
theorem startup_tables (h : Laid c kept x l more)
    (both : ∀ name ∈ [".tm_clone_table",".ctors",".dtors",".jcr"], (∀ i < c.program.atoms.size, c.program.atoms[i]!.data.name = name → i ∈ placed c.program kept) ∨
      ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.name = name → i ∉ (l.rows c.program kept ++ more).map (·.1)) : c.walked = true := by
  unfold Case.walked
  rw [List.all_eq_true]
  intro name mem
  dsimp only
  rcases both name mem with all|none_
  case inr =>
    -- None is there.
    have : ((List.range c.program.atoms.size).filter fun i => c.program.atoms[i]!.data.name == name).filterMap (fun i =>
        (c.places.base[((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section)]?).map (i,·)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro i mi
      obtain ⟨lt,k⟩ := List.mem_filter.mp mi
      rw [Option.map_eq_none_iff]
      cases e : c.places.base[((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section)]? with
      | none => rfl
      | some a => exact absurd (List.mem_map.mpr ⟨_,h.only (List.mem_range.mp lt) e,rfl⟩) (none_ i (List.mem_range.mp lt) (beq_iff_eq.mp k))
    simp only [this,List.isEmpty_nil,Bool.true_or]
  have firsts : (l.pairs c.program kept).map (·.1) = placed c.program kept := List.map_fst_zip (by rw [h.length]; exact Nat.le_refl _)
  have seconds : (l.pairs c.program kept).map (·.2) = l.pieces := List.map_snd_zip (by rw [h.length]; exact Nat.le_refl _)
  have named {z : Nat × Piece} (mz : z ∈ l.pairs c.program kept) : z.2.name = c.program.atoms[z.1]!.data.name :=
    (congrArg LayoutPart.name (h.pair mz).1).trans (source_same _ _).2
  have all_ : (List.range c.program.atoms.size).filter (fun i => c.program.atoms[i]!.data.name == name) =
      ((l.pairs c.program kept).filter fun z => z.2.name == name).map (·.1) := by
    rw [List.filter_congr (l := l.pairs c.program kept) (q := (fun i => c.program.atoms[i]!.data.name == name) ∘ (·.1)) fun z mz => by simp only [Function.comp,named mz]]
    rw [← List.filter_map,firsts]
    unfold placed
    rw [List.filter_filter]
    refine List.filter_congr fun i mi => ?_
    cases t : c.program.atoms[i]!.data.name == name with
    | false => simp
    | true =>
      have := mem_placed.mp (all i (List.mem_range.mp mi) (beq_iff_eq.mp t))
      simp [this.2.1,this.2.2]
  have found : ((List.range c.program.atoms.size).filter fun i => c.program.atoms[i]!.data.name == name).filterMap (fun i =>
        (c.places.base[((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section)]?).map (i,·)) =
      ((l.pairs c.program kept).filter fun z => z.2.name == name).map fun z => (z.1,l.address z.2) := by
    rw [all_,List.filterMap_map]
    have : ∀ zs : List (Nat × Piece), (∀ z ∈ zs, z ∈ l.pairs c.program kept) → zs.filterMap ((fun i =>
        (c.places.base[((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section)]?).map (i,·)) ∘ (·.1)) = zs.map fun z => (z.1,l.address z.2) := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs ih =>
        intro inside
        rw [List.filterMap_cons]
        simp only [Function.comp,(h.pair (inside z (by simp))).2.2.2,Option.map_some,List.map_cons]
        exact congrArg _ (ih fun y my => inside y (by simp [my]))
    exact this _ fun z mz => (List.mem_filter.mp mz).1
  simp only [found]
  simp only [all_,List.length_map]
  have fine := List.all_eq_true.mp (h.rooms ("startup tables",LayoutRooms.walked l.pieces) (by simp [LayoutRooms.parts])) name mem
  have parts : l.pieces.filter (·.name == name) = ((l.pairs c.program kept).filter fun z => z.2.name == name).map (·.2) := by
    conv => lhs; rw [← seconds]
    rw [List.filter_map]; rfl
  rw [parts] at fine
  generalize got : (l.pairs c.program kept).filter (fun z => z.2.name == name) = zs at fine ⊢
  cases zs with
  | nil => simp
  | cons z zs =>
    obtain ⟨one,fill⟩ := Bool.and_eq_true_iff.mp fine
    have inside : ∀ y ∈ z::zs, y ∈ l.pairs c.program kept := fun y my => by rw [← got] at my; exact (List.mem_filter.mp my).1
    have fits_ := h.rooms ("places in the rooms",LayoutRooms.fits l.rooms l.pieces) (List.mem_cons_self ..)
    obtain ⟨r,ir,-⟩ := of_any (List.all_eq_true.mp fits_ z.2 (h.pair (inside z (by simp))).2.2.1)
    obtain ⟨p,ip,-,al,-⟩ := h.kept_rooms ir
    have places : ∀ y ∈ z::zs, l.address y.2 = p.addr+y.2.offset ∧ p.addr % y.2.align = 0 ∧ y.2.size = (c.data y.1).size ∧ y.2.align = (c.data y.1).align := by
      intro y my
      have same : y.2.room = z.2.room := beq_iff_eq.mp (List.all_eq_true.mp one y.2 (List.mem_map.mpr ⟨y,my,rfl⟩))
      exact h.pair_place (inside y my) same ir ip al
    unfold LayoutRooms.fills at fill
    have run := filled (z::zs) z.2.offset _ places (beq_iff_eq.mp fill)
    simp only [Bool.or_eq_true]
    refine .inr (Bool.and_eq_true_iff.mpr ⟨by simp,?_⟩)
    unfold Case.fills
    rw [List.map_cons] at run ⊢
    refine beq_iff_eq.mpr ?_
    rw [(places z (by simp)).1] at run ⊢
    refine run.trans (congrArg some ?_)
    cases last : (z::zs).getLast? with
    | none => simp at last
    | some y =>
      have my := List.mem_of_getLast? last
      have a : ((z::zs).map fun z => (z.1,l.address z.2)).getLast? = some (y.1,l.address y.2) := by rw [List.getLast?_map,last]; rfl
      have b : ((z::zs).map (·.2)).getLast? = some y.2 := by rw [List.getLast?_map,last]; rfl
      rw [List.map_cons,(places z (by simp)).1] at a
      rw [List.map_cons] at b
      simp only [a,b,Option.map_some,Option.getD_some]
      rw [(places y my).1,(places y my).2.2.1]
      omega

/-- The entry point follows from the address of its section. 85b proves that Bald's entry is the value of the symbol. -/
theorem entry_point (h : Laid c kept x l more) {k : Key} {g n off i : Nat} (name : c.link.source.index[c.options.entry.getD "_start"]? = some k)
    (inside : c.place k = .inside g n off) (is : i ∈ placed c.program kept) (own : (c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) = (g,n))
    (value : ∀ z ∈ l.pairs c.program kept, z.1 = i → c.view.start = l.address z.2+off) : c.enters = true := by
  obtain ⟨m,at_⟩ := List.mem_iff_getElem?.mp is
  obtain ⟨s,piece,-⟩ := h.piece at_
  have mem : (i,s) ∈ l.pairs c.program kept := List.mem_iff_getElem?.mpr ⟨m,by unfold LayoutResult.pairs; rw [List.getElem?_zip_eq_some]; exact ⟨at_,piece⟩⟩
  have base := (h.pair mem).2.2.2
  dsimp only at base
  rw [own] at base
  unfold Case.enters
  simp only [name,Option.map_some,inside,Case.begins,Case.home,base,value _ mem rfl,beq_self_eq_true]

#print axioms section_ranges
#print axioms startup_tables
#print axioms entry_point
end SystemLink.Stages
