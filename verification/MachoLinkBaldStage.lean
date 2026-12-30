import MachoLinkBaldRequests

/-! The stage `Pointers` of the claim about Mach-O links, and its cells, from the rows that Bald writes. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning MachoLink.Image

/-- **What Bald's rows are for**: `fields` are those for pointers in the inputs, and `cells` are the cells that dyld fills in, each with its symbol and the alias that it is for, if any. `now` is
what the image holds. -/
structure Rowed (l : Link) (x : Seen) (im : Image) (places : Nat → Piece × Nat × Fixup → Prop) (now : Nat → Int) (q : Requests) (fields : List (Nat × Order)) (cells : List (Nat × Referent × Option String)) : Prop where
  table : q.table.Perm (fields++cells.map fun c => (c.1,orderOf l c.2.1 0 c.2.2))
  /-- Each pointer has its row, and the image holds what its formula says. -/
  has : ∀ z file q y stored, Site l x im places z file q y stored → (z,order l file stored q) ∈ fields ∧ (∀ v, y.to = .here v → now z = v) ∧
    (∀ s n a, q.target = .symbol s → y.to = .bound s n → l.address im x.view.base (l.job.resolved.referent file s) = some a →
      now z = a+(Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend)) ∧ Settled l file q y
  /-- Each row is for a pointer. -/
  only : ∀ z o, (z,o) ∈ fields → ∃ file q y stored, Site l x im places z file q y stored ∧ o = order l file stored q
  /-- A row that touches a piece is in it. -/
  whole : ∀ z o, (z,o) ∈ fields → ∀ i a, im.at i = some a → a < z+8 → z < a+l.pieces.all[i]!.size → ∃ file q y stored, Field l x im i z file q y stored
  /-- Cells are apart from the pieces. -/
  apart : ∀ c ∈ cells, ∀ i a, im.at i = some a → a < c.1+8 → ¬ c.1 < a+l.pieces.all[i]!.size
  each : ∀ c ∈ cells, x.cells c.1 = true ∧
    ((∃ p, l.job.resolved.home c.2.1 = .outside p) ∨ ∃ a : Nat, l.address im x.view.base c.2.1 = some a ∧ now c.1 = a)
  /-- Something that is kept needs the cell. -/
  used : ∀ z n via, (z,.global n,via) ∈ cells → n ∈ l.uses im ∧ ∀ m ∈ via, m ∈ l.uses im

/-- An order by name is for the symbol's name, or for that of the alias. -/
theorem orderOf_names {l : Link} {n name : String} {via : Option String} {a addend : Int}
    (is : orderOf l (.global n) a via = .bind name addend ∨ orderOf l (.global n) a via = .share name addend) : n = name ∨ via = some name := by
  unfold orderOf at is
  dsimp only at is
  split at is
  · simp at is; exact .inl is.1
  · split at is <;> simp at is
    cases via <;> simp_all

/-- A pointer to a symbol by name is a use of it. -/
theorem uses_site {l : Link} {x : Seen} {im : Image} {places} {z file : Nat} {q : Fixup} {y stored} (h : Site l x im places z file q y stored) {name : String} {addend : Int}
    (is : order l file stored q = .bind name addend ∨ order l file stored q = .share name addend) : name ∈ l.uses im := by
  obtain ⟨s,target,ref⟩ : ∃ s, q.target = .symbol s ∧ (l.job.resolved.referent file s = .global name ∨ l.via file s = some name) := by
    unfold order at is
    split at is
    · simp at is
    · rename_i s target
      refine ⟨s,target,?_⟩
      cases ref : l.job.resolved.referent file s with
      | own f k => rw [ref] at is; simp [orderOf] at is
      | «global» n => rw [ref] at is; exact (orderOf_names is).imp_left (congrArg _)
  unfold Link.uses
  simp only [List.mem_append]
  cases h with
  | entry _ runs _ _ =>
    refine .inl (.inl (.inr (List.mem_flatMap.mpr ⟨_,runs,?_⟩)))
    simp only [target]
    rcases ref with ref | ref <;> simp [ref]
  | @field i h =>
    obtain ⟨a,here_,_,k,_,mem,_⟩ := h.kept
    have bound : i < l.pieces.all.size := by
      rcases Nat.lt_or_ge i l.pieces.all.size with lt | ge
      · exact lt
      · have : l.pieces.all[i]! = default := by simp [Nat.not_lt.mpr ge]
        rw [this] at mem
        cases (show (q,k) ∈ ([] : List (Fixup × Nat)) from mem)
    refine .inl (.inl (.inl ?_))
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr bound,?_⟩
    simp only [here_,Option.isNone_some,Bool.false_eq_true,ite_false,h.file,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine List.mem_flatMap.mpr ⟨q,?_,?_⟩
    · exact (List.mem_zipIdx mem).2.2 ▸ List.getElem_mem _
    · simp only [target]
      rcases ref with ref | ref <;> simp [ref]

/-- **The rows give the stage**, what each cell has to be, and the functions of tables that dyld calls. -/
theorem stage {l : Link} {b : ByteArray} {v : View} {c : Runtime.Contents} {im : Image} {now : Nat → Int} {q : Requests} {fields : List (Nat × Order)}
    {cells : List (Nat × Referent × Option String)} {weak : String → Bool} {chains : Bool} {places} (h : Rowed l (seen b v c) im places now q fields cells) (known : q.Known l v weak)
    (same : v.pointers.toList.Perm (if chains then q.chained now weak else q.classic now weak)) (plain : l.job.arch ≠ .arm64e)
    (outside : ∀ f i p, l.job.resolved.home (.own f i) ≠ .outside p) :
    l.Pointers (seen b v c) im ∧ (∀ z r via, (z,r,via) ∈ cells → l.Cell (seen b v c) im r z via) ∧ ∀ z f, places z f → f ∈ l.runs 9 ++ l.runs 0xa →
      (∃ renamed y stored, l.field (seen b v c) im f.1 f.2.1 0 f.2.2 { renamed } = .ok (.pointer y) ∧ Settled l f.2.1 f.2.2 y ∧
        CoreLink.field f.1.data f.2.2.offset 8 = .ok stored) →
      (seen b v c).words z ∈ l.starts (seen b v c) im f := by
  have planned : Planned l (seen b v c) im chains now q.table := {
    fields := fun i z file q' y stored f => by
      obtain ⟨m,rest⟩ := h.has z file q' y stored (.field f)
      exact ⟨h.table.mem_iff.mpr (List.mem_append_left _ m),rest.1,rest.2.1⟩
    settled := fun i z file q' y stored f => (h.has z file q' y stored (.field f)).2.2.2
    only := fun z o m i a at' lo hi => by
      rcases List.mem_append.mp (h.table.mem_iff.mp m) with m | m
      · exact h.whole z o m i a at' lo hi
      · replace m := List.mem_map.mp m
        obtain ⟨d,md,is⟩ := m
        cases is
        exact absurd hi (h.apart d md i a at' lo)
    words := fun z o m => q.words_right known now same m
    listed := fun p m => q.listed same m }
  refine ⟨⟨fun i a outs at' out => filled_right planned plain outside at' out,fun p m o name addend is _ => .inl ?_⟩,fun z r via m => ?_,fun z f at_ runs run => ?_⟩
  · obtain ⟨z,row⟩ := q.named same m is
    have inside : ∀ ord, (z,ord) ∈ q.table → ord = .bind name addend ∨ ord = .share name addend → name ∈ l.uses im := by
      intro ord m is
      rcases List.mem_append.mp (h.table.mem_iff.mp m) with m | m
      · obtain ⟨file,q',y,stored,f,rfl⟩ := h.only z ord m
        exact uses_site f is
      · replace m := List.mem_map.mp m
        obtain ⟨⟨z',r,via⟩,mr,same_⟩ := m
        cases same_
        cases r with
        | own f k => simp [orderOf] at is
        | «global» n =>
          obtain ⟨own,other⟩ := h.used _ _ _ mr
          rcases orderOf_names is with e | e
          · exact e ▸ own
          · exact other _ e
    exact row.elim (inside _ · (.inl rfl)) (inside _ · (.inr rfl))
  · obtain ⟨cell,at_⟩ := h.each _ m
    have constant : ∀ n, l.job.resolved.home r ≠ .absolute n := by
      intro n e
      rcases at_ with ⟨p,h⟩ | ⟨a,h,_⟩
      · rw [e] at h; cases h
      · simp [Link.address,Link.resolve,e] at h
    exact cell_right planned outside ⟨cell,.inr ⟨constant,h.table.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)),at_⟩⟩
  · obtain ⟨p,file,q'⟩ := f
    obtain ⟨renamed,y,stored,run,settled,get⟩ := run
    obtain ⟨m,holds,own,_⟩ := h.has z file q' y stored (.entry at_ runs run settled get)
    obtain ⟨_,_,_,_,stored',get',asks⟩ := pointer_is plain run
    cases get.symm.trans get'
    obtain ⟨ws,wants,there⟩ := order_right (chained := chains) asks outside holds own settled
    rw [planned.words z _ (h.table.mem_iff.mpr (List.mem_append_left _ m))]
    refine List.mem_flatMap.mpr ⟨renamed,by cases renamed <;> simp,?_⟩
    simp only [run,wants,Option.getD_some]
    exact there
#print axioms stage

/-- **The rows for pointers in objects are right**: `t` has those that the claim wants, once each, and no others. -/
structure Pointed (x : Selected) (l : Link) (s : Seen) (im : Image) (places : Nat → Piece × Nat × Fixup → Prop) (t : List (Nat × Order)) : Prop where
  once : (t.map (·.1)).Nodup
  /-- Each pointer has its row. -/
  has : ∀ z file q y stored, Site l s im places z file q y stored → (x.object file).isSome = true → (z,order l file stored q) ∈ t
  /-- Each row is for a pointer. -/
  just : ∀ z o, (z,o) ∈ t → ∃ file q y stored, Site l s im places z file q y stored ∧ (x.object file).isSome = true ∧ o = order l file stored q
  whole : ∀ z o, (z,o) ∈ t → ∀ i a, im.at i = some a → a < z+8 → z < a+l.pieces.all[i]!.size → ∃ file q y stored, Field l s im i z file q y stored

/-- **The rows for what the linker adds**: `own` are those for pointers in the pieces that it makes, such as the names that stubs for selectors read,
and `cells` are the cells, each with its symbol and the alias that it is for, if any. Whoever places them owes this. -/
structure Added (x : Selected) (l : Link) (s : Seen) (im : Image) (places : Nat → Piece × Nat × Fixup → Prop) (now : Nat → Int) (rest own : List (Nat × Order)) (cells : List (Nat × Referent × Option String)) : Prop where
  table : rest.Perm (own++cells.map fun c => (c.1,orderOf l c.2.1 0 c.2.2))
  once : (rest.map (·.1)).Nodup
  /-- They aren't in the pieces of objects. -/
  free : ∀ z o, (z,o) ∈ rest → ∀ file q y stored, Site l s im places z file q y stored → x.object file = none
  has : ∀ z file q y stored, Site l s im places z file q y stored → x.object file = none → (z,order l file stored q) ∈ own
  just : ∀ z o, (z,o) ∈ own → ∃ file q y stored, Site l s im places z file q y stored ∧ o = order l file stored q
  whole : ∀ z o, (z,o) ∈ own → ∀ i a, im.at i = some a → a < z+8 → z < a+l.pieces.all[i]!.size → ∃ file q y stored, Field l s im i z file q y stored
  apart : ∀ c ∈ cells, ∀ i a, im.at i = some a → a < c.1+8 → ¬ c.1 < a+l.pieces.all[i]!.size
  each : ∀ c ∈ cells, s.cells c.1 = true ∧
    ((∃ p, l.job.resolved.home c.2.1 = .outside p) ∨ ∃ a : Nat, l.address im s.view.base c.2.1 = some a ∧ now c.1 = a)
  /-- Something that is kept needs the cell. -/
  used : ∀ z n via, (z,.global n,via) ∈ cells → n ∈ l.uses im ∧ ∀ m ∈ via, m ∈ l.uses im

/-- The image holds what the formula of each pointer says. -/
def Stored (l : Link) (s : Seen) (im : Image) (places : Nat → Piece × Nat × Fixup → Prop) (now : Nat → Int) : Prop := ∀ z file q y stored, Site l s im places z file q y stored →
  (∀ v, y.to = .here v → now z = v) ∧ (∀ k n a, q.target = .symbol k → y.to = .bound k n → l.address im s.view.base (l.job.resolved.referent file k) = some a →
    now z = a+(Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend)) ∧ Settled l file q y

/-- Together they are all rows. -/
theorem rowed {x : Selected} {l : Link} {s : Seen} {im : Image} {now : Nat → Int} {q : Requests} {t rest own : List (Nat × Order)} {cells : List (Nat × Referent × Option String)}
    {places} (h : Pointed x l s im places t) (h' : Added x l s im places now rest own cells) (all : q.table.Perm (t++rest)) (stored : Stored l s im places now) :
    Rowed l s im places now q (t++own) cells ∧ (q.table.map (·.1)).Nodup := by
  constructor
  · exact {
      table := all.trans (by rw [List.append_assoc]; exact h'.table.append_left t)
      has := fun z file p y w f => by
        refine ⟨?_,stored z file p y w f⟩
        cases o : x.object file with
        | some _ => exact List.mem_append_left _ (h.has z file p y w f (by simp [o]))
        | none => exact List.mem_append_right _ (h'.has z file p y w f o)
      only := fun z o m => by
        rcases List.mem_append.mp m with m | m
        · obtain ⟨file,p,y,w,f,_,is⟩ := h.just z o m
          exact ⟨file,p,y,w,f,is⟩
        · exact h'.just z o m
      whole := fun z o m => (List.mem_append.mp m).elim (h.whole z o) (h'.whole z o)
      apart := h'.apart, each := h'.each, used := h'.used }
  · rw [(all.map _).nodup_iff,List.map_append,List.nodup_append]
    refine ⟨h.once,h'.once,?_⟩
    rintro a ma c mc rfl
    obtain ⟨⟨_,o⟩,m,rfl⟩ := List.mem_map.mp ma
    obtain ⟨⟨_,o'⟩,m',eq⟩ := List.mem_map.mp mc
    obtain ⟨file,p,y,w,f,some_,_⟩ := h.just _ _ m
    rw [h'.free _ _ m' file p y w (by have eq : _ = _ := eq; dsimp only at eq; rw [eq]; exact f)] at some_
    cases some_
#print axioms rowed
end MachoLink.Bald
