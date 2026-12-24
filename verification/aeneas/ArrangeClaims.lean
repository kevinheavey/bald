import TableRows
import CommonRows
import NumberedRows
import CommandOrder
import TlsParts
import ThreadSections
import LeftOut

/-! Stage 83 for GNU mode. `Supplied` lists what is still assumed about Bald's `arrange`: it runs the proved binners,
the proved sort of constructors and the proved packing of COMMON symbols, and stores their results in its tables.
`whole` proves the first part of `ArrangeClaim` from it. -/
open LinkReference
namespace ArrangeClaims
open StoreInput BinDelivers BaldStage DeliverSteps
open LinkResolve hiding Demand
variable {σ : Type} [bald_output_apply_types.Foreign σ]

/-- One run of `arrange`. -/
structure Ran (d : BaldStage.Demand) (raw : List ByteArray) (sizes : List Nat) (s : Sections) (m : BaldStage.Match) (b : BaldStage.Binding σ) (t : Target) where
  out : Nat → Nat
  last : bald_layout_bin_serial.bald_layout_script_types.OutSecs
  all : List Place
  meant : Place → BinDelivers.Part
  mine : Nat → List Place
  tail : Nat → List Tail
  /-- The file and the number of an input. -/
  spot : BinDelivers.Part → Nat × Nat
  /-- The binners store sections with contents, -/
  stands : ∀ a ∈ all, Loaded a → BaldStage.Stands raw m (spot (meant a)) (meant a)
  /-- and go through the files in order, and through the sections of each file. -/
  visited : all.Pairwise fun a c => Loaded a → Loaded c → ConstructorOrder.earlier (spot (meant a)) (spot (meant c))
  /-- `meant` has the name, the flags and the size that the reference reads. -/
  described : ∀ files, Equivalence.Contents d files → ∀ a ∈ all, Loaded a → BaldStage.Shows files t.job.source.input (meant a)
  /-- It is the part of the program, if the program has this section. -/
  own : ∀ a ∈ all, Loaded a → ∀ r ∈ t.job.parts ++ t.tls, r.block.id = (meant a).block.id → meant a = r
  /-- Bald drops sections with SHF_EXCLUDE and those of a group that lost, and keeps unwind records elsewhere. -/
  wanted : ∀ a ∈ all, Loaded a → (meant a).flags &&& 0x80000000 = 0 ∧ LinkObjects.isUnwind (meant a).name = false ∧
    b.dropped (spot (meant a)).1 (spot (meant a)).2 = false
  kept : Kept d sizes s m b t out last all meant mine tail
  /-- Each input has a row with its slot. Without a sort it is the row of the binner (`PlacedClasses.class_placed`).
  After one, `StoredOffsets.store_exact` stored the offset that `OffsetAssign.assign_exact` gave. -/
  rows : ∀ k, ((∀ a ∈ mine k, mine k = all.filter (·.2.1 == a.2.1)) ∧ ∀ a ∈ mine k, TableRows.Row s m (meant a) k a.2.2) ∨
    ∀ e ∈ (mine k).zip (TableRows.slots meant (mine k)), TableRows.Row s m (meant e.1) k e.2
  /-- An output section has thread-local inputs only, or none
  (`ThreadSections.alike` for the serial binner, `RunKinds.gnu_alike` for the parallel one). -/
  kinds : ∀ a ∈ all, ∀ c ∈ all, c.2.1 = a.2.1 → ThreadSections.tls c.1.flags = ThreadSections.tls a.1.flags
  /-- Merged sections and COMMON symbols do not go to one with thread-local data. -/
  others : ∀ a ∈ all, Loaded a → meant a ∈ t.tls → ∀ p ∈ t.job.parts, (∀ c ∈ all, Loaded c → meant c ≠ p) →
    out p.block.id ≠ out (meant a).block.id
  /-- Output sections have small numbers. -/
  small : ∀ p, Copied s m t p → out p.block.id < 2^32 - 3
  /-- What a step appends to a section: pieces, a block of COMMON symbols, and pieces. The table of COMMON symbols has the
  offsets of the block, which `CommonPack.pack_exact` packs from the end of the section on. -/
  blocks : ∀ k, ∃ (before : List Tail) (cs : List BinDelivers.Part) (after : List Tail), tail k = before ++ (cs.map .part ++ after) ∧
    (∀ e ∈ cs.zip (RunPacking.pack (RunPacking.pack 0 ((pieces meant (mine k) before).map Prod.snd)).2 (cs.map fun p => (BaldStage.cargo p).2)).1,
      CommonRows.Row s b t.job.source.input e.1 k e.2) ∧
    /- The other part is the note for a build ID. -/
    ∀ q n, .part q ∈ before ++ after → (BaldStage.cargo q,n) ∈ BaldStage.slotted (pieces meant (mine k) (tail k)) →
      ∀ es, BaldStage.Spot s m b t.job.source.input es q.block.id (k,n)
  /-- Bald merges no section without bytes. -/
  zeros : ∀ p ∈ t.job.parts, p.zeroFill = true → Copied s m t p
  /-- Constructors and the pieces of `.init` and `.fini` are inputs of the binners. -/
  held : ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome ∨ LinkObjects.startup p.name p.flags = true →
    ∃ a ∈ mine (out p.block.id), meant a = p
  /-- `ConstructorSort.sort_exact` sorted the constructors. -/
  sorted : (∀ p ∈ t.job.parts, Order.numbered p.name = true) → ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome →
    ((mine (out p.block.id)).map fun a => ArrayRows.entry spot (meant a)).Pairwise fun x y => ¬ConstructorOrder.Below y x
  /-- Nothing sorts `.init` and `.fini`. -/
  unsorted : ∀ k, ∀ a ∈ mine k, (meant a).name ∈ [".init",".fini"].map LinkReserved.ascii → mine k = all.filter (·.2.1 == a.2.1)

/-- Everything that the proof of stage 83 assumes. -/
def Supplied (s : Stages σ) : Prop :=
  ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ t, Knows p.settings d raw p.files m p.binding p.live t → Scanned t → Nonempty (Ran d raw sizes o m p.binding t)

variable {d : BaldStage.Demand} {raw : List ByteArray} {sizes : List Nat} {s : Sections} {m : BaldStage.Match} {b : BaldStage.Binding σ} {t : Target}

/-- What later steps append has the places of the tables, too. -/
theorem Ran.rest (R : Ran d raw sizes s m b t) (k : Nat) (q : BinDelivers.Part) (n : Nat) (mq : .part q ∈ R.tail k)
    (me : (BaldStage.cargo q,n) ∈ BaldStage.slotted (pieces R.meant (R.mine k) (R.tail k))) (es) :
    BaldStage.Spot s m b t.job.source.input es q.block.id (k,n) := by
  obtain ⟨before_,cs,after,shape,rows,others⟩ := R.blocks k
  have split : pieces R.meant (R.mine k) (R.tail k) = pieces R.meant (R.mine k) before_ ++ (cs.map BaldStage.cargo ++ after.map Tail.cargo) := by
    have same : (cs.map Tail.part).map Tail.cargo = cs.map BaldStage.cargo := by rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
    simp only [pieces,shape,List.map_append,same,List.append_assoc]
  by_cases common : q ∈ cs
  · have once := R.kept.once k
    rw [split] at once me
    exact CommonRows.block_spots once (Eq.refl _) rows q common n me
  · refine others q n ?_ me es
    rw [shape] at mq
    simp only [List.mem_append,List.mem_map] at mq ⊢
    rcases mq with h | ⟨_,h,e⟩ | h
    · exact .inl h
    · cases e; exact absurd h common
    · exact .inr h

/-- Thread-local data has output sections of its own. -/
theorem Ran.alone (R : Ran d raw sizes s m b t) (chosen : Selects d t) : ∀ a ∈ R.all, Loaded a → R.meant a ∈ t.tls →
    ∀ p ∈ t.job.parts, R.out p.block.id ≠ R.out (R.meant a).block.id := by
  intro a ma la mt p mp near
  by_cases stored : ∃ c ∈ R.all, Loaded c ∧ R.meant c = p
  · obtain ⟨c,mc,lc,rfl⟩ := stored
    have same := R.kinds a ma c mc ((R.kept.numbers c mc a ma lc la).mp near)
    have bits (x : Place) (mx : x ∈ R.all) (lx : Loaded x) : LinkObjects.isTls (R.meant x).flags = decide (ThreadSections.tls x.1.flags ≠ 0#64) := by
      rw [← (R.kept.means x mx lx).flags,LinkObjects.isTls,Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq,not_iff_not,← BitVec.toNat_inj]
      rfl
    have yes := chosen.kinds.1 _ mt
    have no := chosen.kinds.2 (List.ne_nil_of_mem mt) _ mp
    rw [bits a ma la] at yes
    rw [bits c mc lc,same,yes] at no
    cases no
  · exact R.others a ma la mt p mp (fun c mc lc eq => stored ⟨c,mc,lc,eq⟩) near

theorem Ran.once (R : Ran d raw sizes s m b t) (k : Nat) : ((R.mine k).map R.meant).Nodup := by
  cases shape : R.mine k with
  | nil => simp
  | cons a rest =>
    obtain ⟨ma,la,home⟩ := R.kept.members k a (by rw [shape]; exact List.mem_cons_self)
    obtain ⟨_,_,made⟩ := R.kept.made a ma la
    have perm := made.sorted
    rw [home] at perm
    rw [← shape]
    refine ((perm.map R.meant).nodup_iff).mpr (List.pairwise_map.mpr ?_)
    refine List.Pairwise.imp_of_mem ?_ (R.visited.sublist List.filter_sublist)
    intro x y mx my apart eq
    have lx := (R.kept.members k x (perm.mem_iff.mpr mx)).2.1
    have ly := (R.kept.members k y (perm.mem_iff.mpr my)).2.1
    have := apart lx ly
    rw [eq] at this
    unfold ConstructorOrder.earlier at this
    omega

theorem Ran.known {x : BaldStage.Settings} {us : List (BaldStage.Parsed σ)} {live : Nat → Nat → Bool} (_ : Ran d raw sizes s m b t)
    (knows : Knows x d raw us m b live t) {files : List ByteArray} (contents : Equivalence.Contents d files) :
    ∀ p ∈ t.job.parts, BinDelivers.Known files t.job.source.input p := by
  obtain ⟨_,_,_,_,decoded,rfl,_,_,_,_,_,_,parts⟩ := knows.world
  exact fun p mp => (decoded.known (parts p (List.mem_append_left _ mp)).1).imp id fun h => ⟨h.1,h.2 files contents⟩

theorem Ran.shown (R : Ran d raw sizes s m b t) (files : List ByteArray) (contents : Equivalence.Contents d files) :
    ∀ a ∈ R.all, Loaded a → ∃ x, Equivalence.Contributes files t.job.source.input x ∧ BaldStage.Describes x (R.meant a) := fun a ma la =>
  (R.described files contents a ma la).described (R.kept.means a ma la).plain.1

theorem Ran.delivered {x : BaldStage.Settings} {us : List (BaldStage.Parsed σ)} {live : Nat → Nat → Bool} (R : Ran d raw sizes s m b t)
    (knows : Knows x d raw us m b live t) (scanned : Scanned t) {files : List ByteArray} (contents : Equivalence.Contents d files)
    (separate : Equivalence.Separate d.request.gc files t.job.source.input)
    (left : ∀ a ∈ R.all, Loaded a → R.meant a ∉ t.job.parts ++ t.tls →
      (R.meant a).size = 0 ∨ (R.meant a).flags &&& 5 = 0 ∨ d.request.gc = true ∧ LinkObjects.startup (R.meant a).name (R.meant a).flags = false) :
    Delivered d sizes s m b t R.out R.last R.all R.meant R.mine R.tail where
  toKept := R.kept
  spare a ma la gone p mp near live := R.kept.spare separate (R.shown files contents) (R.known knows contents) ma la ((left a ma la gone).imp id (·.imp id (·.1))) mp near live
  usual a ma la o at_ := R.kept.usual separate (R.shown files contents) (R.known knows contents) ma la at_
  alone := R.alone knows.selects
  threads := knows.selects.kinds.1
  tables := TableRows.tables R.small (fun k => (R.rows k).elim (fun h => TableRows.rows_binned R.kept h.1 h.2) id) fun p _ q n mq me es => R.rest _ q n mq me es
  arrays := fun numbers p mp some_ q mq same first => by
    obtain ⟨_,i,ps,_,decoded,_,files,_⟩ := knows.world
    refine .inr (.inr (arrays_delivered R.kept.meets (fun p mp yes => R.held p mp (.inl yes)) (R.sorted numbers) ?_ p mp some_ q mq same first))
    intro p mp q mq one two before_
    obtain ⟨a,ma,rfl⟩ := R.held p mp (.inl one)
    obtain ⟨c,mc,rfl⟩ := R.held q mq (.inl two)
    exact BaldStage.command_order files decoded (R.stands a (R.kept.members _ a ma).1 (R.kept.members _ a ma).2.1)
      (R.stands c (R.kept.members _ c mc).1 (R.kept.members _ c mc).2.1) before_
  routines n mn := by
    have unique := unique_parts scanned
    rw [List.map_append] at unique
    -- Without such a piece there is nothing to show.
    by_cases some_ : ∃ p ∈ t.job.parts, 0 < p.size ∧ LinkObjects.startup p.name p.flags = true ∧ p.name = n
    case neg =>
      have none_ : ((t.job.parts.filter fun p => LinkObjects.startup p.name p.flags && p.name == n).filter (0 < ·.size)) = [] :=
        List.filter_eq_nil_iff.mpr fun p mp live => by
          obtain ⟨mp,yes⟩ := List.mem_filter.mp mp
          simp only [Bool.and_eq_true,beq_iff_eq] at yes
          exact some_ ⟨p,mp,by simpa using live,yes.1,yes.2⟩
      exact ⟨[],by rw [none_],.nil,fun x mx => by cases mx⟩
    obtain ⟨p,mp,live,yes,is⟩ := some_
    have held := fun p mp yes => R.held p mp (.inr yes)
    obtain ⟨home,filled⟩ := R.kept.routine separate (R.shown files contents) (R.known knows contents) left knows.selects.kinds.1 held mn mp live yes is
    refine routines_delivered (List.nodup_append.mp unique).1 R.once (R.out p.block.id) (fun q mq live yes is => ?_) filled ?_
    · have near := home q mq live yes is
      exact ⟨near,near ▸ held q mq yes⟩
    · -- The binners' order is still there.
      obtain ⟨a,ma,eq⟩ := held p mp yes
      have same := R.unsorted _ a ma (by rw [eq,is]; exact mn)
      have visited : (R.mine (R.out p.block.id)).Pairwise fun a c => Loaded a → Loaded c → ConstructorOrder.earlier (R.spot (R.meant a)) (R.spot (R.meant c)) := by
        rw [same]; exact R.visited.sublist List.filter_sublist
      obtain ⟨_,i,ps,_,decoded,_,same_,_⟩ := knows.world
      refine List.Pairwise.imp_of_mem ?_ visited
      intro x y mx my apart
      have hx := R.kept.members _ x mx
      have hy := R.kept.members _ y my
      exact BaldStage.in_order same_ decoded (R.stands x hx.1 hx.2.1) (R.stands y hy.1 hy.2.1) (apart hx.2.1 hy.2.1)

/-- **Stage 83.** -/
theorem whole {s : Stages σ} (supplied : Supplied s) : ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ t, Knows p.settings d raw p.files m p.binding p.live t → Scanned t →
      ∃ (stored joined : List Nat) (place : Nat → Nat × Nat), Mixes t stored ∧ ∀ g : Plan, g.stored = stored →
        (∀ id, ¬g.divided id → g.place id = place id ∧ (id ∈ g.joined ↔ id ∈ joined)) → Merged o m p.binding t g →
          Arranged d sizes o m p.binding t g := by
  refine whole_of_bins fun files args d xs raw m p n sizes o u linked scan unwind arrange t knows scanned => ?_
  obtain ⟨R⟩ := supplied files args d xs raw m p n sizes o u linked scan unwind arrange t knows scanned
  have same : SameFiles p.settings d raw m t.job.source.input := by
    obtain ⟨_,_,_,_,_,rfl,same,_⟩ := knows.world
    exact same
  obtain ⟨files,contents,separate⟩ := u.separate same
  have left : ∀ a ∈ R.all, Loaded a → R.meant a ∉ t.job.parts ++ t.tls → (R.meant a).size = 0 ∨ (R.meant a).flags &&& 5 = 0 ∨
      d.request.gc = true ∧ LinkObjects.startup (R.meant a).name (R.meant a).flags = false := fun a ma la gone => by
    obtain ⟨keep,code,kept⟩ := R.wanted a ma la
    have stands := R.stands a ma la
    refine u.left knows.selects contents (R.described files contents a ma la) (R.kept.means a ma la).plain.1 keep code
      ⟨_,_,?_,stands.id,kept⟩ (R.own a ma la) gone
    obtain ⟨_,_,_,here,_⟩ := stands.real
    rw [u.read.length_eq]
    exact (List.getElem?_eq_some_iff.mp here).1
  exact ⟨_,_,binned_of_rows (rows_of_delivered (R.delivered knows scanned contents separate left)),R.zeros⟩

/-- Bald's tables have rows for sections with contents and for COMMON symbols only. -/
def Tidy (s : Stages σ) : Prop :=
  ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ opt i ps, Offers d p.binding.Own opt → Decoded d opt i ps → Rowed o m p.binding p.files raw i ps

/-- **No two rows are about one section.** Stage 85 asks for this. -/
theorem numbered {s : Stages σ} (tidy : Tidy s) {files args d xs raw m p n sizes o t} (u : Understood s files args d xs raw m p)
    (linked : Linked files args) (scan : s.scan p = some n) (unwind : s.unwind p = some sizes) (arrange : s.arrange p n sizes = some o)
    (knows : Knows p.settings d raw p.files m p.binding p.live t) : Numbered o m p.binding t.job.source.input := by
  obtain ⟨opt,i,ps,offers,decoded,same,files_,_⟩ := knows.world
  subst same
  exact numbered_of_rows files_ decoded (tidy files args d xs raw m p n sizes o u linked scan unwind arrange opt _ ps offers decoded)

#print axioms whole
#print axioms numbered
end ArrangeClaims
