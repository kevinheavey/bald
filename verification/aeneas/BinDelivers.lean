import BinRows
import ArrangeRows

/-! From the binners to `Rows`. `Delivered` lists what the steps after binning may do with the sections of
`StoreGnu.gnu_laid`: give them new numbers, sort their inputs, and append COMMON symbols and ranges for merged
entries. Which inputs meet, the types, the permissions and the alignment then follow from the proved loops. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open StoreInput StoreLink StoreGnu
open LinkReference
open BaldStage (Holder Cargo Rows Copied Sections Match Binding Target Granted Joins Spot Shown slotted Lone Binned seatOf Demand)
open bald_output_apply_types (Foreign)
open LinkPlan
open LinkResolve hiding Demand
namespace BinDelivers
variable {σ : Type} [bald_output_apply_types.Foreign σ]

abbrev Part := LinkObjects.Part
abbrev Out := bald_output_apply_types.bald_layout_merge_types.OutputSection

/-- What follows the inputs in an output section. -/
inductive Tail where
  /-- A COMMON symbol, or the note for a build ID in its own section. -/
  | part (p : Part)
  | pool (item : RunPacking.Item)

def Tail.cargo : Tail → Cargo
  | .part p => BaldStage.cargo p
  | .pool x => (.pool,x)

/-- The alignment of a section is a multiple of that of each input, since all are powers of two. -/
theorem holds_align {kind : Item → Std.U32} {s : bald_layout_merge_types.OutputSection} {mine : List Place} (h : Holds kind s mine) {a : Place} (ma : a ∈ mine) :
    a.1.align.val ∣ max 1 s.align.val := by
  have power (a b : Nat) (ha : ∃ i, a = 2^i) (hb : ∃ i, b = 2^i) : a ∣ max a b ∧ b ∣ max a b ∧ ∃ i, max a b = 2^i := by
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
      n ∣ xs.foldl max n ∧ (∀ x ∈ xs, x ∣ xs.foldl max n) ∧ 0 < xs.foldl max n := by
    intro xs
    induction xs with
    | nil => rintro n ⟨i,rfl⟩ _; exact ⟨Nat.dvd_refl _,(fun _ h => by cases h),Nat.two_pow_pos i⟩
    | cons x xs ih =>
      intro n hn hx
      obtain ⟨l,r,p⟩ := power n x hn (hx x List.mem_cons_self)
      obtain ⟨one,two,pos⟩ := ih (max n x) p fun y my => hx y (List.mem_cons_of_mem _ my)
      refine ⟨Nat.dvd_trans l one,fun y my => ?_,pos⟩
      rcases List.mem_cons.mp my with rfl | my
      · exact Nat.dvd_trans r one
      · exact two y my
  obtain ⟨_,each,pos⟩ := fold (mine.map (·.1.align.val)) 1 ⟨0,rfl⟩ fun x mx => by
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp mx
    obtain ⟨i,_,eq⟩ := m.1.power
    exact ⟨i,eq⟩
  rw [h.align,Nat.max_eq_right pos]
  exact each _ (List.mem_map_of_mem ma)

/-- The pieces of an output section: inputs, then the tail. -/
def pieces (meant : Place → Part) (mine : List Place) (tail : List Tail) : List Cargo :=
  (mine.map fun a => BaldStage.cargo (meant a)) ++ tail.map Tail.cargo

/-- The program loads the input. The binners also store debug sections and others that no address leads to. -/
def Loaded (a : Place) : Prop := a.1.flags.val &&& 2 = 2

/-- A COMMON symbol. The reference gives it a part that belongs to no file. -/
def Common (p : Part) : Prop := p.block.object.fileSlot = none

/-- Section `k` of the binners as the finished layout has it. -/
structure Made (last : OutSecs) (all : List Place) (meant : Place → Part) (t : Target) (out : Nat → Nat) (k : Nat)
    (o : Out) (mine : List Place) : Prop where
  sorted : mine.Perm (all.filter (·.2.1 == k))
  kept : ∃ s, last.secs.val[k]? = some s ∧ max 1 s.align.val ∣ max 1 o.align.val ∧ (o.sh_type.val = 8 ↔ s.sh_type.val = 8) ∧
    /- Parts that the binners did not store add their permissions. -/
    ∀ i, i = 0 ∨ i = 2 → (o.flags.val.testBit i = true ↔ s.flags.val.testBit i = true ∨
      ∃ q ∈ t.job.parts, (∀ a ∈ all, Loaded a → meant a ≠ q) ∧ (∃ a ∈ all, Loaded a ∧ a.2.1 = k ∧ out (meant a).block.id = out q.block.id) ∧ q.flags.testBit i = true)
  /-- They also add that it takes memory, or is thread-local. -/
  marks : ∀ s, last.secs.val[k]? = some s → ∀ i, i = 1 ∨ i = 10 → (o.flags.val.testBit i = true ↔ s.flags.val.testBit i = true ∨
      ∃ q ∈ t.job.parts, (∀ a ∈ all, Loaded a → meant a ≠ q) ∧ (∃ a ∈ all, Loaded a ∧ a.2.1 = k ∧ out (meant a).block.id = out q.block.id) ∧ q.flags.testBit i = true)

/-- What the steps after binning keep, except for the order of the inputs.

**This leaves out links with two empty sections of one name at the same offset**, such as two objects that each have an empty `.data`, as most objects of an assembler do. A `Place` says
nothing of the file of an input, so these two are equal, `meant` gives both the same part, and `once` fails. Branch `claude/stream-147-source` has the repair. -/
structure Kept (d : Demand) (sizes : List Nat) (s : Sections) (m : Match) (b : Binding σ) (t : Target) (out : Nat → Nat)
    (last : OutSecs) (all : List Place) (meant : Place → Part) (mine : Nat → List Place) (tail : Nat → List Tail) : Prop where
  laid : Laid gnu last all
  /-- `meant` describes each loaded input as a part. The reference leaves some of them out, such as the empty
  sections of an assembler. -/
  means : ∀ a ∈ all, Loaded a → BinRows.Means a.1 (meant a)
  level : ∀ a ∈ all, ∀ c ∈ all, c.2.1 = a.2.1 → Loaded a → Loaded c
  /-- Each section of the binners gets a number of its own. -/
  numbers : ∀ a ∈ all, ∀ c ∈ all, Loaded a → Loaded c → (out (meant a).block.id = out (meant c).block.id ↔ a.2.1 = c.2.1)
  /-- The parts that are copied whole are inputs of the binners, or later steps add them. -/
  whole_ : ∀ p, Copied s m t p → (∃ a ∈ all, Loaded a ∧ meant a = p) ∨ .part p ∈ tail (out p.block.id)
  made : ∀ a ∈ all, Loaded a → ∃ o, s.outputs[out (meant a).block.id]? = some o ∧
    Made last all meant t out a.2.1 o (mine (out (meant a).block.id))
  members : ∀ k, ∀ a ∈ mine k, a ∈ all ∧ Loaded a ∧ out (meant a).block.id = k
  room : ∀ k o, s.outputs[k]? = some o → (RunPacking.pack 0 ((pieces meant (mine k) (tail k)).map Prod.snd)).2 ≤ o.size.val ∧
    ∀ x ∈ tail k, x.cargo.2.align ∣ max 1 o.align.val
  tails : ∀ k, ∀ x ∈ tail k, 0 < x.cargo.2.align
  once : ∀ k, (pieces meant (mine k) (tail k)).Pairwise fun x y => x.1 = y.1 → x.1 = .pool
  /-- The sections of what later steps add. COMMON symbols go to `.bss`. -/
  added : ∀ p, Copied s m t p → (∀ a ∈ all, Loaded a → meant a ≠ p) → ∃ o, s.outputs[out p.block.id]? = some o ∧
    Granted t (fun q => out q.block.id = out p.block.id) o.flags.val ∧ (o.sh_type.val = 8 → p.zeroFill = true) ∧
      (p.zeroFill = true → o.sh_type.val ≠ 8 → Named.mixed p.name = true) ∧ BaldStage.Lodges o p
  /-- Nothing is said about symbols of the large code model. -/
  small : ∀ p ∈ t.job.parts, Common p → p.name ≠ LinkReserved.ascii ".lbss"
  /-- COMMON symbols go to the output section called `.bss`, which `get_or_add` finds or adds after the binners. -/
  commons : ∀ p ∈ t.job.parts, Common p → ∀ a ∈ all, Loaded a → (out p.block.id = out (meant a).block.id ↔ a.1.called.val = OutputLookup.word ".bss")
  /-- Merged parts meet the others as in GNU ld. COMMON symbols also meet each other. -/
  others : ∀ p ∈ t.job.parts, ∀ q ∈ t.job.parts, ((∀ a ∈ all, Loaded a → meant a ≠ p) ∨ ∀ a ∈ all, Loaded a → meant a ≠ q) →
    (Common p → ∀ a ∈ all, Loaded a → meant a ≠ q) → (Common q → ∀ a ∈ all, Loaded a → meant a ≠ p) →
    (out q.block.id = out p.block.id ↔ Named.together p q = true)
  /-- They also meet inputs that the reference leaves out. -/
  near : ∀ p ∈ t.job.parts, ¬Common p → (∀ a ∈ all, Loaded a → meant a ≠ p) → ∀ a ∈ all, Loaded a → out p.block.id = out (meant a).block.id →
    Named.together p (meant a) = true
  lanes : ∀ p ∈ t.tls, Copied s m t p → 0 < p.size → ∀ o, s.outputs[out p.block.id]? = some o →
    Shown t.job.parts p o.flags.val ∧ LinkObjects.isTls o.flags.val = true
  pools : ∀ k, ∀ r ∈ s.pools k, ∃ e ∈ slotted (pieces meant (mine k) (tail k)), e.1.1 = .pool ∧ e.2 = r.1 ∧ e.1.2.room = r.2
  generated : ∀ p, Copied s m t p → 0 < p.size → out p.block.id ∉ s.frames ∧ out p.block.id ∉ s.metadata ∧
    (s.note = some (out p.block.id) → ∃ n, m.note = some n ∧ p.block.id = 1 + LinkIndex.stride * n)
  merging : ∀ k, s.pools k ≠ [] → k ∉ s.frames ∧ k ∉ s.metadata ∧ s.note ≠ some k
  notes : ∀ k ∈ s.frames, s.note ≠ some k ∧ k ∉ s.metadata
  rooms : List.Forall₂ (fun k n => ∃ o, s.outputs[k]? = some o ∧ o.size.val = n) s.frames sizes
  whole : ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome ∨ LinkObjects.startup p.name p.flags = true → Lone p ∧ Copied s m t p

/-- The binners' sections in the finished layout. -/
structure Delivered (d : Demand) (sizes : List Nat) (s : Sections) (m : Match) (b : Binding σ) (t : Target) (out : Nat → Nat)
    (last : OutSecs) (all : List Place) (meant : Place → Part) (mine : Nat → List Place) (tail : Nat → List Tail) : Prop
    extends Kept d sizes s m b t out last all meant mine tail where
  /-- An input that the reference leaves out gives no permission that the section would not have without it. -/
  spare : ∀ a ∈ all, Loaded a → meant a ∉ t.job.parts ++ t.tls → ∀ p ∈ t.job.parts, out p.block.id = out (meant a).block.id → 0 < p.size →
    ∀ i, i = 0 ∨ i = 2 → (meant a).flags.testBit i = true →
      (∃ q ∈ t.job.parts, out q.block.id = out p.block.id ∧ q.flags.testBit i = true) ∨ (Named.usual p.name).testBit i = true
  /-- Assemblers add empty sections such as `.data`, which have the usual permissions. -/
  usual : ∀ a ∈ all, Loaded a → ∀ o, s.outputs[out (meant a).block.id]? = some o →
    (∀ q ∈ t.job.parts, out q.block.id = out (meant a).block.id → 0 < q.size →
      ∀ i, i = 0 ∨ i = 2 → (Named.usual q.name).testBit i = true → o.flags.val.testBit i = true) ∨
    ∀ q ∈ t.job.parts, out q.block.id = out (meant a).block.id → 0 < q.size → partPermissions q = BaldStage.access o.flags.val
  /-- Thread-local data has output sections of its own. -/
  meets : ∀ p ∈ t.job.parts, ∀ q ∈ t.job.parts, out q.block.id = out p.block.id ↔ Named.together p q = true
  alone : ∀ a ∈ all, Loaded a → meant a ∈ t.tls → ∀ p ∈ t.job.parts, out p.block.id ≠ out (meant a).block.id
  threads : ∀ p ∈ t.tls, LinkObjects.isTls p.flags = true
  /-- An output section takes memory, and is thread-local if its parts are. -/
  lodges : ∀ p, Copied s m t p → ∀ o, s.outputs[out p.block.id]? = some o → BaldStage.Lodges o p
  tables : ∀ p, Copied s m t p → ∀ n, (BaldStage.cargo p,n) ∈ slotted (pieces meant (mine (out p.block.id)) (tail (out p.block.id))) → ∀ es,
    Spot s m b t.job.source.input es p.block.id (out p.block.id,n)
  arrays : (∀ p ∈ t.job.parts, Order.numbered p.name = true) → ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome →
    ∀ q ∈ t.job.parts, LinkArrays.family q.name = LinkArrays.family p.name → Order.first d.named p q →
      p.size = 0 ∨ q.size = 0 ∨ out p.block.id = out q.block.id ∧
        ∃ i j : Nat, i < j ∧ (pieces meant (mine (out p.block.id)) (tail (out p.block.id)))[i]? = some (BaldStage.cargo p) ∧
          (pieces meant (mine (out p.block.id)) (tail (out p.block.id)))[j]? = some (BaldStage.cargo q)
  routines : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, ∃ qs : List Part,
    qs.Perm ((t.job.parts.filter fun p => LinkObjects.startup p.name p.flags && p.name == n).filter (0 < ·.size)) ∧
    qs.Pairwise (fun p q => ¬Order.before d.named q p) ∧ ∀ x ∈ qs.zip qs.tail,
      out x.1.block.id = out x.2.block.id ∧
        Joins (pieces meant (mine (out x.1.block.id)) (tail (out x.1.block.id))) (BaldStage.cargo x.1) (BaldStage.cargo x.2)

variable {d : Demand} {sizes : List Nat} {s : Sections} {m : Match} {b : Binding σ} {t : Target} {out : Nat → Nat}
  {last : OutSecs} {all : List Place} {meant : Place → Part} {mine : Nat → List Place} {tail : Nat → List Tail}

/-- **What the steps after binning keep is enough for stage 83.** -/
theorem rows_of_delivered (D : Delivered d sizes s m b t out last all meant mine tail) :
    Rows d sizes s m b t out fun k => pieces meant (mine k) (tail k) where
  pos k x mx := by
    rcases List.mem_append.mp mx with mx | mx <;> obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left ..)
    · exact D.tails k y my
  once := D.once
  inputs p c := by
    rcases D.whole_ p c with ⟨a,ma,la,rfl⟩ | h
    · obtain ⟨o,_,made⟩ := D.made a ma la
      exact List.mem_append_left _ (List.mem_map.mpr ⟨a,made.sorted.mem_iff.mpr (List.mem_filter.mpr ⟨ma,by simp⟩),rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
  pools := D.pools
  sections_ p c := by
    -- The alignment of a section suits everything in it.
    have aligned {k : Nat} {o : Out} (at_ : s.outputs[k]? = some o) : ∀ x ∈ pieces meant (mine k) (tail k), x.2.align ∣ max 1 o.align.val := by
      intro x mx
      rcases List.mem_append.mp mx with mx | mx <;> obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
      · obtain ⟨there,loaded,rfl⟩ := D.members k y my
        obtain ⟨o',at',made⟩ := D.made y there loaded
        rw [at_] at at'
        cases at'
        obtain ⟨u,sec,align,_⟩ := made.kept
        have := holds_align (D.laid.holds _ _ sec) (List.mem_filter.mpr ⟨there,by simp⟩ : y ∈ all.filter (·.2.1 == y.2.1))
        rw [(D.means y there loaded).align] at this
        exact Nat.dvd_trans this align
      · exact (D.room k o at_).2 y my
    by_cases stored : ∃ a ∈ all, Loaded a ∧ meant a = p
    · obtain ⟨a,ma,la,rfl⟩ := stored
      have means : ∀ c' ∈ all, c'.2.1 = a.2.1 → BinRows.Means c'.1 (meant c') := fun c' mc eq => D.means c' mc (D.level a ma c' mc eq la)
      obtain ⟨o,at_,made⟩ := D.made a ma la
      obtain ⟨u,sec,align,kind,flags⟩ := made.kept
      obtain ⟨empty,mixes⟩ := BinRows.zeros D.laid means ma sec
      have room := (D.room _ o at_).1
      refine ⟨o,at_,room,aligned at_,?_,fun mt live => D.lanes _ mt c live o at_,fun h _ => empty (kind.mp h),fun z h => mixes z fun h' => h (kind.mpr h'),D.lodges _ c o at_⟩
      rcases D.usual a ma la o at_ with usual | same
      · refine .inl fun p mp near live i low => ⟨fun yes => ?_,?_⟩
        · rcases (flags i low).mp yes with yes | ⟨q,mq,_,⟨c',mc,lc,eq,at'⟩,yes⟩
          · obtain ⟨c',mc,eq,yes⟩ := (BinRows.permits D.laid means sec low).mp yes
            have lc := D.level a ma c' mc eq la
            have same := (D.numbers c' mc a ma lc la).mpr eq
            by_cases real : meant c' ∈ t.job.parts ++ t.tls
            · rcases List.mem_append.mp real with mj | mt
              · exact .inl ⟨_,mj,same,yes⟩
              · exact absurd (near.trans same.symm) (D.alone c' mc lc mt p mp)
            · exact (D.spare c' mc lc real p mp (near.trans same.symm) live i low yes).imp (fun ⟨q,mq,eq',b⟩ => ⟨q,mq,eq'.trans near,b⟩) id
          · exact .inl ⟨q,mq,at'.symm.trans ((D.numbers c' mc a ma lc la).mpr eq),yes⟩
        · rintro (⟨q,mq,near',yes⟩ | yes)
          · refine (flags i low).mpr ?_
            by_cases stored : ∃ c' ∈ all, Loaded c' ∧ meant c' = q
            · obtain ⟨c',mc,lc,rfl⟩ := stored
              exact .inl ((BinRows.permits D.laid means sec low).mpr ⟨c',mc,(D.numbers c' mc a ma lc la).mp near',yes⟩)
            · exact .inr ⟨q,mq,fun c' mc lc eq => stored ⟨c',mc,lc,eq⟩,⟨a,ma,la,rfl,near'.symm⟩,yes⟩
          · exact usual p mp near live i low yes
      · exact .inr same
    · obtain ⟨o,at_,granted,zero,mixed,_⟩ := D.added p c fun a ma la eq => stored ⟨a,ma,la,eq⟩
      exact ⟨o,at_,(D.room _ o at_).1,aligned at_,granted,fun mt live => D.lanes _ mt c live o at_,fun h _ => zero h,mixed,D.lodges _ c o at_⟩
  meets := D.meets
  tables := D.tables
  generated := D.generated
  merging := D.merging
  notes := D.notes
  rooms := D.rooms
  threads := D.threads
  whole := D.whole
  arrays := D.arrays
  routines := D.routines

#print axioms holds_align
#print axioms rows_of_delivered
end BinDelivers
