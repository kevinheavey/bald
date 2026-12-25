import ArrangeStage
import RunPacking

/-! From the order of the inputs to the slots of `Binned`. `Rows` lists what each output section holds, in
order. The binners pack such a list with `RunPacking.pack` (`Holds.packed` in `StoreInput`), so places,
overlaps and permissions follow. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference LinkResolve
variable {σ : Type} [Foreign σ]

/-- An input, or a range of merged entries, with its alignment and size. -/
abbrev Cargo := Holder × RunPacking.Item

/-- Where packing puts each piece. -/
def slotted (xs : List Cargo) : List (Cargo × Nat) := xs.zip (RunPacking.pack 0 (xs.map Prod.snd)).1

def slot (e : Cargo × Nat) : Slot := ⟨e.1.1,e.2,e.1.2.room⟩

theorem slotted_items (xs : List Cargo) :
    (slotted xs).map (fun e => (e.1.2,e.2)) = (xs.map Prod.snd).zip (RunPacking.pack 0 (xs.map Prod.snd)).1 := by
  unfold slotted
  rw [List.zip_map_left]
  exact List.map_congr_left fun _ _ => rfl

theorem slotted_ordered {xs : List Cargo} (pos : ∀ x ∈ xs, 0 < x.2.align) :
    (slotted xs).Pairwise fun a b => a.2 + a.1.2.room ≤ b.2 := by
  have := RunPacking.pack_ordered 0 (xs.map Prod.snd) (List.forall_mem_map.mpr pos)
  rw [← slotted_items] at this
  exact List.pairwise_map.mp this

theorem slotted_fits {xs : List Cargo} (pos : ∀ x ∈ xs, 0 < x.2.align) {e : Cargo × Nat} (me : e ∈ slotted xs) :
    e.2 % e.1.2.align = 0 ∧ e.2 + e.1.2.room ≤ (RunPacking.pack 0 (xs.map Prod.snd)).2 := by
  have := RunPacking.pack_fits 0 (xs.map Prod.snd) (List.forall_mem_map.mpr pos) (e.1.2,e.2)
    (by rw [← slotted_items]; exact List.mem_map_of_mem (f := fun e : Cargo × Nat => (e.1.2,e.2)) me)
  exact this.2

theorem slotted_length (xs : List Cargo) : (slotted xs).length = xs.length := by
  unfold slotted
  rw [List.length_zip,RunPacking.pack_length,List.length_map,Nat.min_self]

theorem slotted_at {xs : List Cargo} {i : Nat} {x : Cargo} (h : xs[i]? = some x) : ∃ n, (slotted xs)[i]? = some (x,n) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  have lt' : i < (slotted xs).length := by rw [slotted_length]; exact lt
  exact ⟨_,by rw [List.getElem?_eq_getElem lt']; simp [slotted]; rfl⟩

/-! ## Permissions -/

theorem same_access {a b : Nat} (write : a.testBit 0 = b.testBit 0) (code : a.testBit 2 = b.testBit 2) : access a = access b := by
  have bit (n : Nat) (i : Nat) : (n &&& 2^i == 2^i) = n.testBit i := by
    rw [Nat.testBit_eq_decide_div_mod_eq,Bool.eq_iff_iff]
    simp only [beq_iff_eq,decide_eq_true_eq]
    rw [Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.two_pow_pos i
    by_cases h : n / 2^i % 2 = 1 <;> simp [h]
  unfold access
  have w := bit a 0; have w' := bit b 0; have x := bit a 2; have x' := bit b 2
  simp only [Nat.reducePow] at w w' x x'
  rw [w,w',x,x',write,code]

theorem part_access (p : Part) : partPermissions p = access p.flags := rfl

/-- The permissions of an output section come from its inputs and its name, or all inputs have the same. -/
def Granted (t : Target) (mine : Part → Prop) (flags : Nat) : Prop :=
  (∀ p ∈ t.job.parts, mine p → 0 < p.size → ∀ i, i = 0 ∨ i = 2 →
    (flags.testBit i = true ↔ (∃ q ∈ t.job.parts, mine q ∧ q.flags.testBit i = true) ∨ (Named.usual p.name).testBit i = true)) ∨
  ∀ p ∈ t.job.parts, mine p → 0 < p.size → partPermissions p = access flags

theorem shown_of_granted {t : Target} {mine : Part → Prop} {flags : Nat} (granted : Granted t mine flags) {p : Part} (mp : p ∈ t.job.parts)
    (own : mine p) (live : 0 < p.size) (near : ∀ q ∈ t.job.parts, mine q ↔ Named.together p q = true) : Shown t.job.parts p flags := by
  rcases granted with granted | same
  · right
    rw [part_access]
    have bits (i : Nat) (low : i = 0 ∨ i = 2) : (Named.joined t.job.parts [p.block.id] p).flags.testBit i = flags.testBit i := by
      unfold Named.joined
      rw [ite_eq_left (by simp)]
      dsimp only
      rw [fold_bits,Nat.testBit_or,Bool.eq_iff_iff,granted p mp own live i low]
      have five (q : Part) : (q.flags &&& 5).testBit i = q.flags.testBit i := by
        rw [Nat.testBit_and]; rcases low with rfl | rfl <;> simp [show Nat.testBit 5 0 = true from by decide,show Nat.testBit 5 2 = true from by decide]
      simp only [Bool.or_eq_true,List.any_eq_true,List.mem_filter,five]
      constructor
      · rintro ((h | h) | ⟨q,⟨mq,meet⟩,h⟩)
        · exact .inl ⟨p,mp,own,h⟩
        · exact .inr h
        · exact .inl ⟨q,mq,(near q mq).mpr meet,h⟩
      · rintro (⟨q,mq,mine_,h⟩ | h)
        · exact .inr ⟨q,⟨mq,(near q mq).mp mine_⟩,h⟩
        · exact .inl (.inr h)
    exact same_access (bits 0 (.inl rfl)) (bits 2 (.inr rfl))
  · exact .inl (same p mp own live)

/-! ## The rows -/

/-- `x` comes before `y` in the row, and what lies between them has no bytes. -/
def Joins (xs : List Cargo) (x y : Cargo) : Prop :=
  ∃ i j : Nat, i < j ∧ xs[i]? = some x ∧ xs[j]? = some y ∧ ∀ (l : Nat) z, i < l → l < j → xs[l]? = some z → z.2.room = 0

def cargo (p : Part) : Cargo := (.input p.block.id,⟨max 1 p.alignment,p.size⟩)

open Classical in
/-- The place of an input: its output section, and its slot there. -/
noncomputable def seatOf (out : Nat → Nat) (items : Nat → List Cargo) (id : Nat) : Nat × Nat :=
  (out id,if h : ∃ e ∈ slotted (items (out id)), e.1.1 = .input id then h.choose.2 else 0)

/-- What each output section holds, in order. -/
structure Rows (d : Demand) (sizes : List Nat) (s : Sections) (m : Match) (b : Binding σ) (t : Target) (out : Nat → Nat)
    (items : Nat → List Cargo) : Prop where
  pos : ∀ k, ∀ x ∈ items k, 0 < x.2.align
  /-- An input has one place. -/
  once : ∀ k, (items k).Pairwise fun x y => x.1 = y.1 → x.1 = .pool
  inputs : ∀ p, Copied s m t p → cargo p ∈ items (out p.block.id)
  pools : ∀ k, ∀ r ∈ s.pools k, ∃ e ∈ slotted (items k), e.1.1 = .pool ∧ e.2 = r.1 ∧ e.1.2.room = r.2
  /-- The section has room for the row and the alignment of each piece. -/
  sections_ : ∀ p, Copied s m t p → ∃ o, s.outputs[out p.block.id]? = some o ∧
    (RunPacking.pack 0 ((items (out p.block.id)).map Prod.snd)).2 ≤ o.size.val ∧ (∀ x ∈ items (out p.block.id), x.2.align ∣ max 1 o.align.val) ∧
    Granted t (fun q => out q.block.id = out p.block.id) o.flags.val ∧
    (p ∈ t.tls → 0 < p.size → Shown t.job.parts p o.flags.val ∧ isTls o.flags.val = true) ∧
    (o.sh_type.val = 8 → 0 < p.size → p.zeroFill = true) ∧ (p.zeroFill = true → o.sh_type.val ≠ 8 → Named.mixed p.name = true) ∧
    Lodges o p
  /-- Inputs meet in an output section as in GNU ld. -/
  meets : ∀ p ∈ t.job.parts, ∀ q ∈ t.job.parts, out q.block.id = out p.block.id ↔ Named.together p q = true
  /-- The tables hold these places. -/
  tables : ∀ p, Copied s m t p → ∀ n, (cargo p,n) ∈ slotted (items (out p.block.id)) → ∀ es,
    Spot s m b t.job.source.input es p.block.id (out p.block.id,n)
  generated : ∀ p, Copied s m t p → 0 < p.size → out p.block.id ∉ s.frames ∧ out p.block.id ∉ s.metadata ∧
    (s.note = some (out p.block.id) → ∃ n, m.note = some n ∧ p.block.id = 1 + LinkIndex.stride * n)
  merging : ∀ k, s.pools k ≠ [] → k ∉ s.frames ∧ k ∉ s.metadata ∧ s.note ≠ some k
  notes : ∀ k ∈ s.frames, s.note ≠ some k ∧ k ∉ s.metadata
  rooms : List.Forall₂ (fun k n => ∃ o, s.outputs[k]? = some o ∧ o.size.val = n) s.frames sizes
  threads : ∀ p ∈ t.tls, isTls p.flags = true
  whole : ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome ∨ startup p.name p.flags = true → Lone p ∧ Copied s m t p
  arrays : (∀ p ∈ t.job.parts, Order.numbered p.name = true) → ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome →
    ∀ q ∈ t.job.parts, LinkArrays.family q.name = LinkArrays.family p.name → Order.first d.named p q →
      p.size = 0 ∨ q.size = 0 ∨ out p.block.id = out q.block.id ∧
        ∃ i j : Nat, i < j ∧ (items (out p.block.id))[i]? = some (cargo p) ∧ (items (out p.block.id))[j]? = some (cargo q)
  routines : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, ∃ qs : List Part,
    qs.Perm ((t.job.parts.filter fun p => startup p.name p.flags && p.name == n).filter (0 < ·.size)) ∧
    qs.Pairwise (fun p q => ¬Order.before d.named q p) ∧ ∀ x ∈ qs.zip qs.tail,
      out x.1.block.id = out x.2.block.id ∧ Joins (items (out x.1.block.id)) (cargo x.1) (cargo x.2)

section
variable {d : Demand} {sizes : List Nat} {s : Sections} {m : Match} {b : Binding σ} {t : Target} {out : Nat → Nat} {items : Nat → List Cargo}

theorem slotted_mem {xs : List Cargo} {e : Cargo × Nat} (h : e ∈ slotted xs) : e.1 ∈ xs := (List.of_mem_zip h).1

/-- The slot of an input is the only one with its number. -/
theorem Rows.seat (R : Rows d sizes s m b t out items) {p : Part} {n : Nat} (h : (cargo p,n) ∈ slotted (items (out p.block.id))) :
    seatOf out items p.block.id = (out p.block.id,n) := by
  have some_ : ∃ e ∈ slotted (items (out p.block.id)), e.1.1 = .input p.block.id := ⟨_,h,rfl⟩
  unfold seatOf
  rw [dite_eq_left some_]
  obtain ⟨me,holder⟩ := some_.choose_spec
  congr 1
  have once : (slotted (items (out p.block.id))).Pairwise fun x y => x.1.1 = y.1.1 → x.1.1 = .pool := by
    have : (slotted (items (out p.block.id))).map Prod.fst = items (out p.block.id) := by
      unfold slotted
      exact List.map_fst_zip (by rw [RunPacking.pack_length,List.length_map])
    have all := R.once (out p.block.id)
    rw [← this] at all
    exact List.pairwise_map.mp all
  apply Classical.byContradiction
  intro ne
  rcases either once me h fun same => ne (congrArg Prod.snd same) with bad | bad
  · have := bad holder
    rw [holder] at this; cases this
  · cases bad holder.symm

theorem Rows.at_ (R : Rows d sizes s m b t out items) {p : Part} {i : Nat} (h : (items (out p.block.id))[i]? = some (cargo p)) :
    (slotted (items (out p.block.id)))[i]? = some (cargo p,(seatOf out items p.block.id).2) := by
  obtain ⟨n,here⟩ := slotted_at h
  rw [R.seat (List.mem_of_getElem? here)]
  exact here

/-- Pieces lie in the order of the row. -/
theorem Rows.ordered (R : Rows d sizes s m b t out items) {k i j : Nat} {x y : Cargo × Nat} (lt : i < j)
    (hx : (slotted (items k))[i]? = some x) (hy : (slotted (items k))[j]? = some y) : x.2 + x.1.2.room ≤ y.2 := by
  obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp hy
  exact List.pairwise_iff_getElem.mp (slotted_ordered (R.pos k)) i j li lj lt

/-- **The slots of packed rows are as stage 83 needs them.** -/
theorem binned_of_rows (R : Rows d sizes s m b t out items) :
    Binned d sizes s m b t (seatOf out items) fun k => (slotted (items k)).map slot := by
  have here {p : Part} (c : Copied s m t p) : (cargo p,(seatOf out items p.block.id).2) ∈ slotted (items (out p.block.id)) := by
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp (R.inputs p c)
    exact List.mem_of_getElem? (R.at_ at_)
  refine {
    packed := fun k => List.pairwise_map.mpr (slotted_ordered (R.pos k))
    seated := fun p c => List.mem_map.mpr ⟨_,here c,rfl⟩
    pools := fun k r mr => ?_
    spots := fun p c es => R.tables p c _ (here c) es
    suits := fun p c => ?_
    generated := R.generated
    merging := R.merging
    notes := R.notes
    rooms := R.rooms
    threads := R.threads
    whole := fun p mp h => (R.whole p mp h).1
    arrays := fun numbers p mp fam q mq fam' first => ?_
    routines := fun n mn => ?_ }
  · obtain ⟨e,me,holder,start,size⟩ := R.pools k r mr
    exact List.mem_map.mpr ⟨e,me,by unfold slot; rw [holder,start,size]⟩
  · obtain ⟨o,at_,room,align,granted,tls,zero,mixes,lodges⟩ := R.sections_ p c
    obtain ⟨aligned,inside⟩ := slotted_fits (R.pos _) (here c)
    refine ⟨o,at_,Nat.le_trans inside room,aligned,align _ (R.inputs p c),fun live => ?_,zero,mixes,fun mp live => (tls mp live).2,lodges⟩
    rcases List.mem_append.mp c.1 with mp | mp
    · exact shown_of_granted granted mp rfl live fun q mq => R.meets p mp q mq
    · exact (tls mp live).1
  · refine (R.arrays numbers p mp fam q mq fam' first).imp id (Or.imp id fun ⟨same,i,j,lt,hi,hj⟩ => ⟨same,?_⟩)
    have hj' := hj
    rw [same] at hj'
    have two := R.at_ hj'
    rw [← same] at two
    exact R.ordered lt (R.at_ hi) two
  · obtain ⟨qs,perm_,order,next⟩ := R.routines n mn
    refine ⟨qs,perm_,order,fun x mx => ?_⟩
    obtain ⟨same,i,j,lt,hi,hj,between⟩ := next x mx
    have one := R.at_ hi
    have hj' := hj
    rw [same] at hj'
    have two := R.at_ hj'
    rw [← same] at two
    refine ⟨⟨same,R.ordered lt one two⟩,fun z mz live => ?_⟩
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mz
    change e ∈ slotted (items (out x.1.block.id)) at me
    obtain ⟨l,at_⟩ := List.mem_iff_getElem?.mp me
    have at' : (items (out x.1.block.id))[l]? = some e.1 := by
      have lt' := (List.getElem?_eq_some_iff.mp at_).1
      rw [slotted_length] at lt'
      obtain ⟨n,h⟩ := slotted_at (List.getElem?_eq_getElem lt')
      have h := at_.symm.trans h
      rw [List.getElem?_eq_getElem lt',Option.some.inj h]
    show e.2 + e.1.2.room ≤ _ ∨ _ ≤ e.2
    rcases Nat.lt_trichotomy l i with h | h | h
    · have := R.ordered h at_ one
      left; show _ ≤ (seatOf out items x.1.block.id).2 + x.1.size; omega
    · subst h
      rw [one] at at_
      cases at_
      exact .inl (Nat.le_refl _)
    · rcases Nat.lt_trichotomy l j with h' | h' | h'
      · have := between l _ h h' at'
        have live : 0 < e.1.2.room := live
        omega
      · subst h'
        rw [two] at at_
        cases at_
        exact .inr (Nat.le_refl _)
      · have := R.ordered h' two at_
        exact .inr (by omega)

#print axioms binned_of_rows
end
end BaldStage
