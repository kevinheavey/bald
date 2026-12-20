import RelrParsed

/-!
An accepted ELF64 image determines the initial checkpoint for the
publication theorem. The caller supplies the field manifest. There are
no additional assumptions on headers, directory, tag locations, site
parity, mappings, separation, padding or the contents of the old table.
-/
namespace Relr.Elf.Metadata

open Mapping FileHistory Store MappedHistory History Refinement

def region (e : Parsed) : Directory.Region := ⟨e.dynamic.offset, e.dynamic.filesz⟩
def disk (b : ByteArray) : Disk := ⟨bytes b, true⟩

variable {b : ByteArray} {e : Parsed} {ts : Tags} {fs : List Mixed.Field}
  {x y o p q i n key v : Nat}

private theorem lookup_at {a u : Nat} (h : ((a,u)::ts).lookup key = some v) :
    (key = a ∧ u = v) ∨ (key ≠ a ∧ ts.lookup key = some v) := by
  by_cases eq : key = a
  · exact Or.inl ⟨eq,by simpa [eq, List.lookup_cons] using h⟩
  · rw [List.lookup_cons, show (key == a) = false by simp [eq]] at h
    exact Or.inr ⟨eq,h⟩

theorem Rows.located (rows : Rows b 8 o n ts) (found : ts.lookup key = some v) :
    ∃ i, i + 8 ≤ 16*n ∧ i % 16 = 8 ∧
      Directory.slot (bytes b) key o n = some (o+i) ∧
      number b (o+i-8) 8 = key ∧ number b (o+i) 8 = v := by
  induction rows with
  | stop => cases found
  | @next a k xs live _ _ ih =>
    rw [Directory.slot]
    change number b a 8 ≠ 0 at live
    change (fetch 8 false (bytes b) a) ≠ 0 at live
    rw [ite_eq_right live]
    rcases lookup_at found with ⟨hit,val⟩ | ⟨eq,other⟩
    · have yes : fetch 8 false (bytes b) a = key := hit.symm
      rw [ite_eq_left yes]
      exact ⟨8, by omega, rfl, rfl, by rw [Nat.add_sub_cancel]; exact hit.symm, val⟩
    · have neq : fetch 8 false (bytes b) a ≠ key := Ne.symm eq
      rw [ite_eq_right neq]
      obtain ⟨j,fit,lo,pos,tag,val⟩ := ih other
      exact ⟨16+j,by omega,by omega,by rw [← Nat.add_assoc]; exact pos,
        by rw [← Nat.add_assoc]; exact tag,by rw [← Nat.add_assoc]; exact val⟩

structure Slot (b : ByteArray) (e : Parsed) (key v i : Nat) : Prop where
  fit : i + 8 ≤ e.dynamic.filesz
  residue : i % 16 = 8
  located : (region e).locate (bytes b) key = some (e.dynamic.offset+i)
  tag : number b (e.dynamic.offset+i-8) 8 = key
  value : number b (e.dynamic.offset+i) 8 = v
  mapped : mapRange e.segments b.size (e.dynamic.vaddr+i) 8 = some (e.dynamic.offset+i)

theorem Sound.located (s : Sound b e ts) (w : e.width = 8) (found : ts.lookup key = some v) :
    ∃ i, Slot b e key v i := by
  have r := s.rows
  rw [w] at r
  obtain ⟨i,fit,lo,pos,tag,val⟩ := r.located found
  change i+8 ≤ 16 * (e.dynamic.filesz / 16) at fit
  exact ⟨i,by omega,lo,pos,tag,val,mapRange_subrange s.ok s.mapped i 8 (by omega) (by omega)⟩

/-- File disjointness also implies virtual disjointness. On a virtual
overlap the common byte would have two different translations. -/
private theorem apart (ok : layoutOk e.segments b.size)
    (a : mapRange e.segments b.size x 8 = some p)
    (c : mapRange e.segments b.size y 8 = some q)
    (disj : Apart p 8 q 8) : Apart x 8 y 8 := by
  unfold Apart at *
  apply Classical.byContradiction
  intro overlap
  have one := mapRange_subrange ok a (max x y - x) 1 (by omega) (by omega)
  have two := mapRange_subrange ok c (max x y - y) 1 (by omega) (by omega)
  rw [Nat.add_sub_of_le (Nat.le_max_left x y)] at one
  rw [Nat.add_sub_of_le (Nat.le_max_right x y)] at two
  have eq := Option.some.inj (one.symm.trans two)
  omega

private theorem scatter_of_pairwise {xs : List Nat}
    (before : xs.Pairwise (· ≤ ·)) (apart : xs.Pairwise (fun x y => Apart x 8 y 8)) :
    scatter 8 xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      obtain ⟨le,h⟩ := List.pairwise_cons.mp before
      obtain ⟨dis,r⟩ := List.pairwise_cons.mp apart
      have first := le b (by simp)
      have second := dis b (by simp)
      unfold Apart at second
      simp only [scatter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih h r⟩

def fields (fs : List Mixed.Field) := fs.map Mixed.Field.site

private theorem scatter_checked (sep : Mixed.separated 8 fs) :
    scatter 8 ((fields fs).mergeSort (fun a b => decide (a ≤ b))) := by
  have gaps : (fields fs).Pairwise (fun x y => Apart x 8 y 8) :=
    List.pairwise_map.mpr ((Mixed.intervals 8 fs sep).imp fun h => Or.inl h)
  have sorted := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) (fields fs)
  apply scatter_of_pairwise (by simpa using sorted)
  exact ((List.mergeSort_perm _ _).pairwise_iff (fun h => Or.symm h)).mpr gaps

def toMap (b : ByteArray) (e : Parsed) (fs : List Mixed.Field) (i j : Nat) : Map :=
  ⟨e.segments,b.size,e.dynamic.vaddr+i,e.dynamic.vaddr+j,fields fs⟩

structure Manifest (b : ByteArray) (e : Parsed) (fs : List Mixed.Field) : Prop where
  width : e.width = 8
  sites : readWire 8 false (payload b e.relr) = packedSites fs
  canonical : payload b e.relr = canonicalWire 8 fs (payload b e.relr).length
  incremental : readIncremental (payload b e.relr) = some (packedSites fs)
  clear : ∀ f ∈ fs, Elf.clear b e f
  mixed : Mixed.check 8 (field b e) fs e.ops

theorem manifest {anchor : Nat} {out : List Observation}
    (ok : audit b fs true true anchor = .ok (e,out)) (w : e.width = 8) :
    Manifest b e fs ∧ ∃ t, e.relr = some t := by
  unfold audit at ok
  split at ok
  · cases ok
  · split at ok
    · rename_i accepted
      cases ok
      simp only [certify, w, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or,
        bne_self_eq_false, List.all_eq_true] at accepted
      have norm : normalize 8 fs = fs := by simp [normalize]
      rw [norm] at accepted
      obtain ⟨⟨⟨⟨⟨_,present⟩,sites⟩,canon,inc⟩,clear⟩,mixed⟩ := accepted
      exact ⟨⟨w,sites,canon,inc,clear,mixed⟩,Option.isSome_iff_exists.mp present⟩
    · cases ok


theorem Manifest.sep (m : Manifest b e fs) : Mixed.separated 8 fs :=
  (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp m.mixed).1).1

theorem Manifest.fieldAt (m : Manifest b e fs) (h : p ∈ fields fs) :
    ∃ a, mapRange e.segments b.size p 8 = some a ∧
      Apart a 8 e.dynamic.offset e.dynamic.filesz := by
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp h
  have good := m.clear f mem
  rw [Elf.clear, m.width] at good
  split at good
  · contradiction
  · exact ⟨_,by assumption,by unfold Apart; exact of_decide_eq_true ((Bool.and_eq_true _ _).mp good).2⟩

theorem Manifest.separate (m : Manifest b e fs) :
    ∀ p ∈ fields fs, ∀ q ∈ fields fs, p ≠ q → Apart p 8 q 8 := by
  have h : (fields fs).Pairwise (fun x y => x + 8 ≤ y) :=
    List.pairwise_map.mpr (Mixed.intervals 8 fs m.sep)
  generalize fields fs = xs at h ⊢
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp h
    intro x hx y hy diff
    rcases List.mem_cons.mp hx with rfl | mem
    · exact Or.inl (first y ((List.mem_cons.mp hy).resolve_left diff.symm))
    rcases List.mem_cons.mp hy with rfl | inTail
    · exact Or.inr (first x mem)
    exact ih tail x mem y inTail diff

variable {j k u : Nat}

private theorem Slot.disjoint (s : Sound b e ts) (m : Manifest b e fs)
    (a : Slot b e key v i) (h : p ∈ fields fs) :
    splitRange (e.dynamic.vaddr+i) 8 p 8 := by
  obtain ⟨o,mapped,gap⟩ := m.fieldAt h
  have := a.fit
  unfold splitRange
  apply decide_eq_true
  exact apart s.ok a.mapped mapped (by unfold Apart at *; omega)

theorem check_pair (s : Sound b e ts) (m : Manifest b e fs)
    (a : Slot b e key v i) (c : Slot b e k u j) (diff : key ≠ k) :
    MappedHistory.check 8 (toMap b e fs i j) := by
  have neq : i ≠ j := by
    intro same
    subst j
    exact diff (a.tag.symm.trans c.tag)
  have ai := a.residue
  have cj := c.residue
  have gap : splitRange (e.dynamic.vaddr+i) 8 (e.dynamic.vaddr+j) 8 :=
    decide_eq_true (by omega)
  simp only [MappedHistory.check, toMap, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨s.ok, Option.isSome_iff_exists.mpr ⟨_, a.mapped⟩⟩,
    Option.isSome_iff_exists.mpr ⟨_, c.mapped⟩⟩,gap⟩,scatter_checked m.sep⟩,?_⟩
  intro p hp
  obtain ⟨o,eq,_⟩ := m.fieldAt hp
  exact ⟨⟨Option.isSome_iff_exists.mpr ⟨_,eq⟩, a.disjoint s m hp⟩,c.disjoint s m hp⟩

theorem reserved (s : Sound b e ts) (m : Manifest b e fs) (i j : Nat) :
    Directory.Reserved (region e) (layout (toMap b e fs i j)) := by
  refine ⟨s.room.2, ?_⟩
  intro p hp
  obtain ⟨o,eq,gap⟩ := m.fieldAt hp
  simpa only [layout, toMap, offset, (mapRange_sound eq).1, Option.getD_some, region] using gap

structure Readback (b : ByteArray) (e : Parsed) (d : Map) (a n : Nat) (t : Table) : Prop where
  check : MappedHistory.check 8 d
  reserved : Directory.Reserved (region e) (layout d)
  address : (region e).locate (bytes b) a = some (layout d).addrTag
  length : (region e).locate (bytes b) n = some (layout d).sizeTag
  visible : Visible 8 false d (disk b)
  contents : (reopen 8 false (layout d) (disk b)).image.table = payload b (some t)

/-- The known keys are present at a checked checkpoint. A missing key
has a default offset only to keep the projection total. -/
def delta (b : ByteArray) (e : Parsed) (key : Nat) :=
  ((region e).locate (bytes b) key).getD 0 - e.dynamic.offset

theorem readback {t : Table} (s : Sound b e ts) (m : Manifest b e fs)
    (addr : ts.lookup key = some t.address) (len : ts.lookup k = some t.size)
    (mapped : mapRange e.segments b.size t.address t.size = some t.offset)
    (diff : key ≠ k) :
    Readback b e (toMap b e fs (delta b e key) (delta b e k)) key k t := by
  obtain ⟨i,a⟩ := s.located m.width addr
  obtain ⟨j,c⟩ := s.located m.width len
  let d := toMap b e fs i j
  have aa : (layout d).addrTag = e.dynamic.offset+i :=
    congrArg (fun x : Option Nat => x.getD 0) (mapRange_sound a.mapped).1
  have cc : (layout d).sizeTag = e.dynamic.offset+j :=
    congrArg (fun x : Option Nat => x.getD 0) (mapRange_sound c.mapped).1
  have av : fetch 8 false (bytes b) (layout d).addrTag = t.address := by rw [aa]; exact a.value
  have cv : fetch 8 false (bytes b) (layout d).sizeTag = t.size := by rw [cc]; exact c.value
  have atTable : offset d t.address = t.offset :=
    congrArg (fun x : Option Nat => x.getD 0) (mapRange_sound mapped).1
  simp only [delta, a.located, c.located, Option.getD_some, Nat.add_sub_cancel_left]
  refine ⟨check_pair s m a c diff,reserved s m i j,
    a.located.trans (congrArg some aa.symm), c.located.trans (congrArg some cc.symm), ?_, ?_⟩
  · change Visible 8 false d (disk b)
    simp only [Visible,disk,av,cv,atTable]
    exact fun _ => mapped
  · change (reopen 8 false (layout d) (disk b)).image.table = payload b (some t)
    simp only [reopen,disk,av,cv,ite_true,payload]
    rw [show (layout d).offset t.address = t.offset from atTable]

theorem Sound.small (s : Sound b e ts) : b.size < 2^64 := by
  obtain ⟨_,_,ok,_⟩ := mapRange_spec.mp s.mapped
  unfold well at ok
  replace ok := of_decide_eq_true ok
  unfold limit at ok
  omega


private theorem expansion_even (w n c bits : Nat) (even : w % 2 = 0) (base : c % 2 = 0) :
    ∀ p ∈ expand w n c bits, p % 2 = 0 := by
  induction n generalizing c bits with
  | zero => simp [expand]
  | succ n ih =>
    have rest := ih (c+w) (bits/2) (by omega)
    rw [expand]
    split
    · exact List.forall_mem_cons.mpr ⟨base, rest⟩
    · exact rest

private theorem load_even (words : List Nat) (c : Nat) (base : c % 2 = 0) :
    ∀ p ∈ load 8 c words, p % 2 = 0 := by
  induction words generalizing c with
  | nil => simp [load]
  | cons x xs ih =>
    rw [load]
    split
    · rename_i even
      exact List.forall_mem_cons.mpr ⟨even, ih (x+8) (by omega)⟩
    · exact List.forall_mem_append.mpr ⟨expansion_even 8 _ _ _ rfl base, ih _ (by omega)⟩

def plan (b : ByteArray) (e : Parsed) (fs : List Mixed.Field) (d : Map) : Decisions.Plan :=
  let words := memory 8 false (layout d) (bytes b)
  ⟨packedSites fs, (payload b e.relr).length / 8 - (production 8 (packedSites fs)).length,
    words, true⟩

theorem manifest_covers (fs : List Mixed.Field) : ∀ p ∈ packedSites fs, p ∈ fields fs := by
  intro p hp
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨f, (List.mem_filter.mp mem).1,rfl⟩

theorem Manifest.valid (m : Manifest b e fs) :
    ∀ p ∈ packedSites fs, p % 2 = 0 ∧ p < 256^8 := by
  intro p hp
  obtain ⟨o,mapped,_⟩ := m.fieldAt (manifest_covers _ p hp)
  obtain ⟨s,_,ok,fit,_⟩ := mapRange_spec.mp mapped
  rw [← m.sites] at hp
  unfold well at ok
  replace ok := of_decide_eq_true ok
  unfold limit at ok
  exact ⟨load_even _ 0 rfl p hp, by omega⟩

theorem Manifest.render (m : Manifest b e fs) (d : Map) :
    (Decisions.render 8 false (plan b e fs d)).image.table = payload b e.relr := by
  have exactWire := m.canonical
  unfold canonicalWire at exactWire
  have eq := production_eq 8 (.inr rfl) (packedSites fs) (fun p hp => (m.valid p hp).2)
  rw [eq] at exactWire
  simp only [Decisions.render, plan, Decisions.entries, eq]
  exact exactWire.symm

theorem Manifest.sorted (m : Manifest b e fs) (d : Map) :
    History.canonical (plan b e fs d).sites = packedSites fs := by
  let p := plan b e fs d
  have h := Decisions.checked_read p m.valid
  rw [m.render d,m.incremental] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

structure Checkpoint (b : ByteArray) (e : Parsed) (fs : List Mixed.Field) (d : Map) : Prop where
  check : MappedHistory.check 8 d
  tagged : Directory.Tagged (region e) (layout d) (bytes b)
  reserved : Directory.Reserved (region e) (layout d)
  visible : Visible 8 false d (disk b)
  opened : reopen 8 false (layout d) (disk b) = Decisions.render 8 false (plan b e fs d)
  valid : Decisions.Valid 8 (plan b e fs d)
  covered : Covered (layout d) (plan b e fs d)

private theorem state_eq {x y : State} (t : x.image.table = y.image.table)
    (words : x.image.words = y.image.words) (same : x.present = y.present) : x = y := by
  rcases x with ⟨⟨a,b⟩,c⟩
  rcases y with ⟨⟨d,e⟩,f⟩
  simp_all

theorem checkpoint_at (s : Sound b e ts) (m : Manifest b e fs) (has : ∃ t, e.relr = some t) :
    Checkpoint b e fs (toMap b e fs (delta b e 36) (delta b e 35)) := by
  obtain ⟨t,has⟩ := has
  have pack := s.packed
  rw [has,TableSpec] at pack
  have r := readback (t := t) s m pack.1 pack.2.1 pack.2.2.2.2.1 (by decide)
  let d := toMap b e fs (delta b e 36) (delta b e 35)
  refine ⟨r.check,⟨r.address,r.length⟩,r.reserved,r.visible,?_,m.valid,manifest_covers fs⟩
  have eq := m.render d
  rw [has] at eq
  exact state_eq (r.contents.trans eq.symm) rfl rfl

theorem checkpoint (s : Sound b e ts) (m : Manifest b e fs) (has : ∃ t, e.relr = some t) :
    ∃ i j, Checkpoint b e fs (toMap b e fs i j) := ⟨_, _, checkpoint_at s m has⟩

end Relr.Elf.Metadata
