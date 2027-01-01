import CacheSeal

/-! The last step of the writer. Once the header, the notes, all entries and all tables are in their places, the
shipped code seals each entry, and the file is one that reads back. -/
open Aeneas Aeneas.Std Result
namespace CacheWritten
open CacheImage CacheClaims CacheFields CacheChecks CacheRows CacheSeal bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A table inside the file, after `n` entries. -/
structure After (n : Nat) (d : Bytes) (width align : Nat) (t : Table) : Prop where
  within : Within d width align t
  behind : entryAt n ≤ t.at_

/-- An entry is in place, and so is what it points to. Only its checksums are missing. -/
structure Placed (symbol align n : Nat) (d : Bytes) (i : Nat) (x : Input) : Prop where
  row : Row (slot d i) x.entry
  input : input symbol d x.entry = x
  path : After n d 1 1 x.entry.path
  names : After n d symbol align x.entry.names
  signatures : After n d symbol align x.entry.signatures
  lengths : After n d 4 4 x.entry.lengths
  reach : After n d 1 8 x.entry.reach
  merged : After n d 1 8 x.entry.merged
  patch : After n d 1 8 x.entry.patch

/-- The header `h` and the keys `k` are in place, and the checksum of the header fits. -/
structure Heading (hash : Checksum) (exe symbol : Nat) (h : Header) (k : Bytes) (d : Bytes) : Prop where
  ours : Ours exe symbol d d.length
  sealed_ : (headerCheck hash d).toNat = num d 60 4
  holds : Holds d h
  keys : keys d = k

/-- Only the checksum of the notes and what is behind the keys may change. -/
theorem Heading.keep {hash : Checksum} {exe symbol : Nat} {h : Header} {k d e : Bytes} (w : Heading hash exe symbol h k d) (len : e.length = d.length)
    (low : ∀ a k, a + k ≤ 40 ∨ (44 ≤ a ∧ a + k ≤ 8456) → part e a k = part d a k) : Heading hash exe symbol h k e := by
  have nums : ∀ a k, a + k ≤ 40 ∨ (44 ≤ a ∧ a + k ≤ 8456) → num e a k = num d a k := fun a k h => congrArg Stub.unsigned (low a k h)
  have fixed_ : fixed e = fixed d := by simp only [fixed,headerLength,keysLength]; rw [low _ _ (by decide),low _ _ (by decide),low _ _ (by decide),low _ _ (by decide)]
  refine ⟨?_,?_,?_,(low _ _ (by decide)).trans w.keys⟩
  · obtain ⟨a,b,c,l,f,g⟩ := w.ours
    exact ⟨(low _ _ (by decide)).trans a,(nums _ _ (by decide)).trans b,(nums _ _ (by decide)).trans c,by rw [nums _ _ (by decide),l,len],f,(nums _ _ (by decide)).trans g⟩
  · rw [headerCheck,fixed_,nums _ _ (by decide)]; exact w.sealed_
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩ := w.holds
    refine ⟨(low _ _ (by decide)).trans h1,(low _ _ (by decide)).trans h2,(nums _ _ (by decide)).trans h3,(nums _ _ (by decide)).trans h4,(nums _ _ (by decide)).trans h5,
      (nums _ _ (by decide)).trans h6,(nums _ _ (by decide)).trans h7,(nums _ _ (by decide)).trans h8,?_,by rw [low _ _ (by decide)]; exact h10,(nums _ _ (by decide)).trans h11,
      (nums _ _ (by decide)).trans h12,(nums _ _ (by decide)).trans h13,(nums _ _ (by decide)).trans h14,(nums _ _ (by decide)).trans h15,?_,?_,?_⟩
    · rw [← h9]; exact List.map_congr_left fun k mem => nums _ _ (by have := List.mem_range.mp mem; omega)
    · rw [← h16]; simp only [flag,nums 101 1 (by decide)]
    · rw [← h17]; simp only [flag,nums 102 1 (by decide)]
    · rw [← h18]; simp only [flag,nums 103 1 (by decide)]

/-- What the writer puts in place before the entries: the header, the keys and the notes `n`. -/
structure Front (hash : Checksum) (exe symbol : Nat) (h : Header) (k n : Bytes) (d : Bytes) : Prop extends Heading hash exe symbol h k d where
  notes : notesOf d h = n ∧ h.notesAt + h.notesLength ≤ d.length ∧ (hash n).toNat = num d 40 4

/-- It stays when nothing changes before the entries and from the notes on. -/
theorem Front.keep {hash : Checksum} {exe symbol : Nat} {h : Header} {k n d e : Bytes} (w : Front hash exe symbol h k n d) (len : e.length = d.length)
    (same : ∀ a k, a + k ≤ 8456 ∨ h.notesAt ≤ a → part e a k = part d a k) : Front hash exe symbol h k n e :=
  ⟨w.toHeading.keep len fun a k h => same a k (by omega),(same _ _ (.inr (Nat.le_refl _))).trans w.notes.1,by rw [len]; exact w.notes.2.1,
    w.notes.2.2.trans (congrArg Stub.unsigned (same 40 4 (.inl (by decide)))).symm⟩

/-- The file for the contents `c`, before its entries are sealed. -/
structure Filled (hash : Checksum) (exe symbol align : Nat) (c : Contents) (d : Bytes) : Prop extends Front hash exe symbol c.header c.keys c.notes d where
  room : entryAt c.header.count ≤ d.length
  behind : entryAt c.header.count ≤ c.header.notesAt
  count : c.inputs.length = c.header.count
  inputs : ∀ i x, c.inputs[i]? = some x → Placed symbol align c.header.count d i x

/-- The loop of the writer: seal the entries one after the other. -/
def sealAll (σ : Type) [Foreign σ] [Calls σ] (seed : Std.U32) : List Std.Usize → Slice Std.U8 → Result (Option (Slice Std.U8))
  | [], d => ok (some d)
  | i :: is, d => do
    let (o,e) ← CacheEntryRecord.seal_at (σ := σ) d i (some seed)
    match o with
    | .Err _ => ok none
    | .Ok _ => sealAll σ seed is e

/-- The checksums of entry `i`. -/
def Sealed (hash : Checksum) (c : Contents) (d : Bytes) (i : Nat) (x : Input) : Prop :=
  (keyCheck hash (slot d i) x.path).toNat = num (slot d i) 44 4 ∧ (namesCheck hash x.names).toNat = num (slot d i) 100 4 ∧
    (tableCheck hash c.keys x.names x.rest).toNat = num (slot d i) 68 4 ∧ (hash x.patch).toNat = num (slot d i) 84 4

/-- Bytes outside of the entries stay. -/
structure Around (n : Nat) (d e : Bytes) : Prop where
  length : e.length = d.length
  keep : ∀ a k, a + k ≤ 8456 ∨ entryAt n ≤ a → part e a k = part d a k

theorem slot_keep {i j : Nat} {d e : Bytes} (apart : i ≠ j) (keep : ∀ a k, a + k ≤ entryAt i ∨ entryAt i + 152 ≤ a → part e a k = part d a k) :
    slot e j = slot d j := keep _ _ (by simp only [entryAt,entryLength]; omega)

private theorem seal_loop {hash : Checksum} (is : Checks σ hash) {symbol : Std.Usize} (size : core.mem.size_of (σ := σ) bald_input_facts.member.GsymMeta = ok symbol)
    {align : Nat} {c : Contents} {seed : Std.U32} (seeded : seed = ⟨hash c.keys⟩) (count : c.inputs.length = c.header.count) :
    ∀ (l : List Std.Usize) (i : Nat) (d : Slice Std.U8), l.map (·.val) = List.range' i (c.header.count - i) → i ≤ c.header.count →
      entryAt c.header.count ≤ d.val.length → keys d.val = c.keys → (∀ j x, c.inputs[j]? = some x → Placed symbol.val align c.header.count d.val j x) →
      (∀ j x, j < i → c.inputs[j]? = some x → Sealed hash c d.val j x) →
      ∃ e, sealAll σ seed l d = ok (some e) ∧ Around c.header.count d.val e.val ∧
        (∀ j x, c.inputs[j]? = some x → Placed symbol.val align c.header.count e.val j x ∧ Sealed hash c e.val j x) := by
  intro l
  induction l with
  | nil =>
    intro i d order le _ _ placed sealed_
    have : c.header.count - i = 0 := by have := congrArg List.length order; simpa using this.symm
    exact ⟨d,rfl,⟨rfl,fun _ _ _ => rfl⟩,fun j x at_ => ⟨placed j x at_,sealed_ j x (by have := (List.getElem?_eq_some_iff.mp at_).1; omega) at_⟩⟩
  | cons a l ih =>
    intro i d order le room key placed sealed_
    obtain ⟨m,more⟩ : ∃ m, c.header.count - i = m + 1 := ⟨c.header.count - i - 1,by
      have := congrArg List.length order; simp only [List.length_map,List.length_cons,List.length_range'] at this; omega⟩
    rw [more,List.range'_succ,List.map_cons,List.cons.injEq] at order
    obtain ⟨av,order⟩ := order
    have av : a.val = i := av
    obtain ⟨x,at_⟩ : ∃ x, c.inputs[i]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have p := placed i x at_
    have top : d.val.length ≤ Std.Usize.max := d.property
    have inside : entryAt i + 152 ≤ entryAt c.header.count := by simp only [entryAt,entryLength]; omega
    have fits : CacheRows.Fits (slot d.val a.val) := fun k mem => by
      rw [av]
      have e0 := congrArg Table.at_ p.row.path; have e1 := congrArg Table.at_ p.row.names; have e2 := congrArg Table.at_ p.row.signatures
      have e3 := congrArg Table.at_ p.row.lengths; have e4 := congrArg Table.at_ p.row.reach; have e5 := congrArg Table.at_ p.row.merged
      have e6 := congrArg Table.at_ p.row.patch
      simp only at e0 e1 e2 e3 e4 e5 e6
      have w0 := p.path.within.1; have w1 := p.names.within.1; have w2 := p.signatures.within.1; have w3 := p.lengths.within.1
      have w4 := p.reach.within.1; have w5 := p.merged.within.1; have w6 := p.patch.within.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have one : ∀ {width al : Nat} {t : Table}, After c.header.count d.val width al t → Region d.val a.val width t :=
      fun w => ⟨w.within.1,by rw [av]; exact Nat.le_trans inside w.behind⟩
    obtain ⟨e,run,len,keep,row,s1,s2,s3,s4⟩ := seal_exact is size d a (some seed) (fun s h => by simp only [Option.some.injEq] at h; rw [← h,seeded,key])
      (by rw [av]; omega) fits x.entry (by rw [av]; exact p.row)
      ⟨one p.path,one p.names,one p.signatures,one p.lengths,one p.reach,one p.merged,one p.patch⟩
    rw [av] at keep row s1 s2 s3 s4
    have path : Table.bytes d.val 1 x.entry.path = x.path := congrArg Input.path p.input
    rw [p.input] at s2 s3 s4
    rw [path] at s1
    rw [key] at s3
    have round : Around c.header.count d.val e.val := ⟨len,fun a k h => keep a k (by
      rcases h with h | h
      · exact .inl (by simp only [entryAt,entriesAt,headerLength,keysLength]; omega)
      · exact .inr (Nat.le_trans inside h))⟩
    have table : ∀ {width al : Nat} {t : Table}, After c.header.count d.val width al t → After c.header.count e.val width al t ∧
        Table.bytes e.val width t = Table.bytes d.val width t :=
      fun w => ⟨⟨⟨by rw [len]; exact w.within.1,w.within.2⟩,w.behind⟩,round.keep _ _ (.inr w.behind)⟩
    have placed' : ∀ j y, c.inputs[j]? = some y → Placed symbol.val align c.header.count e.val j y := fun j y here => by
      have q := placed j y here
      refine ⟨?_,?_,(table q.path).1,(table q.names).1,(table q.signatures).1,(table q.lengths).1,(table q.reach).1,(table q.merged).1,(table q.patch).1⟩
      · by_cases same : i = j
        · subst same; rw [at_] at here; obtain rfl := Option.some.inj here; exact row
        · rw [slot_keep same keep]; exact q.row
      · refine Eq.trans ?_ q.input
        simp only [CacheClaims.input,(table q.path).2,(table q.names).2,(table q.signatures).2,(table q.lengths).2,(table q.reach).2,(table q.merged).2,(table q.patch).2]
    obtain ⟨f,rest,around,done⟩ := ih (i+1) e (by rw [order]; congr 1; omega) (by omega) (by rw [len]; exact room)
      (by rw [← key]; exact round.keep _ _ (.inl (by decide))) placed' (fun j y lt here => by
        by_cases same : i = j
        · subst same; rw [at_] at here; obtain rfl := Option.some.inj here; exact ⟨s1,s2,s3,s4⟩
        · rw [Sealed,slot_keep same keep]; exact sealed_ j y (by omega) here)
    refine ⟨f,?_,⟨by rw [around.length,len],fun a k h => (around.keep a k h).trans (round.keep a k h)⟩,done⟩
    simp only [sealAll,run,bind_ok,bind_tc_ok,uncurry]; exact rest

/-- **Sealing completes the file.** What the writer put in place becomes an `Image`, which reads back whole. -/
theorem sealed_image {hash : Checksum} (is : Checks σ hash) {symbol : Std.Usize} (size : core.mem.size_of (σ := σ) bald_input_facts.member.GsymMeta = ok symbol)
    {exe align : Nat} {c : Contents} {d : Slice Std.U8} (w : Filled hash exe symbol.val align c d.val) {l : List Std.Usize}
    (order : l.map (·.val) = List.range c.header.count) :
    ∃ e, sealAll σ ⟨hash c.keys⟩ l d = ok (some e) ∧ Image hash exe symbol.val align c e.val := by
  obtain ⟨e,run,around,done⟩ := seal_loop is size rfl w.count l 0 d (by rw [order,List.range_eq_range']; rfl) (Nat.zero_le _) w.room w.keys w.inputs
    (fun _ _ no => absurd no (Nat.not_lt_zero _))
  have front := w.toFront.keep around.length fun a k h => around.keep a k (h.imp id fun h => Nat.le_trans w.behind h)
  refine ⟨e,run,front.ours,front.sealed_,front.holds,by rw [around.length]; exact w.room,front.keys,front.notes,w.count,fun i x at_ => ?_⟩
  obtain ⟨p,s1,s2,s3,s4⟩ := done i x at_
  exact ⟨p.row,p.input,⟨p.path.within,p.names.within,p.signatures.within,p.lengths.within,p.reach.within,p.merged.within,p.patch.within⟩,s1,s2,s3,s4⟩

#print axioms sealed_image
end CacheWritten
