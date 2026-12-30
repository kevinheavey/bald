import PeLinkPieces
import PeLinkStored
import PeLinkTablesImportProofs

/-! What the proofs about table writers say of memory holds of a file that Windows can load. They read an image byte by byte (`Tables.Memory`), and the claim has
its own reader (`Mapped`), so this compares the two. See clanker-docs/pe-link-claim.md. -/
namespace PeLink
open CoreLink Relr

/-- The sections of a file as the readers of tables see them. -/
def View.loads (v : View) (b : ByteArray) : Tables.Memory :=
  ⟨v.imageSize,fun a => if (v.mapped b).Covers a 1 then some (UInt8.ofNat ((v.mapped b).byte a)) else none⟩

private theorem adjacent_in {align : Nat} (pos : 0 < align) : ∀ {rs : List Region} {next stop : Nat}, Adjacent align next rs stop →
    next ≤ stop ∧ ∀ r ∈ rs, next ≤ r.address ∧ r.address+r.size ≤ stop
  | [], _, _, h => ⟨Nat.le_of_eq h,by simp⟩
  | r :: rs, next, stop, ⟨here,_,rest⟩ => by
    obtain ⟨le,each⟩ := adjacent_in pos rest
    have grow (n : Nat) : n ≤ up align n := by
      unfold up
      have := Nat.div_add_mod (n+align-1) align
      have := Nat.mod_lt (n+align-1) pos
      rw [Nat.mul_comm]; omega
    have := grow (next+r.size)
    refine ⟨by omega,fun q mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := each q mem; omega

/-- What a section covers is behind the headers and inside the image. -/
theorem covers_bounds {b : ByteArray} {v : View} (h : Sound b v) {a n : Nat} (c : (v.mapped b).Covers a n) : 0 < a ∧ a+n ≤ v.imageSize := by
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp c
  have mem := List.mem_of_find?_eq_some e
  have inside := List.find?_some e
  simp only [decide_eq_true_eq] at inside
  have align : 0 < v.sectionAlign := by have := h.placed.aligns.2.1.1; omega
  have at_ := (adjacent_in align h.placed.adjacent).2 r mem
  have head : 0 < v.headerSize := by
    have := h.framed.fits.1
    have aligned := h.framed.aligned.1
    unfold sectionTable optional at this
    omega
  have : 0 < up v.sectionAlign v.headerSize := by
    have := Nat.div_add_mod (v.headerSize+v.sectionAlign-1) v.sectionAlign
    have := Nat.mod_lt (v.headerSize+v.sectionAlign-1) align
    unfold up
    rw [Nat.mul_comm]; omega
  omega

section
variable {b : ByteArray} {v : View}

private theorem byte_small (m : Mapped) (a : Nat) : m.byte a < 256 := by
  unfold Mapped.byte
  split
  · unfold Elf.bytes; split
    · exact UInt8.toNat_lt _
    · decide
  · decide

theorem loads_get (h : Sound b v) {a : Nat} (c : (v.mapped b).Covers a 1) : (v.loads b).get a = .ok (UInt8.ofNat ((v.mapped b).byte a)) := by
  have := covers_bounds h c
  unfold Tables.Memory.get View.loads
  dsimp only
  rw [ite_eq_left (by omega),ite_eq_left c]

theorem loads_number (h : Sound b v) : ∀ {n a : Nat}, (v.mapped b).Covers a n → (v.loads b).number a n = .ok ((v.mapped b).number a n)
  | 0, _, _ => rfl
  | n+1, a, c => by
    have first := loads_get h (covers_part c (Nat.le_refl a) (by omega))
    have rest := loads_number h (n := n) (a := a+1) (covers_part c (by omega) (by omega))
    unfold Tables.Memory.number
    rw [first,rest]
    have small := byte_small (v.mapped b) a
    simp only [bind,Except.bind,pure,Except.pure]
    congr 1
    rw [Nat.add_comm n 1,number_split]
    have one : (v.mapped b).number a 1 = (v.mapped b).byte a := by simp [Mapped.number,Store.read,value,List.range_succ]
    rw [one,Nat.pow_one]
    congr 1
    simp; omega

private theorem holds_read (h : Sound b v) : ∀ {cs : List Nat} {a : Nat}, (∀ i < cs.length, (v.mapped b).Covers (a+i) 1) → Store.read (v.mapped b).byte a cs.length = cs →
    (v.loads b).Holds a (cs.map UInt8.ofNat)
  | [], _, _, _ => trivial
  | c :: cs, a, covers, is => by
    have parts : Store.read (v.mapped b).byte a (cs.length+1) = (v.mapped b).byte a :: Store.read (v.mapped b).byte (a+1) cs.length := by
      unfold Store.read
      rw [List.range_succ_eq_map,List.map_cons,List.map_map]
      congr 1
      exact List.map_congr_left fun i _ => by simp only [Function.comp]; congr 1; omega
    rw [List.length_cons,parts,List.cons.injEq] at is
    refine ⟨by rw [loads_get h (by simpa using covers 0 (by simp)),is.1],holds_read h (fun i lt => ?_) is.2⟩
    have := covers (i+1) (by simp; omega)
    rwa [show a+1+i = a+(i+1) by omega]

theorem loads_text (h : Sound b v) {a : Nat} {s : String} (t : (v.mapped b).Text a s) : (v.loads b).text a = .ok s := by
  obtain ⟨covers,_,free,read⟩ := t
  have len : (s.toList.map Char.toNat ++ [0]).length = s.length+1 := by simp [String.length_toList]
  have small : ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < 256 := by
    intro c mem
    have inside : c.toNat ∈ Store.read (v.mapped b).byte a (s.length+1) := by rw [read]; exact List.mem_append_left _ (List.mem_map_of_mem mem)
    obtain ⟨i,_,is⟩ := List.mem_map.mp inside
    have := byte_small (v.mapped b) (a+i)
    refine ⟨Nat.pos_of_ne_zero fun z => free (List.mem_map.mpr ⟨c,mem,z⟩),by omega⟩
  refine Tables.Memory.text_ended (by simpa [Tables.writable] using small) ?_
  have := holds_read h (cs := s.toList.map Char.toNat ++ [0]) (a := a) (fun i lt => covers_part covers (by omega) (by rw [len] at lt; omega)) (by rw [len]; exact read)
  simpa [Tables.ended,Function.comp_def] using this

/-- An entry of a lookup table that is no end. -/
theorem loads_name (h : Sound b v) {w a : Nat} {x : ImportName} (wants_ : Wants (v.mapped b) w a x) (some_ : (v.mapped b).number a w ≠ 0) :
    (v.loads b).importName w a = .ok (some x) := by
  obtain ⟨covers,says⟩ := wants_
  unfold Tables.Memory.importName
  rw [loads_number h covers]
  cases x with
  | ordinal n =>
    obtain ⟨low,is⟩ := says
    simp [is,require,low,bind,Except.bind,pure,Except.pure]
  | named s hint =>
    obtain ⟨low,there,is,text⟩ := says
    have : ¬2^(8*w-1) ≤ (v.mapped b).number a w := by omega
    simp [this,some_,loads_number h there,loads_text h text,is,bind,Except.bind,pure,Except.pure]

private theorem slots_at {w first : Nat} : ∀ {names : List ImportName} {xs : List (Nat × ImportName)}, xs.length = names.length →
    (∀ (k : Nat) s, xs[k]? = some s → s.1 = first+w*k ∧ names[k]? = some s.2) → Tables.slotsAt w first names = xs.toArray := by
  intro names xs len each
  unfold Tables.slotsAt
  congr 1
  refine List.ext_getElem? fun k => ?_
  cases at_ : xs[k]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp at_
    simp; omega
  | some s =>
    obtain ⟨one,two⟩ := each k s at_
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp two
    rw [List.getElem?_zip_eq_some]
    refine ⟨?_,two⟩
    rw [List.getElem?_range' lt]
    simp [one]

/-- A lookup table that the claim's reader follows, for the table's reader. -/
private theorem loads_names (h : Sound b v) {w p first : Nat} {ok : Nat → Prop} {i : Import} (slots : Rows (Slot (v.mapped b) w p first ok) (Ended (v.mapped b) w) w p i.slots.toList)
    (wide : 0 < w) : (v.loads b).list ((v.loads b).importName w) w p = .ok (i.slots.toList.map (·.2)) ∧ Tables.slotsAt w first (i.slots.toList.map (·.2)) = i.slots := by
  obtain ⟨stop,open_,each⟩ := slots.at
  constructor
  · refine Tables.Memory.list_ok ?_ (fun k lt => ?_) ?_
    · have := (covers_bounds h stop.1).2
      have : i.slots.toList.length ≤ w*i.slots.toList.length := Nat.le_mul_of_pos_left _ wide
      rw [List.length_map]
      change _ < v.imageSize
      omega
    · rw [List.length_map] at lt
      have := (each k _ (List.getElem?_eq_getElem lt)).2.2
      have open_ := open_ k lt
      rw [loads_name h this (fun z => open_ ⟨this.1,z⟩)]
      simp
    · rw [List.length_map]
      have end_ := loads_number h stop.1
      rw [stop.2] at end_
      unfold Tables.Memory.importName
      rw [end_]
      rfl
  · rw [slots_at (xs := i.slots.toList) (by simp) fun k s at_ => ⟨?_,by simp [at_]⟩]
    have := (each k s at_).1
    omega

/-- **Both readers find the same DLL**, if its row is no end. -/
theorem loads_row (h : Sound b v) {w : Nat} {table : Nat × Nat} {a : Nat} {i : Import} (s : Startup (v.mapped b) w table a i) (wide : 0 < w)
    (name : (v.mapped b).number (a+12) 4 ≠ 0) (first : (v.mapped b).number (a+16) 4 ≠ 0) : (v.loads b).importRow w a = .ok (some i) := by
  obtain ⟨row,now,_,library,slots⟩ := s
  have field (off : Nat) (le : off+4 ≤ 20) := loads_number h (covers_part row (c := a+off) (k := 4) (by omega) (by omega))
  have e0 := field 0 (by omega)
  rw [Nat.add_zero] at e0
  generalize from_ : lookupOf (v.mapped b) a = p at slots
  obtain ⟨names,same⟩ := loads_names h slots wide
  unfold Tables.Memory.importRow
  unfold lookupOf at from_
  simp only [e0,field 12 (by omega),field 16 (by omega),name,first,or_self,ite_false,loads_text h library,from_,names,same,bind,Except.bind,pure,Except.pure]
  obtain ⟨l,d,ss⟩ := i
  dsimp only at now
  rw [now]

/-- A row of `Offered` is one for the table's reader too. -/
theorem loads_offered (h : Sound b v) {w a first : Nat} {library : String} {names : List ImportName} (o : Offered (v.mapped b) w a library first names)
    (covers : (v.mapped b).Covers a 20) (some_ : 0 < first) (wide : 0 < w) : (v.loads b).importRow w a = .ok (some (offer w library first names)) := by
  have field (off : Nat) (le : off+4 ≤ 20) := loads_number h (covers_part covers (c := a+off) (k := 4) (by omega) (by omega))
  have e0 := field 0 (by omega)
  rw [Nat.add_zero] at e0
  have read : (v.loads b).list ((v.loads b).importName w) w ((v.mapped b).number a 4) = .ok names := by
    refine Tables.Memory.list_ok ?_ (fun k lt => ?_) ?_
    · have := (covers_bounds h o.stop.1).2
      have : names.length ≤ w*names.length := Nat.le_mul_of_pos_left _ wide
      change _ < v.imageSize
      omega
    · obtain ⟨wants_,open_⟩ := o.entry k _ (List.getElem?_eq_getElem lt)
      exact loads_name h wants_ open_
    · have end_ := loads_number h o.stop.1
      rw [o.stop.2] at end_
      unfold Tables.Memory.importName
      rw [end_]
      rfl
  have same : Tables.slotsAt w first names = (names.zipIdx.map fun p => (first+w*p.2,p.1)).toArray := slots_at (by simp) fun k s at_ => by
    rw [List.getElem?_map,List.getElem?_zipIdx] at at_
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨by simp,hx⟩
  have name : (v.mapped b).number (a+12) 4 ≠ 0 := fun z => by
    have := o.library.1
    rw [z] at this
    exact absurd (covers_bounds h this).1 (by omega)
  have slots : (v.mapped b).number (a+16) 4 ≠ 0 := by rw [o.slots]; omega
  unfold Tables.Memory.importRow
  simp only [e0,field 12 (by omega),field 16 (by omega),name,slots,or_self,ite_false,loads_text h o.library,o.lookup,read,bind,Except.bind,pure,Except.pure]
  rw [o.slots,same]
  rfl

/-- **The DLLs that a proof about a table finds are those of the claim's view of the file.** The row behind them is empty. -/
theorem loads_imports (h : Sound b v) {libraries : List Import} (there : v.directory 1 ≠ (0,0)) (reads : (v.loads b).imports v.machine (v.directory 1).1 = .ok libraries)
    (stop : (v.loads b).number ((v.directory 1).1+20*libraries.length+12) 4 = .ok 0) :
    ∃ later : List (Import × Nat), v.imports.toList = libraries ++ later.map (·.1) ∧ v.handles.toList = later.map (·.2) ∧
      Listed (v.mapped b) (Delayed (v.mapped b) v.base v.machine.width) 32 (v.directory 13) later := by
  obtain ⟨now,later,is,handles,one,two⟩ := h.imports
  refine ⟨later,?_,handles,two⟩
  rw [is]
  congr 1
  unfold Listed at one
  rw [ite_eq_right there] at one
  obtain ⟨last,open_,each⟩ := one.at
  obtain ⟨found,_⟩ := Tables.Memory.list_rows reads
  have wide : 0 < v.machine.width := by cases v.machine <;> decide
  -- A row that the table's reader finds is no end.
  have full {a : Nat} (c : (v.mapped b).Covers a 20) {i : Import} (r : (v.loads b).importRow v.machine.width a = .ok (some i)) :
      (v.mapped b).number (a+12) 4 ≠ 0 ∧ (v.mapped b).number (a+16) 4 ≠ 0 := by
    have field (off : Nat) (le : off+4 ≤ 20) := loads_number h (covers_part c (c := a+off) (k := 4) (by omega) (by omega))
    have e0 := field 0 (by omega)
    rw [Nat.add_zero] at e0
    unfold Tables.Memory.importRow at r
    simp only [e0,field 12 (by omega),field 16 (by omega),bind,Except.bind] at r
    constructor
    all_goals
      intro z
      rw [ite_eq_left (by omega)] at r
      cases r
  have zero {a : Nat} (z : (v.mapped b).number a 20 = 0) : (v.mapped b).number (a+12) 4 = 0 := by
    have s := number_split (v.mapped b) a 12 8
    have t := number_split (v.mapped b) (a+12) 4 4
    rw [show 12+8 = 20 from rfl,z] at s
    rw [show 4+4 = 8 from rfl] at t
    omega
  have count : now.length = libraries.length := by
    rcases Nat.lt_trichotomy now.length libraries.length with lt | eq | gt
    · exact absurd (zero last.1.2) (full last.1.1 (found _ lt)).1
    · exact eq
    · have row := each _ _ (List.getElem?_eq_getElem gt)
      have c := covers_part row.row (c := (v.directory 1).1+20*libraries.length+12) (k := 4) (by omega) (by omega)
      rw [loads_number h c] at stop
      have text := row.library
      rw [Except.ok.inj stop] at text
      exact absurd (covers_bounds h text.1).1 (by omega)
  refine List.ext_getElem count fun k one two => ?_
  have row := each k _ (List.getElem?_eq_getElem one)
  have r := found k two
  obtain ⟨name,first⟩ := full row.row r
  rw [loads_row h row wide name first] at r
  exact Option.some.inj (Except.ok.inj r)

/-- **Bytes that a section of the file has are in memory at their address.** `at_` is the place in the section. -/
theorem loads_holds (h : Sound b v) {r : Region} (mem : r ∈ v.regions.toList) {at_ : Nat} : ∀ {bs : List UInt8} {k : Nat}, at_+k+bs.length ≤ min r.size r.stored →
    (∀ i (lt : i < bs.length), Elf.bytes b (r.offset+at_+k+i) = bs[i].toNat) → (v.loads b).Holds (r.address+at_+k) bs
  | [], _, _, _ => trivial
  | c :: bs, k, fits, are => by
    rw [List.length_cons] at fits
    have found := region_only h mem Nat.one_pos (a := r.address+at_+k) (by omega) (by omega)
    have covers : (v.mapped b).Covers (r.address+at_+k) 1 := by unfold Mapped.Covers; rw [found]; rfl
    refine ⟨?_,loads_holds h mem (k := k+1) (by omega) fun i lt => ?_⟩
    · rw [loads_get h covers]
      have first := are 0 (by simp)
      simp only [Nat.add_zero,List.getElem_cons_zero] at first
      have : (v.mapped b).byte (r.address+at_+k) = c.toNat := by
        simp only [Mapped.byte,found,Option.bind_some,Region.position]
        rw [ite_eq_left (by omega),← first]
        change Elf.bytes b _ = _
        congr 1; omega
      rw [this]
      simp
    · have := are (i+1) (by simp; omega)
      rw [show r.offset+at_+(k+1)+i = r.offset+at_+k+(i+1) by omega,this]
      simp

/-- The second directory only has DLLs that are loaded late. -/
theorem Listed.all_late {m : Mapped} {base w : Nat} {d : Nat × Nat} {later : List (Import × Nat)} (h : Listed m (Delayed m base w) 32 d later) :
    ∀ p ∈ later, p.1.delayed = true := by
  intro p mem
  unfold Listed at h
  split at h
  · rw [h] at mem; cases mem
  · obtain ⟨_,_,each⟩ := h.at
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
    exact (each k p at_).later

/-- **The same for a DLL that is loaded late.** Its handle is the claim's too. -/
theorem loads_late (h : Sound b v) {base w a : Nat} {i : Import × Nat} (s : Delayed (v.mapped b) base w a i) (wide : 0 < w) {d : Tables.DelayImport}
    (r : (v.loads b).delayRow w base a = .ok (some d)) : i = (d.imports,d.handle) := by
  have field (off : Nat) (le : off+4 ≤ 32) := loads_number h (covers_part s.row (c := a+off) (k := 4) (by omega) (by omega))
  have e0 := field 0 (by omega)
  rw [Nat.add_zero] at e0
  have name : (v.mapped b).number (a+4) 4 ≠ 0 := fun z => by
    have := s.library.1
    rw [z] at this
    exact absurd (covers_bounds h this).1 (by omega)
  obtain ⟨names,same⟩ := loads_names h s.slots wide
  unfold Tables.Memory.delayRow at r
  simp only [e0,field 4 (by omega),field 8 (by omega),field 12 (by omega),field 16 (by omega),name,s.relative,ite_false,loads_text h s.library,names,same,require,
    bind,Except.bind,pure,Except.pure] at r
  generalize Tables.Memory.rows _ _ _ _ = stubs at r
  cases stubs with
  | error => cases r
  | ok =>
    cases r
    refine Prod.ext ?_ s.handle
    have := s.later
    obtain ⟨⟨l,late,ss⟩,_⟩ := i
    cases this
    rfl

/-- **The DLLs of the delayed directory are those that a proof about it finds**, each with its handle. -/
theorem loads_delays (h : Sound b v) {libraries : List Tables.DelayImport} (there : v.directory 13 ≠ (0,0))
    (reads : (v.loads b).delayImports v.machine v.base (v.directory 13).1 = .ok libraries) {later : List (Import × Nat)}
    (are : Listed (v.mapped b) (Delayed (v.mapped b) v.base v.machine.width) 32 (v.directory 13) later) : later = libraries.map fun d => (d.imports,d.handle) := by
  unfold Listed at are
  rw [ite_eq_right there] at are
  obtain ⟨last,_,each⟩ := are.at
  obtain ⟨found,stop⟩ := Tables.Memory.list_rows reads
  have wide : 0 < v.machine.width := by cases v.machine <;> decide
  -- A row without a name is an end.
  have named {a : Nat} (c : (v.mapped b).Covers a 32) : (v.loads b).delayRow v.machine.width v.base a = .ok none ↔ (v.mapped b).number (a+4) 4 = 0 := by
    have e0 := loads_number h (covers_part c (c := a) (k := 4) (by omega) (by omega))
    have e4 := loads_number h (covers_part c (c := a+4) (k := 4) (by omega) (by omega))
    unfold Tables.Memory.delayRow
    simp only [e0,e4,bind,Except.bind]
    constructor
    · refine fun r => Decidable.byContradiction fun full => ?_
      rw [ite_eq_right full] at r
      repeat (first | cases r | split at r)
    · intro z
      rw [ite_eq_left z]; rfl
  have count : later.length = libraries.length := by
    rcases Nat.lt_trichotomy later.length libraries.length with lt | eq | gt
    · have none_ := (named last.1.1).mpr (by
        have s := number_split (v.mapped b) ((v.directory 13).1+32*later.length) 4 28
        have t := number_split (v.mapped b) ((v.directory 13).1+32*later.length+4) 4 24
        rw [show 4+28 = 32 from rfl,last.1.2] at s
        rw [show 4+24 = 28 from rfl] at t
        omega)
      rw [found _ lt] at none_
      cases none_
    · exact eq
    · have row := each _ _ (List.getElem?_eq_getElem gt)
      have text := row.library
      rw [(named row.row).mp stop] at text
      exact absurd (covers_bounds h text.1).1 (by omega)
  refine List.ext_getElem (by simpa using count) fun k one two => ?_
  rw [List.getElem_map]
  exact loads_late h (each k _ (List.getElem?_eq_getElem one)) wide (found k (by simpa using two))

/-- And the first one only those that are not. -/
theorem Listed.all_now {m : Mapped} {table : Nat × Nat} {w : Nat} {d : Nat × Nat} {now : List Import} (h : Listed m (Startup m w table) 20 d now) :
    ∀ i ∈ now, i.delayed = false := by
  intro i mem
  unfold Listed at h
  split at h
  · rw [h] at mem; cases mem
  · obtain ⟨_,_,each⟩ := h.at
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
    exact (each k i at_).now

end
#print axioms loads_holds
#print axioms loads_delays
#print axioms loads_imports
end PeLink
