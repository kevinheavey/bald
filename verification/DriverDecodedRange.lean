import DriverDomainRelaRows
import DriverFieldRange
import SystemLinkLoadedProofs

/-! Extra raw tests for one target section of a regular object. They do
not change the driver domain or require a particular layout. -/
namespace LinkReference.Equivalence.DriverDecodedRange
open DriverGnuDomain DriverDomainRela Relr.Elf Relr.Elf.Objects SystemLink
open LinkObjects (rowOffsets tablesFor offsetsOf)

/-- The unsigned little-endian word interpreted as an ELF64 signed addend.
All bit patterns are allowed. -/
def addend (b : ByteArray) (p : Nat) : Int :=
  CoreLink.signed 8 (number b (p+16) 8)

private theorem word (u : Nat) (bound : u < 2^64) :
    let a := CoreLink.signed 8 u;
    -2^63 ≤ a ∧ a < 2^63 ∧ a % 2^64 = (u : Int) := by
  dsimp only [CoreLink.signed]
  split <;> omega

theorem signed (b : ByteArray) (p : Nat) :
    (decode b p).addend = addend b p ∧
    -2^63 ≤ addend b p ∧ addend b p < 2^63 ∧
    addend b p % 2^64 = (number b (p+16) 8 : Int) := by
  simp only [decode,Reloc.ofCrel,StaticRelocations.row,addend,true_and]
  exact word _ (View.number_small b (p+16) 8)

/-- Pairwise on occurrences across all matching tables. Adjacent fields
are legal in either order, repeated offsets are not. -/
def checkRows (b : ByteArray) (size count : Nat) (ps : List Nat) : Bool :=
  (ps.all fun p => number b (p+12) 4 < count && number b p 8 + 4 ≤ size) &&
  decide (ps.Pairwise fun p q =>
    number b p 8 + 4 ≤ number b q 8 ∨ number b q 8 + 4 ≤ number b p 8)

def checkSection (b : ByteArray) (sections : Array Section) (s : Section) : Bool :=
  let ts := sections.toList.filter fun t => t.info == s.index && t.relocations
  (sections.filter (·.kind == 2)).toList.any fun st =>
    (ts.all fun t => t.link == st.index) && checkRows b s.size (st.size/24) (offsetsOf ts)

/-- Companion to regular, computed from bytes and a section number only.
The short reader uses the ELF64 directory at e_shoff. -/
def check (b : ByteArray) (n : Nat) : Bool :=
  let sections := (Array.range (number b 60 2)).map (Short.row b)
  sections[n]?.any (checkSection b sections)

variable {file raw : ObjectFile} {f : FileInfo} {s : Section} {n k : Nat}
  {d : SystemLink.Contribution} {r : Reloc}

/-- Once the directory and count have been identified, the raw row test
is exact. In particular it places no restriction on the signed word. -/
theorem rows_iff {b : ByteArray} (h : Ordered b f s d) :
    checkRows b s.size f.symbols.size (rowOffsets f s) = true ↔
    (∀ r ∈ d.relocs.toList, r.symbol < f.symbols.size ∧ r.offset + 4 ≤ s.size) ∧
    d.relocs.toList.Pairwise fun r u => r.offset + 4 ≤ u.offset ∨ u.offset + 4 ≤ r.offset := by
  rw [h.rows,List.forall_mem_map,List.pairwise_map]
  simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  <;> rfl

private theorem checks {b : ByteArray} (reg : regular b = true) (tabs : Short.Tables b f)
    (slot : f.sections[n]? = some s) (ok : check b n = true) :
    (∀ t ∈ tablesFor f s, t.link = f.table) ∧
    checkRows b s.size f.symbols.size (rowOffsets f s) = true := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq] at reg
  have nz : number b 60 2 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt reg.1.1.1.1.1.2)
  have sections := tabs.sections
  simp only [Short.readSections,Array.size_map,Array.size_range,← Short.num_eq,
    ite_eq_right nz] at sections
  unfold check at ok
  simp only [← sections,slot,Option.any_some,checkSection] at ok
  rcases tabs.symbols with ⟨_,indep⟩ | ⟨st,_,one,_,index,count,_⟩
  · obtain ⟨st,mem,_⟩ := List.any_eq_true.mp ok
    obtain ⟨mt,kind⟩ := Array.mem_filter.mp (Array.mem_toList_iff.mp mem)
    have := indep st mt
    simp [symbolIndependent,beq_iff_eq.mp kind] at this
  · rw [one] at ok
    obtain ⟨t,mem,test⟩ := List.any_eq_true.mp ok
    have eq : t = st := List.mem_singleton.mp mem
    subst t
    rw [index,count]
    exact ⟨fun _ ht => eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).1 _ ht),
      (Bool.and_eq_true_iff.mp test).2⟩

private theorem kept (sel : Selected file raw f) {i : Nat} (lt : i < f.symbols.size) :
    ∃ y, file.symbols[i]? = some y := by
  obtain ⟨reader,like⟩ := sel.symbols
  have bound : i < (Finish.bound reader.finish (Resolved.plain reader.options raw)).symbols.size := by
    rw [← sel.retained.decoded.count] at lt
    unfold Finish.bound Resolved.plain
    split <;> split <;> simpa only [Array.size_map] using lt
  exact ⟨_,like.symbols i _ (Array.getElem?_eq_getElem bound)⟩

/-- Index zero is a valid slot (STN_UNDEF). Existence of a slot does
not imply a definition, or preservation of its binding under selection. -/
structure Valid (file raw : ObjectFile) (f : FileInfo) (s : Section)
    (d : SystemLink.Contribution) (k : Nat) (r : Reloc) : Prop where
  origin : ∃ p, (rowOffsets f s)[k]? = some p ∧ Field file.bytes p ∧
    r.offset = number file.bytes p 8 ∧ r.symbol = number file.bytes (p+12) 4 ∧
    r.addend = addend file.bytes p
  pc : r.code = 2
  ordinary : r.base = none
  range : -2^63 ≤ r.addend ∧ r.addend < 2^63
  index : r.symbol < f.symbols.size
  symbols : ∃ y z w, f.symbols[r.symbol]? = some y ∧ raw.symbols[r.symbol]? = some z ∧
    file.symbols[r.symbol]? = some w
  room : r.offset + 4 ≤ d.size

structure Safe (file raw : ObjectFile) (f : FileInfo) (s : Section)
    (d : SystemLink.Contribution) : Prop where
  linked : ∀ t ∈ tablesFor f s, t.link = f.table
  rows : Ordered file.bytes f s d
  valid : ∀ k r, d.relocs[k]? = some r → Valid file raw f s d k r
  separate : d.relocs.toList.Pairwise fun r u =>
    r.offset + 4 ≤ u.offset ∨ u.offset + 4 ≤ r.offset

theorem selected (reg : regular file.bytes = true) (sel : Selected file raw f)
    (slot : file.sections[n]? = some d) (live : d.alloc = true ∨ d.kind = 7)
    (ok : check file.bytes n = true) :
    ∃ s, f.sections[n]? = some s ∧ s.index = n ∧ Safe file raw f s d := by
  obtain ⟨_,_,s,at_,idx,read⟩ := DriverPCNumber.sectionAt sel slot
  have tabs := sel.retained.decoded.tables
  have rows := input reg tabs read live
  obtain ⟨links,test⟩ := checks reg tabs at_ ok
  obtain ⟨each,apart⟩ := (rows_iff rows).mp test
  refine ⟨s,at_,idx,links,rows,?_,apart⟩
  · intro k r entry
    obtain ⟨lt,room⟩ := each r (Array.mem_toList_iff.mpr (Array.mem_of_getElem? entry))
    obtain ⟨p,hp,field,rfl,code,_⟩ := rows.atIndex entry
    have rawLt : number file.bytes (p+12) 4 < raw.symbols.size := by
      rw [sel.retained.decoded.count]; exact lt
    obtain ⟨w,hw⟩ := kept sel lt
    have a := signed file.bytes p
    exact ⟨⟨p,hp,field,rfl,rfl,a.1⟩,code,rfl,by rw [a.1]; exact ⟨a.2.1,a.2.2.1⟩,lt,
      ⟨_,_,w,Array.getElem?_eq_getElem lt,Array.getElem?_eq_getElem rawLt,hw⟩,
      by rw [read.size]; exact room⟩

theorem disjoint (h : Safe file raw f s d) {j : Nat} {u : Reloc}
    (a : d.relocs[k]? = some r) (b : d.relocs[j]? = some u) (ne : k ≠ j) :
    ∀ base : Nat, base + r.offset + 4 ≤ base + u.offset ∨
      base + u.offset + 4 ≤ base + r.offset := by
  rw [← Array.getElem?_toList] at a b
  obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp b
  have apart := List.pairwise_iff_getElem.mp h.separate
  intro base
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := apart k j hk hj lt
    omega
  · have := apart j k hj hk gt
    omega

/-- Follow sh_link from the table containing this occurrence all the way
to the ELF symbol record, including its byte extent. -/
theorem linked (reg : regular file.bytes = true) (sel : Selected file raw f) (h : Safe file raw f s d)
    (entry : d.relocs[k]? = some r) :
    ∃ p t st, (rowOffsets f s)[k]? = some p ∧ t ∈ tablesFor f s ∧
      (∃ i < t.size / 24, p = t.start + i*24) ∧ f.sections[t.link]? = some st ∧
      st.kind = 2 ∧ r.symbol < st.size / 24 ∧
      st.start + 24*r.symbol + 24 ≤ st.start + st.size ∧ st.start + st.size ≤ file.bytes.size := by
  have valid := h.valid k r entry
  obtain ⟨p,hp,_⟩ := valid.origin
  obtain ⟨_,t,ht,_,hi⟩ := DriverDomainRela.offsets reg sel.retained.decoded.tables
    (s := s) (List.mem_iff_getElem?.mpr ⟨k,hp⟩)
  have tabs := sel.retained.decoded.tables
  have bound := valid.index
  rcases tabs.symbols with ⟨empty,_⟩ | ⟨st,_,one,_,index,count,_⟩
  · simp [empty] at bound
  have mem : st ∈ f.sections.filter (·.kind == 2) := by rw [one]; simp
  obtain ⟨mt,kind⟩ := Array.mem_filter.mp mem
  have kind := eq_of_beq kind
  obtain ⟨j,slot⟩ := Array.mem_iff_getElem?.mp mt
  have idx : st.index = j := by
    rw [tabs.sections,Array.getElem?_map,Array.getElem?_range] at slot
    split at slot
    · cases slot; rfl
    · contradiction
  rw [count] at bound
  refine ⟨p,t,st,hp,ht,hi,?_,kind,bound,by omega,?_⟩
  · rw [h.linked t ht,index,idx]; exact slot
  · rcases tabs.extents st mt with ⟨_,bad⟩ | ⟨_,_,fits⟩
    · omega
    · exact fits.resolve_left (by omega)

open DriverFieldRange DriverSignedDisp

/-- Resolution and placement remain separate. Test the original signed
word against the placed gap. This characterizes lossless reference field
encoding and target recovery by the LinkRoutes replay, even if reduction
alone could let an out-of-range displacement pass the machine guard. -/
theorem placement {x : Image} {i : Nat} {site : Site}
    (safe : Safe file raw f s x.plan.atoms[i]!.data)
    (entry : x.plan.atoms[i]!.data.relocs[k]? = some r)
    (arch : x.machine = .x86)
    (direct : x.resolverAt[key x i r]? = none)
    (fixed : x.plan.dynamic (key x i r) = false)
    (binding : ∃ obj sec, x.plan.place (key x i r) = .inside obj sec site.sym ∧
      x.layout.located[(obj,sec)]? = some site.dst)
    (source : x.layout.atoms[i]? = some site.src)
    (offset : x.layout.offsets[i]? = some site.fileBase)
    (address : site.target < 2^64) :
    ∃ p, (rowOffsets f s)[k]? = some p ∧
      let gap := ((site.src + number file.bytes p 8 : Nat) : Int) - site.target
      let fits := gap - 2147483648 ≤ addend file.bytes p ∧ addend file.bytes p ≤ gap + 2147483647
      let field := x.fieldOf i r DriverSignedDisp.pc
      (fits ↔ field.value = site.delta r ∧ field.rule.holds field.value = true) ∧
      ∀ b : ByteArray, site.fileBase + x.plan.atoms[i]!.data.size ≤ b.size →
        (fits ↔ (site.place r : Int) + DriverPatchRead.signed (replay x i r b) (site.pos r)
          - r.addend = site.target) := by
  have v := safe.valid k r entry
  have h : DriverFieldRange.Direct x i r site :=
    ⟨arch,v.pc,v.ordinary,direct,fixed,binding,source,offset,v.room,address⟩
  obtain ⟨p,hp,_,off,_,a⟩ := v.origin
  refine ⟨p,hp,?_⟩
  rw [← off,← a]
  refine ⟨lossless h,fun b full => ⟨fun fit => ?_,necessary site r _⟩⟩
  rw [(replay_read h fit b full).2,Site.delta]
  omega

/-- Replay PC32 payloads for other occurrences of this contribution.
The schedule can repeat or reorder them. An absent slot contributes no
stores. Values are arbitrary because only the footprints matter here. -/
def laterStores (d : SystemLink.Contribution) (base : Nat) (b : ByteArray)
    (schedule : List (Nat × Int)) : LinkRoutes.Stores :=
  schedule.flatMap fun (j,v) => (d.relocs[j]?).toList.flatMap fun u =>
    let p := base + u.offset
    DriverWriters.emit p (DriverCopyGaps.payload b p v).data.toList

/-- Exact reach for a field in the store model after any such schedule.
Only the index of the protected row is excluded. In particular, no
hypothesis about byte separation or the result of reading back is needed. -/
theorem survives (h : Safe file raw f s d) (entry : d.relocs[k]? = some r)
    (site : Site) (b : ByteArray) (full : site.fileBase + d.size ≤ b.size)
    (schedule : List (Nat × Int)) (other : ∀ j v, (j,v) ∈ schedule → k ≠ j) :
    let p := site.pos r
    let bytes := DriverCopyGaps.payload b p (site.delta r)
    let ws := DriverWriters.emit p bytes.data.toList ++ laterStores d site.fileBase b schedule
    site.Fits r ↔ (site.place r : Int) + DriverPatchRead.signed (LinkRoutes.write b ws) p
      - r.addend = site.target := by
  intro p bytes ws
  refine ⟨fun fit => ?_,necessary site r _⟩
  have room : p + 4 ≤ b.size := by
    have := (h.valid k r entry).room
    unfold p Site.pos
    omega
  have away : ∀ x ∈ laterStores d site.fileBase b schedule, x.1 < p ∨ p+4 ≤ x.1 := by
    intro x hx
    obtain ⟨⟨j,v⟩,mem,stores⟩ := List.mem_flatMap.mp hx
    obtain ⟨u,slot,w⟩ := List.mem_flatMap.mp stores
    have apart := disjoint h entry (Option.mem_toList.mp slot) (other j v mem) site.fileBase
    have bounds := DriverWriters.emit_range w
    rw [Array.length_toList,← ByteArray.size,DriverCopyGaps.width] at bounds
    unfold p Site.pos
    omega
  have read : DriverPatchRead.signed (LinkRoutes.write b ws) p = site.delta r :=
    DriverPatchRead.publish b p _ _ room ((DriverFieldRange.range site r).mp fit) away
  rw [read,Site.delta]
  omega

#print axioms survives
#print axioms signed
#print axioms rows_iff
#print axioms selected
#print axioms disjoint
#print axioms linked
#print axioms placement
end LinkReference.Equivalence.DriverDecodedRange
