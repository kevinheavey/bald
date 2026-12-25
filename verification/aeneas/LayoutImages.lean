import LayoutHeaders
import LayoutRows
import LayoutThread

/-! The program headers and the places of a layout together: the image that Bald writes satisfies the claim about the layout (`SystemLink.Stages.LayoutImage.parts`).
`OrdinaryStage.placed` gives the hypotheses about places for an ordinary link, and `HeaderKinds.kinds` the rows. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace LayoutImages
open LoadStage (Out.Section)
open LayoutStage LayoutPlaces LayoutHeaders HeaderKinds HeaderStage
open HeaderRows (LoadRow Shares hollow step)
open SystemLink.Stages (LayoutImage Setting LayoutRoom)

variable {l : bald_output_program_headers.ElfHeaderLayout} {a : BaldStage.Addresses} {rows : List HeaderRows.Phdr} {i : LayoutImage}
  {before : List Out.Section} {uses : Nat → Use}

/-- The writer of the headers gets the layout `a`, and `i` is the image that they describe. -/
structure Written (l : bald_output_program_headers.ElfHeaderLayout) (a : BaldStage.Addresses) (rows : List HeaderRows.Phdr) (i : LayoutImage) : Prop where
  usual : HeaderRows.Usual l
  kinds : Kinds l rows
  shows_ : Shows i rows
  segments : a.segments = l.segments.val.map segment
  page : a.page = l.load_align.val
  /-- Smaller pages would let segments share one. -/
  whole : 4096 ∣ a.page
  block : a.block = l.tls.map HeaderStage.threadHeader
  outputs : a.outputs = l.outsecs.val.map LayoutRows.out
  places : i.places = (a.outputs.map LayoutPlaces.place).toArray
  finish : i.finish = a.finish

theorem Written.pos (W : Written l a rows i) : 0 < a.page := by
  obtain ⟨k,-,e⟩ := W.usual.align
  rw [W.page,e]; exact Nat.two_pow_pos k

/-- No LOAD starts on a page that has bytes of another one. -/
theorem lone (W : Written l a rows i) (A : Alone a) (S : Sited before a) {s t : HeaderRows.Segment} (ms : s ∈ l.segments.val) (mt : t ∈ l.segments.val) :
    ¬Shares s l.load_align.val t := by
  rintro ⟨some_,below,over⟩
  have list : a.loads = l.segments.val.map fun s => a.program (segment s) := by
    unfold BaldStage.Addresses.loads; rw [W.segments,List.map_map]; rfl
  obtain ⟨x,hx,rfl⟩ := List.mem_iff_getElem.mp ms
  obtain ⟨y,hy,rfl⟩ := List.mem_iff_getElem.mp mt
  have pages := A.pages
  rw [list,List.pairwise_map] at pages
  have pages := List.pairwise_iff_getElem.mp pages
  have pos := W.pos
  rcases Nat.lt_trichotomy x y with o|rfl|o
  · have far : Mir.up (l.segments.val[x].vaddr.val + l.segments.val[x].memsz.val) a.page ≤ l.segments.val[y].vaddr.val := pages x y hx hy o
    have := (Place.aligned (l.segments.val[x].vaddr.val + l.segments.val[x].memsz.val) a.page pos).1
    omega
  · omega
  · have far : Mir.up (l.segments.val[y].vaddr.val + l.segments.val[y].memsz.val) a.page ≤ l.segments.val[x].vaddr.val := pages y x hy hx o
    obtain ⟨up_,on,-⟩ := Place.aligned (l.segments.val[y].vaddr.val + l.segments.val[y].memsz.val) a.page pos
    have room : l.segments.val[y].filesz.val ≤ l.segments.val[y].memsz.val := (S.segments _ (by rw [list]; exact List.mem_map_of_mem mt)).room
    rw [← W.page] at over
    have := Nat.div_le_div_right (c := a.page) far
    have := Nat.mul_le_mul_right a.page this
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero on)] at this
    omega

/-- A row of a LOAD has its place in the file and its address at the same distance from a multiple of the alignment. -/
theorem fitted (W : Written l a rows i) (A : Alone a) (S : Sited before a) {s : HeaderRows.Segment} (ms : s ∈ l.segments.val) {r : HeaderRows.Phdr}
    (row : LoadRow l s r) : 4096 ∣ r.p_align.val ∧ r.p_vaddr.val % r.p_align.val = r.p_offset.val % r.p_align.val := by
  have pos := W.pos
  have big : l.load_align.val ≠ 1 := by
    have := W.whole; rw [W.page] at this; intro e; rw [e] at this; exact absurd (Nat.le_of_dvd (by decide) this) (by decide)
  obtain ⟨k,-,two⟩ := HeaderRows.step_power W.usual s ms
  obtain ⟨p,-,page⟩ := W.usual.align
  have least : l.load_align.val ∣ step l s := by
    rw [two,page]
    refine Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_)
    rw [← two,← page]
    unfold HeaderRows.step
    rw [ite_eq_right big]
    split
    · exact Nat.le_refl _
    · exact Nat.le_max_left ..
  rw [row.align,row.vaddr,row.offset]
  refine ⟨(W.page ▸ W.whole).trans least,?_⟩
  split
  · rename_i some_
    have sound := (S.segments (a.program (segment s)) (by unfold BaldStage.Addresses.loads; rw [W.segments]; exact List.mem_map_of_mem (List.mem_map_of_mem ms))).align
    have step_ : a.step (segment s) = step l s := by
      unfold BaldStage.Addresses.step HeaderRows.step
      rw [W.page,ite_eq_right big,ite_eq_right big,ite_eq_right (by rintro ⟨z,-⟩; exact some_ z),ite_eq_right (by rintro ⟨-,-,z,-⟩; exact some_ z)]
      rfl
    have start_ : a.start (segment s) = s.offset.val := by unfold BaldStage.Addresses.start; exact ite_eq_left some_
    have some' : 0 < step l s := by rw [two]; exact Nat.two_pow_pos k
    change a.start (segment s) % max 1 (a.step (segment s)) = s.vaddr.val % max 1 (a.step (segment s)) at sound
    rw [step_,start_,Nat.max_eq_right some'] at sound
    exact sound.symm
  · unfold hollow
    rw [show (l.segments.val.filter fun t => decide (Shares s l.load_align.val t)) = [] from
      List.filter_eq_nil_iff.mpr fun t mt => by simpa using lone W A S ms mt]
    simp

theorem drawn (W : Written l a rows i) (A : Alone a) (S : Sited before a) : Drawn a i := by
  refine ⟨W.places,?_,W.finish⟩
  obtain ⟨rs,is,all⟩ := loads W.shows_ W.kinds
  unfold BaldStage.Addresses.loads
  rw [W.segments,is,List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.mpr ⟨all.length_eq,fun j x y => ?_⟩
  have row := (List.forall₂_iff_get.mp all).2 j x y
  have ms : l.segments.val.get ⟨j,x⟩ ∈ l.segments.val := List.get_mem ..
  generalize l.segments.val.get ⟨j,x⟩ = s at row ms ⊢
  generalize rs.get ⟨j,y⟩ = r at row ⊢
  obtain ⟨by_,same⟩ := fitted W A S ms row
  have start_ (some_ : s.filesz.val ≠ 0) : a.start (segment s) = s.offset.val := by unfold BaldStage.Addresses.start; exact ite_eq_left some_
  refine ⟨congrArg UScalar.val row.vaddr,congrArg UScalar.val row.filesz,congrArg UScalar.val row.memsz,congrArg UScalar.val row.flags,fun some_ => ?_,?_⟩
  · show r.p_offset.val = a.start (segment s)
    rw [start_ some_,row.offset]; exact ite_eq_left some_
  · show r.p_offset.val % 4096 = r.p_vaddr.val % 4096
    rw [← Nat.mod_mod_of_dvd _ by_,← same,Nat.mod_mod_of_dvd _ by_]

theorem steps (W : Written l a rows i) (A : Alone a) (S : Sited before a) :
    ∀ x ∈ i.loads, x.2.2 % 4096 = 0 ∧ (∃ n < 64, x.2.2 = 2^n) ∧ x.1.vaddr % x.2.2 = x.1.offset % x.2.2 := by
  obtain ⟨rs,is,all⟩ := loads W.shows_ W.kinds
  intro x mem
  rw [is] at mem
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mr
  have len := all.length_eq
  have row := (List.forall₂_iff_get.mp all).2 j (by omega) lt
  simp only [List.get_eq_getElem] at row
  have ms := List.getElem_mem (l := l.segments.val) (n := j) (by omega)
  obtain ⟨by_,same⟩ := fitted W A S ms row
  obtain ⟨k,small,two⟩ := HeaderRows.step_power W.usual _ ms
  exact ⟨Nat.mod_eq_zero_of_dvd by_,⟨k,by omega,row.align.trans two⟩,same⟩

/-- If the loader chooses the address, a LOAD has the alignment of each section in it. -/
theorem wide (W : Written l a rows i) (A : Alone a) (S : Sited before a) (free : l.pie = true ∨ l.lld = true)
    (zero : ∀ g ∈ a.segments, UScalar.val (ty := .U64) g.offset = 0 → g.vaddr.val = 0) :
    ∀ (k : Nat) o o', before[k]? = some o → a.outputs[k]? = some o' → Takes o' → 0 < o'.size.val → ∀ x ∈ i.loads,
      x.1.vaddr ≤ o'.addr.val → o'.addr.val + o'.size.val ≤ x.1.vaddr + x.1.memsz → max 1 o.align.val ≤ 4096 ∨ x.2.2 % max 1 o.align.val = 0 := by
  intro k o o' f f' takes some_ x mx lo hi
  right
  obtain ⟨rs,is,all⟩ := loads W.shows_ W.kinds
  rw [is] at mx
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mx
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mr
  have len := all.length_eq
  have row := (List.forall₂_iff_get.mp all).2 j (by omega) lt
  simp only [List.get_eq_getElem] at row
  obtain ⟨g,mg,carries,power,most⟩ := A.wide o' (List.mem_of_getElem? f') ⟨takes.1,takes.2,some_⟩
  have least := most.resolve_right fun h => h.2 (zero g mg h.1)
  rw [W.segments] at mg
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mg
  obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp ms
  -- The section lies in one LOAD only.
  have low : l.segments.val[m].vaddr.val ≤ o'.addr.val := carries.start
  have high : o'.addr.val + o'.size.val ≤ l.segments.val[m].vaddr.val + l.segments.val[m].memsz.val := by
    by_cases z : o'.sh_type.val = 8
    · exact (carries.zero z).2.1
    · have : _ ≤ l.segments.val[m].vaddr.val + l.segments.val[m].filesz.val := (carries.stored z).1
      have := (S.segments (a.program (segment l.segments.val[m])) (by unfold BaldStage.Addresses.loads; rw [W.segments]; exact List.mem_map_of_mem (List.mem_map_of_mem ms))).room
      have : l.segments.val[m].filesz.val ≤ l.segments.val[m].memsz.val := this
      omega
  have lo : (rs[j]).p_vaddr.val ≤ o'.addr.val := lo
  have hi : o'.addr.val + o'.size.val ≤ (rs[j]).p_vaddr.val + (rs[j]).p_memsz.val := hi
  rw [row.vaddr] at lo hi
  rw [row.memsz] at hi
  have pages := A.pages
  rw [show a.loads = l.segments.val.map fun s => a.program (segment s) by unfold BaldStage.Addresses.loads; rw [W.segments,List.map_map]; rfl,List.pairwise_map] at pages
  have pages := List.pairwise_iff_getElem.mp pages
  have up_ (n : Nat) := (Place.aligned n a.page W.pos).1
  have same : m = j := by
    rcases Nat.lt_trichotomy m j with o|e|o
    · have : Mir.up (l.segments.val[m].vaddr.val + l.segments.val[m].memsz.val) a.page ≤ l.segments.val[j].vaddr.val := pages m j hm (by omega) o
      have := up_ (l.segments.val[m].vaddr.val + l.segments.val[m].memsz.val)
      omega
    · exact e
    · have : Mir.up (l.segments.val[j].vaddr.val + l.segments.val[j].memsz.val) a.page ≤ l.segments.val[m].vaddr.val := pages j m (by omega) hm o
      have := up_ (l.segments.val[j].vaddr.val + l.segments.val[j].memsz.val)
      omega
  subst same
  have big : l.load_align.val ≠ 1 := by
    have := W.whole; rw [W.page] at this; intro e; rw [e] at this; exact absurd (Nat.le_of_dvd (by decide) this) (by decide)
  have full : step l l.segments.val[m] = max l.load_align.val l.segments.val[m].align.val := by
    unfold HeaderRows.step
    rw [ite_eq_right big,ite_eq_right]
    rintro ⟨b,c,-⟩
    rcases free with e|e
    · rw [e] at c; cases c
    · rw [e] at b; cases b
  obtain ⟨n,-,two⟩ := HeaderRows.step_power W.usual _ ms
  obtain ⟨n',e⟩ := LoadStage.two power
  have more : o'.align.val ≤ l.segments.val[m].align.val := least
  have on : o'.align.val ∣ step l l.segments.val[m] := by
    rw [two,e]
    refine Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_)
    rw [← two,← e,full]
    exact Nat.le_trans more (Nat.le_max_right ..)
  have div := (S.same.2 k o o' f f').2.2.2
  rw [show max 1 o'.align.val = o'.align.val from Nat.max_eq_right (by rw [e]; exact Nat.two_pow_pos _)] at div
  show (rs[m]).p_align.val % _ = 0
  rw [row.align]
  exact Nat.mod_eq_zero_of_dvd (div.trans on)

/-- What is loaded before RELRO does not share its first page. -/
theorem guarded (W : Written l a rows i) (fence : LayoutRows.Protected l a) {r} (there : l.relro = some r) : HeaderRows.Alone l r := by
  intro x mem on _ thread size below
  rw [← W.page]
  refine (fence r there).1 (LayoutRows.out x) (by rw [W.outputs]; exact List.mem_map_of_mem mem) ⟨(LayoutRows.bit 1 rfl).mp on,fun t => thread ⟨(LayoutRows.bit 10 rfl).mpr t.1,?_⟩,?_⟩ below
  · exact UScalar.eq_of_val_eq t.2
  · exact Nat.pos_of_ne_zero fun z => size (UScalar.eq_of_val_eq z)

/-- The range in the header of RELRO. -/
def range (l : bald_output_program_headers.ElfHeaderLayout) : Option (Nat × Nat) := l.relro.map fun r => (r.addr.val,r.addr.val + r.size.val)

theorem relro (W : Written l a rows i) (fence : LayoutRows.Protected l a) :
    (i.headers.find? (·.1.kind == 0x6474e552)).map (fun x => (x.1.vaddr,x.1.vaddr+x.1.memsz)) = range l := by
  rw [← List.head?_filter,of_kind W.shows_]
  have o := W.kinds.relro
  unfold range
  cases e : l.relro with
  | none =>
    have none_ : of 0x6474e552 rows = [] := List.eq_nil_of_length_eq_zero (by rw [o.count,e]; rfl)
    rw [none_]; rfl
  | some r =>
    obtain ⟨x,is⟩ := List.length_eq_one_iff.mp (o.count.trans (by rw [e]; rfl))
    obtain ⟨-,-,v,m,-⟩ := (o.each x (by rw [is]; simp)).2 r e (guarded W fence e)
    rw [is]; simp [shown,v,m]

/-- What the kernel and the startup code find through the headers. -/
theorem settled {q : Setting} (W : Written l a rows i) (fence : LayoutRows.Protected l a)
    (own : q.shared = false → ∃ s ∈ l.segments.val, s.offset.val ≤ 64 ∧ 64 + 56 * l.phnum.val ≤ s.offset.val + s.filesz.val)
    (told : q.shared = false → HeaderKinds.interpreter l ≠ none → l.phdr = true)
    (notes : ∀ n ∈ l.note_segments.val, n.size.val ≠ 0 → Loads l n.address.val n.offset.val n.size.val)
    (lodged : ∀ r, l.relro = some r → ∃ g ∈ a.segments, g.flags.val &&& 2 ≠ 0 ∧ g.vaddr.val ≤ r.addr.val ∧
      r.addr.val < g.vaddr.val + g.memsz.val ∧ r.addr.val + r.size.val ≤ g.vaddr.val + g.memsz.val) : Settled q l := by
  refine ⟨own,told,notes,fun r there => ⟨guarded W fence there,?_,fun s ms low high => ?_⟩⟩
  · obtain ⟨g,mg,f,lo,hi,stop⟩ := lodged r there
    rw [W.segments] at mg
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mg
    refine ⟨s,ms,f,lo,hi,Nat.le_trans stop ?_⟩
    show s.vaddr.val + s.memsz.val ≤ _
    omega
  · have mem : a.program (segment s) ∈ a.loads := by unfold BaldStage.Addresses.loads; rw [W.segments]; exact List.mem_map_of_mem (List.mem_map_of_mem ms)
    have := (fence r there).2.2 _ mem low high
    have start_ : a.start (segment s) = s.offset.val := by
      unfold BaldStage.Addresses.start
      exact ite_eq_left (show s.filesz.val ≠ 0 by omega)
    have this : r.offset.val + s.vaddr.val = a.start (segment s) + r.addr.val := this
    rw [start_] at this
    exact this

/-- What the places of an image owe to the claim. -/
structure Good (q : Setting) (uses : Nat → Use) (before : List Out.Section) (l : bald_output_program_headers.ElfHeaderLayout) (a : BaldStage.Addresses) (i : LayoutImage)
    (lead : List (Nat × Nat)) : Prop where
  sited : Sited before a
  alone : Alone a
  /-- Only `.bss` grows. -/
  sizes : ∀ (k : Nat) o o', before[k]? = some o → a.outputs[k]? = some o' → o.flags.val.testBit 1 → o.sh_type.val ≠ 8 → o'.size = o.size
  heads : 64 + 56 * i.headers.length ≤ a.headers
  suits : Suits uses before
  threads : LayoutPlaces.Threads (a.outputs.map TlsStage.view) a.loads
  leading : LayoutPlaces.Leading (a.outputs.map TlsStage.view)
  discrete : LayoutPlaces.Discrete a.outputs
  own : a.block = TlsLayout.Mir.layout false (a.outputs.map TlsStage.view)
  pointer : q.shared = false → ∀ t ∈ a.block, i.pointer = TlsLayout.Mir.threadPointer t
  fence : LayoutRows.Protected l a
  off : q.relro = false → l.relro = none
  covers : q.relro = true → Covered uses before a.outputs (range l)
  /-- The loader chooses the address of a PIE and of a library, which start at zero. -/
  free : q.moves = true → (l.pie = true ∨ l.lld = true) ∧ ∀ g ∈ a.segments, UScalar.val (ty := .U64) g.offset = 0 → g.vaddr.val = 0
  notes : ∀ (k : Nat) o', a.outputs[k]? = some o' → Takes o' → 0 < o'.size.val → o'.sh_type.val = 7 → ∃ n ∈ l.note_segments.val,
    n.address.val ≤ o'.addr.val ∧ o'.addr.val + o'.size.val ≤ n.address.val + n.size.val
  leads : Leads l i lead
  stack : ∀ code, q.stack = some code → l.gnu_stack.isSome ∧ l.stack_exec = code
  /-- A program finds its headers in memory. -/
  table : q.shared = false → ∃ s ∈ l.segments.val, s.offset.val ≤ 64 ∧ 64 + 56 * l.phnum.val ≤ s.offset.val + s.filesz.val
  /-- A program with a loader has a header for the headers. -/
  told : q.shared = false → HeaderKinds.interpreter l ≠ none → l.phdr = true
  stored : ∀ n ∈ l.note_segments.val, n.size.val ≠ 0 → Loads l n.address.val n.offset.val n.size.val
  lodged : ∀ r, l.relro = some r → ∃ g ∈ a.segments, g.flags.val &&& 2 ≠ 0 ∧ g.vaddr.val ≤ r.addr.val ∧
    r.addr.val < g.vaddr.val + g.memsz.val ∧ r.addr.val + r.size.val ≤ g.vaddr.val + g.memsz.val
  size : rows.length = l.phnum.val

/-- **The image satisfies every condition of the claim about places and headers.** -/
theorem good {q : Setting} {lead : List (Nat × Nat)} (W : Written l a rows i) (G : Good (rows := rows) q uses before l a i lead) :
    ∀ c ∈ i.parts q (rooms uses before) lead, c.2 = true := by
  have S := G.sited
  have D := drawn W G.alone S
  have notes : ∀ (k : Nat) o', a.outputs[k]? = some o' → Takes o' → 0 < o'.size.val → o'.sh_type.val = 7 → ∃ x ∈ i.headers, x.1.kind = 4 ∧
      x.1.vaddr ≤ o'.addr.val ∧ o'.addr.val + o'.size.val ≤ x.1.vaddr + x.1.filesz := fun k o f t s y => by
    obtain ⟨n,mn,lo,hi⟩ := G.notes k o f t s y
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mn
    have len := W.kinds.notes.length_eq
    obtain ⟨g0,-,-,g1,g2,-,-⟩ := (List.forall₂_iff_get.mp W.kinds.notes).2 j lt (by omega)
    simp only [List.get_eq_getElem] at g0 g1 g2
    have mr := List.getElem_mem (l := of 4 rows) (n := j) (by omega)
    refine ⟨shown (of 4 rows)[j],?_,g0,by simp only [shown,g1]; exact lo,by simp only [shown,g1,g2]; exact hi⟩
    have : shown (of 4 rows)[j] ∈ i.headers.filter (·.1.kind == 4) := by rw [of_kind W.shows_]; exact List.mem_map_of_mem mr
    exact (List.mem_filter.mp this).1
  have block : i.headers.filter (·.1.kind == 7) = a.block.toList.map LayoutPlaces.threadHeader := by
    rw [LayoutHeaders.thread W.shows_ W.kinds,W.block]
    cases l.tls <;> rfl
  intro c mem
  simp only [LayoutImage.parts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LayoutPlaces.kept S D G.sizes
  · exact LayoutPlaces.aligned S D G.alone.level
  · exact reachable S D G.suits
  · exact mapped S D
  · exact cleared S D
  · exact separate S D (copies_apart S D G.discrete)
  · exact files S D G.heads
  · exact LayoutPlaces.block S D G.own G.threads G.leading block G.pointer
  · exact noted S D notes
  · exact special W.shows_ W.kinds G.leads
  · exact protected_ S D (range l) (relro W G.fence) (fun no => by rw [range,G.off no]; rfl) G.covers
  · exact described W.shows_ W.kinds G.size (settled W G.fence G.table G.told G.stored G.lodged)
  · exact modest S D
  · exact stacked W.shows_ W.kinds G.stack
  · exact paged S D W.whole W.pos G.alone.pages G.alone.extent
  · exact stepped S D (steps W G.alone S) fun m => wide W G.alone S (G.free m).1 (G.free m).2
  · exact single W.shows_ W.kinds

#print axioms wide
#print axioms good
end LayoutImages
