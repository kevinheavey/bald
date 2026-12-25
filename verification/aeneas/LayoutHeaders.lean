import HeaderKinds
import ImagePlaces

/-! The program headers of Bald's layout in the words of the claim about it (`SystemLink.Stages.LayoutImage`), for every kind of output. Each condition that is
mostly about headers follows here from the exact rows (`HeaderKinds.kinds`). -/
open Aeneas Aeneas.Std Result
namespace LayoutHeaders
open bald_output_program_headers HeaderRows HeaderKinds
open SystemLink.Stages (LayoutImage Setting)

def shown (r : Phdr) : SystemLink.Stages.Header :=
  (⟨r.p_type.val,r.p_offset.val,r.p_vaddr.val,r.p_filesz.val,r.p_memsz.val⟩,r.p_flags.val,r.p_align.val)

/-- The image shows these rows. -/
def Shows (i : LayoutImage) (rows : List Phdr) : Prop := i.headers = rows.map shown

variable {l : ElfHeaderLayout} {rows : List Phdr} {i : LayoutImage}

theorem of_kind (s : Shows i rows) (k : Nat) : i.headers.filter (·.1.kind == k) = (of k rows).map shown := by
  unfold Shows at s
  rw [s,List.filter_map]; rfl

theorem count {k n : Nat} {P : Phdr → Prop} (s : Shows i rows) (o : Only rows k n P) : (i.headers.filter (·.1.kind == k)).length = n := by
  rw [of_kind s,List.length_map]; exact o.count

theorem one_le {α : Type} (o : Option α) : one o ≤ 1 := by cases o <;> simp [one]

/-- No header is there twice that a program looks for by its kind. -/
theorem single (s : Shows i rows) (k : Kinds l rows) : i.single = true := by
  unfold LayoutImage.single
  have thread : (i.headers.filter (·.1.kind == 7)).length ≤ 1 := by
    rw [of_kind s,k.thread]; cases l.tls <;> simp
  have table : (i.headers.filter (·.1.kind == 6)).length ≤ 1 := by rw [count s k.table]; split <;> omega
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by rw [count s k.dynamic]; exact one_le _,by rw [count s k.interpreter]; exact one_le _,table,thread,by rw [count s k.stack]; exact one_le _,
    by rw [count s k.relro]; exact one_le _,by rw [count s k.property]; exact one_le _⟩

/-- PT_GNU_STACK says what the inputs and the command ask for. -/
theorem stacked {q : Setting} (s : Shows i rows) (k : Kinds l rows) (asks : ∀ code, q.stack = some code → l.gnu_stack.isSome ∧ l.stack_exec = code) :
    i.stacked q = true := by
  unfold LayoutImage.stacked
  cases e : q.stack with
  | none => rfl
  | some code =>
    obtain ⟨there,same⟩ := asks code e
    have size := k.stack.count
    simp only [Option.all_some,Bool.and_eq_true]
    refine ⟨?_,?_⟩
    · obtain ⟨r,is⟩ := List.length_eq_one_iff.mp (size.trans (by simp [one,there]))
      refine List.any_eq_true.mpr ⟨shown r,?_,?_⟩
      · have : shown r ∈ i.headers.filter (·.1.kind == 0x6474e551) := by rw [of_kind s,is]; simp
        exact (List.mem_filter.mp this).1
      · have : r ∈ of 0x6474e551 rows := by rw [is]; simp
        exact (List.mem_filter.mp this).2
    · refine List.all_eq_true.mpr fun h mem => ?_
      by_cases kind : h.1.kind = 0x6474e551
      swap
      · simp [kind]
      have : h ∈ i.headers.filter (·.1.kind == 0x6474e551) := List.mem_filter.mpr ⟨mem,by simp [kind]⟩
      rw [of_kind s] at this
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp this
      have flags := (k.stack.each r mr).2.1
      rw [same] at flags
      simp only [shown,flags]
      cases code <;> simp

/-- The place of a section in the image. -/
def place (x : Section) : SystemLink.Stages.Place := ⟨x.addr.val,x.offset.val,x.size.val⟩

/-- The section that a header of this kind leads to. -/
def leader (l : ElfHeaderLayout) (kind : Nat) : Option Std.U32 :=
  if kind = 2 then dynamic l else if kind = 3 then interpreter l else if kind = 0x6474e553 then l.gnu_property_sec else l.eh_hdr_sec

/-- `lead` names the rooms that need a header of their own, and Bald knows the same sections. -/
structure Leads (l : ElfHeaderLayout) (i : LayoutImage) (lead : List (Nat × Nat)) : Prop where
  same : ∀ kind ∈ LayoutImage.leading, (lead.filter (·.1 == kind)).map (·.2) = (leader l kind).toList.map (·.val)
  seated : ∀ kind ∈ LayoutImage.leading, ∀ id, leader l kind = some id → ∀ x, l.outsecs.val[id.val]? = some x → i.places[id.val]? = some (place x)
  /-- The processor features lie in a run of notes that are aligned like them. -/
  noted : ∀ id, l.gnu_property_sec = some id → ∀ x, l.outsecs.val[id.val]? = some x →
    ∃ n ∈ l.note_segments.val, n.address.val ≤ x.addr.val ∧ x.addr.val + x.size.val ≤ n.address.val + n.size.val ∧ n.align.val = 8

/-- Each table that somebody finds by its header has one with its place. -/
theorem special (s : Shows i rows) (k : Kinds l rows) {lead : List (Nat × Nat)} (h : Leads l i lead) : i.special lead = true := by
  unfold LayoutImage.special
  refine List.all_eq_true.mpr fun kind mem => ?_
  have rooms : (lead.filter (·.1 == kind)).filterMap (fun (_,k) => i.places[k]?) = (leader l kind).toList.filterMap fun id => i.places[id.val]? := by
    have := congrArg (List.filterMap fun k => i.places[k]?) (h.same kind mem)
    simpa [List.filterMap_map] using this
  rw [of_kind s,rooms]
  -- The row of this kind, if its section is there.
  have row : (leader l kind = none ∧ of kind rows = []) ∨ ∃ id x r, leader l kind = some id ∧ l.outsecs.val[id.val]? = some x ∧ of kind rows = [r] ∧
      r.p_offset = x.offset ∧ r.p_vaddr = x.addr ∧ r.p_filesz = x.size ∧ r.p_memsz = x.size ∧ (kind = 0x6474e553 → r.p_align.val = 8) := by
    have pick {o : Option Std.U32} {P : Phdr → Prop} (found_ : Only rows kind (one o) P)
        (tell : ∀ r, P r → ∃ id x, o = some id ∧ l.outsecs.val[id.val]? = some x ∧ r.p_offset = x.offset ∧ r.p_vaddr = x.addr ∧ r.p_filesz = x.size ∧
          r.p_memsz = x.size ∧ (kind = 0x6474e553 → r.p_align.val = 8)) :
        (o = none ∧ of kind rows = []) ∨ ∃ id x r, o = some id ∧ l.outsecs.val[id.val]? = some x ∧ of kind rows = [r] ∧
          r.p_offset = x.offset ∧ r.p_vaddr = x.addr ∧ r.p_filesz = x.size ∧ r.p_memsz = x.size ∧ (kind = 0x6474e553 → r.p_align.val = 8) := by
      cases e : o with
      | none => exact .inl ⟨rfl,List.eq_nil_of_length_eq_zero (by rw [found_.count,e]; rfl)⟩
      | some id =>
        obtain ⟨r,is⟩ := List.length_eq_one_iff.mp (found_.count.trans (by rw [e]; rfl))
        obtain ⟨id',x,o',at_,rest⟩ := tell r (found_.each r (by rw [is]; simp))
        rw [e] at o'
        exact .inr ⟨id',x,r,o',at_,is,rest⟩
    simp only [LayoutImage.leading,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact pick k.dynamic (by rintro r ⟨id,o,fl,⟨x,at_,-,-,a,b,c,d,-⟩,-⟩; exact ⟨id,x,o,at_,a,b,c,d,fun h => absurd h (by decide)⟩)
    · exact pick k.interpreter (by rintro r ⟨id,o,x,at_,-,-,a,b,c,d,-⟩; exact ⟨id,x,o,at_,a,b,c,d,fun h => absurd h (by decide)⟩)
    · exact pick k.property (by rintro r ⟨id,o,x,at_,-,-,a,b,c,d,e⟩; exact ⟨id,x,o,at_,a,b,c,d,fun _ => e⟩)
    · exact pick k.index (by rintro r ⟨id,x,o,at_,-,a,b,c,d,-⟩; exact ⟨id,x,o,at_,a,b,c,d,fun h => absurd h (by decide)⟩)
  rcases row with ⟨o,none_⟩|⟨id,x,r,o,at_,is,a,b,c,d,e⟩
  · rw [o,none_]; rfl
  · rw [o,is]
    simp only [List.map_cons,List.map_nil,Option.toList_some,List.filterMap_cons,List.filterMap_nil,h.seated kind mem id o x at_,shown,place,a,b,c,d,beq_self_eq_true,
      Bool.and_true,Bool.true_and,Bool.or_eq_true,bne_iff_ne,Bool.and_eq_true,beq_iff_eq]
    by_cases p : kind = 0x6474e553
    swap
    · exact .inl p
    refine .inr ⟨e p,?_⟩
    subst p
    obtain ⟨n,mn,na,ns,al⟩ := h.noted id (by simpa [leader] using o) x at_
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mn
    have len := k.notes.length_eq
    have good := (List.forall₂_iff_get.mp k.notes).2 j lt (by omega)
    simp only [List.get_eq_getElem] at good
    obtain ⟨g0,-,-,g1,g2,-,g3⟩ := good
    have mr := List.getElem_mem (l := of 4 rows) (n := j) (by omega)
    refine List.any_eq_true.mpr ⟨shown (of 4 rows)[j],by
      have : shown (of 4 rows)[j] ∈ i.headers.filter (·.1.kind == 4) := by rw [of_kind s]; exact List.mem_map_of_mem mr
      exact (List.mem_filter.mp this).1,?_⟩
    simp only [shown,g0,g1,g2,g3,al,a,b,c,beq_self_eq_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨na,ns⟩

/-- PT_TLS, and the pointer that a program computes from it. -/
theorem thread (s : Shows i rows) (k : Kinds l rows) : i.headers.filter (·.1.kind == 7) = l.tls.toList.map fun t => shown (threadRow t) := by
  rw [of_kind s,k.thread,List.map_map]; rfl

/-- The LOADs of the image are those of the layout. -/
theorem loads (s : Shows i rows) (k : Kinds l rows) : ∃ rs, i.loads = rs.map shown ∧ List.Forall₂ (LoadRow l) l.segments.val rs :=
  ⟨_,of_kind s 1,k.loads⟩

/-- A LOAD has these bytes of the file at their addresses. -/
def Loads (l : ElfHeaderLayout) (address offset size : Nat) : Prop := ∃ s ∈ l.segments.val, s.vaddr.val ≤ address ∧
  address + size ≤ s.vaddr.val + s.filesz.val ∧ s.offset.val + (address - s.vaddr.val) = offset

/-- What the layout says about the parts that only headers lead to. -/
structure Settled (q : Setting) (l : ElfHeaderLayout) : Prop where
  /-- A program finds its headers in memory. -/
  own : q.shared = false → ∃ s ∈ l.segments.val, s.offset.val ≤ 64 ∧ 64 + 56 * l.phnum.val ≤ s.offset.val + s.filesz.val
  /-- A program with a loader has a header for the headers. -/
  told : q.shared = false → interpreter l ≠ none → l.phdr = true
  notes : ∀ n ∈ l.note_segments.val, n.size.val ≠ 0 → Loads l n.address.val n.offset.val n.size.val
  /-- RELRO protects memory of a writable LOAD, up to its last page. If it starts at bytes in the file, it says where they are. -/
  relro : ∀ r, l.relro = some r → Alone l r ∧ (∃ s ∈ l.segments.val, s.flags.val &&& 2 ≠ 0 ∧ s.vaddr.val ≤ r.addr.val ∧
      r.addr.val < s.vaddr.val + s.memsz.val ∧ r.addr.val + r.size.val ≤ (s.vaddr.val + s.memsz.val + 4095) / 4096 * 4096) ∧
    ∀ s ∈ l.segments.val, s.vaddr.val ≤ r.addr.val → r.addr.val < s.vaddr.val + s.filesz.val → r.offset.val + s.vaddr.val = s.offset.val + r.addr.val

/-- A LOAD with bytes in the file has a header with its place. -/
theorem load_header (s : Shows i rows) (k : Kinds l rows) {g : Segment} (mem : g ∈ l.segments.val) : ∃ x ∈ i.loads,
    x.1.vaddr = g.vaddr.val ∧ x.1.filesz = g.filesz.val ∧ x.1.memsz = g.memsz.val ∧ x.2.1 = g.flags.val ∧ (g.filesz.val ≠ 0 → x.1.offset = g.offset.val) := by
  obtain ⟨rs,is,all⟩ := loads s k
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have len := all.length_eq
  have row := (List.forall₂_iff_get.mp all).2 j lt (by omega)
  simp only [List.get_eq_getElem] at row
  refine ⟨shown rs[j],by rw [is]; exact List.mem_map_of_mem (List.getElem_mem _),congrArg UScalar.val row.vaddr,congrArg UScalar.val row.filesz,congrArg UScalar.val row.memsz,congrArg UScalar.val row.flags,fun z => ?_⟩
  have := row.offset
  rw [ite_eq_left z] at this
  exact this

theorem loaded (s : Shows i rows) (k : Kinds l rows) {address offset size : Nat} (some_ : size ≠ 0) (h : Loads l address offset size) :
    (i.loads.any fun (g,_) => LayoutImage.stored g address size offset) = true := by
  obtain ⟨g,mem,a,b,c⟩ := h
  obtain ⟨⟨x,f,n⟩,mx,e₁,e₂,-,-,e₃⟩ := load_header s k mem
  have := e₃ (by omega)
  simp only at e₁ e₂ this
  refine List.any_eq_true.mpr ⟨_,mx,?_⟩
  simp only [LayoutImage.stored,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  omega

/-- **What the kernel and the startup code read.** -/
theorem described {q : Setting} (s : Shows i rows) (k : Kinds l rows) (size : rows.length = l.phnum.val) (h : Settled q l) : i.described q = true := by
  have len : i.headers.length = l.phnum.val := by unfold Shows at s; rw [s,List.length_map,size]
  have some_ {r : Phdr} (kind : Nat) (mem : r ∈ rows) (is : r.p_type.val = kind) : r ∈ of kind rows := List.mem_filter.mpr ⟨mem,by simp [is]⟩
  unfold LayoutImage.described LayoutImage.table
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · cases sh : q.shared with
    | true => rfl
    | false =>
      obtain ⟨g,mem,a,b⟩ := h.own sh
      obtain ⟨⟨x,f,n⟩,mx,-,e₂,-,-,e₃⟩ := load_header s k mem
      have pos := List.length_pos_of_mem (List.mem_filter.mp mx).1
      have := e₃ (by omega)
      simp only at e₂ this
      refine List.any_eq_true.mpr ⟨_,mx,?_⟩
      unfold Shows at s
      simp only [show i.headers.length = l.phnum.val from len,Bool.and_eq_true,decide_eq_true_eq]
      omega
  · simp only [Bool.or_eq_true]
    by_cases i3 : interpreter l = none
    · refine .inl (.inr (List.all_eq_true.mpr fun z mz => ?_))
      have none_ : i.headers.filter (·.1.kind == 3) = [] := by
        rw [of_kind s,List.map_eq_nil_iff,← List.length_eq_zero_iff,k.interpreter.count,i3]; rfl
      have := List.filter_eq_nil_iff.mp none_ z mz
      simpa using this
    cases sh : q.shared with
    | true => exact .inl (.inl rfl)
    | false =>
      have one_ : (i.headers.filter (·.1.kind == 6)).length = 1 := by
        rw [of_kind s,List.length_map,k.table.count,h.told sh i3]; rfl
      obtain ⟨z,mz⟩ := List.exists_mem_of_length_pos (by omega : 0 < (i.headers.filter (·.1.kind == 6)).length)
      exact .inr (List.any_eq_true.mpr ⟨z,(List.mem_filter.mp mz).1,(List.mem_filter.mp mz).2⟩)
  · refine List.all_eq_true.mpr fun z mz => ?_
    have s' := s
    unfold Shows at s'
    rw [s'] at mz
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mz
    have sized {id : Std.U32} {kind : Nat} {flags : Nat} {al : Section → Nat} (h : HeaderRows.Shows l id kind flags al r) : r.p_filesz.val = r.p_memsz.val := by
      obtain ⟨x,-,-,-,-,-,a,b,-⟩ := h
      rw [a,b]
    have ok_ : r.p_type.val ∈ [2,3,4,6,0x6474e550,0x6474e553] → r.p_filesz.val = r.p_memsz.val := by
      intro m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with t | t | t | t | t | t
      · obtain ⟨_,-,_,h,-⟩ := k.dynamic.each r (some_ _ mr t); exact sized h
      · obtain ⟨_,-,h⟩ := k.interpreter.each r (some_ _ mr t); exact sized h
      · obtain ⟨j,lt,e⟩ := List.mem_iff_getElem.mp (some_ _ mr t)
        have n := k.notes.length_eq
        have good := (List.forall₂_iff_get.mp k.notes).2 j (by omega) lt
        simp only [List.get_eq_getElem,e] at good
        obtain ⟨-,-,-,-,a,b,-⟩ := good
        rw [a,b]
      · obtain ⟨-,-,-,a,b,-⟩ := k.table.each r (some_ _ mr t); rw [a,b]
      · obtain ⟨_,_,-,-,-,-,-,a,b,-⟩ := k.index.each r (some_ _ mr t); rw [a,b]
      · obtain ⟨_,-,h⟩ := k.property.each r (some_ _ mr t); exact sized h
    by_cases m : r.p_type.val ∈ [2,3,4,6,0x6474e550,0x6474e553]
    · have := ok_ m; simp [shown,this]
    · simp only [shown,List.contains_eq_mem,m,decide_false,Bool.not_false,Bool.true_or]
  · refine List.all_eq_true.mpr fun z mz => ?_
    unfold Shows at s
    rw [s] at mz
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mz
    simp only [shown,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨⟨?_,?_⟩,?_⟩
    · by_cases t : r.p_type.val = 6
      swap
      · exact .inl (by simp [t])
      obtain ⟨-,-,off,fs,-,g,mem,a,b,v⟩ := k.table.each r (some_ 6 mr t)
      refine .inr ?_
      have there := loaded (address := r.p_vaddr.val) (offset := 64) (size := 56 * l.phnum.val) s k (by
        have := List.length_pos_of_mem mr; omega) ⟨g,mem,by omega,by omega,by omega⟩
      simp only [len,off,fs,beq_self_eq_true,true_and]
      exact there
    · by_cases t : r.p_type.val = 0x6474e552
      swap
      · exact .inl (by simp [t])
      have mem := some_ _ mr t
      have there := k.relro.count
      cases e : l.relro with
      | none =>
        rw [e] at there
        have := List.length_pos_of_mem mem
        simp [one] at there
        rw [there] at mem; cases mem
      | some p =>
        obtain ⟨alone,⟨g,mg,w,lo,-,hi⟩,-⟩ := h.relro p e
        obtain ⟨-,-,v,ms,-⟩ := (k.relro.each r mem).2 p e alone
        obtain ⟨⟨x,f,n⟩,mx,e₁,-,e₂,e₃,-⟩ := load_header s k mg
        simp only at e₁ e₂ e₃
        refine .inr (List.any_eq_true.mpr ⟨_,mx,?_⟩)
        simp only [e₃,e₁,e₂,v,ms,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
        exact ⟨⟨w,lo⟩,hi⟩
    · by_cases z : r.p_filesz.val = 0
      · exact .inl (.inr (by simp [z]))
      by_cases t : r.p_type.val = 4
      · have mem := some_ _ mr t
        obtain ⟨j,lt,e⟩ := List.mem_iff_getElem.mp mem
        have n := k.notes.length_eq
        have good := (List.forall₂_iff_get.mp k.notes).2 j (by omega) lt
        simp only [List.get_eq_getElem,e] at good
        obtain ⟨-,-,g1,g2,g3,-,-⟩ := good
        refine .inr ?_
        rw [g1,g2,g3]
        exact loaded s k (by rw [← g3]; exact z) (h.notes _ (List.getElem_mem _) (by rw [← g3]; exact z))
      by_cases t' : r.p_type.val = 0x6474e552
      · have mem := some_ _ mr t'
        have there := k.relro.count
        cases e : l.relro with
        | none =>
          rw [e] at there
          simp [one] at there
          rw [there] at mem; cases mem
        | some p =>
          obtain ⟨alone,⟨g,mg,-,lo,hi,-⟩,file⟩ := h.relro p e
          obtain ⟨-,-,v,-,-,off,held⟩ := (k.relro.each r mem).2 p e alone
          obtain ⟨g',mg',lo',hi',size'⟩ := held ⟨g,mg,lo,hi⟩
          have at_ := file g' mg' lo' (by omega)
          refine .inr ?_
          rw [off z,v]
          exact loaded s k z ⟨g',mg',lo',by omega,by omega⟩
      · exact .inl (.inl (by simp [t,t']))

#print axioms described
#print axioms single
#print axioms stacked
#print axioms special
end LayoutHeaders
