import ImageStageJoin
import ImageStageProofs

/-! The condition `names of the linker` of the claim (`Case.edges`) follows from the layout: `_etext`, `_edata`, `_end`, `_DYNAMIC` and the others are where
programs and startup code expect them, for every kind of x86-64 output. `Edged` lists what other stages have to supply. -/
namespace SystemLink.Stages
open SystemLink.Meaning LinkReference Relr Std

variable {c : Case} {kept : Section → Bool} {x : LayoutInput} {l : LayoutResult} {more : List (Nat × Nat)}

/-- Data that the program can write and the file stores, other than thread-local and large data. -/
def lasting (d : Contribution) : Bool := d.writes && !d.zero && !d.tls && d.flags &&& 0x10000000 == 0

/-- What other stages know about the names. -/
structure Edged (c : Case) (kept : Section → Bool) (x : LayoutInput) (l : LayoutResult) : Prop where
  once : (l.names.map (·.1)).Nodup
  /-- 83: a room is `.bss` or `.ldata` exactly if the inputs belong there by name. -/
  called : ∀ z ∈ l.pairs c.program kept, z.2.size ≠ 0 → z.2.writes = true → z.2.thread = false → ∀ r, l.rooms[z.2.room]? = some r →
    ∀ n ∈ [".bss",".ldata"], (r.name = n ↔ outputName z.2.name = n)
  /-- No input stores bytes in `.bss`: GNU ld and Bald put `_edata` before that section, so then no layout meets the claim. `.ldata` is for large data. -/
  usual : ∀ i < c.program.atoms.size, lasting (c.data i) = true → outputName (c.data i).name ≠ ".bss" ∧ outputName (c.data i).name ≠ ".ldata"
  /-- Thread-local storage without bytes has no code. -/
  still : ∀ i < c.program.atoms.size, (c.data i).code = true → ((c.data i).zero && (c.data i).tls) = false
  /-- 124 writes these tables, and they are never empty. -/
  full : ∀ e ∈ x.extras, e.table = .dynamic ∨ e.table = .frameIndex → e.size ≠ 0
  /-- 124: DT_PLTGOT leads to the table of the slots. -/
  slots : ∀ v, c.view.tags.lookup 3 = some v → ∃ p, l.seat x [.callWords,.reserved] = some p ∧ p.addr = v
  /-- 124: the file has tags exactly if the layout has a place for them. -/
  tags : c.view.tags.isEmpty = (l.seat x [.dynamic]).isNone
  /-- 89: the first segment has all headers, if a program looks for them. -/
  heads : ∀ n ∈ l.names, n.1 = "__ehdr_start" ∨ n.1 = "__executable_start" → ∀ s ∈ l.image.loads, s.1.offset = 0 → 64+56*l.image.headers.length ≤ s.1.filesz
  /-- 126: startup code that walks the table uses both of its ends. -/
  both : ∀ p ∈ [("__rela_iplt_start","__rela_iplt_end"),("__rela_iplt_end","__rela_iplt_start")], p.1 ∈ l.names.map (·.1) → p.2 ∈ l.names.map (·.1)
  /-- 126: these are the relocations that the program applies itself. -/
  startup : ∀ p, l.seat x [.startupRelocations] = some p → c.places.startup = some (p.addr,p.addr+p.size)
  /-- Without them, there are none, or a loader has applied them. -/
  quiet : l.seat x [.startupRelocations] = none → c.places.startup = none ∨ c.view.entries = []

theorem Laid.named_at (h : Laid c kept x l more) (once : (l.names.map (·.1)).Nodup) {n : String} {a : Nat} :
    c.places.edge[n]? = some a ↔ (n,a) ∈ l.names := by
  rw [h.edge]
  have apart := (List.pairwise_map.mp once).imp fun {a b : String × Nat} (ne : a.1 ≠ b.1) => beq_eq_false_iff_ne.mpr ne
  constructor
  · intro at_
    by_cases yes : (l.names.map (·.1)).contains n = true
    · obtain ⟨⟨m,b⟩,mb,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
      simp only at e; subst e
      rw [HashMap.getElem?_ofList_of_mem (k := m) (by simp) apart mb] at at_
      cases at_; exact mb
    · rw [HashMap.getElem?_ofList_of_contains_eq_false (Bool.eq_false_iff.mpr yes)] at at_; cases at_
  · exact fun mem => HashMap.getElem?_ofList_of_mem (k := n) (by simp) apart mem

/-- The room of a section that is there, and what the room says about it. -/
theorem Laid.room (h : Laid c kept x l more) {i a : Nat} (mem : (i,a) ∈ c.present) (size : (c.data i).size ≠ 0) (one : whole (c.data i) = true) :
    ∃ z ∈ l.pairs c.program kept, ∃ r p, z.1 = i ∧ z.2.toLayoutPart = .of c.program i ∧ l.rooms[z.2.room]? = some r ∧ (r,p) ∈ l.image.all l.rooms ∧ p.size ≠ 0 ∧
      p.addr ≤ a ∧ a+(c.data i).size ≤ p.addr+p.size ∧ ((c.data i).code = true → r.code = true) ∧ (r.zero = true → (c.data i).zero = true) ∧
      (c.data i).tls = r.thread ∧ r.head = 0 ∧ ((c.data i).writes = true → r.change = LayoutRooms.change z.2.toLayoutPart ∧ r.change ≠ .never) := by
  rw [data_source] at size one ⊢
  obtain ⟨k,s,is,piece,rfl⟩ := h.row mem one
  have mz : (i,s) ∈ l.pairs c.program kept := List.mem_iff_getElem?.mpr ⟨k,by unfold LayoutResult.pairs; rw [List.getElem?_zip_eq_some]; exact ⟨is,piece⟩⟩
  have part := (h.pair mz).1
  have ms := (h.pair mz).2.2.1
  have sized : s.size = (Slots.source c.program c.program.atoms[i]!).size := congrArg LayoutPart.size part
  obtain ⟨r,p,hr,hp,at_,fits,thread,zero⟩ := h.within ms (by rw [sized]; exact size)
  have alike := List.all_eq_true.mp (h.rooms ("kinds of rooms",LayoutRooms.alike l.rooms l.pieces) (List.mem_cons_of_mem _ (List.mem_cons_self ..))) s ms
  obtain ⟨q,hq,-,-⟩ := h.kept_rooms hr
  rw [hr,Option.any_some] at alike
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,Bool.not_eq_true'] at alike
  have alike := alike.resolve_left (by rw [sized]; exact size)
  dsimp only at at_ fits sized
  rw [sized] at fits
  refine ⟨(i,s),mz,r,p,rfl,part,hr,?_,by omega,by omega,by omega,?_,?_,?_,alike.2,?_⟩
  · refine List.mem_iff_getElem?.mpr ⟨s.room,?_⟩
    unfold LayoutImage.all
    rw [List.getElem?_zip_eq_some]
    exact ⟨by simpa using hr,by simpa using hp⟩
  · intro code
    have : s.code = true := (congrArg LayoutPart.code part).trans code
    exact alike.1.1.1.1.1.resolve_left (by simp [this])
  · exact fun z => (congrArg LayoutPart.zero part).symm.trans (zero z)
  · exact (congrArg LayoutPart.thread part).symm.trans thread
  · intro writes
    have w : s.writes = true := (congrArg LayoutPart.writes part).trans writes
    have same : LayoutRooms.change s.toLayoutPart = r.change := alike.1.2.resolve_right (by simp [LayoutRooms.drawn,w])
    refine ⟨same.symm,fun never => ?_⟩
    rw [never] at same
    unfold LayoutRooms.change at same
    simp only [w,Bool.not_true,Bool.false_eq_true,ite_false] at same
    split at same <;> cases same

/-- The table that a header leads to is where the header says. -/
theorem Laid.headed (h : Laid c kept x l more) (shown : Shown c x.setting l.image) {t : Table} {kind : Nat} (header : t.header = some kind)
    (leads : kind ∈ LayoutImage.leading) (full : ∀ e ∈ x.extras, e.table = t → e.size ≠ 0) {p : Place} (seat : l.seat x [t] = some p) :
    ∃ s ∈ c.view.segments, s.kind = kind ∧ s.vaddr = p.addr := by
  unfold LayoutResult.seat at seat
  obtain ⟨⟨e,k,off⟩,mem,at_⟩ := List.exists_of_findSome?_eq_some seat
  dsimp only at at_
  split at at_
  next is =>
    have is : e.table = t := by simpa using is
    have lead : (kind,k) ∈ l.lead x := by
      unfold LayoutResult.lead
      exact List.mem_filterMap.mpr ⟨_,mem,by simp [is,header]⟩
    have seated := List.all_eq_true.mp (h.rooms ("slots and tables",LayoutRooms.seated x.setting l.rooms (x.extras.zip l.seats))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) _ mem
    obtain ⟨r,hr,fits⟩ := of_any seated
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    obtain ⟨q,hq,-,-,size⟩ := h.kept_rooms hr
    rw [hq] at at_
    cases at_
    have pos : p.size ≠ 0 := by
      have := full e (List.of_mem_zip mem).1 is
      have := fits.1.1.2
      omega
    have special := (LayoutImage.Good.part h.image).2.2.2.2.2.2.2.2.2.1
    unfold LayoutImage.special at special
    have row := List.all_eq_true.mp special kind leads
    have here : p ∈ ((l.lead x).filter (·.1 == kind)).filterMap fun (_,k) => l.image.places[k]? :=
      List.mem_filterMap.mpr ⟨(kind,k),List.mem_filter.mpr ⟨lead,by simp⟩,hq⟩
    have from_ : ∀ s ∈ l.image.headers.filter (·.1.kind == kind), s.1 ∈ c.view.segments ∧ s.1.kind = kind := fun s ms => by
      have := List.mem_filter.mp ms
      exact ⟨by rw [shown.segments]; exact List.mem_map.mpr ⟨s,this.1,rfl⟩,beq_iff_eq.mp this.2⟩
    generalize l.image.headers.filter (·.1.kind == kind) = hs at row from_
    generalize ((l.lead x).filter (·.1 == kind)).filterMap (fun (_,k) => l.image.places[k]?) = ps at row here
    split at row
    · exact absurd (beq_iff_eq.mp (List.all_eq_true.mp row p here)) pos
    · next s f g q =>
      rw [List.mem_singleton] at here
      subst here
      simp only [Bool.and_eq_true,beq_iff_eq] at row
      have := from_ _ (List.mem_singleton.mpr rfl)
      exact ⟨s,this.1,this.2,row.1.1.1.1⟩
    · cases row
  next => cases at_

/-- What `edges` asks of a name that has sections on its sides. -/
theorem sides {before after : Contribution → Bool} {a : Nat} (ok : ∀ i b, (i,b) ∈ c.present → (c.data i).size ≠ 0 → Case.whole (c.data i) = true →
      (before (c.data i) = true → b+(c.data i).size ≤ a) ∧ (after (c.data i) = true → a ≤ b)) :
    (c.present.all fun (i,b) => let d := c.data i
      d.size == 0 || !Case.whole d || (!before d || decide (b+d.size ≤ a)) && (!after d || decide (a ≤ b))) = true := by
  rw [List.all_eq_true]
  rintro ⟨i,b⟩ mem
  by_cases z : (c.data i).size = 0
  · simp [z]
  by_cases w : Case.whole (c.data i) = true
  · obtain ⟨lo,hi⟩ := ok i b mem z w
    cases h₁ : before (c.data i) <;> cases h₂ : after (c.data i) <;> simp [h₁,h₂] at lo hi ⊢ <;> simp [*]
  · simp [w]

theorem mem_solid {r : LayoutRoom} {p : Place} (mem : (r,p) ∈ l.image.all l.rooms) (size : p.size ≠ 0) (there : (r.zero && r.thread) = false) :
    (r,p) ∈ l.image.solid l.rooms := by
  unfold LayoutImage.solid
  exact List.mem_filter.mpr ⟨mem,by simp [size,LayoutRoom.ghost,there]⟩

/-- **Each name of the linker serves its purpose.** -/
theorem edges (h : Laid c kept x l more) (shown : Shown c x.setting l.image) (e : Edged c kept x l) : c.edges = true := by
  have good := h.conditions (n := "names of the linker") (b := l.named x) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold LayoutResult.named at good
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2
  have lookup {n : String} {a : Nat} (mem : (n,a) ∈ l.names) : l.names.lookup n = some a := lookup_mem e.once mem
  have size_ {i b : Nat} (mem : (i,b) ∈ c.present) : i < c.program.atoms.size := h.small _ (h.present.mp mem)
  have ends {a : Nat} (k : ((l.image.solid l.rooms).all fun (r,p) => !r.code || decide (p.addr+p.size ≤ a)) = true) :=
    sides (c := c) (before := (·.code)) (after := fun _ => false) (a := a) fun i b mem size one => ⟨fun yes => by
      obtain ⟨z,mz,r,p,-,-,-,mp,full,-,stop,code,zero,thread,-,-⟩ := h.room mem size one
      have there : (r.zero && r.thread) = false := by
        have := e.still i (size_ mem) yes
        rw [thread] at this
        cases hz : r.zero with
        | false => rfl
        | true => rw [zero hz] at this; simpa using this
      have := List.all_eq_true.mp k _ (mem_solid mp full there)
      simp only [code yes,Bool.not_true,Bool.false_or,decide_eq_true_eq] at this
      omega,by simp⟩
  have all_ {a : Nat} (k : ((l.image.solid l.rooms).all fun (_,p) => decide (p.addr+p.size ≤ a)) = true) :=
    sides (c := c) (before := fun d => !(d.zero && d.tls)) (after := fun _ => false) (a := a) fun i b mem size one => ⟨fun yes => by
      obtain ⟨z,mz,r,p,-,-,-,mp,full,-,stop,-,zero,thread,-,-⟩ := h.room mem size one
      have there : (r.zero && r.thread) = false := by
        rw [thread] at yes
        cases hz : r.zero with
        | false => rfl
        | true => rw [zero hz] at yes; simpa using yes
      have := List.all_eq_true.mp k _ (mem_solid mp full there)
      simp only [decide_eq_true_eq] at this
      omega,by simp⟩
  have splits {a : Nat} (k : ((l.image.solid l.rooms).all fun (r,p) =>
      (r.change == .never || r.zero || r.thread || r.name == ".ldata" || r.name == ".bss" || decide (p.addr+p.size ≤ a)) && (r.name != ".bss" || decide (a ≤ p.addr))) = true) :=
    sides (c := c) (before := lasting) (after := fun d => d.writes && d.zero && !d.tls && outputName d.name == ".bss") (a := a) fun i b mem size one => by
      obtain ⟨z,mz,r,p,rfl,part,hr,mp,full,start,stop,-,zero,thread,-,change⟩ := h.room mem size one
      have name : z.2.name = (c.data z.1).name := by rw [data_source]; exact congrArg LayoutPart.name part
      have facts : z.2.size = (c.data z.1).size ∧ z.2.writes = (c.data z.1).writes ∧ z.2.thread = (c.data z.1).tls := by
        rw [data_source]; exact ⟨congrArg LayoutPart.size part,congrArg LayoutPart.writes part,congrArg LayoutPart.thread part⟩
      constructor
      · intro yes
        have own := e.usual z.1 (size_ mem) yes
        unfold lasting at yes
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at yes
        have called := e.called z mz (by rw [facts.1]; exact size) (facts.2.1.trans yes.1.1.1) (facts.2.2.trans yes.1.2) r hr
        rw [name] at called
        have hz : r.zero = false := by
          cases hz : r.zero with
          | false => rfl
          | true => rw [zero hz] at yes; simp at yes
        have ht : r.thread = false := thread ▸ yes.1.2
        have := List.all_eq_true.mp k _ (mem_solid mp full (by simp [hz]))
        have n1 : r.name ≠ ".bss" := fun n => own.1 ((called ".bss" (by simp)).mp n)
        have n2 : r.name ≠ ".ldata" := fun n => own.2 ((called ".ldata" (by simp)).mp n)
        simp only [hz,ht,n1,n2,(change yes.1.1.1).2,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,false_or,or_false] at this
        omega
      · intro yes
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at yes
        have called := e.called z mz (by rw [facts.1]; exact size) (facts.2.1.trans yes.1.1.1) (facts.2.2.trans yes.1.2) r hr ".bss" (by simp)
        rw [name] at called
        have := List.all_eq_true.mp k _ (mem_solid mp full (by simp [← thread,yes.1.2]))
        simp only [called.mpr yes.2,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at this
        omega
  have first {a : Nat} (n : String) (is : n = "__ehdr_start" ∨ n = "__executable_start") (mem : (n,a) ∈ l.names)
      (k : (l.image.loads.any fun (s,_) => s.offset == 0 && s.vaddr == a) = true) :
      (c.near a 64 == some 0 && c.near (a+Elf.number c.bytes 32 8) (56*Elf.number c.bytes 56 2) == some (Elf.number c.bytes 32 8)) = true := by
    obtain ⟨⟨s,f,g⟩,ms,at_⟩ := List.any_eq_true.mp k
    simp only [Bool.and_eq_true,beq_iff_eq] at at_
    have room := e.heads _ mem is _ ms at_.1
    have some_ : 0 < l.image.headers.length := List.length_pos_of_mem (LayoutImage.mem_loads.mp ms).1
    simp only at room
    rw [shown.table.1,shown.table.2,layout_near shown ms (by omega) (o := 0) (by simp [LayoutImage.stored,at_]; omega),
      layout_near shown ms (by omega) (o := 64) (by simp [LayoutImage.stored,at_]; omega)]
    simp
  unfold Case.edges
  rw [List.all_eq_true]
  rintro ⟨n,a⟩ mem
  have mem := (h.named_at e.once).mp (HashMap.mem_toList_iff_getElem?_eq_some.mp mem)
  have good := good _ mem
  have known (one : n.dropPrefix? "__start_" = none) (two : n.dropPrefix? "__stop_" = none) : l.known x n a = true := by simpa only [one,two] using good
  -- Both ends of the table for the startup code.
  have table {s t : String} (pair : (s,t) ∈ [("__rela_iplt_start","__rela_iplt_end"),("__rela_iplt_end","__rela_iplt_start")]) (mem : (s,a) ∈ l.names) :
      ∃ b, (t,b) ∈ l.names := by
    obtain ⟨⟨m,b⟩,mb,rfl⟩ := List.mem_map.mp (e.both _ pair (List.mem_map.mpr ⟨_,mem,rfl⟩))
    exact ⟨b,mb⟩
  have silent (none_ : l.seat x [.startupRelocations] = none) : (c.places.startup.isNone || c.view.entries.isEmpty) = true := by
    rcases e.quiet none_ with q|q <;> simp [q]
  clear good
  dsimp only
  split
  case h_1 | h_2 | h_3 => exact ends (known (by cbv) (by cbv))
  case h_4 | h_5 | h_6 => exact splits (known (by cbv) (by cbv))
  case h_7 | h_8 => exact all_ (known (by cbv) (by cbv))
  · -- `_GLOBAL_OFFSET_TABLE_`
    cases is : c.view.tags.lookup 3 with
    | none => rfl
    | some v =>
      obtain ⟨p,seat,rfl⟩ := e.slots v is
      have k : (l.seat x [.callWords,.reserved]).all (·.addr == a) = true := known (by cbv) (by cbv)
      simpa [seat] using k
  · -- `_DYNAMIC`
    have k : (a == ((l.seat x [.dynamic]).map (·.addr)).getD 0) = true := known (by cbv) (by cbv)
    rw [e.tags]
    cases seat : l.seat x [.dynamic] with
    | none => simpa [seat] using k
    | some p =>
      obtain ⟨s,ms,kind,at_⟩ := h.headed shown (t := .dynamic) rfl (by simp [LayoutImage.leading]) (fun y my is => e.full y my (.inl is)) seat
      simp only [seat,Option.map_some,Option.getD_some,beq_iff_eq] at k
      simp only [Option.isNone_some,Bool.false_eq_true,ite_false,List.any_eq_true]
      exact ⟨s,ms,by simp [kind,at_,k]⟩
  · exact first _ (.inl rfl) mem (known (by cbv) (by cbv))
  · exact first _ (.inr rfl) mem (known (by cbv) (by cbv))
  · -- `__GNU_EH_FRAME_HDR`
    obtain ⟨p,seat,k⟩ := of_any (show (l.seat x [.frameIndex]).any (·.addr == a) = true from known (by cbv) (by cbv))
    obtain ⟨s,ms,kind,at_⟩ := h.headed shown (t := .frameIndex) rfl (by simp [LayoutImage.leading]) (fun y my is => e.full y my (.inr is)) seat
    exact List.any_eq_true.mpr ⟨s,ms,by simp [kind,at_,beq_iff_eq.mp k]⟩
  · obtain ⟨b,mb⟩ := table (t := "__rela_iplt_end") (by simp) mem
    rw [(h.named_at e.once).mpr mb,Option.any_some]
    have k : (match l.seat x [.startupRelocations] with
      | some p => a == p.addr
      | none => (l.names.lookup "__rela_iplt_end").all (· == a)) = true := known (by cbv) (by cbv)
    cases seat : l.seat x [.startupRelocations] with
    | some p => simp only [seat,beq_iff_eq] at k; simp [e.startup p seat,k]
    | none => simp only [seat,lookup mb,Option.all_some,beq_iff_eq] at k; simp only [k,beq_self_eq_true,silent seat,Bool.and_true,Bool.or_true]
  · obtain ⟨b,mb⟩ := table (t := "__rela_iplt_start") (by simp) mem
    rw [(h.named_at e.once).mpr mb,Option.any_some]
    have k : (match l.seat x [.startupRelocations] with
      | some p => a == p.addr+p.size
      | none => (l.names.lookup "__rela_iplt_start").all (· == a)) = true := known (by cbv) (by cbv)
    cases seat : l.seat x [.startupRelocations] with
    | some p => simp only [seat,beq_iff_eq] at k; simp [e.startup p seat,k]
    | none => simp only [seat,lookup mb,Option.all_some,beq_iff_eq] at k; simp only [k,beq_self_eq_true,silent seat,Bool.and_true,Bool.or_true]
  · rfl

#print axioms edges
end SystemLink.Stages
