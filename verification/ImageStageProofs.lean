import ImageStage

/-! What the claim about the layout gives for a file whose program headers are those of the layout: the file can be read
(`readable`), and its conditions `pages` and `program headers` hold. -/
namespace SystemLink.Stages
open SystemLink.Meaning Relr

/-- The writer of the headers puts them behind the ELF header, and the command asks the layout for the same as the file. -/
structure Shown (c : Case) (q : Setting) (i : LayoutImage) : Prop where
  heads : c.view.access = i.headers
  segments : c.view.segments = i.headers.map (·.1)
  table : Elf.number c.bytes 32 8 = 64 ∧ Elf.number c.bytes 56 2 = i.headers.length
  size : i.finish ≤ c.bytes.size
  shared : q.shared = c.shared
  stack : q.stack = if c.silent && !c.options.execStack then none else some c.options.execStack

namespace LayoutImage
variable {q : Setting} {rooms : Array LayoutRoom} {i : LayoutImage} {lead : List (Nat × Nat)}

theorem apart_pairs {l : List (Nat × Nat)} (h : apart l = true) : l.Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 ∨ s.2 = 0 ∨ t.2 = 0 := by
  have step : ∀ m : List (Nat × Nat), ((m.zip (m.drop 1)).all fun (s,t) => s.1+s.2 ≤ t.1) = true → m.Pairwise fun s t => s.1+s.2 ≤ t.1 := by
    intro m
    induction m with
    | nil => simp
    | cons a m ih =>
      cases m with
      | nil => simp
      | cons b m =>
        intro all
        simp only [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at all ih
        have rest := ih (by simpa using all.2)
        refine List.pairwise_cons.mpr ⟨fun t mem => ?_,rest⟩
        rcases List.mem_cons.mp mem with rfl|mem
        · exact all.1
        · have := (List.pairwise_cons.mp rest).1 t mem; omega
  have sorted := step _ h
  have back : (l.filter (·.2 != 0)).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 :=
    (List.Perm.pairwise_iff (fun h => h.symm) (List.mergeSort_perm _ _)).mp (sorted.imp .inl)
  rw [List.pairwise_filter] at back
  refine back.imp fun {s t} h => ?_
  by_cases s0 : s.2 = 0
  · exact .inr (.inr (.inl s0))
  by_cases t0 : t.2 = 0
  · exact .inr (.inr (.inr t0))
  rcases h (by simpa using s0) (by simpa using t0) with h|h
  · exact .inl h
  · exact .inr (.inl h)

theorem Good.part {i : LayoutImage} (h : ∀ c ∈ i.parts q rooms lead, c.2 = true) : i.kept rooms = true ∧ i.aligned rooms = true ∧
    i.reachable rooms = true ∧ i.mapped rooms = true ∧ i.cleared rooms = true ∧ i.separate rooms = true ∧ i.files rooms = true ∧
    i.block q rooms = true ∧ i.noted rooms = true ∧ i.special lead = true ∧ i.protected_ q rooms = true ∧ i.described q = true ∧
    i.modest = true ∧ i.stacked q = true ∧ i.paged = true ∧ i.stepped q rooms = true ∧ i.single = true := by
  simpa [parts] using h

theorem mem_loads {s : Mapping.Segment} {f a : Nat} : (s,f,a) ∈ i.loads ↔ (s,f,a) ∈ i.headers ∧ s.kind = 1 := by
  simp [loads]

theorem le_alignUp' (n a : Nat) : n ≤ alignUp n a := CoreLink.Layout.le_alignUp n a

/-- Segments follow each other in memory. -/
theorem paged_pairs (h : i.paged = true) : i.loads.Pairwise fun s t => s.1.vaddr+s.1.memsz ≤ t.1.vaddr := by
  unfold paged at h
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨each,next⟩ := h
  revert next
  clear each
  induction i.loads with
  | nil => simp
  | cons a m ih =>
    cases m with
    | nil => simp
    | cons b m =>
      intro next
      have rest := ih fun x mem => next x (by simp only [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons] at mem ⊢; exact List.mem_cons_of_mem _ mem)
      have here := next (a,b) (by simp)
      simp only at here
      have up := le_alignUp' (a.1.vaddr+a.1.memsz) 4096
      have down := Nat.div_mul_le_self b.1.vaddr 4096
      have first : a.1.vaddr+a.1.memsz ≤ b.1.vaddr := by omega
      refine List.pairwise_cons.mpr ⟨fun t mem => ?_,rest⟩
      rcases List.mem_cons.mp mem with rfl|mem
      · exact first
      · have := (List.pairwise_cons.mp rest).1 t mem; omega

end LayoutImage

open LayoutImage
variable {c : Case} {q : Setting} {rooms : Array LayoutRoom} {i : LayoutImage} {lead : List (Nat × Nat)}

theorem pair_of {α : Type} {R : α → α → Prop} (symm : ∀ a b, R a b → R b a) {l : List α} (h : l.Pairwise R) {a b : α}
    (ma : a ∈ l) (mb : b ∈ l) (ne : a ≠ b) : R a b := by
  obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp mb
  rcases Nat.lt_trichotomy m n with lt|rfl|gt
  · exact List.pairwise_iff_getElem.mp h m n hm hn lt
  · exact absurd rfl ne
  · exact symm _ _ (List.pairwise_iff_getElem.mp h n m hn hm gt)

/-- The loader can map a file with these segments. Offsets are words of the file. -/
theorem readable {size : Nat} (h : ∀ c ∈ i.parts q rooms lead, c.2 = true) (room : i.finish ≤ size) (small : size ≤ Mapping.limit)
    (words : ∀ x ∈ i.headers, x.1.offset < 2^64) : Mapping.layoutOk (i.headers.map (·.1)) size = true := by
  obtain ⟨-,-,-,-,-,-,files,-,-,-,-,-,-,-,paged,-,-⟩ := Good.part h
  have order := paged_pairs paged
  unfold LayoutImage.files at files
  have ranges := List.pairwise_map.mp (apart_pairs (Bool.and_eq_true_iff.mp files).1)
  unfold LayoutImage.paged at paged
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at paged
  unfold Mapping.layoutOk
  simp only [List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  intro s ms
  by_cases ks : s.kind = 1
  case neg => exact .inl ks
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ms
  have ls : x ∈ i.loads := by simp [loads,mem,ks]
  obtain ⟨⟨⟨page,fits⟩,top⟩,inside⟩ := paged.1 _ ls
  refine .inr ⟨?_,fun t mt => ?_⟩
  · have word := words _ mem
    simp only [Mapping.well,Mapping.limit] at small ⊢
    refine decide_eq_true ⟨fits,by omega,?_,small⟩
    rcases inside with e|le
    · exact .inr ⟨e,word⟩
    · exact .inl (by omega)
  · by_cases kt : t.kind = 1
    case neg => exact .inl kt
    obtain ⟨y,mem',rfl⟩ := List.mem_map.mp mt
    have lt : y ∈ i.loads := by simp [loads,mem',kt]
    by_cases e : x = y
    · exact .inr (.inl (by rw [e]))
    refine .inr (.inr ⟨?_,?_⟩)
    · exact pair_of (R := fun s t : Header => s.1.vaddr+s.1.memsz ≤ t.1.vaddr ∨ t.1.vaddr+t.1.memsz ≤ s.1.vaddr) (fun _ _ => Or.symm)
        (order.imp .inl) ls lt e
    · have := pair_of (R := fun s t : Header => s.1.offset+s.1.filesz ≤ t.1.offset ∨ t.1.offset+t.1.filesz ≤ s.1.offset ∨ s.1.filesz = 0 ∨ t.1.filesz = 0)
        (fun _ _ => by omega) ranges ls lt e
      unfold Mapping.SeparateFiles
      omega

theorem pages (s : Shown c q i) (h : ∀ c ∈ i.parts q rooms lead, c.2 = true) : c.pages = true := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,paged,-,single⟩ := Good.part h
  have loads_ : c.view.segments.filter (·.kind == 1) = i.loads.map (·.1) := by
    rw [s.segments,List.filter_map]; rfl
  unfold LayoutImage.paged at paged
  unfold LayoutImage.single at single
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at paged single
  unfold Case.pages
  simp only [loads_,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨fun t mt => ?_,fun t mt => ?_⟩,fun kind mk => ?_⟩
  · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mt
    have := paged.1 x mx
    exact ⟨this.1.1.1,this.1.2⟩
  · rw [← List.map_drop,List.zip_map,List.mem_map] at mt
    obtain ⟨y,my,rfl⟩ := mt
    exact paged.2 y my
  · rw [s.segments,List.filter_map,List.length_map]
    exact single kind (by simp only [List.mem_cons] at mk ⊢; rcases mk with h|h|h|h <;> simp_all)

/-- Bytes that a load segment has in the file are found there. -/
theorem layout_near (s : Shown c q i) {t : Mapping.Segment} {f g a n o : Nat} (load : (t,f,g) ∈ i.loads) (pos : 0 < n) (st : stored t a n o = true) :
    c.near a n = some o := by
  unfold stored at st
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at st
  obtain ⟨mem,kind⟩ := mem_loads.mp load
  refine (Mapping.certified_iff c.file.read.layout).mpr ⟨t,?_,kind,st.1.1,by omega,st.1.2,st.2⟩
  show t ∈ c.view.segments
  rw [s.segments]
  exact List.mem_map.mpr ⟨_,mem,rfl⟩

/-- A header that leads to a table has the place of a stored room. -/
theorem special_near (s : Shown c q i) (h : ∀ c ∈ i.parts q rooms lead, c.2 = true)
    (rooms_ : ∀ p ∈ lead, ∀ r, rooms[p.2]? = some r → r.zero = false) {t : Mapping.Segment} {f g : Nat} (mem : (t,f,g) ∈ i.headers)
    (kind : t.kind ∈ leading) (pos : t.filesz ≠ 0) : c.near t.vaddr t.filesz = some t.offset := by
  obtain ⟨kept,-,-,mapped,-,-,-,-,-,special,-⟩ := Good.part h
  unfold LayoutImage.special at special
  have row := List.all_eq_true.mp special _ kind
  have here : (t,f,g) ∈ i.headers.filter (·.1.kind == t.kind) := by simp [mem]
  generalize i.headers.filter (·.1.kind == t.kind) = hs at row here
  generalize seats : (lead.filter (·.1 == t.kind)).filterMap (fun (_,k) => i.places[k]?) = ps at row
  match hs,ps,row,here,seats with
  | [(u,f',g')],[p],row,here,seats =>
    obtain ⟨rfl,-,-⟩ : t = u ∧ f = f' ∧ g = g' := by simpa using here
    simp only [Bool.and_eq_true,beq_iff_eq] at row
    obtain ⟨⟨⟨⟨av,af⟩,-⟩,ao⟩,-⟩ := row
    have mp : p ∈ (lead.filter (·.1 == t.kind)).filterMap (fun (_,k) => i.places[k]?) := by rw [seats]; simp
    obtain ⟨⟨kind',k⟩,ml,at_⟩ := List.mem_filterMap.mp mp
    have ml := (List.mem_filter.mp ml).1
    simp only at at_
    unfold LayoutImage.kept at kept
    simp only [Bool.and_eq_true,beq_iff_eq] at kept
    obtain ⟨lt,is⟩ := Array.getElem?_eq_some_iff.mp at_
    have lt' : k < rooms.size := by omega
    have room : rooms[k]? = some rooms[k] := Array.getElem?_eq_getElem lt'
    have full := rooms_ _ ml _ room
    have both : (rooms[k],p) ∈ i.all rooms := by
      unfold LayoutImage.all
      refine List.mem_iff_getElem?.mpr ⟨k,?_⟩
      rw [List.getElem?_zip_eq_some]
      exact ⟨by simp,by simpa using at_⟩
    have solid : (rooms[k],p) ∈ i.solid rooms := by
      unfold LayoutImage.solid
      refine List.mem_filter.mpr ⟨both,?_⟩
      simp [LayoutRoom.ghost,full]; omega
    unfold LayoutImage.mapped at mapped
    have := List.all_eq_true.mp mapped _ solid
    simp only [full,Bool.false_or,List.any_eq_true] at this
    obtain ⟨⟨l,lf,lg⟩,ml,st⟩ := this
    rw [av,af,ao]
    exact layout_near s ml (by omega) st

theorem headers (s : Shown c q i) (h : ∀ c ∈ i.parts q rooms lead, c.2 = true)
    (rooms_ : ∀ p ∈ lead, ∀ r, rooms[p.2]? = some r → r.zero = false) : c.headers = true := by
  obtain ⟨-,-,-,-,-,-,-,block,-,-,-,described,modest,stacked,-⟩ := Good.part h
  unfold LayoutImage.described LayoutImage.table at described
  unfold LayoutImage.modest at modest
  unfold LayoutImage.stacked at stacked
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,beq_iff_eq] at described modest
  unfold Case.headers
  rw [s.heads,s.segments,s.table.1,s.table.2]
  simp only [Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨⟨?_,?_⟩,List.all_eq_true.mpr fun x mx => ?_⟩
  · rcases described.1 with a|a
    · exact .inl (by rw [← s.shared]; exact a)
    · obtain ⟨y,my,b⟩ := List.any_eq_true.mp a
      obtain ⟨m,k⟩ := mem_loads.mp my
      refine .inr (List.any_eq_true.mpr ⟨y.1,List.mem_map.mpr ⟨y,m,rfl⟩,?_⟩)
      simpa [k] using b
  · cases silent : c.silent
    case true => exact .inl rfl
    rw [s.stack,silent] at stacked
    simp only [Bool.false_and,Bool.false_eq_true,ite_false,Option.all_some,Bool.and_eq_true] at stacked
    exact .inr stacked.1
  · have one := described.2 _ mx
    obtain ⟨⟨phdr,relro⟩,notes⟩ := one
    -- What a header describes is in the file at its offset.
    have found : x.1.kind ∈ [2,3,4,6,7,0x6474e550,0x6474e552,0x6474e553] → x.1.filesz = 0 ∨ c.near x.1.vaddr x.1.filesz = some x.1.offset := by
      intro mk
      by_cases zero : x.1.filesz = 0
      · exact .inl zero
      refine .inr ?_
      by_cases lead_ : x.1.kind ∈ leading
      · exact special_near s h rooms_ mx lead_ zero
      by_cases k6 : x.1.kind = 6
      · rcases phdr with p|⟨⟨a,b⟩,d⟩
        · simp [k6] at p
        obtain ⟨l,ml,st⟩ := List.any_eq_true.mp d
        rw [a,b]; exact layout_near s ml (by omega) st
      by_cases k7 : x.1.kind = 7
      · have m : x ∈ i.headers.filter (·.1.kind == 7) := by simp [mx,k7]
        unfold LayoutImage.block at block
        split at block
        · next e => rw [e] at m; cases m
        · next e =>
          rw [e] at m
          obtain rfl := List.mem_singleton.mp m
          simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at block
          rcases block.1.1.2 with z|a
          · exact absurd z zero
          · obtain ⟨l,ml,st⟩ := List.any_eq_true.mp a
            exact layout_near s ml (Nat.pos_of_ne_zero zero) st
        · cases block
      · rcases notes with (n|z)|a
        · simp only [List.mem_cons,leading] at mk lead_
          simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,List.mem_cons] at n
          simp_all
        · exact absurd z zero
        · obtain ⟨l,ml,st⟩ := List.any_eq_true.mp a
          exact layout_near s ml (by omega) st
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · by_cases k : x.1.kind = 1
      · have := modest _ (mem_loads (s := x.1) (f := x.2.1) (a := x.2.2) |>.mpr ⟨mx,k⟩)
        simpa [k] using this
      · simp [k]
    · by_cases mk : x.1.kind ∈ [2,3,4,6,7,0x6474e550,0x6474e552,0x6474e553]
      · rcases found mk with z|n <;> simp [*]
      · simp only [List.contains_eq_mem,mk,decide_false,Bool.not_false,Bool.or_true,Bool.true_or]
    · rcases phdr with p|⟨⟨a,b⟩,d⟩
      · rw [p]; rfl
      · simp [a,b]
    · by_cases k7 : x.1.kind = 7
      · have m : x ∈ i.headers.filter (·.1.kind == 7) := by simp [mx,k7]
        unfold LayoutImage.block at block
        split at block
        · next e => rw [e] at m; cases m
        · next e =>
          rw [e] at m
          obtain rfl := List.mem_singleton.mp m
          simp only [Bool.and_eq_true] at block
          simp only [Bool.or_eq_true,Bool.and_eq_true]
          exact .inr ⟨⟨block.1.1.1.1.1,block.1.1.1.1.2⟩,block.1.1.1.2⟩
        · cases block
      · simp [k7]
    · rw [s.stack] at stacked
      by_cases k : x.1.kind = 0x6474e551
      case neg => simp [k]
      by_cases quiet : (c.silent && !c.options.execStack) = true
      · obtain ⟨a,b⟩ := by simpa using quiet
        cases (x.2.1 &&& 1 == 1) <;> simp [a,b]
      · simp only [quiet,Bool.false_eq_true,ite_false,Option.all_some,Bool.and_eq_true,List.all_eq_true] at stacked
        have := stacked.2 x mx
        simp only [k,bne_self_eq_false,Bool.false_or,beq_iff_eq] at this
        simp only [Bool.or_eq_true]
        exact .inl (.inr (by rw [this]; simp))
    · rcases relro with r|a
      · rw [r]; rfl
      · obtain ⟨l,ml,b⟩ := List.any_eq_true.mp a
        obtain ⟨m,k⟩ := mem_loads.mp ml
        simp only [Bool.or_eq_true]
        refine .inr (List.any_eq_true.mpr ⟨l,m,?_⟩)
        simpa [k] using b

#print axioms headers
end SystemLink.Stages
