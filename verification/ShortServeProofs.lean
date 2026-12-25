import ShortRowProofs

/-! The detailed description of a static program implies the short one. This part is about the names that the linker defines. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {l : Layout}

/-- One name of `Case.edges` with its address. -/
theorem edge_of {name : String} {a : Nat} (at_ : c.places.edge[name]? = some a) :
    (name,a) ∈ c.places.edge.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr at_

/-- The program finds its headers from the ELF header. -/
theorem serves_header (h : Alone c β) (ok : c.edges = true) {name : String} (which : name = "__ehdr_start" ∨ name = "__executable_start") {a : Nat}
    (at_ : c.places.edge[name]? = some a) (still : Still c.view a 64 ∧ Still c.view (a+num c.bytes 32 8) (56*num c.bytes 56 2)) :
    Serves x (image c β) l (some a) .header := by
  have mine := List.all_eq_true.mp (by unfold Case.edges at ok; exact ok) _ (edge_of at_)
  have near : c.near a 64 = some 0 ∧ c.near (a+num c.bytes 32 8) (56*num c.bytes 56 2) = some (num c.bytes 32 8) := by
    rcases which with rfl | rfl <;> (simp only [Bool.and_eq_true,beq_iff_eq] at mine; exact mine)
  refine ⟨a,rfl,fun i which => ?_⟩
  rw [image_file] at which ⊢
  rcases which with lt | ⟨low,high⟩
  · have := h.byte_there near.1 still.1 lt
    simpa using this
  · have := h.byte_there near.2 still.2 (i := i-num c.bytes 32 8) (by change i < num c.bytes 32 8 + 56*num c.bytes 56 2 at high; change num c.bytes 32 8 ≤ i at low; omega)
    change num c.bytes 32 8 ≤ i at low
    rw [show a+num c.bytes 32 8+(i-num c.bytes 32 8) = a+i by omega,show num c.bytes 32 8+(i-num c.bytes 32 8) = i by omega] at this
    exact this

/-- What a limit in `Case.edges` says about one section. -/
theorem bounds_of {before after : SystemLink.Contribution → Bool} {a : Nat}
    (ok : (c.present.all fun (i,base) => let d := c.data i
      d.size == 0 || !Case.whole d || (!before d || decide (base+d.size ≤ a)) && (!after d || decide (a ≤ base))) = true)
    {i base : Nat} (mem : (i,base) ∈ c.present) (some_ : (c.data i).size ≠ 0) (whole : Case.whole (c.data i) = true) :
    (before (c.data i) = true → base+(c.data i).size ≤ a) ∧ (after (c.data i) = true → a ≤ base) := by
  have := List.all_eq_true.mp ok _ mem
  simp only [whole,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,some_,Bool.not_true,Bool.false_eq_true,false_or,Bool.not_eq_true',decide_eq_true_eq] at this
  exact ⟨fun yes => this.1.resolve_left (by simp [yes]),fun yes => this.2.resolve_left (by simp [yes])⟩

theorem serves_code (ok : c.edges = true) {origin : Nat → (Nat × Nat) ⊕ Name} (p : Placed x l c origin) {name : String}
    (which : name = "_etext" ∨ name = "etext" ∨ name = "__etext") {a : Nat} (at_ : c.places.edge[name]? = some a)
    (plain : ∀ q ∈ l.kept, (x.at_ q).code = true → (x.at_ q).merges = false ∧ (x.at_ q).frames = false) {g : Image} : Serves x g l (some a) .codeEnd := by
  have mine := List.all_eq_true.mp (by unfold Case.edges at ok; exact ok) _ (edge_of at_)
  refine ⟨a,rfl,fun q mq code some_ => ?_⟩
  obtain ⟨i,mem,_,w,whole⟩ := p.section_ q mq (plain q mq code).1 (plain q mq code).2
  have := (bounds_of (before := (·.code)) (after := fun _ => false) (a := a) (by rcases which with rfl | rfl | rfl <;> exact mine) mem (by rw [w.size]; exact some_) whole).1
    (w.code.trans code)
  rwa [w.size] at this

theorem serves_end (ok : c.edges = true) {origin : Nat → (Nat × Nat) ⊕ Name} (p : Placed x l c origin) {name : String}
    (which : name = "_end" ∨ name = "end") {a : Nat} (at_ : c.places.edge[name]? = some a) {g : Image} : Serves x g l (some a) .end_ := by
  have mine := List.all_eq_true.mp (by unfold Case.edges at ok; exact ok) _ (edge_of at_)
  have bound := @bounds_of c (fun d => !(d.zero && d.tls)) (fun _ => false) a (by rcases which with rfl | rfl <;> exact mine)
  refine ⟨a,rfl,fun d mem => ?_⟩
  unfold Layout.data at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨q,mq,e⟩ := List.mem_filterMap.mp mem
    dsimp only at e
    split at e
    · cases e
    · rename_i no
      cases e
      simp only [Bool.not_eq_true,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at no
      obtain ⟨i,mi,_,w,whole⟩ := p.section_ q mq no.1.1.2 no.1.2
      have := (bound mi (by rw [w.size]; exact no.1.1.1) whole).1 (by rw [w.zero,w.tls,Bool.and_comm,no.2]; rfl)
      rwa [w.size] at this
  · obtain ⟨n,mn,rfl⟩ := List.mem_map.mp mem
    obtain ⟨mn,sn⟩ := List.mem_filter.mp mn
    simp only [bne_iff_ne] at sn
    obtain ⟨i,mi,_,s⟩ := p.common n mn
    have := (bound mi (by rw [s.size]; exact sn) s.whole).1 (by rw [s.tls,Bool.and_false]; rfl)
    rwa [s.size] at this

theorem cleared_output {o : Object} {s : Nat} {d : SystemLink.Contribution} (k : Contents o s d) (ok : o.sections[s]!.cleared = true) :
    SystemLink.outputName d.name = ".bss" := by
  unfold Section.cleared at ok
  rw [k.name] at ok
  have is : isNamed d.name ".bss" = true ∧ isNamed d.name ".bss.rel.ro" = false := by
    rw [isNamed_ascii,isNamed_ascii]
    simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
    rcases ok with e | ⟨a,b⟩
    · rw [beq_iff_eq.mp e]; decide
    · refine ⟨by rw [show ascii ".bss" ++ [46] = ascii ".bss." by decide,a,Bool.or_true],?_⟩
      rw [Bool.eq_false_iff]
      intro yes
      rw [Bool.eq_false_iff] at b
      apply b
      rcases Bool.or_eq_true_iff.mp yes with e | e
      · rw [beq_iff_eq.mp e]; decide
      · rw [List.isPrefixOf_iff_prefix] at e ⊢
        exact (List.prefix_append _ _).trans e
  generalize d.name = n at is
  have others : ∀ g ∈ outputs, isNamed n g = true → g = ".bss" := by
    intro g hg two
    by_cases ro : g = ".bss.rel.ro"
    · subst ro; rw [is.2] at two; cases two
    have table : ∀ g ∈ outputs, g ≠ ".bss.rel.ro" → ".bss" = g ∨
        (".bss".toList ++ ['.']).isPrefixOf g.toList = false ∧ (g.toList ++ ['.']).isPrefixOf ".bss".toList = false ∧
        (".bss".toList ++ ['.']).isPrefixOf (g.toList ++ ['.']) = false ∧ (g.toList ++ ['.']).isPrefixOf (".bss".toList ++ ['.']) = false := by decide
    rcases table g hg ro with same | apart
    · exact same.symm
    · exact absurd is.1 (by rw [Bool.not_eq_true]; exact isNamed_apart apart two)
  have found : outputs.find? (fun g => n == g || n.startsWith (g++".")) = some ".bss" := by
    cases e : outputs.find? (fun g => n == g || n.startsWith (g++".")) with
    | none => exact absurd is.1 (List.find?_eq_none.mp e ".bss" (by decide))
    | some g => rw [others g (List.mem_of_find?_eq_some e) (List.find?_some e)]
  unfold SystemLink.outputName
  unfold outputs at found
  dsimp only
  rw [found]
  rfl

theorem serves_data (ok : c.edges = true) {origin : Nat → (Nat × Nat) ⊕ Name} (p : Placed x l c origin) {name : String}
    (which : name = "_edata" ∨ name = "edata" ∨ name = "__bss_start") {a : Nat} (at_ : c.places.edge[name]? = some a)
    (plain : ∀ q ∈ l.kept, (x.at_ q).writes = true → (x.at_ q).merges = false ∧ (x.at_ q).frames = false) {g : Image} : Serves x g l (some a) .dataEnd := by
  have mine := List.all_eq_true.mp (by unfold Case.edges at ok; exact ok) _ (edge_of at_)
  have bound := @bounds_of c (fun d => d.writes && !d.zero && !d.tls && d.flags &&& 0x10000000 == 0) (fun d => d.writes && d.zero && !d.tls && SystemLink.outputName d.name == ".bss") a
    (by rcases which with rfl | rfl | rfl <;> exact mine)
  refine ⟨a,rfl,fun q mq => ?_,fun n mn some_ => ?_⟩
  · dsimp only
    intro writes tls some_
    obtain ⟨i,mem,_,w,whole⟩ := p.section_ q mq (plain q mq writes).1 (plain q mq writes).2
    have := bound mem (by rw [w.size]; exact some_) whole
    rw [w.writes,w.zero,w.tls,w.size,writes,tls] at this
    split
    · rename_i zeros
      intro cleared
      refine this.2 ?_
      rw [zeros,cleared_output w.contents cleared]
      rfl
    · rename_i zeros
      intro small
      have zeros := Bool.eq_false_iff.mpr zeros
      exact this.1 (by rw [zeros,w.contents.flags]; simpa [Section.large] using small)
  · obtain ⟨i,mem,_,s⟩ := p.common n mn
    exact (bound mem (by rw [s.size]; exact some_) s.whole).2 (by rw [s.writes,s.zero,s.tls,s.output]; rfl)

/-- The parts of `Case.movable` for a program that relocates itself. -/
theorem movable_parts (ok : c.movable = true) (two : c.view.kind ≠ 2) : c.places.startup = none ∧ c.view.tags ≠ [] := by
  unfold Case.movable at ok
  simp only [Bool.or_eq_true,beq_iff_eq,two,false_or,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
  exact ok.1.1.1.1.1.1

/-- Without a dynamic section, `_DYNAMIC` is zero. -/
theorem serves_dynamic (h : Alone c β) (ok : c.edges = true) (pages : c.pages = true) (movable : c.movable = true) {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {a : Nat}
    (at_ : c.places.edge["_DYNAMIC"]? = some a) : Serves x (image c β) l (l.names (ascii "_DYNAMIC")) .dynamic ∧
      (β = 0 ∨ (l.names (ascii "_DYNAMIC")).isSome = ((image c β).headers.find? (·.kind == 2)).isSome) := by
  have mine := List.all_eq_true.mp (by unfold Case.edges at ok; exact ok) _ (edge_of at_)
  dsimp only at mine
  unfold Serves
  dsimp only
  rw [image_headers]
  by_cases two : c.view.kind = 2
  · refine ⟨?_,.inl (h.fixed two)⟩
    obtain ⟨_,_,_,started,_⟩ := h.begins two
    rw [started.tags] at mine
    have zero : a = 0 := by simpa using mine
    have none_ : (headers c.bytes).find? (·.kind == 2) = none := by
      rw [← List.head?_filter]
      have := started.static
      rw [h.reads.segments,List.filter_map,List.map_eq_nil_iff] at this
      change (headers c.bytes).filter (·.kind == 2) = [] at this
      rw [this]
      rfl
    rw [none_,ad.address at_,zero]
    rfl
  · have tags := (movable_parts movable two).2
    change (if c.view.tags.isEmpty = true then a == 0 else c.view.segments.any fun s => s.kind == 2 && s.vaddr == a) = true at mine
    rw [ite_eq_right (by simpa using tags),List.any_eq_true,h.reads.segments] at mine
    obtain ⟨s,ms,yes⟩ := mine
    obtain ⟨g,mem,rfl⟩ := List.mem_map.mp ms
    simp only [Header.segment,Bool.and_eq_true,beq_iff_eq] at yes
    have found : (headers c.bytes).find? (·.kind == 2) = some g := by
      rw [← List.head?_filter,Placed.only h pages (k := 2) (by simp) mem yes.1]
      rfl
    have some_ : l.names (ascii "_DYNAMIC") = some a := by
      rw [ad.names,at_,Option.filter_some]
      have : c.nowhere "_DYNAMIC" a = false := by
        unfold Case.nowhere
        rw [ite_eq_right (by simpa using two),show ["__rela_iplt_start","__rela_iplt_end"].contains "_DYNAMIC" = false by decide,Bool.false_and,Bool.and_false]
      rw [this]
      rfl
    rw [found,some_]
    exact ⟨yes.2.symm,.inr rfl⟩

/-- The startup code finds the list of resolvers between two names. -/
theorem serves_choices (h : Alone c β) (ok : c.edges = true) (movable : c.movable = true) {common : Nat × Nat → Option Name} (ad : Addressed x l c common)
    (choices : l.choices = listOf c) {a : Nat} {end_ : Bool}
    (at_ : c.places.edge[if end_ then "__rela_iplt_end" else "__rela_iplt_start"]? = some a) :
    Serves x (image c β) l (l.names (ascii (if end_ then "__rela_iplt_end" else "__rela_iplt_start"))) (.choices end_) := by
  have go : ∀ {name : String} {a : Nat}, c.places.edge[name]? = some a → _ := fun at_ => List.all_eq_true.mp (by unfold Case.edges at ok; exact ok) _ (edge_of at_)
  by_cases two : c.view.kind = 2
  · obtain ⟨first,last,start,started,resolves⟩ := h.begins two
    -- Both names have an address, since each asks for the other.
    have both : ∃ p q, c.places.edge["__rela_iplt_start"]? = some p ∧ c.places.edge["__rela_iplt_end"]? = some q ∧
        (first = p ∧ last = q ∨ p = q ∧ c.view.entries = []) := by
      have left : ∀ {p}, c.places.edge["__rela_iplt_start"]? = some p → ∃ q, c.places.edge["__rela_iplt_end"]? = some q ∧ (first = p ∨ p = q ∧ c.view.entries = []) := by
        intro p at_
        obtain ⟨q,there,yes⟩ := any_some (go at_)
        rw [start] at yes
        exact ⟨q,there,by simpa using yes⟩
      have right : ∀ {q}, c.places.edge["__rela_iplt_end"]? = some q → ∃ p, c.places.edge["__rela_iplt_start"]? = some p ∧ (last = q ∨ q = p ∧ c.view.entries = []) := by
        intro q at_
        obtain ⟨p,there,yes⟩ := any_some (go at_)
        rw [start] at yes
        exact ⟨p,there,by simpa using yes⟩
      have pair : ∀ {p q}, c.places.edge["__rela_iplt_start"]? = some p → c.places.edge["__rela_iplt_end"]? = some q → first = p ∧ last = q ∨ p = q ∧ c.view.entries = [] := by
        intro p q hp hq
        obtain ⟨q',hq',one⟩ := left hp
        obtain ⟨p',hp',two⟩ := right hq
        cases hq.symm.trans hq'
        cases hp.symm.trans hp'
        rcases one with one | one
        · rcases two with two | two
          · exact .inl ⟨one,two⟩
          · exact .inr ⟨two.1.symm,two.2⟩
        · exact .inr one
      cases end_ with
      | false => obtain ⟨q,hq,_⟩ := left at_; exact ⟨a,q,at_,hq,pair at_ hq⟩
      | true => obtain ⟨p,hp,_⟩ := right at_; exact ⟨p,a,hp,at_,pair hp at_⟩
    obtain ⟨p,q,hp,hq,which⟩ := both
    have here : ∀ n a, n ≠ "_DYNAMIC" → c.nowhere n a = false := fun n a ne => by simp [Case.nowhere,two,ne]
    have np : l.names (ascii "__rela_iplt_start") = some p := by rw [ad.names,hp,Option.filter_some,here _ _ (by decide)]; rfl
    have nq : l.names (ascii "__rela_iplt_end") = some q := by rw [ad.names,hq,Option.filter_some,here _ _ (by decide)]; rfl
    unfold Serves
    dsimp only
    rw [np,nq]
    refine ⟨?_,by cases end_ <;> simp [np,nq]⟩
    rw [choices,image_file,listOf,ite_eq_left two]
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,none_⟩
    · exact started_choices h.reads h.loads started resolves
    · unfold choicesOf
      rw [none_]
      exact ⟨rfl,nofun⟩
  · -- Nothing is left for the startup code, so both ends are the same.
    have start := (movable_parts movable two).1
    have same : ∃ p, c.places.edge["__rela_iplt_start"]? = some p ∧ c.places.edge["__rela_iplt_end"]? = some p := by
      cases end_ with
      | false =>
        obtain ⟨q,there,yes⟩ := any_some (go at_)
        rw [start] at yes
        have : a = q := by simpa using yes
        exact ⟨a,at_,by rw [there,this]⟩
      | true =>
        obtain ⟨p,there,yes⟩ := any_some (go at_)
        rw [start] at yes
        have : a = p := by simpa using yes
        exact ⟨a,by rw [there,this],at_⟩
    obtain ⟨p,hp,hq⟩ := same
    have none_ : l.choices = [] := by rw [choices,listOf,ite_eq_right two]
    have both : c.nowhere "__rela_iplt_start" p = c.nowhere "__rela_iplt_end" p := by
      unfold Case.nowhere
      rw [show (c.view.kind == 2) = false by simpa using two]
      rfl
    have np := ad.names "__rela_iplt_start"
    have nq := ad.names "__rela_iplt_end"
    rw [hp,Option.filter_some,both] at np
    rw [hq,Option.filter_some] at nq
    unfold Serves
    dsimp only
    cases gone : c.nowhere "__rela_iplt_end" p with
    | true =>
      rw [gone] at np nq
      replace np : l.names (ascii "__rela_iplt_start") = none := np
      replace nq : l.names (ascii "__rela_iplt_end") = none := nq
      rw [np,nq]
      exact ⟨none_,by cases end_ <;> simp [np,nq]⟩
    | false =>
      rw [gone] at np nq
      replace np : l.names (ascii "__rela_iplt_start") = some p := np
      replace nq : l.names (ascii "__rela_iplt_end") = some p := nq
      rw [np,nq]
      refine ⟨?_,by cases end_ <;> simp [np,nq]⟩
      rw [none_]
      exact ⟨rfl,nofun⟩

end Short
