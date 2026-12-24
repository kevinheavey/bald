import ShortNameProofs

/-! The detailed description of a static program implies the short one. This part is about the start of the program: the words that
resolvers fill, the stack and the entry point. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {first last : Nat} {x : Inputs} {l : Layout}

/-- No two resolvers fill the same byte. -/
theorem filled (h : Fixed c first last) : (choicesOf c.view).Pairwise fun c d => c.site+8 ≤ d.site ∨ d.site+8 ≤ c.site := by
  have apart := (List.pairwise_append.mp c.file.read.apart).1
  unfold choicesOf
  refine List.pairwise_map.mpr ((List.pairwise_map.mp apart).imp_of_mem fun he hf far => ?_)
  dsimp only at far ⊢
  rwa [show c.file.view.written c.file.bytes _ = 8 from Fixed.written h.reads.machine (h.resolves.each _ he).1,
    show c.file.view.written c.file.bytes _ = 8 from Fixed.written h.reads.machine (h.resolves.each _ hf).1] at far

/-- The stack holds no code. `silent` and `asks` are about the inputs: a file that says nothing about the stack, and one that asks for an executable one. -/
theorem stack (h : Fixed c first last) (heads : c.headers = true)
    (silent : c.silent = true → ∃ o < x.size, ∀ s < x[o]!.sections.size, (x.at_ (o,s)).name ≠ ascii ".note.GNU-stack")
    (asks : c.options.execStack = true → ∃ o < x.size, ∀ s < x[o]!.sections.size, (x.at_ (o,s)).name = ascii ".note.GNU-stack" → (x.at_ (o,s)).code = true) :
    (∃ g ∈ (image c).headers, g.kind = 0x6474e551 ∧ g.flags % 2 = 0) ∨
      ∃ o < x.size, ∀ s < x[o]!.sections.size, (x.at_ (o,s)).name = ascii ".note.GNU-stack" → (x.at_ (o,s)).code = true := by
  by_cases quiet : c.silent = true
  · obtain ⟨o,lt,none_⟩ := silent quiet
    exact .inr ⟨o,lt,fun s hs is => absurd is (none_ s hs)⟩
  by_cases exec : c.options.execStack = true
  · exact .inr (asks exec)
  left
  unfold Case.headers at heads
  simp only [Bool.and_eq_true] at heads
  have there := (Bool.or_eq_true_iff.mp heads.1.2).resolve_left quiet
  rw [h.reads.access,List.any_map,List.any_eq_true] at there
  obtain ⟨g,mem,is⟩ := there
  have is : g.kind = 0x6474e551 := by simpa [Header.segment] using is
  refine ⟨g,mem,is,?_⟩
  have mine := List.all_eq_true.mp heads.2 (g.segment,g.flags,g.align) (by rw [h.reads.access]; exact List.mem_map_of_mem mem)
  simp only [Header.segment,is] at mine
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,quiet,Bool.not_eq_true] at mine exec
  have := mine.1.2
  rw [exec] at this
  simp only [and_false,or_false,Bool.false_eq_true] at this
  have odd : g.flags &&& 1 = g.flags % 2 := Nat.and_two_pow_sub_one_eq_mod g.flags 1
  rw [← odd]
  rcases Nat.mod_two_eq_zero_or_one g.flags with e | e <;> rw [odd,e] at this ⊢
  simp at this

/-- The program starts at its entry symbol. `k` is the Lean linker's name for the symbol that the short description finds. -/
theorem entry (h : Fixed c first last) {common : Nat × Nat → Option Name} (ad : Addressed x l c common) (ok : c.enters = true) {name : Name} {k : Key}
    (known : c.link.source.index[c.options.entry.getD "_start"]? = some k) {o i : Nat} {t : Target} {kind : Nat}
    (wins : Wins x o i) (named : x[o]!.symbols[i]!.name = name) (refers : Refers x o i t kind) (meets : Meets x c common k (c.place k) t)
    {g n off : Nat} (place : c.place k = .inside g n off) (flat : Case.mergeable (origin_ c (g,n)) = false) :
    ∃ o i t kind, Wins x o i ∧ x[o]!.symbols[i]!.name = name ∧ Refers x o i t kind ∧ l.Has x (image c) t ∧ (image c).entry = l.address x t := by
  unfold Case.enters Case.begins at ok
  simp only [known,Option.map_some,place,beq_iff_eq] at ok
  obtain ⟨base,at_,start⟩ := Option.map_eq_some_iff.mp ok
  have here := ad.here _ _ at_
  refine ⟨o,i,t,kind,wins,named,refers,?_⟩
  have run : (image c).entry = c.view.start := h.reads.start.symm
  rw [run,← start]
  rw [place] at meets
  cases meets with
  | inside own =>
    rw [own] at here
    exact ⟨⟨here.1,here.2 flat off⟩,(ad.whole (g,n) own flat _ at_ off).symm⟩
  | common own =>
    rw [own] at here
    exact ⟨here,((ad.storage _ _ own).2 _ at_).symm⟩

/-! ## What has to be there -/

theorem ascii_inj {a b : String} (same : ascii a = ascii b) : a = b := by
  refine String.toList_inj.mp ((List.map_inj_right ?_).mp same)
  intro x y e
  exact Char.toNat_inj.mp e

theorem prefix_ascii {p n : String} (h : (ascii p).isPrefixOf (ascii n) = true) : n.startsWith p = true := by
  rw [String.startsWith_string_iff]
  obtain ⟨t,e⟩ := List.isPrefixOf_iff_prefix.mp h
  obtain ⟨a,b,e,same,_⟩ := List.map_eq_append_iff.mp e.symm
  have : a = p.toList := (List.map_inj_right (fun x y e => Char.toNat_inj.mp e)).mp same
  rw [e,this]
  exact List.prefix_append _ _

/-- What the short description wants to keep, the detailed one does too. -/
theorem stays_implicit {o : Object} {s : Nat} {d : SystemLink.Contribution} (k : Contents o s d) (ok : o.sections[s]!.stays = true) :
    SystemLink.Live.implicit d = true := by
  unfold Section.stays at ok
  rw [k.name] at ok
  unfold SystemLink.Live.implicit
  rw [k.kind,k.flags]
  simp only [Bool.or_eq_true,List.any_eq_true,List.mem_map] at ok
  rcases ok with (((retained | note) | early) | ⟨n,mem,same⟩) | ⟨_,⟨n,mem,rfl⟩,same⟩
  · simp [retained]
  · simp [note]
  · simp [early]
  · have := ascii_inj (beq_iff_eq.mp same)
    subst this
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e | e <;> simp [← e]
  · have front : d.name = n ∨ d.name.startsWith (n++".") = true := by
      rcases same with e | e
      · exact .inl (ascii_inj (beq_iff_eq.mp e))
      · refine .inr (prefix_ascii ?_)
        rw [ascii_append]
        exact e
    have short : d.name.startsWith n = true := by
      rcases front with e | e
      · rw [e,String.startsWith_string_iff]
        exact List.prefix_rfl
      · rw [String.startsWith_string_iff] at e ⊢
        rw [String.toList_append] at e
        exact (List.prefix_append _ _).trans e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · simp [short]
    · simp [short]
    · rcases front with e | e
      · simp [e]
      · rw [show ".ctors"++"." = ".ctors." by decide] at e; simp [e]
    · rcases front with e | e
      · simp [e]
      · rw [show ".dtors"++"." = ".dtors." by decide] at e; simp [e]

/-- Nothing is missing. Without `--gc-sections` that is a condition, since the detailed description lets a linker leave out what nothing refers to. -/
theorem present (needed : c.required = true) {collect : Bool}
    (all : ∀ o < x.size, ∀ s < x[o]!.sections.size, (x.at_ (o,s)).loaded = true → (x.at_ (o,s)).size ≠ 0 → dropped x o s = false →
      (x.at_ (o,s)).replaced = false → ∃ i < c.program.atoms.size, c.program.atoms[i]!.file = o ∧ c.program.atoms[i]!.data.index = s ∧
        Contents x[o]! s c.program.atoms[i]!.data)
    (kept : ∀ q, (∃ base, c.places.base[q]? = some base) ∨ (x.at_ q).merges = true ∧ (x.at_ q).loaded = true ∧ dropped x q.1 q.2 = false → q.1 < x.size → q ∈ l.kept)
    (whole : collect = false → ∀ a ∈ c.program.atoms, a.data.size ≠ 0 → Case.whole a.data = true → c.places.base.contains (a.file,a.data.index) = true) :
    ∀ o < x.size, ∀ s < x[o]!.sections.size, let t := x.at_ (o,s)
      t.loaded = true → t.size ≠ 0 → dropped x o s = false → t.replaced = false → t.frames = false →
        collect = false ∨ t.stays = true ∧ t.zeros = false → (o,s) ∈ l.kept := by
  intro o lo s ls
  dsimp only
  intro loaded some_ taken own frames why
  by_cases merges : (x.at_ (o,s)).merges = true
  · exact kept _ (.inr ⟨merges,loaded,taken⟩) lo
  obtain ⟨i,lt,rfl,rfl,k⟩ := all o lo s ls loaded some_ taken own
  have mem : c.program.atoms[i]! ∈ c.program.atoms := by rw [getElem!_pos _ i lt]; exact Array.getElem_mem lt
  have plain : Case.whole c.program.atoms[i]!.data = true := by
    unfold Case.whole Case.mergeable SystemLink.Frames.named
    rw [k.flags]
    have one : (x[c.program.atoms[i]!.file]!.sections[c.program.atoms[i]!.data.index]!.flags &&& 0x10 != 0) = false := by simpa [Section.merges] using merges
    have two : (c.program.atoms[i]!.data.name == ".eh_frame") = false := by
      rw [Bool.eq_false_iff]
      intro is
      have := k.name
      rw [beq_iff_eq.mp is] at this
      have : (x.at_ (c.program.atoms[i]!.file,c.program.atoms[i]!.data.index)).frames = true := by
        unfold Section.frames
        exact beq_iff_eq.mpr this
      rw [this] at frames
      cases frames
    rw [one,two]
    rfl
  have there : c.places.base.contains (c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) = true := by
    rcases why with no | ⟨stays,stored⟩
    · exact whole no _ mem (by rw [k.size]; exact some_) plain
    · unfold Case.required at needed
      dsimp only at needed
      have := Array.all_eq_true_iff_forall_mem.mp needed _ mem
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with (((this | this) | this) | this) | this
      · exact absurd (k.size.symm.trans this) some_
      · rw [k.zero] at this
        exact absurd (stored.symm.trans this) (by decide)
      · rw [plain] at this; cases this
      · rw [stays_implicit k stays] at this; cases this
      · exact this
  obtain ⟨base,at_⟩ := Option.isSome_iff_exists.mp (Std.HashMap.isSome_getElem?_eq_contains.trans there)
  exact kept _ (.inl ⟨base,at_⟩) lo

end Short
