import ShortStartProofs

/-! The detailed description of a static program implies the short one. This part is about rows of sections, such as constructors. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {first last : Nat} {x : Inputs} {l : Layout}

/-- The sections that `Case.parts` finds have addresses, and none is missing. -/
theorem parts_mem {keep : SystemLink.Contribution → Bool} {ps : List (Nat × Nat)} (ok : c.parts keep = some ps) :
    (∀ i base, (i,base) ∈ ps ↔ i < c.program.atoms.size ∧ c.program.atoms[i]!.data.size ≠ 0 ∧ keep c.program.atoms[i]!.data = true ∧
      c.places.base[(c.program.atoms[i]!.file,c.program.atoms[i]!.data.index)]? = some base) ∧
    (∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → keep c.program.atoms[i]!.data = true → ∃ base, (i,base) ∈ ps) ∧
    (ps.map (·.1)).Nodup := by
  unfold Case.parts at ok
  dsimp only at ok
  obtain ⟨found,all,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have each := mapM_each all
  -- The addresses belong to the sections of the list, in its order.
  have firsts : ∀ {is : List Nat} {ys : List (Nat × Nat)}, (is.mapM fun i => (c.places.base[(c.program.atoms[i]!.file,c.program.atoms[i]!.data.index)]?).map (i,·)) = some ys →
      ys.map (·.1) = is ∧ ∀ y ∈ ys, c.places.base[(c.program.atoms[y.1]!.file,c.program.atoms[y.1]!.data.index)]? = some y.2 := by
    intro is
    induction is with
    | nil => intro ys e; cases e; exact ⟨rfl,nofun⟩
    | cons i is ih =>
      intro ys e
      rw [List.mapM_cons] at e
      obtain ⟨y,here,e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨zs,rest,e⟩ := Option.bind_eq_some_iff.mp e
      cases e
      obtain ⟨b,at_,rfl⟩ := Option.map_eq_some_iff.mp here
      obtain ⟨names,places⟩ := ih rest
      refine ⟨by rw [List.map_cons,names],fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact at_
      · exact places y mem
  obtain ⟨names,places⟩ := firsts all
  have perm := List.mergeSort_perm found fun a b => decide (a.2 ≤ b.2)
  have listed : ∀ i, i ∈ found.map (·.1) ↔ i < c.program.atoms.size ∧ c.program.atoms[i]!.data.size ≠ 0 ∧ keep c.program.atoms[i]!.data = true := by
    intro i
    rw [names,List.mem_filter,List.mem_range]
    simp
  refine ⟨fun i base => ?_,fun i lt some_ yes => ?_,?_⟩
  · rw [perm.mem_iff]
    constructor
    · intro mem
      obtain ⟨a,b,d⟩ := (listed i).mp (List.mem_map.mpr ⟨_,mem,rfl⟩)
      exact ⟨a,b,d,places _ mem⟩
    · rintro ⟨a,b,d,at_⟩
      obtain ⟨⟨i',base'⟩,mem,rfl⟩ := List.mem_map.mp ((listed i).mpr ⟨a,b,d⟩)
      have := places _ mem
      dsimp only at this at_
      rw [this] at at_
      cases at_
      exact mem
  · obtain ⟨⟨i',base'⟩,mem,rfl⟩ := List.mem_map.mp ((listed i).mpr ⟨lt,some_,yes⟩)
    exact ⟨base',perm.mem_iff.mpr mem⟩
  · refine (perm.map _).nodup_iff.mpr ?_
    rw [names]
    exact List.Pairwise.filter _ List.nodup_range

/-- One step of `Case.fills`. -/
def fillStep (c : Case) (at_ : Option Nat) (p : Nat × Nat) : Option Nat := do
  let d := c.data p.1
  guard (p.2 == CoreLink.Layout.alignUp (← at_) d.align)
  return p.2+d.size

theorem fillStep_some {a i base : Nat} : fillStep c (some a) (i,base) = if (base == CoreLink.Layout.alignUp a (c.data i).align) = true then some (base+(c.data i).size) else none := by
  unfold fillStep
  dsimp only [bind,Option.bind]
  by_cases there : (base == CoreLink.Layout.alignUp a (c.data i).align) = true
  · rw [guard_some (u := ()).mpr there,ite_eq_left there]
    rfl
  · rw [show (guard ((base == CoreLink.Layout.alignUp a (c.data i).align) = true) : Option Unit) = none by unfold guard; rw [ite_eq_right there]; rfl,ite_eq_right there]

theorem fillStep_none : ∀ {ps : List (Nat × Nat)}, ps.foldl (fillStep c) none = none
  | [] => rfl
  | _ :: ps => fillStep_none (ps := ps)

/-- Sections that fill a range follow one another. -/
theorem fills_packed {origin : Nat → Nat × Nat} {g : Image} : ∀ {ps : List (Nat × Nat)} {a b : Nat},
    (∀ i base, (i,base) ∈ ps → l.start (origin i) = base ∧ (x.at_ (origin i)).size = (c.data i).size ∧ (c.data i).align = max 1 (x.at_ (origin i)).align) →
    c.fills ps a b = true → Packed x g l false a (ps.map fun p => origin p.1) b := by
  intro ps
  suffices ∀ {a b : Nat},
      (∀ i base, (i,base) ∈ ps → l.start (origin i) = base ∧ (x.at_ (origin i)).size = (c.data i).size ∧ (c.data i).align = max 1 (x.at_ (origin i)).align) →
      ps.foldl (fillStep c) (some a) = some b → Packed x g l false a (ps.map fun p => origin p.1) b from
    fun {a b} known ok => this known (beq_iff_eq.mp ok)
  induction ps with
  | nil => intro a b _ ok; exact Option.some.inj ok
  | cons p ps ih =>
    intro a b known ok
    obtain ⟨i,base⟩ := p
    obtain ⟨start,size,align⟩ := known i base List.mem_cons_self
    rw [List.foldl_cons,fillStep_some] at ok
    split at ok
    · rename_i there
      refine ⟨?_,?_⟩
      · simp only [Bool.false_eq_true,ite_false]
        rw [start,beq_iff_eq.mp there,align]
        unfold CoreLink.Layout.alignUp up
        rw [ite_eq_right (by omega)]
      · rw [start,size]
        exact ih (fun i base mem => known i base (List.mem_cons_of_mem _ mem)) ok
    · rw [fillStep_none] at ok
      cases ok

/-! ## The sections of the inputs -/

/-- Where a section of the Lean linker comes from. -/
abbrev from_ (c : Case) (i : Nat) : Nat × Nat := (c.program.atoms[i]!.file,c.program.atoms[i]!.data.index)

/-- The Lean linker has the sections of the inputs, each once, and storage for COMMON names. This is about the inputs only. -/
structure Same (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) : Prop where
  own : ∀ i < c.program.atoms.size, common (from_ c i) = none → (from_ c i).1 < x.size ∧ (from_ c i).2 < x[(from_ c i).1]!.sections.size ∧
    Contents x[(from_ c i).1]! (from_ c i).2 (c.data i) ∧ Titled x[(from_ c i).1]! (from_ c i).2 c.program.atoms[i]!.data ∧
    (x.at_ (from_ c i)).loaded = true ∧ dropped x (from_ c i).1 (from_ c i).2 = false
  storage : ∀ i < c.program.atoms.size, ∀ name, common (from_ c i) = some name → c.program.atoms[i]!.data.name = ".bss"
  all : ∀ o < x.size, ∀ s < x[o]!.sections.size, (x.at_ (o,s)).loaded = true → (x.at_ (o,s)).size ≠ 0 → dropped x o s = false →
    (x.at_ (o,s)).replaced = false → c.tabled (origin_ c (o,s)) = true → ∃ i < c.program.atoms.size, from_ c i = (o,s) ∧ common (o,s) = none
  once : ∀ i < c.program.atoms.size, ∀ j < c.program.atoms.size, from_ c i = from_ c j → i = j
  /-- The sections of a file keep their order, if they are in tables. -/
  order : ∀ i < c.program.atoms.size, ∀ j < c.program.atoms.size, (from_ c i).1 = (from_ c j).1 → (from_ c i).2 < (from_ c j).2 →
    c.tabled (origin_ c (from_ c i)) = true → c.tabled (origin_ c (from_ c j)) = true → i < j
  /-- Both read the same number behind the name of a constructor. -/
  number : ∀ i < c.program.atoms.size, common (from_ c i) = none → ∀ name ∈ [".init_array",".fini_array",".preinit_array"],
    member x (ascii name) (from_ c i) = true → SystemLink.priority c.program.atoms[i]!.data.name = priority (ascii name) (x.at_ (from_ c i)).name
  /-- The files that the command names itself have a fixed order. -/
  named : ∀ i < c.program.atoms.size, common (from_ c i) = none → x[(from_ c i).1]!.member = false → c.program.named.contains c.program.atoms[i]!.file = true

/-- A row of all sections with some name. `keep` is the choice of the detailed description, and `name` that of the short one. -/
theorem row_of {common : Nat × Nat → Option Name} (ad : Addressed x l c common) (same : Same x c common) {g : Image}
    {keep : SystemLink.Contribution → Bool} {ps : List (Nat × Nat)} (ok : c.parts keep = some ps) {name : Name} {stop : Nat}
    (which : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → (keep c.program.atoms[i]!.data = true ↔
      common (from_ c i) = none ∧ member x name (from_ c i) = true))
    (table : ∀ o < x.size, ∀ s < x[o]!.sections.size, member x name (o,s) = true → c.tabled (origin_ c (o,s)) = true)
    (row : l.row name = ps.map fun p => from_ c p.1) (real : ∀ q, member x name q = true → (x.at_ q).replaced = false)
    (flat : ∀ i base, (i,base) ∈ ps → Case.mergeable (origin_ c (from_ c i)) = false)
    (order : name ∈ families ++ [".init",".fini"].map ascii → (ps.map fun p => from_ c p.1).Pairwise fun p q => ¬Before x name q p)
    (packed : (∀ i base, (i,base) ∈ ps → l.start (from_ c i) = base ∧ (x.at_ (from_ c i)).size = (c.data i).size ∧ (c.data i).align = max 1 (x.at_ (from_ c i)).align) →
      Packed x g l runs (l.first name) (ps.map fun p => from_ c p.1) stop) : Row x g l name runs stop := by
  obtain ⟨mem,every,once⟩ := parts_mem ok
  have own : ∀ i base, (i,base) ∈ ps → i < c.program.atoms.size ∧ common (from_ c i) = none ∧ member x name (from_ c i) = true ∧
      c.places.base[from_ c i]? = some base := by
    intro i base m
    obtain ⟨lt,some_,yes,at_⟩ := (mem i base).mp m
    exact ⟨lt,((which i lt some_).mp yes).1,((which i lt some_).mp yes).2,at_⟩
  unfold Row
  dsimp only
  rw [row]
  refine ⟨?_,?_,?_,order,packed ?_⟩
  · refine List.pairwise_map.mpr ((List.pairwise_map.mp once).imp_of_mem ?_)
    intro p q mp mq ne eq
    exact ne (same.once _ (own _ _ mp).1 _ (own _ _ mq).1 eq)
  · intro o lo s ls is
    have parts_ := is
    unfold member at parts_
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at parts_
    obtain ⟨i,lt,at_,none_⟩ := same.all o lo s ls parts_.1.1.1 parts_.1.1.2 parts_.1.2 (real _ is) (table o lo s ls is)
    have k := (same.own i lt (by rw [at_]; exact none_)).2.2.2.1
    have some_ : c.program.atoms[i]!.data.size ≠ 0 := by
      rw [k.size]
      have := parts_.1.1.2
      rw [← at_] at this
      exact this
    obtain ⟨base,m⟩ := every i lt some_ ((which i lt some_).mpr ⟨by rw [at_]; exact none_,by rw [at_]; exact is⟩)
    exact List.mem_map.mpr ⟨_,m,at_⟩
  · intro q mq
    obtain ⟨⟨i,base⟩,m,rfl⟩ := List.mem_map.mp mq
    obtain ⟨_,none_,is,at_⟩ := own i base m
    have := ad.here _ _ at_
    rw [none_] at this
    exact ⟨is,this.1⟩
  · intro i base m
    obtain ⟨lt,none_,is,at_⟩ := own i base m
    have k := (same.own i lt none_).2.2.1
    exact ⟨by unfold Layout.start; rw [ad.whole _ none_ (flat i base m) _ at_]; rfl,k.size.symm,k.align⟩

/-! ## Constructors -/

/-- A name of the family, with a priority or without. -/
def isNamed (n f : String) : Bool := n == f || n.startsWith (f++".")

theorem isNamed_ascii {n f : String} : isNamed n f = (ascii n == ascii f || (ascii f ++ [46]).isPrefixOf (ascii n)) := by
  unfold isNamed
  rw [show ascii f ++ [46] = ascii (f++".") by rw [ascii_append]; rfl]
  congr 1
  · rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
    exact ⟨fun e => by rw [e],ascii_inj⟩
  · rw [Bool.eq_iff_iff]
    exact ⟨ascii_prefix,prefix_ascii⟩

def outputs : List String := [".text",".rodata",".data.rel.ro",".data",".bss.rel.ro",".bss",".tdata",".tbss",".init_array",
  ".fini_array",".preinit_array",".ctors",".dtors",".gcc_except_table",".ldata",".lbss",".lrodata",".ltext",
  ".sdata",".sbss",".srodata",".ARM.exidx",".ARM.extab"]

theorem isNamed_apart {n f g : String} (apart : (f.toList ++ ['.']).isPrefixOf g.toList = false ∧ (g.toList ++ ['.']).isPrefixOf f.toList = false ∧
    (f.toList ++ ['.']).isPrefixOf (g.toList ++ ['.']) = false ∧ (g.toList ++ ['.']).isPrefixOf (f.toList ++ ['.']) = false) (two : isNamed n g = true) :
    isNamed n f = false := by
  rw [Bool.eq_false_iff]
  intro one
  obtain ⟨a,b,d,e⟩ := apart
  have front : ∀ {f : String}, n.startsWith (f++".") = true → (f.toList ++ ['.']) <+: n.toList := by
    intro f h
    have := String.startsWith_string_iff.mp h
    rwa [String.toList_append] at this
  have no : ∀ {p q : List Char}, p.isPrefixOf q = false → ¬p <+: q := fun h yes => by
    rw [List.isPrefixOf_iff_prefix.mpr yes] at h; cases h
  unfold isNamed at one two
  simp only [Bool.or_eq_true,beq_iff_eq] at one two
  rcases one with rfl | one <;> rcases two with rfl | two
  · exact no d List.prefix_rfl
  · exact no b (front two)
  · exact no a (front one)
  · rcases List.prefix_or_prefix_of_prefix (front one) (front two) with h | h
    · exact no d h
    · exact no e h

/-- Only one family has a name. -/
theorem isNamed_once {n f g : String} (hf : f ∈ [".init_array",".fini_array",".preinit_array",".ctors",".dtors"]) (hg : g ∈ outputs) (one : isNamed n f = true)
    (two : isNamed n g = true) : f = g := by
  have table : ∀ f ∈ [".init_array",".fini_array",".preinit_array",".ctors",".dtors"], ∀ g ∈ outputs, f = g ∨
      (f.toList ++ ['.']).isPrefixOf g.toList = false ∧ (g.toList ++ ['.']).isPrefixOf f.toList = false ∧
      (f.toList ++ ['.']).isPrefixOf (g.toList ++ ['.']) = false ∧ (g.toList ++ ['.']).isPrefixOf (f.toList ++ ['.']) = false := by decide
  rcases table f hf g hg with same | apart
  · exact same
  · rw [isNamed_apart apart two] at one; cases one

theorem outputName_family {n f : String} (hf : f ∈ [".init_array",".fini_array",".preinit_array",".ctors",".dtors"]) (is : isNamed n f = true) :
    SystemLink.outputName n = if f = ".ctors" then ".init_array" else if f = ".dtors" then ".fini_array" else f := by
  have found : outputs.find? (fun g => n == g || n.startsWith (g++".")) = some f := by
    cases e : outputs.find? (fun g => n == g || n.startsWith (g++".")) with
    | none =>
      have := List.find?_eq_none.mp e f ((by decide : ∀ f ∈ [".init_array",".fini_array",".preinit_array",".ctors",".dtors"], f ∈ outputs) f hf)
      exact absurd is this
    | some g => rw [isNamed_once hf (List.mem_of_find?_eq_some e) is (List.find?_some e)]
  unfold SystemLink.outputName
  unfold outputs at found
  dsimp only
  rw [found]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The detailed description's choice of a family of constructors is that of the short one. -/
theorem family_member {name : String} (hf : name ∈ [".init_array",".fini_array",".preinit_array"]) (n : String) :
    SystemLink.outputName n = name ↔ (ascii n == ascii name || (ascii name ++ [46]).isPrefixOf (ascii n) ||
      (older (ascii name)).any fun m => ascii n == m || (m ++ [46]).isPrefixOf (ascii n)) = true := by
  have old : (older (ascii name)).any (fun m => ascii n == m || (m ++ [46]).isPrefixOf (ascii n)) =
      (name == ".init_array" && isNamed n ".ctors" || name == ".fini_array" && isNamed n ".dtors") := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [show older (ascii ".init_array") = some (ascii ".ctors") by decide]
      simp [isNamed_ascii]
    · rw [show older (ascii ".fini_array") = some (ascii ".dtors") by decide]
      simp [isNamed_ascii]
    · rw [show older (ascii ".preinit_array") = none by decide]
      simp
  rw [old,← isNamed_ascii]
  constructor
  · intro out
    -- A family of the list decides the output. Two older names stand for another.
    have table : ∀ f ∈ outputs, ∀ name ∈ [".init_array",".fini_array",".preinit_array"], (match f with
        | ".ctors" => ".init_array" | ".dtors" => ".fini_array" | ".bss.rel.ro" => ".data.rel.ro" | s => s) = name →
        f = name ∨ name = ".init_array" ∧ f = ".ctors" ∨ name = ".fini_array" ∧ f = ".dtors" := by decide
    unfold SystemLink.outputName at out
    dsimp only at out
    cases e : outputs.find? (fun g => n == g || n.startsWith (g++".")) with
    | some f =>
      unfold outputs at e
      rw [e] at out
      have is : isNamed n f = true := List.find?_some e
      rcases table f (List.mem_of_find?_eq_some e) name hf out with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [is]; rfl
      · rw [is]; simp
      · rw [is]; simp
    | none =>
      have no := List.find?_eq_none.mp e
      unfold outputs at e
      rw [e] at out
      dsimp only at out
      -- Names of `.gnu.linkonce` stand for other outputs, and any other name for itself.
      have rest : ∀ b : String, (∃ q ∈ [(".gnu.linkonce.t.",".text"),(".gnu.linkonce.r.",".rodata"),(".gnu.linkonce.d.rel.ro.",".data.rel.ro"),
          (".gnu.linkonce.d.",".data"),(".gnu.linkonce.b.",".bss"),(".gnu.linkonce.td.",".tdata"),(".gnu.linkonce.tb.",".tbss"),
          (".gnu.linkonce.armexidx.",".ARM.exidx"),(".gnu.linkonce.armextab.",".ARM.extab")], b = q.2) → b ∈ outputs := by
        rintro b ⟨q,mem,rfl⟩
        revert q
        decide
      cases found : List.find? (fun (q : String × String) => n.startsWith q.1) [(".gnu.linkonce.t.",".text"),(".gnu.linkonce.r.",".rodata"),(".gnu.linkonce.d.rel.ro.",".data.rel.ro"),
          (".gnu.linkonce.d.",".data"),(".gnu.linkonce.b.",".bss"),(".gnu.linkonce.td.",".tdata"),(".gnu.linkonce.tb.",".tbss"),
          (".gnu.linkonce.armexidx.",".ARM.exidx"),(".gnu.linkonce.armextab.",".ARM.extab")] with
      | some q =>
        rw [found,Option.map_some,Option.getD_some] at out
        have mem := List.mem_of_find?_eq_some found
        have bad : ∀ q ∈ [(".gnu.linkonce.t.",".text"),(".gnu.linkonce.r.",".rodata"),(".gnu.linkonce.d.rel.ro.",".data.rel.ro"),
            (".gnu.linkonce.d.",".data"),(".gnu.linkonce.b.",".bss"),(".gnu.linkonce.td.",".tdata"),(".gnu.linkonce.tb.",".tbss"),
            (".gnu.linkonce.armexidx.",".ARM.exidx"),(".gnu.linkonce.armextab.",".ARM.extab")], ∀ name ∈ [".init_array",".fini_array",".preinit_array"],
            q.2 ≠ name ∧ q.2 ≠ ".ctors" ∧ q.2 ≠ ".dtors" := by decide
        obtain ⟨a,b,d⟩ := bad q mem name hf
        rcases table q.2 (rest _ ⟨q,mem,rfl⟩) name hf out with h | ⟨_,h⟩ | ⟨_,h⟩
        · exact absurd h a
        · exact absurd h b
        · exact absurd h d
      | none =>
        rw [found,Option.map_none,Option.getD_none] at out
        have self : ∀ f ∈ outputs, n ≠ f := fun f mem eq => no f mem (by rw [eq]; simp)
        exfalso
        have out : n = name := by
          split at out
          · exact absurd rfl (self ".ctors" (by decide))
          · exact absurd rfl (self ".dtors" (by decide))
          · exact absurd rfl (self ".bss.rel.ro" (by decide))
          · exact out
        exact self name ((by decide : ∀ f ∈ [".init_array",".fini_array",".preinit_array"], f ∈ outputs) name hf) out
  · intro is
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at is
    rcases is with is | ⟨rfl,is⟩ | ⟨rfl,is⟩
    · rw [outputName_family (f := name) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; rcases hf with h | h | h <;> simp [h]) is]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl <;> rfl
    · rw [outputName_family (f := ".ctors") (by simp) is]
      rfl
    · rw [outputName_family (f := ".dtors") (by simp) is]
      rfl

theorem inTurn_pairs {before : Nat → Nat → Bool} : ∀ {ps : List (Nat × Nat)}, Case.inTurn before ps = true → ps.Pairwise fun p q => before q.1 p.1 = false
  | [], _ => .nil
  | (i,_) :: ps, ok => by
    unfold Case.inTurn at ok
    rw [Bool.and_eq_true] at ok
    refine List.pairwise_cons.mpr ⟨fun q mem => ?_,inTurn_pairs ok.2⟩
    have := List.all_eq_true.mp ok.1 q mem
    simpa using this

/-- What the command decides about two sections, the detailed description decides too. -/
theorem ordered_of {common : Nat × Nat → Option Name} (same : Same x c common) {i j : Nat} (li : i < c.program.atoms.size) (lj : j < c.program.atoms.size)
    (ni : common (from_ c i) = none) (nj : common (from_ c j) = none)
    (before : (from_ c i).1 < (from_ c j).1 ∧ x[(from_ c i).1]!.member = false ∧ x[(from_ c j).1]!.member = false ∨
      (from_ c i).1 = (from_ c j).1 ∧ (from_ c i).2 < (from_ c j).2)
    (ti : c.tabled (origin_ c (from_ c i)) = true) (tj : c.tabled (origin_ c (from_ c j)) = true) : c.ordered i j = true := by
  unfold Case.ordered
  dsimp only
  rcases before with ⟨lt,mi,mj⟩ | ⟨eq,lt⟩
  · have ne : (c.program.atoms[i]!.file == c.program.atoms[j]!.file) = false := by rw [beq_eq_false_iff_ne]; exact Nat.ne_of_lt lt
    rw [ne]
    simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨lt,same.named i li ni mi⟩,same.named j lj nj mj⟩
  · rw [ite_eq_left (beq_iff_eq.mpr eq)]
    exact decide_eq_true (same.order i li j lj eq lt ti tj)

theorem tabled_atom {common : Nat × Nat → Option Name} (same : Same x c common) {name : Name}
    (table : ∀ o < x.size, ∀ s < x[o]!.sections.size, member x name (o,s) = true → c.tabled (origin_ c (o,s)) = true) {i : Nat} (li : i < c.program.atoms.size)
    (ni : common (from_ c i) = none) (is : member x name (from_ c i) = true) : c.tabled (origin_ c (from_ c i)) = true :=
  table _ (same.own i li ni).1 _ (same.own i li ni).2.1 is

/-- The constructors of a family are in a row, in an order that the command allows. -/
theorem family_row {common : Nat × Nat → Option Name} (ad : Addressed x l c common) (same : Same x c common) {g : Image}
    {name : String} (hf : name ∈ [".init_array",".fini_array",".preinit_array"]) {ps : List (Nat × Nat)}
    (table : ∀ o < x.size, ∀ s < x[o]!.sections.size, member x (ascii name) (o,s) = true → c.tabled (origin_ c (o,s)) = true)
    (ok : c.parts (fun d => SystemLink.outputName d.name == name) = some ps) (order : c.constructed ps = true) {a b : Nat} (fills : c.fills ps a b = true)
    (row : l.row (ascii name) = ps.map fun p => from_ c p.1) (start : l.first (ascii name) = a)
    (flat : ∀ i base, (i,base) ∈ ps → Case.mergeable (origin_ c (from_ c i)) = false) : Row x g l (ascii name) false b := by
  have which : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → (((fun d : SystemLink.Contribution => SystemLink.outputName d.name == name) c.program.atoms[i]!.data) = true ↔
      common (from_ c i) = none ∧ member x (ascii name) (from_ c i) = true) := by
    intro i lt some_
    dsimp only
    rw [beq_iff_eq,family_member hf]
    cases own : common (from_ c i) with
    | some n =>
      rw [same.storage i lt n own]
      simp only [reduceCtorEq,false_and,iff_false]
      exact (by decide : ∀ name ∈ [".init_array",".fini_array",".preinit_array"], ¬(ascii ".bss" == ascii name || (ascii name ++ [46]).isPrefixOf (ascii ".bss") ||
        (older (ascii name)).any fun m => ascii ".bss" == m || (m ++ [46]).isPrefixOf (ascii ".bss")) = true) name hf
    | none =>
      obtain ⟨_,_,_,k,loaded,taken⟩ := same.own i lt own
      have size : (x.at_ (from_ c i)).size ≠ 0 := fun e => some_ (k.size.trans e)
      have family : families.contains (ascii name) = true :=
        (by decide : ∀ name ∈ [".init_array",".fini_array",".preinit_array"], families.contains (ascii name) = true) name hf
      unfold member
      dsimp only
      rw [loaded,taken,family,show (x.at_ (from_ c i)).name = ascii c.program.atoms[i]!.data.name from k.name]
      simp [size]
  obtain ⟨mem,_,_⟩ := parts_mem ok
  refine row_of ad same ok which table row ?_ flat (fun _ => ?_) (fun known => by rw [start]; exact fills_packed known fills)
  · intro q is
    rw [Bool.eq_false_iff]
    intro made
    unfold Section.replaced at made
    unfold member at is
    simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at made
    simp only [Bool.and_eq_true] at is
    have is := is.2
    have table : ∀ name ∈ [".init_array",".fini_array",".preinit_array"], ∀ n ∈ [ascii ".note.gnu.property",ascii ".note.gnu.build-id",ascii ".sframe"],
        (n == ascii name || families.contains (ascii name) && (ascii name ++ [46]).isPrefixOf n ||
          (older (ascii name)).any fun m => n == m || (m ++ [46]).isPrefixOf n) = false := by decide
    rcases made with e | e | e <;> rw [← e,table name hf _ (by simp)] at is <;> cases is
  · refine List.pairwise_map.mpr ((inTurn_pairs order).imp_of_mem ?_)
    intro p q mp mq no before
    obtain ⟨lp,sp,yp,_⟩ := (mem p.1 p.2).mp mp
    obtain ⟨lq,sq,yq,_⟩ := (mem q.1 q.2).mp mq
    obtain ⟨np,ip⟩ := (which _ lp sp).mp yp
    obtain ⟨nq,iq⟩ := (which _ lq sq).mp yq
    unfold Before at before
    dsimp only at before no
    rw [← same.number _ lp np name hf ip,← same.number _ lq nq name hf iq,(same.own _ lp np).2.2.2.1.name,(same.own _ lq nq).2.2.2.1.name] at before
    simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne] at no
    rcases before with lt | ⟨eq,names,before⟩
    · exact no.1 lt
    · have := ordered_of same lq lp nq np before (tabled_atom same table lq nq iq) (tabled_atom same table lp np ip)
      rcases no.2 with (h | h) | h
      · exact h eq
      · rcases names with e | e
        · exact h.1 (ascii_inj e)
        · exact h.2 (by omega)
      · rw [this] at h; cases h

/-! ## `.init` and `.fini` -/

theorem idle_same : ∀ (fuel : Nat) (code : List Nat), Case.idle fuel code = idle fuel code
  | _, [] => by unfold Case.idle idle; rfl
  | 0, _ :: _ => rfl
  | fuel+1, a :: code => by
    unfold Case.idle idle
    rw [show Case.idle fuel = idle fuel from funext (idle_same fuel)]
    rfl

/-- What `Case.routines` says about neighbours. -/
def Follow (c : Case) (p q : Nat × Nat) : Prop :=
  let stop := p.2+(c.data p.1).size
  stop ≤ q.2 ∧ ∃ at_, c.near stop (q.2-stop) = some at_ ∧ Case.idle (q.2-stop) ((List.range (q.2-stop)).map fun n => Elf.bytes c.bytes (at_+n)) = true

/-- The pieces of a function lie one after another, with idle code between them. No resolver writes there. -/
theorem runs_packed (h : Fixed c first last) {origin : Nat → Nat × Nat} : ∀ {ps : List (Nat × Nat)} {p : Nat × Nat},
    (∀ i base, (i,base) ∈ p :: ps → l.start (origin i) = base ∧ (x.at_ (origin i)).size = (c.data i).size) →
    (∀ r ∈ (p :: ps).zip ps, Follow c r.1 r.2 ∧ Still c.view (r.1.2+(c.data r.1.1).size) (r.2.2-(r.1.2+(c.data r.1.1).size))) →
    ∃ stop, Packed x (image c) l true (l.start (origin p.1)+(x.at_ (origin p.1)).size) (ps.map fun p => origin p.1) stop := by
  intro ps
  induction ps with
  | nil => intro p _ _; exact ⟨_,rfl⟩
  | cons q ps ih =>
    intro p known pairs
    obtain ⟨⟨le,at_,near,idles⟩,still⟩ := pairs (p,q) (by simp)
    obtain ⟨stop,rest⟩ := ih (p := q) (fun i base mem => known i base (List.mem_cons_of_mem _ mem)) (fun r mem => pairs r (by
      rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ mem))
    obtain ⟨sp,zp⟩ := known p.1 p.2 List.mem_cons_self
    obtain ⟨sq,zq⟩ := known q.1 q.2 (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨stop,?_,rest⟩
    simp only [ite_true]
    rw [sp,sq,zp]
    refine ⟨le,(List.range (q.2-(p.2+(c.data p.1).size))).map fun n => Elf.bytes c.bytes (at_+n),?_,by simp,fun i lt => ?_⟩
    · rw [← idle_same]
      simpa using idles
    · simp only [List.length_map,List.length_range] at lt
      rw [h.byte_there near still lt]
      simp [lt,byte_eq]

/-- The pieces of `.init` or `.fini` form one function. -/
theorem routine_row (h : Fixed c first last) {common : Nat × Nat → Option Name} (ad : Addressed x l c common) (same : Same x c common)
    {name : String} (hf : name ∈ [".init",".fini"]) {ps : List (Nat × Nat)}
    (table : ∀ o < x.size, ∀ s < x[o]!.sections.size, member x (ascii name) (o,s) = true → c.tabled (origin_ c (o,s)) = true)
    (ok : c.parts (fun d => d.name == name) = some ps) (order : Case.inTurn c.ordered ps = true)
    (pairs : ∀ r ∈ ps.zip (ps.drop 1), Follow c r.1 r.2 ∧ Still c.view (r.1.2+(c.data r.1.1).size) (r.2.2-(r.1.2+(c.data r.1.1).size)))
    (row : l.row (ascii name) = ps.map fun p => from_ c p.1) (start : l.first (ascii name) = (ps.head?.map (·.2)).getD 0)
    (flat : ∀ i base, (i,base) ∈ ps → Case.mergeable (origin_ c (from_ c i)) = false) : ∃ stop, Row x (image c) l (ascii name) true stop := by
  have facts : ∀ name ∈ [".init",".fini"], families.contains (ascii name) = false ∧ older (ascii name) = none ∧ (".bss" == name) = false ∧
      (ascii ".note.gnu.property" == ascii name) = false ∧ (ascii ".note.gnu.build-id" == ascii name) = false ∧ (ascii ".sframe" == ascii name) = false := by decide
  obtain ⟨family,old,bss,no1,no2,no3⟩ := facts name hf
  have which : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → (((fun d : SystemLink.Contribution => d.name == name) c.program.atoms[i]!.data) = true ↔
      common (from_ c i) = none ∧ member x (ascii name) (from_ c i) = true) := by
    intro i lt some_
    dsimp only
    cases own : common (from_ c i) with
    | some n => rw [same.storage i lt n own,bss]; simp
    | none =>
      obtain ⟨_,_,_,k,loaded,taken⟩ := same.own i lt own
      have size : (x.at_ (from_ c i)).size ≠ 0 := fun e => some_ (k.size.trans e)
      unfold member
      dsimp only
      rw [loaded,taken,family,old,show (x.at_ (from_ c i)).name = ascii c.program.atoms[i]!.data.name from k.name]
      have : (ascii c.program.atoms[i]!.data.name == ascii name) = (c.program.atoms[i]!.data.name == name) := by
        rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; exact ⟨ascii_inj,fun e => by rw [e]⟩
      simp [size,this]
  obtain ⟨mem,_,_⟩ := parts_mem ok
  have known : ∀ i base, (i,base) ∈ ps → l.start (from_ c i) = base ∧ (x.at_ (from_ c i)).size = (c.data i).size := by
    intro i base m
    obtain ⟨lt,some_,yes,at_⟩ := (mem i base).mp m
    obtain ⟨none_,_⟩ := (which i lt some_).mp yes
    exact ⟨by unfold Layout.start; rw [ad.whole _ none_ (flat i base m) _ at_]; rfl,(same.own i lt none_).2.2.1.size.symm⟩
  obtain ⟨stop,packed⟩ : ∃ stop, Packed x (image c) l true (l.first (ascii name)) (ps.map fun p => from_ c p.1) stop := by
    rw [start]
    cases ps with
    | nil => exact ⟨0,rfl⟩
    | cons p ps =>
      obtain ⟨stop,packed⟩ := runs_packed h (origin := from_ c) known pairs
      refine ⟨stop,?_,packed⟩
      simp only [ite_true]
      rw [(known p.1 p.2 List.mem_cons_self).1]
      exact ⟨Nat.le_refl _,[],by decide,by simp,nofun⟩
  refine ⟨stop,row_of ad same ok which table row ?_ flat (fun _ => ?_) (fun _ => packed)⟩
  · intro q is
    unfold member at is
    simp only [Bool.and_eq_true] at is
    have is := is.2
    rw [family,old] at is
    simp only [Bool.false_and,Bool.or_false,Option.any_none] at is
    rw [Bool.eq_false_iff]
    intro made
    unfold Section.replaced at made
    simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at made
    rcases made with e | e | e
    · rw [← e,no1] at is; cases is
    · rw [← e,no2] at is; cases is
    · rw [← e,no3] at is; cases is
  · refine List.pairwise_map.mpr ((inTurn_pairs order).imp_of_mem ?_)
    intro p q mp mq no before
    obtain ⟨lp,sp,yp,_⟩ := (mem p.1 p.2).mp mp
    obtain ⟨lq,sq,yq,_⟩ := (mem q.1 q.2).mp mq
    obtain ⟨np,ip⟩ := (which _ lp sp).mp yp
    obtain ⟨nq,iq⟩ := (which _ lq sq).mp yq
    -- Without a number, only the order of the command counts.
    have equal : ∀ i < c.program.atoms.size, common (from_ c i) = none → c.program.atoms[i]!.data.name = name → priority (ascii name) (x.at_ (from_ c i)).name = 65536 := by
      intro i lt none_ is
      rw [(same.own i lt none_).2.2.2.1.name,is]
      exact (by decide : ∀ name ∈ [".init",".fini"], priority (ascii name) (ascii name) = 65536) name hf
    unfold Before at before
    dsimp only at before
    rw [equal _ lp np (beq_iff_eq.mp yp),equal _ lq nq (beq_iff_eq.mp yq)] at before
    rcases before with lt | ⟨_,_,before⟩
    · exact absurd lt (Nat.lt_irrefl _)
    · rw [ordered_of same lq lp nq np before (tabled_atom same table lq nq iq) (tabled_atom same table lp np ip)] at no; cases no

/-! ## Sections between `__start_x` and `__stop_x` -/

theorem dropped_start (s : String) : ∃ t, ("__start_"++s).dropPrefix? "__start_" = some t ∧ t.toString = s := by
  cases e : ("__start_"++s).dropPrefix? "__start_" with
  | none =>
    rw [String.dropPrefix?_eq_dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,← String.startsWith_eq_startsWith_toSlice] at e
    have : ("__start_"++s).startsWith "__start_" = true := by
      rw [String.startsWith_string_iff,String.toList_append]
      exact List.prefix_append _ _
    rw [this] at e; cases e
  | some t =>
    refine ⟨t,rfl,?_⟩
    have := String.eq_append_of_dropPrefix?_string_eq_some e
    have := congrArg String.toList this
    simp only [String.toList_append] at this
    exact String.toList_inj.mp (List.append_cancel_left this).symm

/-- Only names that start with a dot share an output section with others. -/
theorem outputName_own {n s : String} (plain : s.toList.head? ≠ some '.') : SystemLink.outputName n = s ↔ n = s := by
  have dots : ∀ g ∈ outputs, g.toList.head? = some '.' := by decide
  have front : ∀ {p : String}, p.toList.head? = some '.' → s.startsWith p = false := by
    intro p dot
    rw [Bool.eq_false_iff]
    intro yes
    obtain ⟨t,e⟩ := String.startsWith_string_iff.mp yes
    rw [← e] at plain
    cases l : p.toList with
    | nil => rw [l] at dot; cases dot
    | cons a as => rw [l] at dot plain; exact plain dot
  let once : List (String × String) := [(".gnu.linkonce.t.",".text"),(".gnu.linkonce.r.",".rodata"),(".gnu.linkonce.d.rel.ro.",".data.rel.ro"),
      (".gnu.linkonce.d.",".data"),(".gnu.linkonce.b.",".bss"),(".gnu.linkonce.td.",".tdata"),(".gnu.linkonce.tb.",".tbss"),
      (".gnu.linkonce.armexidx.",".ARM.exidx"),(".gnu.linkonce.armextab.",".ARM.extab")]
  have onces : ∀ q ∈ once, q.1.toList.head? = some '.' ∧ q.2 ∈ outputs := by decide
  -- The last step only turns names with a dot into others.
  have last : ∀ b : String, (match b with
      | ".ctors" => ".init_array" | ".dtors" => ".fini_array" | ".bss.rel.ro" => ".data.rel.ro" | s => s) = s → b = s := by
    intro b
    split <;> intro h
    · rw [← h] at plain; exact absurd rfl plain
    · rw [← h] at plain; exact absurd rfl plain
    · rw [← h] at plain; exact absurd rfl plain
    · exact h
  constructor
  · intro out
    have base := last _ out
    split at base
    · rename_i f found
      exact absurd (base ▸ dots f (List.mem_of_find?_eq_some found)) plain
    · cases found : once.find? (fun q => n.startsWith q.1) with
      | none =>
        change ((once.find? fun q => n.startsWith q.1).map (·.2)).getD n = s at base
        rw [found] at base
        exact base
      | some q =>
        change ((once.find? fun q => n.startsWith q.1).map (·.2)).getD n = s at base
        rw [found] at base
        exact absurd (base ▸ dots q.2 (onces q (List.mem_of_find?_eq_some found)).2) plain
  · rintro rfl
    have one : outputs.find? (fun g => n == g || n.startsWith (g++".")) = none := by
      refine List.find?_eq_none.mpr fun g mem => ?_
      rw [front (p := g++".") (by
        rw [String.toList_append]
        have := dots g mem
        cases l : g.toList with
        | nil => rw [l] at this; cases this
        | cons a as => rw [l] at this; exact this)]
      simp only [Bool.or_false,beq_iff_eq]
      rintro rfl
      exact plain (dots _ mem)
    have two : once.find? (fun q => n.startsWith q.1) = none :=
      List.find?_eq_none.mpr fun q mem => by rw [front (onces q mem).1]; simp
    unfold SystemLink.outputName
    unfold outputs at one
    dsimp only
    rw [one]
    change (match ((once.find? fun q => n.startsWith q.1).map (·.2)).getD n with
      | ".ctors" => ".init_array" | ".dtors" => ".fini_array" | ".bss.rel.ro" => ".data.rel.ro" | s => s) = n
    rw [two]
    simp only [Option.map_none,Option.getD_none]
    split
    · exact absurd rfl plain
    · exact absurd rfl plain
    · exact absurd rfl plain
    · rfl

/-- All sections with a name lie between the two symbols for it, if the program refers to both. -/
theorem range_row {common : Nat × Nat → Option Name} (ad : Addressed x l c common) (same : Same x c common) (ok : c.ranges = true) {g : Image}
    {s : String} (plain : s.toList.head? ≠ some '.') {a b : Nat} (start : c.places.edge["__start_"++s]? = some a) (stop : c.places.edge["__stop_"++s]? = some b)
    (own : ∃ k moves, c.link.source.index["__start_"++s]? = some k ∧ c.place k = .layout moves)
    (flat : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.name = s → Case.mergeable (c.data i) = false ∧ Case.mergeable (origin_ c (from_ c i)) = false)
    (table : ∀ o < x.size, ∀ n < x[o]!.sections.size, member x (ascii s) (o,n) = true → c.tabled (origin_ c (o,n)) = true)
    (row : ∀ ps, c.parts (fun d => SystemLink.outputName d.name == s) = some ps → l.row (ascii s) = ps.map fun p => from_ c p.1)
    (first_ : l.first (ascii s) = a) : Row x g l (ascii s) false b := by
  have mine := List.all_eq_true.mp ok _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr start)
  obtain ⟨t,drop,text⟩ := dropped_start s
  obtain ⟨k,moves,index,place⟩ := own
  dsimp only at mine
  rw [drop] at mine
  dsimp only at mine
  rw [text,index,stop] at mine
  simp only [Option.all_some,place,Bool.not_true,Bool.false_eq_true,ite_false] at mine
  split at mine
  · rename_i ps q parts_ eq
    cases eq
    obtain ⟨mem,_,_⟩ := parts_mem parts_
    have named : ∀ i base, (i,base) ∈ ps → i < c.program.atoms.size ∧ c.program.atoms[i]!.data.name = s := by
      intro i base m
      obtain ⟨lt,_,yes,_⟩ := (mem i base).mp m
      exact ⟨lt,(outputName_own plain).mp (beq_iff_eq.mp yes)⟩
    have no : (ps.any fun (i,_) => Case.mergeable (c.data i)) = false := by
      rw [List.any_eq_false]
      intro ⟨i,base⟩ m
      dsimp only
      rw [(flat i (named i base m).1 (named i base m).2).1]
      simp
    rw [no,Bool.false_or,Bool.and_eq_true] at mine
    have dotted : ∀ n ∈ families ++ [".init",".fini",".bss",".note.gnu.property",".note.gnu.build-id",".sframe",".ctors",".dtors"].map ascii, n.head? = some 46 := by decide
    have away : ∀ n ∈ families ++ [".init",".fini",".bss",".note.gnu.property",".note.gnu.build-id",".sframe",".ctors",".dtors"].map ascii, ascii s ≠ n := by
      intro n mem e
      have := dotted n mem
      rw [← e] at this
      apply plain
      unfold ascii at this
      cases l : s.toList with
      | nil => rw [l] at this; cases this
      | cons c cs =>
        rw [l] at this
        simp only [List.map_cons,List.head?_cons,Option.some.injEq] at this ⊢
        exact Char.toNat_inj.mp this
    have family : families.contains (ascii s) = false := by
      rw [Bool.eq_false_iff]
      intro yes
      exact away _ (List.mem_append_left _ (List.contains_iff_mem.mp yes)) rfl
    have old : older (ascii s) = none := by
      unfold older
      rw [ite_eq_right (away _ (by decide)),ite_eq_right (away _ (by decide))]
    refine row_of ad same parts_ (fun i lt some_ => ?_) table (row ps parts_) ?_ (fun i base m => (flat i (named i base m).1 (named i base m).2).2) ?_
      (fun known => by rw [first_]; exact fills_packed known mine.1)
    · rw [beq_iff_eq,outputName_own plain]
      cases own : common (from_ c i) with
      | some n =>
        rw [same.storage i lt n own]
        simp only [reduceCtorEq,false_and,iff_false]
        rintro rfl
        exact plain rfl
      | none =>
        obtain ⟨_,_,_,k,loaded,taken⟩ := same.own i lt own
        have size : (x.at_ (from_ c i)).size ≠ 0 := fun e => some_ (k.size.trans e)
        unfold member
        dsimp only
        rw [loaded,taken,family,old,show (x.at_ (from_ c i)).name = ascii c.program.atoms[i]!.data.name from k.name]
        have : (ascii c.program.atoms[i]!.data.name = ascii s) ↔ c.program.atoms[i]!.data.name = s := ⟨ascii_inj,fun e => by rw [e]⟩
        simp [size,this]
    · intro q is
      unfold member at is
      simp only [Bool.and_eq_true] at is
      have is := is.2
      rw [family,old] at is
      simp only [Bool.false_and,Bool.or_false,Option.any_none,beq_iff_eq] at is
      rw [Bool.eq_false_iff]
      intro made
      unfold Section.replaced at made
      simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at made
      rcases made with e | e | e <;> exact away _ (by decide) (is.symm.trans e.symm)
    · intro special
      exfalso
      refine away (ascii s) ?_ rfl
      rcases List.mem_append.mp special with m | m
      · exact List.mem_append_left _ m
      · refine List.mem_append_right _ ?_
        simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
        rcases m with m | m <;> simp [m]
  · rename_i eq; cases eq
  · cases mine

end Short
