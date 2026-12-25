import ShortPlaceProofs

/-! The names that the linker defines, and the tables between them. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {common : Nat × Nat → Option Name} {changed : Nat → Nat → Nat → Option Nat}

/-- How far a program can be from the addresses of its file. -/
def Fit (c : Case) (β : Nat) : Prop := (c.view.kind = 2 → β = 0) ∧ β ≤ 2^46 ∧ 2^21 ∣ β

theorem fit_zero : Fit c 0 := ⟨fun _ => rfl,Nat.zero_le _,Nat.dvd_zero _⟩

/-- What the checker tests for a program without a loader, as far as the proof needs it. -/
structure Checked (c : Case) : Prop where
  alone : ∀ β, Fit c β → Alone c β
  movable : c.movable = true
  bounds : Bounded c
  -- The detailed description.
  sections : c.sections = true
  listed : c.listed = true
  apart : c.apart = true
  required : c.required = true
  enters : c.enters = true
  constructors : c.startsAndStops = true
  routines : c.routines = true
  ranges : c.ranges = true
  edges : c.edges = true
  slots : c.slots = true
  unwinds : c.unwinds = true
  guarded : c.guarded = true
  headers : c.headers = true
  pages : c.pages = true
  -- The conditions of `ShortConditions`.
  calm : Calm c
  once : Once c
  tidy : c.tidy = true
  entered : c.entered = true
  stems : c.stems = true
  referring : c.referring = true
  recording : c.recording = true
  replacing : c.replacing = true
  requested : c.requested = true
  entries : c.entries = true
  titled : c.titled = true
  flat : c.flat = true
  complete : c.complete = true
  lined : c.lined = true
  paired : c.paired = true
  untouched : c.untouched = true
  marked : c.marked = true

theorem row_at (n : String) : (layoutOf x c common changed).row (ascii n) = (partsOf c n).map fun p => from_ c p.1 := by
  show ((spelled (ascii n)).map _).getD [] = _
  rw [spelled_ascii]
  rfl

theorem first_at (n : String) : (layoutOf x c common changed).first (ascii n) = startOf c n := by
  show ((spelled (ascii n)).map _).getD 0 = _
  rw [spelled_ascii]
  rfl

/-- Neighbours are in order, so all are. -/
theorem adjacent {α : Type} {r : α → α → Bool} (trans_ : ∀ a b d, r a b = true → r b d = true → r a d = true) : ∀ {xs : List α},
    ((xs.zip (xs.drop 1)).all fun p => r p.1 p.2) = true → xs.Pairwise fun s t => r s t = true
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | s :: t :: xs, ok => by
    simp only [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at ok
    have rest := adjacent (xs := t :: xs) trans_ (by simpa using ok.2)
    refine List.pairwise_cons.mpr ⟨fun u mem => ?_,rest⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ok.1
    · exact trans_ _ _ _ ok.1 ((List.pairwise_cons.mp rest).1 u mem)

theorem member_parts {name : Name} {q : Nat × Nat} (is : member x name q = true) : (x.at_ q).loaded = true ∧ (x.at_ q).size ≠ 0 ∧ dropped x q.1 q.2 = false ∧
    ((x.at_ q).name == name || families.contains name && (name ++ [46]).isPrefixOf (x.at_ q).name ||
      (older name).any fun n => (x.at_ q).name == n || (n ++ [46]).isPrefixOf (x.at_ q).name) = true := by
  unfold member at is
  simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at is
  exact ⟨is.1.1.1,is.1.1.2,is.1.2,is.2⟩

theorem family_known : ∀ name ∈ [".init_array",".fini_array",".preinit_array"], families.contains (ascii name) = true := by decide

/-- A constructor has a name of the family, for both descriptions. -/
theorem family_output {name : String} (hf : name ∈ [".init_array",".fini_array",".preinit_array"]) {n : String} {q : Nat × Nat} (called : (x.at_ q).name = ascii n)
    (is : member x (ascii name) q = true) : SystemLink.outputName n = name := by
  have := (member_parts is).2.2.2
  rw [called,family_known name hf,Bool.true_and] at this
  exact (family_member hf n).mpr this

theorem tabled_family (src : Sources x c common) {name : String} (hf : name ∈ [".init_array",".fini_array",".preinit_array"]) :
    ∀ o < x.size, ∀ s < x[o]!.sections.size, member x (ascii name) (o,s) = true → c.tabled (origin_ c (o,s)) = true := by
  intro o lo s ls is
  have called : (x.at_ (o,s)).name = ascii (origin_ c (o,s)).name := (src.at_ (q := (o,s)) lo ls).name.symm
  have out := family_output hf called is
  have names := (member_parts is).2.2.2
  rw [called] at names
  unfold Case.tabled
  generalize (origin_ c (o,s)) = d at *
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  have starts : ∀ {f : String}, (ascii d.name == ascii f || (ascii f ++ [46]).isPrefixOf (ascii d.name)) = true → d.name = f ∨ d.name.startsWith (f++".") = true := by
    intro f yes
    rcases Bool.or_eq_true_iff.mp yes with e | e
    · exact .inl (ascii_inj (beq_iff_eq.mp e))
    · exact .inr (prefix_ascii (by rw [ascii_append]; exact e))
  have short : ∀ {f : String}, d.name = f ∨ d.name.startsWith (f++".") = true → d.name.startsWith f = true := by
    rintro f (e | e)
    · rw [e,String.startsWith_string_iff]; exact List.prefix_rfl
    · rw [String.startsWith_string_iff] at e ⊢
      rw [String.toList_append] at e
      exact (List.prefix_append _ _).trans e
  rcases hf with rfl | rfl | rfl
  · rw [show families.contains (ascii ".init_array") = true by decide,show older (ascii ".init_array") = some (ascii ".ctors") by decide,Bool.true_and,Option.any_some] at names
    unfold SystemLink.Live.implicit
    rcases Bool.or_eq_true_iff.mp names with e | e
    · simp [short (starts e)]
    · rcases starts e with e | e
      · simp [e]
      · rw [show ".ctors"++"." = ".ctors." by decide] at e; simp [e]
  · rw [show families.contains (ascii ".fini_array") = true by decide,show older (ascii ".fini_array") = some (ascii ".dtors") by decide,Bool.true_and,Option.any_some] at names
    unfold SystemLink.Live.implicit
    rcases Bool.or_eq_true_iff.mp names with e | e
    · simp [short (starts e)]
    · rcases starts e with e | e
      · simp [e]
      · rw [show ".dtors"++"." = ".dtors." by decide] at e; simp [e]
  · rw [out]; simp

theorem tabled_routine (src : Sources x c common) {name : String} (hf : name ∈ [".init",".fini"]) :
    ∀ o < x.size, ∀ s < x[o]!.sections.size, member x (ascii name) (o,s) = true → c.tabled (origin_ c (o,s)) = true := by
  intro o lo s ls is
  have called : (x.at_ (o,s)).name = ascii (origin_ c (o,s)).name := (src.at_ (q := (o,s)) lo ls).name.symm
  have names := (member_parts is).2.2.2
  obtain ⟨a,b⟩ := (by decide : ∀ name ∈ [".init",".fini"], families.contains (ascii name) = false ∧ older (ascii name) = none) name hf
  rw [called,a,b] at names
  simp only [Bool.false_and,Bool.or_false,Option.any_none] at names
  unfold Case.tabled SystemLink.Live.implicit
  rw [ascii_inj (beq_iff_eq.mp names)]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> simp

/-- The facts about the inputs that the tables need. -/
theorem same_of (src : Sources x c common) (k : Checked c)
    (members : ∀ i < c.program.atoms.size, common (from_ c i) = none → x[(from_ c i).1]!.member = false → c.program.named.contains c.program.atoms[i]!.file = true) : Same x c common := by
  have lined := k.lined
  unfold Case.lined at lined
  dsimp only at lined
  simp only [Bool.and_eq_true] at lined
  obtain ⟨⟨_,sorted⟩,numbers⟩ := lined
  have order := adjacent (r := fun (a b : SystemLink.Atom) => decide (a.file < b.file) || a.file == b.file && decide (a.data.index < b.data.index)) (fun a b d ab bd => by
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ab bd ⊢
    omega) sorted
  rw [List.pairwise_filter,List.pairwise_iff_getElem] at order
  have atom : ∀ i (lt : i < c.program.atoms.size), c.program.atoms.toList[i]'(by simpa using lt) = c.program.atoms[i]! := fun i lt => by
    rw [getElem!_pos _ i lt]; rfl
  refine ⟨src.own,fun i li n own => (src.storage i li n own).1,?_,fun i li j lj => atom_once k.complete li lj,?_,?_,members⟩
  · intro o lo s ls h3 some_ h4 own tabled
    obtain ⟨i,li,e⟩ := complete_atom src k.complete (q := (o,s)) lo ls h3 h4 own (.inl ⟨some_,tabled⟩)
    exact ⟨i,li,e,src.plain _ lo⟩
  · intro i li j lj file index ti tj
    apply Classical.byContradiction
    intro no
    have ne : i ≠ j := fun e => by subst e; exact Nat.lt_irrefl _ index
    have := order j i (by simpa using lj) (by simpa using li) (by omega) (by rw [atom j lj]; exact tj) (by rw [atom i li]; exact ti)
    rw [atom j lj,atom i li] at this
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at this
    dsimp only at file index
    omega
  · intro i li own name hf is
    obtain ⟨h1,h2,_,kd,_,_⟩ := src.own i li own
    have tabled := tabled_family src hf _ h1 _ h2 is
    have mem : c.program.atoms[i]! ∈ c.program.atoms.toList.filter fun a => c.tabled c.link.source.files[a.file]!.sections[a.data.index]! :=
      List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (by rw [getElem!_pos _ i li]; exact Array.getElem_mem li),tabled⟩
    have mine := List.all_eq_true.mp (List.all_eq_true.mp numbers _ mem) name (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; exact hf)
    rw [family_output hf kd.name is] at mine
    simp only [bne_self_eq_false,Bool.false_or,beq_iff_eq] at mine
    rw [mine,show (x.at_ (from_ c i)).name = _ from kd.name]
    rfl

/-- The sections in tables are in one piece. -/
theorem lined_flat (src : Sources x c common) (k : Checked c) {i : Nat} (li : i < c.program.atoms.size) (own : common (from_ c i) = none)
    (tabled : c.tabled (origin_ c (from_ c i)) = true) : Case.mergeable (c.data i) = false ∧ Case.mergeable (origin_ c (from_ c i)) = false := by
  have lined := k.lined
  unfold Case.lined at lined
  dsimp only at lined
  simp only [Bool.and_eq_true] at lined
  have mine := List.all_eq_true.mp lined.1.1 c.program.atoms[i]! (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (by rw [getElem!_pos _ i li]; exact Array.getElem_mem li),tabled⟩)
  obtain ⟨h1,h2,kd,ka,h3,_⟩ := src.own i li own
  have flat : (x.at_ (from_ c i)).merges = false := by
    unfold Section.merges
    rw [← ka.flags]
    simpa [Case.mergeable] using mine
  refine ⟨?_,by rw [← src.merges h1 h2 h3]; exact flat⟩
  unfold Case.mergeable
  rw [kd.flags]
  exact flat

/-- The rows that the parts of a table are for have only sections of the inputs. -/
theorem parts_own (src : Sources x c common) {keep : SystemLink.Contribution → Bool} (away : ∀ d : SystemLink.Contribution, d.name = ".bss" → keep d = false) {ps : List (Nat × Nat)}
    (ok : c.parts keep = some ps) {i base : Nat} (mem : (i,base) ∈ ps) : i < c.program.atoms.size ∧ common (from_ c i) = none ∧ c.program.atoms[i]!.data.size ≠ 0 ∧
      keep c.program.atoms[i]!.data = true := by
  obtain ⟨li,some_,yes,_⟩ := ((parts_mem ok).1 i base).mp mem
  refine ⟨li,?_,some_,yes⟩
  cases own : common (from_ c i) with
  | none => rfl
  | some n => rw [away _ (src.storage i li n own).1] at yes; cases yes

theorem routine_there (src : Sources x c common) (k : Checked c) (fit : Fit c β) (same : Same x c common) {name : String} (hf : name ∈ [".init",".fini"]) :
    ∃ stop, Row x (image c β) (layoutOf x c common changed) (ascii name) true stop := by
  have ad := addressed (changed := changed) src k.flat k.complete k.listed k.entries k.bounds
  have mine : ∃ tag symbol, (name,tag,symbol) ∈ [(".init",12,c.options.init),(".fini",13,c.options.fini)] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨_,_,List.mem_cons_self⟩
    · exact ⟨_,_,List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨tag,symbol,mem⟩ := mine
  have ok := List.all_eq_true.mp k.routines _ mem
  dsimp only at ok
  split at ok
  · cases ok
  rename_i ps parts
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨order,follow⟩,_⟩ := ok
  have special : name = ".init" ∨ name = ".fini" := by simpa using hf
  have here : partsOf c name = ps := by
    unfold partsOf
    rw [ite_eq_left special,parts]
    rfl
  have quiet := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k.untouched).1 name hf
  rw [parts,Option.all_some] at quiet
  refine routine_row (k.alone β fit) ad same hf (tabled_routine src hf) parts order ?_ (by rw [row_at,here]) (by rw [first_at]; unfold startOf; rw [ite_eq_left special,here]) ?_
  · intro r mr
    have one := List.all_eq_true.mp follow r mr
    have two := List.all_eq_true.mp quiet r mr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at one two
    obtain ⟨p,near,idle⟩ := any_some one.2
    exact ⟨⟨one.1,p,near,idle⟩,(k.alone β fit).still two⟩
  · intro i base mem
    have away : ∀ d : SystemLink.Contribution, d.name = ".bss" → (d.name == name) = false := by
      intro d e
      rw [e]
      exact (by decide : ∀ name ∈ [".init",".fini"], (".bss" == name) = false) name hf
    obtain ⟨li,own,some_,yes⟩ := parts_own src away parts mem
    obtain ⟨h1,h2,_,kd,h3,h4⟩ := src.own i li own
    refine (lined_flat src k li own (tabled_routine src hf _ h1 _ h2 ?_)).2
    unfold member
    have name_ : (x.at_ (from_ c i)).name = ascii name := by
      rw [show (x.at_ (from_ c i)).name = _ from kd.name,beq_iff_eq.mp yes]
    have size : ((x.at_ (from_ c i)).size != 0) = true := by
      rw [bne_iff_ne,← kd.size]; exact some_
    dsimp only
    rw [h3,h4,size,name_]
    simp

/-- One of the pairs of names around a family of constructors. -/
theorem family_there (src : Sources x c common) (k : Checked c) (same : Same x c common) {name start stop : String}
    (which : (name,start,stop) ∈ [(".preinit_array","__preinit_array_start","__preinit_array_end"),(".init_array","__init_array_start","__init_array_end"),
      (".fini_array","__fini_array_start","__fini_array_end")]) {end_ : Bool} {a : Nat} (at_ : c.places.edge[if end_ then stop else start]? = some a) :
    ∃ b, Row x (image c β) (layoutOf x c common changed) (ascii name) false b ∧ some a = some (if end_ then b else (layoutOf x c common changed).first (ascii name)) := by
  have ad := addressed (changed := changed) src k.flat k.complete k.listed k.entries k.bounds
  have hf : name ∈ [".init_array",".fini_array",".preinit_array"] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which ⊢
    rcases which with h | h | h <;> simp [h.1]
  obtain ⟨f,t1,t2,mem,names⟩ : ∃ f t1 t2, (f,t1,t2) ∈ Case.arrays ∧ "."++f = name ∧ s!"__{f}_start" = start ∧ s!"__{f}_end" = stop := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
    rcases which with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨"preinit_array",32,33,by decide,by decide,by decide,by decide⟩
    · exact ⟨"init_array",25,27,by decide,by decide,by decide,by decide⟩
    · exact ⟨"fini_array",26,28,by decide,by decide,by decide,by decide⟩
  obtain ⟨n0,n1,n2⟩ := names
  -- Both ends have an address.
  have both : c.places.edge.contains start = c.places.edge.contains stop := by
    have ends := (Bool.and_eq_true_iff.mp k.paired).1
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at ends
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
    rcases which with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact ends.1
    · exact ends.2.1
    · exact ends.2.2
  obtain ⟨p,q,hp,hq,which_⟩ : ∃ p q, c.places.edge[start]? = some p ∧ c.places.edge[stop]? = some q ∧ a = if end_ then q else p := by
    have some_ : ∀ {n : String}, c.places.edge.contains n = true → ∃ b, c.places.edge[n]? = some b := fun yes => by
      rw [← Std.HashMap.isSome_getElem?_eq_contains] at yes
      exact Option.isSome_iff_exists.mp yes
    have has : ∀ {n : String} {b : Nat}, c.places.edge[n]? = some b → c.places.edge.contains n = true := fun e => by
      rw [← Std.HashMap.isSome_getElem?_eq_contains,e]; rfl
    cases end_ with
    | false => obtain ⟨q,hq⟩ := some_ (both ▸ has at_); exact ⟨a,q,at_,hq,rfl⟩
    | true => obtain ⟨p,hp⟩ := some_ (both.symm ▸ has at_); exact ⟨p,a,hp,at_,rfl⟩
  have ok := List.all_eq_true.mp k.constructors _ mem
  dsimp only at ok
  rw [n0,n1,n2,hp,hq] at ok
  split at ok
  · cases ok
  rename_i ps parts
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨order,_⟩,fills⟩ := ok
  have away : ∀ d : SystemLink.Contribution, d.name = ".bss" → (SystemLink.outputName d.name == name) = false := by
    intro d e
    rw [e]
    exact (by decide : ∀ name ∈ [".init_array",".fini_array",".preinit_array"], (SystemLink.outputName ".bss" == name) = false) name hf
  have plain : ¬(name = ".init" ∨ name = ".fini") := (by decide : ∀ name ∈ [".init_array",".fini_array",".preinit_array"], ¬(name = ".init" ∨ name = ".fini")) name hf
  have here : partsOf c name = ps := by
    unfold partsOf
    rw [ite_eq_right plain,parts]
    rfl
  have begin_ : (layoutOf x c common changed).first (ascii name) = p := by
    rw [first_at]
    unfold startOf
    rw [ite_eq_right plain]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
    rcases which with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> simp [hp]
  refine ⟨q,family_row ad same hf (tabled_family src hf) parts order fills (by rw [row_at,here]) begin_ ?_,by rw [which_,begin_]⟩
  intro i base mem
  obtain ⟨li,own,some_,yes⟩ := parts_own src away parts mem
  obtain ⟨h1,h2,_,kd,h3,h4⟩ := src.own i li own
  refine (lined_flat src k li own (tabled_family src hf _ h1 _ h2 ?_)).2
  unfold member
  have size : ((x.at_ (from_ c i)).size != 0) = true := by
    rw [bne_iff_ne,← kd.size]; exact some_
  have named := (family_member hf c.program.atoms[i]!.data.name).mp (beq_iff_eq.mp yes)
  dsimp only
  rw [h3,h4,size,show (x.at_ (from_ c i)).name = _ from kd.name,family_known name hf]
  simpa using named

/-- The two names around all sections with a name. -/
theorem range_there (src : Sources x c common) (k : Checked c) (same : Same x c common) {s : String} {end_ : Bool} {a : Nat}
    (at_ : c.places.edge[(if end_ then "__stop_" else "__start_")++s]? = some a) (bound : SystemLink.Live.Graph.bounds ((if end_ then "__stop_" else "__start_")++s) = some s) :
    ∃ b, Row x (image c β) (layoutOf x c common changed) (ascii s) false b ∧ some a = some (if end_ then b else (layoutOf x c common changed).first (ascii s)) := by
  have ad := addressed (changed := changed) src k.flat k.complete k.listed k.entries k.bounds
  have ends := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k.paired).2 _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr at_)
  dsimp only at ends
  rw [bound,Option.all_some] at ends
  simp only [Bool.and_eq_true] at ends
  obtain ⟨⟨⟨plain,here⟩,there⟩,own⟩ := ends
  have some_ : ∀ {n : String}, c.places.edge.contains n = true → ∃ b, c.places.edge[n]? = some b := fun yes => by
    rw [← Std.HashMap.isSome_getElem?_eq_contains] at yes
    exact Option.isSome_iff_exists.mp yes
  obtain ⟨p,hp⟩ := some_ here
  obtain ⟨q,hq⟩ := some_ there
  have dotless : s.toList.head? ≠ some '.' := by
    intro e
    unfold SystemLink.Resolved.identifier at plain
    cases l : s.toList with
    | nil => rw [l] at e; cases e
    | cons a as =>
      rw [l] at e plain
      cases e
      simp at plain
  have tabled : ∀ {n : String}, n = s → (c.places.edge.contains ("__start_"++n) || c.places.edge.contains ("__stop_"++n)) = true := by
    rintro _ rfl; rw [here]; rfl
  have table : ∀ o < x.size, ∀ n < x[o]!.sections.size, member x (ascii s) (o,n) = true → c.tabled (origin_ c (o,n)) = true := by
    intro o lo n ln is
    have called : (x.at_ (o,n)).name = ascii (origin_ c (o,n)).name := (src.at_ (q := (o,n)) lo ln).name.symm
    have family : families.contains (ascii s) = false := by
      rw [Bool.eq_false_iff]
      intro yes
      have := (by decide : ∀ n ∈ families, n.head? = some 46) _ (List.contains_iff_mem.mp yes)
      apply dotless
      unfold ascii at this
      cases l : s.toList with
      | nil => rw [l] at this; cases this
      | cons c cs =>
        rw [l] at this
        simp only [List.map_cons,List.head?_cons,Option.some.injEq] at this ⊢
        exact Char.toNat_inj.mp this
    have old : older (ascii s) = none := by
      unfold older
      have no : ∀ f ∈ [".init_array",".fini_array"], ascii s ≠ ascii f := by
        intro f mf e
        apply dotless
        rw [ascii_inj e]
        exact (by decide : ∀ f ∈ [".init_array",".fini_array"], f.toList.head? = some '.') f mf
      rw [ite_eq_right (no _ (by simp)),ite_eq_right (no _ (by simp))]
    have names := (member_parts is).2.2.2
    rw [called,family,old] at names
    simp only [Bool.false_and,Bool.or_false,Option.any_none,beq_iff_eq] at names
    unfold Case.tabled
    rw [Bool.or_assoc,tabled (ascii_inj names),Bool.or_true]
  have flat : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.name = s → Case.mergeable (c.data i) = false ∧ Case.mergeable (origin_ c (from_ c i)) = false := by
    intro i li named
    cases own : common (from_ c i) with
    | some n =>
      have := (src.storage i li n own).1
      rw [named] at this
      rw [this] at dotless
      exact absurd rfl dotless
    | none =>
      obtain ⟨h1,h2,_,kd,h3,h4⟩ := src.own i li own
      refine lined_flat src k li own ?_
      have : (origin_ c (from_ c i)).name = s := ascii_inj ((src.at_ h1 h2).name.trans (kd.name.trans (by rw [named])))
      unfold Case.tabled
      rw [Bool.or_assoc,tabled this,Bool.or_true]
  have ordinary : ¬(s = ".init" ∨ s = ".fini") := by
    rintro (rfl | rfl) <;> exact dotless rfl
  have other : ∀ f ∈ [".preinit_array",".init_array",".fini_array"], ¬s = f := by
    rintro f mf rfl
    exact dotless ((by decide : ∀ f ∈ [".preinit_array",".init_array",".fini_array"], f.toList.head? = some '.') s mf)
  have begin_ : (layoutOf x c common changed).first (ascii s) = p := by
    rw [first_at]
    unfold startOf
    rw [ite_eq_right ordinary,ite_eq_right (other _ (by simp)),ite_eq_right (other _ (by simp)),ite_eq_right (other _ (by simp)),hp]
    rfl
  obtain ⟨key,index,place⟩ := any_some own
  refine ⟨q,range_row ad same k.ranges dotless hp hq ⟨key,?_⟩ flat table ?_ begin_,?_⟩
  · split at place
    · rename_i moves e; exact ⟨moves,index,e⟩
    · cases place
  · intro ps parts
    rw [row_at]
    unfold partsOf
    rw [ite_eq_right ordinary,parts]
    rfl
  · cases end_ with
    | false => exact at_.symm.trans (hp.trans (congrArg some begin_.symm))
    | true => exact at_.symm.trans hq

/-- The alignments allow every address that the program can have. -/
theorem rounds (src : Sources x c common) (k : Checked c) (fit : Fit c β) : ∀ q ∈ (layoutOf x c common changed).kept, max 1 (x.at_ q).align ∣ β := by
  intro q mq
  by_cases two : c.view.kind = 2
  · rw [fit.1 two]; exact Nat.dvd_zero _
  obtain ⟨h1,h2,h3,_⟩ := mem_kept.mp mq
  have ok := k.movable
  unfold Case.movable at ok
  simp only [Bool.or_eq_true,beq_iff_eq,two,false_or,Bool.and_eq_true] at ok
  have inside : q.1 < c.link.source.files.size := Nat.lt_of_lt_of_le h1 src.small
  have count := (src.objects q.1 h1).sections.1
  have mine := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp ok.1.1.1.2 c.link.source.files[q.1]! (by rw [getElem!_pos _ q.1 inside]; exact Array.getElem_mem inside))
    (origin_ c q) (by show c.link.source.files[q.1]!.sections[q.2]! ∈ _; rw [getElem!_pos c.link.source.files[q.1]!.sections q.2 (by omega)]; exact Array.getElem_mem (by omega))
  have same := src.at_ h1 h2
  rw [same.loaded,h3] at mine
  simp only [Bool.not_true,Bool.false_or,beq_iff_eq] at mine
  have : max 1 (origin_ c q).align = max 1 (x.at_ q).align := by rw [same.align]; omega
  rw [← this]
  exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero mine) fit.2.2

theorem common_rounds (k : Checked c) (fit : Fit c β) {i base : Nat} (mem : (i,base) ∈ c.present) : max 1 (c.data i).align ∣ β := by
  by_cases two : c.view.kind = 2
  · rw [fit.1 two]; exact Nat.dvd_zero _
  have ok := k.movable
  unfold Case.movable at ok
  simp only [Bool.or_eq_true,beq_iff_eq,two,false_or,Bool.and_eq_true] at ok
  have := List.all_eq_true.mp ok.1.1.2 _ mem
  simp only [beq_iff_eq] at this
  exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero this) fit.2.2

end Short
