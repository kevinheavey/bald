import SystemLinkLive

/-! What section collection keeps. `Kept` says when a section is needed, in
terms of the inputs alone, and the output has exactly these sections, unchanged
and in input order. A frame description stays exactly with its code. -/
namespace SystemLink
open Std
open CoreLink (bind_ok)

/-- A successful map has one result for each entry, in order. -/
theorem mapM_exact {α β : Type} {f : α → Result β} {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y) ∧
      ∀ g : β → α, (∀ x y, f x = .ok y → g y = x) → ys.map g = xs := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := bind_ok.mp ok
    obtain ⟨zs,more,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨a,b,c⟩ := ih more
    refine ⟨?_,?_,fun g h => by rw [List.map_cons,h x y one,c g h]⟩
    · simp only [List.mem_cons,forall_eq_or_imp,exists_eq_or_imp]
      exact ⟨.inl one,fun z hz => .inr (a z hz)⟩
    · simp only [List.mem_cons,forall_eq_or_imp,exists_eq_or_imp]
      exact ⟨.inl one,fun z hz => .inr (b z hz)⟩

private theorem mapM_map {α β : Type} {f : α → Result β} {xs : List α} {ys : List β} (d : β) (ok : xs.mapM f = .ok ys) :
    ys = xs.map fun x => (f x).toOption.getD d := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := bind_ok.mp ok
    obtain ⟨zs,more,ok⟩ := bind_ok.mp ok
    cases ok
    rw [List.map_cons,← ih more,one]; rfl

private theorem picked_sublist {α β γ : Type} (k : α → Option β) (g : α → γ) (xs : List α) :
    ((xs.filterMap fun x => (k x).map (g x,·)).map (·.1)).Sublist (xs.map g) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    cases h : k x with
    | none => simpa [h] using ih.cons _
    | some b => simpa [h] using ih

namespace Live

theorem mem_gather [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ] {rows : List (κ × List ν)} {k : κ} {y : ν} :
    y ∈ (gather rows).getD k [] ↔ ∃ xs, (k,xs) ∈ rows ∧ y ∈ xs := by
  have all : ∀ (rows : List (κ × List ν)) (m : HashMap κ (List ν)),
      y ∈ (rows.foldl (fun m (k,xs) => m.insert k (xs ++ m.getD k [])) m).getD k [] ↔ y ∈ m.getD k [] ∨ ∃ xs, (k,xs) ∈ rows ∧ y ∈ xs := by
    intro rows
    induction rows with
    | nil => simp
    | cons r rows ih =>
      intro m
      rw [List.foldl_cons,ih,HashMap.getD_insert]
      by_cases e : r.1 = k
      · subst e
        simp only [beq_self_eq_true,ite_true,List.mem_append,List.mem_cons]
        constructor
        · rintro ((a | a) | ⟨xs,a,b⟩)
          · exact .inr ⟨r.2,.inl rfl,a⟩
          · exact .inl a
          · exact .inr ⟨xs,.inr a,b⟩
        · rintro (a | ⟨xs,a | a,b⟩)
          · exact .inl (.inr a)
          · exact .inl (.inl ((congrArg Prod.snd a : xs = r.2) ▸ b))
          · exact .inr ⟨xs,a,b⟩
      · simp only [beq_iff_eq,e,ite_false,List.mem_cons]
        constructor
        · rintro (a | ⟨xs,a,b⟩)
          · exact .inl a
          · exact .inr ⟨xs,.inr a,b⟩
        · rintro (a | ⟨xs,a | a,b⟩)
          · exact .inl a
          · exact absurd (by rw [← a]) e
          · exact .inr ⟨xs,a,b⟩
  unfold gather
  rw [all]
  simp

/-! ## One number for each section -/

variable (r : Resolved)

/-- The section exists. -/
def Place (f n : Nat) : Prop := f < r.files.size ∧ n < (r.files[f]!).sections.size

theorem mem_places {f n : Nat} : (f,n) ∈ places r ↔ Place r f n := by
  simp only [places,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,Place]
  exact ⟨fun ⟨g,hg,m,hm,a,b⟩ => by subst a b; exact ⟨hg,hm⟩,fun ⟨a,b⟩ => ⟨f,a,n,b,rfl,rfl⟩⟩

private def rows (ss : List Nat) : List (Nat × Nat) := ss.zipIdx.flatMap fun (s,f) => (List.range s).map (f,·)
private def starts (ss : List Nat) : Array Nat × Nat := ss.foldl (fun (out,n) s => (out.push n,n+s)) (#[],0)

private theorem rows_at (ss : List Nat) :
    (rows ss).length = (starts ss).2 ∧ (starts ss).1.size = ss.length ∧
      ∀ f n, (_ : f < ss.length) → n < ss[f] → (rows ss)[(starts ss).1[f]!+n]? = some (f,n) := by
  suffices ∀ rs : List Nat, (rows rs.reverse).length = (starts rs.reverse).2 ∧ (starts rs.reverse).1.size = rs.reverse.length ∧
      ∀ f n, (_ : f < rs.reverse.length) → n < rs.reverse[f] → (rows rs.reverse)[(starts rs.reverse).1[f]!+n]? = some (f,n) by
    simpa using this ss.reverse
  intro rs
  induction rs with
  | nil => simp [rows,starts]
  | cons s rs ih =>
    obtain ⟨len,size,at_⟩ := ih
    have a : rows (rs.reverse++[s]) = rows rs.reverse ++ (List.range s).map (rs.reverse.length,·) := by simp [rows,List.zipIdx_append]
    have b : starts (rs.reverse++[s]) = ((starts rs.reverse).1.push (starts rs.reverse).2,(starts rs.reverse).2+s) := by
      simp [starts,List.foldl_append]
    rw [List.reverse_cons,a,b]
    refine ⟨by simp [len],by simp [size],fun f n hf hn => ?_⟩
    by_cases last : f = rs.reverse.length
    · subst last
      rw [List.getElem_append_right (Nat.le_refl _)] at hn
      simp only [Nat.sub_self,List.getElem_cons_zero] at hn
      have : ((starts rs.reverse).1.push (starts rs.reverse).2)[rs.reverse.length]! = (starts rs.reverse).2 := by
        rw [← size]; simp
      rw [this,List.getElem?_append_right (by omega),← len,Nat.add_sub_cancel_left]
      simp [hn]
    · have lt : f < rs.reverse.length := by
        rw [List.length_append,List.length_singleton] at hf; omega
      rw [List.getElem_append_left lt] at hn
      have : ((starts rs.reverse).1.push (starts rs.reverse).2)[f]! = (starts rs.reverse).1[f]! := by
        have lt : f < (starts rs.reverse).1.size := by omega
        rw [getElem!_pos _ f (by simp; omega),getElem!_pos _ f lt,Array.getElem_push_lt lt]
      have found := at_ f n lt hn
      rw [this,List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
      exact found

private theorem places_rows : places r = rows (r.files.toList.map (·.sections.size)) := by
  unfold places rows
  apply List.ext_getElem?
  intro i
  congr 1
  rw [List.zipIdx_eq_zip_range']
  have : (List.range r.files.size) = List.range' 0 (r.files.toList.map (·.sections.size)).length := by simp [List.range_eq_range']
  rw [this]
  generalize hs : r.files.toList.map (·.sections.size) = ss
  have at_ : ∀ f, f < ss.length → (r.files[f]!).sections.size = ss[f]! := fun f lt => by
    subst hs
    simp only [List.length_map,Array.length_toList] at lt
    simp [getElem!_pos,lt]
  clear hs this
  have go : ∀ (rest before : List Nat), ss = before++rest →
      (List.range' before.length rest.length).flatMap (fun f => (List.range (r.files[f]!).sections.size).map (f,·)) =
        (rest.zip (List.range' before.length rest.length)).flatMap fun (s,f) => (List.range s).map (f,·) := by
    intro rest
    induction rest with
    | nil => intro _ _; rfl
    | cons s rest ih =>
      intro before eq
      have here := at_ before.length (by rw [eq]; simp)
      have : ss[before.length]! = s := by rw [eq]; simp
      have next := ih (before++[s]) (by simp [eq])
      rw [List.length_append,List.length_singleton] at next
      simp only [List.length_cons,List.range'_succ,List.zip_cons_cons,List.flatMap_cons,here,this,next]
  simpa using go ss [] rfl

variable {r} {l : Linkage} {lld : Bool} {ps : List Piece}

private theorem bases_starts (l : Linkage) (lld : Bool) (ps : List Piece) :
    (Graph.make l lld ps).bases = (starts (l.source.files.toList.map (·.sections.size))).1 := by
  unfold Graph.make starts
  simp only [← Array.foldl_toList,List.foldl_map]

private theorem origin_eq (l : Linkage) (lld : Bool) (ps : List Piece) : (Graph.make l lld ps).origin = (places l.source).toArray := rfl

private theorem link_eq (l : Linkage) (lld : Bool) (ps : List Piece) : (Graph.make l lld ps).link = l := rfl

/-- The numbers count the sections one after another. -/
theorem number_origin {f n : Nat} (at_ : Place l.source f n) :
    (Graph.make l lld ps).origin[(Graph.make l lld ps).number f n]? = some (f,n) := by
  rw [origin_eq,Graph.number,bases_starts,List.getElem?_toArray,places_rows]
  have lt : f < (l.source.files.toList.map (·.sections.size)).length := by simpa using at_.1
  exact (rows_at _).2.2 f n lt (by simpa [getElem!_pos,at_.1] using at_.2)

theorem number_injective {f n g m : Nat} (a : Place l.source f n) (b : Place l.source g m)
    (eq : (Graph.make l lld ps).number f n = (Graph.make l lld ps).number g m) : f = g ∧ n = m := by
  have x := number_origin (lld := lld) (ps := ps) a
  rw [eq,number_origin b] at x
  simp only [Option.some.injEq,Prod.mk.injEq] at x
  exact ⟨x.1.symm,x.2.symm⟩

/-! ## What is needed -/

/-- The section with this file and index. -/
abbrev at' (r : Resolved) (f n : Nat) : Contribution := r.files[f]!.sections[n]!

/-- A section that lives or dies by itself, unlike unwind records. -/
def Ordinary (r : Resolved) (f n : Nat) : Prop := Place r f n ∧ candidate r f n = true ∧ Frames.named (at' r f n) = false

/-- A symbol of the file `f` leads to a section: the one that defines it, or
all those that `__start_X` and `__stop_X` enclose. -/
inductive Names (l : Linkage) (lld : Bool) (f s : Nat) : Nat → Nat → Prop
  | inside {g m v : Nat} (at_ : l.place (l.key f s) = .inside g m v) (there : Place l.source g m) : Names l lld f s g m
  | bound {g m : Nat} {moves : Bool} {name : String} (at_ : l.place (l.key f s) = .layout moves)
      (split : Graph.bounds (l.name (l.key f s)) = some name) (there : Ordinary l.source g m) (same : (at' l.source g m).name = name)
      (plain : Resolved.identifier name = true) (own : lld = true → (at' l.source g m).flags &&& 0x80 = 0) : Names l lld f s g m

/-- Either symbol of a relocation leads there. -/
def Leads (l : Linkage) (lld : Bool) (f : Nat) (r : Reloc) (g m : Nat) : Prop :=
  Names l lld f r.symbol g m ∨ ∃ s, r.less = some s ∧ Names l lld f s g m

/-- A frame description in the section `n` of the file `f`, with the CIE that it names. -/
structure Describes (l : Linkage) (f n : Nat) (pc : Reloc) (all : List Reloc) : Prop where
  there : Place l.source f n ∧ candidate l.source f n = true ∧ Frames.named (at' l.source f n) = true
  record : ∃ rs r c, Frames.records (at' l.source f n) l.source.machine = .ok rs ∧ r ∈ rs ∧ r.cie = some c ∧
    r.relocs.find? (·.offset == r.start+8) = some pc ∧
    all = r.relocs.toList ++ (((rs.find? (·.start == c)).map (·.relocs)).getD #[]).toList

/-- The sections that the output needs. -/
inductive Kept (l : Linkage) (lld : Bool) (kept : List Key) (pinned : Nat → Contribution → Bool) : Nat → Nat → Prop
  /-- The command names a symbol there. -/
  | root {k : Key} {f n v : Nat} (mem : k ∈ kept) (at_ : l.place k = .inside f n v) (there : Place l.source f n) : Kept l lld kept pinned f n
  /-- The loader or startup code runs it, or a script keeps it. -/
  | own {f n : Nat} (there : Ordinary l.source f n) (why : implicit (at' l.source f n) = true ∨ pinned f (at' l.source f n) = true) :
      Kept l lld kept pinned f n
  /-- A needed section refers to it. -/
  | reference {f n g m : Nat} {r : Reloc} (from_ : Kept l lld kept pinned f n) (mem : r ∈ (at' l.source f n).relocs)
      (to : Leads l lld f r g m) : Kept l lld kept pinned g m
  /-- Its group has a needed member. -/
  | group {f n m : Nat} {ns : List Nat} (from_ : Kept l lld kept pinned f n) (mem : ns ∈ (l.source.files[f]!).groups) (one : n ∈ ns)
      (other : m ∈ ns) (there : Place l.source f m) : Kept l lld kept pinned f m
  /-- It describes a needed section, by SHF_LINK_ORDER. -/
  | linked {f n m : Nat} (from_ : Kept l lld kept pinned f n) (there : Ordinary l.source f m)
      (flag : (at' l.source f m).flags &&& 0x80 ≠ 0) (to : (at' l.source f m).link = n) : Kept l lld kept pinned f m
  /-- The unwind records of needed code refer to it. -/
  | frame {f n h i g m : Nat} {pc r : Reloc} {all : List Reloc} (from_ : Kept l lld kept pinned f n) (record : Describes l h i pc all)
      (code : Leads l lld h pc f n) (mem : r ∈ all) (to : Leads l lld h r g m) : Kept l lld kept pinned g m

/-- The pieces are the candidates in input order, with their records. -/
theorem pieces_exact (ok : pieces l = .ok ps) :
    ps.map (fun p => (p.file,p.index)) = (places l.source).filter (fun (f,n) => candidate l.source f n) ∧
      ∀ p ∈ ps, p.data = at' l.source p.file p.index ∧
        (if Frames.named p.data then Frames.records p.data l.source.machine = .ok p.records ∧ ∀ r ∈ p.records, Frames.within p.data r = true else p.records = #[]) := by
  obtain ⟨a,_,c⟩ := mapM_exact ok
  have inv : ∀ (x : Nat × Nat) (y : Piece), piece l x = .ok y → y.file = x.1 ∧ y.index = x.2 ∧ y.data = at' l.source x.1 x.2 ∧
        (if Frames.named y.data then Frames.records y.data l.source.machine = .ok y.records ∧ ∀ r ∈ y.records, Frames.within y.data r = true else y.records = #[]) := by
    intro x y ok
    unfold piece at ok
    dsimp only at ok
    split at ok
    · rename_i n
      split at ok
      · rename_i rs read
        split at ok
        · rename_i fits; cases ok; exact ⟨rfl,rfl,rfl,by rw [ite_eq_left n]; exact ⟨read,fun r hr => Array.all_eq_true'.mp fits r hr⟩⟩
        · cases ok
      · cases ok
    · rename_i n; cases ok; exact ⟨rfl,rfl,rfl,by rw [ite_eq_right n]⟩
  refine ⟨c _ fun x y ok => ?_,fun p hp => ?_⟩
  · obtain ⟨a,b,_⟩ := inv x y ok; exact Prod.ext a b
  · obtain ⟨x,_,ok⟩ := a p hp
    obtain ⟨a,b,c,d⟩ := inv x p ok
    exact ⟨by rw [a,b]; exact c,d⟩

theorem mem_pieces (ok : pieces l = .ok ps) {f n : Nat} :
    (∃ p ∈ ps, p.file = f ∧ p.index = n) ↔ Place l.source f n ∧ candidate l.source f n = true := by
  have eq := (pieces_exact ok).1
  have : (f,n) ∈ ps.map (fun p => (p.file,p.index)) ↔ Place l.source f n ∧ candidate l.source f n = true := by
    rw [eq,List.mem_filter,mem_places]
  rw [← this]
  simp

theorem candidate_place {f n : Nat} (h : candidate r f n = true) : Place r f n := by
  have small : ∀ (cs : Array Contribution), (cs[n]!).alloc = true → n < cs.size := fun cs a => by
    by_cases lt : n < cs.size
    · exact lt
    · rw [getElem!_neg _ n lt] at a; cases a
  simp only [candidate,Bool.and_eq_true] at h
  by_cases f_ : f < r.files.size
  · exact ⟨f_,small _ h.1.1⟩
  · have := small _ h.1.1
    rw [getElem!_neg r.files f f_] at this
    cases this

section
variable (l lld ps)
private abbrev graph := Graph.make l lld ps

private theorem mem_here {f n y : Nat} : y ∈ (graph l lld ps).here f n ↔ Place l.source f n ∧ y = (graph l lld ps).number f n := by
  unfold Graph.here
  rw [link_eq]
  by_cases h : Place l.source f n
  · have : (decide (f < l.source.files.size) && decide (n < (l.source.files[f]!).sections.size)) = true := by
      unfold Place at h; simpa using h
    simp [this,h]
  · have : (decide (f < l.source.files.size) && decide (n < (l.source.files[f]!).sections.size)) = false := by
      unfold Place at h; simpa using h
    simp [this,h]

private theorem ordinary_iff (ok : pieces l = .ok ps) (P : Piece → Prop) :
    (∃ p ∈ ps.filter (fun p => !Frames.named p.data), P p) ↔ ∃ f n, Ordinary l.source f n ∧ P ⟨f,n,at' l.source f n,#[]⟩ := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨hp,named⟩ := List.mem_filter.mp hp
    obtain ⟨data,records⟩ := (pieces_exact ok).2 p hp
    obtain ⟨place,cand⟩ := (mem_pieces ok).mp ⟨p,hp,rfl,rfl⟩
    have named : Frames.named p.data = false := by simpa using named
    refine ⟨p.file,p.index,⟨place,cand,data ▸ named⟩,?_⟩
    rw [named] at records
    simp only [Bool.false_eq_true,ite_false] at records
    rw [← data,← records]; exact h
  · rintro ⟨f,n,⟨place,cand,named⟩,h⟩
    obtain ⟨p,hp,rfl,rfl⟩ := (mem_pieces ok).mpr ⟨place,cand⟩
    obtain ⟨data,records⟩ := (pieces_exact ok).2 p hp
    rw [data,named] at records
    simp only [Bool.false_eq_true,ite_false] at records
    refine ⟨p,List.mem_filter.mpr ⟨hp,by rw [data,named]; rfl⟩,?_⟩
    rw [← data,← records] at h; exact h

private theorem mem_target (ok : pieces l = .ok ps) {f s y : Nat} :
    y ∈ (graph l lld ps).target f s ↔ ∃ g m, Names l lld f s g m ∧ y = (graph l lld ps).number g m := by
  unfold Graph.target
  rw [link_eq]
  cases at_ : l.place (l.key f s) with
  | inside g m v =>
    simp only [at_,mem_here]
    constructor
    · rintro ⟨a,b⟩; exact ⟨g,m,.inside at_ a,b⟩
    · rintro ⟨g',m',n,b⟩
      cases n with
      | inside at2 a => rw [at_] at at2; cases at2; exact ⟨a,b⟩
      | bound at2 => rw [at_] at at2; cases at2
  | missing | absolute | shared =>
    simp only [at_,List.not_mem_nil,false_iff]
    rintro ⟨g',m',n,b⟩
    cases n with
    | inside at2 _ => rw [at_] at at2; cases at2
    | bound at2 => rw [at_] at at2; cases at2
  | layout moves =>
    simp only [at_]
    cases split : Graph.bounds (l.name (l.key f s)) with
    | none =>
      simp only [Option.bind_none,Option.getD_none,List.not_mem_nil,false_iff]
      rintro ⟨g',m',n,b⟩
      cases n with
      | inside at2 _ => rw [at_] at at2; cases at2
      | bound _ split2 => rw [split] at split2; cases split2
    | some name =>
      rw [Option.bind_some,← HashMap.getD_eq_getD_getElem?]
      have : (graph l lld ps).bounded = gather ((ps.filter fun p => !Frames.named p.data).filterMap fun p =>
        if Resolved.identifier p.data.name && !(lld && p.data.flags &&& 0x80 != 0) then
          some (p.data.name,[(graph l lld ps).number p.file p.index]) else none) := rfl
      rw [this,mem_gather]
      have flat : (∃ xs, (name,xs) ∈ ((ps.filter fun p => !Frames.named p.data).filterMap fun p =>
          if Resolved.identifier p.data.name && !(lld && p.data.flags &&& 0x80 != 0) then
            some (p.data.name,[(graph l lld ps).number p.file p.index]) else none) ∧ y ∈ xs) ↔
          ∃ p ∈ ps.filter (fun p => !Frames.named p.data), p.data.name = name ∧ Resolved.identifier name = true ∧
            (lld = true → p.data.flags &&& 0x80 = 0) ∧ y = (graph l lld ps).number p.file p.index := by
        constructor
        · rintro ⟨xs,mem,hy⟩
          obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp mem
          split at e
          · rename_i c; cases e
            simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,bne_eq_false_iff_eq] at c
            exact ⟨p,hp,rfl,c.1,fun h => c.2.resolve_left (by simp [h]),List.mem_singleton.mp hy⟩
          · cases e
        · rintro ⟨p,hp,rfl,plain,own,rfl⟩
          have c : (Resolved.identifier p.data.name && !(lld && p.data.flags &&& 0x80 != 0)) = true := by
            simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,bne_eq_false_iff_eq]
            exact ⟨plain,by cases lld <;> simp_all⟩
          exact ⟨_,List.mem_filterMap.mpr ⟨p,hp,ite_eq_left c⟩,List.mem_singleton_self _⟩
      rw [flat,ordinary_iff l ps ok fun p => p.data.name = name ∧ Resolved.identifier name = true ∧
        (lld = true → p.data.flags &&& 0x80 = 0) ∧ y = (graph l lld ps).number p.file p.index]
      constructor
      · rintro ⟨g,m,o,a,b,c,d⟩; exact ⟨g,m,.bound at_ split o a b c,d⟩
      · rintro ⟨g,m,n,d⟩
        cases n with
        | inside at2 _ => rw [at_] at at2; cases at2
        | bound at2 split2 o a b c =>
          rw [split] at split2; cases split2
          exact ⟨g,m,o,a,b,c,d⟩

private theorem mem_targets (ok : pieces l = .ok ps) {f y : Nat} {r : Reloc} :
    y ∈ (graph l lld ps).targets f r ↔ ∃ g m, Leads l lld f r g m ∧ y = (graph l lld ps).number g m := by
  unfold Graph.targets Leads
  rw [List.mem_append,mem_target l lld ps ok]
  cases r.less with
  | none => simp
  | some s =>
    simp only [Option.elim_some,mem_target l lld ps ok,Option.some.injEq,exists_eq_left']
    constructor
    · rintro (⟨g,m,a,b⟩ | ⟨g,m,a,b⟩)
      · exact ⟨g,m,.inl a,b⟩
      · exact ⟨g,m,.inr a,b⟩
    · rintro ⟨g,m,a | a,b⟩
      · exact .inl ⟨g,m,a,b⟩
      · exact .inr ⟨g,m,a,b⟩
/-- Sections that live together: a group, or a section and one that describes it. -/
private inductive Partner (l : Linkage) (f n : Nat) : Nat → Prop
  | group {m : Nat} {ns : List Nat} (mem : ns ∈ (l.source.files[f]!).groups) (one : n ∈ ns) (other : m ∈ ns) (there : Place l.source f m) :
      Partner l f n m
  | linked {m : Nat} (there : Ordinary l.source f m) (flag : (at' l.source f m).flags &&& 0x80 ≠ 0) (to : (at' l.source f m).link = n) :
      Partner l f n m

private theorem mem_partners (ok : pieces l = .ok ps) {f n y : Nat} (at_ : Place l.source f n) :
    y ∈ (graph l lld ps).partners.getD ((graph l lld ps).number f n) [] ↔ ∃ m, Partner l f n m ∧ Place l.source f m ∧ y = (graph l lld ps).number f m := by
  have : (graph l lld ps).partners = gather (((ps.filter fun p => !Frames.named p.data).filterMap fun p =>
      if p.data.flags &&& 0x80 != 0 && p.data.link < (l.source.files[p.file]!).sections.size then
        some ((graph l lld ps).number p.file p.data.link,[(graph l lld ps).number p.file p.index]) else none) ++
      (List.range l.source.files.size).flatMap fun f => (l.source.files[f]!).groups.flatMap fun m =>
        (m.filter (· < (l.source.files[f]!).sections.size)).map fun n =>
          ((graph l lld ps).number f n,(m.filter (· < (l.source.files[f]!).sections.size)).map ((graph l lld ps).number f))) := rfl
  rw [this,mem_gather]
  constructor
  · rintro ⟨xs,mem,hy⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp mem
      split at e
      · rename_i c
        simp only [Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨num,rfl⟩ := e
        simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at c
        obtain ⟨g,m,o,flag,small,num,eq⟩ := (ordinary_iff l ps ok fun p => p.data.flags &&& 0x80 ≠ 0 ∧ p.data.link < (l.source.files[p.file]!).sections.size ∧
          (graph l lld ps).number p.file p.data.link = (graph l lld ps).number f n ∧ y = (graph l lld ps).number p.file p.index).mp
            ⟨p,hp,c.1,c.2,num,List.mem_singleton.mp hy⟩
        obtain ⟨rfl,link⟩ := number_injective ⟨o.1.1,small⟩ at_ num
        exact ⟨m,.linked o flag link,o.1,eq⟩
      · cases e
    · simp only [List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq] at mem
      obtain ⟨g,hg,ns,hns,m,⟨hm,small⟩,num,rfl⟩ := mem
      obtain ⟨rfl,rfl⟩ := number_injective ⟨hg,small⟩ at_ num
      simp only [List.mem_map,List.mem_filter,decide_eq_true_eq] at hy
      obtain ⟨k,⟨hk,small⟩,rfl⟩ := hy
      exact ⟨k,.group hns hm hk ⟨hg,small⟩,⟨hg,small⟩,rfl⟩
  · rintro ⟨m,part,there,rfl⟩
    cases part with
    | group mem one other =>
      rename_i ns _
      refine ⟨(ns.filter (· < (l.source.files[f]!).sections.size)).map ((graph l lld ps).number f),List.mem_append_right _ ?_,?_⟩
      · exact List.mem_flatMap.mpr ⟨f,List.mem_range.mpr at_.1,List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr
          ⟨n,List.mem_filter.mpr ⟨one,by simpa using at_.2⟩,rfl⟩⟩⟩
      · exact List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨other,by simpa using there.2⟩,rfl⟩
    | linked o flag to =>
      obtain ⟨p,hp,a,b,c,d⟩ := (ordinary_iff l ps ok fun p => p.data.flags &&& 0x80 ≠ 0 ∧ p.data.link = n ∧ p.file = f ∧ p.index = m).mpr
        ⟨f,m,o,flag,to,rfl,rfl⟩
      refine ⟨[(graph l lld ps).number f m],List.mem_append_left _ (List.mem_filterMap.mpr ⟨p,hp,?_⟩),List.mem_singleton_self _⟩
      have small := at_.2
      rw [ite_eq_left (by rw [b,c]; simp [a,small]),b,c,d]

private theorem mem_frames (ok : pieces l = .ok ps) {x : Nat} {q : Nat × Reloc} :
    q ∈ (graph l lld ps).frames.getD x [] ↔ ∃ h i pc all g m, Describes l h i pc all ∧ Leads l lld h pc g m ∧ x = (graph l lld ps).number g m ∧
      q.1 = h ∧ q.2 ∈ all := by
  have : (graph l lld ps).frames = gather (ps.flatMap fun p => p.records.toList.flatMap fun r =>
    match r.cie, r.relocs.find? (·.offset == r.start+8) with
    | some at_, some pc => ((graph l lld ps).targets p.file pc).map
        (·,(r.relocs ++ ((p.records.find? (·.start == at_)).map (·.relocs)).getD #[]).toList.map (p.file,·))
    | _, _ => []) := rfl
  rw [this,mem_gather]
  simp only [List.mem_flatMap,Array.mem_toList_iff]
  constructor
  · rintro ⟨xs,⟨p,hp,r,hr,mem⟩,hq⟩
    split at mem
    · rename_i c pc hc hpc
      simp only [List.mem_map,Prod.mk.injEq,mem_targets l lld ps ok] at mem
      obtain ⟨_,⟨g,m,lead,rfl⟩,rfl,rfl⟩ := mem
      obtain ⟨rel,hrel,rfl⟩ := List.mem_map.mp hq
      obtain ⟨data,records⟩ := (pieces_exact ok).2 p hp
      obtain ⟨place,cand⟩ := (mem_pieces ok).mp ⟨p,hp,rfl,rfl⟩
      have named : Frames.named p.data = true := by
        by_cases n : Frames.named p.data = true
        · exact n
        · rw [ite_eq_right n] at records; rw [records] at hr; simp at hr
      rw [ite_eq_left named] at records
      exact ⟨p.file,p.index,pc,_,g,m,⟨⟨place,cand,data ▸ named⟩,p.records,r,c,data ▸ records.1,hr,hc,hpc,rfl⟩,lead,rfl,rfl,by simpa using hrel⟩
    · cases mem
  · rintro ⟨h,i,pc,all,g,m,⟨⟨place,cand,named⟩,rs,r,c,read,hr,hc,hpc,rfl⟩,lead,rfl,a,b⟩
    obtain ⟨p,hp,rfl,rfl⟩ := (mem_pieces ok).mpr ⟨place,cand⟩
    obtain ⟨data,records⟩ := (pieces_exact ok).2 p hp
    rw [data,ite_eq_left named,read] at records
    cases records.1
    refine ⟨(r.relocs ++ ((p.records.find? (·.start == c)).map (·.relocs)).getD #[]).toList.map (p.file,·),⟨p,hp,r,hr,?_⟩,?_⟩
    · rw [hc,hpc]
      exact List.mem_map.mpr ⟨_,(mem_targets l lld ps ok).mpr ⟨g,m,lead,rfl⟩,rfl⟩
    · refine List.mem_map.mpr ⟨q.2,by simpa using b,?_⟩
      rw [← a]

variable (kept : List Key) (pinned : Nat → Contribution → Bool)

private theorem mem_roots (ok : pieces l = .ok ps) {y : Nat} :
    y ∈ (graph l lld ps).roots kept pinned ps ↔ (∃ k ∈ kept, ∃ f n v, l.place k = .inside f n v ∧ Place l.source f n ∧ y = (graph l lld ps).number f n) ∨
      ∃ f n, Ordinary l.source f n ∧ (implicit (at' l.source f n) = true ∨ pinned f (at' l.source f n) = true) ∧ y = (graph l lld ps).number f n := by
  unfold Graph.roots
  rw [List.mem_append,link_eq]
  refine or_congr ?_ ?_
  · simp only [List.mem_flatMap]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    cases l.place k with
    | inside g m v =>
      simp only [mem_here,Place.inside.injEq]
      exact ⟨fun h => ⟨g,m,v,⟨rfl,rfl,rfl⟩,h⟩,fun ⟨_,_,_,⟨a,b,_⟩,h⟩ => by subst a b; exact h⟩
    | _ => simp
  · have split : (ps.filter fun p => !Frames.named p.data && (implicit p.data || pinned p.file p.data)) =
        (ps.filter fun p => !Frames.named p.data).filter fun p => implicit p.data || pinned p.file p.data := by
      rw [List.filter_filter]; congr 1; funext p; rw [Bool.and_comm]
    rw [split,List.mem_map]
    have := ordinary_iff l ps ok fun p => (implicit p.data = true ∨ pinned p.file p.data = true) ∧ y = (graph l lld ps).number p.file p.index
    refine Iff.trans ?_ this
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨hp,c⟩ := List.mem_filter.mp hp
      exact ⟨p,hp,by simpa using c,rfl⟩
    · rintro ⟨p,hp,c,rfl⟩
      exact ⟨p,List.mem_filter.mpr ⟨hp,by simpa using c⟩,rfl⟩

private theorem mem_next (ok : pieces l = .ok ps) {f n y : Nat} (at_ : Place l.source f n) :
    y ∈ (graph l lld ps).next ((graph l lld ps).number f n) ↔
      (∃ r ∈ (at' l.source f n).relocs, ∃ g m, Leads l lld f r g m ∧ y = (graph l lld ps).number g m) ∨
      (∃ m, Partner l f n m ∧ Place l.source f m ∧ y = (graph l lld ps).number f m) ∨
      ∃ h i pc all, Describes l h i pc all ∧ Leads l lld h pc f n ∧ ∃ r ∈ all, ∃ g m, Leads l lld h r g m ∧ y = (graph l lld ps).number g m := by
  unfold Graph.next
  have origin : (graph l lld ps).origin[(graph l lld ps).number f n]! = (f,n) := by
    rw [getElem!_def,number_origin at_]
  rw [origin,link_eq]
  simp only [List.mem_append,List.mem_flatMap,Array.mem_toList_iff,mem_targets l lld ps ok,or_assoc,mem_partners l lld ps ok at_]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨q,hq,g,m,lead,rfl⟩
    obtain ⟨h,i,pc,all,g',m',desc,code,num,a,b⟩ := (mem_frames l lld ps ok).mp hq
    have there : Place l.source g' m' := by
      rcases code with n | ⟨_,_,n⟩ <;> cases n <;> first | assumption | exact ‹Ordinary _ _ _›.1
    obtain ⟨rfl,rfl⟩ := number_injective at_ there num
    exact ⟨h,i,pc,all,desc,code,q.2,b,g,m,a ▸ lead,rfl⟩
  · rintro ⟨h,i,pc,all,desc,code,r,hr,g,m,lead,rfl⟩
    exact ⟨(h,r),(mem_frames l lld ps ok).mpr ⟨h,i,pc,all,f,n,desc,code,rfl,rfl,hr⟩,g,m,lead,rfl⟩
end

theorem Names.there {f s g m : Nat} (h : Names l lld f s g m) : Place l.source g m := by
  cases h with
  | inside _ t => exact t
  | bound _ _ t => exact t.1

theorem Leads.there {f g m : Nat} {r : Reloc} (h : Leads l lld f r g m) : Place l.source g m := by
  rcases h with h | ⟨_,_,h⟩ <;> exact h.there

theorem Kept.there {kept : List Key} {pinned : Nat → Contribution → Bool} {f n : Nat} (h : Kept l lld kept pinned f n) : Place l.source f n := by
  cases h with
  | root _ _ t => exact t
  | own t => exact t.1
  | reference _ _ t => exact t.there
  | group _ _ _ _ t => exact t
  | linked _ t => exact t.1
  | frame _ _ _ _ t => exact t.there

/-- Marking from the roots finds exactly what is needed. -/
theorem kept_exact {kept : List Key} {pinned : Nat → Contribution → Bool} (ok : pieces l = .ok ps) {f n : Nat} (at_ : Place l.source f n) :
    let g := Graph.make l lld ps
    (CoreLink.Live.needed g.origin.size g.next (g.roots kept pinned ps)).toArray[g.number f n]! = true ↔ Kept l lld kept pinned f n := by
  intro g
  have small : ∀ {f n}, Place l.source f n → g.number f n < g.origin.size := fun at_ =>
    (Array.getElem?_eq_some_iff.mp (number_origin at_)).1
  have lt := small at_
  have : (CoreLink.Live.needed g.origin.size g.next (g.roots kept pinned ps)).toArray[g.number f n]! =
      (CoreLink.Live.needed g.origin.size g.next (g.roots kept pinned ps))[g.number f n] := by
    rw [getElem!_pos _ _ (by simpa using lt)]; rfl
  rw [this,CoreLink.Live.needed_exact lt]
  constructor
  · intro h
    have all : ∀ x, CoreLink.Live.Needed g.origin.size g.next (g.roots kept pinned ps) x →
        ∃ f n, x = g.number f n ∧ Kept l lld kept pinned f n := by
      intro x h
      induction h with
      | root mem =>
        rcases (mem_roots l lld ps kept pinned ok).mp mem with ⟨k,hk,f,n,v,a,b,rfl⟩ | ⟨f,n,o,why,rfl⟩
        · exact ⟨f,n,rfl,.root hk a b⟩
        · exact ⟨f,n,rfl,.own o why⟩
      | step _ mem _ ih =>
        obtain ⟨f,n,rfl,h⟩ := ih
        rcases (mem_next l lld ps ok h.there).mp mem with ⟨r,hr,g,m,lead,rfl⟩ | ⟨m,part,there,rfl⟩ | ⟨i,j,pc,all,desc,code,r,hr,g,m,lead,rfl⟩
        · exact ⟨g,m,rfl,.reference h hr lead⟩
        · refine ⟨f,m,rfl,?_⟩
          cases part with
          | group a b c d => exact .group h a b c d
          | linked a b c => exact .linked h a b c
        · exact ⟨g,m,rfl,.frame h desc code hr lead⟩
    obtain ⟨f',n',eq,h⟩ := all _ h
    obtain ⟨rfl,rfl⟩ := number_injective at_ h.there eq
    exact h
  · intro h
    clear lt this at_
    induction h with
    | root mem a b => exact .root ((mem_roots l lld ps kept pinned ok).mpr (.inl ⟨_,mem,_,_,_,a,b,rfl⟩)) (small b)
    | own o why => exact .root ((mem_roots l lld ps kept pinned ok).mpr (.inr ⟨_,_,o,why,rfl⟩)) (small o.1)
    | reference h mem lead ih => exact .step ih ((mem_next l lld ps ok h.there).mpr (.inl ⟨_,mem,_,_,lead,rfl⟩)) (small lead.there)
    | group h a b c d ih => exact .step ih ((mem_next l lld ps ok h.there).mpr (.inr (.inl ⟨_,.group a b c d,d,rfl⟩))) (small d)
    | linked h a b c ih => exact .step ih ((mem_next l lld ps ok h.there).mpr (.inr (.inl ⟨_,.linked a b c,a.1,rfl⟩))) (small a.1)
    | frame h desc code mem lead ih =>
      exact .step ih ((mem_next l lld ps ok h.there).mpr (.inr (.inr ⟨_,_,_,_,desc,code,_,mem,_,_,lead,rfl⟩))) (small lead.there)

/-! ## The output -/

/-- The frame description belongs to code that stays: its address names a
section of the same file which is a candidate and satisfies `stays`. -/
def Owned (l : Linkage) (stays : Nat → Nat → Prop) (f : Nat) (x : Frames.Record) : Prop :=
  x.cie.isSome = true ∧ ∃ pc n, x.subject = .ok pc ∧ ((l.source.files[f]!).symbols[pc.symbol]!).location = .inside n ∧
    candidate l.source f n = true ∧ stays f n

/-- What the output takes from the inputs: `out` lists places and contents. -/
structure Selection (l : Linkage) (stays : Nat → Nat → Prop) (out : List ((Nat × Nat) × Atom)) : Prop where
  /-- Input order, and nothing twice. -/
  order : (out.map (·.1)).Sublist (places l.source)
  files : ∀ p ∈ out, p.2.file = p.1.1 ∧ candidate l.source p.1.1 p.1.2 = true
  /-- A section is there exactly if it stays, and as it was. -/
  sections : ∀ f n, Ordinary l.source f n → (((f,n),⟨f,at' l.source f n⟩) ∈ out ↔ stays f n)
  copied : ∀ p ∈ out, Frames.named (at' l.source p.1.1 p.1.2) = false → p.2.data = at' l.source p.1.1 p.1.2
  /-- Unwind records are there exactly if their code stays. -/
  frames : ∀ f n, Place l.source f n → candidate l.source f n = true → Frames.named (at' l.source f n) = true →
    ∃ rs keep, Frames.records (at' l.source f n) l.source.machine = .ok rs ∧ (∀ x ∈ rs, Frames.within (at' l.source f n) x = true) ∧ (∀ x ∈ rs, keep x = true ↔ Owned l stays f x) ∧
      let c := Frames.rebuild (at' l.source f n) rs keep l.source.machine
      (∀ a, ((f,n),a) ∈ out → a = ⟨f,c⟩) ∧ (((f,n),⟨f,c⟩) ∈ out ↔ (at' l.source f n).size = 0 ∨ c.size ≠ 0)

private theorem keep_exact {present : Nat → Nat → Bool} {p : Piece} {a : Option Atom} (ok : p.keep l present = .ok a) :
    (Frames.named p.data = false → a = if present p.file p.index then some ⟨p.file,p.data⟩ else none) ∧
    (Frames.named p.data = true → a = if p.data.size == 0 ||
        (Frames.rebuild p.data p.records (describes l.source.files[p.file]! (present p.file)) l.source.machine).size != 0 then
      some ⟨p.file,Frames.rebuild p.data p.records (describes l.source.files[p.file]! (present p.file)) l.source.machine⟩ else none) := by
  unfold Piece.keep at ok
  by_cases n : Frames.named p.data = true
  · simp only [n,Bool.not_true,Bool.false_eq_true,ite_false] at ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact ⟨fun h => by simp [n] at h,fun _ => rfl⟩
  · have n : Frames.named p.data = false := by simpa using n
    simp only [n,Bool.not_false,ite_true] at ok
    cases ok
    exact ⟨fun _ => rfl,fun h => by simp [n] at h⟩

/-- With collection, the output has exactly the sections that are needed.
Without it, all of them stay. -/
theorem select_exact {gc : Bool} {kept : List Key} {pinned : Nat → Contribution → Bool} {atoms : Array Atom}
    (ok : select l gc lld kept pinned = .ok atoms) :
    ∃ out, atoms.toList = out.map (·.2) ∧ Selection l (fun f n => gc = true → Kept l lld kept pinned f n) out := by
  unfold select at ok
  obtain ⟨ps,read,ok⟩ := bind_ok.mp ok
  obtain ⟨as,kept_,ok⟩ := bind_ok.mp ok
  cases ok
  generalize hpresent : (fun (f n : Nat) => candidate l.source f n &&
    (if gc then (CoreLink.Live.needed (Graph.make l lld ps).origin.size (Graph.make l lld ps).next ((Graph.make l lld ps).roots kept pinned ps)).toArray
      else Array.replicate (Graph.make l lld ps).origin.size true)[(Graph.make l lld ps).number f n]!) = present at kept_
  have exact_ : ∀ f n, present f n = true ↔ candidate l.source f n = true ∧ (gc = true → Kept l lld kept pinned f n) := by
    intro f n
    rw [← hpresent]
    simp only [Bool.and_eq_true]
    refine and_congr_right fun c => ?_
    have at_ := candidate_place c
    cases gc with
    | true => simpa using kept_exact read at_
    | false =>
      have lt := (Array.getElem?_eq_some_iff.mp (number_origin (lld := lld) (ps := ps) at_)).1
      simp only [Bool.false_eq_true,ite_false,false_implies,iff_true]
      rw [getElem!_pos _ _ (by simpa using lt)]; simp
  have rows := mapM_map none kept_
  obtain ⟨_,all,_⟩ := mapM_exact kept_
  let k := fun (p : Piece) => (p.keep l present).toOption.getD none
  have result : ∀ p ∈ ps, p.keep l present = .ok (k p) := fun p hp => by
    obtain ⟨a,_,h⟩ := all p hp
    simp only [k,h]; rfl
  refine ⟨ps.filterMap fun p => (k p).map ((p.file,p.index),·),?_,?_⟩
  · subst rows
    simp only [List.filterMap_map,List.map_filterMap,Option.map_map]
    congr 1; funext p
    change k p = (k p).map id
    simp
  have mem : ∀ f n a, ((f,n),a) ∈ (ps.filterMap fun p => (k p).map ((p.file,p.index),·)) ↔ ∃ p ∈ ps, p.file = f ∧ p.index = n ∧ k p = some a := by
    intro f n a
    simp only [List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq]
    exact ⟨fun ⟨p,hp,b,h,⟨x,y⟩,z⟩ => ⟨p,hp,x,y,z ▸ h⟩,fun ⟨p,hp,x,y,h⟩ => ⟨p,hp,a,h,⟨x,y⟩,rfl⟩⟩
  have file : ∀ p ∈ ps, ∀ a, k p = some a → a.file = p.file := fun p hp a h => by
    obtain ⟨x,y⟩ := keep_exact (result p hp)
    by_cases n : Frames.named p.data = true
    · rw [y n] at h; split at h <;> cases h; rfl
    · rw [x (by simpa using n)] at h; split at h <;> cases h; rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine (picked_sublist k (fun p => (p.file,p.index)) ps).trans ?_
    rw [(pieces_exact read).1]
    exact List.filter_sublist
  · rintro ⟨⟨f,n⟩,a⟩ h
    obtain ⟨p,hp,rfl,rfl,got⟩ := (mem f n a).mp h
    exact ⟨file p hp a got,((mem_pieces read).mp ⟨p,hp,rfl,rfl⟩).2⟩
  · intro f n o
    rw [mem]
    have here := exact_ f n
    constructor
    · rintro ⟨p,hp,rfl,rfl,h⟩
      have data := ((pieces_exact read).2 p hp).1
      rw [(keep_exact (result p hp)).1 (by rw [data]; exact o.2.2)] at h
      split at h
      · rename_i c; exact (here.mp c).2
      · cases h
    · intro stays
      obtain ⟨p,hp,rfl,rfl⟩ := (mem_pieces read).mpr ⟨o.1,o.2.1⟩
      have data := ((pieces_exact read).2 p hp).1
      exact ⟨p,hp,rfl,rfl,by rw [(keep_exact (result p hp)).1 (by rw [data]; exact o.2.2),ite_eq_left (here.mpr ⟨o.2.1,stays⟩),data]⟩
  · rintro ⟨⟨f,n⟩,a⟩ h named
    obtain ⟨p,hp,rfl,rfl,got⟩ := (mem f n a).mp h
    have data := ((pieces_exact read).2 p hp).1
    rw [(keep_exact (result p hp)).1 (by rw [data]; exact named)] at got
    split at got <;> cases got
    exact data
  · intro f n place cand named
    obtain ⟨p,hp,rfl,rfl⟩ := (mem_pieces read).mpr ⟨place,cand⟩
    obtain ⟨data,records⟩ := (pieces_exact read).2 p hp
    rw [data,ite_eq_left named] at records
    have made := (keep_exact (result p hp)).2 (by rw [data]; exact named)
    rw [data] at made
    have same : ∀ q ∈ ps, q.file = p.file → q.index = p.index → k q = k p := fun q hq a b => by
      obtain ⟨data',records'⟩ := (pieces_exact read).2 q hq
      rw [a,b] at data'
      rw [data',ite_eq_left named,records.1] at records'
      cases p; cases q
      simp only at a b data data' records'
      subst a b; rw [data,data']; injection records'.1 with e; rw [e]
    refine ⟨p.records,describes l.source.files[p.file]! (present p.file),records.1,records.2,fun x hx => ?_,fun a h => ?_,?_⟩
    · unfold describes Owned
      rw [Bool.and_eq_true]
      refine and_congr_right fun _ => ?_
      cases hs : x.subject with
      | error e =>
        constructor
        · intro h; cases h
        · rintro ⟨_,_,h,_⟩; cases h
      | ok pc =>
        change (match ((l.source.files[p.file]!).symbols[pc.symbol]!).location with | .inside n => present p.file n | _ => false) = true ↔ _
        cases loc : ((l.source.files[p.file]!).symbols[pc.symbol]!).location with
        | inside n =>
          simp only [exact_]
          exact ⟨fun h => ⟨pc,n,rfl,loc,h.1,h.2⟩,fun ⟨pc',n',a,b,c,d⟩ => by cases a; rw [loc] at b; cases b; exact ⟨c,d⟩⟩
        | _ =>
          simp only [Bool.false_eq_true,false_iff]
          rintro ⟨pc',n',a,b,_⟩; cases a; rw [loc] at b; cases b
    · obtain ⟨q,hq,a1,a2,h⟩ := (mem _ _ _).mp h
      rw [same q hq a1 a2,made] at h
      split at h <;> cases h; rfl
    · rw [mem]
      have := made
      constructor
      · rintro ⟨q,hq,a1,a2,h⟩
        rw [same q hq a1 a2,made] at h
        split at h
        · rename_i c; simpa using c
        · cases h
      · intro c
        exact ⟨p,hp,rfl,rfl,by rw [made,ite_eq_left (by simpa using c)]⟩

end Live
end SystemLink
