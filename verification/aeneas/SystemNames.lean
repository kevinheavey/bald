import SystemWinner
import SystemLinkOfferRows
import BindVisits

/-! From the objects that both linkers read to the winners of their names. `SystemWinner` compares two lists of definitions. Here they come from the same
files: Bald's walk takes the objects in the order of the command, and the Lean linker's contest in the order of loading, with the libraries in between. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open SystemLink (Claim Quiet Entered Choosing definitions)
open CoreLink (Offer)
open bald_input_types (ObjectFile)
variable {σ : Type} [Foreign σ]

/-- **One object in both linkers.** `mask` has the sections that Bald dropped with a COMDAT group, `leaves` says whether the object has sections with SHF_EXCLUDE, and `lost` has the
sections that the Lean linker dropped. -/
structure SameObject (v : ObjectFile (σ := σ)) (mask : Option (Slice Bool)) (leaves : Bool) (f : SystemLink.ObjectFile) (lost : Std.HashSet Nat) : Prop where
  count : f.symbols.size = v.symbols.val.length
  symbol : ∀ i x, v.symbols.val[i]? = some x → i ≠ 0 → f.symbols[i]!.binding ≠ 0 → let y := f.symbols[i]!
    y.binding = x.st_info.val / 16 ∧ y.size = x.st_size.val ∧ y.value = x.st_value.val ∧
    (y.location = .undefined ↔ x.st_shndx.val = 0) ∧ (y.location = .common ↔ x.st_shndx.val = 0xfff2) ∧
    (y.location ≠ .undefined → f.loses lost y = bald_resolve_walk.lost v mask leaves i)

/-- **The same objects under one name.** Bald gives the name `n` the number `nm`, and `entry a` is the place of its file `a` among the files that the Lean linker loaded. -/
structure SameFiles (inputs : Inputs (σ := σ)) (on : Contents) (nm : Nat) (n : String) (es : List Entered) (entry : Nat → Nat) : Prop where
  few : inputs.files.val.length ≤ 2^32
  object : ∀ (a : Nat) v, inputs.files.val[a]? = some v → ∃ f tidy lost, es[entry a]? = some (.object f tidy lost) ∧ f.symbols.size ≤ 2^32 ∧
    SameObject v (maskOf inputs a) (on.leaves a) f lost ∧
    -- The walk visits each global symbol with this name once, in the order of the file.
    visited inputs on nm a = ((List.range' 1 (f.symbols.size-1)).filter (f.speaks n)).map (look v (maskOf inputs a) (on.leaves a) a)
  once : ∀ a b, a < inputs.files.val.length → b < inputs.files.val.length → entry a = entry b → a = b
  every : ∀ p f tidy lost, es[p]? = some (.object f tidy lost) → ∃ a < inputs.files.val.length, entry a = p

/-- Where Bald's ranks decide, they follow the order of loading. -/
def Ranked (inputs : Inputs (σ := σ)) (on : Contents) (nm : Nat) (entry : Nat → Nat) : Prop :=
  (∀ f ∈ inputs.files.val, ∃ b, bald_input_origin.Origin.loaded_before f.origin f.origin = ok b) ∧
  ∀ (a b : Nat) x y, a < b → inputs.files.val[a]? = some x → inputs.files.val[b]? = some y →
    (∃ p ∈ visited inputs on nm a, ∃ o ∈ visited inputs on nm b, Rivals inputs.policy.allow_multiple_def p o) →
      bald_input_origin.Origin.loaded_before y.origin x.origin = ok (decide (entry b < entry a))

/-- Bald's number of the file, and of the symbol in it. -/
def Visit.file_ (o : Visit σ) : Nat := (show Std.U32 from o.source.file).val
def Visit.number (o : Visit σ) : Nat := (show Std.U32 from o.source.sym).val

/-- Where the Lean linker's contest has the symbol. Zero is the script. -/
def spot (entry : Nat → Nat) (o : Visit σ) : Nat × Nat := (entry o.file_+1,o.number)
/-- The order of loading, as a number for each symbol. -/
def turnAt (entry : Nat → Nat) (o : Visit σ) : Nat := entry o.file_ * 2^32 + o.number

variable {v : ObjectFile (σ := σ)} {mask : Option (Slice Bool)} {leaves : Bool} {a : Nat}

theorem look_spot {i : Nat} (ha : a < 2^32) (hi : i < 2^32) : (look v mask leaves a i).file_ = a ∧ (look v mask leaves a i).number = i := by
  constructor
  · change (BitVec.ofNat 32 a).toNat = a; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]
  · change (BitVec.ofNat 32 i).toNat = i; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]

theorem SameObject.live {f : SystemLink.ObjectFile} {lost : Std.HashSet Nat} (h : SameObject v mask leaves f lost) {i : Nat} (pos : i ≠ 0) (lt : i < f.symbols.size)
    (bound : f.symbols[i]!.binding ≠ 0) :
    (look v mask leaves a i).live = f.lives lost i ∧ ((look v mask leaves a i).live = true → (look v mask leaves a i).Claims f.symbols[i]!.claim) := by
  obtain ⟨x,at_⟩ : ∃ x, v.symbols.val[i]? = some x := ⟨_,List.getElem?_eq_getElem (h.count ▸ lt)⟩
  obtain ⟨bind,size,value,none_,common,gone⟩ := h.symbol i x at_ pos bound
  have sym : (look v mask leaves a i).sym = x := by simp [look,at_]
  have lost_ : (look v mask leaves a i).gone = bald_resolve_walk.lost v mask leaves i := rfl
  have live : (look v mask leaves a i).live = f.lives lost i := by
    unfold Visit.live SystemLink.ObjectFile.lives
    rw [sym,lost_]
    by_cases u : f.symbols[i]!.location = .undefined
    · simp [u,none_.mp u]
    · rw [← gone u]
      have : x.st_shndx.val ≠ 0 := fun e => u (none_.mpr e)
      have a1 : (x.st_shndx.val != 0) = true := bne_iff_ne.mpr this
      have a2 : (f.symbols[i]!.location != .undefined) = true := bne_iff_ne.mpr u
      dsimp only
      rw [a1,a2]
  refine ⟨live,fun yes => ?_⟩
  unfold SystemLink.InputSymbol.claim
  by_cases c : f.symbols[i]!.location = .common
  · rw [ite_eq_left (beq_iff_eq.mpr c)]
    exact ⟨by simp [Visit.tentative,yes,sym,common.mp c],by rw [sym]; exact size,by rw [sym]; exact value⟩
  · rw [ite_eq_right (by simpa using c)]
    have c' : x.st_shndx.val ≠ 0xfff2 := fun e => c (common.mpr e)
    by_cases w : f.symbols[i]!.binding = 2
    · rw [show (f.symbols[i]!.binding == 2) = true from beq_iff_eq.mpr w]
      change Visit.weak _ = true
      simp [Visit.weak,yes,sym,c',← bind,w]
    · rw [show (f.symbols[i]!.binding == 2) = false from beq_eq_false_iff_ne.mpr w]
      change Visit.strong _ = true
      simp [Visit.strong,yes,sym,c',← bind,w]

/-- **Both linkers read the same definitions of a name from an object**, in the same order. -/
theorem SameObject.definitions {f : SystemLink.ObjectFile} {lost : Std.HashSet Nat} (h : SameObject v mask leaves f lost) (ha : a < 2^32) (few : f.symbols.size ≤ 2^32) (n : String)
    {entry : Nat → Nat} :
    List.Forall₂ (fun (o : Visit σ) (e : Nat × Offer Claim) => spot entry o = (e.1,e.2.symbol) ∧ o.Claims e.2.claim)
      ((((List.range' 1 (f.symbols.size-1)).filter (f.speaks n)).map (look v mask leaves a)).filter (·.live))
      (((f.summary lost).offers.toList.filter (·.name == n)).map (entry a+1,·)) := by
  have inside {i : Nat} (m : i ∈ List.range' 1 (f.symbols.size-1)) : i ≠ 0 ∧ i < f.symbols.size := by
    simp only [List.mem_range'_1] at m; omega
  have bound {i : Nat} (s : f.speaks n i = true) : f.symbols[i]!.binding ≠ 0 := by
    simp only [SystemLink.ObjectFile.speaks,Bool.and_eq_true,bne_iff_ne] at s; exact s.1
  have same : (((List.range' 1 (f.symbols.size-1)).filter (f.speaks n)).map (look v mask leaves a)).filter (·.live) =
      ((List.range' 1 (f.symbols.size-1)).filter fun i => f.speaks n i && f.lives lost i).map (look v mask leaves a) := by
    rw [List.filter_map,List.filter_filter]
    congr 1
    refine List.filter_congr fun i m => ?_
    simp only [Function.comp]
    cases s : f.speaks n i with
    | false => simp
    | true => rw [(h.live (a := a) (inside m).1 (inside m).2 (bound s)).1]; simp
  rw [same,f.offers_named lost n,List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun i m => ?_
  obtain ⟨m,s⟩ := List.mem_filter.mp m
  simp only [Bool.and_eq_true] at s
  obtain ⟨live,claims⟩ := h.live (a := a) (inside m).1 (inside m).2 (bound s.1)
  obtain ⟨e1,e2⟩ := look_spot (v := v) (mask := mask) (leaves := leaves) ha (Nat.lt_of_lt_of_le (inside m).2 few)
  exact ⟨by simp [spot,e1,e2],claims (live.trans s.2)⟩

/-! ## All files -/

/-- A list, sorted into the groups that `key` makes. -/
private theorem fibers {A B : Type} (key : A → Nat) (g : A → List B) (m : Nat) : ∀ {l : List A}, (∀ a ∈ l, key a < m) →
    ((List.range m).flatMap fun p => (l.filter (key · == p)).flatMap g).Perm (l.flatMap g)
  | [], _ => by simp
  | a::l, all => by
    have one : (List.range m).flatMap (fun p => if key a = p then g a else []) = g a := by
      have : ∀ m, key a < m → (List.range m).flatMap (fun p => if key a = p then g a else []) = g a := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro lt
          rw [List.range_succ,List.flatMap_append]
          by_cases e : key a = m
          · have none_ : (List.range m).flatMap (fun p => if key a = p then g a else []) = [] :=
              List.flatMap_eq_nil_iff.mpr fun p mp => ite_eq_right (by have := List.mem_range.mp mp; omega)
            rw [none_]; simp [e]
          · rw [ih (by omega)]; simp [e]
      exact this m (all a List.mem_cons_self)
    have rest := fibers key g m (l := l) fun b mb => all b (.tail _ mb)
    have split : ((List.range m).flatMap fun p => ((a::l).filter (key · == p)).flatMap g) =
        (List.range m).flatMap fun p => (if key a = p then g a else []) ++ (l.filter (key · == p)).flatMap g := by
      refine List.flatMap_congr fun p _ => ?_
      by_cases e : key a = p <;> simp [e]
    rw [split,List.flatMap_cons]
    refine (List.flatMap_append_perm _ _ _).symm.trans ?_
    rw [one]
    exact rest.append_left _

private theorem forall₂_flatMap {A B C : Type} {R : B → C → Prop} {f : A → List B} {g : A → List C} : ∀ {l : List A}, (∀ a ∈ l, List.Forall₂ R (f a) (g a)) →
    List.Forall₂ R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | a::l, all => by
    rw [List.flatMap_cons,List.flatMap_cons]
    exact List.rel_append (all a List.mem_cons_self) (forall₂_flatMap fun b mb => all b (.tail _ mb))

variable {inputs : Inputs (σ := σ)} {on : Contents} {nm : Nat} {n : String} {es : List Entered} {entry : Nat → Nat} {base : CoreLink.Summary Claim}

theorem SameFiles.from_ (h : SameFiles inputs on nm n es entry) {o : Visit σ} (m : o ∈ visited inputs on nm a) :
    o.file_ = a ∧ inputs.files.val[a]? = some o.file := by
  obtain ⟨p,m,made⟩ := List.mem_filterMap.mp m
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
  simp only [bald_resolve_walk.row,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
  obtain ⟨f,at_,x,_,made⟩ := made
  cases made
  have : a < 2^32 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 h.few
  exact ⟨by change (BitVec.ofNat 32 a).toNat = a; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt this],at_⟩

theorem SameFiles.rising (h : SameFiles inputs on nm n es entry) (a : Nat) :
    (visited inputs on nm a).Pairwise fun p o => p.number < o.number := by
  cases file : inputs.files.val[a]? with
  | none =>
    have : visited inputs on nm a = [] := List.eq_nil_iff_forall_not_mem.mpr fun o m => by
      have := (h.from_ m).2; rw [file] at this; cases this
    rw [this]; exact .nil
  | some v =>
    obtain ⟨f,tidy,lost,_,few,_,seen⟩ := h.object a v file
    have ha : a < 2^32 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp file).1 h.few
    rw [seen,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ((List.pairwise_lt_range' (s := 1)).filter _)
    intro i j mi mj lt
    have small {i} (m : i ∈ (List.range' 1 (f.symbols.size-1)).filter (f.speaks n)) : i < 2^32 := by
      have := (List.mem_filter.mp m).1; simp only [List.mem_range'_1] at this; omega
    rw [(look_spot ha (small mi)).2,(look_spot ha (small mj)).2]
    exact lt

/-- **Both linkers have the same definitions of the name**, one in the order of the command and the other in the order of loading. -/
theorem SameFiles.same (h : SameFiles inputs on nm n es entry) (sorted : SystemLink.Sorted base es) :
    Same (turnAt entry) (spot entry) (symbolsOf inputs on (places on inputs.files.val.length) nm) (definitions base es n) := by
  let own : Nat → List Nat := fun p => (List.range inputs.files.val.length).filter (entry · == p)
  let mine : Nat → List (Visit σ) := fun a => (visited inputs on nm a).filter (·.live)
  have inside {p a} (m : a ∈ own p) : a < inputs.files.val.length ∧ entry a = p := by
    obtain ⟨m,e⟩ := List.mem_filter.mp m
    exact ⟨List.mem_range.mp m,by simpa using e⟩
  have single {p a} (m : a ∈ own p) : own p = [a] := by
    have nodup : (own p).Nodup := List.nodup_range.filter _
    have all : ∀ b ∈ own p, b = a := fun b mb => h.once b a (inside mb).1 (inside m).1 ((inside mb).2.trans (inside m).2.symm)
    cases eq : own p with
    | nil => rw [eq] at m; cases m
    | cons b l =>
      rw [eq] at nodup all
      obtain rfl := all b List.mem_cons_self
      cases l with
      | nil => rfl
      | cons c l => exact absurd (all c (by simp)) fun e => by subst e; simp at nodup
  have bound {a} (lt : a < inputs.files.val.length) : entry a < es.length := by
    obtain ⟨_,_,_,at_,_⟩ := h.object a _ (List.getElem?_eq_getElem lt)
    exact (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨(List.range es.length).flatMap fun p => (own p).flatMap mine,?_,?_,?_⟩
  · rw [by_file,List.filter_flatMap]
    exact fibers entry mine es.length fun a m => bound (List.mem_range.mp m)
  · have small (o : Visit σ) : o.number < 2^32 := by have := (show Std.U32 from o.source.sym).hBounds; unfold Visit.number; scalar_tac
    have file_ {p o} (m : o ∈ (own p).flatMap mine) : entry o.file_ = p := by
      obtain ⟨a,ma,mo⟩ := List.mem_flatMap.mp m
      rw [(h.from_ (List.mem_filter.mp mo).1).1,(inside ma).2]
    refine List.pairwise_flatMap.mpr ⟨fun p _ => ?_,?_⟩
    · cases eq : own p with
      | nil => exact .nil
      | cons a l =>
        have : own p = [a] := single (by rw [eq]; simp)
        rw [← eq,this,List.flatMap_singleton]
        refine List.Pairwise.imp_of_mem ?_ ((h.rising a).filter _)
        intro x y mx my lt
        unfold turnAt
        rw [(h.from_ (List.mem_filter.mp mx).1).1,(h.from_ (List.mem_filter.mp my).1).1]; omega
    · refine List.Pairwise.imp ?_ List.pairwise_lt_range
      intro p q lt x mx y my
      unfold turnAt
      rw [file_ mx,file_ my]
      have := small x; omega
  · have parts : (definitions base es n).filter ofObject = (List.range es.length).flatMap fun p =>
        (match es[p]? with
        | some (Entered.object f _ lost) => ((f.summary lost).offers.toList.filter (·.name == n)).map (p+1,·)
        | _ => ([] : List (Nat × Offer Claim))) := by
      have numbered : es.zipIdx 1 = (List.range es.length).flatMap fun p => (es[p]?.map fun e => (e,p+1)).toList := by
        have : ∀ (l : List Entered) k, l.zipIdx k = (List.range l.length).flatMap fun p => (l[p]?.map fun e => (e,p+k)).toList := by
          intro l
          induction l with
          | nil => intro k; rfl
          | cons e l ih =>
            intro k
            rw [List.zipIdx_cons,ih,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
            simp [Nat.add_assoc,Nat.add_comm 1 k]
        exact this es 1
      have script : ((base.offers.toList.filter (·.name == n)).map ((0:Nat),·)).filter ofObject = [] := by
        refine List.filter_eq_nil_iff.mpr fun e m => ?_
        obtain ⟨o,mo,rfl⟩ := List.mem_map.mp m
        have := sorted.script o (Array.mem_toList_iff.mp (List.mem_filter.mp mo).1)
        simp [ofObject,this,Claim.rank]
      unfold definitions CoreLink.offersOf
      rw [List.zipIdx_cons,List.flatMap_cons,List.filter_append,script,List.nil_append,List.zipIdx_map,List.flatMap_map,numbered,List.flatMap_assoc,List.filter_flatMap]
      refine List.flatMap_congr fun p m => ?_
      have lt := List.mem_range.mp m
      rw [List.getElem?_eq_getElem lt]
      cases at_ : es[p] with
      | object f tidy lost =>
        simp only [Option.map_some,Option.toList_some,List.flatMap_singleton]
        refine List.filter_eq_self.mpr fun e me => ?_
        obtain ⟨o,mo,rfl⟩ := List.mem_map.mp me
        obtain ⟨i,_,_,_,_,_,_,claim⟩ := ((f.summary_exact lost).1 o).mp (Array.mem_toList_iff.mp (List.mem_filter.mp mo).1)
        simp only [ofObject,claim,SystemLink.InputSymbol.claim]
        split
        · simp [Claim.rank]
        · cases (f.symbols[i]!).binding == 2 <;> simp [Claim.rank]
      | shared l s =>
        simp only [Option.map_some,Option.toList_some,List.flatMap_singleton]
        refine List.filter_eq_nil_iff.mpr fun e me => ?_
        obtain ⟨o,mo,rfl⟩ := List.mem_map.mp me
        obtain ⟨_,claim⟩ := sorted.library l s (at_ ▸ List.getElem_mem lt) o (Array.mem_toList_iff.mp (List.mem_filter.mp mo).1)
        simp [ofObject,claim,Claim.rank]
    rw [parts]
    refine forall₂_flatMap fun p m => ?_
    have lt := List.mem_range.mp m
    rw [List.getElem?_eq_getElem lt]
    cases at_ : es[p] with
    | object f tidy lost =>
      obtain ⟨a,la,rfl⟩ := h.every p f tidy lost (by rw [List.getElem?_eq_getElem lt,at_])
      rw [single (List.mem_filter.mpr ⟨List.mem_range.mpr la,by simp⟩),List.flatMap_singleton]
      obtain ⟨g,tidy',lost',here,few,same,seen⟩ := h.object a _ (List.getElem?_eq_getElem la)
      rw [List.getElem?_eq_getElem lt,at_] at here
      cases here
      change List.Forall₂ _ ((visited inputs on nm a).filter _) _
      rw [seen]
      exact same.definitions (Nat.lt_of_lt_of_le la h.few) few n
    | shared l s =>
      have : own p = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ma => by
        obtain ⟨la,e⟩ := inside ma
        obtain ⟨_,_,_,here,_⟩ := h.object a _ (List.getElem?_eq_getElem la)
        rw [e,List.getElem?_eq_getElem lt,at_] at here
        cases here
      rw [this]; exact .nil

/-! ## The winners -/

/-- **What Bald's walk leaves for a name** whose owner in the Lean linker is `owner`, and whether that is weak. A definition in an object is the same symbol of the same file, and storage has
the same size and alignment. If only a library has the name, the walk leaves it open. A name that a script or an option defines gets its value later. -/
def WalkLeaves (c : Choosing) (entry : Nat → Nat) : SystemLink.Owner × Bool → Choice → Prop
  | (.regular f i,weak), ch => ∃ s : bald_input_types.InputSymbolId, c.order[entry (show Std.U32 from s.file).val+1]? = some (.object f) ∧ (show Std.U32 from s.sym).val = i ∧
      ch = ⟨if weak then 1 else 3,.Section s⟩
  | (.common size align,_), ch => ∃ s a, ch = ⟨2,.Common s a⟩ ∧ s.val = size ∧ a.val = align
  | (.layout _,_), _ => True
  | _, ch => ch = start

theorem SameFiles.own (h : SameFiles inputs on nm n es entry) : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm,
    inputs.files.val[(show Std.U32 from o.source.file).val]? = some o.file := by
  intro o m
  rw [by_file] at m
  obtain ⟨a,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨e,at_⟩ := h.from_ m
  rw [show (show Std.U32 from o.source.file).val = a from e]
  exact at_

/-- An origin is never earlier than itself. -/
private theorem not_earlier (x : bald_input_origin.Origin) {b} (ran : bald_input_origin.Origin.loaded_before x x = ok b) : b = false := by
  unfold bald_input_origin.Origin.loaded_before at ran
  have split {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) : ∃ y, m = ok y ∧ f y = ok out := by
    cases m <;> simp_all
  obtain ⟨n,first,ran⟩ := split ran
  split at ran
  · obtain ⟨m,second,ran⟩ := split ran
    obtain rfl : n = m := by simpa using first.symm.trans second
    split at ran <;> simpa using ran.symm
  · simpa using ran.symm

/-- The ranks order the definitions between which the order of loading decides. -/
theorem SameFiles.ranks (h : SameFiles inputs on nm n es entry) (ranked : Ranked inputs on nm entry) :
    ∀ before o after, symbolsOf inputs on (places on inputs.files.val.length) nm = before ++ o :: after → ∀ p ∈ before, Rivals inputs.policy.allow_multiple_def p o →
      bald_input_origin.Origin.loaded_before o.file.origin p.file.origin = ok (decide (turnAt entry o < turnAt entry p)) := by
  intro before o after split p mp rivals
  have walk : (symbolsOf inputs on (places on inputs.files.val.length) nm).Pairwise fun p o =>
      ∃ a b, a ≤ b ∧ p ∈ visited inputs on nm a ∧ o ∈ visited inputs on nm b ∧ (a = b → p.number < o.number) := by
    rw [by_file]
    refine List.pairwise_flatMap.mpr ⟨fun a _ => ?_,?_⟩
    · refine List.Pairwise.imp_of_mem ?_ (h.rising a)
      exact fun p o lt => ⟨a,a,Nat.le_refl _,p,o,fun _ => lt⟩
    · refine List.Pairwise.imp ?_ List.pairwise_lt_range
      intro a b lt p mp o mo
      exact ⟨a,b,Nat.le_of_lt lt,mp,mo,fun e => absurd e (Nat.ne_of_lt lt)⟩
  rw [split,List.pairwise_append] at walk
  obtain ⟨a,b,le,pa,ob,same⟩ := walk.2.2 p mp o List.mem_cons_self
  obtain ⟨fp,atp⟩ := h.from_ pa
  obtain ⟨fo,ato⟩ := h.from_ ob
  have small (o : Visit σ) : o.number < 2^32 := by have := (show Std.U32 from o.source.sym).hBounds; unfold Visit.number; scalar_tac
  have sp := small p
  have so := small o
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · rw [ranked.2 a b _ _ lt atp ato ⟨p,pa,o,ob,rivals⟩]
    congr 1
    simp only [turnAt,fp,fo,decide_eq_decide]
    have ne : entry b ≠ entry a := fun e => by
      have := h.once b a (List.getElem?_eq_some_iff.mp ato).1 (List.getElem?_eq_some_iff.mp atp).1 e
      omega
    omega
  · have one : o.file = p.file := Option.some.inj (ato.symm.trans atp)
    obtain ⟨b,ran⟩ := ranked.1 _ (List.mem_of_getElem? atp)
    have no := not_earlier _ ran
    have := same rfl
    rw [one,ran,no]
    congr 1
    simp only [turnAt,fp,fo,Bool.false_eq,decide_eq_false_iff_not]
    omega

/-- **After Bald's walk over a shard, each name has the definition that the Lean linker picks**, for every kind of output, in GNU and LLD mode and with --allow-multiple-definition.
Without that option Bald reports a name exactly if objects define it twice, which the Lean linker refuses, too.
`quiet` leaves out one case: a library's definition can replace or enlarge tentative storage, which Bald decides after the walk. -/
theorem system_names {T R : Type} {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {shows : T → Nat → Option (bald_resolve_types.Global (σ := σ))}
    {Inv : T → Option Nat → List Place → Prop} {Does : Place → bald_resolve_types.Global (σ := σ) → bald_resolve_types.Global (σ := σ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out)
    (sorted : SystemLink.Sorted base es) (few : inputs.files.val.length ≤ 2^32) :
    ∃ ids, Heard hears r ids out.2.2.2 ∧ ∀ p ∈ places on inputs.files.val.length, ∀ n entry, SameFiles inputs on (nameAt on p) n es entry → Ranked inputs on (nameAt on p) entry →
      (∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k) →
      (nameAt on p ∈ ids ↔ inputs.policy.allow_multiple_def = false ∧ 2 ≤ ((definitions base es n).filter (·.2.claim == .regular false)).length) ∧
      ∀ (c : Choosing) needs, c.History base needs es → c.multiple = inputs.policy.allow_multiple_def → (Quiet (definitions base es n) ∨ ∃ f i, c.owner n = (.regular f i,false)) →
        ∃ g ch, shows out.1 (nameAt on p) = some g ∧ Holds g ch ∧ WalkLeaves c entry (c.owner n) ch := by
  obtain ⟨ids,good,heard,_⟩ := walk_exact laws steady plain few inv empty ran
  refine ⟨ids,heard,fun p here n entry files ranked powers => ?_⟩
  rcases good (nameAt on p) with ⟨none_,_⟩ | ⟨g,ch,clash,has,holds,steps,report,_⟩
  · exact absurd rfl (none_ p here)
  obtain ⟨settled,twice⟩ := settled inputs.files (turnAt entry) steps files.own (files.ranks ranked) powers
  have same := files.same sorted
  refine ⟨by rw [← report,← same.strong,← twice]; simp [and_comm],fun c needs history many quiet => ⟨g,ch,has,holds,?_⟩⟩
  obtain ⟨r,picked,owner⟩ := history.owner_exact sorted n
  rw [many] at picked
  have result := system_exact same settled picked (quiet.imp_right fun ⟨f,i,e⟩ => by
    cases r with
    | none => dsimp only at owner; rw [owner] at e; cases e
    | some x =>
      refine ⟨x,rfl,?_⟩
      cases hc : x.claim with
      | regular w =>
        simp only [hc] at owner
        obtain ⟨_,_,_,_,owner⟩ := owner
        rw [owner] at e; cases e; decide
      | common => simp only [hc] at owner; rw [owner] at e; cases e
      | shared => simp only [hc] at owner; obtain ⟨_,owner⟩ := owner; rw [owner] at e; cases e
      | assigned => decide)
  cases r with
  | none => dsimp only at owner; rw [owner]; exact result
  | some x =>
    unfold Picks at result
    dsimp only at result owner
    cases hc : x.claim with
    | assigned => simp only [hc] at owner; rw [owner]; trivial
    | common => simp only [hc] at owner result; rw [owner]; exact result
    | shared => simp only [hc] at owner result; obtain ⟨_,owner⟩ := owner; rw [owner]; exact result
    | regular w =>
      simp only [hc] at owner result
      obtain ⟨p,f,file,order,owner⟩ := owner
      obtain ⟨o,_,at_,is⟩ := result
      rw [owner]
      have at_ := Prod.mk.inj at_
      exact ⟨o.source,by rw [show entry (show Std.U32 from o.source.file).val+1 = x.file from at_.1,file]; exact order,at_.2,is⟩

#print axioms SameObject.definitions
#print axioms SameFiles.same
#print axioms system_names
end bald_resolve_walk
