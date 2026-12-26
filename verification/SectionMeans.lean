import ThreadMeans

/-! The claim walks over the relocations of a section (`Case.changes`). Each can be judged alone, but a changed access to a thread-local variable takes the
relocation of its call with it, and all uses of one descriptor change together. -/
namespace SectionMeans
open Std SystemLink SystemLink.Meaning
variable {c : Case} {base file : Nat} {d : Contribution}

/-- Such a relocation sets the start from which offsets in the block count. -/
def anchors (c : Case) (file : Nat) (r : Reloc) : Bool := r.code == 20 || [34,45].contains r.code && c.label (c.link.key file r.symbol) == Case.moduleBase

/-- In an executable without explicit anchors, use the origin inferred from
the section's standalone DTPOFF relocations, just as in `Case.starts`. -/
def origin (c : Case) (base file : Nat) (d : Contribution) (start : Option Nat) : Option Nat :=
  if ((List.range d.relocs.size).filter fun n => anchors c file d.relocs[n]!).isEmpty && !c.shared then
    Compare.standaloneBlock c.view c.bytes c.link base file d
  else start

/-- The relocation is right, and the bytes that it can change are `change`. `start` is where offsets in the block count from, `joins` says whether the next relocation belongs to
this one, and `keeps` for which names descriptors are still there. -/
def Good (c : Case) (base file : Nat) (d : Contribution) (start : Option Nat) (keeps : Key → Bool) (r : Reloc) (next : Option Reloc) (joins : Bool) (change : Case.Change) : Prop :=
  if Case.threadCode r.code = true then ∃ t, c.access base file d r next start = some t ∧ t.ok = true ∧ t.change = change ∧ t.joined = joins ∧
    (t.descriptor = none ∨ t.descriptor = some (keeps (c.link.key file r.symbol)))
  else joins = false ∧ ∃ rule, X86.rule r.code = some rule ∧ c.field base file d r rule = some change

/-- The relocation belongs to the one before it. -/
def taken (joins : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => joins n

theorem mapM_same {α β : Type} {f : α → Option β} {y : β} : ∀ (l : List α), (∀ x ∈ l, f x = some y) → l.mapM f = some (l.map fun _ => y)
  | [], _ => rfl
  | x :: l, all => by
    rw [List.mapM_cons,all x List.mem_cons_self,mapM_same l fun z mem => all z (List.mem_cons_of_mem _ mem)]
    rfl

/-- The changes of the relocations from `i` on. -/
def list (joins : Nat → Bool) (what : Nat → Case.Change) (i k : Nat) : List Case.Change := ((List.range' i k).filter fun n => !taken joins n).map what

/-- A loop that adds one result in each round, unless the round before asks it not to. -/
theorem collect {κ : Type} {joins : Nat → Bool} {what : Nat → Case.Change} {ok : κ → Prop} {f : Nat → List Case.Change × Bool × κ → Option (ForInStep (List Case.Change × Bool × κ))} :
    ∀ (k i : Nat) (out : List Case.Change) (x : κ), ok x →
      (∀ n, i ≤ n → n < i+k → ∀ out x, ok x → ∃ x', ok x' ∧ f n (out,taken joins n,x) = some (.yield (if taken joins n then out else what n :: out,joins n,x'))) →
      ∃ last, forIn (List.range' i k) (out,taken joins i,x) f = some ((list joins what i k).reverse ++ out,taken joins (i+k),last)
  | 0, i, out, x, _, _ => ⟨x,by simp [list]⟩
  | k+1, i, out, x, start, step => by
    obtain ⟨x',ok',is⟩ := step i (Nat.le_refl _) (by omega) out x start
    obtain ⟨last,rest⟩ := collect k (i+1) (if taken joins i then out else what i :: out) x' ok' fun n low high => step n (by omega) (by omega)
    refine ⟨last,?_⟩
    rw [List.range'_succ,List.forIn_cons,is]
    simp only [Option.bind_eq_bind,Option.bind_some]
    refine Eq.trans rest ?_
    rw [show i+1+k = i+(k+1) by omega]
    refine congrArg (fun l => some (l,_,_)) ?_
    unfold list
    rw [List.range'_succ]
    cases h : taken joins i <;> simp [h]

theorem collected {κ : Type} {joins : Nat → Bool} {what : Nat → Case.Change} (ok : κ → Prop) {f : Nat → List Case.Change × Bool × κ → Option (ForInStep (List Case.Change × Bool × κ))}
    (k : Nat) (x : κ) (start : ok x)
    (step : ∀ n < k, ∀ out x, ok x → ∃ x', ok x' ∧ f n (out,taken joins n,x) = some (.yield (if taken joins n then out else what n :: out,joins n,x'))) :
    ((forIn (List.range' 0 k) (([] : List Case.Change),false,x) f).bind fun s => some s.1.reverse) = some (list joins what 0 k) := by
  obtain ⟨last,run⟩ := collect (joins := joins) (what := what) k 0 [] x start fun n _ high => step n (by omega)
  rw [show false = taken joins 0 from rfl,run]
  simp

/-- **The claim's walk over a section succeeds** if each relocation is right that does not belong to the one before. -/
theorem walk {start : Option Nat} {keeps : Key → Bool} {joins : Nat → Bool} {what : Nat → Case.Change} (starts : ∀ n < d.relocs.size, anchors c file d.relocs[n]! = true →
      ∃ t, c.access base file d d.relocs[n]! d.relocs[n+1]? none = some t ∧ t.start = start)
    (alone : (∀ n < d.relocs.size, anchors c file d.relocs[n]! = false) → start = none)
    (good : ∀ n < d.relocs.size, taken joins n = false → Good c base file d (origin c base file d start) keeps d.relocs[n]! d.relocs[n+1]? (joins n) (what n))
    (once : ∀ n, taken joins n = true → joins n = false) :
    c.changes base file d = some (list joins what 0 d.relocs.size) := by
  let rs := d.relocs
  let indices := (List.range rs.size).filter fun n => anchors c file rs[n]!
  have size : rs.size = d.relocs.size := rfl
  have found : indices.mapM (fun n => (c.access base file d rs[n]! rs[n+1]? none).map (·.start)) =
      some (indices.map fun _ => start) := by
    refine mapM_same _ fun n mem => ?_
    obtain ⟨lt,mark⟩ := List.mem_filter.mp mem
    obtain ⟨t,is,same⟩ := starts n (List.mem_range.mp lt) mark
    rw [is,Option.map_some,same]
  have ready : ∃ values, c.starts base file d = some values ∧
      values.headD none = origin c base file d start ∧ (values.all (· == values.headD none)) = true := by
    unfold Case.starts
    dsimp only
    unfold indices rs anchors at found
    rw [found]
    unfold origin anchors
    cases h : indices with
    | nil =>
      have empty := alone fun n lt => Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp h n (List.mem_range.mpr lt))
      unfold indices rs anchors at h
      rw [h,empty]
      cases c.shared <;> cases Compare.standaloneBlock c.view c.bytes c.link base file d <;> simp
    | cons n ns =>
      unfold indices rs anchors at h
      rw [h]
      simp
  obtain ⟨values,listed,first,same⟩ := ready
  unfold Case.changes
  rw [listed]
  simp only [Option.bind_eq_bind,Option.bind_some,same,guard,ite_true,Option.pure_def]
  rw [first]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have range : [:rs.size].size = d.relocs.size := by simp [Std.Legacy.Range.size,size]
  rw [range]
  refine collected (joins := joins) (what := what) (fun k : HashMap Key Bool => ∀ x, k.getD x (keeps x) = keeps x) _ _ (fun _ => HashMap.getD_empty) fun n lt out k all => ?_
  cases skip : taken joins n
  case true => exact ⟨k,all,by simp [once n skip]⟩
  have good := good n lt skip
  unfold Good at good
  have quiet : (X86.marker d.relocs[n]!.code && d.relocs[n]!.code != 35) = false := by unfold X86.marker; cases h : d.relocs[n]!.code == 35 <;> simp [bne,h]
  simp only [Bool.false_eq_true,ite_false,quiet]
  cases thread : Case.threadCode rs[n]!.code
  · rw [show Case.threadCode d.relocs[n]!.code = false from thread] at good
    obtain ⟨apart,rule,known,right⟩ := good
    refine ⟨k,all,?_⟩
    simp only [Bool.false_eq_true,ite_false,known,right,Option.bind_some,apart]
  · rw [show Case.threadCode d.relocs[n]!.code = true from thread] at good
    obtain ⟨t,right,ok,change,apart,kind⟩ := good
    simp only [ite_true,right,ok,change,apart,Option.bind_some]
    rcases kind with kind | kind <;> simp only [kind]
    · exact ⟨k,all,rfl⟩
    · refine ⟨k.insert (c.link.key file d.relocs[n]!.symbol) (keeps (c.link.key file d.relocs[n]!.symbol)),fun x => ?_,?_⟩
      · rw [HashMap.getD_insert]
        split
        · rename_i e
          rw [eq_of_beq e]
        · exact all x
      · simp [all]

/-! ## Bytes that stay -/

/-- The byte of the input at `i` can change. -/
def Covered (changes : List Case.Change) (i : Nat) : Prop := ∃ x ∈ changes, x.1 ≤ i ∧ i < x.1+x.2

theorem mark_size (b : ByteArray) (i : Nat) : (b.set! i 1).size = b.size := by
  obtain ⟨a⟩ := b
  exact Array.size_setIfInBounds

theorem mark_get {b : ByteArray} {i j : Nat} (lt : i < b.size) (h : i = j ∨ b[i]! = 1) : (b.set! j 1)[i]! = 1 := by
  have small : i < b.data.size := lt
  have read (b : ByteArray) (h : i < b.data.size) : b[i]! = b.data[i] := by
    rw [getElem!_pos b i h]; rfl
  rw [read _ (by simpa [ByteArray.set!] using small)]
  rcases h with rfl | h
  · simp [ByteArray.set!]
  · rw [read _ small] at h
    simp only [ByteArray.set!,Array.set!_eq_setIfInBounds,Array.getElem_setIfInBounds small,h,ite_self]

/-- Marking these places. -/
theorem marks : ∀ (l : List Nat) (b : ByteArray), (l.foldl (fun b i => b.set! i 1) b).size = b.size ∧
    ∀ i < b.size, i ∈ l ∨ b[i]! = 1 → (l.foldl (fun b i => b.set! i 1) b)[i]! = 1
  | [], b => ⟨rfl,fun _ _ h => h.resolve_left (by simp)⟩
  | j :: l, b => by
    obtain ⟨size,all⟩ := marks l (b.set! j 1)
    rw [mark_size] at size all
    refine ⟨size,fun i lt h => all i lt ?_⟩
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (mark_get lt (.inl rfl))
      · exact .inl h
    · exact .inr (mark_get lt (.inr h))

/-- Marking all places of some ranges. -/
theorem ranges {f : Case.Change → List Nat} : ∀ (cs : List Case.Change) (b : ByteArray), (cs.foldl (fun b x => (f x).foldl (fun b i => b.set! i 1) b) b).size = b.size ∧
    ∀ i < b.size, (∃ x ∈ cs, i ∈ f x) ∨ b[i]! = 1 → (cs.foldl (fun b x => (f x).foldl (fun b i => b.set! i 1) b) b)[i]! = 1
  | [], b => ⟨rfl,fun _ _ h => h.resolve_left (by simp)⟩
  | x :: cs, b => by
    obtain ⟨size',all'⟩ := marks (f x) b
    obtain ⟨size,all⟩ := ranges (f := f) cs ((f x).foldl (fun b i => b.set! i 1) b)
    rw [size'] at size all
    refine ⟨size,fun i lt h => all i lt ?_⟩
    rcases h with ⟨y,mem,h⟩ | h
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr (all' i lt (.inl h))
      · exact .inl ⟨y,mem,h⟩
    · exact .inr (all' i lt (.inr h))

/-- A search that finds nothing. -/
theorem nothing {f : Nat → Option Bool × Unit → Id (ForInStep (Option Bool × Unit))} : ∀ (l : List Nat), (∀ i ∈ l, f i (none,()) = pure (.yield (none,()))) →
    forIn (m := Id) l ((none : Option Bool),()) f = pure (none,())
  | [], _ => rfl
  | i :: l, all => by
    rw [List.forIn_cons,all i List.mem_cons_self]
    exact nothing l fun j mem => all j (List.mem_cons_of_mem _ mem)

/-- **The other bytes are copied** if each is the one of the input. -/
theorem copies {p : Nat} {changes : List Case.Change} (same : ∀ i < d.size, Covered changes i ∨ Relr.Elf.bytes c.bytes (p+i) = Relr.Elf.bytes d.data i) :
    c.copies d p changes = true := by
  unfold Case.copies
  simp only [Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind]
  have big : (⟨Array.replicate d.size 0⟩ : ByteArray).size = d.size := Array.size_replicate
  obtain ⟨_,all⟩ := ranges (f := fun x => List.range' x.1 [x.1:min d.size (x.1+x.2)].size) changes ⟨Array.replicate d.size 0⟩
  rw [big] at all
  rw [nothing]
  · rfl
  · intro i mem
    have lt : i < d.size := by simpa [Std.Legacy.Range.size] using mem
    rw [ite_eq_right]
    rcases same i lt with ⟨x,own,low,high⟩ | same
    · have one := all i lt (.inl ⟨x,own,by simp [Std.Legacy.Range.size]; omega⟩)
      simp only [Bool.and_eq_true,beq_iff_eq,not_and]
      intro zero
      rw [one] at zero
      exact absurd zero (by decide)
    · simp [same]

/-! ## The section -/

/-- What the layout gives for a section with bytes in the file. -/
structure Placed (c : Case) (d : Contribution) (base p : Nat) : Prop where
  aligned : base % d.align = 0
  stored : d.zero = false
  near : c.near base d.size = some p
  noted : c.noted d base = true
  threaded : d.tls = true → c.threaded d base = true
  allows : c.view.allows (4 ||| (if d.writes then 2 else 0) ||| if d.code then 1 else 0) base d.size = true
  /-- A section that the program doesn't write is in memory that it can't write, or in an output section with one that it does. -/
  closed : d.writes = true ∨ c.writable base d.size = false ∨ c.joined d = true

/-- **A stored section is right** if each of its relocations is, its other bytes are those of the input, and the loader writes only fields of relocations in it. -/
theorem holds {i p : Nat} {start : Option Nat} {keeps : Key → Bool} {joins : Nat → Bool} {what : Nat → Case.Change} (placed : Placed c (c.data i) base p)
    (starts : ∀ n < (c.data i).relocs.size, anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true →
      ∃ t, c.access base c.program.atoms[i]!.file (c.data i) (c.data i).relocs[n]! (c.data i).relocs[n+1]? none = some t ∧ t.start = start)
    (alone : (∀ n < (c.data i).relocs.size, anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = false) → start = none)
    (good : ∀ n < (c.data i).relocs.size, taken joins n = false → Good c base c.program.atoms[i]!.file (c.data i) (origin c base c.program.atoms[i]!.file (c.data i) start) keeps (c.data i).relocs[n]! (c.data i).relocs[n+1]? (joins n) (what n))
    (once : ∀ n, taken joins n = true → joins n = false)
    (same : ∀ q < (c.data i).size, Covered (list joins what 0 (c.data i).relocs.size) q ∨ Relr.Elf.bytes c.bytes (p+q) = Relr.Elf.bytes (c.data i).data q)
    (loader : ∀ w ∈ c.view.writes c.bytes, w.1+w.2 ≤ base ∨ base+(c.data i).size ≤ w.1 ∨
      ∃ n < (c.data i).relocs.size, base+(c.data i).relocs[n]!.offset = w.1 ∧ ∃ m < (c.data i).relocs.size, taken joins m = false ∧ (what m).1 ≤ (c.data i).relocs[n]!.offset ∧
        (c.data i).relocs[n]!.offset+w.2 ≤ (what m).1+(what m).2) : c.holds i base = true := by
  unfold Case.holds
  generalize c.data i = d at *
  generalize c.program.atoms[i]!.file = file at *
  simp only [walk starts alone good once,placed.near,copies same,placed.aligned,placed.stored,placed.noted,placed.allows,beq_self_eq_true,Bool.true_and,Bool.false_and,Bool.false_or,
    Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.or_eq_true]
  refine .inr ⟨⟨?_,trivial⟩,?_,?_⟩
  · cases h : d.tls
    · exact .inl rfl
    · exact .inr (placed.threaded h)
  · rcases placed.closed with h | h | h <;> simp [h]
  · refine List.all_eq_true.mpr fun w mem => ?_
    have mem : w ∈ c.file.view.spans c.file.bytes := by
      rw [← c.file.same]
      unfold Compare.beside at mem
      rw [Array.mem_toList_iff,Array.mem_extract_iff_getElem] at mem
      obtain ⟨k,_,rfl⟩ := mem
      exact Array.getElem_mem _
    have mem : w ∈ c.file.view.writes c.file.bytes := by simpa [View.spans] using mem
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    rcases loader w mem with h | h | ⟨n,lt,at_,m,lt',own,low,high⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · refine .inr (Array.any_eq_true.mpr ⟨n,lt,?_⟩)
      rw [getElem!_pos _ n lt] at at_ low high
      simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq]
      exact ⟨at_,_,List.mem_map_of_mem (List.mem_filter.mpr ⟨by simpa using lt',by simp [own]⟩),low,high⟩

#print axioms walk
#print axioms copies
#print axioms holds
end SectionMeans
