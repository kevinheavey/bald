import ShortSectionProofs

/-! The detailed description of a static program implies the short one. This is the part about whole sections: where they are, what
they contain and who can use them. Mergeable sections and unwind records come later. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {l : Layout}

/-- Section `s` of an object is this contribution of the Lean linker. The relocations are the same, one by one. -/
structure Contents (o : Object) (s : Nat) (d : SystemLink.Contribution) : Prop where
  name : o.sections[s]!.name = ascii d.name
  kind : d.kind = o.sections[s]!.kind
  flags : d.flags = o.sections[s]!.flags
  size : d.size = o.sections[s]!.size
  align : d.align = max 1 o.sections[s]!.align
  data : o.sections[s]!.zeros = false → ∀ i, Elf.bytes d.data i = o.byteAt s i
  relocs : o.relocs[s]! = d.relocs.toList.map fun r => ⟨r.offset,r.code,r.symbol,r.addend⟩
  stride : d.stride = o.sections[s]!.entry
  length : o.sections[s]!.zeros = false → d.data.size = d.size

/-- What both read from the header of a section. -/
structure Titled (o : Object) (s : Nat) (d : SystemLink.Contribution) : Prop where
  name : o.sections[s]!.name = ascii d.name
  kind : d.kind = o.sections[s]!.kind
  flags : d.flags = o.sections[s]!.flags
  size : d.size = o.sections[s]!.size

theorem Titled.zero {o : Object} {s : Nat} {d : SystemLink.Contribution} (h : Titled o s d) : d.zero = o.sections[s]!.zeros := by
  unfold SystemLink.Contribution.zero Section.zeros
  rw [h.kind]

theorem Contents.titled {o : Object} {s : Nat} {d : SystemLink.Contribution} (h : Contents o s d) : Titled o s d := ⟨h.name,h.kind,h.flags,h.size⟩

namespace Contents
variable {o : Object} {s : Nat} {d : SystemLink.Contribution}
theorem writes (h : Contents o s d) : d.writes = o.sections[s]!.writes := by unfold SystemLink.Contribution.writes Section.writes; rw [h.flags]
theorem code (h : Contents o s d) : d.code = o.sections[s]!.code := by unfold SystemLink.Contribution.code Section.code; rw [h.flags]
theorem tls (h : Contents o s d) : d.tls = o.sections[s]!.threads := by unfold SystemLink.Contribution.tls Section.threads; rw [h.flags]
theorem zero (h : Contents o s d) : d.zero = o.sections[s]!.zeros := by unfold SystemLink.Contribution.zero Section.zeros; rw [h.kind]
end Contents

/-- What `Case.holds` says about a section with contents. -/
structure Stored (c : Case) (i base : Nat) (cs : List Case.Change) (p : Nat) : Prop where
  fixed : (c.data i).writes = false → c.writable base (c.data i).size = false ∨ c.joined (c.data i) = true
  changes : c.changes base c.program.atoms[i]!.file (c.data i) = some cs
  near : c.near base (c.data i).size = some p
  copies : c.copies (c.data i) p cs = true
  /-- What the startup code writes is a relocated field. -/
  written : ∀ e ∈ c.view.entries, e.site+8 ≤ base ∨ base+(c.data i).size ≤ e.site ∨ ∃ r ∈ (c.data i).relocs, base+r.offset = e.site ∧
    ∃ s ∈ cs, s.1 ≤ r.offset ∧ r.offset+8 ≤ s.1+s.2

theorem holds_align {i base : Nat} (ok : c.holds i base = true) : base % (c.data i).align = 0 := by
  unfold Case.holds at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1

theorem holds_access {i base : Nat} (ok : c.holds i base = true) (some_ : (c.data i).size ≠ 0) (plain : ((c.data i).zero && (c.data i).tls) = false) :
    c.view.allows (4 ||| (if (c.data i).writes then 2 else 0) ||| if (c.data i).code then 1 else 0) base (c.data i).size = true := by
  unfold Case.holds at ok
  simp only [plain,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,some_,false_or,Bool.false_eq_true] at ok
  exact ok.2.1.2

theorem holds_threaded {i base : Nat} (ok : c.holds i base = true) (some_ : (c.data i).size ≠ 0) (tls : (c.data i).tls = true) :
    Case.threaded c (c.data i) base = true := by
  unfold Case.holds at ok
  simp only [tls,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,some_,false_or,Bool.not_true,Bool.false_eq_true] at ok
  exact ok.2.1.1.2

theorem holds_zero {i base : Nat} (ok : c.holds i base = true) (some_ : (c.data i).size ≠ 0) (zero : (c.data i).zero = true) (plain : (c.data i).tls = false) :
    c.view.zeros c.bytes base (c.data i).size = true ∧ c.file.still base (c.data i).size = true := by
  unfold Case.holds at ok
  simp only [zero,plain,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,some_,false_or,ite_true,Bool.false_eq_true] at ok
  exact ok.2.2

theorem holds_stored (h : Alone c β) {i base : Nat} (ok : c.holds i base = true) (some_ : (c.data i).size ≠ 0) (stored : (c.data i).zero = false) :
    ∃ cs p, Stored c i base cs p := by
  unfold Case.holds at ok
  simp only [stored,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,some_,false_or,ite_false,Bool.false_eq_true] at ok
  obtain ⟨_,_,fixed,rest⟩ := ok
  split at rest
  · rename_i cs p changes near
    simp only [Bool.and_eq_true] at rest
    refine ⟨cs,p,fun w => ?_,changes,near,rest.1,?_⟩
    · simpa [w] using fixed
    · intro e mem
      have writes : (e.site,8) ∈ c.view.writes c.bytes := by
        refine List.mem_append_left _ (List.mem_map.mpr ⟨e,mem,?_⟩)
        rw [h.size mem]
      have near := rest.2
      rw [c.file.same] at near
      rcases SystemLink.Compare.beside_spec c.file.read.order base (c.data i).size (w := (e.site,8)) (by
          simp only [View.spans,List.mem_toArray,List.mem_mergeSort]; exact writes) with inside | out
      · have := List.all_eq_true.mp near _ inside
        simp only [Bool.or_eq_true,decide_eq_true_eq,Array.any_eq_true'] at this
        rcases this with (a | b) | ⟨r,mem,at_⟩
        · exact .inl a
        · exact .inr (.inl b)
        · simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at at_
          exact .inr (.inr ⟨r,mem,at_⟩)
      · rcases out with a | b
        · exact .inl a
        · exact .inr (.inl b)
  · cases rest

/-- A loop that stops at the first fault finds none. -/
theorem no_fault {cond : Nat → Bool} : ∀ {xs : List Nat}, (match (forIn xs ((none : Option Bool),()) fun i _ =>
      if cond i = true then (pure (ForInStep.done (some false,())) : Id _) else pure (ForInStep.yield (none,()))).run.1 with
      | some r => r
      | none => true) = true → ∀ i ∈ xs, cond i = false
  | [], _, i, mem => by cases mem
  | x::xs, ok, i, mem => by
    rw [List.forIn_cons] at ok
    by_cases here : cond x = true
    · rw [ite_eq_left here] at ok
      cases ok
    · rw [ite_eq_right here] at ok
      rcases List.mem_cons.mp mem with rfl | mem
      · simpa using here
      · exact no_fault ok i mem

/-- What a program returns that can leave its last loop early. -/
theorem loop_result {A : Id ByteArray} {B : ByteArray → Id (Option Bool × Unit)} {K : Option Bool × Unit → Id Bool}
    (early : ∀ r u, K (some r,u) = pure r) (ok : (bind A fun m => bind (B m) K : Id Bool).run = true) :
    (match (B A.run).run.1 with | some r => r | none => true) = true := by
  have ok : (K (B A.run).run).run = true := ok
  generalize (B A.run).run = s at ok
  obtain ⟨_ | r,u⟩ := s
  · rfl
  · rw [early] at ok; exact ok

theorem copies_byte {d : SystemLink.Contribution} {p : Nat} {cs : List Case.Change} (ok : c.copies d p cs = true) {j : Nat} (lt : j < d.size)
    (free : ∀ ch ∈ cs, ¬(ch.1 ≤ j ∧ j < ch.1+ch.2)) : Elf.bytes c.bytes (p+j) = Elf.bytes d.data j := by
  -- The body of the loop that marks the bytes of one change.
  let mark := fun (ch : Case.Change) (free : ByteArray) =>
    (do let free ← forIn [ch.1:min d.size (ch.1+ch.2)] free fun i free => pure (ForInStep.yield (free.set! i 1)); pure (ForInStep.yield free) : Id (ForInStep ByteArray))
  let marked := (forIn cs (⟨Array.replicate d.size 0⟩ : ByteArray) mark).run
  have marks : marked.data[j]? = some 0 := by
    refine SystemLink.pure_loop (I := fun b : ByteArray => b.data[j]? = some 0) (fun ch mem b inv => ?_) (by simp [lt])
    have out := free ch mem
    change (forIn [ch.1:min d.size (ch.1+ch.2)] b fun i free => (pure (ForInStep.yield (free.set! i 1)) : Id _)).run.data[j]? = some 0
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine SystemLink.pure_loop (I := fun b : ByteArray => b.data[j]? = some 0) (fun i mem b inv => ?_) inv
    have : i ≠ j := by
      simp only [Std.Legacy.Range.size,List.mem_range'_1] at mem
      omega
    change (b.data.setIfInBounds i 1)[j]? = some 0
    rw [Array.getElem?_setIfInBounds_ne this]
    exact inv
  let test := fun (free : ByteArray) (i : Nat) (_ : Option Bool × Unit) =>
    if (free[i]! == 0 && Elf.bytes c.bytes (p+i) != Elf.bytes d.data i) = true then (pure (ForInStep.done (some false,())) : Id _) else pure (ForInStep.yield (none,()))
  have ok := loop_result (A := forIn cs (⟨Array.replicate d.size 0⟩ : ByteArray) mark) (B := fun free => forIn [:d.size] ((none : Option Bool),()) (test free))
    (fun _ _ => rfl) ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  replace ok : (match (forIn (List.range' 0 d.size 1) ((none : Option Bool),()) (test marked)).run.1 with
      | some r => r
      | none => true) = true := by simpa [Std.Legacy.Range.size] using ok
  have none_ := no_fault ok j (by simp [List.mem_range'_1,lt])
  have zero : marked[j]! = 0 := by
    obtain ⟨inside,value⟩ := Array.getElem?_eq_some_iff.mp marks
    rw [getElem!_pos marked j inside]
    exact value
  rw [zero] at none_
  simpa using none_

/-- A byte that no change covers is that of the input. -/
theorem copied_byte (h : Alone c β) {i base p : Nat} {cs : List Case.Change} (s : Stored c i base cs p) {j : Nat} (lt : j < (c.data i).size)
    (free : ∀ ch ∈ cs, ¬(ch.1 ≤ j ∧ j < ch.1+ch.2)) : (image c β).memory (base+j) = some (.byte (Elf.bytes (c.data i).data j)) := by
  have same : Elf.bytes c.bytes (p+j) = Elf.bytes (c.data i).data j := by
    exact copies_byte s.copies lt free
  have still : Still c.view (base+j) 1 := by
    intro e mem
    apply Classical.byContradiction
    intro hit
    rcases s.written e mem with a | b | ⟨r,_,at_,ch,mem,lo,hi⟩
    · omega
    · omega
    · refine free ch mem ⟨?_,?_⟩ <;> omega
  have := h.still_byte still (i := 0) (by decide)
  rw [Nat.add_zero] at this
  rw [this,offset_mapped h.reads h.loads s.near lt,Option.map_some,← byte_eq,same]

/-! ## The references of a section -/

/-- The replacement `k` of the short description for relocation `r` of section `s`. -/
def swapAt (o : Object) (s gap : Nat) (k : Option Nat) (r : Reloc) : Option Short.Change :=
  k.bind fun k => (changes gap r.kind (o.byteAt s) r.offset)[k]?

/-- `Linked` for one relocation of a section at `base`, with a chosen replacement. -/
def LinkedAt (x : Inputs) (l : Layout) (β : Nat) (c : Case) (base o s gap : Nat) (k : Option Nat) (r : Reloc) : Prop :=
  ∃ t kind size, Refers x o r.symbol t kind ∧ Sized x o r.symbol size ∧
    let means := fun q p addend => let u := spot x t kind addend; Means x (running c β) (l.shift β) gap u.1 kind size q u.2 (β+p)
    match k with
    | none => means r.kind (base+r.offset) r.addend ∨ Runs x (running c β) (l.shift β) t kind (x[o]!.byteAt s) r.kind r.offset r.addend (β+(base+r.offset))
    | some _ => ∃ e ∈ swapAt x[o]! s gap k r, let a := base+(r.offset-e.back)
        e.back ≤ r.offset ∧
        (∀ i < e.code.length, (∀ f ∈ e.field, i < f.1 ∨ f.1+4 ≤ i) → (image c β).memory (a+i) = some (.byte (e.code[i]!))) ∧
        ∀ f ∈ e.field, means f.2.1 (a+f.1) (r.addend+f.2.2)

/-- The bytes that belong to relocation `r`, with a chosen replacement. -/
def coversAt (o : Object) (s gap : Nat) (k : Option Nat) (r : Reloc) (i : Nat) : Prop :=
  match swapAt o s gap k r with
  | some e => r.offset ≤ i+e.back ∧ i+e.back < r.offset+e.code.length
  | none => ∃ f ∈ formula r.kind, r.offset ≤ i ∧ i < r.offset+f.2.1

/-- What the two descriptions know about all relocations of a section, without those of calls that go away with the access to a thread-local variable before them. -/
def KnownAll (x : Inputs) (l : Layout) (β : Nat) (c : Case) (base o : Nat) (d : SystemLink.Contribution) (from_ : Option Nat) (gap : Nat) : Prop :=
  ∀ n < d.relocs.size, Case.follows d n = false → ∃ t kind size, Refers x o d.relocs[n]!.symbol t kind ∧ Sized x o d.relocs[n]!.symbol size ∧
    Known x l β c base o d from_ d.relocs[n]! t kind size gap

theorem found_once {base file : Nat} {d : SystemLink.Contribution} {from_ : Option Nat} {n : Nat} {a b : Bool} {ch new : Case.Change}
    (one : Found c base file d from_ n a ch) (two : Found c base file d from_ n b new) : ch = new := by
  unfold Found at one two
  dsimp only at one two
  split at one
  · rename_i thread
    rw [ite_eq_left thread] at two
    obtain ⟨acc,found,_,rfl,_⟩ := one
    obtain ⟨acc',found',_,rfl,_⟩ := two
    cases found.symm.trans found'
    rfl
  · rename_i thread
    rw [ite_eq_right thread] at two
    obtain ⟨_,rule,known,field⟩ := one
    obtain ⟨_,rule',known',field'⟩ := two
    cases known.symm.trans known'
    cases field.symm.trans field'
    rfl

/-- All relocations of a section are right, wherever the program is. `pick` chooses the replacements, which don't depend on that. -/
theorem stored_links {fit : Nat → Prop} {zero_ : Nat} (some_ : fit zero_) (h : ∀ β, fit β → Alone c β) {i base p o s gap : Nat} {cs : List Case.Change} (st : Stored c i base cs p)
    (file : c.program.atoms[i]!.file = o) (k : Contents x[o]! s (c.data i)) (stored : x[o]!.sections[s]!.zeros = false)
    (gaps : ∀ from_, (∀ n < (c.data i).relocs.size, anchor c o (c.data i).relocs[n]! = true →
        ∃ acc, c.access base o (c.data i) (c.data i).relocs[n]! (c.data i).relocs[n+1]? none = some acc ∧ acc.start = from_) → ((∀ n < (c.data i).relocs.size, anchor c o (c.data i).relocs[n]! = false) → from_ = none) →
      ((if (c.data i).code then from_.getD c.block.2 else c.block.1 : Nat) : Int)+gap = threadPointer (headers c.bytes) ∧ ∀ β, fit β → KnownAll x l β c base o (c.data i) from_ gap)
    (single : ∀ n, n+1 < (c.data i).relocs.size → Case.follows (c.data i) (n+1) = true → (c.data i).relocs[n+1]!.code ∉ [19,20,34,35,45]) :
    ∃ pick : Nat → Option Nat, (∀ β, fit β →
      (∀ n r, x[o]!.relocs[s]![n]? = some r → Case.follows (c.data i) n = false ∧ LinkedAt x l β c base o s gap (pick n) r ∨
        n ≠ 0 ∧ pick n = none ∧ ∃ q e, x[o]!.relocs[s]![n-1]? = some q ∧ swapAt x[o]! s gap (pick (n-1)) q = some e ∧ e.call = true ∧ q.offset < r.offset ∧
          r.offset+e.back < q.offset+e.code.length) ∧
      (∀ ch ∈ cs, ∃ n r, x[o]!.relocs[s]![n]? = some r ∧ LinkedAt x l β c base o s gap (pick n) r ∧ ∀ j, ch.1 ≤ j ∧ j < ch.1+ch.2 → coversAt x[o]! s gap (pick n) r j)) ∧
      -- All code for descriptors is replaced.
      ∀ n r, x[o]!.relocs[s]![n]? = some r → r.kind ∈ [34,35,45] → (pick n).isSome = true := by
  have changed := st.changes
  rw [file] at changed
  obtain ⟨from_,anchors,unanchored,skipped,zero,all,made⟩ := changes_each changed
  obtain ⟨start,known⟩ := gaps from_ anchors unanchored
  have start : ∀ {β}, ((if (c.data i).code then from_.getD c.block.2 else c.block.1 : Nat) : Int)+gap = threadPointer (image c β).headers := by
    intro β
    rw [image_headers]
    exact start
  generalize same : c.data i = d at *
  have old : Elf.bytes d.data = x[o]!.byteAt s := funext (k.data stored)
  have listed : ∀ {n : Nat} {r : Reloc}, x[o]!.relocs[s]![n]? = some r ↔ n < d.relocs.size ∧ r = ⟨d.relocs[n]!.offset,d.relocs[n]!.code,d.relocs[n]!.symbol,d.relocs[n]!.addend⟩ := by
    intro n r
    rw [k.relocs,List.getElem?_map,Array.getElem?_toList]
    by_cases lt : n < d.relocs.size
    · rw [getElem!_pos d.relocs n lt,Array.getElem?_eq_getElem lt]
      simp [lt,eq_comm]
    · rw [Array.getElem?_eq_none (by omega)]
      simp [lt]
  have before_ : ∀ {m}, m+1 < d.relocs.size → skipped (m+1) = true → skipped m = false := by
    intro m lt no
    cases yes : skipped m with
    | false => rfl
    | true =>
      have := all m (by omega)
      rw [ite_eq_left yes] at this
      rw [this] at no; cases no
  -- The relocation behind an access that takes a call is the one of the call.
  have free : ∀ n, n < d.relocs.size → skipped n = false → Case.follows d n = false := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n before =>
    cases n with
    | zero => exact fun _ _ => rfl
    | succ m =>
      intro lt no
      rw [Bool.eq_false_iff]
      intro follows
      have code : d.relocs[m]!.code = 19 ∨ d.relocs[m]!.code = 20 := by simpa [Case.follows] using follows
      cases sm : skipped m with
      | false =>
        have here := all m (by omega)
        rw [ite_eq_right (by simp [sm])] at here
        obtain ⟨ch,_,found⟩ := here
        obtain ⟨_,_,_,_,_,known⟩ := known _ some_ m (by omega) (before m (by omega) (by omega) sm)
        obtain ⟨_,_,_,_,takes⟩ := found_settled (h _ some_) known (anchors m (by omega)) start found
        rw [no] at takes
        cases takes code
      | true =>
        have pos : m ≠ 0 := fun e => by rw [e,zero] at sm; cases sm
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
        have sj := before_ (by omega) sm
        have here := all j (by omega)
        rw [ite_eq_right (by simp [sj])] at here
        obtain ⟨ch,_,found⟩ := here
        obtain ⟨_,_,_,_,_,known⟩ := known _ some_ j (by omega) (before j (by omega) (by omega) sj)
        obtain ⟨_,_,next,_⟩ := found_settled (h _ some_) known (anchors j (by omega)) start found
        refine single j (by omega) ?_ (by rcases code with e | e <;> simp [e])
        simpa [Case.follows] using (next sm).1
  have settled : ∀ n, ∃ p : Option Nat, ∀ β, fit β → n < d.relocs.size → skipped n = false → ∃ ch ∈ cs, Found c base o d from_ n (skipped (n+1)) ch ∧
      ∃ t kind size, Refers x o d.relocs[n]!.symbol t kind ∧ Sized x o d.relocs[n]!.symbol size ∧
        Settled x l β c base d d.relocs[n]! t kind size gap (skipped (n+1)) p ch ∧
        (skipped (n+1) = true → (d.relocs[n]!.code = 19 ∨ d.relocs[n]!.code = 20) ∧
          ∃ y, d.relocs[n+1]? = some y ∧ d.relocs[n]!.offset < y.offset ∧ y.offset < ch.1+ch.2) ∧
        (d.relocs[n]!.code ∈ [34,35,45] → p.isSome = true) ∧ (d.relocs[n]!.code = 19 ∨ d.relocs[n]!.code = 20 → skipped (n+1) = true) := by
    intro n
    by_cases both : n < d.relocs.size ∧ skipped n = false
    · obtain ⟨lt,no⟩ := both
      have here := all n lt
      rw [ite_eq_right (by simp [no])] at here
      obtain ⟨ch,mem,found⟩ := here
      have each : ∀ β, fit β → ∃ p t kind size, Refers x o d.relocs[n]!.symbol t kind ∧ Sized x o d.relocs[n]!.symbol size ∧ _ := fun β ok =>
        let ⟨t,kind,size,refers,sized,known⟩ := known β ok n lt (free n lt no)
        let ⟨p,rest⟩ := found_settled (h β ok) known (anchors n lt) start found
        ⟨p,t,kind,size,refers,sized,rest⟩
      obtain ⟨p,_,_,_,_,_,first,next⟩ := each _ some_
      refine ⟨p,fun β ok _ _ => ?_⟩
      obtain ⟨_,t,kind,size,refers,sized,good,_⟩ := each β ok
      exact ⟨ch,mem,found,t,kind,size,refers,sized,settled_once good first,next⟩
    · exact ⟨none,fun _ _ lt no => absurd ⟨lt,no⟩ both⟩
  obtain ⟨choice,settled⟩ := Classical.axiomOfChoice settled
  let pick := fun n => if n < d.relocs.size ∧ skipped n = false then choice n else none
  have picked : ∀ {n}, n < d.relocs.size → skipped n = false → pick n = choice n := fun lt no => ite_eq_left ⟨lt,no⟩
  have swap : ∀ {n e : Nat} {p : Option Nat}, p = some e → (changes gap d.relocs[n]!.code (Elf.bytes d.data) d.relocs[n]!.offset)[e]? =
      swapAt x[o]! s gap p ⟨d.relocs[n]!.offset,d.relocs[n]!.code,d.relocs[n]!.symbol,d.relocs[n]!.addend⟩ := by
    intro n e p eq
    subst eq
    rw [old]
    rfl
  have linked : ∀ β, fit β → ∀ n, n < d.relocs.size → skipped n = false → LinkedAt x l β c base o s gap (pick n) ⟨d.relocs[n]!.offset,d.relocs[n]!.code,d.relocs[n]!.symbol,d.relocs[n]!.addend⟩ := by
    intro β ok n lt no
    obtain ⟨ch,_,_,t,kind,size,refers,sized,good,_⟩ := settled n β ok lt no
    rw [picked lt no]
    refine ⟨t,kind,size,refers,sized,?_⟩
    cases eq : choice n with
    | none => rw [eq] at good; exact good.2.2.imp id fun a => by rw [← old]; exact a
    | some q =>
      rw [eq] at good
      obtain ⟨e,at_,back,_,_,bytes,field⟩ := good
      exact ⟨e,(swap rfl).symm.trans at_,back,fun i lt out => (h β ok).there (bytes i lt out),field⟩
  refine ⟨pick,fun β ok => ⟨fun n r at_ => ?_,fun ch mem => ?_⟩,fun n r at_ which => ?_⟩
  · obtain ⟨lt,rfl⟩ := listed.mp at_
    cases no : skipped n with
    | false => exact .inl ⟨free n lt no,linked β ok n lt no⟩
    | true =>
      right
      have pos : n ≠ 0 := fun e => by rw [e,zero] at no; cases no
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
      have before := before_ lt no
      refine ⟨pos,by simp [pick,no],?_⟩
      obtain ⟨ch,_,_,t,kind,size,_,_,good,next⟩ := settled m β ok (by omega) before
      obtain ⟨_,y,at_,low,high⟩ := next.1 no
      have y_ : d.relocs[m+1]! = y := by rw [getElem!_def,at_]
      rw [Nat.succ_sub_one,picked (by omega) before]
      cases eq : choice m with
      | none => rw [eq] at good; rw [no] at good; cases good.1
      | some q =>
        rw [eq] at good
        obtain ⟨e,swapped,back,call,rfl,_,_⟩ := good
        refine ⟨_,e,listed.mpr ⟨by omega,rfl⟩,(swap rfl).symm.trans swapped,call.trans no,?_,?_⟩
        · dsimp only [Nat.succ_eq_add_one]; rw [y_]; exact low
        · dsimp only [Nat.succ_eq_add_one] at high ⊢; rw [y_]; omega
  · obtain ⟨n,lt,no,found⟩ := made ch mem
    refine ⟨n,_,listed.mpr ⟨lt,rfl⟩,linked β ok n lt no,fun j ⟨low,high⟩ => ?_⟩
    obtain ⟨new,_,again,t,kind,size,_,_,good,_⟩ := settled n β ok lt no
    obtain rfl := found_once found again
    rw [picked lt no]
    unfold coversAt
    cases eq : choice n with
    | none =>
      rw [eq] at good
      obtain ⟨_,⟨f,w,range,mine,rfl⟩,_⟩ := good
      exact ⟨(f,w,range),mine,low,high⟩
    | some q =>
      rw [eq] at good
      obtain ⟨e,swapped,back,_,rfl,_,_⟩ := good
      rw [← swap (n := n) rfl,swapped]
      dsimp only at low high ⊢
      omega
  · obtain ⟨lt,rfl⟩ := listed.mp at_
    cases no : skipped n with
    | false =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,there⟩ := settled n _ some_ lt no
      rw [picked lt no]
      exact there.1 which
    | true =>
      exfalso
      have pos : n ≠ 0 := fun e => by rw [e,zero] at no; cases no
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
      obtain ⟨_,_,_,_,_,_,_,_,_,next,_⟩ := settled m _ some_ (by omega) (before_ lt no)
      refine single m lt ?_ ?_
      · simpa [Case.follows] using (next no).1
      · change d.relocs[m+1]!.code ∈ [34,35,45] at which
        simp only [List.mem_cons,List.not_mem_nil,or_false] at which ⊢
        omega

/-! ## The clauses of `Program` for one section -/

theorem change_at {o s n : Nat} {r : Reloc} (at_ : x[o]!.relocs[s]![n]? = some r) :
    l.change x o s n = swapAt x[o]! s (l.gap o s) (l.changed o s n) r := by
  unfold Layout.change swapAt
  rw [at_]
  cases l.changed o s n <;> rfl

theorem flag_bits : ∀ (w code zeros : Bool), ∀ f < 8, f &&& ((4 ||| if w = true then 2 else 0) ||| if code = true then 1 else 0) =
    ((4 ||| if w = true then 2 else 0) ||| if code = true then 1 else 0) → (w = false → zeros = false → f &&& 2 = 0) → f &&& 3 ≠ 3 →
    f &&& 4 = 4 ∧ (w = true → f &&& 2 = 2) ∧ (f &&& 2 = 2 → w = true ∨ zeros = true) ∧ (code = true → f &&& 1 = 1) ∧ (w = true → f &&& 1 = 0) := by
  intro w code zeros f lt
  match f,lt with
  | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ => cases w <;> cases code <;> cases zeros <;> simp

/-- The layout has a section in one piece, at the address where the detailed description has it. -/
structure Whole (x : Inputs) (l : Layout) (c : Case) (q : Nat × Nat) (i : Nat) : Prop where
  atom : i < c.program.atoms.size ∧ c.program.atoms[i]!.file = q.1
  holds : c.holds i (l.start q) = true
  contents : Contents x[q.1]! q.2 (c.data i)
  merges : (x.at_ q).merges = false
  frames : (x.at_ q).frames = false
  place : ∀ j, l.place q.1 q.2 j = l.start q+j
  omits : ∀ j, l.omits q.1 q.2 j = false
  /-- Both see the same sections that linkers join. This is about the inputs only. -/
  joins : c.joined (c.data i) = true → Joins x (x.at_ q)

namespace Whole
variable {q : Nat × Nat} {i : Nat}

theorem size (w : Whole x l c q i) : (c.data i).size = (x.at_ q).size := w.contents.size
theorem writes (w : Whole x l c q i) : (c.data i).writes = (x.at_ q).writes := w.contents.writes
theorem code (w : Whole x l c q i) : (c.data i).code = (x.at_ q).code := w.contents.code
theorem tls (w : Whole x l c q i) : (c.data i).tls = (x.at_ q).threads := w.contents.tls
theorem zero (w : Whole x l c q i) : (c.data i).zero = (x.at_ q).zeros := w.contents.zero

theorem records (w : Whole x l c q i) : (x.at_ q).records x[q.1]! = [] := by
  unfold Section.records
  rw [w.frames]
  rfl

theorem aligned (w : Whole x l c q i) : ∀ j < (x.at_ q).size, l.omits q.1 q.2 j = false → j % max 1 (x.at_ q).align = 0 →
    j = 0 ∨ cut x[q.1]! (x.at_ q) j = true → l.place q.1 q.2 j % max 1 (x.at_ q).align = 0 := by
  intro j _ _ here _
  have := holds_align w.holds
  rw [w.contents.align] at this
  rw [w.place,Nat.add_mod,this,here]
  simp

theorem stored (h : Alone c β) (w : Whole x l c q i) (some_ : (x.at_ q).size ≠ 0) (zeros : (x.at_ q).zeros = false) :
    ∃ cs p, Stored c i (l.start q) cs p :=
  holds_stored h w.holds (by rw [w.size]; exact some_) (by rw [w.zero]; exact zeros)

/-- The program can do with the bytes what the section asks for, and no more. -/
theorem allowed (h : Alone c β) (w : Whole x l c q i) (split : ∀ g ∈ loads c.bytes, g.size ≠ 0 → g.flags &&& 3 ≠ 3) :
    ¬((x.at_ q).threads = true ∧ (x.at_ q).zeros = true) → ∀ j < (x.at_ q).size, l.omits q.1 q.2 j = false → let f := (image c β).access (l.place q.1 q.2 j)
      f &&& 4 = 4 ∧ ((x.at_ q).writes = true → f &&& 2 = 2) ∧ (f &&& 2 = 2 → (x.at_ q).writes = true ∨ (x.at_ q).zeros = true ∨ Joins x (x.at_ q)) ∧
        ((x.at_ q).code = true → f &&& 1 = 1) ∧ ((x.at_ q).writes = true → f &&& 1 = 0) := by
  intro plain j lt _
  have some_ : (c.data i).size ≠ 0 := by rw [w.size]; omega
  have access := holds_access w.holds some_ (by
    rw [w.zero,w.tls]
    rw [Bool.eq_false_iff]
    intro both
    rw [Bool.and_eq_true] at both
    exact plain ⟨both.2,both.1⟩)
  rw [w.writes,w.code,w.size] at access
  obtain ⟨g,mem,flags,low,high⟩ := allows_header h.reads access
  have at_ : (image c β).access (l.place q.1 q.2 j) = g.flags := by
    rw [w.place,image_access]
    exact access_header h.loads mem (by omega) (by omega)
  rw [at_]
  dsimp only
  have closed : ¬Joins x (x.at_ q) → (x.at_ q).writes = false → (x.at_ q).zeros = false → g.flags &&& 2 = 0 := by
    intro apart reads zeros
    obtain ⟨_,_,st⟩ := w.stored h (by rw [← w.size]; exact some_) zeros
    have fixed := (st.fixed (by rw [w.writes]; exact reads)).resolve_right fun j => apart (w.joins j)
    rw [c.writable_plain h.plain] at fixed
    rw [h.reads.access,List.any_map,List.any_eq_false] at fixed
    have := fixed g (mem_loads.mp mem).1
    simp only [Function.comp_apply,Header.segment,(mem_loads.mp mem).2,w.size] at this
    have inside : (decide (g.address < l.start q+(x.at_ q).size) && decide (l.start q < g.address+g.size)) = true := by simp; omega
    simp only [Bool.and_assoc,inside,Bool.and_true] at this
    simpa using this
  have no := split g mem (by omega)
  -- Only the three lowest bits matter.
  have mask : ∀ m, 7 &&& m = m → g.flags &&& m = (g.flags % 8) &&& m := fun m eq => by
    rw [show g.flags % 8 = g.flags &&& 7 from (Nat.and_two_pow_sub_one_eq_mod g.flags 3).symm,Nat.and_assoc,eq]
  rw [mask 3 (by decide)] at no
  rw [mask 4 (by decide),mask 2 (by decide),mask 1 (by decide)]
  rw [mask _ (by cases (x.at_ q).writes <;> cases (x.at_ q).code <;> decide)] at flags
  rw [mask 2 (by decide)] at closed
  have small : g.flags % 8 < 8 := Nat.mod_lt _ (by decide)
  by_cases together : Joins x (x.at_ q)
  · obtain ⟨a,b,_,d,e⟩ := flag_bits _ _ true _ small flags (fun _ no => by cases no) no
    exact ⟨a,b,fun _ => .inr (.inr together),d,e⟩
  · obtain ⟨a,b,z,d,e⟩ := flag_bits _ _ _ _ small flags (closed together) no
    exact ⟨a,b,fun yes => (z yes).imp id .inl,d,e⟩

/-- What `stored_links` says, for the replacements of the layout. -/
def Sound (x : Inputs) (l : Layout) (β : Nat) (c : Case) (q : Nat × Nat) (i : Nat) (cs : List Case.Change) : Prop :=
  let o := q.1; let s := q.2; let pick := l.changed o s; let gap := l.gap o s
  (∀ n r, x[o]!.relocs[s]![n]? = some r → Case.follows (c.data i) n = false ∧ LinkedAt x l β c (l.start q) o s gap (pick n) r ∨
    n ≠ 0 ∧ pick n = none ∧ ∃ q e, x[o]!.relocs[s]![n-1]? = some q ∧ swapAt x[o]! s gap (pick (n-1)) q = some e ∧ e.call = true ∧ q.offset < r.offset ∧
      r.offset+e.back < q.offset+e.code.length) ∧
  ∀ ch ∈ cs, ∃ n r, x[o]!.relocs[s]![n]? = some r ∧ LinkedAt x l β c (l.start q) o s gap (pick n) r ∧
    ∀ j, ch.1 ≤ j ∧ j < ch.1+ch.2 → coversAt x[o]! s gap (pick n) r j

theorem copied (h : Alone c β) (w : Whole x l c q i) (sound : ∀ cs p, Stored c i (l.start q) cs p → Sound x l β c q i cs) :
    ¬((x.at_ q).threads = true ∧ (x.at_ q).zeros = true) → ∀ j < (x.at_ q).size, l.omits q.1 q.2 j = false → ¬l.relocated x q.1 q.2 j →
      (image c β).memory (l.place q.1 q.2 j) = some (.byte (if (x.at_ q).zeros then 0 else x[q.1]!.byteAt q.2 j)) := by
  intro plain j lt _ out
  have some_ : (c.data i).size ≠ 0 := by rw [w.size]; omega
  rw [w.place]
  cases zeros : (x.at_ q).zeros with
  | true =>
    have tls : (c.data i).tls = false := by
      rw [w.tls,Bool.eq_false_iff]
      exact fun yes => plain ⟨yes,zeros⟩
    obtain ⟨clear,still⟩ := holds_zero w.holds some_ (by rw [w.zero]; exact zeros) tls
    rw [h.still_byte (h.still still) (by rw [w.size]; exact lt),zeros_mapped h.reads h.loads clear (by rw [w.size]; exact lt)]
    rfl
  | false =>
    obtain ⟨cs,p,st⟩ := w.stored h (by omega) zeros
    rw [copied_byte h st (by rw [w.size]; exact lt) (fun ch mem hit => ?_),w.contents.data zeros]
    · rfl
    · obtain ⟨n,r,at_,_,covers⟩ := (sound cs p st).2 ch mem
      apply out
      refine .inr ⟨(r,n),List.mem_zipIdx_iff_getElem?.mpr at_,?_⟩
      have := covers j hit
      unfold coversAt at this
      rw [← change_at at_] at this
      exact this

theorem linked (w : Whole x l c q i) {cs : List Case.Change} (sound : Sound x l β c q i cs)
    (has : ∀ (n : Nat) (r : Reloc) (t : Target) (kind : Nat), x[q.1]!.relocs[q.2]![n]? = some r → Case.follows (c.data i) n = false → Refers x q.1 r.symbol t kind → (l.shift β).Has x (running c β) (spot x t kind r.addend).1) :
    ∀ r ∈ x[q.1]!.relocs[q.2]!.zipIdx, l.omits q.1 q.2 r.1.offset = true ∨ Linked x (running c β) (l.shift β) q.1 q.2 r.2 r.1 := by
  intro ⟨r,n⟩ mem
  have at_ := List.mem_zipIdx_iff_getElem?.mp mem
  right
  rcases sound.1 n r at_ with ⟨free,t,kind,size,refers,sized,means⟩ | ⟨pos,_,r',e,before,swap,call,low,high⟩
  · right
    refine ⟨t,kind,size,refers,sized,has n r t kind at_ free refers,?_⟩
    dsimp only at means ⊢
    rw [show (l.shift β).changed q.1 q.2 n = l.changed q.1 q.2 n from rfl]
    cases eq : l.changed q.1 q.2 n with
    | none =>
      rw [eq] at means
      show Means x _ _ _ _ _ _ _ _ (β+l.place q.1 q.2 r.offset) ∨ Runs x _ _ _ _ _ _ _ _ (β+l.place q.1 q.2 r.offset)
      rw [w.place]
      exact means
    | some k =>
      rw [eq] at means
      obtain ⟨e,swap,back,bytes,field⟩ := means
      have change : l.change x q.1 q.2 n = some e := by rw [change_at at_,eq]; exact swap
      refine ⟨e,change,back,fun i lt out => ?_,fun f hf => ?_⟩
      · show (image c β).memory.lift β (β+l.place q.1 q.2 (r.offset-e.back)+i) = _
        rw [w.place]
        exact (lift_offset ..).trans (by rw [bytes i lt out]; rfl)
      · have := field f hf
        show Means x _ _ _ _ _ _ _ _ (β+l.place q.1 q.2 (r.offset-e.back)+f.1)
        rw [w.place,Nat.add_assoc]
        exact this
  · left
    show l.gone x q.1 q.2 n = true
    unfold Layout.gone
    rw [change_at before,swap]
    replace at_ : x[q.1]!.relocs[q.2]![n]? = some r := at_
    simp only [at_,before,Option.map_some,Option.getD_some,Option.any_some,call,Bool.true_and]
    simp [pos,low,high]

end Whole

end Short
