import ShortHaveProofs

/-! The references of the sections in one piece, with what the linker replaced around them. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open LinkReference.TlsLower (Form gdForm)
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {common : Nat × Nat → Option Name} {changed : Nat → Nat → Nat → Option Nat}

/-! ## The block of thread-local variables -/

theorem block_start (h : Alone c β) (pages : c.pages = true) : c.block.1 = (template (image c β).headers).elim 0 (·.address) := by
  rw [image_headers]
  unfold Case.block View.template
  rw [h.reads.access]
  cases found : ((headers c.bytes).map fun h => (h.segment,h.flags,h.align)).find? (·.1.kind == 7) with
  | none =>
    have none_ : (headers c.bytes).filter (·.kind == 7) = [] := by
      refine List.filter_eq_nil_iff.mpr fun g mem => ?_
      have := List.find?_eq_none.mp found _ (List.mem_map_of_mem mem)
      exact this
    unfold template
    rw [none_]
    rfl
  | some q =>
    obtain ⟨g,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have is : g.kind = 7 := by simpa [Header.segment] using List.find?_some found
    have one := Placed.only h pages (k := 7) (by simp) mem is
    unfold template
    rw [one]
    rfl

theorem block_size (k : Checked c) : threadSize (headers c.bytes) = c.block.2-c.block.1 := by
  have a := block_pointer (k.alone 0 fit_zero) k.pages k.headers
  have b := block_start (k.alone 0 fit_zero) k.pages
  rw [image_headers] at a b
  unfold threadSize
  rw [a,b]

theorem block_order (k : Checked c) : c.block.1 ≤ c.block.2 := by
  rw [block_pointer (k.alone 0 fit_zero) k.pages k.headers,block_start (k.alone 0 fit_zero) k.pages]
  unfold threadPointer
  cases template (image c 0).headers with
  | none => exact Nat.le_refl _
  | some g =>
    simp only [Option.elim_some]
    unfold up
    have pos : 0 < max 1 g.align := by omega
    have := Nat.lt_div_mul_add (a := g.address+g.size+max 1 g.align-1) pos
    omega

/-! ## What the checker tests about one section -/

theorem replaces_of {i base : Nat} (k : Checked c) (mem : (i,base) ∈ c.present) (whole : Case.whole (c.data i) = true) :
    c.replaces base (c.data i) = true ∧ c.counts base c.program.atoms[i]!.file (c.data i) = true := by
  have := List.all_eq_true.mp k.replacing _ mem
  dsimp only at this
  rw [whole] at this
  simpa using this

/-- `Case.replaces` for one relocation. -/
structure Replacing (c : Case) (base : Nat) (d : SystemLink.Contribution) (n : Nat) : Prop where
  code : d.relocs[n]!.code ∈ [9,35,41,42,43] → d.writes = false ∧ c.writable base d.size = false ∧ (d.relocs[n]!.code ≠ 35 → d.relocs[n]!.offset+4 ≤ d.size)
  next : d.relocs[n]!.code = 19 ∨ d.relocs[n]!.code = 20 → ∀ y, d.relocs[n+1]? = some y → y.code ∉ [19,20,34,35,45]
  kept : d.relocs[n]!.code = 19 ∨ d.relocs[n]!.code = 20 →
    (3 ≤ d.relocs[n]!.offset && c.has (base+d.relocs[n]!.offset-3) (beforeOf d d.relocs[n]! 3) && c.file.still (base+d.relocs[n]!.offset) 4) = false
  general : d.relocs[n]!.code = 19 → ∀ f callee, (gdForm (beforeOf d d.relocs[n]! 4) (afterOf d d.relocs[n]!)).or (gdForm (beforeOf d d.relocs[n]! 3) (afterOf d d.relocs[n]!)) = some (f,callee) →
    (valueOf c base d.relocs[n]! f).isSome = true
  descriptor : ∀ m, d.relocs[n]!.code = 34 ∧ m = 3 ∨ d.relocs[n]!.code = 45 ∧ m = 4 → m ≤ d.relocs[n]!.offset →
    c.has (base+d.relocs[n]!.offset-m) (beforeOf d d.relocs[n]! m) = false ∧ c.has (base+d.relocs[n]!.offset-m) ((beforeOf d d.relocs[n]! m).set (m-2) 0x8b) = false
  marker : d.relocs[n]!.code = 35 → c.has (base+d.relocs[n]!.offset) [0xff,0x10] = false

theorem replacing_of {base : Nat} {d : SystemLink.Contribution} (ok : c.replaces base d = true) {n : Nat} (lt : n < d.relocs.size) : Replacing c base d n := by
  unfold Case.replaces at ok
  rw [Bool.and_eq_true] at ok
  have ok := List.all_eq_true.mp ok.2 n (List.mem_range.mpr lt)
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩ := ok
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro which
    rw [List.contains_iff_mem.mpr which] at a1
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at a1
    exact ⟨a1.1.1,a1.1.2,fun ne => a1.2.resolve_left ne⟩
  · intro which y at_ mem
    rw [show (d.relocs[n]!.code == 19 || d.relocs[n]!.code == 20) = true by simpa using which,at_] at a2
    simp only [Bool.not_true,Bool.false_or,Option.any_some,Bool.not_eq_true'] at a2
    rw [List.contains_iff_mem.mpr mem] at a2; cases a2
  · intro which
    rw [show (d.relocs[n]!.code == 19 || d.relocs[n]!.code == 20) = true by simpa using which] at a3
    simp only [Bool.not_true,Bool.false_or,Bool.not_eq_true'] at a3
    exact a3
  · intro which f callee form
    rw [which] at a4
    simp only [bne_self_eq_false,Bool.false_or] at a4
    replace a4 : ((gdForm (beforeOf d d.relocs[n]! 4) (afterOf d d.relocs[n]!)).or (gdForm (beforeOf d d.relocs[n]! 3) (afterOf d d.relocs[n]!))).all (fun f => (valueOf c base d.relocs[n]! f.1).isSome) = true := a4
    rw [form] at a4
    exact a4
  · intro m which le
    rcases which with ⟨e,rfl⟩ | ⟨e,rfl⟩
    · rw [e] at a5
      simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true'] at a5
      rcases a5 with no | no | yes
      · cases no
      · simp only [beq_self_eq_true,ite_true] at no; omega
      · exact yes
    · rw [e] at a5
      simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true'] at a5
      rcases a5 with no | no | yes
      · cases no
      · simp at no; omega
      · exact yes
  · intro which
    rw [which] at a6
    simpa using a6

/-- Where the offsets of a section count from. -/
theorem counts_of {base file : Nat} {d : SystemLink.Contribution} (ok : c.counts base file d = true) : ∃ all, c.starts base file d = some all ∧
    (all.headD none = none ∨ (d.code = true ∧ c.view.template.isSome = true) ∧ (all.headD none = some c.block.1 ∨ all.headD none = some c.block.2)) ∧
    ∀ r ∈ d.relocs, c.label (c.link.key file r.symbol) = Case.moduleBase → c.view.template.isSome = true ∧ (∃ moves, c.place (c.link.key file r.symbol) = .layout moves) ∧
      c.places.edge[Case.moduleBase]? = some (if d.code then (all.headD none).getD c.block.2 else c.block.1) := by
  unfold Case.counts at ok
  obtain ⟨all,starts,ok⟩ := any_some ok
  dsimp only at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨⟨from_,code⟩,names⟩ := ok
  refine ⟨all,starts,?_,fun r mr is => ?_⟩
  · cases e : all.headD none with
    | none => exact .inl rfl
    | some a =>
      rw [e] at from_ code
      simp only [Option.all_some,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at from_
      refine .inr ⟨⟨code.resolve_right (by simp),from_.1⟩,?_⟩
      exact from_.2.imp (congrArg some) (congrArg some)
  · have := Array.all_eq_true_iff_forall_mem.mp names r mr
    rw [is] at this
    simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at this
    refine ⟨this.1.1,?_,this.2⟩
    have place := this.1.2
    split at place
    · rename_i moves e; exact ⟨moves,e⟩
    · cases place

/-- The relocations that `changes_each` asks for are those of `Case.starts`. -/
theorem starts_from {base file : Nat} {d : SystemLink.Contribution} {all : List (Option Nat)} (starts : c.starts base file d = some all) {from_ : Option Nat}
    (anchors : ∀ n < d.relocs.size, anchor c file d.relocs[n]! = true → ∃ acc, c.access base file d d.relocs[n]! d.relocs[n+1]? none = some acc ∧ acc.start = from_)
    (none_ : (∀ n < d.relocs.size, anchor c file d.relocs[n]! = false) → from_ = none) : from_ = all.headD none := by
  replace starts : ((List.range d.relocs.size).filter fun n => anchor c file d.relocs[n]!).mapM
    (fun n => (c.access base file d d.relocs[n]! d.relocs[n+1]? none).map (·.start)) = some all := starts
  cases l : (List.range d.relocs.size).filter fun n => anchor c file d.relocs[n]! with
  | nil =>
    rw [l] at starts
    cases starts
    refine none_ fun n lt => ?_
    have := List.filter_eq_nil_iff.mp l n (List.mem_range.mpr lt)
    simpa using this
  | cons m ms =>
    rw [l,List.mapM_cons] at starts
    obtain ⟨a,one,starts⟩ := Option.bind_eq_some_iff.mp starts
    obtain ⟨as,_,starts⟩ := Option.bind_eq_some_iff.mp starts
    cases starts
    have mem : m ∈ (List.range d.relocs.size).filter fun n => anchor c file d.relocs[n]! := by rw [l]; exact List.mem_cons_self
    obtain ⟨lt,yes⟩ := List.mem_filter.mp mem
    obtain ⟨acc,access,rfl⟩ := anchors m (List.mem_range.mp lt) yes
    rw [access] at one
    cases one
    rfl

/-! ## One section -/

/-- What the reference of a relocation is, and that the section may have it. -/
theorem refers_at (k : Checked c) {i base : Nat} (mem : (i,base) ∈ c.present) {n : Nat} (lt : n < (c.data i).relocs.size) (free : Case.follows (c.data i) n = false) :
    Referring c c.program.atoms[i]!.file (c.data i) (c.data i).relocs[n]! ∧ (SystemLink.Frames.named c.program.atoms[i]!.data = true ∨
      c.targets (c.link.key c.program.atoms[i]!.file (c.data i).relocs[n]!.symbol) (c.data i).relocs[n]!.addend = true) := by
  obtain ⟨li,at_⟩ := mem_present.mp mem
  have here : c.places.base.contains (c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) = true := by
    rw [← Std.HashMap.isSome_getElem?_eq_contains,at_]; rfl
  have ok := List.all_eq_true.mp k.referring i (List.mem_range.mpr li)
  dsimp only at ok
  rw [here,Bool.or_true,Bool.not_true,Bool.false_or] at ok
  have ok := List.all_eq_true.mp ok n (List.mem_range.mpr lt)
  rw [free,ite_eq_right Bool.false_ne_true,Bool.and_eq_true] at ok
  exact ⟨referring_of ok.1,by simpa using ok.2⟩

/-- For which sections the linker can replace code. -/
def Coded (x : Inputs) (q : Nat × Nat) : Prop := (x.at_ q).merges = false ∧ (x.at_ q).frames = false ∧ (x.at_ q).zeros = false ∧ (x.at_ q).size ≠ 0

/-- All references of a section in one piece are right, for some replacements. -/
theorem sound_at (src : Sources x c common) (def_ : Defined x c common) (k : Checked c) {q : Nat × Nat} (mq : q ∈ keptIn x c) (coded : Coded x q) :
    ∃ pick : Nat → Option Nat, ∀ β, Fit c β → ∀ i cs p, (i,(layoutOf x c common changed).start q) ∈ c.present → from_ c i = q → Stored c i ((layoutOf x c common changed).start q) cs p →
      let l := layoutOf x c common changed
      ((∀ n r, x[q.1]!.relocs[q.2]![n]? = some r → Case.follows (c.data i) n = false ∧ LinkedAt x l β c (l.start q) q.1 q.2 (l.gap q.1 q.2) (pick n) r ∨
          n ≠ 0 ∧ pick n = none ∧ ∃ q' e, x[q.1]!.relocs[q.2]![n-1]? = some q' ∧ swapAt x[q.1]! q.2 (l.gap q.1 q.2) (pick (n-1)) q' = some e ∧ e.call = true ∧ q'.offset < r.offset ∧
            r.offset+e.back < q'.offset+e.code.length) ∧
        ∀ ch ∈ cs, ∃ n r, x[q.1]!.relocs[q.2]![n]? = some r ∧ LinkedAt x l β c (l.start q) q.1 q.2 (l.gap q.1 q.2) (pick n) r ∧
          ∀ j, ch.1 ≤ j ∧ j < ch.1+ch.2 → coversAt x[q.1]! q.2 (l.gap q.1 q.2) (pick n) r j) ∧
      ∀ n r, x[q.1]!.relocs[q.2]![n]? = some r → r.kind ∈ [34,35,45] → (pick n).isSome = true := by
  obtain ⟨merges,frames,zeros,some_⟩ := coded
  obtain ⟨i,mem,rfl,w,one⟩ := whole_at (common := common) (changed := changed) src k.complete k.listed k.sections k.stems mq merges frames
  obtain ⟨li,at_⟩ := mem_present.mp mem
  have hf := (mem_kept.mp mq).1
  obtain ⟨replaces,counts⟩ := replaces_of k mem one
  have pl := places (changed := changed) src k.complete k.listed k.sections k.stems
  have ad := addressed (changed := changed) src k.flat k.complete k.listed k.entries k.bounds
  have plain := fun q mq (yes : (x.at_ q).writes = true) => plain_of (q := q) src k mq (.inl yes)
  obtain ⟨all,starts,from_all,names⟩ := counts_of counts
  -- The start of the block for this section.
  have count : countOf c (from_ c i) = all.headD none := by
    unfold countOf
    rw [numbered_of k.complete li,Option.bind_some,show c.places.base[from_ c i]? = _ from at_]
    show ((c.starts _ c.program.atoms[i]!.file (c.data i)).getD []).headD none = _
    rw [Option.getD_some,starts]
    rfl
  have gap_ : (layoutOf x c common changed).gap (from_ c i).1 (from_ c i).2 = c.block.2-if (c.data i).code then (all.headD none).getD c.block.2 else c.block.1 := by
    rw [w.code,← count]
    rfl
  have order := block_order k
  have pointer := block_pointer (k.alone 0 fit_zero) k.pages k.headers
  rw [image_headers] at pointer
  obtain ⟨cs,p,st⟩ := w.stored (k.alone 0 fit_zero) some_ zeros
  obtain ⟨pick,linked,both⟩ := stored_links (l := layoutOf x c common changed) (gap := (layoutOf x c common changed).gap (from_ c i).1 (from_ c i).2) fit_zero k.alone st rfl w.contents zeros
    (by
      intro from_ anchors none_
      obtain rfl := starts_from starts anchors none_
      constructor
      · rw [gap_,← pointer]
        have : (if (c.data i).code then (all.headD none).getD c.block.2 else c.block.1) ≤ c.block.2 := by
          split
          · rcases from_all with e | ⟨_,e | e⟩ <;> rw [e]
            · exact Nat.le_refl _
            · exact order
            · exact Nat.le_refl _
          · exact order
        omega
      · intro β fit
        refine known_all (k.alone β fit) ad pl k.pages k.headers k.slots k.movable plain mem ?_ ?_
        · intro r mr which
          obtain ⟨n,lt,rfl⟩ := Array.getElem_of_mem mr
          have := (replacing_of replaces lt).code
          rw [getElem!_pos _ n lt] at this
          exact (this which).2.1
        · intro n lt free
          dsimp only
          obtain ⟨ok,_⟩ := refers_at k mem lt free
          obtain ⟨t,kind,size,refers,sized,refer,thread⟩ := written_of src def_ k.titled hf ok
          have rep := replacing_of replaces lt
          refine ⟨t,kind,size,⟨refers,sized,refer,thread,fun which => ⟨(rep.code which).1,(rep.code which).2.2⟩⟩,?_⟩
          refine ⟨fun e => ⟨rep.kept (.inl e),rep.general e⟩,fun e => rep.kept (.inr e),fun which => ⟨rep.descriptor,?_⟩,rep.marker⟩
          intro label m hm
          obtain ⟨some__,⟨moves,place⟩,edge⟩ := names _ (by rw [getElem!_pos _ n lt]; exact Array.getElem_mem lt) label
          rcases from_all with e | ⟨⟨code,_⟩,_⟩
          · rw [e] at hm; cases hm
          rw [code,ite_eq_left rfl,hm,Option.getD_some] at edge
          obtain ⟨_,_,refer⟩ := refer
          have meets := refer.meets
          rw [place] at meets
          cases meets with
          | edge is some_ =>
            unfold Layout.address
            dsimp only
            subst is
            rw [label] at some_ ⊢
            rw [show (purpose x (ascii Case.moduleBase)).isNone = false by cases h : purpose x (ascii Case.moduleBase) <;> simp_all]
            simp only [Bool.false_and,Bool.false_eq_true,ite_false]
            exact ⟨ad.moved edge (by simp [Case.nowhere,Case.moduleBase]),some__⟩)
    (by
      intro n lt follows mem
      have code : (c.data i).relocs[n]!.code = 19 ∨ (c.data i).relocs[n]!.code = 20 := by simpa [Case.follows] using follows
      exact (replacing_of replaces (by omega : n < (c.data i).relocs.size)).next code _ (by rw [getElem!_pos _ (n+1) lt]; exact Array.getElem?_eq_getElem lt) mem)
  refine ⟨pick,?_⟩
  intro β fit j cs' p' mj same st'
  cases atom_once k.complete (mem_present.mp mj).1 li same
  have e := st'.changes.symm.trans st.changes
  cases e
  exact ⟨linked β fit,both⟩

end Short
