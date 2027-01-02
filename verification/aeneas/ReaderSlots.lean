import ParseNames
import ReaderShort

/-! The reader of relocations keeps one table for each section that has one. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun

/-- Whatever the call returns has the property. -/
def Every {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ r, m = ok r → P r

namespace Every
variable {α β : Type} {P : α → Prop}

theorem value {x : α} (h : P x) : Every (ok x) P := fun _ e => same e ▸ h

theorem step {m : Result β} {k : β → Result α} (rest : ∀ x, m = ok x → Every (k x) P) : Every (Bind.bind m k) P := by
  intro r run
  obtain ⟨x,first,run⟩ := bind_ok.mp run
  exact rest x first r run

/-- The same if something is known of what the first call returns. -/
theorem next {Q : β → Prop} {m : Result β} {k : β → Result α} (h : Every m Q) (rest : ∀ x, Q x → Every (k x) P) : Every (Bind.bind m k) P :=
  step fun x first => rest x (h x first)

theorem either {c : Prop} [Decidable c] {a b : Result α} (x : c → Every a P) (y : ¬c → Every b P) : Every (if c then a else b) P := by
  by_cases h : c
  · rw [ite_eq_left h]; exact x h
  · rw [ite_eq_right h]; exact y h

/-- Go through all paths of a program. What is left are the claims about the values at their ends. -/
macro "paths" : tactic =>
  `(tactic| repeat' first
      | with_reducible exact Every.value rfl
      | with_reducible refine Every.value ?_
      | with_reducible_and_instances refine Every.step fun _ _ => ?_
      | with_reducible_and_instances refine Every.either (fun _ => ?_) (fun _ => ?_)
      | dsimp only [Aeneas.Std.uncurry]
      | split)

end Every

namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_relocations bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The loader maps the section. -/
def Loaded (x : Shdr) : Prop := (x.sh_flags &&& 2#u64) ≠ 0#u64

theorem loads_flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC; rfl

/-- What a table may change: it does not count itself, and only a table of a section that is not loaded can be left for later. -/
def Step (t : bald_input_relocations.Table) (f : Found) (l : Later (σ := σ)) (r : Later (σ := σ) × Found) : Prop :=
  r.2.stored = f.stored ∧ r.1.ranges = l.ranges ∧ r.1.short = l.short ∧ ∀ z ∈ r.1.lazy.val, z ∈ l.lazy.val ∨ (z.target.val = t.target.val % 2^32 ∧ ¬Loaded t.target_header)

omit [Calls σ] in
theorem Step.refl {t} {f : Found} {l : Later (σ := σ)} : Step t f l (l,f) := ⟨rfl,rfl,rfl,fun _ h => .inl h⟩

theorem not_loaded {x : Shdr} {i m : Std.U64} (flag : bald_elf_types.SHF_ALLOC = ok i) (masked : lift (x.sh_flags &&& i) = ok m)
    (no : ¬(m != 0#u64) = true) : ¬Loaded x := by
  intro loaded
  cases same (loads_flag.symm.trans flag)
  cases same masked
  exact no (by simpa [Loaded] using loaded)

theorem vec_next {T : Type} {it it' : alloc.vec.into_iter.IntoIter T} {o} (h : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it')) :
    o = none ∨ ∃ x, o = some x ∧ it.val = x :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · cases same h; exact .inl rfl
  · rename_i x xs is
    cases same h
    exact .inr ⟨x,rfl,is.trans (by simp)⟩

omit [Foreign σ] [Calls σ] in
theorem push_is {T : Type} {v w : alloc.vec.Vec T} {x} (put : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at put
  dsimp only at put
  split at put
  · cases same put; simp
  · simp at put

theorem pushed {storage : bald_input_storage.LinkStorage (σ := σ)} {t : Std.Usize} {i e lr}
    {v v' : alloc.vec.Vec (lazy.LazyRelocations (σ := σ))}
    (cast_ : lift (UScalar.cast .U32 t) = ok i) (new_ : lazy.LazyRelocations.new storage i e = ok lr)
    (put : alloc.vec.Vec.push v lr = ok v') : ∀ z ∈ v'.val, z ∈ v.val ∨ z.target.val = t.val % 2^32 := by
  unfold lazy.LazyRelocations.new at new_
  peel new_ with a _a
  cases same new_
  have all : ∃ x : lazy.LazyRelocations (σ := σ), x.target = i ∧ v'.val = v.val ++ [x] := by
    unfold alloc.vec.Vec.push at put
    dsimp only at put
    split at put
    · cases same put
      exact ⟨{ target := i, encoding := e, storage, decoded := a },rfl,by simp⟩
    · simp at put
  obtain ⟨x,is,all⟩ := all
  intro z mem
  rw [all,List.mem_append,List.mem_singleton] at mem
  rcases mem with mem | rfl
  · exact .inl mem
  · right
    rw [is,← same cast_]; simp [UScalar.cast_val_eq]

/-- Checking a table does not count it. -/
theorem check_table_keeps {q : Inputs (σ := σ)} {t rows c} {f : Found} {l : Later (σ := σ)} :
    Every (check_table (σ := σ) q t rows c f l) fun r => Step t f l r.2 := by
  unfold check_table
  paths
  all_goals exact ⟨rfl,rfl,rfl,fun _ h => .inl h⟩

theorem wire_table_keeps {q : Inputs (σ := σ)} {t w} {f : Found} {l : Later (σ := σ)} :
    Every (wire_table (σ := σ) q t w f l) fun r => Step t f l r.2 := by
  unfold wire_table
  paths
  all_goals try exact .refl
  rename_i i1 flag m masked no _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ counted v pushing _ _
  refine ⟨?_,rfl,rfl,fun z mem => ?_⟩
  · obtain ⟨_,go⟩ | ⟨_,go⟩ := tested counted
    · peel go with i sum
      cases same go; rfl
    · cases same go; rfl
  obtain ⟨_,go⟩ | ⟨_,go⟩ := tested pushing
  · peel go with i cast_
    peel go with lr new_
    exact (pushed cast_ new_ go z mem).imp_right fun e => ⟨e,not_loaded flag masked no⟩
  · cases same go
    exact .inl mem

theorem implicit_table_keeps {q : Inputs (σ := σ)} {t} {f : Found} {l : Later (σ := σ)} :
    Every (implicit_table (σ := σ) q t f l) fun r => Step t f l r.2 := by
  unfold implicit_table
  paths
  all_goals first | exact ⟨rfl,rfl,rfl,fun _ h => .inl h⟩ | exact ⟨rfl,rfl,rfl,fun z mem => (pushed ‹_› ‹_› ‹_› z mem).imp_right fun e => ⟨e,not_loaded ‹_› ‹_› ‹_›⟩⟩

/-- The rows of a RELA table are its records in the file. -/
def Records (d : Slice Std.U8) (x : Shdr) (rows : Relocations) : Prop :=
  ∃ bytes v, bald_binary_read.slice_u64 d x.sh_offset x.sh_size = ok (some bytes) ∧ rela_records (σ := σ) bytes = ok (some v) ∧ rows = .Full v

theorem rela_table_keeps {lld} {q : Inputs (σ := σ)} {t} {f : Found} {l : Later (σ := σ)} :
    Every (rela_table (σ := σ) lld q t f l) fun r => Step t f l r.2 := by
  unfold rela_table
  paths
  all_goals try exact .refl
  all_goals exact check_table_keeps _ ‹_›

theorem crel_table_keeps {lld} {q : Inputs (σ := σ)} {t : bald_input_relocations.Table} {f : Found} {l : Later (σ := σ)}
    (scanned : Loaded t.target_header → t.graph_source = true) :
    Every (crel_table (σ := σ) lld q t f l) fun r => Step t f l r.2 := by
  unfold crel_table
  paths
  all_goals try exact .refl
  all_goals try exact ⟨rfl,rfl,rfl,fun z mem => (pushed ‹_› ‹_› ‹_› z mem).imp_right fun e => ⟨e,fun l => ‹¬_› (scanned l)⟩⟩
  all_goals exact check_table_keeps _ ‹_›

theorem rela_table_gives {lld} {q : Inputs (σ := σ)} {t} {f f' : Found} {l l' : Later (σ := σ)} {rows}
    (h : rela_table (σ := σ) lld q t f l = ok (.Ok rows,l',f')) : Records (σ := σ) q.data t.header rows := by
  unfold rela_table at h
  -- LLD does not look at the size of an entry.
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  case' inr =>
    peel h with n _n
    peel h with m _m
    replace h := (tested h).resolve_left fun ⟨_,h⟩ => by
      repeat (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
      cases same h
    obtain ⟨_,h⟩ := h
  all_goals
    peel h with o there
    peel h with r named
    peel h with cf go
    obtain ⟨bytes,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr => peel h with r1 left; cases same h; exact (residual left).elim
    peel h with v read
    peel h with r1 some_
    peel h with cf1 go1
    obtain ⟨w,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
    case inr => peel h with r1 left; cases same h; exact (residual left).elim
    peel h with r2 _c
    obtain ⟨r2,f2⟩ := r2
    peel h with cf2 go2
    obtain ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go2
    case inr => peel h with r1 left; cases same h; exact (residual left).elim
    cases same h
    refine ⟨bytes,w,?_,?_,rfl⟩
    · cases o with
      | none => cases same named
      | some b => cases same named; exact there
    · cases v with
      | none =>
        simp only [core.option.Option.ok_or_else] at some_
        obtain ⟨_,_,some_⟩ := bind_ok.mp some_
        simp at some_
      | some b => cases same some_; exact read

/-- What one table gives: only for a loaded target, because the others have forms that are read later. With LLD's rules, a loaded section
can have a REL table, of which this says nothing more. -/
def GivesBy (lld : Bool) (q : Inputs (σ := σ)) (t : bald_input_relocations.Table) (rows : Relocations) : Prop := Loaded t.target_header →
  (t.header.sh_type.val = 4 ∧ Records (σ := σ) q.data t.header rows) ∨
    (t.header.sh_type.val ≠ 4 ∧ t.header.sh_type.val ≠ 9 ∧ t.graph_source = true ∧
      ((∃ f l r, crel_table (σ := σ) lld q t f l = ok (.Ok rows,r)) ∨ ShortTables.Decodes q.data t rows)) ∨
    (lld = true ∧ t.header.sh_type.val = 9)

theorem wire_table_loaded {q : Inputs (σ := σ)} {t w} {f f' : Found} {l l' : Later (σ := σ)} {rows}
    (h : wire_table (σ := σ) q t w f l = ok (.Ok rows,l',f')) : ¬Loaded t.target_header := by
  intro loaded
  unfold wire_table at h
  peel h with i flag
  cases same (loads_flag.symm.trans flag)
  peel h with m masked
  cases same masked
  obtain ⟨_,h⟩ | ⟨no,_⟩ := tested h
  · reject h
  · exact no (by simpa [Loaded] using loaded)

theorem implicit_table_loaded {q : Inputs (σ := σ)} {t} {f f' : Found} {l l' : Later (σ := σ)} {rows}
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) q.storage = ok false)
    (h : implicit_table (σ := σ) q t f l = ok (.Ok rows,l',f')) : ¬Loaded t.target_header := by
  intro loaded
  unfold implicit_table at h
  peel h with b mode
  cases same (gnu.symm.trans mode)
  obtain ⟨no,_⟩ | ⟨_,h⟩ := tested h
  · cases no
  skip h with _p
  peel h with i flag
  cases same (loads_flag.symm.trans flag)
  peel h with m masked
  cases same masked
  obtain ⟨_,h⟩ | ⟨no,_⟩ := tested h
  · reject h
  · exact no (by simpa [Loaded] using loaded)

/-- A sum that fits, with or without overflow checks. -/
macro "next1 " h:ident " using " b:term : tactic =>
  `(tactic| first | exact plus $h | exact wrapped $h $b)

/-- Only one of the two translations has the assertion that the slot is empty. -/
macro "asserted " h:ident " with " p:ident there:ident : tactic =>
  `(tactic| first
      | (peel $h with a at_
         peel $h with u zero
         have := (show massert _ = ok _ from zero)
         peel $h with $p $there)
      | peel $h with $p $there)

theorem install_ok {tables tables' : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)} {n n' : Std.Usize}
    {slots slots' : Slice Std.U32} {v : Std.Usize} {rows}
    (h : install tables n slots v rows = ok (tables',n',slots')) :
    n.val < tables.val.length ∧ n'.val = n.val + 1 ∧
      tables'.val = tables.val.set n.val (some rows) ∧ ∃ i : Std.U32, i.val = (n.val+1) % 2^32 ∧ slots'.val = slots.val.set v.val i := by
  unfold install at h
  asserted h with p there
  obtain ⟨mu,back⟩ := p
  dsimp only [Std.uncurry] at h
  peel h with p2 wrote
  obtain ⟨r,wb⟩ := p2
  dsimp only [Std.uncurry] at h
  peel h with n1 sum
  peel h with i cast_
  peel h with s1 up
  cases same h
  unfold Slice.index_mut_usize at there
  peel there with x0 got
  cases same there
  cases same wrote
  have held := (List.getElem?_eq_some_iff.mp (at_ok got)).1
  have sum : n'.val = n.val + 1 := by
    have room : n.val + (1#usize : Std.Usize).val ≤ tables.len.val := held
    next1 sum using room
  refine ⟨held,sum,by simp,i,?_,(slot_ok up).2⟩
  rw [← same cast_,← sum]; simp [UScalar.cast_val_eq]

open bald_input_relocation_rows.short (ShortRows)

abbrev Storage := Slice (core.mem.maybe_uninit.MaybeUninit Relocations)

/-- Installation either appends a table or names the complete new suffix
of the compact buffer. Both consume a previously vacant target. -/
def Put (tables : Storage) (n : Std.Usize) (slots : Slice Std.U32) (v : Std.Usize)
    (rs : Relocations) (tables' : Storage) (n' : Std.Usize) (slots' : Slice Std.U32)
    (ranges ranges' : Bool) (buf buf' : ShortRows) : Prop :=
  ranges' = ranges ∧
  ((buf' = buf ∧ install tables n slots v rs = ok (tables',n',slots')) ∨
    (ranges = true ∧ tables' = tables ∧ n' = n ∧ ∃ k rows, rs = .Compact rows ∧
      ShortTables.Code buf.rows.val.length rows.val.length k ∧ buf'.rows.val = buf.rows.val ++ rows.val ∧
      Slice.update slots v k = ok slots'))

omit [Calls σ] in
/-- After a table is read, it is stored. -/
theorem stored_ok {m : Result (core.result.Result Relocations anyhow.Error × Later (σ := σ) × Found)} {f f' : Found} {l l' : Later (σ := σ)}
    {tables tables'} {slots slots'} {v} {t : bald_input_relocations.Table}
    (keeps : Every m fun r => Step t f l r.2)
    (h : (do
      let (r,later1,found1) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let (tables1,i,slots1) ← install tables found1.stored slots v val
        ok (core.result.Result.Ok (),tables1,later1,slots1,{ found1 with stored := i })
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame anyhow.Error) residual
        ok (r1,tables,later1,slots,found1)) = ok (.Ok (),tables',l',slots',f')) :
    ∃ rows f1, m = ok (.Ok rows,f1) ∧ Put tables f.stored slots v rows tables' f'.stored slots' l.ranges l'.ranges l.short l'.short ∧
      ∀ z ∈ l'.lazy.val, z ∈ l.lazy.val ∨ (z.target.val = t.target.val % 2^32 ∧ ¬Loaded t.target_header) := by
  peel h with p run
  obtain ⟨r,l1,f1⟩ := p
  dsimp only [Std.uncurry] at h
  peel h with cf go
  obtain ⟨rows,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · peel h with p2 put
    obtain ⟨t1,i,s1⟩ := p2
    cases same h
    have step := keeps _ run
    exact ⟨rows,(l',f1),run,⟨step.2.1,.inl ⟨step.2.2.1,by
      rw [← show f1.stored = f.stored from step.1]; exact put⟩⟩,step.2.2.2⟩
  · peel h with r1 left
    cases same h
    exact (residual left).elim

theorem scanned_ok {x : Shdr} {b} (h : bald_section_class.gc_source_header x = ok b) (loaded : Loaded x) : b = true := by
  unfold bald_section_class.gc_source_header at h
  peel h with i flag
  cases same (loads_flag.symm.trans flag)
  peel h with i1 _1
  peel h with i2 m2
  peel h with i3 _3
  peel h with i4 m4
  peel h with i5 m5
  obtain ⟨_,h⟩ | ⟨no,_⟩ := tested h
  · exact (same h).symm
  · refine absurd ?_ loaded
    cases same m2
    cases same m4
    cases same m5
    have zero : (x.sh_flags.bv &&& (2#64 ||| i1.bv ||| i3.bv)) = 0#64 := by
      have e : x.sh_flags &&& (2#u64 ||| i1 ||| i3) = 0#u64 := by
        by_contra other
        exact no (by simpa only [bne_iff_ne] using other)
      exact congrArg UScalar.bv e
    rw [BitVec.and_or_distrib_left,BitVec.or_eq_zero_iff,BitVec.and_or_distrib_left,BitVec.or_eq_zero_iff] at zero
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat zero.1.1)

/-- What the reader does with one header, in either mode. -/
theorem read_table_by {lld} {q : Inputs (σ := σ)} {x} {f f' : Found} {l l' : Later (σ := σ)} {tables tables'} {slots slots'}
    (gnu : lld = false → bald_input_storage.LinkStorage.lld_input_validation (σ := σ) q.storage = ok false)
    (h : read_table (σ := σ) lld q x slots tables f l = ok (.Ok (),tables',l',slots',f')) :
    ∃ t : bald_input_relocations.Table, t.header = x ∧ t.target.val = x.sh_info.val ∧
      q.sections.val[x.sh_info.val]? = some t.target_header ∧ slots.val[t.target.val]? = some 0#u32 ∧
      (∃ rows, GivesBy lld q t rows ∧ Put tables f.stored slots t.target rows tables' f'.stored slots' l.ranges l'.ranges l.short l'.short) ∧
      ∀ z ∈ l'.lazy.val, z ∈ l.lazy.val ∨ (z.target.val = t.target.val % 2^32 ∧ ¬Loaded t.target_header) := by
  unfold read_table at h
  peel h with target named
  peel h with o there
  peel h with o1 kept
  cases o1 with
  | none => reject h
  | some y =>
  peel h with g _g
  peel h with o2 free
  cases o2 with
  | none => reject h
  | some v =>
  peel h with link _l
  have target_is : target.val = x.sh_info.val := by
    rw [← same named]; simp
  have here : q.sections.val[x.sh_info.val]? = some y := by
    have e : o = some y := by
      cases o with
      | none => simp [core.option.Option.filter] at kept
      | some z =>
        dsimp only [core.option.Option.filter] at kept
        peel kept with b _b
        cases b
        · cases same kept
        · exact same kept
    rw [← e,← target_is]
    exact (got there).symm
  have same_ : v = target ∧ slots.val[target.val]? = some 0#u32 := by
    unfold VacantTarget.check at free
    peel free with i empty
    unfold core.bool.Bool.then_some at free
    split at free
    · rename_i zero
      cases same free
      exact ⟨rfl,by rw [at_ok empty,of_decide_eq_true zero]⟩
    · cases same free
  obtain ⟨same_,vacant⟩ := same_
  subst same_
  refine ⟨⟨x,v,y,g⟩,rfl,target_is,here,vacant,?_⟩
  -- The table links to the symbols of the object, or to a copy of them, which can be the one of an earlier table. LLD does not ask this of RELA.
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  case' inl =>
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  case' inl.inr | inr =>
    peel h with b _b
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    case' inl =>
      peel h with b1 _b1
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      case' inl =>
        peel h with r _r
        need h with _y
  all_goals
    -- Only a converted image has tables in the form of its input.
    split at h
    case' h_2 =>
      peel h with o4 form
      split at h
    case h_2 =>
      obtain ⟨rows,f1,run,put,later⟩ := stored_ok (t := ⟨x,v,y,g⟩) wire_table_keeps h
      exact ⟨⟨rows,fun loaded => (wire_table_loaded run loaded).elim,put⟩,later⟩
    all_goals
      obtain ⟨isRel,h⟩ | ⟨notRel,h⟩ := tested h
      · obtain ⟨rows,f1,run,put,later⟩ := stored_ok (t := ⟨x,v,y,g⟩) implicit_table_keeps h
        refine ⟨⟨rows,fun loaded => ?_,put⟩,later⟩
        cases lld
        · exact (implicit_table_loaded (gnu rfl) run loaded).elim
        · exact .inr (.inr ⟨rfl,by simp [isRel,bald_elf_types.SHT_REL]⟩)
      obtain ⟨isRela,h⟩ | ⟨notRela,h⟩ := tested h
      · obtain ⟨rows,f1,run,put,later⟩ := stored_ok (t := ⟨x,v,y,g⟩) rela_table_keeps h
        exact ⟨⟨rows,fun _ => .inl ⟨by simp [isRela,bald_elf_types.SHT_RELA],rela_table_gives run⟩,put⟩,later⟩
      · have kinds : x.sh_type.val ≠ 4 ∧ x.sh_type.val ≠ 9 :=
          ⟨fun _ => notRela (by simp only [bald_elf_types.SHT_RELA]; scalar_tac),
           fun _ => notRel (by simp only [bald_elf_types.SHT_REL]; scalar_tac)⟩
        peel h with p read
        obtain ⟨o,f2,l2⟩ := p
        dsimp only [Std.uncurry] at h
        have spec := ShortTables.read_spec read
        cases o with
        | none =>
          obtain ⟨ef,el⟩ := spec
          subst f2 l2
          obtain ⟨rows,f1,run,put,later⟩ := stored_ok (t := ⟨x,v,y,g⟩) (crel_table_keeps (scanned_ok _g)) h
          exact ⟨⟨rows,fun loaded => .inr (.inl ⟨kinds.1,kinds.2,scanned_ok _g loaded,.inl ⟨_,_,f1,run⟩⟩),put⟩,later⟩
        | some k =>
          peel h with s update
          cases same h
          obtain ⟨on,on',lazy_,_,n,_,scanned,rows,decoded,code,grown⟩ := spec
          refine ⟨⟨.Compact rows,fun _ => .inr (.inl ⟨kinds.1,kinds.2,scanned,.inr decoded⟩),
                   ⟨on'.trans on.symm,.inr ⟨on,rfl,n,k,rows,rfl,code,grown,update⟩⟩⟩,fun z mem => .inl ?_⟩
          rw [lazy_] at mem
          exact mem

/-- The same in GNU mode. -/
theorem read_table_ok {q : Inputs (σ := σ)} {x} {f f' : Found} {l l' : Later (σ := σ)} {tables tables'} {slots slots'}
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) q.storage = ok false)
    (h : read_table (σ := σ) false q x slots tables f l = ok (.Ok (),tables',l',slots',f')) :
    ∃ t : bald_input_relocations.Table, t.header = x ∧ t.target.val = x.sh_info.val ∧
      q.sections.val[x.sh_info.val]? = some t.target_header ∧ slots.val[t.target.val]? = some 0#u32 ∧
      (∃ rows, GivesBy false q t rows ∧ Put tables f.stored slots t.target rows tables' f'.stored slots' l.ranges l'.ranges l.short l'.short) ∧
      ∀ z ∈ l'.lazy.val, z ∈ l.lazy.val ∨ (z.target.val = t.target.val % 2^32 ∧ ¬Loaded t.target_header) := read_table_by (fun _ => gnu) h

/-- The header names a table of relocations. -/
def IsTable (x : Shdr) : Prop := x.sh_type.val = 4 ∨ x.sh_type.val = 1073741844 ∨ x.sh_type.val = 9

theorem is_table_ok {x : Shdr} {b} (h : is_relocation_table x.sh_type = ok b) : b = true ↔ IsTable x := by
  unfold is_relocation_table at h
  unfold IsTable
  split at h
  · rename_i e; cases same h; simp only [true_iff]; exact .inl (by rw [e]; rfl)
  · rename_i e; cases same h; simp only [true_iff]; exact .inr (.inl (by rw [e]; rfl))
  · rename_i e; cases same h; simp only [true_iff]; exact .inr (.inr (by rw [e]; rfl))
  · rename_i a b c
    cases same h
    simp only [Bool.false_eq_true,false_iff,not_or]
    exact ⟨fun e => a (UScalar.eq_of_val_eq e),fun e => b (UScalar.eq_of_val_eq e),fun e => c (UScalar.eq_of_val_eq e)⟩

/-- A nonzero slot names either an initialized table or one exact interval
of the compact prefix. Bounds on section counts separate the two cases. -/
def Points (sections : Nat) (n : Std.Usize) (tables : Storage) (buf : ShortRows)
    (v : Std.U32) (rows : Relocations) : Prop :=
  (v.val ≤ n.val ∧ tables.val[v.val-1]? = some (some rows)) ∨
  (sections < v.val ∧ ∃ (a : List CompactRela) (s : Slice CompactRela) (b : List CompactRela),
    rows = .Compact s ∧ ShortTables.Code a.length s.val.length v ∧ buf.rows.val = a ++ s.val ++ b)

theorem Put.ok {tables tables' n n' slots slots' v rows ranges ranges' buf buf' k sections}
    (put : Put tables n slots v rows tables' n' slots' ranges ranges' buf buf')
    (few : n.val ≤ k) (inside : k < sections) (small : sections < 2^32)
    (limit : ranges = true → sections < 2^24) :
    n'.val ≤ k+1 ∧ ∃ i : Std.U32, i.val ≠ 0 ∧ slots'.val = slots.val.set v.val i ∧
      Points sections n' tables' buf' i rows ∧
      ∀ (j : Std.U32) r, j.val ≠ 0 → Points sections n tables buf j r → Points sections n' tables' buf' j r := by
  rcases put.2 with ⟨rfl,installed⟩ | ⟨on,rfl,rfl,i,s,rfl,code,grown,up⟩
  · obtain ⟨room,more,set_,i,count,placed⟩ := install_ok installed
    rw [Nat.mod_eq_of_lt (by omega)] at count
    refine ⟨by omega,i,by omega,placed,.inl ⟨by omega,?_⟩,fun j r pos old => ?_⟩
    · rw [set_,show i.val - 1 = n.val by omega,List.getElem?_set_self room]
    · rcases old with ⟨le,at_⟩ | span
      · refine .inl ⟨by omega,?_⟩
        rw [set_,List.getElem?_set_ne (by omega)]
        exact at_
      · exact .inr span
  · have size := limit on
    have big : sections < i.val := by
      obtain ⟨_,_,_,val⟩ := code
      omega
    refine ⟨by omega,i,by omega,(slot_ok up).2,.inr ⟨big,_,s,[],rfl,code,by simpa using grown⟩,
      fun j r _ old => ?_⟩
    rcases old with full | ⟨hi,a,t,b,rfl,oldCode,stored⟩
    · exact .inl full
    · exact .inr ⟨hi,a,t,b ++ s.val,rfl,oldCode,by simp [grown,stored]⟩

/-- After `k` headers, the slot of a section leads to the rows of the one table that names it. -/
structure SlotsKeptBy (lld : Bool) (q : Inputs (σ := σ)) (k : Nat) (slots : Slice Std.U32)
    (tables : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)) (f : Found) (l : Later (σ := σ)) : Prop where
  few : f.stored.val ≤ k
  limit : l.ranges = true → q.sections.val.length < 2^24
  later : ∀ z ∈ l.lazy.val, ∃ h, q.sections.val[z.target.val]? = some h ∧ ¬Loaded h
  every : ∀ (s : Nat) (v : Std.U32), slots.val[s]? = some v →
    (v.val = 0 ∧ ∀ (j : Nat) x, j < k → q.sections.val[j]? = some x → IsTable x → x.sh_info.val ≠ s) ∨
    (v.val ≠ 0 ∧ ∃ j x, j < k ∧ q.sections.val[j]? = some x ∧ IsTable x ∧ x.sh_info.val = s ∧
      (∀ (i : Nat) y, i < k → q.sections.val[i]? = some y → IsTable y → y.sh_info.val = s → i = j) ∧
      ∃ t : bald_input_relocations.Table, ∃ rows, t.header = x ∧ q.sections.val[s]? = some t.target_header ∧
        GivesBy lld q t rows ∧ Points q.sections.val.length f.stored tables l.short v rows)

/-- The same in GNU mode. -/
abbrev SlotsKept (q : Inputs (σ := σ)) (k : Nat) (slots : Slice Std.U32) (tables : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)) (f : Found)
    (l : Later (σ := σ)) : Prop := SlotsKeptBy false q k slots tables f l

theorem SlotsKeptBy.skip {lld} {q : Inputs (σ := σ)} {k slots tables f l x} (old : SlotsKeptBy lld q k slots tables f l)
    (here : q.sections.val[k]? = some x) (other : ¬IsTable x) : SlotsKeptBy lld q (k+1) slots tables f l where
  limit := old.limit
  later := old.later
  few := Nat.le_succ_of_le old.few
  every s v at_ := by
    rcases old.every s v at_ with ⟨zero,none_⟩ | ⟨pos,j,y,lt,at1,is,dest,one,t,rows,r⟩
    · refine .inl ⟨zero,fun j y lt at1 is => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact none_ j y lt at1 is
      · cases here.symm.trans at1; exact (other is).elim
    · refine .inr ⟨pos,j,y,Nat.lt_succ_of_lt lt,at1,is,dest,fun i z lt' at2 is' dest' => ?_,t,rows,r⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt' | rfl
      · exact one i z lt' at2 is' dest'
      · cases here.symm.trans at2; exact (other is').elim

theorem SlotsKeptBy.next {lld} {q : Inputs (σ := σ)} {k slots slots' tables tables' x} {f f' : Found} {l l' : Later (σ := σ)} {t : bald_input_relocations.Table} {rows}
    (old : SlotsKeptBy lld q k slots tables f l)
    (here : q.sections.val[k]? = some x) (is : IsTable x) (small : q.sections.val.length < 2^32)
    (head : t.header = x) (dest : t.target.val = x.sh_info.val) (target : q.sections.val[x.sh_info.val]? = some t.target_header)
    (gives : GivesBy lld q t rows) (vacant : slots.val[t.target.val]? = some 0#u32) (put : Put tables f.stored slots t.target rows tables' f'.stored slots' l.ranges l'.ranges l.short l'.short)
    (later : ∀ z ∈ l'.lazy.val, z ∈ l.lazy.val ∨ (z.target.val = t.target.val % 2^32 ∧ ¬Loaded t.target_header)) :
    SlotsKeptBy lld q (k+1) slots' tables' f' l' := by
  have inside := (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨few,i,positive,placed,points,keep⟩ := put.ok old.few inside small old.limit
  refine ⟨few,put.1.symm ▸ old.limit,fun z mem => ?_,fun s v at_ => ?_⟩
  · obtain mem | ⟨at_,no⟩ := later z mem
    · exact old.later z mem
    · rw [at_,dest,Nat.mod_eq_of_lt (show x.sh_info.val < 2^32 from x.sh_info.hBounds)]
      exact ⟨_,target,no⟩
  rw [placed,dest] at at_
  rw [dest] at vacant
  by_cases same_ : x.sh_info.val = s
  · subst same_
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp vacant).1] at at_
    cases at_
    have none_ := (old.every _ _ vacant).resolve_right fun no => no.1 rfl
    refine .inr ⟨positive,k,x,by omega,here,is,rfl,fun j y lt at1 is' dest' => ?_,t,rows,head,target,gives,?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact (none_.2 j y lt at1 is' dest').elim
      · rfl
    · exact points
  · rw [List.getElem?_set_ne same_] at at_
    rcases old.every s v at_ with ⟨zero,none_⟩ | ⟨pos,j,y,lt,at1,is1,dest1,one,t1,rows1,h1,h2,h3,h4⟩
    · refine .inl ⟨zero,fun j y lt at1 is' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact none_ j y lt at1 is'
      · cases here.symm.trans at1; exact same_
    · refine .inr ⟨pos,j,y,by omega,at1,is1,dest1,fun i z lt' at2 is' dest' => ?_,t1,rows1,h1,h2,h3,?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with lt' | rfl
        · exact one i z lt' at2 is' dest'
        · cases here.symm.trans at2; exact (same_ dest').elim
      · exact keep _ _ pos h4

theorem headers_read {lld} {q : Inputs (σ := σ)} {f f' : Found} {l l' : Later (σ := σ)} {tables tables'} {slots slots'}
    (gnu : lld = false → bald_input_storage.LinkStorage.lld_input_validation (σ := σ) q.storage = ok false)
    (small : q.sections.val.length < 2^32) (zero : f.stored.val = 0) (clear : ∀ v ∈ slots.val, v.val = 0) (none_ : l.lazy.val = [])
    (limit : l.ranges = true → q.sections.val.length < 2^24)
    (h : read_headers (σ := σ) lld q slots tables f l = ok (.Ok (),tables',l',slots',f')) :
    slots'.val.length = slots.val.length ∧ SlotsKeptBy lld q q.sections.val.length slots' tables' f' l' := by
  unfold read_headers at h
  peel h with it first
  peel h with p run
  obtain ⟨r,s1,t1,f1,l1⟩ := p
  cases same h
  unfold read_headers_loop at run
  refine loop_ok (fun p => ∃ k, k ≤ q.sections.val.length ∧ p.1 = ⟨q.sections,k⟩ ∧ p.2.1.val.length = slots.val.length ∧
      SlotsKeptBy lld q k p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => q.sections.val.length - p.1.i)
    (fun z => z.1 = .Ok () → z.2.1.val.length = slots.val.length ∧ SlotsKeptBy lld q q.sections.val.length z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    ?_ ?_ _ _ ⟨0,Nat.zero_le _,?_,rfl,?_⟩ run rfl
  · rintro ⟨it,s,t,f,l⟩ y ⟨k,upto,at_,len,old⟩ step
    unfold read_headers_loop.body at step
    dsimp only at at_ len old
    peel step with p took
    obtain ⟨o,it'⟩ := p
    dsimp only [Std.uncurry] at step
    subst at_
    rcases take_ok took with ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩
    · cases same step
    dsimp only [Std.uncurry] at step
    peel step with b kind
    have inside : k < q.sections.val.length := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨yes,step⟩ | ⟨no,step⟩ := tested step
    · peel step with p read
      obtain ⟨r,t1,l1,s1,f1⟩ := p
      dsimp only [Std.uncurry] at step
      peel step with cf go
      obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · cases same step
        obtain ⟨t,head,dest,target,vacant,⟨rows,gives,put⟩,later⟩ := read_table_by (q := q) gnu read
        refine ⟨⟨k+1,inside,rfl,?_,old.next here ((is_table_ok kind).mp yes) small head dest target gives vacant put later⟩,?_⟩
        · obtain ⟨_,i,_,placed,_⟩ := put.ok old.few inside small old.limit
          dsimp only
          rw [placed,List.length_set,len]
        · show q.sections.val.length - (k+1) < q.sections.val.length - k
          omega
      · peel step with r1 left
        cases same step
    · cases same step
      refine ⟨⟨k+1,inside,rfl,len,old.skip here fun is => no ((is_table_ok kind).mpr is)⟩,?_⟩
      show q.sections.val.length - (k+1) < q.sections.val.length - k
      omega
  · rintro ⟨it,s,t,f,l⟩ z ⟨k,upto,at_,len,old⟩ step
    unfold read_headers_loop.body at step
    dsimp only at at_ len old
    peel step with p took
    obtain ⟨o,it'⟩ := p
    dsimp only [Std.uncurry] at step
    subst at_
    rcases take_ok took with ⟨rfl,le⟩ | ⟨x,rfl,here,rfl⟩
    · cases same step
      exact fun _ => ⟨len,Nat.le_antisymm upto le ▸ old⟩
    dsimp only [Std.uncurry] at step
    peel step with b kind
    obtain ⟨yes,step⟩ | ⟨no,step⟩ := tested step
    · peel step with p read
      obtain ⟨r,t1,l1,s1,f1⟩ := p
      dsimp only [Std.uncurry] at step
      peel step with cf go
      obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · cases same step
      · peel step with r1 left
        cases same step
        intro e
        dsimp only at e
        exact (residual (e ▸ left)).elim
    · cases same step
  · exact (same first).symm
  · refine ⟨by simp [zero],limit,by simp [none_],fun s v at_ => .inl ⟨clear _ (List.mem_of_getElem? at_),fun j _ lt => by omega⟩⟩

theorem written_ok {l : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)} {r : Slice Relocations}
    (h : core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref l = ok r) {i : Nat} {x} (at_ : l.val[i]? = some (some x)) :
    r.val[i]? = some x := by
  unfold core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref at h
  split at h
  · rename_i all
    cases same h
    have e : ∀ (l : List (Option Relocations)) (i : Nat), l.all (·.isSome) = true → l[i]? = some (some x) →
        (l.filterMap id)[i]? = some x := by
      intro l
      induction l with
      | nil => simp
      | cons y ys ih =>
        intro i all at_
        cases y with
        | none => simp at all
        | some y =>
          cases i with
          | zero => simpa using at_
          | succ i => simpa using ih i (by simpa using all) (by simpa using at_)
    simpa using e l.val i all at_
  · simp at h

/-- What the finished tables say about one section: it has no table, or the one table that names it. -/
def TablesBy (lld : Bool) (q : Inputs (σ := σ)) (relas : RelaTables) : Prop := ∀ s : Std.Usize, s.val < q.sections.val.length → ∀ rows,
  bald_input_relocations.RelaTables.get relas s = ok rows →
    (rows = .Full (Array.to_slice (Std.Array.empty bald_elf_abi.Rela)) ∧
      ∀ (j : Nat) x, q.sections.val[j]? = some x → IsTable x → x.sh_info.val ≠ s.val) ∨
    ∃ (j : Nat) (x : Shdr), q.sections.val[j]? = some x ∧ IsTable x ∧ x.sh_info.val = s.val ∧
      (∀ (i : Nat) y, q.sections.val[i]? = some y → IsTable y → y.sh_info.val = s.val → i = j) ∧
      ∃ t : bald_input_relocations.Table, t.header = x ∧ q.sections.val[s.val]? = some t.target_header ∧ GivesBy lld q t rows

/-- The same in GNU mode. -/
abbrev Tables (q : Inputs (σ := σ)) (relas : RelaTables) : Prop := TablesBy false q relas

/-- One less, with or without overflow checks. -/
theorem wrapped_less {a c : Std.Usize} (h : lift (Std.Usize.wrapping_sub a 1#usize) = ok c) (pos : a.val ≠ 0) : c.val = a.val - 1 := by
  rw [← same h,Std.Usize.wrapping_sub_val_eq]
  have small : a.val < UScalar.size .Usize := by simpa [UScalar.size_def] using a.hBounds
  have one : (1#usize : Std.Usize).val = 1 := rfl
  rw [one,show a.val + (UScalar.size .Usize - 1) = (a.val - 1) + UScalar.size .Usize by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

macro "less1 " h:ident " using " b:term : tactic =>
  `(tactic| first | exact minus $h | exact wrapped_less $h $b)

private theorem loaded_tables {w l : Storage} {n : Std.Usize} {tables}
    (first : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (core.mem.maybe_uninit.MaybeUninit Relocations)) l { «end» := n } = ok w)
    (read : core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref w = ok tables) :
    tables.val.length = n.val ∧ ∀ i rows, i < n.val → l.val[i]? = some (some rows) → tables.val[i]? = some rows := by
  have first : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n } l = ok w := first
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at first
  split at first
  · rename_i room
    have pref : w.val = l.val.take n.val := by simp [← same first,List.slice]
    refine ⟨?_,fun i r lt at_ => written_ok read ?_⟩
    · have length : ∀ l : List (Option Relocations), l.all (·.isSome) = true → (l.filterMap id).length = l.length := by
        intro a
        induction a with
        | nil => simp
        | cons y ys ih =>
          cases y with
          | none => simp
          | some y =>
            intro h
            simpa using ih (by simpa using h)
      unfold core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref at read
      split at read
      · rename_i all
        cases same read
        simp only [Slice.from_val]
        rw [length _ all,pref,List.length_take]
        exact Nat.min_eq_left room
      · simp at read
    · rw [pref,List.getElem?_take_of_lt lt]
      exact at_
  · simp at first

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem pointed {sections : Nat} {n : Std.Usize} {l : Storage} {buf : ShortRows} {v : Std.U32} {rows}
    (pos : v.val ≠ 0) (p : Points sections n l buf v rows)
    {w tables deferred} {slots : Slice Std.U32} {compact : Slice CompactRela} {s : Std.Usize}
    (few : n.val ≤ sections) (short : compact.val = buf.rows.val)
    (first : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (core.mem.maybe_uninit.MaybeUninit Relocations)) l { «end» := n } = ok w)
    (read : core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref w = ok tables)
    (here : slots.val[s.val]? = some v) :
    bald_input_relocations.RelaTables.get {slots,tables,deferred,compact} s = ok rows := by
  have lookup : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) slots s = ok (some v) := congrArg ok here
  obtain ⟨len,reads⟩ := loaded_tables first read
  rcases p with ⟨le,row⟩ | ⟨gt,a,t,b,rfl,code,all⟩
  case inr =>
    exact ShortTables.interval_ok code (short.trans all) here (by dsimp only;omega) rfl
  have ne : v ≠ 0#u32 := fun e => pos (by rw [e]; rfl)
  have wide : (UScalar.cast .Usize v : Std.Usize).val = v.val := by simp
  unfold bald_input_relocations.RelaTables.get
  refine bind_ok.mpr ⟨_,lookup,bind_ok.mpr ⟨some v,rfl,bind_ok.mpr ⟨v,rfl,?_⟩⟩⟩
  dsimp only
  rw [ite_eq_right ne]
  refine bind_ok.mpr ⟨UScalar.cast .Usize v,rfl,?_⟩
  have test : (UScalar.cast .Usize v : Std.Usize) ≤ tables.len ↔ v.val ≤ n.val := by
    rw [UScalar.le_equiv,wide,Slice.len_val]; exact len ▸ Iff.rfl
  · rw [ite_eq_left (test.mpr le)]
    have found_ := reads _ _ (by show v.val - 1 < n.val; omega) row
    have one {i : Std.Usize} (is : i.val = v.val - 1) : Slice.index_usize tables i = ok rows := by
      unfold Slice.index_usize
      rw [show tables[i]? = some rows by rw [← is] at found_; simpa using found_]
    first
      | (obtain ⟨c,run,is⟩ := Straight.result (UScalar.sub_spec (x := (UScalar.cast .Usize v : Std.Usize)) (y := 1#usize) (by simp; omega))
         exact bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨c,run,one (by simp at is; omega)⟩⟩)
      | exact bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,one (by rw [wrapped_less rfl (by omega),wide])⟩⟩

theorem slots_lead {lld} {q : Inputs (σ := σ)} {slots l} {f : Found} {m : Later (σ := σ)} {w tables deferred} {compact : Slice CompactRela}
    (short : compact.val = m.short.rows.val)
    (kept : SlotsKeptBy lld q q.sections.val.length slots l f m) (len : slots.val.length = q.sections.val.length)
    (first : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (core.mem.maybe_uninit.MaybeUninit Relocations)) l { «end» := f.stored } = ok w)
    (read : core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref w = ok tables) :
    TablesBy lld q { slots, tables, deferred, compact } ∧
    ∀ s : Std.Usize, s.val < q.sections.val.length → ∃ rows,
      bald_input_relocations.RelaTables.get {slots,tables,deferred,compact} s = ok rows := by
  have empty {s : Std.Usize} {v : Std.U32} (there : slots.val[s.val]? = some v) (zero : v.val = 0) :
      bald_input_relocations.RelaTables.get {slots,tables,deferred,compact} s =
        ok (.Full (Std.Array.empty _).to_slice) := by
    have none_ : v = 0#u32 := UScalar.eq_of_val_eq zero
    subst v
    unfold bald_input_relocations.RelaTables.get
    refine bind_ok.mpr ⟨some 0#u32,congrArg ok there,bind_ok.mpr ⟨some 0#u32,rfl,bind_ok.mpr ⟨0#u32,rfl,?_⟩⟩⟩
    simp only [↓reduceIte]
    exact bind_ok.mpr ⟨_,rfl,rfl⟩
  have full {s : Std.Usize} {v : Std.U32} {r} (there : slots.val[s.val]? = some v)
      (pos : v.val ≠ 0) (p : Points q.sections.val.length f.stored l m.short v r) :
      bald_input_relocations.RelaTables.get {slots,tables,deferred,compact} s = ok r :=
    pointed pos p kept.few short first read there
  constructor
  · intro s inside rows got_
    have at_ := List.getElem?_eq_getElem (len ▸ inside : s.val < slots.val.length)
    rcases kept.every s.val _ at_ with ⟨zero,none_⟩ | ⟨pos,j,x,lt,here,is,dest,one,t,rows',head,target,gives,row⟩
    · exact .inl ⟨same (got_.symm.trans (empty at_ zero)),fun j x at1 => none_ j x (List.getElem?_eq_some_iff.mp at1).1 at1⟩
    · cases same (got_.symm.trans (full at_ pos row))
      exact .inr ⟨j,x,here,is,dest,fun i y at1 => one i y (List.getElem?_eq_some_iff.mp at1).1 at1,t,head,target,gives⟩
  · intro s inside
    have at_ := List.getElem?_eq_getElem (len ▸ inside : s.val < slots.val.length)
    rcases kept.every s.val _ at_ with ⟨zero,_⟩ | ⟨pos,j,x,_,_,_,_,_,t,rows,_,_,_,row⟩
    · exact ⟨_,empty at_ zero⟩
    · exact ⟨_,full at_ pos row⟩

omit [Calls σ] in
/-- The tables that are read later are sorted by their targets. -/
theorem targets_order : core.slice.Slice.KeyOrder keep_lazy.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsU32 core.cmp.OrdU32 ()
    fun a b : lazy.LazyRelocations (σ := σ) => decide (a.target.val < b.target.val) := by
  refine ⟨⟨fun a => a.target,fun a => ?_,fun a b => ?_⟩,fun a b => ?_,fun a b c => ?_⟩
  · simp only [keep_lazy.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsU32.call_mut,lazy.LazyRelocations.impl.target]
    exact bind_ok.mpr ⟨_,rfl,rfl⟩
  · rfl
  · simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega
  · simp only [decide_eq_false_iff_not]; omega

omit [Calls σ] in
/-- Sorting the tables that are read later keeps their targets. -/
theorem lazy_ok {storage : bald_input_storage.LinkStorage (σ := σ)} {v : alloc.vec.Vec (lazy.LazyRelocations (σ := σ))} {r}
    (h : keep_lazy (σ := σ) storage v = ok r) : ∀ z ∈ r.val, z ∈ v.val := by
  unfold keep_lazy at h
  peel h with b _b
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · cases same h
    intro z mem
    simp [Std.Array.empty] at mem
  peel h with p there
  obtain ⟨s,back⟩ := p
  dsimp only [Std.uncurry] at h
  peel h with s1 sorted
  peel h with so _so
  cases same there
  cases same h
  have spec := core.slice.Slice.sort_unstable_by_key.spec _ _ v.slice () _ targets_order
  rw [sorted] at spec
  simp only [WP.spec_ok] at spec
  intro z mem
  simp only [alloc.vec.Vec.deref,Slice.from_val] at mem
  exact spec.1.mem_iff.mp mem

/-- The machine that the reader takes from the header. -/
def MachineBy (lld : Bool) (data : Slice Std.U8) (m : Std.U16) : Prop :=
  ∃ o, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data { start := 18#usize, «end» := 20#usize } = ok o ∧
    core.option.Option.map_or (parse_impl.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8U16 lld) o 0#u16 () = ok m

/-- The same in GNU mode. -/
abbrev MachineOf (data : Slice Std.U8) (m : Std.U16) : Prop := MachineBy false data m

/-- What the reader of the relocations returns, in either mode. -/
theorem reader_by {lld par storage nm data sections count symtab n} {p : Parsed (σ := σ)}
    (gnu : lld = false → bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (small : sections.val.length < 2^32) (counted : n.val = 0 → ∀ (j : Nat) x, sections.val[j]? = some x → ¬IsTable x)
    (h : parse_with_mode (σ := σ) par storage nm data sections (count,symtab) n lld = ok (.Ok p)) :
    ∃ q : Inputs (σ := σ), q.data = data ∧ q.sections = sections ∧ MachineBy lld data q.machine ∧ TablesBy lld q p.relas ∧
      (∀ z ∈ p.lazy.val, ∃ h, sections.val[z.target.val]? = some h ∧ ¬Loaded h) ∧
      ∀ s : Std.Usize, s.val < sections.val.length → ∃ rows, bald_input_relocations.RelaTables.get p.relas s = ok rows := by
  unfold parse_with_mode at h
  replace h : parse_impl (σ := σ) lld par storage nm data sections (count,symtab) n = ok (.Ok p) := by cases lld <;> exact h
  unfold parse_impl at h
  dsimp only at h
  peel h with slots made
  peel h with o cut
  peel h with machine word
  peel h with ordered _ord
  have blank : slots.val = List.replicate sections.val.length 0#u32 := by
    unfold bald_input_storage.LinkStorage.relocation_slots at made
    rw [← same made]
    simp
  obtain ⟨none_,h⟩ | ⟨_,h⟩ := tested h
  · peel h with sc empty0
    peel h with s empty
    peel h with s1 empty1
    cases same h
    cases same empty0
    cases same empty
    cases same empty1
    let q : Inputs (σ := σ) := ⟨storage,nm,data,sections,0#u32,symtab,machine,none,false,false⟩
    have kept : SlotsKeptBy lld q q.sections.val.length slots (.from [] (by simp)) ⟨0#usize,0#usize,false⟩ ⟨false,⟨alloc.vec.Vec.new _⟩,false,alloc.vec.Vec.new _,alloc.vec.Vec.new _,none⟩ := by
      refine ⟨by simp,by simp,by simp,?_⟩
      intro s v at_
      left
      rw [blank] at at_
      refine ⟨by rw [List.eq_of_mem_replicate (List.mem_of_getElem? at_)]; rfl,fun j x _ here is => ?_⟩
      exact (counted (by simp [none_]) j x here is).elim
    have first : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
        (core.mem.maybe_uninit.MaybeUninit Relocations)) (.from [] (by simp)) { «end» := 0#usize } = ok (.from [] (by simp)) := by
      unfold core.slice.index.Slice.index
      dsimp only
      unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
      simp [List.slice]
    have read : core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref (T := Relocations) (.from [] (by simp)) = ok (Std.Array.empty _).to_slice := by
      unfold core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref
      simp [Std.Array.empty,Array.to_slice]
    obtain ⟨by_,there⟩ := slots_lead (compact := (Std.Array.empty _).to_slice) (deferred := false)
      rfl kept (by simp [q,blank]) first read
    exact ⟨q,rfl,rfl,⟨o,cut,word⟩,by_,by simp [Std.Array.empty],there⟩
  peel h with tables made1
  peel h with nsyms _n
  peel h with own _o
  peel h with kind _i
  peel h with image _i
  peel h with b _b
  peel h with b1 _b1
  peel h with lim upper
  peel h with sr _made
  peel h with r run
  obtain ⟨pass,tables1,later,slots1,found⟩ := r
  dsimp only [Std.uncurry] at h
  peel h with r checked
  peel h with cf go
  obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (residual h).elim
  peel h with cf1 go1
  obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
  case inr => exact (residual h).elim
  peel h with lazy_ kept_
  peel h with w first
  peel h with t2 read
  peel h with compact finish
  cases same h
  have limit : lim.val = 2^24 := by
    rw [← same (ShortTables.first_range.1.symm.trans upper)]
    exact ShortTables.first_range.2
  have wrote : compact.val = later.short.rows.val := by
    unfold ShortRows.finish at finish
    peel finish with b empty
    obtain ⟨yes,finish⟩ | ⟨_,finish⟩ := tested finish
    · cases same finish
      cases same empty
      simpa [alloc.vec.Vec.is_empty,Std.Array.empty,Array.to_slice] using yes
    · cases same finish
      simp only [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨len,kept⟩ := headers_read (q := ⟨storage,nm,data,sections,nsyms,own,machine,image,b,b1⟩) gnu small
    (by simp) (by simp [blank]) (by simp) (by simp [UScalar.lt_equiv,limit]) run
  obtain ⟨by_,there⟩ := slots_lead (deferred := later.deferred_any) wrote kept (by rw [len,blank];simp) first read
  exact ⟨_,rfl,rfl,⟨o,cut,word⟩,by_,fun z mem => kept.later z (lazy_ok kept_ z mem),there⟩

/-- The same in GNU mode. -/
theorem reader_ok {par storage nm data sections count symtab n} {p : Parsed (σ := σ)}
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (small : sections.val.length < 2^32) (counted : n.val = 0 → ∀ (j : Nat) x, sections.val[j]? = some x → ¬IsTable x)
    (h : parse_with_mode (σ := σ) par storage nm data sections (count,symtab) n false = ok (.Ok p)) :
    ∃ q : Inputs (σ := σ), q.data = data ∧ q.sections = sections ∧ MachineOf data q.machine ∧ Tables q p.relas ∧
      (∀ z ∈ p.lazy.val, ∃ h, sections.val[z.target.val]? = some h ∧ ¬Loaded h) ∧
      ∀ s : Std.Usize, s.val < sections.val.length → ∃ rows, bald_input_relocations.RelaTables.get p.relas s = ok rows :=
  reader_by (fun _ => gnu) small counted h

#print axioms reader_ok
#print axioms reader_by

end bald_input_parse
