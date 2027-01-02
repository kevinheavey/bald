import ReaderFile
import ParseSymbolErrors
import CrelWords
import RowCheck
import ContentsRefuse

/-! Why the reader of the relocations returns an error. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun
namespace bald_input_parse
open bald_elf_abi (Shdr Rela)
open bald_input_relocations bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The two programs put a relocation in the same place and give it the same symbol. -/
def SamePlace (x : Rela) (r : LinkCrel.Record) : Prop := x.r_offset.val = r.offset ∧ x.r_info.val / 2^32 = r.symbol

/-- What an error means of the functions that the reader calls outside the translation. This is assumed. -/
structure Blames (σ : Type) [Foreign σ] [Calls σ] : Prop where
  /-- A RELA record may start anywhere, so only the number of bytes can be wrong. -/
  whole : ∀ {s e}, bytemuck.try_cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket bald_elf_abi.Rela.Insts.BytemuckPodPod) s = ok (.Err e) → s.val.length % 24 ≠ 0
  /-- The decoder fails only for a stream that the reference cannot expand to at most 4 GiB, and returns as many bytes as the header says. -/
  stream : Decodes σ
  expanded : ∀ {s v}, bald_input_decompress.Stream.decode (σ := σ) s = ok (.Ok v) → v.val.length = s.size.val

/-- What the reader keeps of a compact table: the places and symbols of its rows, and the largest symbol. -/
def Expanded (b : Slice Std.U8) (n : Std.Usize) (rows : Relocations) (m : Std.U32) : Prop :=
  ∃ t, LinkCrel.decode (LinkBytes.bytes b.val) = .ok t ∧ (0 < n.val → ∃ r ∈ t.rows, r.symbol = m.val) ∧
    ∃ l, Listed rows l ∧ List.Forall₂ SamePlace l t.rows

omit [Foreign σ] [Calls σ] in
theorem some_row {b : Slice Std.U8} {c n t} (parsed : bald_elf_crel.CrelTable.parse b = ok (.Ok c)) (count : bald_elf_crel.CrelTable.count c = ok n)
    (is : LinkCrel.decode (LinkBytes.bytes b.val) = .ok t) (some_ : 0 < n.val) : t.rows ≠ [] := by
  obtain ⟨_,small,head⟩ := bald_elf_crel.table_ok (head_of parsed)
  have many := bald_elf_crel.sized small count rfl
  obtain ⟨_,w,start,head',rows⟩ := bald_elf_crel.decode_counts is
  cases head.symm.trans head'
  intro none_
  rw [none_] at rows
  simp only [List.length_nil] at rows
  omega

omit [Foreign σ] [Calls σ] in
theorem rows_placed {l : List Rela} {rs : List LinkCrel.Record} (same_ : List.Forall₂ bald_elf_crel.Same l rs) (small : ∀ r ∈ rs, r.code < 2^32) : List.Forall₂ SamePlace l rs := by
  induction same_ with
  | nil => exact .nil
  | cons one _ ih =>
    have few := small _ (.head _)
    exact .cons ⟨one.offset,by rw [one.info]; omega⟩ (ih fun r mem => small r (.tail _ mem))

omit [Foreign σ] [Calls σ] in
/-- An error of a decoder means that the reference decodes nothing. -/
theorem refused_never {α : Type} {m : Result (core.result.Result α anyhow.Error)} {b : Slice Std.U8} {e}
    (h : Yields m fun r => ∀ e, r = .Err e → bald_elf_crel.Fails (LinkCrel.decode (LinkBytes.bytes b.val))) (run : m = ok (.Err e)) :
    ∀ t, LinkCrel.decode (LinkBytes.bytes b.val) ≠ .ok t := by
  obtain ⟨r,again,tells⟩ := h
  cases same (again.symm.trans run)
  exact fun t is => (tells _ rfl).never is

omit [Calls σ] in
theorem retained_kept {b : Slice Std.U8} {c st n rows m} (parsed : bald_elf_crel.CrelTable.parse b = ok (.Ok c)) (count : bald_elf_crel.CrelTable.count c = ok n)
    (run : bald_input_relocation_rows.retained (σ := σ) st c = ok (.Ok (rows,m))) : Expanded b n rows m.1 := by
  obtain ⟨t,is,_,top,l,listed,same_⟩ := retained_ok parsed run
  refine ⟨t,is,fun some_ => top.2 (some_row parsed count is some_),l,?_,rows_placed same_ fun r mem => (bare is r mem).2⟩
  cases rows <;> exact listed

theorem addends_kept [Quiet σ] {lld} {b d : Slice Std.U8} {c st h n xs rows m} (parsed : bald_elf_crel.CrelTable.parse b = ok (.Ok c)) (count : bald_elf_crel.CrelTable.count c = ok n)
    (raw : bald_elf_crel.CrelTable.decode c = ok (.Ok xs)) (run : bald_input_relocation_rows.addends (σ := σ) st d h 62#u16 lld xs = ok (.Ok (rows,m))) : Expanded b n rows m := by
  obtain ⟨t,is,_,same_⟩ := decode_ok parsed raw
  obtain ⟨r,again,done_⟩ := addends_yields (σ := σ) (lld := lld) (st := st) (d := d) (target := h) (xs := xs)
    (fun _ => owner_returns) Quiet.stream
  cases same (again.symm.trans run)
  obtain ⟨l,rfl,moved,top⟩ := done_
  have places := rows_placed same_ fun r mem => (bare is r mem).2
  have shifted {xs ys : List Rela} {rs : List LinkCrel.Record} (a : List.Forall₂ Moved xs ys) (b : List.Forall₂ SamePlace xs rs) : List.Forall₂ SamePlace ys rs := by
    induction a generalizing rs with
    | nil => exact b
    | cons one _ ih =>
      cases b with
      | cons two rest => exact .cons ⟨by rw [one.1]; exact two.1,by rw [one.2]; exact two.2⟩ (ih rest)
  refine ⟨t,is,fun some_ => ?_,_,rfl,shifted moved places⟩
  have some_ := some_row parsed count is some_
  rw [List.forall₂_iff_get] at places
  obtain ⟨size,each⟩ := places
  rcases top.2 with zero | ⟨j,lt,x,here,most⟩
  · have lt : 0 < t.rows.length := List.length_pos_iff.mpr some_
    have low := top.1 0 (by omega) _ (List.getElem?_eq_getElem (by omega))
    have same2 := (each 0 (by omega) lt).2
    refine ⟨t.rows[0],List.getElem_mem _,?_⟩
    simp only [List.get_eq_getElem] at same2
    rw [← same2]; omega
  · obtain ⟨lt',is'⟩ := List.getElem?_eq_some_iff.mp here
    have same2 := (each j lt' (by omega)).2
    simp only [List.get_eq_getElem,is'] at same2
    exact ⟨t.rows[j]'(by omega),List.getElem_mem _,by rw [← same2]; exact most⟩

/-- The contents of a CREL table. -/
def Coded (q : Inputs (σ := σ)) (t : bald_input_relocations.Table) (b : Slice Std.U8) : Prop :=
  t.header.sh_type.val ≠ 4 ∧ t.header.sh_type.val ≠ 9 ∧ bald_binary_read.slice_u64 q.data t.header.sh_offset t.header.sh_size = ok (some b)

/-- Why one table is refused, if the image is not one that Bald converted. -/
inductive Fault (q : Inputs (σ := σ)) (t : bald_input_relocations.Table) : Prop
  | rel : t.header.sh_type.val = 9 → Fault q t
  | stride : t.header.sh_type.val = 4 → t.header.sh_entsize.val ≠ 24 ∨ t.header.sh_size.val % 24 ≠ 0 → Fault q t
  | absent : bald_binary_read.slice_u64 q.data t.header.sh_offset t.header.sh_size = ok none → Fault q t
  | records {rows} : t.header.sh_type.val = 4 → Loaded t.target_header → Records (σ := σ) q.data t.header rows →
      Astray q.symbols.val false t.target_header.sh_size.val rows → Fault q t
  | encoding {b} : Coded q t b → (∀ x, LinkCrel.decode (LinkBytes.bytes b.val) ≠ .ok x) → Fault q t
  | addends {lld b c xs st e} : Coded q t b → bald_elf_crel.CrelTable.parse b = ok (.Ok c) → bald_elf_crel.CrelTable.explicit c = ok none →
      bald_elf_crel.CrelTable.decode c = ok (.Ok xs) → bald_input_relocation_rows.addends (σ := σ) st q.data t.target_header q.machine lld xs = ok (.Err e) → Fault q t
  | symbol {b x r} : Coded q t b → LinkCrel.decode (LinkBytes.bytes b.val) = .ok x → Loaded t.target_header → r ∈ x.rows → q.symbols.val ≤ r.symbol → Fault q t
  | place {rows b x l} : Coded q t b → LinkCrel.decode (LinkBytes.bytes b.val) = .ok x → Loaded t.target_header → Listed rows l →
      List.Forall₂ SamePlace l x.rows → Astray q.symbols.val true t.target_header.sh_size.val rows → Fault q t

/-- A table whose rows are checked together with the others at the end. -/
structure Waits (q : Inputs (σ := σ)) (t : bald_input_relocations.Table) (z : Relocations × Bool × Std.U64) : Prop where
  loaded : Loaded t.target_header
  size : z.2.2 = t.target_header.sh_size
  fault : Astray q.symbols.val z.2.1 z.2.2.val z.1 → Fault q t

/-- What a step says about its error and about the tables that wait. -/
structure Tells (l : Later (σ := σ)) (f : Found) (Why : Prop) (Wait : Relocations × Bool × Std.U64 → Prop)
    {α : Type} (r : core.result.Result α anyhow.Error × Later (σ := σ) × Found) : Prop where
  err : ∀ e, r.1 = .Err e → Why
  later : ∀ z ∈ r.2.1.deferred.val, z ∈ l.deferred.val ∨ Wait z
  other : r.2.2.allocated_ordered = false

/-- The next call has a known value. -/
macro "seen" : tactic => `(tactic| (refine Every.step fun _ run => ?_; cases ParseRun.same run; try dsimp only))

omit [Foreign σ] [Calls σ] in
theorem breaks {α : Type} {r : core.result.Result α anyhow.Error} {left} (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Break left)) :
    ∃ e, r = .Err e := by
  obtain ⟨_,_,no⟩ | ⟨e,is,_⟩ := branched.mp h
  · cases no
  · exact ⟨e,is⟩

theorem loaded_yes {x : Shdr} {i m : Std.U64} (flag : bald_elf_types.SHF_ALLOC = ok i) (masked : lift (x.sh_flags &&& i) = ok m)
    (yes : (m != 0#u64) = true) : Loaded x := by
  cases same (loads_flag.symm.trans flag)
  cases same masked
  simpa [Loaded] using yes

omit [Calls σ] in
theorem Tells.fine {l : Later (σ := σ)} {f f' : Found} {Why Wait} {α : Type} {x : α} {a b c d e} (other : f'.allocated_ordered = false) :
    Tells l f Why Wait (.Ok x,⟨d,e,a,b,l.deferred,c⟩,f') := ⟨nofun,fun _ h => .inl h,other⟩

omit [Calls σ] in
theorem Tells.bad {l : Later (σ := σ)} {f : Found} {Why Wait} {α : Type} {r : core.result.Result α anyhow.Error} (other : f.allocated_ordered = false)
    (why : Why) : Tells l f Why Wait (r,l,f) := ⟨fun _ _ => why,fun _ h => .inl h,other⟩

omit [Calls σ] in
theorem Tells.put {l : Later (σ := σ)} {f f' : Found} {Why} {Wait : _ → Prop} {α : Type} {x : α} {a b v c z d e} (other : f'.allocated_ordered = false)
    (push : alloc.vec.Vec.push l.deferred z = ok v) (wait : Wait z) : Tells l f Why Wait (.Ok x,⟨d,e,a,b,v,c⟩,f') := by
  refine ⟨nofun,fun y mem => ?_,other⟩
  rw [push_is push,List.mem_append,List.mem_singleton] at mem
  exact mem.imp_right fun e => by subst e; exact wait

omit [Calls σ] in
theorem Tells.map {l : Later (σ := σ)} {f : Found} {Why Why' : Prop} {Wait Wait' : _ → Prop} {α β : Type} {r : core.result.Result α anyhow.Error}
    {s : core.result.Result β anyhow.Error} {k} (h : Tells l f Why Wait (r,k)) (err : ∀ e, s = .Err e → ∃ e, r = .Err e) (why : Why → Why')
    (wait : ∀ z, Wait z → Wait' z) : Tells l f Why' Wait' (s,k) :=
  ⟨fun e is => by obtain ⟨e',is'⟩ := err e is; exact why (h.err e' is'),fun z mem => (h.later z mem).imp_right (wait z),h.other⟩

omit [Foreign σ] [Calls σ] in
/-- No value is an error. -/
theorem nothing {T E F : Type} {inst : core.ops.function.FnOnce F Unit E} {f} {r : core.result.Result T E}
    (h : core.option.Option.ok_or_else inst (none : Option T) f = ok r) : ∃ e, r = .Err e := by
  unfold core.option.Option.ok_or_else at h
  peel h with e _e
  exact ⟨e,(same h).symm⟩

omit [Calls σ] in
/-- The rows are returned if the check accepts them. -/
theorem Tells.then {l : Later (σ := σ)} {f : Found} {Why Why' : Prop} {Wait Wait' : _ → Prop} {α : Type} {r : core.result.Result Unit anyhow.Error × Later (σ := σ) × Found}
    (h : Tells l f Why Wait r) (x : α) (why : Why → Why') (wait : ∀ z, Wait z → Wait' z) :
    Every (do
      let (r1,l1,f1) := r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | .Continue _ => ok (core.result.Result.Ok x,l1,f1)
      | .Break left => do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) left
        ok (r2,l1,f1)) (Tells l f Why' Wait') := by
  obtain ⟨r1,l1,f1⟩ := r
  refine Every.step fun cf go => ?_
  obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · exact .value (h.map nofun why wait)
  · exact .step fun r2 _ => .value (h.map (fun _ _ => ⟨e,rfl⟩) why wait)

theorem check_table_tells [Quiet σ] {q : Inputs (σ := σ)} {t rows c} {f : Found} {l : Later (σ := σ)} (other : f.allocated_ordered = false) :
    Every (check_table (σ := σ) q t rows c f l) (Tells l f (Loaded t.target_header ∧ Astray q.symbols.val c t.target_header.sh_size.val rows)
      fun z => z = (rows,c,t.target_header.sh_size) ∧ Loaded t.target_header) := by
  unfold check_table
  simp only [other,Bool.false_eq_true,ite_false]
  paths
  all_goals first
    | exact .fine rfl
    | exact .fine other
    | exact .put rfl ‹_› ⟨rfl,loaded_yes ‹_› ‹_› ‹_›⟩
    | exact .put other ‹_› ⟨rfl,loaded_yes ‹_› ‹_› ‹_›⟩
    | (obtain ⟨e,rfl⟩ := breaks ‹_›
       exact .bad other ⟨loaded_yes ‹_› ‹_› ‹_›,walked ‹_› ‹_›⟩)

theorem implicit_table_tells {q : Inputs (σ := σ)} {t} {f : Found} {l : Later (σ := σ)} (other : f.allocated_ordered = false)
    (kind : t.header.sh_type.val = 9) : Every (implicit_table (σ := σ) q t f l) (Tells l f (Fault q t) (Waits q t)) := by
  unfold implicit_table
  refine Every.step fun b _ => ?_
  paths
  all_goals first
    | exact .fine rfl
    | exact .fine other
    | exact .bad other (.rel kind)

theorem rela_table_tells [Quiet σ] {lld} {q : Inputs (σ := σ)} (blames : Blames σ) {t} {f : Found} {l : Later (σ := σ)} (other : f.allocated_ordered = false)
    (stride : ∀ n, core.mem.size_of (σ := σ) Rela = ok n → n.val = 24) (kind : t.header.sh_type.val = 4) :
    Every (rela_table (σ := σ) lld q t f l) (Tells l f (Fault q t) (Waits q t)) := by
  unfold rela_table
  refine Every.either (fun _ => ?_) fun _ => ?_
  on_goal 2 =>
    refine Every.step fun n size_ => ?_
    refine Every.step fun m wide => ?_
    refine Every.either (fun no => ?_) fun _ => ?_
    · have why : Fault q t := .stride kind (.inl fun e => by
        have := stride n size_
        have : m.val = 24 := by rw [← same wide,widened64,this]
        simp only [bne_iff_ne,ne_eq] at no
        exact no (UScalar.eq_of_val_eq (e.trans this.symm)))
      paths
      exact .bad other why
  all_goals
    refine Every.step fun o cut => ?_
    cases o with
    | none =>
      seen; seen; paths
      exact .bad other (.absent cut)
    | some b =>
    seen; seen
    refine Every.step fun o read => ?_
    cases o with
    | none =>
      have why : Fault q t := .stride kind (.inr (by
        unfold rela_records at read
        peel read with r tried
        cases r with
        | Ok v => cases same read
        | Err e =>
          obtain ⟨fits,whole⟩ := slice64_ok cut
          have := blames.whole tried
          rwa [show b.val.length = t.header.sh_size.val by rw [whole]; simp only [Stub.field,List.length_take,List.length_drop]; omega] at this))
      refine Every.step fun r made => ?_
      obtain ⟨e,rfl⟩ := nothing made
      seen; paths
      exact .bad other why
    | some v =>
    seen; seen
    have rows : Records (σ := σ) q.data t.header (.Full v) := ⟨b,v,cut,read,rfl⟩
    refine Every.step fun r check => ?_
    have tells := (check_table_tells other _ check).then (Relocations.Full v) (Why' := Fault q t) (Wait' := Waits q t)
      (fun why => .records kind why.1 rows why.2) fun z is => by
        obtain ⟨rfl,loaded⟩ := is
        exact ⟨loaded,rfl,fun why => .records kind loaded rows why⟩
    exact tells

/-- What a decoder returned. -/
structure Drawn (q : Inputs (σ := σ)) (t : bald_input_relocations.Table) (b : Slice Std.U8) (n : Std.Usize)
    (r : core.result.Result (Relocations × Std.U32 × Option Std.U64) anyhow.Error) : Prop where
  err : ∀ e, r = .Err e → Fault q t
  rows : ∀ rows m, r = .Ok (rows,m) → Expanded b n rows m.1

/-- Go over the rest of `crel_table` after a decoder. -/
macro "after_decoder " drawn:term : tactic => `(tactic|
  (refine Every.next (Q := $drawn) ?_ ?_
   rotate_left
   · intro r made
     cases r with
     | Err e =>
       seen; seen; paths
       exact .bad ‹_› (made.err e rfl)
     | Ok v =>
       obtain ⟨rows,m,high⟩ := v
       seen; seen
       obtain ⟨x,decoded_,top,ls,listed,places⟩ := made.rows rows (m,high) rfl
       paths
       all_goals first
         | (obtain ⟨r,mem,is⟩ := top (by simpa using ‹_ > 0#usize›)
            exact .bad ‹_› (.symbol ‹Coded _ _ _› decoded_ (loaded_yes ‹_› ‹_› ‹_›) mem (by rw [is]; simpa using ‹_ ≥ _›)))
         | exact ⟨nofun,fun _ h => .inl h,by dsimp only; assumption⟩
         | exact (check_table_tells ‹_› _ ‹check_table _ _ _ _ _ _ = ok _›).map (by intro e is; first | (cases is; done) | exact breaks ‹_›)
             (fun why => .place ‹Coded _ _ _› decoded_ why.1 listed places why.2)
             fun z is => by obtain ⟨e,loaded⟩ := is; subst e; exact ⟨loaded,rfl,fun why => .place ‹Coded _ _ _› decoded_ loaded listed places why⟩))

theorem crel_table_tells [Quiet σ] {lld} {q : Inputs (σ := σ)} {t} {f : Found} {l : Later (σ := σ)} (other : f.allocated_ordered = false)
    (wide : Wide q.data) (machine : q.machine = 62#u16) (notRela : t.header.sh_type.val ≠ 4) (notRel : t.header.sh_type.val ≠ 9) :
    Every (crel_table (σ := σ) lld q t f l) (Tells l f (Fault q t) (Waits q t)) := by
  unfold crel_table
  refine Every.step fun o cut => ?_
  cases o with
  | none =>
    seen; seen; paths
    exact .bad other (.absent cut)
  | some b =>
  seen; seen
  have cut : Coded q t b := ⟨notRela,notRel,cut⟩
  refine Every.step fun r parsed => ?_
  cases r with
  | Err e =>
    seen; seen; paths
    exact .bad other (.encoding cut (refused_never bald_elf_crel.parse_yields parsed))
  | Ok c =>
  seen; seen
  refine Every.step fun n count => ?_
  refine Every.step fun o1 mark => ?_
  refine Every.step fun elf32 marked => ?_
  cases not_wide wide mark marked
  refine Every.either (fun no => by cases no) fun _ => ?_
  refine Every.step fun form shape => ?_
  have explicit_ {st} : Every (do
      let r ← bald_input_relocation_rows.retained (σ := σ) st c
      core.result.Result.map (crel_table.closure_5.Insts.CoreOpsFunctionFnOnceTupleTupleRelocationsU32U64TupleRelocationsU32OptionU64 lld) r ()) (Drawn q t b n) := by
    refine Every.step fun r run => ?_
    cases r with
    | Err e => exact .value ⟨fun _ is => by cases is; exact .encoding cut (refused_never (retained_yields parsed) run),nofun⟩
    | Ok p =>
      obtain ⟨rows,m,high⟩ := p
      simp only [core.result.Result.map,crel_table.closure_5.Insts.CoreOpsFunctionFnOnceTupleTupleRelocationsU32U64TupleRelocationsU32OptionU64.call_once,
        uncurry_apply_pair,bind_tc_ok]
      exact .value ⟨nofun,fun r h is => by cases is; exact retained_kept parsed count run⟩
  cases form with
  | none =>
    refine Every.either (fun no => by simp at no) fun _ => ?_
    after_decoder (Drawn q t b n)
    refine Every.either (fun no => by cases no) fun _ => ?_
    refine Every.either (fun _ => ?_) fun no => by simp at no
    refine Every.step fun r raw => ?_
    refine Every.step fun a run => ?_
    cases r with
    | Err e =>
      cases same run
      exact .value ⟨fun _ _ => .encoding cut (refused_never (bald_elf_crel.decode_yields parsed) raw),nofun⟩
    | Ok xs =>
      have run : bald_input_relocation_rows.addends (σ := σ) q.storage q.data t.target_header q.machine lld xs = ok a := run
      cases a with
      | Err e => exact .value ⟨fun _ is => by cases is; exact .addends cut parsed shape raw run,nofun⟩
      | Ok pair =>
        obtain ⟨rows,m⟩ := pair
        simp only [core.result.Result.map,crel_table.closure_4.Insts.CoreOpsFunctionFnOnceTuplePairRelocationsU32TupleRelocationsU32OptionU64.call_once,
          uncurry_apply_pair,bind_tc_ok]
        rw [machine] at run
        exact .value ⟨nofun,fun r h is => by cases is; exact addends_kept parsed count raw run⟩
  | some x =>
    refine Every.either (fun _ => ?_) fun no => by simp at no
    refine Every.either (fun _ => ?_) fun _ => ?_
    · refine Every.either (fun _ => ?_) fun _ => ?_
      · after_decoder (Drawn q t b n)
        exact Every.either (fun no => by cases no) fun _ => Every.either (fun no => by simp at no) fun _ => explicit_
      · paths
        exact .fine other
    · after_decoder (Drawn q t b n)
      exact Every.either (fun no => by cases no) fun _ => Every.either (fun no => by simp at no) fun _ => explicit_

/-- Why a header is refused. -/
inductive Dropped (q : Inputs (σ := σ)) (row : Slice Std.U32) (x : Shdr) : Prop
  | target : (∀ y, q.sections.val[x.sh_info.val]? = some y → x.sh_info.val = 0 ∨ is_table y.sh_type = ok true) → Dropped q row x
  | second {v : Std.U32} : row.val[x.sh_info.val]? = some v → v.val ≠ 0 → Dropped q row x
  | link : (∀ i, q.symbol_table = some i → i.val ≠ x.sh_link.val) → Dropped q row x
  | table {t : bald_input_relocations.Table} : t.header = x → q.sections.val[x.sh_info.val]? = some t.target_header → Fault q t → Dropped q row x

/-- The table of this header waits for the check at the end. -/
def Queued (q : Inputs (σ := σ)) (x : Shdr) (z : Relocations × Bool × Std.U64) : Prop :=
  ∃ t : bald_input_relocations.Table, t.header = x ∧ q.sections.val[x.sh_info.val]? = some t.target_header ∧ Waits q t z

/-- What reading one header says. -/
structure Told (q : Inputs (σ := σ)) (row : Slice Std.U32) (x : Shdr) (l : Later (σ := σ))
    (r : core.result.Result Unit anyhow.Error × Slice (core.mem.maybe_uninit.MaybeUninit Relocations) × Later (σ := σ) × Slice Std.U32 × Found) : Prop where
  err : ∀ e, r.1 = .Err e → Dropped q row x
  later : ∀ z ∈ r.2.2.1.deferred.val, z ∈ l.deferred.val ∨ Queued q x z
  other : r.2.2.2.2.allocated_ordered = false

theorem Told.early {q : Inputs (σ := σ)} {row x} {l : Later (σ := σ)} {f : Found} {e t s} (other : f.allocated_ordered = false)
    (why : Dropped q row x) : Told q row x l (.Err e,t,l,s,f) := ⟨fun _ _ => why,fun _ h => .inl h,other⟩

/-- The accepted copy of the symbols says nothing about errors. -/
theorem Told.copied {q : Inputs (σ := σ)} {row x} {l : Later (σ := σ)} {c r} (h : Told q row x { l with repeated := c } r) : Told q row x l r :=
  ⟨h.err,h.later,h.other⟩

theorem stored_tells {q : Inputs (σ := σ)} {m : Result (core.result.Result Relocations anyhow.Error × Later (σ := σ) × Found)} {f : Found}
    {l : Later (σ := σ)} {tables : Slice (core.mem.maybe_uninit.MaybeUninit Relocations)} {row : Slice Std.U32} {v : Std.Usize} {x}
    {t : bald_input_relocations.Table} (head : t.header = x) (here : q.sections.val[x.sh_info.val]? = some t.target_header)
    (h : Every m (Tells l f (Fault q t) (Waits q t))) :
    Every (do
      let (r,later1,found1) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let (tables1,i,slots1) ← install tables found1.stored row v val
        ok (core.result.Result.Ok (),tables1,later1,slots1,{ found1 with stored := i })
      | core.ops.control_flow.ControlFlow.Break left => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame anyhow.Error) left
        ok (r1,tables,later1,row,found1)) (Told q row x l) := by
  refine Every.next h fun r tells => ?_
  obtain ⟨r,l1,f1⟩ := r
  have later (z) (mem : z ∈ l1.deferred.val) : z ∈ l.deferred.val ∨ Queued q x z := (tells.later z mem).imp_right fun w => ⟨t,head,here,w⟩
  refine Every.step fun cf go => ?_
  obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · refine Every.step fun p _ => ?_
    obtain ⟨_,_,_⟩ := p
    exact .value ⟨nofun,later,tells.other⟩
  · exact .step fun _ _ => .value ⟨fun _ _ => .table head here (tells.err e rfl),later,tells.other⟩

theorem read_table_tells [Quiet σ] {lld} {q : Inputs (σ := σ)} (blames : Blames σ) {x tables row} {f : Found} {l : Later (σ := σ)}
    (other : f.allocated_ordered = false) (wide : Wide q.data) (machine : q.machine = 62#u16) (image : q.image = none)
    (stride : ∀ n, core.mem.size_of (σ := σ) Rela = ok n → n.val = 24) :
    Every (read_table (σ := σ) lld q x row tables f l) (Told q row x l) := by
  unfold read_table
  refine Every.step fun target named => ?_
  have target_is : target.val = x.sh_info.val := by rw [← same named]; simp
  refine Every.step fun o there => ?_
  have there := got there
  rw [target_is] at there
  refine Every.step fun o1 kept => ?_
  cases o1 with
  | none =>
    have why : Dropped q row x := .target fun y at_ => by
      rw [at_] at there
      subst there
      dsimp only [core.option.Option.filter] at kept
      peel kept with b test
      cases b with
      | true => cases same kept
      | false =>
        have test : read_table.closure.Insts.CoreOpsFunctionFnOnceTupleShared7Shared5ShdrBool.call_once lld target y = ok false := test
        unfold read_table.closure.Insts.CoreOpsFunctionFnOnceTupleShared7Shared5ShdrBool.call_once at test
        obtain ⟨_,test⟩ | ⟨zero,_⟩ := tested test
        · peel test with b is
          have : b = true := by simpa using same test
          exact .inr (this ▸ is)
        · exact .inl (by rw [← target_is]; simpa using zero)
    paths
    exact .early other why
  | some y =>
  have here : q.sections.val[x.sh_info.val]? = some y := by
    rw [← there]
    cases o with
    | none => simp [core.option.Option.filter] at kept
    | some z =>
      dsimp only [core.option.Option.filter] at kept
      peel kept with b _b
      cases b
      · cases same kept
      · exact same kept
  refine Every.step fun g source => ?_
  refine Every.step fun o2 free => ?_
  cases o2 with
  | none =>
    have why : Dropped q row x := by
      unfold VacantTarget.check at free
      peel free with i at_
      unfold core.bool.Bool.then_some at free
      split at free
      · cases same free
      · rename_i no
        have at_ := at_ok at_
        rw [target_is] at at_
        exact .second at_ fun zero => no (decide_eq_true (UScalar.eq_of_val_eq zero))
    paths
    exact .early other why
  | some v =>
  refine Every.step fun link linked => ?_
  rw [image]
  -- LLD does not ask to which symbols a RELA table links.
  refine Every.either (fun _ => Every.either (fun _ => ?_) fun _ => ?_) fun _ => ?_
  case' refine_2 | refine_3 =>
    refine Every.step fun b differs => ?_
    have unlinked (yes : b = true) : Dropped q row x := .link fun i own eq => by
      have : link = i := UScalar.eq_of_val_eq (by rw [← same linked,eq]; simp)
      rw [own,this] at differs
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at differs
      peel differs with c equal
      have equal : ok (decide (i = i)) = ok c := equal
      have := same differs
      rw [yes,← same equal] at this
      simp at this
    refine Every.either (fun yes => Every.step fun b1 _ => Every.either (fun _ => Every.step fun b2 _ => Every.either (fun _ => ?_) fun _ => ?_) fun _ => ?_) fun _ => ?_
    case refine_2 => paths; exact .early other (unlinked yes)
    case' refine_1 => suffices Every _ (Told q row x { l with repeated := some link }) from fun r run => (this r run).copied
  all_goals
    refine Every.either (fun rel => ?_) fun notRel => Every.either (fun rela => ?_) fun notRela => ?_
    · exact stored_tells (t := ⟨x,target,y,g⟩) rfl here (implicit_table_tells other (by simp [rel,bald_elf_types.SHT_REL]))
    · exact stored_tells (t := ⟨x,target,y,g⟩) rfl here (rela_table_tells blames other stride (by simp [rela,bald_elf_types.SHT_RELA]))
    · refine Every.step fun p read => ?_
      obtain ⟨o,f2,l2⟩ := p
      have spec := ShortTables.read_spec read
      cases o with
      | none =>
        obtain ⟨ef,el⟩ := spec
        subst f2 l2
        exact stored_tells (t := ⟨x,target,y,g⟩) rfl here (crel_table_tells other wide machine
          (fun e => notRela (by simp only [bald_elf_types.SHT_RELA]; scalar_tac)) (fun e => notRel (by simp only [bald_elf_types.SHT_REL]; scalar_tac)))
      | some k =>
        obtain ⟨_,_,_,deferred,_,ordered,_⟩ := spec
        refine Every.step fun _ _ => Every.value ⟨nofun,fun z mem => .inl ?_,ordered.trans other⟩
        rw [deferred] at mem
        exact mem

/-- What an error of the pass over the headers means. -/
inductive Spoiled (q : Inputs (σ := σ)) : Prop
  | target {j : Nat} {x} : q.sections.val[j]? = some x → IsTable x →
      (∀ y, q.sections.val[x.sh_info.val]? = some y → x.sh_info.val = 0 ∨ is_table y.sh_type = ok true) → Spoiled q
  | shared {i j : Nat} {x y} : q.sections.val[i]? = some x → q.sections.val[j]? = some y → i < j → IsTable x → IsTable y →
      x.sh_info.val = y.sh_info.val → Spoiled q
  | link {j : Nat} {x} : q.sections.val[j]? = some x → IsTable x → (∀ i, q.symbol_table = some i → i.val ≠ x.sh_link.val) → Spoiled q
  | table {j : Nat} {t : bald_input_relocations.Table} : q.sections.val[j]? = some t.header → IsTable t.header →
      q.sections.val[t.header.sh_info.val]? = some t.target_header → Fault q t → Spoiled q

/-- A table that is checked at the end. -/
def Pending (q : Inputs (σ := σ)) (z : Relocations × Bool × Std.U64) : Prop :=
  ∃ (j : Nat) (x : Shdr), q.sections.val[j]? = some x ∧ IsTable x ∧ Queued q x z

theorem headers_tell [Quiet σ] {lld} {q : Inputs (σ := σ)} (blames : Blames σ) {f : Found} {l : Later (σ := σ)} {tables row}
    (other : f.allocated_ordered = false) (wide : Wide q.data) (machine : q.machine = 62#u16) (image : q.image = none)
    (stride : ∀ n, core.mem.size_of (σ := σ) Rela = ok n → n.val = 24)
    (gnu : lld = false → bald_input_storage.LinkStorage.lld_input_validation (σ := σ) q.storage = ok false)
    (small : q.sections.val.length < 2^32) (zero : f.stored.val = 0) (clear : ∀ v ∈ row.val, v.val = 0) (none_ : l.lazy.val = [])
    (empty : l.deferred.val = []) (limit : l.ranges = true → q.sections.val.length < 2^24) :
    Every (read_headers (σ := σ) lld q row tables f l) fun r =>
      (∀ e, r.1 = .Err e → Spoiled q) ∧ ∀ z ∈ r.2.2.1.deferred.val, Pending q z := by
  unfold read_headers
  refine Every.step fun it first => ?_
  refine Every.next (Q := fun z => (∀ e, z.1 = .Err e → Spoiled q) ∧ ∀ w ∈ z.2.2.2.2.deferred.val, Pending q w) ?_ fun r is => ?_
  case refine_2 => obtain ⟨_,_,_,_,_⟩ := r; exact .value is
  intro z run
  unfold read_headers_loop at run
  have one : ∀ (k : Nat) s t f l, SlotsKeptBy lld q k s t f l → f.allocated_ordered = false → (∀ z ∈ l.deferred.val, Pending q z) →
      Every (read_headers_loop.body (σ := σ) lld q.storage q.name q.data q.sections q.symbols q.symbol_table q.machine q.image
        q.defer_allocated q.defer ⟨q.sections,k⟩ s t f l) fun r => match r with
        | .cont y => k < q.sections.val.length ∧ y.1 = ⟨q.sections,k+1⟩ ∧ SlotsKeptBy lld q (k+1) y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 ∧
            y.2.2.2.1.allocated_ordered = false ∧ ∀ z ∈ y.2.2.2.2.deferred.val, Pending q z
        | .done z => (∀ e, z.1 = .Err e → Spoiled q) ∧ ∀ w ∈ z.2.2.2.2.deferred.val, Pending q w := by
    intro k s t f l old other waits
    unfold read_headers_loop.body
    refine Every.step fun p took => ?_
    obtain ⟨o,it'⟩ := p
    dsimp only [Std.uncurry]
    rcases take_ok took with ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩
    · exact .value ⟨nofun,waits⟩
    have inside : k < q.sections.val.length := (List.getElem?_eq_some_iff.mp here).1
    refine Every.step fun b kind => ?_
    refine Every.either (fun yes => ?_) fun no => .value ⟨inside,rfl,old.skip here fun is => no ((is_table_ok kind).mpr is),other,waits⟩
    have is := (is_table_ok kind).mp yes
    refine Every.step fun r read => ?_
    have told := read_table_tells (q := q) blames other wide machine image stride _ read
    obtain ⟨r,t1,l1,s1,f1⟩ := r
    have waits (z) (mem : z ∈ l1.deferred.val) : Pending q z := (told.later z mem).elim (waits z) fun w => ⟨k,x,here,is,w⟩
    refine Every.step fun cf go => ?_
    obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · obtain ⟨t,head,dest,target,vacant,⟨rows,gives,put⟩,later⟩ := read_table_by (q := q) gnu read
      exact .value ⟨inside,rfl,old.next here is small head dest target gives vacant put later,told.other,waits⟩
    · refine .step fun _ _ => .value ⟨fun _ _ => ?_,waits⟩
      rcases told.err e rfl with target | ⟨at_,used⟩ | link | ⟨head,target,fault⟩
      · exact .target here is target
      · obtain ⟨no,_⟩ | ⟨_,j,y,lt,there,is',dest,_⟩ := old.every _ _ at_
        · exact (used no).elim
        · exact .shared there here lt is' is dest
      · exact .link here is link
      · subst head
        exact .table here is target fault
  refine loop_ok (fun p => ∃ k, k ≤ q.sections.val.length ∧ p.1 = ⟨q.sections,k⟩ ∧ SlotsKeptBy lld q k p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ∧
      p.2.2.2.1.allocated_ordered = false ∧ ∀ z ∈ p.2.2.2.2.deferred.val, Pending q z) (fun p => q.sections.val.length - p.1.i)
    (fun z => (∀ e, z.1 = .Err e → Spoiled q) ∧ ∀ w ∈ z.2.2.2.2.deferred.val, Pending q w) ?_ ?_ _ _
    ⟨0,Nat.zero_le _,(same first).symm,⟨by simp [zero],limit,by simp [none_],fun s v at_ => .inl ⟨clear _ (List.mem_of_getElem? at_),fun j _ lt => by omega⟩⟩,
      other,by simp [empty]⟩ run
  · rintro ⟨it,s,t,f,l⟩ y ⟨k,upto,at_,old,ord,waits⟩ step
    dsimp only at at_ old ord waits
    subst at_
    obtain ⟨lt,a,b,c,d⟩ := one k s t f l old ord waits _ step
    refine ⟨⟨k+1,lt,a,b,c,d⟩,?_⟩
    rw [a]; dsimp only; omega
  · rintro ⟨it,s,t,f,l⟩ z ⟨k,upto,at_,old,ord,waits⟩ step
    dsimp only at at_ old ord waits
    subst at_
    exact one k s t f l old ord waits _ step

#print axioms headers_tell

end bald_input_parse
