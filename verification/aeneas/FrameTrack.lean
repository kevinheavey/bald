import FramePlan

/-! `Tracker` takes each FDE that the walk over a section shows it, and ends with a plan for no more FDEs than that. -/
open Aeneas Aeneas.Std Result bald_eh_frame bald_eh_frame.bald_eh_frame_plan
open bald_eh_frame.bald_eh_frame_policy (HeaderPlanBuilder)
open FramePlan (Small Collects)
namespace FrameTrack
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The FDEs of a run that is still open. -/
def opened : Option Run → Nat
  | none => 0
  | some r => r.starts.count.val

/-- After `n` FDEs: those of the runs that ended and of the open one are no more, the open run has one, and its code addresses are narrow. -/
structure Counts (n : Nat) (t : Tracker) : Prop where
  small : ∃ m, Small m t.builder ∧ m + opened t.run ≤ n
  open_ : ∀ r, t.run = some r → 0 < r.starts.count.val ∧ r.coordinate.width.val ≤ 8

theorem Counts.mono {m n : Nat} {t : Tracker} (h : Counts m t) (le : m ≤ n) : Counts n t := by
  obtain ⟨⟨k,small,room⟩,open_⟩ := h
  exact ⟨⟨k,small,by omega⟩,open_⟩

/-- A run joins the plan. -/
theorem pushes (collects : Collects σ) {b : HeaderPlanBuilder} {m : Nat} (small : Small m b) (count : Std.Usize) (some_ : 0 < count.val)
    (room : m+count.val < 4294967296) (incoming : FramePlan.Span) (exact_ unordered : Bool) :
    ∃ b', HeaderPlanBuilder.push_span (σ := σ) b count incoming exact_ unordered = ok b' ∧ Small (m+count.val) b' := by
  have wide : (4294967295 : Nat) ≤ Std.Usize.max := by scalar_tac
  obtain ⟨sum,add,wrap,is⟩ := Straight.plusSize b.count count (by have := small.1; omega)
  obtain ⟨b',run,same,len⟩ := FramePlan.merges collects {b with count := sum, unordered := b.unordered || unordered, exact := b.exact || exact_} incoming
    (by have := small.2; simp only; omega)
  refine ⟨b',?_,by rw [same]; have := small.1; simp only; omega,by have := small.2; simp only at len; omega⟩
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have ne : ¬ count = 0#usize := by scalar_tac
  have both := And.intro (And.intro (And.intro add wrap) @pure_) (Straight.holds _ ne)
  unfold HeaderPlanBuilder.push_span
  simp only [bind_ok,both]
  exact run

omit [Calls σ] in
theorem places (base value size : Std.U64) (addend : Std.I64) : ∃ o, bald_eh_frame.bald_eh_frame_runs.spans.place base value size addend = ok o := by
  unfold bald_eh_frame.bald_eh_frame_runs.spans.place
  cases U64.checked_add_signed value addend with
  | none => exact ⟨none,by simp [lift,core.option.Try.branch,core.option.FromResidual.from_residual]⟩
  | some v => simp only [lift,bind_ok,core.option.Try.branch]; split <;> exact ⟨_,rfl⟩

/-- **`flush` ends the open run**, and changes nothing without one. -/
theorem flushes (collects : Collects σ) {n : Nat} {t : Tracker} (counts : Counts n t) (few : n < 4294967296) :
    ∃ t', Tracker.flush (σ := σ) t = ok t' ∧ Small n t'.builder ∧ t'.run = none ∧ t'.key = t.key := by
  obtain ⟨⟨m,small,room⟩,open_⟩ := counts
  obtain ⟨key,builder,run,decision⟩ := t
  cases run with
  | none => exact ⟨⟨key,builder,none,decision⟩,rfl,small.mono (by simpa [opened] using room),rfl,rfl⟩
  | some r =>
    obtain ⟨some_,_⟩ := open_ r rfl
    simp only [opened] at room
    obtain ⟨low,from_⟩ := places r.coordinate.base r.coordinate.value r.coordinate.size r.starts.first
    obtain ⟨h,top⟩ : ∃ h, r.starts.high = ok h := by
      unfold bald_eh_frame.bald_eh_frame_runs.spans.Starts.high; split <;> exact ⟨_,rfl⟩
    obtain ⟨high,upto⟩ := places r.coordinate.base r.coordinate.value r.coordinate.size h
    have flag : ∃ e, (if r.exact then (ok ((none : Option Run),true) : Result (Option Run × Bool)) else if r.unordered then ok (none,true) else do
        let b := core.option.Option.is_none low
        let b1 : Bool ← if b then ok true else ok (core.option.Option.is_none high)
        ok (none,b1)) = ok (none,e) := by
      cases r.exact <;> cases r.unordered <;> cases low <;> simp [core.option.Option.is_none]
    obtain ⟨e,flag⟩ := flag
    have choice : ∃ d, (if e then do
        let b ← Decision.Insts.CoreCmpPartialEqDecision.eq decision Decision.Proven
        if b then ok Decision.NeedsReplay else ok decision
      else ok decision) = ok d := by
      cases e with
      | false => exact ⟨_,rfl⟩
      | true => simp only [ite_true,Decision.Insts.CoreCmpPartialEqDecision.eq,bind_ok]; split <;> exact ⟨_,rfl⟩
    obtain ⟨d,choice⟩ := choice
    obtain ⟨b',push,grown⟩ := pushes (σ := σ) collects small r.starts.count some_ (by omega)
      ⟨r.coordinate.output,core.option.Option.unwrap_or low 0#u64,core.option.Option.unwrap_or high core.num.U64.MAX⟩ e r.unordered
    refine ⟨⟨key,b',none,d⟩,?_,grown.mono room,rfl,rfl⟩
    unfold Tracker.flush
    simp only [core.option.Option.take]
    simp only [from_,top,upto,bind_ok,lift,flag,uncurry_apply_pair,choice,push]

omit [Foreign σ] [Calls σ] in
/-- An FDE that the plan can only count. -/
theorem unknown {b : HeaderPlanBuilder} {n : Nat} (small : Small n b) (room : n < 4294967295) :
    ∃ b', HeaderPlanBuilder.push_unknown b = ok b' ∧ Small (n+1) b' := by
  obtain ⟨sum,add,wrap,is⟩ := Straight.plusSize b.count 1#usize (by have := small.1; scalar_tac)
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro add wrap) @pure_
  refine ⟨{b with count := sum, exact := true},?_,?_,small.2.trans (Nat.le_succ _)⟩
  · unfold HeaderPlanBuilder.push_unknown
    simp only [both,bind_ok]
  · have := small.1; simp only; scalar_tac

/-- The rows that an iterator has left. -/
def left : bald_reloc_records.iter.Iter → Nat
  | .Full it => it.slice.val.length - it.i
  | .Compact it => it.slice.val.length - it.i

/-- Both forms of a table run through their rows. -/
theorem nexts : ∀ it : bald_reloc_records.iter.Iter, ∃ o it', bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next it = ok (o,it') ∧
    (o = none ∨ left it' < left it)
  | .Full ⟨s,i⟩ => by
    unfold bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
    by_cases lt : i < s.len
    · refine ⟨some s[i],.Full ⟨s,i+1⟩,?_,.inr ?_⟩
      · simp only [core.slice.iter.IteratorSliceIter.next,lt,↓reduceDIte,bind_ok,uncurry_apply_pair,core.option.Option.copied]
      · simp only [left]; scalar_tac
    · refine ⟨none,.Full ⟨s,i⟩,?_,.inl rfl⟩
      simp only [core.slice.iter.IteratorSliceIter.next,lt,↓reduceDIte,bind_ok,uncurry_apply_pair,core.option.Option.copied]
  | .Compact ⟨s,i⟩ => by
    unfold bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
    by_cases lt : i < s.len
    · refine ⟨some (FrameSource.full s[i]),.Compact ⟨s,i+1⟩,?_,.inr ?_⟩
      · simp only [core.slice.iter.IteratorSliceIter.next,lt,↓reduceDIte,bind_ok,uncurry_apply_pair,core.option.Option.map,
          bald_reloc_records.iter.IteratorIterRela.next.closure.Insts.CoreOpsFunctionFnOnceTupleShared2CompactRelaRela.call_once,FrameSource.full_is,bind_tc_ok]
      · simp only [left]; scalar_tac
    · refine ⟨none,.Compact ⟨s,i⟩,?_,.inl rfl⟩
      simp only [core.slice.iter.IteratorSliceIter.next,lt,↓reduceDIte,bind_ok,uncurry_apply_pair,core.option.Option.map]

theorem crowded_runs («at» stop own : Std.U64) : ∀ (n : Nat) (it : bald_reloc_records.iter.Iter) (here : Std.Usize), left it ≤ n → here.val ≤ 1 →
    ∃ b, crowded_loop it «at» stop own here = ok b := by
  intro n
  induction n with
  | zero =>
    intro it here le _
    obtain ⟨o,it',run,(rfl | lt)⟩ := nexts it
    · exact ⟨false,LoopRounds.last (by simp only [crowded_loop.body,run,bind_ok,uncurry_apply_pair])⟩
    · omega
  | succ n more =>
    intro it here le few
    obtain ⟨o,it',run,next⟩ := nexts it
    cases o with
    | none => exact ⟨false,LoopRounds.last (by simp only [crowded_loop.body,run,bind_ok,uncurry_apply_pair])⟩
    | some row =>
      have lt : left it' < left it := by rcases next with h | h; cases h; exact h
      have bit : (core.convert.num.FromUsizeBool.from (row.r_offset = «at»)).val ≤ 1 := by
        cases decide (row.r_offset = «at») <;> decide
      obtain ⟨sum,add,wrap,is⟩ := Straight.plusSize here (core.convert.num.FromUsizeBool.from (row.r_offset = «at»)) (by scalar_tac)
      have pure_ {α : Type} (x : α) : lift x = ok x := rfl
      have both := And.intro (And.intro add wrap) @pure_
      by_cases many : sum > 1#usize
      · exact ⟨true,LoopRounds.last (by simp only [crowded_loop.body,run,bind_ok,uncurry_apply_pair,both,many,ite_true])⟩
      · obtain ⟨b,rest⟩ := more it' sum (by omega) (by scalar_tac)
        by_cases a : row.r_offset ≥ «at»
        · by_cases c : row.r_offset < stop
          · by_cases d : (row.r_offset != own) = true
            · exact ⟨true,LoopRounds.last (by simp only [crowded_loop.body,run,bind_ok,uncurry_apply_pair,both,many,a,c,d,ite_true,ite_false])⟩
            · exact ⟨b,(LoopRounds.more (by simp only [crowded_loop.body,run,bind_ok,uncurry_apply_pair,both,many,a,c,d,ite_true,ite_false]; rfl)).trans rest⟩
          · exact ⟨b,(LoopRounds.more (by simp only [crowded_loop.body,run,bind_ok,uncurry_apply_pair,both,many,a,c,ite_true,ite_false])).trans rest⟩
        · exact ⟨b,(LoopRounds.more (by simp only [crowded_loop.body,run,bind_ok,uncurry_apply_pair,both,many,a,ite_false])).trans rest⟩

theorem crowds {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela} (table : FrameSource.Table t rs) (first last : Std.Usize)
    (order : first.val ≤ last.val) (inside : last.val ≤ rs.length) («at» stop own : Std.U64) : ∃ b, crowded t ⟨first,last⟩ «at» stop own = ok b := by
  obtain ⟨m,len,is⟩ := table.count
  unfold crowded bald_reloc_records.Relocations.slice bald_reloc_records.Relocations.get_range
  cases t with
  | Full rows =>
    have same : rows.val.length = rs.length := by
      simp only [bald_reloc_records.Relocations.len,ok.injEq] at len
      rw [← is,← len]; simp
    have le : first ≤ last := order
    have fits : last.val ≤ rows.val.length := same ▸ inside
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,le,fits,and_self,ite_true,bind_ok,bind_tc_ok,core.option.Option.map,
      P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,bald_reloc_records.Relocations.Full.constructor,
      core.option.Option.expect,ofOption,bald_reloc_records.Relocations.iter,core.slice.Slice.iter]
    exact crowded_runs _ _ _ _ _ 0#usize (Nat.le_refl _) (by decide)
  | Compact rows =>
    have same : rows.val.length = rs.length := by
      simp only [bald_reloc_records.Relocations.len,ok.injEq] at len
      rw [← is,← len]; simp
    have le : first ≤ last := order
    have fits : last.val ≤ rows.val.length := same ▸ inside
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,le,fits,and_self,ite_true,bind_ok,bind_tc_ok,core.option.Option.map,
      P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,bald_reloc_records.Relocations.Compact.constructor,
      core.option.Option.expect,ofOption,bald_reloc_records.Relocations.iter,core.slice.Slice.iter]
    exact crowded_runs _ _ _ _ _ 0#usize (Nat.le_refl _) (by decide)

/-- A symbol of the relocation's own file, in a section that the file has and the link has placed. -/
structure Names (c : Context) (r : bald_elf_abi.Rela) (home : Nat) : Prop where
  obj : ∃ obj placed, Slice.index_usize c.files (UScalar.cast .Usize c.section.file) = ok obj ∧
    Slice.index_usize c.placements (UScalar.cast .Usize c.section.file) = ok placed ∧ FrameSource.In obj (r.r_info.val/2^32) home ∧
    home < obj.sections.val.length ∧ home < placed.val.length ∧ r.r_info.val/2^32 < obj.first_global.val

omit [Foreign σ] [Calls σ] in
theorem direct_width (machine : Std.U16) (relocation : Std.U32) (encoding : Std.U8) (converted : Bool) :
    ∃ w, direct machine relocation encoding converted = ok w ∧ w.val ≤ 8 := by
  unfold direct
  repeat' split
  all_goals exact ⟨_,rfl,by decide⟩

theorem sym_runs (r : bald_elf_abi.Rela) : ∃ s, bald_elf_abi.Rela.sym r = ok s ∧ s.val = r.r_info.val/2^32 := FrameParsed.sym_exact (FrameSource.row r)
theorem kind_runs (r : bald_elf_abi.Rela) : ∃ s, bald_elf_abi.Rela.rtype r = ok s := (FrameParsed.kind_exact (FrameSource.row r)).imp fun _ h => h.1

omit [Calls σ] in
/-- **`classify` answers for the relocations of an unwind section in a GNU link**, and gives no code address of more than eight bytes. -/
theorem classifies {c : Context} {r : bald_elf_abi.Rela} {home : Nat} (names : Names c r home) (gnu : c.policy.lld = false) (encoding : Std.U8)
    (converted : Bool) : ∃ t, classify c r encoding converted = ok t ∧ ∀ k, t = .Known k → k.width.val ≤ 8 := by
  obtain ⟨obj,placed,file,places,in_,has,put,own⟩ := names
  obtain ⟨s,sym,is⟩ := sym_runs r
  obtain ⟨kind,type_⟩ := kind_runs r
  have wide : (UScalar.cast .Usize s : Std.Usize).val = r.r_info.val/2^32 := by
    rw [UScalar.cast_val_eq,← is]; exact Nat.mod_eq_of_lt (by scalar_tac)
  rw [← wide] at in_ own
  obtain ⟨k,section_,at_⟩ := FrameSource.section_exact in_
  obtain ⟨y,entry,_⟩ := in_
  have entry : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym) obj.symbols (UScalar.cast .Usize s) = ok (some y) :=
    (show _ = ok obj.symbols.val[(UScalar.cast .Usize s : Std.Usize).val]? from rfl).trans (congrArg ok entry)
  have local_ : (UScalar.cast .Usize s : Std.Usize) < obj.first_global := own
  have global_ : ¬ (UScalar.cast .Usize s : Std.Usize) ≥ obj.first_global := by scalar_tac
  rw [← at_] at has put
  obtain ⟨head,header⟩ : ∃ h, Slice.index_usize obj.sections (UScalar.cast .Usize k) = ok h :=
    ⟨_,by unfold Slice.index_usize; rw [show obj.sections[(UScalar.cast .Usize k : Std.Usize)]? = some _ from List.getElem?_eq_getElem has]⟩
  obtain ⟨p,place⟩ : ∃ h, Slice.index_usize placed (UScalar.cast .Usize k) = ok h :=
    ⟨_,by unfold Slice.index_usize; rw [show placed[(UScalar.cast .Usize k : Std.Usize)]? = some _ from List.getElem?_eq_getElem put]⟩
  obtain ⟨w,width,narrow⟩ := direct_width obj.e_machine kind encoding converted
  obtain ⟨tls,tlsRun⟩ : ∃ v, bald_elf_types.SHF_TLS = ok v := by
    unfold bald_elf_types.SHF_TLS
    exact ⟨_,Straight.shl _ _ (show _ ∧ _ by decide)⟩
  obtain ⟨order,orderRun⟩ : ∃ v, bald_elf_types.SHF_LINK_ORDER = ok v := by
    unfold bald_elf_types.SHF_LINK_ORDER
    exact ⟨_,Straight.shl _ _ (show _ ∧ _ by decide)⟩
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  unfold classify
  simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,file,sym,pure_,bind_ok,entry,gnu,Bool.false_eq_true,ite_false,
    bald_elf_abi.Sym.is_undef]
  split
  · exact ⟨_,rfl,fun _ h => by cases h⟩
  · simp only [section_,bind_ok,core.option.Option.map,
      classify.closure_1.Insts.CoreOpsFunctionFnOnceTupleSectionIdPairInputSectionIdU64.call_once,bald_input_types.InputSectionId.new,
      bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,
      type_,width,bald_layout_placement.PlacementTarget.output_section]
    simp only [bind_ok,bind_tc_ok,uncurry_apply_pair,bald_layout_placement.Placements.at,places,place,file,header,pure_,bald_layout_merge_types.OutputSectionId.from_u32,
      bald_layout_merge_types.OutputSectionId.index,bald_elf_abi.Sym.sym_type,tlsRun,orderRun]
    by_cases kept : p.out_sec > bald_layout_placement.PlacementTarget.MERGE
    · simp only [kept,ite_true,bind_ok]
      split
      · exact ⟨_,rfl,fun _ h => by cases h; exact narrow⟩
      · split <;> exact ⟨_,rfl,fun _ h => by cases h; exact narrow⟩
    · simp only [kept,ite_false,bind_ok]
      exact ⟨_,rfl,fun _ h => by cases h⟩

/-- **An FDE joins the open run**, which may end with it. -/
theorem steps (collects : Collects σ) {n m : Nat} {b : HeaderPlanBuilder} {r : Run} (small : Small m b) (room : m+r.starts.count.val ≤ n) (few : n+1 < 4294967296)
    (narrow : r.coordinate.width.val ≤ 8) {«at» : Std.U64} (near : «at».val < 2^32) (addend : Std.I64) (extent : Option Std.U64)
    (key : Option (Std.U64 × Std.U8 × Bool)) (d : Decision) :
    ∃ follows s, bald_eh_frame.bald_eh_frame_runs.spans.Starts.follow r.starts addend = ok (follows,s) ∧
      (∃ t, Tracker.flush (σ := σ) ⟨key,b,some {r with starts := s, unordered := true},d⟩ = ok t ∧ Counts (n+1) t) ∧
      ∃ range stop, («at» + (UScalar.cast .U64 r.coordinate.width : Std.U64) = ok range ∧ Std.U64.wrapping_add «at» (UScalar.cast .U64 r.coordinate.width) = range) ∧
        (range + (UScalar.cast .U64 r.coordinate.width : Std.U64) = ok stop ∧ Std.U64.wrapping_add range (UScalar.cast .U64 r.coordinate.width) = stop) ∧
      ∃ fits s', bald_eh_frame.bald_eh_frame_runs.spans.Starts.extent s extent = ok (fits,s') ∧
        ∀ e, Counts (n+1) ⟨key,b,some {r with starts := s', exact := e},d⟩ ∧
          ∃ t, Tracker.flush (σ := σ) ⟨key,b,some {r with starts := s', exact := e},d⟩ = ok t ∧ Counts (n+1) t := by
  have wide : (4294967295 : Nat) ≤ Std.Usize.max := by scalar_tac
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  obtain ⟨sum,add,wrap,is⟩ := Straight.plusSize r.starts.count 1#usize (by scalar_tac)
  have both := And.intro (And.intro add wrap) @pure_
  obtain ⟨follows,follow⟩ : ∃ f, bald_eh_frame.bald_eh_frame_runs.spans.Starts.follow r.starts addend = ok (f,{r.starts with last := addend, count := sum}) := by
    unfold bald_eh_frame.bald_eh_frame_runs.spans.Starts.follow
    by_cases none_ : r.starts.count = 0#usize
    · exact ⟨true,by simp only [none_,ite_true,bind_ok] at both ⊢; simp only [both,bind_ok]⟩
    · exact ⟨decide (r.starts.last < addend),by simp only [none_,ite_false,bind_ok,both]⟩
  have width : (UScalar.cast .U64 r.coordinate.width : Std.U64).val = r.coordinate.width.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨range,add1,wrap1,is1⟩ := Straight.plus64 «at» (UScalar.cast .U64 r.coordinate.width) (by scalar_tac)
  obtain ⟨stop,add2,wrap2,_⟩ := Straight.plus64 range (UScalar.cast .U64 r.coordinate.width) (by scalar_tac)
  obtain ⟨fits,s',extends_,same⟩ : ∃ f s', bald_eh_frame.bald_eh_frame_runs.spans.Starts.extent {r.starts with last := addend, count := sum} extent = ok (f,s') ∧
      s'.count = sum := by
    unfold bald_eh_frame.bald_eh_frame_runs.spans.Starts.extent
    cases extent with
    | none => exact ⟨_,_,rfl,rfl⟩
    | some size =>
      simp only [pure_,bind_ok]
      split
      · split <;> simp only [bind_ok]
        · exact ⟨_,_,rfl,rfl⟩
        · split <;> exact ⟨_,_,rfl,rfl⟩
      · exact ⟨_,_,rfl,rfl⟩
  have counted (r' : Run) (c : r'.starts.count = sum) (w : r'.coordinate = r.coordinate) : Counts (n+1) ⟨key,b,some r',d⟩ := by
    refine ⟨⟨m,small,?_⟩,fun q h => ?_⟩
    · simp only [opened,c]; scalar_tac
    · cases h; rw [c,w]; exact ⟨by scalar_tac,narrow⟩
  have ends (r' : Run) (c : r'.starts.count = sum) (w : r'.coordinate = r.coordinate) :
      ∃ t, Tracker.flush (σ := σ) ⟨key,b,some r',d⟩ = ok t ∧ Counts (n+1) t := by
    obtain ⟨t,run,small,none_,_⟩ := flushes collects (counted r' c w) few
    exact ⟨t,run,⟨_,small,by simp [none_,opened]⟩,fun q h => by rw [none_] at h; cases h⟩
  exact ⟨follows,_,follow,ends _ rfl rfl,range,stop,⟨add1,wrap1⟩,⟨add2,wrap2⟩,fits,s',extends_,fun e => ⟨counted _ same rfl,ends _ same rfl⟩⟩

/-- Whether the code address of an FDE names what that of the last one did. -/
theorem compares (a b : Option (Std.U64 × Std.U8 × Bool)) : ∃ x, core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption
    (TupleVUT.Insts.CoreCmpPartialEqTupleVUT core.cmp.PartialEqU64 core.cmp.PartialEqU8 core.cmp.PartialEqBool)) a b = ok x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  cases a with
  | none => cases b <;> simp []
  | some a =>
    cases b with
    | none => simp []
    | some b =>
      obtain ⟨a1,a2,a3⟩ := a; obtain ⟨b1,b2,b3⟩ := b
      by_cases one : a1 = b1 <;> by_cases two : a2 = b2 <;> by_cases three : a3 = b3 <;>
        simp [core.option.PartialEqOption.eq,core.tuple.PartialEqTriple.eq,
          core.tuple.PartialEqPair.eq,core.cmp.impls.PartialEqU64.eq,core.cmp.impls.PartialEqU8.eq,core.cmp.impls.PartialEqBool.eq,liftFun2,one,two,three]

omit [Foreign σ] [Calls σ] in
theorem decides (a b : Decision) : Decision.Insts.CoreCmpPartialEqDecision.eq a b = ok (decide (a.ctorIdx = b.ctorIdx)) := by
  cases a <;> cases b <;> first | simp [Decision.Insts.CoreCmpPartialEqDecision.eq,Decision.ctorIdx,read_discriminant,Decision.read_discriminant]

omit [Foreign σ] [Calls σ] in
theorem closed {n : Nat} {b : HeaderPlanBuilder} (small : Small n b) (key : Option (Std.U64 × Std.U8 × Bool)) (d : Decision) : Counts n ⟨key,b,none,d⟩ :=
  ⟨⟨n,small,by simp [opened]⟩,fun _ h => by cases h⟩

set_option hygiene false in
/-- `observe` with an open run, for which `steps` gave `here`. -/
macro "take_step" : tactic => `(tactic| (
  obtain ⟨follows,s,follow,⟨t1,end1,c1⟩,range,stop,near1,far,fits,s',extends_,after⟩ := here
  unfold Run.follow
  simp only [follow,bind_ok,uncurry_apply_pair]
  cases follows with
  | false => simp only [Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry]; exact ⟨t1,end1,c1⟩
  | true =>
    simp only [ite_true,pure_,near1,bind_ok,gnu,Bool.false_eq_true,ite_false,extends_,uncurry_apply_pair]
    cases fits with
    | false =>
      obtain ⟨_,t2,end2,c2⟩ := after true
      simp only [Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry]
      exact ⟨t2,end2,c2⟩
    | true =>
      by_cases more : second < last
      · obtain ⟨x,crowd⟩ := crowd stop r.r_offset
        simp only [ite_true,both,bind_ok,more,far,crowd,uncurry]
        cases x with
        | false => simp only [Bool.false_eq_true,ite_false]; exact ⟨_,rfl,(after false).1⟩
        | true => obtain ⟨_,t2,end2,c2⟩ := after true; simp only [ite_true]; exact ⟨t2,end2,c2⟩
      · simp only [ite_true,both,bind_ok,more,uncurry,Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,(after false).1⟩))

/-- **`observe` takes an FDE** whose code address names a section of its own file. -/
theorem observes (collects : Collects σ) {n : Nat} {t : Tracker} (counts : Counts n t) (few : n+1 < 4294967296) {c : Context} (gnu : c.policy.lld = false)
    {r : bald_elf_abi.Rela} {home : Nat} (names : Names c r home) {relas : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela}
    (table : FrameSource.Table relas rs) (first last : Std.Usize) (order : first.val ≤ last.val) (inside : last.val ≤ rs.length)
    (brief : rs.length < 2^31) {«at» : Std.U64} (near : «at».val < 2^32) (encoding : Std.U8) (converted : Bool) (extent : Option Std.U64) :
    ∃ t', Tracker.observe (σ := σ) t c «at» encoding converted (some r) relas ⟨first,last⟩ extent = ok t' ∧ Counts (n+1) t' := by
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  obtain ⟨second,add,wrap,_⟩ := Straight.plusSize first 1#usize (by scalar_tac)
  have both := And.intro (And.intro add wrap) @pure_
  obtain ⟨x,compare⟩ := compares t.key (some (r.r_info,encoding,converted))
  -- What happens once the open run is known.
  have goes {m : Nat} {b : HeaderPlanBuilder} {q : Run} (small : Small m b) (room : m+q.starts.count.val ≤ n) (narrow : q.coordinate.width.val ≤ 8)
      (key : Option (Std.U64 × Std.U8 × Bool)) (d : Decision) := steps (σ := σ) collects small room few narrow near r.r_addend extent key d
  have crowd := crowds table first last order inside «at»
  obtain ⟨key,builder,run,decision⟩ := t
  dsimp only at compare
  unfold Tracker.observe
  cases decision with
  | Omit => exact ⟨_,by simp only [decides,bind_ok,decide_true,ite_true],counts.mono (Nat.le_succ _)⟩
  | _ =>
    have proven : (Decision.Proven.ctorIdx = Decision.Omit.ctorIdx) = False ∧ (Decision.Proven.ctorIdx = Decision.NeedsReplay.ctorIdx) = False ∧
      (Decision.NeedsReplay.ctorIdx = Decision.Omit.ctorIdx) = False := by simp [Decision.ctorIdx]
    simp only [decides,proven,decide_true,decide_false,ite_true,bind_ok,compare,gnu,Bool.false_eq_true,ite_false]
    cases x with
    | true =>
      obtain ⟨⟨key1,b1,run1,d1⟩,flush,small,none_,_⟩ := flushes collects counts (by omega)
      dsimp only at small none_
      subst none_
      obtain ⟨k,class_,narrow⟩ := classifies names gnu encoding converted
      obtain ⟨b2,push,grown⟩ := unknown small (by omega)
      have closed_ {b : HeaderPlanBuilder} (s : Small (n+1) b) (k d) : Counts (n+1) ⟨k,b,none,d⟩ := closed s k d
      unfold Tracker.enter
      simp only [ite_true,flush,uncurry_apply_pair,class_,bind_ok,push]
      cases k with
      | Omit =>
        unfold HeaderPlanBuilder.push_omit
        simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,closed_ (b := {b1 with omitted := true}) ⟨small.1.trans (Nat.le_succ _),small.2.trans (Nat.le_succ _)⟩ _ _⟩
      | Unknown =>
        simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,closed_ grown _ _⟩
      | Known at_ =>
        by_cases exact_ : at_.exact = true
        · simp only [exact_,ite_true,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
          exact ⟨_,rfl,closed_ grown _ _⟩
        by_cases unsorted : c.unsorted = true
        · simp only [exact_,unsorted,ite_true,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
          exact ⟨_,rfl,closed_ grown _ _⟩
        by_cases sure : decide (d1.ctorIdx = Decision.Proven.ctorIdx) = true
        · have here := goes (q := ⟨at_,⟨r.r_addend,r.r_addend,r.r_addend,true,0#usize⟩,false,false⟩) small (Nat.le_refl _) (narrow _ rfl)
            (some (r.r_info,encoding,converted)) d1
          have fresh : bald_eh_frame.bald_eh_frame_runs.spans.Starts.new r.r_addend (decide ¬c.policy.lld = true) = ok ⟨r.r_addend,r.r_addend,r.r_addend,true,0#usize⟩ := by
            rw [gnu]; rfl
          simp only [exact_,unsorted,decides,sure,ite_true,fresh,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
          take_step
        · simp only [exact_,unsorted,decides,sure,ite_true,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
          exact ⟨_,rfl,closed_ (small.mono (Nat.le_succ _)) _ _⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      cases run with
      | none => exact ⟨_,rfl,counts.mono (Nat.le_succ _)⟩
      | some q =>
        obtain ⟨⟨m,small,room⟩,open_⟩ := counts
        have here (d : Decision) := goes small room (open_ q rfl).2 key d
        first | (replace here := here .Proven; take_step) | (replace here := here .NeedsReplay; take_step)

/-- The two uses of `Box` by `bald-eh-frame` that Aeneas leaves foreign: a box of a default value holds it. -/
structure Boxes (σ : Type) [Foreign σ] [Calls σ] : Prop where
  boxed : ∀ {T : Type} (d : core.default.Default T), Box.Insts.CoreDefaultDefault.default (σ := σ) d = d.default
  called : ∀ {T : Type} (d : core.default.Default T), (P.Insts.CoreOpsFunctionFnOnceTupleBox (σ := σ) d).call_once
    (Box.Insts.CoreDefaultDefault.default (σ := σ) d) () = d.default

omit [Foreign σ] [Calls σ] in
theorem plan_default : HeaderPlanBuilder.Insts.CoreDefaultDefault.default = ok ⟨0#usize,.new _,⟨0#usize,none⟩,false,false,false⟩ := by
  simp only [HeaderPlanBuilder.Insts.CoreDefaultDefault.default,bald_eh_frame.bald_eh_frame_policy.SpanIndex.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,bind_ok,
    core.default.DefaultUsize.default]
  rfl

/-- **The plan of a section's header takes what the walk shows it.** The section's relocations name symbols of its own file, in sections that the
link has placed. -/
theorem tracks (boxes : Boxes σ) (collects : Collects σ) {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {at_ : bald_input_types.InputSectionId} {obj : bald_input_types.ObjectFile}
    {placed : Slice bald_layout_placement.Placement} {data : Slice Std.U8} {relas : bald_reloc_records.Relocations}
    (reads : FrameSection.Reads (σ := σ) files placements at_ obj placed data relas) {rs : List bald_elf_abi.Rela} {home : Nat → Nat}
    (sound : FrameSource.Sound ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ rs home) {p : bald_eh_frame.bald_eh_frame_policy.Policy}
    (gnu : p.lld = false) (own : ∀ r ∈ rs, r.r_info.val/2^32 < obj.first_global.val) (all : obj.sections.val.length ≤ placed.val.length) :
    FrameSection.Tracks (σ := σ) Counts files resolution placements at_ data p relas rs where
  fresh := by
    have empty : Tracker.Insts.CoreDefaultDefault.default = ok ⟨none,⟨0#usize,.new _,⟨0#usize,none⟩,false,false,false⟩,none,.Proven⟩ := by
      simp only [Tracker.Insts.CoreDefaultDefault.default,plan_default,core.option.Option.Insts.CoreDefaultDefault.default,
        Decision.Insts.CoreDefaultDefault.default,bind_ok]
    exact ⟨_,(boxes.boxed _).trans empty,closed (b := ⟨0#usize,.new _,⟨0#usize,none⟩,false,false,false⟩) (by constructor <;> simp) none .Proven⟩
  takes unsorted := by
    refine ⟨⟨files,resolution,placements,at_,data,p,unsorted,obj.big_endian⟩,?_,fun n t f few held shown => ?_⟩
    · simp only [Context.new,bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,reads.file,bind_ok]
    · obtain ⟨_,mem,rela⟩ := shown.rela
      obtain ⟨r,here,rfl⟩ := List.mem_map.mp mem
      obtain ⟨in_,has⟩ := sound.names r here
      have near : (UScalar.cast .U64 f.pc_start : Std.U64).val < 2^32 := by
        rw [UScalar.cast_val_eq]; exact (Nat.mod_le _ _).trans_lt shown.place
      have rows := shown.rows
      rw [List.length_map] at rows
      obtain ⟨t',run,next⟩ := observes collects held (by omega) (c := ⟨files,resolution,placements,at_,data,p,unsorted,obj.big_endian⟩) gnu
        ⟨obj,placed,reads.file,reads.places,in_,has,has.trans_le all,own r here⟩ sound.table f.first f.last rows.1 rows.2 sound.few near f.pc_enc f.converted f.extent
      refine ⟨t',?_,next⟩
      simp only [Tracker.Insts.Bald_eh_frame_collectWalkObserverHeaderRows.fde,FrameSection.seen,rela,Option.map,lift,bind_ok]
      exact run

/-- **Nothing is left to ask of the plans once the sections are read.** -/
theorem ends (boxes : Boxes σ) (collects : Collects σ) : FramePlan.Ends (σ := σ) Counts where
  finish n t few held := by
    obtain ⟨t',run,small,_⟩ := flushes collects held (by omega)
    exact ⟨t'.builder,by simp only [Tracker.finish,run,bind_ok],small⟩
  starts := by
    refine ⟨⟨0#usize,.new _,⟨0#usize,none⟩,false,false,false⟩,?_,by constructor <;> simp⟩
    have made := boxes.called HeaderPlanBuilder.Insts.CoreDefaultDefault
    simp only [plan_default] at made
    simp only [core.bool.Bool.then,made,ite_true,bind_tc_ok]
  collects := collects

#print axioms observes
#print axioms tracks
#print axioms ends
end FrameTrack
