import FrameSplit

/-! `write_records` of `bald-output-eh-record` writes all records of an x86-64 link, on any number of threads. -/
open Aeneas Aeneas.Std Result PartialLoop
open bald_output_eh_record bald_output_eh_record.runs
open FrameWriteRun (spans collects rowsOf)
open FrameWrittenRun (Shows)
open FrameSplit
namespace FrameThreads
variable {σ : Type} [Foreign σ] [Calls σ]

/-- No record of the link has other bytes than its input. -/
def Whole (e : bald_layout_script_types.EhFrames) : Prop := ∀ p, e.header_proof = some p → p.rewrites = none

/-- So each has its length in the input. -/
theorem lengths {e : bald_layout_script_types.EhFrames} (whole : Whole e) (f : bald_layout_script_types.Frag) :
    bald_layout_script_types.EhFrames.output_len e f = ok (core.convert.num.FromU64U32.from f.len) := by
  have none_ : bald_layout_script_types.EhFrames.rewrite_record e f.out_off = ok none := by
    unfold bald_layout_script_types.EhFrames.rewrite_record
    cases h : e.header_proof with
    | none => simp [core.option.Option.as_ref,core.option.Try.branch,core.option.FromResidual.from_residual]
    | some p => simp [core.option.Option.as_ref,core.option.Try.branch,core.option.FromResidual.from_residual,whole p h]
  unfold bald_layout_script_types.EhFrames.output_len
  simp [none_,lift,core.option.Option.map_or]

/-- What is assumed of functions that are not translated. -/
structure Shared (σ : Type) [Foreign σ] [Calls σ] : Prop where
  threads : ∃ n, rayon_core.current_num_threads (σ := σ) = ok n
  /-- It does nothing, or runs `f` on some bytes `s` first and copies the result unless `f` returned an error. -/
  materialize : ∀ {T F : Type} (inst : core.ops.function.FnOnce F (Slice Std.U8) (core.result.Result T anyhow.Error × Slice Std.U8)) (out : Slice Std.U8) (f : F),
    bald_output_compare.scratch.materialize inst out f = ok (.Ok none,out) ∨
    ∃ s : Slice Std.U8, s.val.length = out.val.length ∧ ∀ r s', inst.call_once f s = ok (r,s') → bald_output_compare.scratch.materialize inst out f = ok (match r with
      | .Ok x => (.Ok (some x),s')
      | .Err e => (.Err e,out))

/-- Byte `k` of the section belongs to none of these records. -/
def Free (frags : List bald_layout_script_types.Frag) (k : Nat) : Prop := ∀ f ∈ frags, ¬(f.out_off.val ≤ k ∧ k < f.out_off.val+f.len.val)

/-- A thread returned `y` for the run `r`: the rows of its records, whose bytes are in place. The others stay, or become zero. -/
def Did (S : bald_layout_script_types.Frag → List Std.U8 → Prop) (new : bald_layout_script_types.Frag → List (Std.U64 × Std.U64))
    (wrong : bald_layout_script_types.Frag → Prop) (r : Run)
    (y : core.result.Result (WrittenRun (σ := σ)) anyhow.Error × Run) : Prop :=
  y.2.bytes.val.length = r.bytes.val.length ∧ (∀ e, y.1 = .Err e → ∃ f ∈ r.frags.val, wrong f) ∧ ∀ w, y.1 = .Ok w → w.fdes.val = r.frags.val.flatMap new ∧
    (∀ f ∈ r.frags.val, S f ((y.2.bytes.val.drop (f.out_off.val-r.start.val)).take f.len.val)) ∧
    ∀ k < r.bytes.val.length, Free r.frags.val (r.start.val+k) → Kept r.bytes.val y.2.bytes.val k

theorem rows_all (new : bald_layout_script_types.Frag → List (Std.U64 × Std.U64)) (l : List bald_layout_script_types.Frag) :
    rowsOf (fun i => (l[i]?.map new).getD []) l.length = l.flatMap new := by
  unfold rowsOf
  rw [List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp) fun i h _ => ?_
  have : i < l.length := by simpa using h
  simp [this]

theorem mapped (linked : FrameRender.Linked σ) {c : FragContext (σ := σ)} (alone : c.recording = false) (whole : Whole c.layout.eh)
    {S : bald_layout_script_types.Frag → List Std.U8 → Prop} {new : bald_layout_script_types.Frag → List (Std.U64 × Std.U64)} {wrong : bald_layout_script_types.Frag → Prop} {o : List Std.U8} {r : Run} (room : Room o r)
    (small : o.length ≤ Std.Usize.max) (shows_ : ∀ (i : Nat) f, r.frags.val[i]? = some f → Shows c r.frags (collects c) i f.len.val (S f) (new f) (wrong f))
    (clear : Bool) (out : Slice Std.U8) (len : out.val.length = r.bytes.val.length)
    (old : clear = true ∨ out = r.bytes) :
    ∃ q out', write_mapped false clear c r.frags r.start out = ok (q,out') ∧ Did S new wrong r (q,{ r with bytes := out' }) := by
  have go : write_mapped false clear c r.frags r.start out = write_run false clear false c r.frags 0#usize r.start out := by
    unfold write_mapped
    cases h : c.layout.eh.header_proof with
    | none => simp [core.option.Option.as_ref,core.option.Option.is_some_and]
    | some p =>
      simp [core.option.Option.as_ref,core.option.Option.is_some_and,
        write_mapped.closure.Insts.CoreOpsFunctionFnOnceTupleShared6BoxHeaderProofBool.call_once,whole p h]
  have short := room.short
  obtain ⟨q,out',run,size_,far,good⟩ := FrameWrittenRun.written linked c alone r.frags clear (fun i => match r.frags.val[i]? with | some f => S f | none => fun _ => False)
    (fun i => (r.frags.val[i]?.map new).getD []) (wrong := fun i => ∀ f, r.frags.val[i]? = some f → wrong f)
    (fun i f h => by simpa only [h,Option.map_some,Option.getD_some,Option.some.injEq,forall_eq'] using shows_ i f h) room.fits r.start out
    (fun i f h => (room.inside f (List.mem_of_getElem? h)).1) (by omega) (fun i f h => by have := (room.inside f (List.mem_of_getElem? h)).2; omega)
  refine ⟨q,out',go.trans run,by simp only; omega,fun e no => ?_,fun w yes => ?_⟩
  · obtain ⟨i,f,h,w⟩ := far e no
    exact ⟨f,List.mem_of_getElem? h,w f h⟩
  obtain ⟨rows,bytes,others⟩ := good w yes
  refine ⟨rows.trans (rows_all new _),fun f m => ?_,fun k lt free => ?_⟩
  rotate_left
  · have := others k (by omega) free
    unfold Kept
    rw [this]
    rcases old with rfl | rfl
    · exact .inr rfl
    · cases clear
      · exact .inl rfl
      · exact .inr rfl
  obtain ⟨i,h⟩ := List.getElem?_of_mem m
  have := bytes i f h
  rw [h] at this
  exact this

/-- `?` passes the error on. -/
theorem residual {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  exact Aeneas.Std.bind_ok _ _

/-- One thread. -/
theorem thread (linked : FrameRender.Linked σ) (shared : Shared σ) {c : FragContext (σ := σ)} (alone : c.recording = false) (whole : Whole c.layout.eh)
    {S : bald_layout_script_types.Frag → List Std.U8 → Prop} {new : bald_layout_script_types.Frag → List (Std.U64 × Std.U64)} {wrong : bald_layout_script_types.Frag → Prop} {o : List Std.U8} {r : Run} (room : Room o r)
    (small : o.length ≤ Std.Usize.max) (shows_ : ∀ (i : Nat) f, r.frags.val[i]? = some f → Shows c r.frags (collects c) i f.len.val (S f) (new f) (wrong f)) (compare : Bool) :
    ∃ y, write_records.closure.Insts.CoreOpsFunctionFnTupleRunResultWrittenRunError.call (false,compare,c) r = ok y ∧ Did S new wrong r y := by
  have direct := mapped linked alone whole room small shows_
  unfold write_records.closure.Insts.CoreOpsFunctionFnTupleRunResultWrittenRunError.call
  cases compare with
  | false =>
    obtain ⟨q,out',run,did⟩ := direct false r.bytes rfl (.inr rfl)
    simp only [write_records.closure.closure.Insts.CoreOpsFunctionFnTupleMut21SliceU8ResultWrittenRunError.call,run,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
    exact ⟨_,rfl,did⟩
  | true =>
    have once (s : Slice Std.U8) q out' (go : write_mapped false true c r.frags r.start s = ok (q,out')) :
        write_records.closure.closure.Insts.CoreOpsFunctionFnOnceTupleMut21SliceU8ResultWrittenRunError.call_once (false,true,c,r.frags,r.start) s = ok (q,out') := by
      simp only [write_records.closure.closure.Insts.CoreOpsFunctionFnOnceTupleMut21SliceU8ResultWrittenRunError.call_once,
        write_records.closure.closure.Insts.CoreOpsFunctionFnMutTupleMut21SliceU8ResultWrittenRunError.call_mut,
        write_records.closure.closure.Insts.CoreOpsFunctionFnTupleMut21SliceU8ResultWrittenRunError.call,go,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false,ite_true]
      rfl
    simp only [uncurry_apply_pair,ite_true]
    rcases shared.materialize write_records.closure.closure.Insts.CoreOpsFunctionFnOnceTupleMut21SliceU8ResultWrittenRunError r.bytes
      (false,true,c,r.frags,r.start) with run | ⟨s,len,run⟩
    · obtain ⟨q,out',go,did⟩ := direct true r.bytes rfl (.inl rfl)
      simp only [run,write_records.closure.closure.Insts.CoreOpsFunctionFnTupleMut21SliceU8ResultWrittenRunError.call,go,bind_ok,uncurry_apply_pair,Bool.false_eq_true,
        ite_false,ite_true,core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨_,rfl,did⟩
    · obtain ⟨q,out',go,did⟩ := direct true s len (.inl rfl)
      have run := run q out' (once s q out' go)
      cases q with
      | Ok w =>
        simp only at run
        simp only [run,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch]
        exact ⟨_,rfl,did⟩
      | Err e =>
        simp only at run
        simp only [run,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,residual]
        exact ⟨(.Err e,r),rfl,rfl,fun e' _ => did.2.1 e rfl,fun w h => by cases h⟩

/-- How many rows a thread returned. -/
def count : core.result.Result (WrittenRun (σ := σ)) anyhow.Error → Nat
  | .Ok w => w.fdes.val.length
  | .Err _ => 0

theorem extended {α : Type} (v w : alloc.vec.Vec α) (room : v.val.length + w.val.length ≤ Std.Usize.max) :
    ∃ u, alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec α) v w = ok u ∧ u.val = v.val ++ w.val := by
  have run := alloc.vec.Vec.extend_run (core.iter.traits.iterator.Iterator.Yields.ofVec w) v (by simpa using room)
  refine ⟨alloc.vec.Vec.from (v.val ++ w.val) (by simpa using room),?_,alloc.vec.Vec.from_val _ _⟩
  unfold alloc.vec.Vec.extend
  exact (Straight.pass rfl _).trans run

omit [Calls σ] in
theorem rows_exact (header : Bool) : ∀ (l : List (core.result.Result (WrittenRun (σ := σ)) anyhow.Error)) (iter : alloc.vec.into_iter.IntoIter (core.result.Result (WrittenRun (σ := σ)) anyhow.Error))
    (rows : alloc.vec.Vec (Std.U64 × Std.U64)) (slots : alloc.vec.Vec (alloc.vec.Vec bald_input_cache_types.FdeOutputSlot)), iter.val = l →
    rows.val.length+(l.map count).sum ≤ Std.Usize.max →
    ∃ r, write_records_loop0 iter false header rows slots = ok r ∧ (∀ e, r = .Err e → .Err e ∈ l) ∧ ∀ rows' slots', r = .Ok (rows',slots') →
      ∃ ws : List (WrittenRun (σ := σ)), l = ws.map .Ok ∧ (header = true → rows'.val = rows.val ++ ws.flatMap (·.fdes.val))
  | [], iter, rows, slots, is, _ => by
    have next : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next; split
      · rfl
      · rename_i h; rw [is] at h; cases h
    refine ⟨_,LoopRounds.last (x := (iter,rows,slots)) (by simp only [write_records_loop0.body,next,bind_ok,uncurry_apply_pair]; rfl),(fun _ h => by cases h),fun rows' slots' h => ⟨[],rfl,fun _ => ?_⟩⟩
    cases h; simp
  | x :: l, iter, rows, slots, is, room => by
    obtain ⟨iter',next,is'⟩ : ∃ iter', alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some x,iter') ∧ iter'.val = l := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next; split
      · rename_i h; rw [is] at h; cases h
      · rename_i h; rw [is] at h; cases h; exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩
    simp only [List.map_cons,List.sum_cons] at room
    cases x with
    | Err e =>
      refine ⟨.Err e,LoopRounds.last (x := (iter,rows,slots)) (by
        simp only [write_records_loop0.body,next,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,residual,bind_ok]),(fun _ h => by cases h; simp),fun _ _ h => by cases h⟩
    | Ok w =>
      simp only [count] at room
      obtain ⟨rows1,more,isMore⟩ : ∃ rows1, (if header = true then alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec (Std.U64 × Std.U64)) rows w.fdes else ok rows) = ok rows1 ∧
          (header = true → rows1.val = rows.val ++ w.fdes.val) ∧ rows1.val.length ≤ rows.val.length+w.fdes.val.length := by
        split
        · obtain ⟨u,run,is⟩ := extended rows w.fdes (by omega)
          exact ⟨u,run,fun _ => is,by rw [is,List.length_append]⟩
        · exact ⟨rows,rfl,fun h => by contradiction,by omega⟩
      obtain ⟨r,run,far,good⟩ := rows_exact header l iter' rows1 slots is' (by omega)
      refine ⟨r,(LoopRounds.more (x := (iter,rows,slots)) (y := (iter',rows1,slots)) (by
        simp only [write_records_loop0.body,next,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,more,Bool.false_eq_true,ite_false])).trans run,(fun e h => List.mem_cons_of_mem _ (far e h)),fun rows' slots' h => ?_⟩
      obtain ⟨ws,all,rest⟩ := good rows' slots' h
      exact ⟨w :: ws,by rw [all]; rfl,fun h => by rw [rest h,isMore.1 h]; simp⟩

omit [Calls σ] in
theorem few {S : bald_layout_script_types.Frag → List Std.U8 → Prop} {new : bald_layout_script_types.Frag → List (Std.U64 × Std.U64)}
    {wrong : bald_layout_script_types.Frag → Prop} : ∀ {rs : List Run} {ys : List (core.result.Result (WrittenRun (σ := σ)) anyhow.Error × Run)}, List.Forall₂ (Did S new wrong) rs ys →
      (∀ f ∈ rs.flatMap (·.frags.val), (new f).length ≤ 1) → ((ys.map (·.1)).map count).sum ≤ (rs.flatMap (·.frags.val)).length
  | _, _, .nil, _ => by simp
  | r :: rs, y :: ys, .cons did rest, short => by
    have one (l : List bald_layout_script_types.Frag) (h : ∀ f ∈ l, (new f).length ≤ 1) : (l.flatMap new).length ≤ l.length := by
      induction l with
      | nil => simp
      | cons f l ih =>
        have := h f (by simp)
        have := ih fun g m => h g (by simp [m])
        simp only [List.flatMap_cons,List.length_append,List.length_cons]; omega
    have := few rest fun f m => short f (by rw [List.flatMap_cons]; exact List.mem_append_right _ m)
    have head : count y.1 ≤ r.frags.val.length := by
      cases e : y.1 with
      | Err _ => exact Nat.zero_le _
      | Ok w =>
        rw [count,(did.2.2 w e).1]
        exact one _ fun f m => short f (by rw [List.flatMap_cons]; exact List.mem_append_left _ m)
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]; omega

omit [Calls σ] in
theorem gather {S : bald_layout_script_types.Frag → List Std.U8 → Prop} {new : bald_layout_script_types.Frag → List (Std.U64 × Std.U64)}
    {wrong : bald_layout_script_types.Frag → Prop} : ∀ {rs : List Run} {ys : List (core.result.Result (WrittenRun (σ := σ)) anyhow.Error × Run)}, List.Forall₂ (Did S new wrong) rs ys →
      Same rs (ys.map (·.2)) ∧ ∀ ws : List (WrittenRun (σ := σ)), ys.map (·.1) = ws.map .Ok →
        ws.flatMap (·.fdes.val) = (rs.flatMap (·.frags.val)).flatMap new ∧ ∀ r ∈ rs, ∃ (k : Nat) (r' : Run), rs[k]? = some r ∧ (ys.map (·.2))[k]? = some r' ∧
          (∀ f ∈ r.frags.val, S f ((r'.bytes.val.drop (f.out_off.val-r.start.val)).take f.len.val)) ∧
          ∀ k < r.bytes.val.length, Free r.frags.val (r.start.val+k) → Kept r.bytes.val r'.bytes.val k
  | _, _, .nil => ⟨rfl,fun ws h => by obtain rfl : ws = [] := by simpa using h.symm
                                      simp⟩
  | r :: rs, y :: ys, .cons did rest => by
    obtain ⟨same,good⟩ := gather rest
    refine ⟨by unfold Same at same ⊢; simp only [List.map_cons,same,did.1],fun ws h => ?_⟩
    cases ws with
    | nil => cases h
    | cons w ws =>
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨rows,each_⟩ := good ws h.2
      obtain ⟨own,bytes⟩ := did.2.2 w h.1
      refine ⟨by simp only [List.flatMap_cons,List.flatMap_append,rows,own],fun q m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨0,y.2,rfl,rfl,bytes⟩
      · obtain ⟨k,r',a,b,c⟩ := each_ q m
        exact ⟨k+1,r',a,b,c⟩

/-- **All records of the link are in place, whatever the threads do**, and the table has their rows in order. -/
theorem records_exact (linked : FrameRender.Linked σ) (shared : Shared σ) (par : bald_par.Par) {c : FragContext (σ := σ)} (alone : c.recording = false)
    (arch : c.layout.arch = .X86_64) (whole : Whole c.layout.eh) {frags : alloc.vec.Vec bald_layout_script_types.Frag} (all : c.layout.eh.frags = frags)
    {S : bald_layout_script_types.Frag → List Std.U8 → Prop} {new : bald_layout_script_types.Frag → List (Std.U64 × Std.U64)}
    {wrong : bald_layout_script_types.Frag → Prop} (shows_ : ∀ (part : Slice bald_layout_script_types.Frag) (i : Nat) f, part.val[i]? = some f → f ∈ frags.val →
      Shows c part (collects c) i f.len.val (S f) (new f) (wrong f))
    (header preserve : Bool) (out : Slice Std.U8) (size : c.layout.eh.size.val = out.val.length)
    (fits : FrameRuns.Fits out.val.length 0 (spans frags.deref)) :
    ∃ r out', write_records par c header preserve out = ok (r,out') ∧ out'.val.length = out.val.length ∧
      (∀ e, r = .Err e → ∃ f ∈ frags.val, wrong f) ∧ ∀ rows slots, r = .Ok (rows,slots) →
      (header = true → rows.val = frags.val.flatMap new) ∧ (∀ f ∈ frags.val, S f ((out'.val.drop f.out_off.val).take f.len.val)) ∧
      ∀ k < out.val.length, Free frags.val k → Kept out.val out'.val k := by
  have big : bald_elf_types.Arch.big_endian c.layout.arch = ok false := by rw [arch]; simp [bald_elf_types.Arch.big_endian]
  have plain : Plain c.layout.eh frags.deref.val := fun f _ => lengths whole f
  obtain ⟨n,threads⟩ := shared.threads
  have order : bald_output_eh_record.bald_eh_frame_runs.in_order (Written.Insts.Bald_eh_frame_runsRecords true) ({ eh := c.layout.eh, frags := frags.deref } : Written true) c.layout.eh.size = ok true := by
    rw [same_order,FrameRuns.in_order_exact (lists plain),size,decide_eq_true fits]
  obtain ⟨p,hp⟩ : ∃ p, (if preserve = true then ok true else do let i ← rayon_core.current_num_threads (σ := σ); ok (decide (i > 1#usize))) = ok p := by
    split
    · exact ⟨_,rfl⟩
    · rw [threads]; exact ⟨_,Aeneas.Std.bind_ok _ _⟩
  obtain ⟨d,hd⟩ : ∃ d, (if p = true then bald_output_eh_record.bald_eh_frame_runs.in_order (Written.Insts.Bald_eh_frame_runsRecords true)
      ({ eh := c.layout.eh, frags := frags.deref } : Written true) c.layout.eh.size else ok false) = ok d := by
    split
    · exact ⟨_,order⟩
    · exact ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k, (if preserve = true then ok d else ok false) = ok k := by split <;> exact ⟨_,rfl⟩
  obtain ⟨o,ho,lo,keepsO⟩ : ∃ o, (if preserve = true then if d = true then ok out else core.slice.Slice.fill core.clone.CloneU8 out 0#u8 else ok out) = ok o ∧
      o.val.length = out.val.length ∧ ∀ k < out.val.length, Kept out.val o.val k := by
    split
    · split
      · exact ⟨_,rfl,rfl,fun _ _ => .inl rfl⟩
      · obtain ⟨z,fill,len,is⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 out 0#u8 (by simp))
        exact ⟨z,fill,len,fun k lt => .inr (by rw [is]; simp [lt])⟩
    · exact ⟨_,rfl,rfl,fun _ _ => .inl rfl⟩
  obtain ⟨⟨runs,back⟩,cut_,rooms,cover,join⟩ := cut_exact plain d preserve o (by rw [lo]; exact fits)
  simp only at rooms cover join
  have isFrags : frags.deref.val = frags.val := alloc.vec.Vec.from_val _ _
  rw [isFrags] at cover
  have mine : ∀ r ∈ runs.val, ∀ f ∈ r.frags.val, f ∈ frags.val := fun r m f h => by rw [← cover]; exact List.mem_flatMap.mpr ⟨r,m,h⟩
  obtain ⟨results,back',ys,gone,each_,isResults,isBack⟩ := ParLaws.collect_lent
    (fn := write_records.closure.Insts.CoreOpsFunctionFnTupleRunResultWrittenRunError) par runs (false,k,c) (Did S new wrong) fun r m =>
      thread linked shared alone whole (rooms r m) (by rw [lo]; exact out.property)
        (fun i f h => shows_ r.frags i f h (mine r m f (List.mem_of_getElem? h))) k
  obtain ⟨same,good⟩ := gather each_
  have short : ∀ f ∈ frags.val, (new f).length ≤ 1 := fun f m => by
    obtain ⟨i,h⟩ := List.getElem?_of_mem m
    exact (shows_ frags.deref i f (by rw [isFrags]; exact h) m).short
  have bound := few each_ (by rw [cover]; exact short)
  rw [cover] at bound
  have none_yet (n : Std.Usize) : (alloc.vec.Vec.with_capacity (Std.U64 × Std.U64) n).val = [] := by simp [alloc.vec.Vec.with_capacity]
  obtain ⟨r,loop_,far,rows_⟩ := rows_exact header _ results (alloc.vec.Vec.with_capacity (Std.U64 × Std.U64) (if header = true then c.layout.eh.fde_count else 0#usize)) (alloc.vec.Vec.new _)
    isResults (by have := frags.property; rw [none_yet,List.length_nil,Nat.zero_add]; omega)
  have choice : (if header = true then ok c.layout.eh.fde_count else ok 0#usize) = ok (if header = true then c.layout.eh.fde_count else 0#usize) := by split <;> rfl
  obtain ⟨size_,joined,quiet⟩ := join back' (by rw [isBack]; exact same)
  refine ⟨r,back back',?_,size_.trans lo,fun e no => ?_,fun rows slots yes => ?_⟩
  · unfold write_records
    simp only [all,linked.arc,bind_ok,hp,hd,hk,ho,big,cut_,uncurry_apply_pair,bald_par.Par.into_iter.lent,rayon.iter.ParallelIterator.map.lent,gone,choice,alone,
      Bool.false_eq_true,ite_false]
    refine (Aeneas.Std.bind_ok results _).trans ?_
    rw [loop_]
    exact Aeneas.Std.bind_ok _ _
  · obtain ⟨y,my,is⟩ := List.mem_map.mp (far e no)
    obtain ⟨j,hj⟩ := List.getElem?_of_mem my
    obtain ⟨hj,is'⟩ := List.getElem?_eq_some_iff.mp hj
    have did := (List.forall₂_iff_get.mp each_).2 j (by rw [each_.length_eq]; exact hj) hj
    simp only [List.get_eq_getElem,is'] at did
    obtain ⟨f,m,w⟩ := did.2.1 e is
    exact ⟨f,mine _ (List.getElem_mem _) f m,w⟩
  · obtain ⟨ws,oks,table⟩ := rows_ rows slots yes
    obtain ⟨own,places⟩ := good ws oks
    refine ⟨fun h => by rw [table h,own,cover,none_yet,List.nil_append],fun f m => ?_,fun k lt free => ?_⟩
    rotate_left
    · have first := keepsO k lt
      suffices Kept o.val (back back').val k by
        unfold Kept at first this ⊢
        rcases this with h | h
        · rw [h]; exact first
        · exact .inr h
      by_cases inside : Between runs.val k
      · exact quiet k (by omega) inside
      · unfold Between at inside
        push Not at inside
        obtain ⟨q,mq,low,high⟩ := inside
        obtain ⟨j,r',a,b,_,others⟩ := places q mq
        have here := congrArg (·[k-q.start.val]?) (joined j q r' a (by rw [isBack]; exact b))
        simp only [List.getElem?_take_of_lt (show k-q.start.val < q.bytes.val.length by omega),List.getElem?_drop,show q.start.val+(k-q.start.val) = k by omega] at here
        have old := congrArg (·[k-q.start.val]?) (rooms q mq).own
        simp only [List.getElem?_take_of_lt (show k-q.start.val < q.bytes.val.length by omega),List.getElem?_drop,show q.start.val+(k-q.start.val) = k by omega] at old
        have := others (k-q.start.val) (by omega) (by rw [show q.start.val+(k-q.start.val) = k by omega]; exact fun f m => free f (mine q mq f m))
        unfold Kept at this ⊢
        rwa [here,← old]
    rw [← cover,List.mem_flatMap] at m
    obtain ⟨q,mq,mf⟩ := m
    obtain ⟨j,r',a,b,bytes,_⟩ := places q mq
    have here := joined j q r' a (by rw [isBack]; exact b)
    have inside := (rooms q mq).inside f mf
    have := bytes f mf
    rw [← here,List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega),show q.start.val+(f.out_off.val-q.start.val) = f.out_off.val by omega] at this
    exact this

#print axioms thread
#print axioms records_exact
end FrameThreads
