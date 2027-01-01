import PreparedScan
import ParLaws

/-! What `file_pre` makes of one file, if the cache has nothing about it: the tables of a scan of all its sections. A large file is scanned in chunks by several
threads, which are put together in order. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_section_scan bald_gc_pre bald_par
open ScanSection FileScan WriterTables SinkSimulation
open ScanFrames (split)
open PartialLoop (Gives)
namespace PreparedFile
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
variable {σ : Type} [Foreign σ]

/-- The words of the two bit tables. -/
def sizes (w : Writers) : Nat × Nat := (w.referenced.words.val.length,w.collectable.words.val.length)

/-- A sink that only listens. -/
private def quiet : Sink Unit := ⟨fun _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok ()⟩

private theorem listens {A : Type} {m : Result (Writers × A)} {w : Writers} {n} (now : sizes w = n) (kept_ : ∀ r, m = ok r → sizes r.1 = sizes w) :
    Sim (drop m) (ok ()) fun w _ => sizes w = n := by
  intro z ran
  obtain ⟨a,ran⟩ := dropped ran
  exact ⟨(),rfl,(kept_ _ ran).trans now⟩

private theorem size_sinks (n : Nat × Nat) : Sinks writers quiet fun w _ => sizes w = n where
  begin_ w _ now := listens now fun r ran => by
    unfold Writers.Insts.Bald_gc_section_scanSink.begin at ran
    obtain ⟨_,_,ran⟩ := split ran
    obtain ⟨_,_,ran⟩ := split ran
    rw [← ok_injective ran]; rfl
  edge w _ e now := listens now fun r ran => by
    unfold Writers.Insts.Bald_gc_section_scanSink.edge at ran
    obtain ⟨_,_,ran⟩ := split ran
    rw [← ok_injective ran]; rfl
  referenced w _ m _ now := listens now fun r ran => by
    unfold Writers.Insts.Bald_gc_section_scanSink.referenced at ran
    obtain ⟨_,wrote,ran⟩ := split ran
    rw [← ok_injective ran]
    exact Prod.ext (mark_size _ _ _ wrote) rfl
  collectable w _ m _ now := listens now fun r ran => by
    unfold Writers.Insts.Bald_gc_section_scanSink.collectable at ran
    obtain ⟨_,wrote,ran⟩ := split ran
    rw [← ok_injective ran]
    exact Prod.ext rfl (mark_size _ _ _ wrote)
  pin w _ m now := listens now fun r ran => by
    unfold Writers.Insts.Bald_gc_section_scanSink.pin at ran
    obtain ⟨_,_,ran⟩ := split ran
    rw [← ok_injective ran]; rfl
  fde w _ m now := listens now fun r ran => by
    unfold Writers.Insts.Bald_gc_section_scanSink.fde at ran
    obtain ⟨_,_,ran⟩ := split ran
    rw [← ok_injective ran]; rfl
  fdes w _ m now := listens now fun r ran => by
    unfold Writers.Insts.Bald_gc_section_scanSink.fdes at ran
    obtain ⟨_,_,ran⟩ := split ran
    rw [← ok_injective ran]; rfl
  personality w _ m now := listens now fun r ran => by
    unfold Writers.Insts.Bald_gc_section_scanSink.personality at ran
    obtain ⟨_,_,ran⟩ := split ran
    rw [← ok_injective ran]; rfl

private theorem scan_sizes [Calls σ] {obj : bald_input_types.ObjectFile} {r : core.ops.range.Range Std.Usize} (few : r.end.val ≤ 2^32) {w w' : Writers} {a}
    (run : scan_sections writers obj r w = ok (a,w')) : sizes w' = sizes w := by
  obtain ⟨_,_,_,same⟩ := sections_sim (size_sinks (sizes w)) obj r few (t := ()) rfl _ run
  exact same

/-! ### The end of the tables -/

variable [Calls σ]

private theorem not_exact {b c : Bool} (h : anyhow.__private.not Bool.Insts.Anyhow__privateNotBool b = ok c) : c = !b := by
  cases b <;> exact (ok_injective h).symm

/-- The directory of sections gets its last offset, the number of edges. -/
private theorem finish_exact {o : directory.OffsetWriter} {e : directory.EdgeWriter} {c : directory.Complete} {b} (run : directory.OffsetWriter.finish o e = ok (.Ok c,b)) :
    e.initialized.val < 2^32 ∧ o.next.val + 1 = o.offsets.val.length ∧ c.edges.val = e.edges.val.take e.initialized.val ∧
      ∃ last : Std.U32, last.val = e.initialized.val ∧ c.offsets.val = o.offsets.val.set o.next.val last := by
  unfold directory.OffsetWriter.finish at run
  obtain ⟨r,ends,run⟩ := split run
  cases r with
  | Err x =>
    obtain ⟨cf,go,run⟩ := split run
    cases ok_injective go
    obtain ⟨r1,again,run⟩ := split run
    cases ok_injective run
    exact absurd again (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  | Ok last =>
    have low : e.initialized.val < 2^32 ∧ last.val = e.initialized.val := by
      unfold directory.edge_end at ends
      obtain ⟨q,cut,ends⟩ := split ends
      obtain ⟨q',cut',fits,over⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec e.initialized)
      rw [cut] at cut'
      obtain rfl := ok_injective cut'
      by_cases le : e.initialized.val ≤ Std.U32.max
      · obtain ⟨x,rfl,is⟩ := fits le
        cases ok_injective ends
        exact ⟨is ▸ last.hBounds,is⟩
      · rw [over (by omega)] at ends
        cases ok_injective ends
    obtain ⟨cf,go,run⟩ := split run
    cases ok_injective go
    obtain ⟨i,next_,run⟩ := split run
    obtain ⟨stop,asked,run⟩ := split run
    have asked := not_exact asked
    subst asked
    split at run
    · obtain ⟨_,_,run⟩ := split run
      obtain ⟨_,_,run⟩ := split run
      cases ok_injective run
    · rename_i whole
      have whole : i.val = o.offsets.val.length := by simpa using whole
      obtain ⟨s,wrote,run⟩ := split run
      obtain ⟨⟨s1,back⟩,cut,run⟩ := split run
      cases ok_injective run
      obtain ⟨inside,is⟩ := updated wrote
      refine ⟨low.1,?_,?_,last,low.2,is⟩
      · have up := next_up (Nat.lt_of_lt_of_le inside o.offsets.property) (by first | exact .inl next_ | exact .inr (ok_injective next_))
        rw [← up,whole]
      · change core.slice.index.SliceIndexRangeToUsizeSlice.index_mut _ _ = _ at cut
        unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut at cut
        split at cut
        · cases ok_injective cut
          simp [List.slice]
        · simp at cut

private theorem renumbered {c c' : directory.Complete} {words : Slice Std.U64} {rank rank' : Slice Std.U32} {g : bald_gc_edges.GcFileEdges}
    (run : directory.Complete.renumber c words rank = ok (g,c',rank')) : rank_and_renumber_inner words rank c.edges = ok (rank',g.edges) ∧ g.offsets = c.offsets := by
  unfold directory.Complete.renumber at run
  obtain ⟨⟨rank1,s⟩,ranked,run⟩ := split run
  obtain ⟨i,_,run⟩ := split run
  obtain ⟨g',built,run⟩ := split run
  cases ok_injective run
  have inner : rank_and_renumber_inner words rank c.edges = ok (rank',s) := by
    unfold rank_and_renumber at ranked
    obtain ⟨b,_,ranked⟩ := split ranked
    split at ranked
    · exact ranked
    · exact ranked
  unfold bald_gc_edges.GcFileEdges.built at built
  -- Debug builds check the directory before attaching the empty source bitmap.
  first
  | iterate 10
      replace built := split built
      obtain ⟨_,_,built⟩ := built
  | skip
  simp only [lift,bind_ok] at built
  rw [← ok_injective built]
  exact ⟨inner,rfl⟩

private theorem limit_exact {limit : Std.Usize} (h : bald_gc_edges.EDGE_INDEX_LIMIT = ok limit) : limit.val = 2^31 := by
  unfold bald_gc_edges.EDGE_INDEX_LIMIT at h
  have wide : 32 ≤ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits,e]
  have h : limit = ⟨(1#usize : Std.Usize).bv <<< 31⟩ := by
    first
    | rw [Straight.shl _ _ ⟨by decide,Nat.lt_of_lt_of_le (by decide) wide⟩] at h
      exact (ok_injective h).symm
  rw [h]
  show ((1#usize : Std.Usize).bv <<< 31).toNat = _
  rw [BitVec.toNat_shiftLeft]
  show (1#usize : Std.Usize).val <<< 31 % _ = _
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) wide))]
  decide

/-- The cache has nothing about this file. -/
def Uncached (cache : bald_input_cache_state.CacheRecorder (σ := σ)) (obj : bald_input_types.ObjectFile (σ := σ)) : Prop :=
  ∀ session found, bald_input_cache_state.CacheRecorder.read cache = ok session → bald_input_cache_store.gcpre session obj.name = ok found → found = none

private theorem missed {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {obj : bald_input_types.ObjectFile} (cold : Uncached cache obj) {lld arena r}
    (run : file_pre.closure.Insts.CoreOpsFunctionFnPairMut8LinkArenaShared10ObjectFileOptionFilePre.call (cache,lld) (arena,obj) = ok r) : r.1 = none := by
  unfold file_pre.closure.Insts.CoreOpsFunctionFnPairMut8LinkArenaShared10ObjectFileOptionFilePre.call at run
  obtain ⟨session,read,run⟩ := split run
  obtain ⟨found,asked,run⟩ := split run
  obtain rfl := cold _ _ read asked
  obtain ⟨cf,go,run⟩ := split run
  cases ok_injective go
  obtain ⟨o,back,run⟩ := split run
  cases ok_injective back
  rw [← ok_injective run]

/-- What the calls after the scan make of its tables. -/
structure Closed (w : Writers) (f : FilePre) : Prop where
  small : w.edges.initialized.val < 2^32
  whole : w.offsets.next.val + 1 = w.offsets.offsets.val.length
  offsets : f.edges.offsets.val.map (·.val) = (w.offsets.offsets.val.take w.offsets.next.val).map (·.val) ++ [w.edges.initialized.val]
  renumber : ∃ (edges : Slice bald_gc_edges.GcEdge) (rank rank' : Slice Std.U32), edges.val = w.edges.edges.val.take w.edges.initialized.val ∧
    rank.val.length = w.referenced.words.val.length + 1 ∧ rank_and_renumber_inner w.referenced.words rank edges = ok (rank',f.edges.edges) ∧ f.rank = rank'
  referenced : f.referenced = w.referenced.words
  pinned : f.pinned.val = w.pinned.val
  fdes : f.fdes.val = w.fdes.val

private theorem closed_of {w : Writers} {c c' : directory.Complete} {b} {rank rank' : Slice Std.U32} {g : bald_gc_edges.GcFileEdges} {f : FilePre}
    (ends : directory.OffsetWriter.finish w.offsets w.edges = ok (.Ok c,b)) (size : rank.val.length = w.referenced.words.val.length + 1)
    (ranks : directory.Complete.renumber c w.referenced.words rank = ok (g,c',rank')) (edges : f.edges = g) (ranked : f.rank = rank')
    (referenced : f.referenced = w.referenced.words) (pinned : f.pinned.val = w.pinned.val) (fdes : f.fdes.val = w.fdes.val) : Closed w f := by
  obtain ⟨small,whole,are,last,count,offsets⟩ := finish_exact ends
  obtain ⟨run,same⟩ := renumbered ranks
  subst edges
  refine ⟨small,whole,?_,⟨_,rank,rank',are,size,run,ranked⟩,referenced,pinned,fdes⟩
  rw [same,offsets,← count,List.set_eq_take_append_cons_drop,ite_eq_left (by omega),List.drop_of_length_le (by omega)]
  simp

private theorem Closed.ranked {w : Writers} {f : FilePre} (closed : Closed w f) (room : 64 * w.referenced.words.val.length < 2^32) :
    DenseRank.Ranked f.referenced.val f.rank.val := by
  obtain ⟨edges,rank,rank',_,size,run,is⟩ := closed.renumber
  rw [closed.referenced,is]
  exact DenseRank.rank_exact size room run

private theorem made_of {obj : bald_input_types.ObjectFile (σ := σ)} (sound : ScanRows.Sound obj)
    (under : ∀ si : Std.Usize, si.val < obj.sections.val.length → Under (σ := σ) obj si) {w0 w : Writers} (fresh : Fresh w0)
    (scan : scan_sections writers obj ⟨0#usize,Slice.len obj.sections⟩ w0 = ok (.Ok (),w) ∨ ReplayTables.Replayed (σ := σ) obj 0#usize w0 (Slice.len obj.sections) w)
    (few : obj.sections.val.length < 2^31) {n m : Nat} (size : sizes w = (n,m)) (words : n < 2^25 + 1 ∧ m < 2^25 + 1) {f : FilePre} (closed : Closed w f) :
    PreparedScan.Made obj w f.edges := by
  obtain ⟨edges,rank,rank',are,count,ran,-⟩ := closed.renumber
  have first := congrArg Prod.fst size
  have second := congrArg Prod.snd size
  dsimp only [sizes] at first second
  exact ⟨sound,⟨0#usize,Slice.len obj.sections,w0,rfl,by simp,fresh,scan⟩,by omega,under,closed.small,closed.whole,closed.offsets,
    ⟨edges,rank,rank',are,count,ran⟩,by omega,by omega⟩

/-! ### The chunks of a large file -/

private def round {I T E : Type} (it : core.iter.traits.iterator.Iterator I (core.result.Result T E)) (x : I × List T) :
    Result (ControlFlow (I × List T) (List T × Option E)) := do
  let (r,i) ← it.next x.1
  match r with
  | none => ok (.done (x.2,none))
  | some (.Ok y) => ok (.cont (i,x.2 ++ [y]))
  | some (.Err e) => ok (.done (x.2,some e))

private theorem rounds {I T E : Type} {it : core.iter.traits.iterator.Iterator I (core.result.Result T E)} {i : I} {xs : List (core.result.Result T E)}
    (y : it.Yields i xs) : ∀ {acc out : List T}, loop (round it) (i,acc) = ok (out,none) → ∃ vals : List T, xs = vals.map .Ok ∧ out = acc ++ vals := by
  induction y with
  | nil stop =>
    intro acc out run
    rw [LoopRounds.last (y := (acc,none)) (by simp [round,stop])] at run
    cases ok_injective run
    exact ⟨[],rfl,by simp⟩
  | @cons _ _ x _ step _ ih =>
    intro acc out run
    cases x with
    | Ok x =>
      rw [LoopRounds.more (y := (_,acc ++ [x])) (by simp [round,step]; rfl)] at run
      obtain ⟨vals,rfl,rfl⟩ := ih run
      exact ⟨x :: vals,rfl,by simp⟩
    | Err e =>
      rw [LoopRounds.last (y := (acc,some e)) (by simp [round,step])] at run
      cases ok_injective run

/-- If no result is an error, `collect` gives all values in order. -/
theorem collected {T : Type} {v : alloc.vec.Vec (core.result.Result T anyhow.Error)} {out : alloc.vec.Vec T}
    (run : core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorVecIntoIter _)
      (core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult anyhow.Error (core.iter.traits.collect.FromIteratorVec T)) v = ok (.Ok out)) :
    v.val = out.val.map .Ok := by
  change core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter _ _ v = _ at run
  unfold core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter at run
  obtain ⟨i,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨⟨xs,stopped⟩,looped,run⟩ := split run
  cases stopped with
  | some e => cases ok_injective run
  | none =>
  obtain ⟨w,listed,run⟩ := split run
  cases ok_injective run
  obtain ⟨vals,is,rfl⟩ := rounds (.ofVec v) (acc := []) looped
  have all : ∀ xs : List T, core.iter.traits.iterator.Iterator.Yields { next := fun xs => ok (xs.head?,xs.tail) } xs xs := fun xs => by
    induction xs with
    | nil => exact .nil rfl
    | cons x xs ih => exact .cons rfl ih
  have small : xs.length ≤ Std.Usize.max := by
    have := v.property
    rw [show v.val = xs.map .Ok from is,List.length_map] at this
    exact this
  obtain ⟨v',again,same⟩ := (all xs).collect small
  have := ok_injective (again.symm.trans listed)
  rw [← this,same,is]

private theorem _root_.ReplayTables.Replayed.snoc {obj : bald_input_types.ObjectFile (σ := σ)} {start mid next : Std.Usize} {w w1 w' : Writers} {c b}
    (h : ReplayTables.Replayed (σ := σ) obj start w mid w1) (less : mid.val < next.val) (scan : scan_chunk obj ⟨mid,next⟩ = ok (.Ok c))
    (run : replay c w1 = ok (w',b)) : ReplayTables.Replayed (σ := σ) obj start w next w' := by
  induction h with
  | done => exact .step less scan run .done
  | step l s r _ ih => exact .step l s r (ih less scan run)

/-- The loop that puts the chunks together. Chunk `k` has the sections from `k*per` on. -/
private theorem joined {obj : bald_input_types.ObjectFile (σ := σ)} {per total : Nat} (pos : 0 < per) {chunks : Slice Chunk}
    (all : ∀ (k : Nat) c, chunks.val[k]? = some c → k*per < total ∧ ∃ a b : Std.Usize, a.val = k*per ∧ b.val = min ((k+1)*per) total ∧ scan_chunk obj ⟨a,b⟩ = ok (.Ok c))
    (whole : total ≤ chunks.val.length*per) {start : Std.Usize} (zero : start.val = 0) {w : Writers} {back} {out}
    (run : file_pre.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut20LinkArenaResultFilePreError.call_once_loop ⟨chunks,0⟩ back w.offsets.offsets w.offsets.next
      w.edges.edges w.edges.initialized w.referenced.words w.referenced.bit_count w.collectable.words w.collectable.bit_count w.pinned w.fdes w.personalities = ok out) :
    ∃ (stop : Std.Usize) (w' : Writers), stop.val = total ∧ ReplayTables.Replayed (σ := σ) obj start w stop w' ∧
      out = (w'.offsets.offsets,w'.offsets.next,w'.edges.edges,w'.edges.initialized,w'.referenced.words,w'.collectable.words,w'.pinned,w'.fdes,w'.personalities) := by
  unfold file_pre.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut20LinkArenaResultFilePreError.call_once_loop at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = chunks ∧ x.1.i ≤ chunks.val.length ∧ ∃ (at_ : Std.Usize) (w' : Writers), at_.val = min (x.1.i*per) total ∧
      ReplayTables.Replayed (σ := σ) obj start w at_ w' ∧ x.2.2 = (w'.offsets.offsets,w'.offsets.next,w'.edges.edges,w'.edges.initialized,w'.referenced.words,
        w'.referenced.bit_count,w'.collectable.words,w'.collectable.bit_count,w'.pinned,w'.fdes,w'.personalities))
    (post := fun r => ∃ (stop : Std.Usize) (w' : Writers), stop.val = total ∧ ReplayTables.Replayed (σ := σ) obj start w stop w' ∧
      r = (w'.offsets.offsets,w'.offsets.next,w'.edges.edges,w'.edges.initialized,w'.referenced.words,w'.collectable.words,w'.pinned,w'.fdes,w'.personalities)) ?_
    ⟨rfl,Nat.zero_le _,start,w,by simp [zero],.done,rfl⟩ run
  rintro ⟨it,back,s⟩ r ⟨rfl,le,at_,w1,here,sofar,is⟩ one
  dsimp only at le here is one
  subst is
  dsimp only at one
  unfold file_pre.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut20LinkArenaResultFilePreError.call_once_loop.body at one
  obtain ⟨⟨o,it'⟩,step,one⟩ := split one
  have step := PartialLoop.next_element _ step
  cases o with
  | none =>
    cases ok_injective one
    have past := (step.2.1 rfl).1
    have : it.i = it.slice.val.length := by omega
    exact ⟨at_,w1,by rw [here,this]; exact Nat.min_eq_right whole,sofar,rfl⟩
  | some c =>
    obtain ⟨⟨w2,b⟩,ran,one⟩ := split one
    cases ok_injective one
    obtain ⟨this,same,up⟩ : it.slice.val[it.i]? = some c ∧ it'.slice = it.slice ∧ it'.i = it.i + 1 := ⟨(step.2.2 c rfl).1,step.1,(step.2.2 c rfl).2⟩
    obtain ⟨low,a,b',a_,b_,scan⟩ := all _ _ this
    have inside := (List.getElem?_eq_some_iff.mp this).choose
    obtain rfl : a = at_ := UScalar.eq_of_val_eq (by rw [a_,here,Nat.min_eq_left (Nat.le_of_lt low)])
    have less : a.val < b'.val := by
      rw [a_,b_]
      have : it.i*per < (it.i+1)*per := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos
      omega
    exact ⟨same,by rw [up]; exact inside,b',w2,by rw [up,b_],sofar.snoc less scan ran,rfl⟩

private theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys →
    ys.length = xs.length ∧ ∀ (i : Nat) (y : β), ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = ok y
  | [], ys, run => by
    obtain rfl : [] = ys := by simpa [each] using run
    simp
  | x :: xs, ys, run => by
    unfold each at run
    obtain ⟨y,one,run⟩ := split run
    obtain ⟨zs,more,run⟩ := split run
    obtain rfl : y :: zs = ys := by simpa using run
    obtain ⟨len,at_⟩ := each_at more
    refine ⟨by simp [len],fun i a ha => ?_⟩
    cases i with
    | zero => cases ha; exact ⟨x,rfl,one⟩
    | succ i => exact at_ i a (by simpa using ha)

/-- Job `k` scans the sections from `k*per` on, up to the next job's or the end. -/
private theorem job {obj : bald_input_types.ObjectFile (σ := σ)} {per total k : Std.Usize} {r} (room : (k.val+1)*per.val ≤ Std.Usize.max)
    (small : k.val < Std.Usize.max) (run : file_pre.closure_2.closure.Insts.CoreOpsFunctionFnTupleUsizeResultChunkError.call (obj,per,total) k = ok r) :
    ∃ a b : Std.Usize, a.val = k.val*per.val ∧ b.val = min ((k.val+1)*per.val) total.val ∧ scan_chunk obj ⟨a,b⟩ = ok r := by
  unfold file_pre.closure_2.closure.Insts.CoreOpsFunctionFnTupleUsizeResultChunkError.call at run
  obtain ⟨a,one,run⟩ := split run
  obtain ⟨n,two,run⟩ := split run
  obtain ⟨m,three,run⟩ := split run
  obtain ⟨b,four,run⟩ := split run
  have a_ : a.val = k.val*per.val := by
    obtain ⟨z,e1,e2,is⟩ := Straight.timesSize k per (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) room)
    first
    | rw [e1] at one; rw [← ok_injective one]; exact is
    | rw [← ok_injective one,e2]; exact is
  have n_ : n.val = k.val+1 := next_up small (by first | exact .inl two | exact .inr (ok_injective two))
  have m_ : m.val = (k.val+1)*per.val := by
    obtain ⟨z,e1,e2,is⟩ := Straight.timesSize n per (by rw [n_]; exact room)
    rw [n_] at is
    first
    | rw [e1] at three; rw [← ok_injective three]; exact is
    | rw [← ok_injective three,e2]; exact is
  refine ⟨a,b,a_,?_,run⟩
  rw [← ok_injective four,← m_]
  simp only [core.cmp.impls.OrdUsize.min]
  split <;> simp_all <;> omega

private theorem Replayed.sizes {obj : bald_input_types.ObjectFile (σ := σ)} {a b : Std.Usize} {w w' : Writers} (h : ReplayTables.Replayed (σ := σ) obj a w b w') :
    w.edges.initialized.val ≤ w.edges.edges.val.length → w.offsets.next.val ≤ w.offsets.offsets.val.length → PreparedFile.sizes w' = PreparedFile.sizes w := by
  induction h with
  | done => exact fun _ _ => rfl
  | step _ _ ran _ ih =>
    intro fits inside
    have := ReplayTables.replay_exact _ _ fits inside _ ran
    exact (ih this.fits this.inside).trans (Prod.ext this.size.1 this.size.2)

set_option hygiene false in
/-- The calls after the scan, which left the tables `w`. -/
local macro "closing" w:term "," scan:term : tactic => `(tactic| (
  replace inner := split inner
  obtain ⟨⟨r1,_⟩,ends,inner⟩ := inner
  cases r1 with
  | Err _ =>
    exfalso
    replace inner := split inner
    obtain ⟨⟨_,_⟩,go1,inner⟩ := inner
    cases ok_injective go1
    replace inner := split inner
    obtain ⟨_,again,inner⟩ := inner
    cases ok_injective inner
    exact absurd again (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  | Ok c =>
  replace inner := split inner
  obtain ⟨⟨_,_⟩,go1,inner⟩ := inner
  cases ok_injective go1
  replace inner := split inner
  obtain ⟨col,companions,inner⟩ := inner
  replace inner := split inner
  obtain ⟨n,up,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨rank,_⟩,zero,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨g,_,rank'⟩,ranks,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨flat_,_⟩,copy1,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨flatp,_⟩,copy2,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨flatq,_⟩,copy3,inner⟩ := inner
  replace inner := split inner
  obtain ⟨_,_,inner⟩ := inner
  have last := ok_injective inner
  have flat1 := ok_injective copy1
  have flat2 := ok_injective copy2
  simp only [Prod.mk.injEq,core.result.Result.Ok.injEq] at last flat1 flat2
  have is := last.1
  subst is
  have grown : rank.val.length = (Writers.referenced $w).words.val.length + 1 := by
    have zero := (Prod.mk.inj (ok_injective zero)).1
    rw [← zero,Slice.from_val,List.length_replicate]
    have room : (Slice.len (Writers.referenced $w).words).val < Std.Usize.max :=
      Nat.lt_of_lt_of_le (m := 2^25 + 1) (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg Prod.fst kept_)) words.1.1) (by scalar_tac)
    exact next_up room (by first | exact .inl up | exact .inr (ok_injective up))
  have closed := closed_of ends grown ranks (f := ⟨g,(Writers.referenced $w).words,rank',flat_,flatq,flatp,col⟩) rfl rfl rfl (by rw [← flat2.1]; simp [alloc.vec.Vec.deref])
    (by rw [← flat1.1]; simp [alloc.vec.Vec.deref])
  exact ⟨$w,made_of sound under fresh.1 $scan few.1 kept_ words.1 closed,rfl,closed.pinned,closed.fdes,companions,closed.ranked (by have := congrArg Prod.fst kept_; have := words.1.1; simp only [sizes] at *; omega),
    Nat.le_trans words.2 (Nat.le_of_eq (congrArg (64 * ·) (congrArg Prod.fst kept_).symm))⟩))

set_option hygiene false in
/-- One scan of all sections. -/
local macro "serially" : tactic => `(tactic| (
  replace inner := split inner
  obtain ⟨⟨r,w⟩,scan,inner⟩ := inner
  cases r with
  | Err _ =>
    exfalso
    replace inner := split inner
    obtain ⟨_,go,inner⟩ := inner
    cases ok_injective go
    replace inner := split inner
    obtain ⟨_,again,inner⟩ := inner
    cases ok_injective inner
    exact absurd again (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  | Ok u =>
  replace inner := split inner
  obtain ⟨_,go,inner⟩ := inner
  cases ok_injective go
  have kept_ := serial scan
  closing w,(.inl scan)))

/-- What `file_pre` hands on of a file, if `w` is what its scan left. -/
structure Prepared (obj : bald_input_types.ObjectFile (σ := σ)) (f : FilePre) (w : Writers) : Prop where
  made : PreparedScan.Made obj w f.edges
  referenced : f.referenced = w.referenced.words
  pinned : f.pinned.val = w.pinned.val
  fdes : f.fdes.val = w.fdes.val
  companions : group_companions obj w.collectable.words = ok f.collectable
  ranked : DenseRank.Ranked f.referenced.val f.rank.val
  /-- Each symbol of the file has a bit. -/
  room : obj.symbols.val.length ≤ 64 * f.referenced.val.length

theorem file_made {par : Par} {storage : bald_input_storage.LinkStorage (σ := σ)} {cache : bald_input_cache_state.CacheRecorder} {obj : bald_input_types.ObjectFile} {f : FilePre}
    (cold : Uncached cache obj) (sound : ScanRows.Sound obj) (under : ∀ si : Std.Usize, si.val < obj.sections.val.length → Under (σ := σ) obj si)
    (run : file_pre par storage cache obj = ok (.Ok f)) : ∃ w, Prepared obj f w := by
  unfold file_pre at run
  replace run := split run
  obtain ⟨lld,_,run⟩ := run
  replace run := split run
  obtain ⟨⟨r,arena⟩,inner,run⟩ := run
  obtain rfl := ok_injective run
  change file_pre.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut20LinkArenaResultFilePreError.call_once ((cache,lld),obj,(cache,lld),par) () = _ at inner
  unfold file_pre.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut20LinkArenaResultFilePreError.call_once at inner
  replace inner := split inner
  obtain ⟨⟨o,arena'⟩,asked,inner⟩ := inner
  obtain rfl : o = none := missed cold asked
  dsimp only at inner
  replace inner := split inner
  obtain ⟨limit,limit_,inner⟩ := inner
  replace inner := split inner
  obtain ⟨b,few,inner⟩ := inner
  replace inner := split inner
  obtain ⟨c,not_,inner⟩ := inner
  obtain rfl := not_exact not_
  cases b with
  | false =>
    exfalso
    replace inner := split inner
    obtain ⟨_,_,inner⟩ := inner
    replace inner := split inner
    obtain ⟨_,_,inner⟩ := inner
    replace inner := split inner
    obtain ⟨_,_,inner⟩ := inner
    replace inner := split inner
    obtain ⟨_,_,inner⟩ := inner
    replace inner := split inner
    obtain ⟨_,_,inner⟩ := inner
    cases ok_injective inner
  | true =>
  have few : obj.sections.val.length < 2^31 ∧ obj.symbols.val.length < 2^31 := by
    have limit_ := limit_exact limit_
    split at few
    · rename_i one
      have two := ok_injective few
      simp only [decide_eq_true_eq] at two
      exact ⟨by rw [← limit_]; exact one,by rw [← limit_]; exact two⟩
    · cases ok_injective few
  replace inner := split inner
  obtain ⟨n1,n1_,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨offsets,_⟩,zero1,inner⟩ := inner
  replace inner := split inner
  obtain ⟨n2,n2_,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨referenced,_⟩,zero2,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨edges,_⟩,zero3,inner⟩ := inner
  replace inner := split inner
  obtain ⟨n4,n4_,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨collectable,_⟩,zero4,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨ow,_⟩,start1,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨ew,_⟩,start2,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨pbm,_⟩,start3,inner⟩ := inner
  replace inner := split inner
  obtain ⟨⟨pbm1,_⟩,start4,inner⟩ := inner
  have fresh : Fresh ⟨ow,ew,pbm,pbm1,.new _,.new _,.new _⟩ ∧ pbm.words.val.length = n2.val ∧ pbm1.words.val.length = n4.val := by
    have zero2 := (Prod.mk.inj (ok_injective zero2)).1
    have zero4 := (Prod.mk.inj (ok_injective zero4)).1
    unfold directory.OffsetWriter.new at start1
    replace start1 := split start1
    obtain ⟨_,_,start1⟩ := start1
    replace start1 := split start1
    obtain ⟨_,_,start1⟩ := start1
    have start1 := (Prod.mk.inj (ok_injective start1)).1
    have start2 := (Prod.mk.inj (ok_injective start2)).1
    unfold PackedBitmapMut.new at start3 start4
    replace start3 := split start3
    obtain ⟨_,_,start3⟩ := start3
    replace start3 := split start3
    obtain ⟨_,_,start3⟩ := start3
    have start3 := (Prod.mk.inj (ok_injective start3)).1
    replace start4 := split start4
    obtain ⟨_,_,start4⟩ := start4
    replace start4 := split start4
    obtain ⟨_,_,start4⟩ := start4
    have start4 := (Prod.mk.inj (ok_injective start4)).1
    subst start1 start2 start3 start4 zero2 zero4
    refine ⟨⟨rfl,rfl,?_,?_,by simp,by simp⟩,by simp,by simp⟩
    · intro x mem
      rw [Slice.from_val] at mem
      exact List.eq_of_mem_replicate mem
    · intro x mem
      rw [Slice.from_val] at mem
      exact List.eq_of_mem_replicate mem
  have words : (n2.val < 2^25 + 1 ∧ n4.val < 2^25 + 1) ∧ obj.symbols.val.length ≤ 64 * n2.val := by
    obtain ⟨a,run1,is1⟩ := Straight.result (core.num.Usize.div_ceil.spec_bounds (Slice.len obj.symbols) 64#usize (by decide))
    obtain ⟨b,run2,is2⟩ := Straight.result (core.num.Usize.div_ceil.spec_bounds (Slice.len obj.sections) 64#usize (by decide))
    rw [n2_] at run1
    rw [n4_] at run2
    obtain rfl := ok_injective run1
    obtain rfl := ok_injective run2
    simp at is1 is2
    omega
  clear limit_ not_ asked start1 start2 start3 start4 zero1 zero2 zero3 zero4 n1_ n2_ n4_
  have wide : (0#usize : Std.Usize).val = 0 := rfl
  have serial : ∀ {w}, scan_sections Writers.Insts.Bald_gc_section_scanSink obj ⟨0#usize,Slice.len obj.sections⟩
      ⟨ow,ew,pbm,pbm1,.new _,.new _,.new _⟩ = ok (.Ok (),w) → sizes w = (n2.val,n4.val) := fun {w} run => by
    rw [scan_sizes (by simp; omega) run]
    exact Prod.ext fresh.2.1 fresh.2.2
  split at inner
  · rename_i large
    replace inner := split inner
    obtain ⟨_,_,inner⟩ := inner
    split at inner
    · replace inner := split inner
      obtain ⟨threads,_,inner⟩ := inner
      split at inner
      · replace inner := split inner
        obtain ⟨jobs,_,inner⟩ := inner
        replace inner := split inner
        obtain ⟨share,share_,inner⟩ := inner
        replace inner := split inner
        obtain ⟨per,per_,inner⟩ := inner
        replace inner := split inner
        obtain ⟨count,count_,inner⟩ := inner
        replace inner := split inner
        obtain ⟨numbers_,same1,inner⟩ := inner
        replace inner := split inner
        obtain ⟨mapped,same2,inner⟩ := inner
        replace inner := split inner
        obtain ⟨results,ran,inner⟩ := inner
        replace inner := split inner
        obtain ⟨_,same3,inner⟩ := inner
        cases ok_injective same3
        replace inner := split inner
        obtain ⟨r,all,inner⟩ := inner
        cases r with
        | Err _ =>
          exfalso
          replace inner := split inner
          obtain ⟨_,go,inner⟩ := inner
          cases ok_injective go
          replace inner := split inner
          obtain ⟨_,again,inner⟩ := inner
          cases ok_injective inner
          exact absurd again (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
        | Ok chunks =>
        replace inner := split inner
        obtain ⟨_,go,inner⟩ := inner
        cases ok_injective go
        replace inner := split inner
        obtain ⟨_,same4,inner⟩ := inner
        cases ok_injective same4
        replace inner := split inner
        obtain ⟨out,looped,inner⟩ := inner
        cases ok_injective same1
        cases ok_injective same2
        have each_ := ParLaws.collect_map (ParLaws.gives_numbers par _) _ _ ran
        have all := collected all
        obtain ⟨len,call⟩ := each_at each_
        have many : 4096 ≤ obj.sections.val.length := by simpa using large
        have per_ : per.val = max share.val 256 := by rw [← ok_injective per_]; simp only [core.cmp.impls.OrdUsize.max]; split <;> simp_all <;> omega
        have share_ : share.val ≤ obj.sections.val.length := by
          by_cases none_ : jobs.val = 0
          · change UScalar.div_ceil _ _ = _ at share_
            rw [UScalar.div_ceil_zero _ _ none_] at share_
            simp at share_
          · obtain ⟨z,run,_,is⟩ := Straight.result (core.num.Usize.div_ceil.spec_bounds (Slice.len obj.sections) jobs none_)
            obtain rfl := ok_injective (share_.symm.trans run)
            have is : share.val * jobs.val < obj.sections.val.length + jobs.val := by simpa using is
            by_contra more
            have : (obj.sections.val.length+1) * jobs.val ≤ share.val * jobs.val := Nat.mul_le_mul_right _ (by omega)
            have : obj.sections.val.length ≤ obj.sections.val.length * jobs.val := Nat.le_mul_of_pos_right _ (by omega)
            rw [Nat.add_mul,Nat.one_mul] at *
            omega
        obtain ⟨z,run,low,high⟩ := Straight.result (core.num.Usize.div_ceil.spec_bounds (Slice.len obj.sections) per (by omega))
        obtain rfl := ok_injective (count_.symm.trans run)
        have low : obj.sections.val.length ≤ count.val * per.val := by simpa using low
        have high : count.val * per.val < obj.sections.val.length + per.val := by simpa using high
        have places : ∀ (k : Nat) (i : Std.Usize), (rayon.range.IterUsize.items ⟨0#usize,count⟩)[k]? = some i → k < count.val ∧ i.val = k := by
          intro k i h
          have low := (List.getElem?_eq_some_iff.mp h).choose
          have is := (List.getElem?_eq_some_iff.mp h).choose_spec
          simp only [rayon.range.IterUsize.items,List.length_ofFn] at low
          simp only [rayon.range.IterUsize.items,List.getElem_ofFn] at is
          exact ⟨by simpa using low,by rw [← is]; simp⟩
        have total_ : results.val.length = count.val := by rw [len]; simp [rayon.range.IterUsize.items]
        have listed : chunks.val.length = count.val := by rw [← total_,all,List.length_map]
        obtain ⟨stop,w,stop_,replayed,out_⟩ := joined (obj := obj) (per := per.val) (total := obj.sections.val.length) (by omega) (chunks := chunks.deref) (fun k c h => by
          have h : chunks.val[k]? = some c := by simpa [alloc.vec.Vec.deref] using h
          obtain ⟨i,at_,ran⟩ := call k (.Ok c) (by rw [all,List.getElem?_map,h]; rfl)
          obtain ⟨inside,is⟩ := places k i at_
          have some_ : (k+1)*per.val ≤ count.val*per.val := Nat.mul_le_mul_right _ inside
          have top : (2:Nat)^32 - 1 ≤ Std.Usize.max := by scalar_tac
          obtain ⟨a,b,a_,b_,scan⟩ := job (by rw [is]; omega) (by rw [is]; have := chunks.property; have := (List.getElem?_eq_some_iff.mp h).choose; omega) ran
          rw [is] at a_ b_
          refine ⟨?_,a,b,a_,by simpa using b_,scan⟩
          rw [Nat.add_mul,Nat.one_mul] at some_
          omega) (by simpa [alloc.vec.Vec.deref,listed] using low) (start := 0#usize) rfl (w := ⟨ow,ew,pbm,pbm1,.new _,.new _,.new _⟩) looped
        subst out_
        obtain rfl : stop = Slice.len obj.sections := UScalar.eq_of_val_eq (by simpa using stop_)
        have kept_ : sizes w = (n2.val,n4.val) :=
          (Replayed.sizes replayed (by rw [fresh.1.edges]; exact Nat.zero_le _) (by rw [fresh.1.offsets]; exact Nat.zero_le _)).trans (Prod.ext fresh.2.1 fresh.2.2)
        closing w,(.inr replayed)
      · serially
    · serially
  · serially

#print axioms file_made

end PreparedFile
