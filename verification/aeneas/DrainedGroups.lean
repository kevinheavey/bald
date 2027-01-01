import ParLaws
import RecordTarget
import OwnedSections
import ConditionalEdges

/-! The groups of conditional edges that `gc_drain` builds, from the shipped driver: first those of the unwind records, then one for each file with
sections that describe others (SHF_LINK_ORDER). -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_unwind bald_par
open bald_input_types (InputSectionId ObjectFile)
open ScanFrames (split)
open ParLaws
namespace DrainedGroups
variable {σ : Type} [Foreign σ]

private theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys →
    ys.length = xs.length ∧ ∀ (i : Nat) (x : α) (y : β), xs[i]? = some x → ys[i]? = some y → f x = ok y
  | [], ys, run => by
    obtain rfl : [] = ys := by simpa [each] using run
    simp
  | x :: xs, ys, run => by
    unfold each at run
    obtain ⟨y,one,run⟩ := split run
    obtain ⟨zs,more,run⟩ := split run
    obtain rfl : y :: zs = ys := by simpa using run
    obtain ⟨len,at_⟩ := each_at more
    refine ⟨by simp [len],fun i a b ha hb => ?_⟩
    cases i with
    | zero => cases ha; cases hb; exact one
    | succ i => exact at_ i a b (by simpa using ha) (by simpa using hb)

private theorem numbers {α : Type} (xs : List α) (few : xs.length ≤ Std.Usize.max) : ∃ ys, numbered 0 xs = ok ys ∧ ys.length = xs.length ∧
    ∀ (i : Std.Usize) x, (i,x) ∈ ys ↔ xs[i.val]? = some x := by
  obtain ⟨ys,run,items,places⟩ := numbered_ok xs 0 (by omega)
  have len : ys.length = xs.length := by rw [← items]; simp
  have at_ (k : Nat) (h : k < ys.length) : ys[k].1.val = k ∧ xs[k]? = some ys[k].2 := by
    constructor
    · have := congrArg (·[k]?) places
      simp only [List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some] at this
      rw [List.getElem?_range' (by omega)] at this
      simpa using this
    · rw [← items]; simp [h]
  refine ⟨ys,run,len,fun i x => ⟨fun mem => ?_,fun here => ?_⟩⟩
  · obtain ⟨k,h,eq⟩ := List.getElem_of_mem mem
    obtain ⟨n,is⟩ := at_ k h
    rw [eq] at n is
    rw [show i.val = k from n]
    exact is
  · have h : i.val < ys.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp here).choose
    obtain ⟨n,is⟩ := at_ i.val h
    have : ys[i.val] = (i,x) := Prod.ext (UScalar.eq_of_val_eq n) (Option.some.inj (is.symm.trans here))
    exact this ▸ List.getElem_mem h

/-- **`append_link_order_edges` adds what `link_order_group` gives for each file**, and nothing else, also if it runs in parallel. -/
theorem appended {par : Par} {files : Slice ObjectFile} {out out' : alloc.vec.Vec ArmedFdeGroup} (run : append_link_order_edges par files out = ok out') :
    ∃ orders, out'.val = out.val ++ orders ∧
      ∀ G, G ∈ orders ↔ ∃ (fi : Std.Usize) (obj : ObjectFile), files.val[fi.val]? = some obj ∧ link_order_group fi obj = ok (some G) := by
  unfold append_link_order_edges at run
  split at run
  · rename_i one
    have one : files.val.length = 1 := by simpa [UScalar.eq_equiv] using one
    obtain ⟨obj,all⟩ := List.length_eq_one_iff.mp one
    obtain ⟨obj',here,run⟩ := split run
    obtain ⟨r,made,run⟩ := split run
    have : files.val[0]? = some obj' := ScanFrames.indexed here
    obtain rfl : obj = obj' := by simpa [all] using this
    have sole (fi : Std.Usize) (o : ObjectFile) : files.val[fi.val]? = some o ↔ fi = 0#usize ∧ obj = o := by
      rw [all]
      constructor
      · intro h
        have low := (List.getElem?_eq_some_iff.mp h).choose
        have zero : fi.val = 0 := by simpa using low
        rw [zero] at h
        exact ⟨UScalar.eq_of_val_eq (by simpa using zero),by simpa using h⟩
      · rintro ⟨rfl,rfl⟩; simp
    cases r with
    | none =>
      obtain rfl := ok_injective run
      refine ⟨[],by simp,fun G => ?_⟩
      simp [sole,made]
    | some g =>
      refine ⟨[g],?_,fun G => ?_⟩
      · exact PartialLoop.pushed _ run
      · simp only [List.mem_singleton,sole]
        refine ⟨fun eq => ⟨0#usize,obj,⟨rfl,rfl⟩,eq ▸ made⟩,fun ⟨_,_,⟨h,h'⟩,ran⟩ => ?_⟩
        subst h h'
        exact (Option.some.inj (ok_injective (made.symm.trans ran))).symm
  · obtain ⟨i,first,run⟩ := split run
    obtain ⟨e,second,run⟩ := split run
    obtain ⟨m,third,run⟩ := split run
    obtain rfl := ok_injective first
    obtain rfl := ok_injective second
    obtain rfl := ok_injective third
    unfold Par.extend at run
    obtain ⟨it,same,run⟩ := split run
    obtain rfl := ok_injective same
    obtain ⟨all,drive,made⟩ := split run
    obtain ⟨items,walk,kept_⟩ := split drive
    obtain ⟨runs,step,is⟩ := split kept_
    obtain rfl := ok_injective is
    obtain ⟨ys,numbered_,len,at_⟩ := numbers files.val files.property
    have items_ := driven (gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT ObjectFile) (gives_iter par files) numbered_) walk
    have kept_ := mapRuns_kept _ _ _ step
    have out_ : out'.val = out.val ++ runs.items := vec_val made
    refine ⟨_,out_,fun G => ?_⟩
    change kept _ items.all = ok _ at kept_
    rw [items_] at kept_
    obtain ⟨rs,calls,eq⟩ := split kept_
    rw [← ok_injective eq]
    obtain ⟨count,call⟩ := each_at calls
    simp only [List.mem_filterMap,id]
    constructor
    · rintro ⟨r,mem,rfl⟩
      obtain ⟨k,h,eq⟩ := List.getElem_of_mem mem
      have low : k < ys.length := by omega
      refine ⟨ys[k].1,ys[k].2,(at_ _ _).mp (List.getElem_mem low),?_⟩
      exact call k ys[k] (some G) (by simp [low]) (by rw [List.getElem?_eq_getElem h,eq])
    · rintro ⟨fi,obj,here,ran⟩
      obtain ⟨k,h,eq⟩ := List.getElem_of_mem ((at_ fi obj).mpr here)
      have low : k < rs.length := by omega
      have := call k (fi,obj) rs[k] (by rw [List.getElem?_eq_getElem h,eq]) (by simp [low])
      refine ⟨rs[k],List.getElem_mem low,?_⟩
      exact ok_injective (this.symm.trans ran)

/-! ### The unwind records -/

/-- What the driver has of the file of a group of unwind records. -/
structure Held (pre : bald_gc_pre.GcPre) (targets : Slice (Slice bald_gc_closure.GcTarget)) (files : Slice ObjectFile) (file : Nat) (obj : ObjectFile)
    (words : Slice Std.U64) (table : Slice bald_gc_closure.GcTarget) (records : Slice Std.U32) : Prop where
  is : files.val[file]? = some obj
  bits : pre.referenced.val[file]? = some words
  leads : targets.val[file]? = some table
  stream : pre.fdes.val[file]? = some records
  rank : ∃ rank, pre.rank.val[file]? = some rank ∧ DenseRank.Ranked words.val rank.val
  /-- Each symbol of the file has a bit. -/
  room : obj.symbols.val.length ≤ 64 * words.val.length
  row : ∀ (i : Nat) (s : bald_elf_abi.Sym), obj.symbols.val[i]? = some s → s.st_shndx.val = 0xffff → i < obj.shndx_ext.val.length
  few : records.val.length < 2^32

/-- `G` has the records of `g`: a function keeps the sections of the symbols that its record names. -/
structure Frame (g : bald_gc_pre.FdeGroup) (obj : ObjectFile) (words : Slice Std.U64) (table : Slice bald_gc_closure.GcTarget) (records : Slice Std.U32)
    (G : ArmedFdeGroup) : Prop where
  fits : UnwindPass.Fits G
  few : G.fdes.val.length < 2^32
  keeps : ∀ a b, UnwindPass.Keeps G a b ↔
    ∃ r ∈ ArmedRecords.parse (records.val.slice (UScalar.val (ty := .U32) g.start) (UScalar.val (ty := .U32) g.end)),
      RecordTarget.leadsTo obj g.file words.val table.val r.1.val = some a ∧ ∃ n ∈ r.2, RecordTarget.leadsTo obj g.file words.val table.val n.val = some b

private theorem index_ok' {α : Type} {xs : Slice α} {i : Std.Usize} {x : α} (h : xs.val[i.val]? = some x) : Slice.index_usize xs i = ok x := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq,h]

private theorem vec_ok' {α : Type} {xs : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : xs.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  exact index_ok' h

private theorem target_call {pre : bald_gc_pre.GcPre} {targets : Slice (Slice bald_gc_closure.GcTarget)} {files : Slice ObjectFile}
    {file : bald_input_types.FileId} {obj : ObjectFile} {words : Slice Std.U64} {rank : Slice Std.U32} {table : Slice bald_gc_closure.GcTarget}
    (is : files.val[file.val]? = some obj) (bits : pre.referenced.val[file.val]? = some words) (ranks : pre.rank.val[file.val]? = some rank)
    (leads : targets.val[file.val]? = some table) (s : bald_input_types.SymbolId) :
    record_targets.closure.Insts.CoreOpsFunctionFnPairFileIdSymbolIdOptionInputSectionId.call (files,pre,targets) (file,s) =
      bald_gc_closure.targets.record_target obj file (words,rank) table s := by
  have at_ : (UScalar.cast .Usize file : Std.Usize).val = file.val := by simp
  unfold record_targets.closure.Insts.CoreOpsFunctionFnPairFileIdSymbolIdOptionInputSectionId.call bald_input_types.FileId.index
  change (do
    let f ← ok (UScalar.cast .Usize file)
    let o ← Slice.index_usize files f
    let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice Std.U64)) pre.referenced f
    let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice Std.U32)) pre.rank f
    let c ← Slice.index_usize targets f
    bald_gc_closure.targets.record_target o file (a,b) c s) = _
  have e1 : Slice.index_usize files (UScalar.cast .Usize file) = ok obj := index_ok' (by rw [at_]; exact is)
  have e2 := vec_ok' (xs := pre.referenced) (i := UScalar.cast .Usize file) (x := words) (by rw [at_]; exact bits)
  have e3 := vec_ok' (xs := pre.rank) (i := UScalar.cast .Usize file) (x := rank) (by rw [at_]; exact ranks)
  have e4 : Slice.index_usize targets (UScalar.cast .Usize file) = ok table := index_ok' (by rw [at_]; exact leads)
  simp only [bind_tc_ok,e1,e2,e3,e4]

variable [Calls σ]

private theorem frame {pre : bald_gc_pre.GcPre} {targets : Slice (Slice bald_gc_closure.GcTarget)} {files : Slice ObjectFile} (casts : ArmedRecords.Casts (σ := σ))
    {g : bald_gc_pre.FdeGroup} {obj : ObjectFile} {words : Slice Std.U64} {table : Slice bald_gc_closure.GcTarget} {records : Slice Std.U32}
    (h : Held pre targets files g.file.val obj words table records) {G : ArmedFdeGroup}
    (run : arm_fdes.closure_1.Insts.CoreOpsFunctionFnTupleShared6FdeGroupArmedFdeGroup.call
      record_targets.closure.Insts.CoreOpsFunctionFnPairFileIdSymbolIdOptionInputSectionId ((files,(files,pre,targets)),pre) g = ok G) :
    Frame g obj words table records G := by
  obtain ⟨rank,has,ranked⟩ := h.rank
  have at_ : (UScalar.cast .Usize g.file : Std.Usize).val = g.file.val := by simp
  unfold arm_fdes.closure_1.Insts.CoreOpsFunctionFnTupleShared6FdeGroupArmedFdeGroup.call at run
  obtain ⟨file,same,run⟩ := split run
  obtain rfl := ok_injective same
  obtain ⟨fr,cut,run⟩ := split run
  -- The records of the group.
  have cut : ∃ ws : Slice Std.U32, fr = ⟨ws⟩ ∧ ws.val = records.val.slice (UScalar.val (ty := .U32) g.start) (UScalar.val (ty := .U32) g.end) := by
    unfold bald_gc_pre.GcPre.group_fdes at cut
    obtain ⟨_,same,cut⟩ := split cut
    obtain rfl := ok_injective same
    obtain ⟨_,same,cut⟩ := split cut
    obtain rfl := ok_injective same
    obtain ⟨all,here,cut⟩ := split cut
    have here := PartialLoop.got _ here
    rw [at_,h.stream] at here
    obtain rfl := Option.some.inj here
    obtain ⟨_,same,cut⟩ := split cut
    obtain rfl := ok_injective same
    obtain ⟨_,same,cut⟩ := split cut
    obtain rfl := ok_injective same
    obtain ⟨ws,part,cut⟩ := split cut
    rw [Slice.index_SliceIndexRangeUsizeSliceInst] at part
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index at part
    split at part
    · refine ⟨ws,(ok_injective cut).symm,?_⟩
      rw [← ok_injective part]
      simp
    · simp at part
  obtain ⟨ws,rfl,part⟩ := cut
  unfold arm_fdes.closure.Insts.CoreOpsFunctionFnPairFileIdFdeRecordsArmedFdeGroup.call at run
  obtain ⟨_,same,run⟩ := split run
  obtain rfl := ok_injective same
  obtain ⟨o,found,run⟩ := split run
  have found : o = some obj := by
    have : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ObjectFile) files (UScalar.cast .Usize g.file) = ok (files.val[g.file.val]?) := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get]
    rw [this,h.is] at found
    exact (ok_injective found).symm
  subst found
  obtain ⟨_,_,run⟩ := split run
  obtain ⟨symbols,named,run⟩ := split run
  have named : symbols = obj.symbols := by
    have : ok obj.symbols = ok symbols := named
    exact (ok_injective this).symm
  subst named
  have few : ws.val.length < 2^32 := by
    have := h.few
    rw [part]
    simp only [List.slice,List.length_take,List.length_drop]
    omega
  obtain ⟨fits,count,keeps⟩ := RecordTarget.arm_exact casts _ _ obj g.file words rank ranked table h.room h.row (target_call h.is h.bits has h.leads) ws few run
  exact ⟨fits,count,fun a b => by rw [keeps,part]⟩

/-- **What `arm` returns**: for each group of unwind records the sections that its functions keep, then what `append_link_order_edges` adds. -/
theorem armed_groups (casts : ArmedRecords.Casts (σ := σ)) {par : Par} {pre : bald_gc_pre.GcPre} {targets : Slice (Slice bald_gc_closure.GcTarget)}
    {files : Slice ObjectFile} {out : ArmedFdes} (run : arm par pre targets files = ok out) :
    out.start_stop = false ∧ ∃ frames orders : List ArmedFdeGroup, out.groups.val = frames ++ orders ∧ frames.length = pre.fde_groups.val.length ∧
      (∀ (i : Nat) (g : bald_gc_pre.FdeGroup) (G : ArmedFdeGroup), pre.fde_groups.val[i]? = some g → frames[i]? = some G → ∀ obj words table records,
        Held pre targets files g.file.val obj words table records → Frame g obj words table records G) ∧
      ∀ G, G ∈ orders ↔ ∃ (fi : Std.Usize) (obj : ObjectFile), files.val[fi.val]? = some obj ∧ link_order_group fi obj = ok (some G) := by
  unfold arm at run
  obtain ⟨_,same,run⟩ := split run
  obtain rfl := ok_injective same
  obtain ⟨first,groups_,run⟩ := split run
  obtain ⟨v,more,run⟩ := split run
  obtain rfl := ok_injective run
  obtain ⟨orders,all,each_⟩ := appended more
  unfold arm_fdes at groups_
  obtain ⟨_,same,groups_⟩ := split groups_
  obtain rfl := ok_injective same
  obtain ⟨_,same,groups_⟩ := split groups_
  obtain rfl := ok_injective same
  obtain ⟨gs,made,groups_⟩ := split groups_
  obtain rfl := ok_injective groups_
  obtain ⟨len,at_⟩ := each_at (collect_map (gives_iter par pre.fde_groups.slice) _ _ made)
  exact ⟨rfl,gs.val,orders,all,len,fun i g G hg hG obj words table records h => frame casts h (at_ i g G hg hG),each_⟩

/-! ### The whole step -/

/-- What `gc_drain` leaves: the marks go through `drain_pre` from the worklist, then through the fixpoint over the groups of `arm`, each with the same graph.
Only the worklist and the groups change. -/
theorem drained {par : Par} {early early' : GcEarly} {files : Slice ObjectFile} (run : gc_drain par early files = ok early') :
    let graph : bald_gc_closure.MarkGraph := ⟨⟨early.pre.per_file.deref,early.targets.deref,early.rings.deref⟩,files⟩
    ∃ worklist fdes, early' = { early with worklist, fdes } ∧ arm (par.child 0) early.pre early.targets.deref files = ok fdes ∧
      bald_gc_closure.drain_pre (par.child 1) graph early.live early.worklist = ok worklist ∧ bald_gc_closure.fde_fixpoint par graph early.live fdes = ok () ∧
      early.pre.per_file.val.length = files.val.length ∧ early.targets.val.length = files.val.length := by
  intro graph
  unfold gc_drain at run
  obtain ⟨view,made,run⟩ := split run
  have view_ : view = graph ∧ early.pre.per_file.val.length = files.val.length ∧ early.targets.val.length = files.val.length := by
    unfold bald_gc_closure.MarkGraph.new at made
    obtain ⟨_,one,made⟩ := split made
    obtain ⟨_,two,made⟩ := split made
    obtain ⟨_,_,made⟩ := split made
    obtain ⟨_,_,made⟩ := split made
    obtain ⟨_,_,made⟩ := split made
    refine ⟨(ok_injective made).symm,?_,?_⟩
    · unfold massert at one; split at one
      · rename_i h; exact (UScalar.eq_equiv _ _).mp h
      · simp at one
    · unfold massert at two; split at two
      · rename_i h
        have := (UScalar.eq_equiv _ _).mp h
        simpa [alloc.vec.Vec.deref] using this
      · simp at two
  obtain ⟨rfl,counts⟩ := view_
  obtain ⟨⟨⟨fdes,_⟩,_,_,v⟩,both,run⟩ := split run
  unfold Par.join.wrote at both
  obtain ⟨a,armed,both⟩ := split both
  obtain ⟨c,drain,both⟩ := split both
  obtain ⟨w,drained,same⟩ := split drain
  obtain rfl := ok_injective same
  cases ok_injective both
  obtain ⟨_,fix,run⟩ := split run
  exact ⟨_,_,(ok_injective run).symm,armed,drained,fix,counts⟩

#print axioms drained
#print axioms armed_groups
end DrainedGroups
