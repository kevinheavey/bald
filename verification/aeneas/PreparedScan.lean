import GraphEdges
import ReplayScan

/-! The edges of a file, from the calls that make them: the scan fills the tables, the offsets get their end, and the edges to global symbols are
renumbered. This gives `Prepared`, but for the table of targets. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open ScanRows ScanSection FileScan ChunkTables WriterTables DenseRank
open GcEdgeWord (Edge.raw)
open GcExpand (sectionOf)
open bald_gc_pre (Writers)
namespace PreparedScan
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What `file_pre` does with one file. -/
structure Made (obj : bald_input_types.ObjectFile (σ := σ)) (w : Writers) (g : bald_gc_edges.GcFileEdges) : Prop where
  sound : Sound obj
  /-- One serial scan of all sections, or one chunk after the other, into empty tables. -/
  scan : ∃ (start stop : Std.Usize) (w0 : Writers), start.val = 0 ∧ stop.val = obj.sections.val.length ∧ Fresh w0 ∧
    (scan_sections writers obj ⟨start,stop⟩ w0 = ok (.Ok (),w) ∨ ReplayTables.Replayed (σ := σ) obj start w0 stop w)
  few : obj.sections.val.length ≤ 2^32
  under : ∀ si : Std.Usize, si.val < obj.sections.val.length → Under (σ := σ) obj si
  /-- `OffsetWriter::finish`: the last offset is the number of edges, which has 32 bits. -/
  small : w.edges.initialized.val < 2^32
  whole : w.offsets.next.val + 1 = w.offsets.offsets.val.length
  offsets : g.offsets.val.map (·.val) = (w.offsets.offsets.val.take w.offsets.next.val).map (·.val) ++ [w.edges.initialized.val]
  renumber : ∃ (edges : Slice bald_gc_edges.GcEdge) (rank rank' : Slice Std.U32), edges.val = w.edges.edges.val.take w.edges.initialized.val ∧
    rank.val.length = w.referenced.words.val.length + 1 ∧ bald_gc_pre.rank_and_renumber_inner w.referenced.words rank edges = ok (rank',g.edges)
  bits : 64 * w.referenced.words.val.length < 2^32 ∧ 64 * w.collectable.words.val.length < 2^32

private def numbers (words : List Std.U64) : List Nat := (List.range (64 * words.length)).filter (bit words)

theorem bit_low {words : List Std.U64} {n : Nat} (h : bit words n = true) : n < 64 * words.length := by
  unfold bit at h
  obtain ⟨w,at_,_⟩ := (Option.any_eq_true _ _).mp h
  have := (List.getElem?_eq_some_iff.mp at_).choose
  omega

private theorem numbers_are (words : List Std.U64) : marked words = members (numbers words) := by
  ext n
  simp only [members,numbers,List.mem_filter,List.mem_range,Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨bit_low h,h⟩,fun h => h.2⟩

private def narrow (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩

private theorem narrow_all {l : List Nat} (small : ∀ n ∈ l, n < 2^32) : (l.map narrow).map (·.val) = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  refine List.map_congr_left fun n mem => ?_
  show (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small n mem)]

/-- Each word of a row comes from a symbol. -/
theorem from_symbol {obj : bald_input_types.ObjectFile (σ := σ)} {stop : Nat} {rows : List (Set Nat)} {f : Findings}
    (h : Scanned obj stop 0 ([],none_) (rows,f)) {si : Std.Usize} (lt : si.val < stop) {n : Nat} (mem : n ∈ GraphEdges.rowOf rows f si.val) :
    ∃ k, SymbolEdge.target obj k = some n := by
  obtain ⟨f',g,section_,is⟩ := GraphEdges.row_exact h si lt
  rw [is] at mem
  obtain ⟨c,source,alloc,root,_,_,_,_,adds,other⟩ := section_
  by_cases read : source = true ∨ obj.may_have_link_order = true ∧ ∃ h, obj.sections.val[si.val]? = some h ∧ h.sh_flags.val &&& 0x80 ≠ 0
  · obtain ⟨k,_,adds⟩ := adds read
    unfold Adds at adds
    split at adds
    · rw [adds] at mem
      exact absurd mem (Set.notMem_empty n)
    split at adds
    · obtain ⟨_,_,_,rs,_,_,_,_,_,records,t,ws,last,_,_,_,_,ends⟩ := adds
      dsimp only at ends
      rw [ends.1] at mem
      obtain mem | ⟨r,_,fire⟩ := mem
      · exact absurd mem (Set.notMem_empty n)
      · unfold FrameEdges.fires at fire
        split at fire
        · cases fire
        · exact ⟨_,fire⟩
    · obtain ⟨_,rs,_,_,_,rfl⟩ := adds
      obtain mem | ⟨r,_,want⟩ := mem
      · exact absurd mem (Set.notMem_empty n)
      · exact ⟨_,want⟩
  · rw [other read] at mem
    exact absurd mem (Set.notMem_empty n)

/-- The same for a word in any row, the one before the first section included. -/
theorem any_symbol {obj : bald_input_types.ObjectFile (σ := σ)} {stop : Std.Usize} {rows : List (Set Nat)} {f : Findings}
    (h : Scanned obj stop.val 0 ([],none_) (rows,f)) {E : Set Nat} (row : E ∈ rows ++ [f.edges]) {n : Nat} (mem : n ∈ E) :
    ∃ k, SymbolEdge.target obj k = some n := by
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp row
  have long := GraphEdges.scanned_length h (Nat.zero_le _)
  have lt := (List.getElem?_eq_some_iff.mp at_).choose
  simp only [List.length_append,List.length_singleton,List.length_nil] at long lt
  cases i with
  | zero =>
    have first := (GraphEdges.scanned_rows h).2.1
    rw [show ([] : List (Set Nat)).length = 0 from rfl,at_] at first
    cases first
    exact absurd mem (Set.notMem_empty n)
  | succ i =>
    have room : i < stop.val := by omega
    let si : Std.Usize := UScalar.ofNatCore i (Nat.lt_trans room stop.hBounds)
    have is : si.val = i := UScalar.ofNatCore_val_eq _
    refine from_symbol h (si := si) (by omega) (n := n) ?_
    unfold GraphEdges.rowOf
    rw [is,at_]
    exact mem

variable {obj : bald_input_types.ObjectFile (σ := σ)} {w : Writers} {g : bald_gc_edges.GcFileEdges}

/-- What the scan of all sections adds, and that the tables hold it. -/
theorem Made.scanned (m : Made obj w g) : ∃ rows f, Scanned obj obj.sections.val.length 0 ([],none_) (rows,f) ∧ Fills w (rows,f) ∧ AllCovered obj rows f := by
  obtain ⟨start,stop,w0,zero,all,fresh,run⟩ := m.scan
  have small : stop.val ≤ 2^32 := by rw [all]; exact m.few
  have under : ∀ si : Std.Usize, si.val < stop.val → Under (σ := σ) obj si := fun si lt => m.under si (by omega)
  rw [← all]
  obtain run | run := run
  · have := file_exact m.sound start stop small under fresh run
    rwa [zero] at this
  · exact ReplayTables.parallel_exact m.sound zero small under fresh run

/-- **The calls of `file_pre` for one file give its edges.** `table` is about the table of targets, which comes later. -/
theorem prepared (m : Made obj w g) {targets : Slice GcTarget} {goes : Nat → Option bald_input_types.InputSectionId}
    (table : ∀ n, bit w.referenced.words.val n = true →
      ∃ t, targets.val[before w.referenced.words.val n]? = some t ∧ sectionOf t = goes n) :
    ∃ c rows f, Fills w (rows,f) ∧ GraphEdges.Prepared obj w.referenced.words.val c g targets goes rows f := by
  obtain ⟨rows,f,scanned,fills,covered⟩ := m.scanned
  obtain ⟨cs,flat,members_,count,starts⟩ := fills.cuts
  obtain ⟨edges,rank,rank',edges_,length,call⟩ := m.renumber
  have known : ∀ e ∈ edges.val, Edge.raw e < 2^31 + 64 * w.referenced.words.val.length := by
    intro e mem
    by_contra far
    have high : 2^31 ≤ Edge.raw e := by omega
    have inside : Edge.raw e ∈ cs.flatten := by rw [← flat,← edges_]; exact List.mem_map_of_mem mem
    obtain ⟨c,row,there⟩ := List.mem_flatten.mp inside
    have row' : members c ∈ rows ++ [f.edges] := by rw [members_]; exact List.mem_map_of_mem row
    obtain ⟨k,target⟩ := any_symbol (stop := Slice.len obj.sections) (by simpa using scanned) row' (n := Edge.raw e) there
    obtain ⟨global,own⟩ := GraphEdges.word_known m.sound target high
    have seen := covered _ row' _ _ global own there
    have seen : _ ∈ f.seen := seen
    rw [fills.seen] at seen
    have := bit_low seen
    omega
  obtain ⟨_,last,call',_,new⟩ := renumber_exact w.referenced.words rank edges length ⟨m.bits.1,known⟩
  rw [call] at call'
  have same : g.edges = last := by simpa using (Prod.mk.inj (by simpa using call')).2
  have room (words : List Std.U64) (h : 64 * words.length < 2^32) : ((numbers words).map narrow).length ≤ Std.Usize.max := by
    have := List.length_filter_le (bit words) (List.range (64 * words.length))
    rw [List.length_range] at this
    rw [List.length_map]
    change ((List.range (64 * words.length)).filter (bit words)).length ≤ _
    have max : 2^32 ≤ Std.Usize.max + 1 := by scalar_tac
    omega
  have listed (words : List Std.U64) (h : 64 * words.length < 2^32) : marked words = members (((numbers words).map narrow).map (·.val)) := by
    rw [narrow_all fun n mem => ?_]
    · exact numbers_are words
    · have := List.mem_range.mp (List.mem_filter.mp mem).1
      omega
  have firsts : (w.offsets.offsets.val.take w.offsets.next.val).length ≤ Std.Usize.max := by
    have := w.offsets.offsets.property
    rw [List.length_take]; omega
  let c : Chunk :=
    { starts := .from _ firsts
      edges := .from edges.val edges.property
      referenced := .from _ (room _ m.bits.1)
      collectable := .from _ (room _ m.bits.2)
      pinned := w.pinned
      fdes := w.fdes
      personalities := w.personalities }
  have starts_ : c.starts.val = w.offsets.offsets.val.take w.offsets.next.val := Slice.from_val _ firsts
  have edges' : c.edges.val = edges.val := Slice.from_val _ edges.property
  have edges_length : c.edges.val.length = w.edges.initialized.val := by rw [edges',edges_,List.length_take,Nat.min_eq_left fills.edges]
  refine ⟨c,rows,f,fills,?_,⟨⟨cs,?_,members_,?_,fun k n at_ => ?_⟩,?_,?_,fills.pins,fills.words⟩,covered,?_,?_,?_,fun n mem => ?_⟩
  · exact scanned
  · rw [edges',edges_]; exact flat
  · rw [starts_,List.length_take,Nat.min_eq_left fills.offsets,count]
  · rw [starts_] at at_
    have lt := (List.getElem?_eq_some_iff.mp at_).choose
    rw [List.length_take] at lt
    rw [List.getElem?_take_of_lt (by omega)] at at_
    exact starts k n (by omega) at_
  · rw [fills.seen,show c.referenced.val = _ from Slice.from_val _ (room _ m.bits.1)]; exact listed _ m.bits.1
  · rw [fills.free,show c.collectable.val = _ from Slice.from_val _ (room _ m.bits.2)]; exact listed _ m.bits.2
  · rw [edges_length]; exact m.small
  · rw [same,edges']; exact new
  · rw [edges_length,starts_]; exact m.offsets
  · rw [fills.seen] at mem
    exact ⟨mem,table n mem⟩

/-- One section of a serial scan, then the rest. -/
theorem serial_step {S : Type} {sink : Sink S} {o : bald_input_types.ObjectFile (σ := σ)} {i j stop : Std.Usize} {s s1 s2 : S} {t}
    (more : i.val < stop.val) (next : j.val = i.val + 1) (start : sink.begin s = ok s1) (scan : scan_section sink o i s1 = ok (.Ok (),s2))
    (rest : scan_sections sink o ⟨j,stop⟩ s2 = ok t) : scan_sections sink o ⟨i,stop⟩ s = ok t := by
  obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨i,stop⟩ more)
  obtain rfl : b.start = j := UScalar.eq_of_val_eq (by simpa [next] using v)
  unfold scan_sections scan_sections_loop at rest ⊢
  rw [loop]
  simp only [scan_sections_loop.body,run,bind_ok,uncurry,start,scan,core.result.Result.Insts.CoreOpsTry.branch]
  exact rest

/-- The end of a serial scan. -/
theorem serial_end {S : Type} {sink : Sink S} {o : bald_input_types.ObjectFile (σ := σ)} {i : Std.Usize} {s : S} :
    scan_sections sink o ⟨i,i⟩ s = ok (.Ok (),s) := by
  unfold scan_sections scan_sections_loop
  rw [loop]
  simp [scan_sections_loop.body,core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt]


#print axioms prepared
#print axioms serial_step
#print axioms serial_end
end PreparedScan
