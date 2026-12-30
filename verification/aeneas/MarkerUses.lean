import GraphEdges
import MarkerRefs

/-! The sections of a file that refer to a marker such as __start_x: those with a relocation that names one of its symbols for a marker.
The search goes through the graph, whose edges hold the slots of symbols and not their numbers. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_pre.markers
open GcEdgeWord DenseRank GcExpand ScanSection FileScan ChunkTables GraphEdges MarkerRefs
namespace MarkerUses
variable {σ : Type} [Foreign σ] [Calls σ]

/-- For each referenced symbol that `names` gives a number, its slot and that number. -/
def slotsOf (words : List Std.U64) (names : Nat → Option Nat) : List (Nat × Nat) :=
  (TargetBits.rows 0 words).filterMap fun s => (names s).map (before words s,·)

private theorem mem_rows {words : List Std.U64} {n : Nat} : n ∈ TargetBits.rows 0 words ↔ bit words n = true := by
  rw [TargetBits.bits_exact,List.mem_filter,List.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  unfold bit at h
  obtain ⟨w,at_,_⟩ := (Option.any_eq_true _ _).mp h
  have := (List.getElem?_eq_some_iff.mp at_).choose
  omega

private theorem before_inj {words : List Std.U64} {a b : Nat} (ha : bit words a = true) (hb : bit words b = true)
    (same : before words a = before words b) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | eq | lt
  · have := ordered words a b lt ha; omega
  · exact eq
  · have := ordered words b a lt hb; omega

/-- The slots rise, as the search in them needs. -/
theorem slots_rising (words : List Std.U64) (names : Nat → Option Nat) : ((slotsOf words names).map (·.1)).Pairwise (· < ·) := by
  unfold slotsOf
  rw [TargetBits.bits_exact,List.pairwise_map,List.pairwise_filterMap]
  have rise : ((List.range (64 * words.length)).filter (bit words)).Pairwise (fun a b => a < b ∧ bit words a = true) := by
    refine List.Pairwise.imp_of_mem (R := (· < ·)) (fun {a b} ma _ lt => ⟨lt,(List.mem_filter.mp ma).2⟩) ?_
    exact List.pairwise_lt_range.filter _
  refine rise.imp fun {a b} h x hx y hy => ?_
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact ordered words a b h.1 h.2

/-- The search for a slot finds the number of its symbol. -/
theorem slot_exact {words : List Std.U64} (names : Nat → Option Nat) {s : Nat} (used : bit words s = true) :
    lookup (slotsOf words names) (before words s) = names s := by
  apply Option.ext
  intro k
  unfold lookup
  constructor
  · intro h
    obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp h
    have mem := List.mem_of_find?_eq_some found
    have key := List.find?_some found
    obtain ⟨s',ms,is⟩ := List.mem_filterMap.mp mem
    obtain ⟨k',name_,rfl⟩ := Option.map_eq_some_iff.mp is
    obtain rfl := before_inj (mem_rows.mp ms) used (by simpa using key)
    exact name_
  · intro name_
    have mem : (before words s,k) ∈ slotsOf words names := List.mem_filterMap.mpr ⟨s,mem_rows.mpr used,by simp [name_]⟩
    cases found : (slotsOf words names).find? (·.1 = before words s) with
    | none => exact (List.find?_eq_none.mp found _ mem (by simp)).elim
    | some r =>
      obtain ⟨s',ms,is⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
      obtain ⟨k',name',rfl⟩ := Option.map_eq_some_iff.mp is
      have key := List.find?_some found
      obtain rfl := before_inj (mem_rows.mp ms) used (by simpa using key)
      rw [name_] at name'
      simp [Option.some.inj name']

/-- The parts of a file's bitmap that `marked_ranks` searches give all of these, if they cover it in order. -/
theorem parts_exact (m : Markers) (referenced : List Std.U64) (first_global : Nat) (globals : List bald_input_types.GlobalId)
    (parts : List (Nat × Nat)) (cover : parts.flatMap (fun p => List.range' p.1 (p.2 - p.1)) = List.range referenced.length) :
    parts.flatMap (fun p => (List.range' p.1 (p.2 - p.1)).flatMap fun w => ((referenced[w]?.map (TargetBits.row w)).getD []).filterMap fun s =>
      (markOf m first_global globals s).map (before referenced s,·)) = slotsOf referenced (markOf m first_global globals) := by
  rw [← List.flatMap_assoc,cover]
  unfold slotsOf
  generalize (fun s => (markOf m first_global globals s).map (before referenced s,·)) = g
  suffices ∀ (ws : List Std.U64) (i : Nat), (List.range ws.length).flatMap (fun w => ((ws[w]?.map (TargetBits.row (i+w))).getD []).filterMap g) =
      (TargetBits.rows i ws).filterMap g by simpa using this referenced 0
  intro ws
  induction ws with
  | nil => intro i; simp [TargetBits.rows]
  | cons w ws ih =>
    intro i
    have := ih (i+1)
    simp only [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.getElem?_cons_zero,Option.map_some,Option.getD_some,Nat.add_zero,
      List.flatMap_map,List.getElem?_cons_succ,TargetBits.rows,List.filterMap_append]
    rw [← this]
    congr 1
    refine List.flatMap_congr fun w _ => ?_
    rw [show i + 1 + w = i + (w+1) by omega]

/-- An edge of the graph refers to marker `k` for a section exactly if the scan noted a symbol for it that stands for the marker. -/
theorem refers_exact {graph : GcGraphView} {s : bald_input_types.InputSectionId} {obj : bald_input_types.ObjectFile (σ := σ)} {words : List Std.U64}
    {c : bald_gc_section_scan.Chunk} {g : bald_gc_edges.GcFileEdges} {targets : Slice GcTarget}
    {goes : Nat → Option bald_input_types.InputSectionId} {rows : List (Set Nat)} {f : Findings}
    (file : graph.files.val[s.file.val]? = some g) (made : Prepared obj words c g targets goes rows f) (inside : s.section.val < obj.sections.val.length)
    (known : ∀ n ∈ rowOf rows f s.section.val, 2^31 ≤ n → obj.first_global.val ≤ n - 2^31 ∧ SymbolEdge.target obj (n - 2^31) = some n)
    (names : Nat → Option Nat) (k : Nat) :
    k ∈ (GcExpand.edgesOf graph s).filterMap (refers (slotsOf words names)) ↔ ∃ n ∈ rowOf rows f s.section.val, 2^31 ≤ n ∧ names (n - 2^31) = some k := by
  obtain ⟨es,members_,both,seen⟩ := edges_renumbered file made inside known
  rw [members_]
  rw [show (∃ n ∈ members (es.map Edge.raw), 2^31 ≤ n ∧ names (n - 2^31) = some k) ↔ ∃ n ∈ es.map Edge.raw, 2^31 ≤ n ∧ names (n - 2^31) = some k from Iff.rfl]
  have one (e e' : bald_gc_edges.GcEdge) (same : Renumbered words e e') (mem : 2^31 ≤ Edge.raw e → Edge.raw e - 2^31 ∈ f.seen) :
      refers (slotsOf words names) e' = some k ↔ 2^31 ≤ Edge.raw e ∧ names (Edge.raw e - 2^31) = some k := by
    unfold Renumbered at same
    unfold refers Edge.global
    split at same
    · rename_i high
      obtain ⟨used,_⟩ := made.slots _ (mem high)
      rw [ite_eq_left (by omega : 2^31 ≤ Edge.raw e')]
      simp only [show Edge.raw e' - 2^31 = before words (Edge.raw e - 2^31) by omega,Option.bind_some,slot_exact names used,high,true_and]
    · rename_i low
      subst same
      rw [ite_eq_right low]
      exact ⟨fun h => (nomatch h),fun h => absurd h.1 low⟩
  have all : ∀ e ∈ es, 2^31 ≤ Edge.raw e → Edge.raw e - 2^31 ∈ f.seen := fun e mem high => seen _ (List.mem_map_of_mem mem) high
  clear members_ seen
  generalize GcExpand.edgesOf graph s = es' at both
  induction both with
  | nil => simp
  | cons same _ ih =>
    rw [List.filterMap_cons]
    have head := one _ _ same (all _ List.mem_cons_self)
    have tail := ih fun e mem => all e (List.mem_cons_of_mem _ mem)
    simp only [List.map_cons,List.mem_cons,exists_eq_or_imp]
    refine Iff.trans ?_ (or_congr head tail)
    cases refers (slotsOf words names) _ <;> simp [eq_comm]

/-- The search over some of a file's sections finds each that refers to a marker, with the marker's number, and no other. -/
theorem uses_exact {graph : GcGraphView} {file : bald_input_types.FileId} {obj : bald_input_types.ObjectFile (σ := σ)} {words : List Std.U64}
    {c : bald_gc_section_scan.Chunk} {g : bald_gc_edges.GcFileEdges} {targets : Slice GcTarget}
    {goes : Nat → Option bald_input_types.InputSectionId} {rows : List (Set Nat)} {f : Findings}
    (at_ : graph.files.val[file.val]? = some g) (made : Prepared obj words c g targets goes rows f) (few : obj.sections.val.length < 2^32)
    (known : ∀ si < obj.sections.val.length, ∀ n ∈ rowOf rows f si, 2^31 ≤ n → obj.first_global.val ≤ n - 2^31 ∧ SymbolEdge.target obj (n - 2^31) = some n)
    (names : Nat → Option Nat) (edges : Slice bald_gc_edges.GcEdge) (offsets : Slice Std.U32) (dense : Slice (Std.Usize × Std.U32 × Std.U32))
    (edges_ : edges.val = g.edges.val) (offsets_ : offsets.val = g.offsets.val) (slots : denseOf dense.val = slotsOf words names)
    (first last : Std.Usize) (within : last.val ≤ obj.sections.val.length) {found : alloc.vec.Vec (Std.Usize × Std.U32)}
    (run : referring_sections edges offsets dense first last = ok found) (si k : Nat) :
    (si,k) ∈ found.val.map (fun r => (r.1.val,r.2.val)) ↔
      (first.val ≤ si ∧ si < last.val) ∧ ∃ n ∈ rowOf rows f si, 2^31 ≤ n ∧ names (n - 2^31) = some k := by
  rw [referring_exact edges offsets dense (by rw [slots]; exact slots_rising words names) first last run,slots,edges_,offsets_]
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,List.mem_range'_1]
  have one (inside : si < last.val) : k ∈ (MarkerRefs.edgesOf g.edges.val g.offsets.val si).filterMap (refers (slotsOf words names)) ↔
      ∃ n ∈ rowOf rows f si, 2^31 ≤ n ∧ names (n - 2^31) = some k := by
    obtain ⟨sec,is⟩ : ∃ sec : bald_input_types.SectionId, sec.val = si := ⟨(⟨BitVec.ofNat 32 si⟩ : Std.U32),Nat.mod_eq_of_lt (by omega)⟩
    have := refers_exact (s := ⟨file,sec⟩) at_ made (by dsimp only; omega) (known sec.val (by omega)) names k
    dsimp only at this
    rw [is] at this
    rw [← this]
    have size := made.offsets_length
    have same : MarkerRefs.edgesOf g.edges.val g.offsets.val si = GcExpand.edgesOf graph ⟨file,sec⟩ := by
      unfold MarkerRefs.edgesOf GcExpand.edgesOf
      dsimp only
      rw [at_,is]
      rw [List.getElem?_eq_getElem (show si < g.offsets.val.length by omega),List.getElem?_eq_getElem (show si+1 < g.offsets.val.length by omega)]
      simp only [List.slice]
      rw [getElem!_pos g.offsets.val si (by omega),getElem!_pos g.offsets.val (si+1) (by omega)]
    rw [same]
  constructor
  · rintro ⟨n,range,k',mem,rfl,rfl⟩
    exact ⟨⟨range.1,by omega⟩,(one (by omega)).mp mem⟩
  · rintro ⟨range,row⟩
    exact ⟨si,⟨range.1,by omega⟩,k,(one range.2).mpr row,rfl,rfl⟩

#print axioms uses_exact
#print axioms slots_rising
#print axioms slot_exact
#print axioms parts_exact
#print axioms refers_exact
end MarkerUses
