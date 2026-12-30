import GcExpand
import ChunkTables
import DenseRank

/-! The edges that the drain follows for a section are those that the scan of its file noted for it. Between the two, each symbol gets its
slot in the table of targets. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open GcEdgeWord DenseRank GcExpand ScanSection FileScan ChunkTables
namespace GraphEdges
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What `prepare_gc` makes of the chunk of a file: the offsets of its rows, with the length at the end, edges with slots, and a table with the
section for each slot. `goes` says where a global symbol of the file leads. -/
structure Prepared (obj : bald_input_types.ObjectFile) (words : List Std.U64) (c : bald_gc_section_scan.Chunk) (g : bald_gc_edges.GcFileEdges)
    (targets : Slice GcTarget) (goes : Nat → Option bald_input_types.InputSectionId) (rows : List (Set Nat)) (f : Findings) : Prop where
  scanned : Scanned obj obj.sections.val.length 0 ([],none_) (rows,f)
  holds : Holds c (rows,f)
  covered : AllCovered obj rows f
  small : c.edges.val.length < 2^32
  edges : List.Forall₂ (Renumbered words) c.edges.val g.edges.val
  offsets : g.offsets.val.map (·.val) = c.starts.val.map (·.val) ++ [c.edges.val.length]
  slots : ∀ n ∈ f.seen, bit words n = true ∧ ∃ w, targets.val[before words n]? = some w ∧ sectionOf w = goes n

omit [Calls σ] in
private theorem cut_at {α : Type} (cs : List (List α)) (k : Nat) (c : List α) (at_ : cs[k]? = some c) :
    cs.flatten.slice (cs.take k).flatten.length (cs.take (k+1)).flatten.length = c := by
  have lt := (List.getElem?_eq_some_iff.mp at_).choose
  have split : cs = cs.take k ++ (c :: cs.drop (k+1)) := by
    rw [← (List.getElem?_eq_some_iff.mp at_).choose_spec,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have next : (cs.take (k+1)).flatten.length = (cs.take k).flatten.length + c.length := by
    rw [List.take_add_one,at_]; simp
  rw [next]
  conv => lhs; arg 3; rw [split]
  simp [List.slice]

/-- The scan leaves a row for each section and one before them. -/
theorem scanned_length {obj : bald_input_types.ObjectFile} {stop at_ : Nat} {x y : List (Set Nat) × Findings}
    (h : Scanned obj stop at_ x y) (le : at_ ≤ stop) : y.1.length = x.1.length + (stop - at_) := by
  induction h with
  | done past => omega
  | @step si r f _ _ lt _ _ ih =>
    rw [ih (by omega)]
    show (r ++ [f.edges]).length + _ = r.length + _
    rw [List.length_append,List.length_singleton]
    omega

theorem Prepared.offsets_length {obj : bald_input_types.ObjectFile} {words : List Std.U64} {c : bald_gc_section_scan.Chunk} {g : bald_gc_edges.GcFileEdges}
    {targets : Slice GcTarget} {goes : Nat → Option bald_input_types.InputSectionId} {rows : List (Set Nat)} {f : Findings}
    (made : Prepared obj words c g targets goes rows f) : g.offsets.val.length = obj.sections.val.length + 1 := by
  obtain ⟨cs,_,cut,count,_⟩ := made.holds.cuts
  have one := scanned_length made.scanned (Nat.zero_le _)
  have two := congrArg List.length cut
  have three := congrArg List.length made.offsets
  simp at one two three count
  omega

/-- The row that the scan of section `si` left. -/
def rowOf (rows : List (Set Nat)) (f : Findings) (si : Nat) : Set Nat := ((rows ++ [f.edges])[si+1]?).getD ∅

/-- Where the word of an edge leads: to a section of the same file, or to what a global symbol names. -/
def Word (file : bald_input_types.FileId) (goes : Nat → Option bald_input_types.InputSectionId) (n : Nat) (t : bald_input_types.InputSectionId) : Prop :=
  if 2^31 ≤ n then goes (n - 2^31) = some t else t.file = file ∧ t.section.val = n

/-- The scan's words of a section and its edges in the graph: only the words of global symbols changed, to their slots. -/
theorem edges_renumbered {graph : GcGraphView} {s : bald_input_types.InputSectionId} {obj : bald_input_types.ObjectFile (σ := σ)} {words : List Std.U64}
    {c : bald_gc_section_scan.Chunk} {g : bald_gc_edges.GcFileEdges} {targets : Slice GcTarget}
    {goes : Nat → Option bald_input_types.InputSectionId} {rows : List (Set Nat)} {f : Findings}
    (file : graph.files.val[s.file.val]? = some g) (made : Prepared obj words c g targets goes rows f) (inside : s.section.val < obj.sections.val.length)
    (known : ∀ n ∈ rowOf rows f s.section.val, 2^31 ≤ n → obj.first_global.val ≤ n - 2^31 ∧ SymbolEdge.target obj (n - 2^31) = some n) :
    ∃ es, rowOf rows f s.section.val = members (es.map Edge.raw) ∧ List.Forall₂ (Renumbered words) es (edgesOf graph s) ∧
      ∀ n ∈ es.map Edge.raw, 2^31 ≤ n → n - 2^31 ∈ f.seen := by
  obtain ⟨cs,flat,cut,count,starts⟩ := made.holds.cuts
  dsimp only at flat cut count starts
  have total : cs.length = obj.sections.val.length + 1 := by
    have := scanned_length made.scanned (Nat.zero_le _)
    have := congrArg List.length cut
    simp at this ⊢
    simp_all
  have small := made.small
  have size : cs.flatten.length = c.edges.val.length := by rw [← flat,List.length_map]
  have offset (j : Nat) (le : j ≤ obj.sections.val.length) : (g.offsets.val[j]!).val = (cs.take (j+1)).flatten.length := by
    have part : (cs.take (j+1)).flatten.length ≤ cs.flatten.length := by
      have := congrArg (fun l : List (List Nat) => l.flatten.length) (List.take_append_drop (j+1) cs)
      simp only [List.flatten_append,List.length_append] at this
      omega
    have eq := congrArg (fun l : List Nat => l[j]?) made.offsets
    simp only [List.getElem?_map] at eq
    have at_ : (g.offsets.val[j]?).map (·.val) = some (cs.take (j+1)).flatten.length := by
      rw [eq]
      by_cases last : j < c.starts.val.length
      · rw [List.getElem?_append_left (by simpa using last),List.getElem?_map,List.getElem?_eq_getElem last,Option.map_some,
          starts j _ (List.getElem?_eq_getElem last),Nat.mod_eq_of_lt (by omega)]
      · obtain rfl : j = c.starts.val.length := by omega
        rw [List.getElem?_append_right (by simp)]
        simp only [List.length_map,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq]
        rw [← size,List.take_of_length_le (by omega)]
    obtain ⟨x,here,is⟩ := Option.map_eq_some_iff.mp at_
    rw [List.getElem!_eq_getElem?_getD,here]
    exact is
  obtain ⟨row,at_⟩ : ∃ row, cs[s.section.val+1]? = some row := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have members_ : rowOf rows f s.section.val = members row := by
    unfold rowOf
    rw [cut,List.getElem?_map,at_]
    rfl
  -- The old words of this row, and the new ones.
  have old : (c.edges.val.slice (cs.take (s.section.val+1)).flatten.length (cs.take (s.section.val+2)).flatten.length).map Edge.raw = row := by
    have := cut_at cs _ _ at_
    rw [← flat] at this
    rw [← this]
    simp [List.slice,List.map_take,List.map_drop]
  have new : edgesOf graph s = g.edges.val.slice (cs.take (s.section.val+1)).flatten.length (cs.take (s.section.val+2)).flatten.length := by
    unfold edgesOf
    rw [file]
    simp only
    rw [offset _ (by omega),offset _ (by omega)]
  have both : List.Forall₂ (Renumbered words)
      (c.edges.val.slice (cs.take (s.section.val+1)).flatten.length (cs.take (s.section.val+2)).flatten.length) (edgesOf graph s) := by
    rw [new]
    exact List.forall₂_take _ (List.forall₂_drop _ made.edges)
  rw [members_] at known
  have seen (n : Nat) (mem : n ∈ row) (high : 2^31 ≤ n) : n - 2^31 ∈ f.seen := by
    have edges_ : members row ∈ rows ++ [f.edges] := by
      rw [cut]; exact List.mem_map_of_mem (List.mem_of_getElem? at_)
    obtain ⟨low,is⟩ := known n mem high
    exact made.covered _ edges_ (n - 2^31) n low is mem
  exact ⟨_,members_.trans (by rw [old]),both,by rw [old]; exact seen⟩

/-- The drain follows exactly the edges that the scan noted for the section. -/
theorem edges_lead {graph : GcGraphView} {s : bald_input_types.InputSectionId} {obj : bald_input_types.ObjectFile (σ := σ)} {words : List Std.U64}
    {c : bald_gc_section_scan.Chunk} {g : bald_gc_edges.GcFileEdges} {targets : Slice GcTarget}
    {goes : Nat → Option bald_input_types.InputSectionId} {rows : List (Set Nat)} {f : Findings}
    (file : graph.files.val[s.file.val]? = some g) (table : graph.targets.val[s.file.val]? = some targets)
    (made : Prepared obj words c g targets goes rows f) (inside : s.section.val < obj.sections.val.length)
    (known : ∀ n ∈ rowOf rows f s.section.val, 2^31 ≤ n → obj.first_global.val ≤ n - 2^31 ∧ SymbolEdge.target obj (n - 2^31) = some n)
    (t : bald_input_types.InputSectionId) :
    t ∈ (edgesOf graph s).filterMap (goal s.file (targetsOf graph s)) ↔ ∃ n ∈ rowOf rows f s.section.val, Word s.file goes n t := by
  obtain ⟨es,members_,both,seen⟩ := edges_renumbered file made inside known
  have where_ : targetsOf graph s = targets := by unfold targetsOf; rw [table]; rfl
  -- One edge, before and after.
  rw [where_,members_]
  have one (e e' : bald_gc_edges.GcEdge) (same : Renumbered words e e') (mem : 2^31 ≤ Edge.raw e → Edge.raw e - 2^31 ∈ f.seen) :
      goal s.file targets e' = some t ↔ Word s.file goes (Edge.raw e) t := by
    unfold Renumbered at same
    unfold Word goal Edge.global
    split at same
    · rename_i high
      obtain ⟨_,w,at_,is⟩ := made.slots _ (mem high)
      rw [ite_eq_left (by omega : 2^31 ≤ Edge.raw e'),ite_eq_left high]
      simp only [show Edge.raw e' - 2^31 = before words (Edge.raw e - 2^31) by omega,at_,Option.bind_some,is]
    · rename_i low
      subst same
      rw [ite_eq_right low,ite_eq_right low]
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨one,two⟩
        obtain ⟨tf,ts⟩ := t
        dsimp only at one two
        subst one
        congr 1
        exact (UScalar.eq_of_val_eq two).symm
  have all : ∀ e ∈ es, 2^31 ≤ Edge.raw e → Edge.raw e - 2^31 ∈ f.seen := fun e mem high => seen _ (List.mem_map_of_mem mem) high
  clear members_ seen
  rw [show (∃ n ∈ members (es.map Edge.raw), Word s.file goes n t) ↔ ∃ n ∈ es.map Edge.raw, Word s.file goes n t from Iff.rfl]
  generalize edgesOf graph s = es' at both
  induction both with
  | nil => simp
  | cons same _ ih =>
    rw [List.filterMap_cons]
    have head := one _ _ same (all _ List.mem_cons_self)
    have tail := ih fun e mem => all e (List.mem_cons_of_mem _ mem)
    simp only [List.map_cons,List.mem_cons,exists_eq_or_imp]
    refine Iff.trans ?_ (or_congr head tail)
    cases goal s.file targets _ <;> simp [eq_comm]

theorem scanned_rows {obj : bald_input_types.ObjectFile (σ := σ)} {stop at_ : Nat} {x y : List (Set Nat) × Findings}
    (h : Scanned obj stop at_ x y) : (∀ k, k < x.1.length → y.1[k]? = x.1[k]?) ∧ (y.1 ++ [y.2.edges])[x.1.length]? = some x.2.edges ∧
      ∀ si : Std.Usize, at_ ≤ si.val → si.val < stop →
        ∃ (f g : Findings), Section obj si {f with edges := ∅} g ∧ (y.1 ++ [y.2.edges])[x.1.length + (si.val - at_) + 1]? = some g.edges := by
  induction h with
  | done past => exact ⟨fun _ _ => rfl,by simp,fun si low high => by omega⟩
  | @step si r f g fin lt section_ _ ih =>
    obtain ⟨before_,here,rest⟩ := ih
    simp only [List.length_append,List.length_singleton] at before_ here rest
    have own := before_ r.length (by omega)
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at own
    dsimp only at before_ here rest own ⊢
    refine ⟨fun k lt => ?_,?_,fun sj low high => ?_⟩
    · rw [before_ k (by omega),List.getElem?_append_left lt]
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp own).choose]
      exact own
    · rcases Nat.eq_or_lt_of_le low with eq | more
      · obtain rfl : si = sj := UScalar.eq_of_val_eq eq
        refine ⟨f,g,section_,?_⟩
        rw [Nat.sub_self]
        exact here
      · obtain ⟨f',g',section',at_⟩ := rest sj (by omega) high
        refine ⟨f',g',section',?_⟩
        rw [← at_]
        congr 1
        omega

/-- The row of a section is what `Section` says of it, whatever came before. -/
theorem row_exact {obj : bald_input_types.ObjectFile (σ := σ)} {stop : Nat} {rows : List (Set Nat)} {f : Findings}
    (h : Scanned obj stop 0 ([],none_) (rows,f)) (si : Std.Usize) (lt : si.val < stop) :
    ∃ (f' g : Findings), Section obj si {f' with edges := ∅} g ∧ rowOf rows f si.val = g.edges := by
  obtain ⟨f',g,section_,at_⟩ := (scanned_rows h).2.2 si (Nat.zero_le _) lt
  refine ⟨f',g,section_,?_⟩
  unfold rowOf
  simp only [List.length_nil,Nat.zero_add,Nat.sub_zero] at at_
  rw [at_]
  rfl

omit [Calls σ] in
/-- A word that a relocation gives names a global symbol of the file, or a section. -/
theorem word_known {obj : bald_input_types.ObjectFile (σ := σ)} (sound : ScanRows.Sound obj) {k n : Nat} (h : SymbolEdge.target obj k = some n)
    (high : 2^31 ≤ n) : obj.first_global.val ≤ n - 2^31 ∧ SymbolEdge.target obj (n - 2^31) = some n := by
  have all := h
  unfold SymbolEdge.target at h
  split at h
  · cases h
  split at h
  · rename_i global
    cases h
    rw [Nat.add_sub_cancel_left]
    exact ⟨global,all⟩
  · have := sound.sections k n h
    omega

/-- GC reads the relocations of the section. -/
def Readable (obj : bald_input_types.ObjectFile (σ := σ)) (si : Nat) : Prop :=
  (∃ c, obj.sec_class.val[si]? = some c ∧ bald_section_class.SectionClass.gc_source c = ok true) ∨
    obj.may_have_link_order = true ∧ ∃ h, obj.sections.val[si]? = some h ∧ h.sh_flags.val &&& 0x80 ≠ 0

open Classical in
/-- The row of an ordinary section has the word of each of its relocations, and no other. The row of a section that GC does not read is empty,
and so is that of `.sframe`. -/
theorem ordinary_row {obj : bald_input_types.ObjectFile (σ := σ)} {stop : Nat} {rows : List (Set Nat)} {f : Findings}
    (h : Scanned obj stop 0 ([],none_) (rows,f)) (si : Std.Usize) (lt : si.val < stop) {k : ScanRows.Facts}
    (facts : bald_gc_section_scan.section_facts obj si = ok (k.pinned,k.frames,k.sframe)) (plain : k.frames = false) :
    if Readable obj si.val ∧ k.sframe = false then
      ∃ table rs, bald_input_types.ObjectFile.relas_for obj si = ok (.Ok table) ∧ Reads table rs ∧
        rowOf rows f si.val = {n | ∃ r ∈ rs, SymbolEdge.target obj (ScanRows.symbolOf r) = some n}
    else rowOf rows f si.val = ∅ := by
  obtain ⟨f',g,section_,is⟩ := row_exact h si lt
  obtain ⟨c,source,alloc,root,class_,source_,_,_,adds,other⟩ := section_
  rw [is]
  have same : Readable obj si.val ↔
      (source = true ∨ obj.may_have_link_order = true ∧ ∃ h, obj.sections.val[si.val]? = some h ∧ h.sh_flags.val &&& 0x80 ≠ 0) := by
    refine or_congr_left ⟨?_,fun yes => ⟨c,class_,by rw [source_,yes]⟩⟩
    rintro ⟨c',class',source'⟩
    cases class_.symm.trans class'
    exact ok_injective (source_.symm.trans source')
  by_cases read : Readable obj si.val
  · obtain ⟨k',facts',adds⟩ := adds (same.mp read)
    have eq := ok_injective (facts.symm.trans facts')
    simp only [Prod.mk.injEq] at eq
    obtain ⟨-,two,three⟩ := eq
    unfold Adds at adds
    rw [← two,← three,plain] at adds
    cases trace : k.sframe with
    | true =>
      rw [trace] at adds
      simp only [ite_true] at adds
      rw [ite_eq_right (by simp),adds]
    | false =>
      rw [trace] at adds
      simp only [Bool.false_eq_true,ite_false] at adds
      obtain ⟨table,rs,seen,loaded,decoded,rfl⟩ := adds
      rw [ite_eq_left ⟨read,rfl⟩]
      exact ⟨table,rs,loaded,decoded,by simp [ScanRows.wanted]⟩
  · rw [ite_eq_right fun h => read h.1,other fun h => read (same.mpr h)]

/-- The row of a section that GC does not read is empty. -/
theorem unread_row {obj : bald_input_types.ObjectFile (σ := σ)} {stop : Nat} {rows : List (Set Nat)} {f : Findings}
    (h : Scanned obj stop 0 ([],none_) (rows,f)) (si : Std.Usize) (lt : si.val < stop) (no : ¬Readable obj si.val) : rowOf rows f si.val = ∅ := by
  obtain ⟨f',g,section_,is⟩ := row_exact h si lt
  obtain ⟨c,source,alloc,root,class_,source_,_,_,adds,other⟩ := section_
  rw [is]
  rw [other fun yes => no (yes.elim (fun yes => .inl ⟨c,class_,by rw [source_,yes]⟩) .inr)]

#print axioms edges_renumbered
#print axioms edges_lead
#print axioms ordinary_row
#print axioms unread_row
end GraphEdges
