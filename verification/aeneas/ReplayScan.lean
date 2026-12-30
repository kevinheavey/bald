import ReplayTables

/-! Two scans of neighbouring ranges find what one scan of both finds. So the tables that a parallel scan leaves are those of a serial one. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open bald_gc_pre (Writers)
open ScanRows ScanSection FrameEdges FrameRecord ScanFrames CieSymbols FileScan ChunkTables WriterTables
namespace ReplayTables
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the second scan found, after the first one. The edges are those of the last section, so they are the second scan's. -/
def after (h f : Findings) : Findings := ⟨f.edges,h.seen ∪ f.seen,h.free ∪ f.free,h.pins ∪ f.pins,h.words ++ f.words⟩

private theorem adds_after {obj : bald_input_types.ObjectFile} {si : Std.Usize} {k : Facts} {g g' : Findings} (h : Findings)
    (adds : Adds obj si k g g') : Adds obj si k (after h g) (after h g') := by
  unfold Adds at adds ⊢
  split at adds
  · rename_i s; rw [ite_eq_left s,adds]
  rename_i s
  rw [ite_eq_right s]
  split at adds
  · rename_i f
    rw [ite_eq_left f]
    obtain ⟨table,data,rs,rs',one,two,three,four,five,records,t,ws,last,six,seven,words,free,edges,pins⟩ := adds
    refine ⟨table,data,rs,rs',one,two,three,four,five,records,t,ws,last,six,seven,?_,?_,edges,?_⟩
    · simp only [after,words,List.append_assoc]
    · simp only [after,free]
    · simp only [after,pins,Set.union_assoc]
  · rename_i f
    rw [ite_eq_right f]
    obtain ⟨table,rs,seen,one,two,rfl⟩ := adds
    exact ⟨table,rs,h.seen ∪ seen,one,two,rfl⟩

private theorem section_after {obj : bald_input_types.ObjectFile} {si : Std.Usize} {g g' : Findings} (h : Findings)
    (adds : Section obj si g g') : Section obj si (after h g) (after h g') := by
  obtain ⟨c,source,alloc,root,one,two,three,four,yes,no⟩ := adds
  refine ⟨c,source,alloc,root,one,two,three,four,fun on => ?_,fun off => by rw [no off]⟩
  obtain ⟨k,facts,adds⟩ := yes on
  refine ⟨k,facts,?_⟩
  have := adds_after h adds
  convert this using 1
  simp only [after,Findings.mk.injEq,true_and,and_true]
  constructor <;> split <;> simp [Set.union_insert]

/-- The rows that a scan adds do not depend on what was there before. -/
private theorem scanned_after {obj : bald_input_types.ObjectFile} {stop : Nat} (h : Findings) {at_ : Nat} {x y : List (Set Nat) × Findings}
    (s : Scanned obj stop at_ x y) : ∃ t, y.1 = x.1 ++ t ∧ ∀ P, Scanned obj stop at_ (P,after h x.2) (P ++ t,after h y.2) := by
  induction s with
  | done past => exact ⟨[],by simp,fun P => by rw [List.append_nil]; exact .done past⟩
  | @step si r f g fin low adds _ ih =>
    obtain ⟨t,rows,rest⟩ := ih
    refine ⟨f.edges :: t,by rw [rows]; simp,fun P => ?_⟩
    have := rest (P ++ [f.edges])
    rw [List.append_assoc] at this
    exact .step low (section_after h adds) this

/-- The end of the first scan is the start of the second one. -/
private theorem scanned_trans {obj : bald_input_types.ObjectFile} {mid stop : Nat} (le : mid ≤ stop) {at_ : Nat} {x y z : List (Set Nat) × Findings}
    (one : Scanned obj mid at_ x y) (low : at_ ≤ mid) (two : Scanned obj stop mid y z) : Scanned obj stop at_ x z := by
  induction one with
  | done past => obtain rfl := Nat.le_antisymm low past; exact two
  | step less adds _ ih => exact .step (by omega) adds (ih (by omega) two)

/-- The rows of both scans, where the second one starts with an empty row that it closes at once. -/
def join (x y : List (Set Nat) × Findings) : List (Set Nat) × Findings := (x.1 ++ [x.2.edges] ++ y.1.tail,after x.2 y.2)

/-- One scan of both ranges finds the same. -/
theorem scanned_join {obj : bald_input_types.ObjectFile} {mid stop : Std.Usize} (less : mid.val < stop.val) {x y : List (Set Nat) × Findings}
    (one : Scanned obj mid.val 0 ([],none_) x) (two : Scanned obj stop.val mid.val ([],none_) y) :
    Scanned obj stop.val 0 ([],none_) (join x y) ∧ y.1.head? = some ∅ := by
  obtain ⟨r,f⟩ := x
  generalize eq : (([],none_) : List (Set Nat) × Findings) = start at two
  generalize pos : mid.val = m at two
  cases two with
  | done past => omega
  | @step si r' f' g fin low adds rest =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain rfl : mid = si := UScalar.eq_of_val_eq pos
    obtain ⟨t,rows,go⟩ := scanned_after f rest
    refine ⟨scanned_trans (by omega) one (Nat.zero_le _) ?_,by rw [rows]; rfl⟩
    have := go (r ++ [f.edges])
    have tail : y.1.tail = t := by rw [rows]; rfl
    unfold join
    rw [tail]
    refine .step less ?_ this
    have := section_after f adds
    convert this using 1
    simp [after,none_]

omit [Calls σ] in
private theorem covered_join {obj : bald_input_types.ObjectFile} {x y : List (Set Nat) × Findings} (one : AllCovered obj x.1 x.2) (two : AllCovered obj y.1 y.2) :
    AllCovered obj (join x y).1 (join x y).2 := by
  intro E mem k n global is there
  simp only [join,List.append_assoc,List.mem_append,List.mem_singleton] at mem
  have first (m : E ∈ x.1 ++ [x.2.edges]) : k ∈ (after x.2 y.2).seen := .inl (one E m k n global is there)
  have second (m : E ∈ y.1 ++ [y.2.edges]) : k ∈ (after x.2 y.2).seen := .inr (two E m k n global is there)
  rcases mem with m | m | m | m
  · exact first (by simp [m])
  · exact first (by simp [m])
  · exact second (List.mem_append_left _ (List.mem_of_mem_tail m))
  · exact second (List.mem_append_right _ (List.mem_singleton.mpr m))

/-- The numbers of the sections' rows in the joined table. -/
private theorem fills_join {w w' : Writers} {c : Chunk} {x y : List (Set Nat) × Findings} (one : Fills w x) (two : Holds c y)
    (head : y.1.head? = some ∅) (added_ : Appended w c w') : Fills w' (join x y) := by
  obtain ⟨_,_,⟨cs,edges,rows,count,starts⟩,h1,h2,h3,h4⟩ := one
  obtain ⟨⟨ds,edges',rows',count',starts'⟩,k1,k2,k3,k4⟩ := two
  -- Nothing comes before the first section of the chunk.
  obtain ⟨e,rest,rfl⟩ : ∃ e rest, ds = e :: rest := by
    cases ds with
    | nil => simp at count'
    | cons e rest => exact ⟨e,rest,rfl⟩
  obtain ⟨y1,yf⟩ := y
  cases y1 with
  | nil => cases head
  | cons h t =>
  obtain rfl := Option.some.inj head
  simp only [List.cons_append,List.map_cons,List.cons.injEq] at rows'
  obtain rfl : e = [] := by
    have : ∀ n, n ∉ e := fun n mem => by
      have : n ∈ members e := mem
      rw [← rows'.1] at this
      exact this
    exact List.eq_nil_iff_forall_not_mem.mpr this
  dsimp only at k1 k2 k3 k4
  simp only [List.flatten_cons,List.nil_append] at edges'
  simp only [List.length_cons,Nat.add_right_cancel_iff] at count'
  have total : (cs.flatten).length = w.edges.initialized.val := by
    rw [← edges,List.length_map,List.length_take,Nat.min_eq_left (by assumption)]
  have size : (rest.flatten).length = c.edges.val.length := by rw [← edges',List.length_map]
  refine ⟨added_.fits,added_.inside,⟨cs ++ rest,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [added_.edges,List.map_append,edges,edges',List.flatten_append]
  · simp only [join,after,List.tail_cons,List.map_append,← rows,← rows'.2,List.append_assoc]
  · rw [List.length_append,count,count',added_.next]; omega
  · intro k n low at_
    by_cases old : k < w.offsets.next.val
    · rw [added_.before k old] at at_
      rw [List.take_append_of_le_length (by omega)]
      exact starts k n old at_
    · rw [added_.next] at low
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
      have there : c.starts.val[j]? = some c.starts.val[j] := List.getElem?_eq_getElem (by omega)
      have number := starts' j _ there
      rw [List.take_succ_cons,List.flatten_cons,List.nil_append] at number
      have few : (rest.take j).flatten.length ≤ c.edges.val.length := by
        rw [← size]
        conv_rhs => rw [← List.take_append_drop j rest,List.flatten_append,List.length_append]
        omega
      have room : w.edges.initialized.val + (c.starts.val[j]).val ≤ Std.Usize.max := by
        have := added_.filled
        have := added_.fits
        have := w'.edges.edges.property
        have := Nat.mod_le (rest.take j).flatten.length (2^32)
        omega
      obtain ⟨m,at',is⟩ := added_.after j _ there room
      obtain rfl := Option.some.inj (at'.symm.trans at_)
      have cut : (cs ++ rest).take (w.offsets.next.val + j + 1) = cs ++ rest.take j := by
        have : w.offsets.next.val + j + 1 = cs.length + j := by omega
        rw [this,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
      rw [is,number,cut,List.flatten_append,List.length_append,total]
      omega
  · simp only [join,after,added_.referenced,h1,k1]
  · simp only [join,after,added_.collectable,h2,k2]
  · simp only [join,after,added_.pinned,h3,k3,List.map_append]
    ext n; simp
  · simp only [join,after,added_.fdes,h4,k4,List.map_append]

/-- **The tables after a chunk are those of a serial scan up to its end**, if they were before. -/
theorem chunk_replayed {obj : bald_input_types.ObjectFile} (sound : Sound obj) {mid stop : Std.Usize} (less : mid.val < stop.val) (small : stop.val ≤ 2^32)
    (under : ∀ si : Std.Usize, si.val < stop.val → Under (σ := σ) obj si) {x : List (Set Nat) × Findings} (before : Scanned obj mid.val 0 ([],none_) x)
    (covered : AllCovered obj x.1 x.2) {w w' : Writers} {b} (fills : Fills w x) {c : Chunk} (scan : scan_chunk obj ⟨mid,stop⟩ = ok (.Ok c))
    (run : bald_gc_pre.replay c w = ok (w',b)) :
    ∃ y, Scanned obj stop.val 0 ([],none_) y ∧ AllCovered obj y.1 y.2 ∧ Fills w' y := by
  obtain ⟨rows,f,scanned,holds,covers⟩ := chunk_exact sound mid stop small under scan
  obtain ⟨joined,head⟩ := scanned_join less before scanned
  exact ⟨_,joined,covered_join covered covers,fills_join fills holds head (replay_exact c w fills.edges fills.offsets _ run)⟩

/-- The chunks of a parallel scan, which `file_pre` replays in order. Each starts where the one before ends. -/
inductive Replayed (obj : bald_input_types.ObjectFile (σ := σ)) : Std.Usize → Writers → Std.Usize → Writers → Prop
  | done {at_ w} : Replayed obj at_ w at_ w
  | step {mid next stop w w1 w' c b} : mid.val < next.val → scan_chunk obj ⟨mid,next⟩ = ok (.Ok c) → bald_gc_pre.replay c w = ok (w1,b) →
      Replayed obj next w1 stop w' → Replayed obj mid w stop w'

private theorem Replayed.le {obj : bald_input_types.ObjectFile} {mid stop : Std.Usize} {w w' : Writers} (h : Replayed (σ := σ) obj mid w stop w') :
    mid.val ≤ stop.val := by
  induction h with
  | done => exact le_rfl
  | step less _ _ _ ih => omega

/-- **A parallel scan of a file leaves the tables of a serial one**: `file_exact` says the same of `scan_sections`. -/
theorem parallel_exact {obj : bald_input_types.ObjectFile} (sound : Sound obj) {start stop : Std.Usize} (zero : start.val = 0) (small : stop.val ≤ 2^32)
    (under : ∀ si : Std.Usize, si.val < stop.val → Under (σ := σ) obj si) {w w' : Writers} (fresh : Fresh w) (chunks : Replayed (σ := σ) obj start w stop w') :
    ∃ rows f, Scanned obj stop.val 0 ([],none_) (rows,f) ∧ Fills w' (rows,f) ∧ AllCovered obj rows f := by
  suffices ∀ {mid : Std.Usize} {w : Writers} {x}, Replayed (σ := σ) obj mid w stop w' → Scanned obj mid.val 0 ([],none_) x → AllCovered obj x.1 x.2 → Fills w x →
      ∃ rows f, Scanned obj stop.val 0 ([],none_) (rows,f) ∧ Fills w' (rows,f) ∧ AllCovered obj rows f from
    this chunks (.done (by omega)) (fun E mem k n _ _ there => by
      have : E = ∅ := by simpa [none_] using mem
      rw [this] at there
      exact absurd there (Set.notMem_empty n)) fresh.fills
  clear chunks fresh zero
  intro mid w x chunks scanned covered fills
  induction chunks generalizing x with
  | done => exact ⟨x.1,x.2,scanned,fills,covered⟩
  | step less scan run rest ih =>
    have := rest.le
    obtain ⟨y,scanned,covered,fills⟩ := chunk_replayed sound less (by omega) (fun si low => under si (by omega)) scanned covered fills scan run
    exact ih small under scanned covered fills

#print axioms scanned_join
#print axioms chunk_replayed
#print axioms parallel_exact
end ReplayTables
