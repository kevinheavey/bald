import PeLinkTablesRead

/-! Write the export directory: what a DLL offers by number and by name. -/
namespace PeLink.Tables
open CoreLink Memory

def forwardName : ExportTarget → List UInt8
  | .address _ => []
  | .forward s => ended s

/-- The rows of the address table from the ordinal `next`, with zeros for
unused ordinals. Names of functions in other DLLs are written from `q`. -/
def functionValues : Nat → Nat → List Export → List Nat
  | _, _, [] => []
  | next, q, e :: r =>
    List.replicate (e.ordinal-next) 0 ++
      (match e.target with | .address rva => rva | .forward _ => q) ::
      functionValues (e.ordinal+1) (q+(forwardName e.target).length) r

/-- Every exported name with its position in the address table, in the
order that the loader's binary search needs. -/
def exportNames (base : Nat) (exports : List Export) : List (String × Nat) :=
  (exports.flatMap fun e => e.names.map (·,e.ordinal-base)).mergeSort fun x y => decide (x.1 ≤ y.1)

/-- The address of each name when they are written from `q`. -/
def nameValues : Nat → List String → List Nat
  | _, [] => []
  | q, s :: r => q :: nameValues (q+(ended s).length) r

/-- Put exports in the order that `writeExports` needs. -/
def arrangeExports (exports : List Export) : List Export :=
  (exports.map fun e => { e with names := e.names.mergeSort fun x y => decide (x ≤ y) }).mergeSort
    fun x y => decide (x.ordinal ≤ y.ordinal)

theorem arrangeExports_perm (exports : List Export) :
    (arrangeExports exports).Perm
      (exports.map fun e => { e with names := e.names.mergeSort fun x y => decide (x ≤ y) }) :=
  List.mergeSort_perm ..

private def exportBytes (address : Nat) (x : Exports) : Nat × List UInt8 :=
  let base := (x.exports.head?.map (·.ordinal)).getD 1
  let names := exportNames base x.exports
  let count := (functionValues base 0 x.exports).length
  let functionRows := address+40
  let nameRows := functionRows+4*count
  let indexRows := nameRows+4*names.length
  let library := indexRows+2*names.length
  let strings := library+(ended x.library).length
  let forwards := strings+(names.flatMap fun n => ended n.1).length
  (forwards,
    leBytes 12 0 ++ leBytes 4 library ++ leBytes 4 base ++ leBytes 4 count ++ leBytes 4 names.length
      ++ leBytes 4 functionRows ++ leBytes 4 nameRows ++ leBytes 4 indexRows
      ++ (functionValues base forwards x.exports).flatMap (leBytes 4)
      ++ (nameValues strings (names.map (·.1))).flatMap (leBytes 4)
      ++ names.flatMap (fun n => leBytes 2 n.2)
      ++ ended x.library ++ names.flatMap (fun n => ended n.1)
      ++ x.exports.flatMap fun e => forwardName e.target)

/-- Space for the directory, which does not depend on where it goes. -/
def exportSize (x : Exports) : Nat := (exportBytes 0 x).2.length

/-- Exports must be in order of ordinal and each one's names in order.
The first ordinal becomes the base. -/
def writeExports (address : Nat) (x : Exports) : Result Table := do
  let (_,bytes) := exportBytes address x
  let base := (x.exports.head?.map (·.ordinal)).getD 1
  require (address%4 = 0) "export directory is not aligned"
  require (writable x.library) s!"bad DLL name {x.library}"
  require (ordered (fun x y => decide (x.ordinal < y.ordinal)) x.exports) "exports are out of order"
  require (0 < address && address+bytes.length < 2^32) "export directory is out of range"
  each x.exports (fun e => e.ordinal < 65536) fun e => s!"bad export ordinal {e.ordinal}"
  each x.exports (fun e => e.names.all writable && ordered (fun x y => decide (x < y)) e.names)
    fun e => s!"bad names for export {e.ordinal}"
  -- The loader takes an address inside the directory for a name.
  each x.exports (fun e => match e.target with
    | .address rva => 0 < rva && rva < 2^32 && (rva < address || address+bytes.length ≤ rva)
    | .forward s => writable s) fun e => s!"bad target for export {e.ordinal}"
  require (ordered (fun x y => decide (x < y)) ((exportNames base x.exports).map (·.1)))
    "two exports have the same name"
  return ⟨(address,bytes.length),[.ofList address bytes]⟩

/-! ### Reading them back -/

theorem ordered_pairwise {test : α → α → Bool} {xs : List α}
    (trans : ∀ a b c, test a b = true → test b c = true → test a c = true)
    (h : ordered test xs = true) : xs.Pairwise (test · · = true) := by
  induction xs with
  | nil => simp
  | cons x r ih =>
    cases r with
    | nil => simp
    | cons y r =>
      simp only [ordered,Bool.and_eq_true] at h
      have rest := ih h.2
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_,rest⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1
      · exact trans _ _ _ h.1 ((List.pairwise_cons.mp rest).1 z hz)

private theorem grouped_get (count : Nat) (rows : List (String × Nat)) (i : Nat) (hi : i < count) :
    (grouped count rows).getD i [] = (rows.filter fun r => decide (r.2 = i)).map (·.1) := by
  have size : (grouped count rows).size = count := by
    induction rows with
    | nil => simp [grouped]
    | cons r rs ih => simpa [grouped] using ih
  induction rows with
  | nil => simp [grouped,hi]
  | cons r rs ih =>
    have size' : (grouped count rs).size = count := by simpa [grouped] using size
    have ih := ih size'
    simp only [Array.getD_eq_getD_getElem?] at ih ⊢
    show ((grouped count rs).modify r.2 (r.1 :: ·))[i]?.getD [] = _
    rw [Array.getElem?_modify]
    by_cases e : r.2 = i
    · subst e
      simp only [ite_true,List.filter_cons,decide_true,List.map_cons]
      rw [← ih]; simp [size',hi]
    · simp [e,ih]

private theorem names_of {base : Nat} {exports : List Export}
    (order : exports.Pairwise fun x y => x.ordinal < y.ordinal)
    (low : ∀ e ∈ exports, base ≤ e.ordinal)
    (sorted : ∀ e ∈ exports, e.names.Pairwise (· < ·))
    (all : ((exportNames base exports).map (·.1)).Pairwise (· < ·)) :
    ∀ e ∈ exports, ((exportNames base exports).filter
      fun r => decide (r.2 = e.ordinal-base)).map (·.1) = e.names := by
  intro e he
  have perm : (((exportNames base exports).filter fun r => decide (r.2 = e.ordinal-base)).map (·.1)).Perm
      e.names := by
    refine (((List.mergeSort_perm _ _).filter _).map _).trans (.of_eq ?_)
    clear all sorted
    induction exports with
    | nil => cases he
    | cons x r ih =>
      have ⟨first,rest⟩ := List.pairwise_cons.mp order
      simp only [List.flatMap_cons,List.filter_append,List.map_append]
      have other (ys : List Export) (h : ∀ y ∈ ys, y.ordinal-base ≠ e.ordinal-base) :
          (ys.flatMap fun e => e.names.map (·,e.ordinal-base)).filter
            (fun r => decide (r.2 = e.ordinal-base)) = [] := by
        simp only [List.filter_eq_nil_iff,List.mem_flatMap,List.mem_map,decide_eq_true_eq]
        rintro _ ⟨y,hy,s,_,rfl⟩
        exact h y hy
      rcases List.mem_cons.mp he with rfl | hr
      · rw [other r fun y hy => by
          have := first y hy; have := low e (by simp); have := low y (by simp [hy]); omega]
        simp [List.filter_map,Function.comp_def]
      · have := first e hr
        have lx := low x (by simp)
        have := other [x] (fun y hy => by simp at hy; subst hy; omega)
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at this
        rw [this]
        simpa using ih rest (fun y hy => low y (by simp [hy])) hr
  refine perm.eq_of_pairwise (le := (· < ·))
    (fun a b _ _ h1 h2 => absurd (Std.lt_trans h1 h2) Std.lt_irrefl) ?_ (sorted e he)
  exact all.sublist (List.filter_sublist.map _)

/-- What the address table says about each export. -/
private def valueOf (e : Export) (q : Nat) : Nat :=
  match e.target with | .address rva => rva | .forward _ => q

private theorem functions_read {m : Memory} {address size next q i base : Nat} {names : Array (List String)}
    {exports : List Export}
    (order : exports.Pairwise fun x y => x.ordinal < y.ordinal)
    (low : ∀ e ∈ exports, next ≤ e.ordinal) (at_ : base+i = next)
    (named : ∀ e ∈ exports, names.getD (e.ordinal-base) [] = e.names)
    (good : ∀ e ∈ exports, match e.target with
      | .address rva => 0 < rva ∧ (rva < address ∨ address+size ≤ rva)
      | .forward s => writable s = true)
    (inside : 0 < q ∧ address ≤ q ∧
      q+(exports.flatMap fun e => forwardName e.target).length ≤ address+size)
    (h : m.Holds q (exports.flatMap fun e => forwardName e.target)) :
    (((functionValues next q exports).zipIdx i).filter (fun r => decide (r.1 ≠ 0))).mapM
      (fun (r : Nat × Nat) => do
        return (⟨base+r.2,names.getD r.2 [],← m.exportTarget address size r.1⟩ : Export))
      = (.ok exports : Result (List Export)) := by
  induction exports generalizing next q i with
  | nil => rfl
  | cons e r ih =>
    have ⟨first,rest⟩ := List.pairwise_cons.mp order
    have le := low e (by simp)
    simp only [List.flatMap_cons,holds_append,List.length_append] at h inside
    have gap (n i : Nat) : ((List.replicate n 0).zipIdx i).filter (fun r => decide (r.1 ≠ 0)) = [] := by
      simp only [List.filter_eq_nil_iff,decide_eq_true_eq]
      rintro ⟨v,j⟩ hv
      have := List.fst_mem_of_mem_zipIdx hv
      simp only [List.mem_replicate] at this
      simp [this.2]
    have pos : base+(i+(e.ordinal-next)) = e.ordinal := by omega
    have index : i+(e.ordinal-next) = e.ordinal-base := by omega
    have tail := ih (next := e.ordinal+1) (q := q+(forwardName e.target).length)
      (i := i+(e.ordinal-next)+1) rest (fun y hy => first y hy) (by omega)
      (fun y hy => named y (by simp [hy])) (fun y hy => good y (by simp [hy])) (by omega) h.2
    have ne := named e (by simp)
    have ge := good e (by simp)
    have here : (valueOf e q ≠ 0) ∧ m.exportTarget address size (valueOf e q) = .ok e.target := by
      obtain ⟨ordinal,ns,target⟩ := e
      cases target with
      | address rva =>
        simp only at ge
        show rva ≠ 0 ∧ m.exportTarget address size rva = _
        unfold exportTarget
        exact ⟨by omega,by rw [ite_eq_right (by omega)]⟩
      | forward s =>
        have some : 0 < (forwardName (.forward s)).length := by simp [forwardName,ended]
        simp only at some inside
        show q ≠ 0 ∧ m.exportTarget address size q = _
        unfold exportTarget
        refine ⟨by omega,?_⟩
        rw [ite_eq_left (by omega),text_ended ge (by simpa [forwardName] using h.1)]; rfl
    have shape : functionValues next q (e :: r) = List.replicate (e.ordinal-next) 0 ++
        valueOf e q :: functionValues (e.ordinal+1) (q+(forwardName e.target).length) r := rfl
    rw [shape,List.zipIdx_append,List.filter_append,gap,List.nil_append,List.length_replicate,
      List.zipIdx_cons,List.filter_cons_of_pos (by simpa using here.1),List.mapM_cons]
    simp only [here.2,pos]
    rw [index] at tail ⊢
    simp only [bind,Except.bind,pure,Except.pure] at tail ⊢
    rw [tail,ne]

private theorem function_count (next q q' : Nat) (exports : List Export) :
    (functionValues next q exports).length = (functionValues next q' exports).length := by
  induction exports generalizing next q q' with
  | nil => rfl
  | cons e r ih =>
    simp only [functionValues,List.length_append,List.length_cons,
      ih _ _ (q'+(forwardName e.target).length)]

private theorem function_bound {next q limit : Nat} {exports : List Export} (positive : 0 < limit)
    (good : ∀ e ∈ exports, ∀ rva, e.target = .address rva → rva < limit)
    (inside : q+(exports.flatMap fun e => forwardName e.target).length < limit) :
    ∀ v ∈ functionValues next q exports, v < limit := by
  induction exports generalizing next q with
  | nil => simp [functionValues]
  | cons e r ih =>
    simp only [List.flatMap_cons,List.length_append] at inside
    intro v hv
    simp only [functionValues,List.mem_append,List.mem_replicate,List.mem_cons] at hv
    rcases hv with hv | hv | hv
    · omega
    · subst hv
      split
      · rename_i e'; exact good e (by simp) _ e'
      · omega
    · exact ih (fun e he => good e (by simp [he])) (by omega) v hv

private theorem index_bound {next q : Nat} {exports : List Export}
    (order : exports.Pairwise fun x y => x.ordinal < y.ordinal)
    (low : ∀ e ∈ exports, next ≤ e.ordinal) :
    ∀ e ∈ exports, e.ordinal-next < (functionValues next q exports).length := by
  induction exports generalizing next q with
  | nil => simp
  | cons x r ih =>
    have ⟨first,rest⟩ := List.pairwise_cons.mp order
    intro e he
    have := low x (by simp)
    simp only [functionValues,List.length_append,List.length_replicate,List.length_cons]
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have := ih (next := x.ordinal+1) (q := q+(forwardName x.target).length) rest (fun y hy => first y hy) e he
      have := first e he
      omega

private theorem names_read {m : Memory} {q a : Nat} {names : List String}
    (good : ∀ s ∈ names, writable s = true)
    (small : q+(names.flatMap ended).length < 2^32)
    (rows : m.Holds a ((nameValues q names).flatMap (leBytes 4)))
    (h : m.Holds q (names.flatMap ended)) :
    Memory.rows (fun p => do m.text (← m.number p 4)) 4 a names.length = .ok names := by
  induction names generalizing q a with
  | nil => rfl
  | cons s r ih =>
    simp only [nameValues,List.flatMap_cons,holds_append,List.length_append,leBytes_length] at rows h small
    have := ih (fun s hs => good s (by simp [hs])) (by omega) rows.2 h.2
    simp only [Memory.rows,bind,Except.bind] at this
    simp only [Memory.rows,List.length_cons,List.range'_succ,List.mapM_cons,
      number_leBytes rows.1 (by omega),text_ended (good s (by simp)) h.1,this,
      bind,Except.bind,pure,Except.pure]

private theorem nameValues_length (q : Nat) (names : List String) :
    (nameValues q names).length = names.length := by
  induction names generalizing q <;> simp_all [nameValues]

private theorem zip_parts (xs : List (α × β)) : (xs.map (·.1)).zip (xs.map (·.2)) = xs := by
  induction xs <;> simp_all

/-- Reading a written export directory gives back the DLL's name and its
exports. -/
theorem read_exports {address : Nat} {x : Exports} {t : Table} {m : Memory}
    (ok : writeExports address x = .ok t) (h : t.In m) :
    m.exports t.directory.1 t.directory.2 = .ok x := by
  simp only [writeExports,bind,Except.bind] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i library
  split at ok
  · cases ok
  rename_i order
  split at ok
  · cases ok
  rename_i range
  split at ok
  · cases ok
  rename_i ordinals
  split at ok
  · cases ok
  rename_i named
  split at ok
  · cases ok
  rename_i targets
  split at ok
  · cases ok
  rename_i distinct
  cases ok
  have library := require_ok.mp library
  have order := ordered_pairwise (fun a b c => by simp only [decide_eq_true_eq]; omega) (require_ok.mp order)
  have range := require_ok.mp range
  have ordinals := each_ok ordinals
  have named := each_ok named
  have targets := each_ok targets
  have sorted := require_ok.mp distinct
  have distinct := ordered_pairwise
    (fun a b c => by simp only [decide_eq_true_eq]; exact Std.lt_trans) sorted
  have h := Piece.ofList_in.mp (h _ List.mem_cons_self)
  obtain ⟨name,exports⟩ := x
  simp only [decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true] at order range ordinals named distinct
  generalize hb : (exports.head?.map (·.ordinal)).getD 1 = base at *
  have low : ∀ e ∈ exports, base ≤ e.ordinal := by
    intro e he
    cases exports with
    | nil => cases he
    | cons x r =>
      simp only [List.head?_cons,Option.map_some,Option.getD_some] at hb
      rcases List.mem_cons.mp he with rfl | he
      · omega
      · have := (List.pairwise_cons.mp order).1 e he; omega
  have base_small : base < 65537 := by
    cases exports with
    | nil => simp at hb; omega
    | cons x r =>
      have := ordinals x (by simp)
      simp only [List.head?_cons,Option.map_some,Option.getD_some] at hb; omega
  have sorted_names : ∀ e ∈ exports, e.names.Pairwise (· < ·) := fun e he => by
    simpa using ordered_pairwise
      (fun a b c => by simp only [decide_eq_true_eq]; exact Std.lt_trans) (named e he).2
  have names := names_of order low sorted_names distinct
  have member : ∀ n ∈ exportNames base exports, ∃ e ∈ exports, n.1 ∈ e.names ∧ n.2 = e.ordinal-base := by
    intro n hn
    have := (List.mergeSort_perm _ _).mem_iff.mp hn
    simp only [List.mem_flatMap,List.mem_map] at this
    obtain ⟨e,he,s,hs,rfl⟩ := this
    exact ⟨e,he,hs,rfl⟩
  simp only [exportBytes,hb] at h range targets ⊢
  have count (q : Nat) : (functionValues base q exports).length = (functionValues base 0 exports).length :=
    function_count ..
  have fields (q : Nat) : ((functionValues base q exports).flatMap (leBytes 4)).length
      = 4*(functionValues base 0 exports).length := by
    rw [flatMap_length (n := 4) (by simp),count]
  have addresses (q : Nat) : ((nameValues q ((exportNames base exports).map (·.1))).flatMap (leBytes 4)).length
      = 4*(exportNames base exports).length := by
    rw [flatMap_length (n := 4) (by simp),nameValues_length,List.length_map]
  have indices : ((exportNames base exports).flatMap fun n => leBytes 2 n.2).length
      = 2*(exportNames base exports).length := flatMap_length (by simp)
  simp only [holds_append,List.length_append,leBytes_length,fields,addresses,indices,
    Nat.reduceAdd,← Nat.add_assoc] at h range targets ⊢
  generalize hn : exportNames base exports = named' at *
  generalize hc : (functionValues base 0 exports).length = n at *
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩ := h
  have e1 := number_leBytes h1 (by omega)
  have e2 := number_leBytes h2 (by omega)
  have e3 := number_leBytes h3 (by omega)
  have e4 := number_leBytes h4 (by omega)
  have e5 := number_leBytes h5 (by omega)
  have e6 := number_leBytes h6 (by omega)
  have e7 := number_leBytes h7 (by omega)
  have own := text_ended library h11
  have places : ∀ r ∈ named', r.2 < n := by
    intro r hr
    obtain ⟨e,he,_,h⟩ := member r hr
    rw [h,← hc]; exact index_bound order low e he
  have values := rows_ok (read := (m.number · 4)) (stride := 4) (by simp) (fun v hv a h => number_leBytes h
    (function_bound (limit := 2^32) (by decide) (fun e he rva t => by
      have := targets e he; rw [t] at this
      simp only [Bool.and_eq_true,decide_eq_true_eq] at this; omega) (by omega) v hv)) h8
  have found := names_read (names := named'.map (·.1)) (fun s hs => by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    obtain ⟨e,he,h,_⟩ := member r hr
    exact (named e he).1 _ h) (by rw [List.flatMap_map]; omega) h9 (by rw [List.flatMap_map]; exact h12)
  have numbers := rows_ok (xs := named'.map (·.2)) (enc := leBytes 2) (read := (m.number · 2)) (stride := 2)
    (by simp) (fun v hv a h => number_leBytes h (by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
      obtain ⟨e,he,_,h⟩ := member r hr
      have := ordinals e he; omega)) (by rw [List.flatMap_map]; exact h10)
  rw [count] at values
  simp only [List.length_map] at found numbers
  have inside : ((named'.map (·.2)).all fun v => decide (v < n)) = true := by
    simpa using fun a b h => places (a,b) h
  have result := functions_read (m := m) (address := address) (next := base) (i := 0) (base := base)
    (names := grouped n named') (exports := exports)
    (size := 40+4*n+4*named'.length+2*named'.length+(ended name).length
      +(named'.flatMap fun n => ended n.1).length+(exports.flatMap fun e => forwardName e.target).length)
    order low rfl
    (fun e he => by rw [grouped_get _ _ _ (by rw [← hc]; exact index_bound order low e he)]; exact names e he)
    (fun e he => by
      have := targets e he
      split <;> rename_i t <;> rw [t] at this
      · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at this
        omega
      · exact this)
    ⟨by omega,by omega,by omega⟩ h13
  simp only [bind,Except.bind,pure,Except.pure] at found result
  simp only [Memory.exports,bind,Except.bind,e1,e2,e3,e4,e5,e6,e7,own,values,numbers,inside,found,
    sorted,zip_parts,require,ite_true,pure,Except.pure,result]

end PeLink.Tables
