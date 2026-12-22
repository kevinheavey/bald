import LinkReferenceStore

/-! Incremental materialization of an ELF write plan. Compare whole
fields at their **new file coordinates**. Also clear nonzero bytes
where an old contribution or header has turned into padding. No old
directory, input identity or trusted baseline is required. -/
namespace LinkDelta
open Relr Relr.Elf Relr.Store LinkReference

def resize (b : ByteArray) (n : Nat) :=
  if n = b.size then b
  else if n < b.size then b.extract 0 n
  else b ++ Cell.zero (n - b.size)

@[simp] theorem size_resize (b : ByteArray) (n : Nat) : (resize b n).size = n := by
  unfold resize
  split
  · omega
  split <;> simp only [ByteArray.size_append,ByteArray.size_extract,Cell.size_zero] <;> omega

def Apart (x y : Write) := stop x ≤ y.offset ∨ stop y ≤ x.offset

def Fits (n : Nat) (ws : List Write) :=
  ∀ w ∈ ws, stop w ≤ n ∧ ∀ x ∈ w.bytes, x < 256

def changed (f : File) (ws : List Write) :=
  ws.filter fun w => read f w.offset w.bytes.length != w.bytes

private theorem same (f : File) (w : Write)
    (ok : read f w.offset w.bytes.length = w.bytes) : applyWrite f w = f := by
  funext p
  by_cases inside : w.offset ≤ p ∧ p < w.offset + w.bytes.length
  · have h : p - w.offset < (read f w.offset w.bytes.length).length := by
      rw [read_length]
      omega
    have eq := congrArg (fun xs : List Nat => xs[p-w.offset]?) ok
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega),Option.some.injEq] at eq
    rw [Relr.Store.changed _ _ _ inside,← eq,read_at,Nat.add_sub_of_le inside.1]
  · exact unchanged _ _ _ (by omega)

/-- Each skip compares with the original file. Earlier retained writes
cannot invalidate a successful comparison for a subsequent field. -/
theorem selective (f : File) {ws : List Write} (apart : ws.Pairwise Apart) :
    queue f (changed f ws) = queue f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    rw [List.pairwise_cons] at apart
    rw [changed,List.filter_cons,queue_cons]
    split
    · have stable : changed f ws = changed (applyWrite f w) ws := by
        apply List.filter_congr
        intro x hx
        rw [read_disjoint _ _ _ _ (apart.1 x hx)]
      rw [queue_cons,← changed,stable,ih _ apart.2]
    · rename_i skip
      have eq : read f w.offset w.bytes.length = w.bytes := by simpa using skip
      rw [same _ _ eq]
      exact ih _ apart.2

private def nonzero (f : File) : Nat → Nat → List Nat → List Nat
  | _, 0, acc => acc
  | p, len+1, acc => nonzero f (p+1) len (if f p = 0 then acc else p :: acc)

private theorem nonzero_mem (f : File) (i lo len : Nat) (acc : List Nat) :
    i ∈ nonzero f lo len acc ↔ i ∈ acc ∨ (lo ≤ i ∧ i < lo+len ∧ f i ≠ 0) := by
  induction len generalizing lo acc with
  | zero => simp [nonzero]; omega
  | succ len ih =>
    rw [nonzero,ih]
    by_cases h : i = lo
    · subst i
      split <;> simp_all
    · have next : lo+1 ≤ i ↔ lo ≤ i := by omega
      have endPos : lo+1+len = lo+len.succ := by omega
      split <;> simp [h,next,endPos]

/-- Sweep the complement of the new contributions. The accumulator
keeps the scan tail recursive even for large aligned gaps. -/
private def gaps (f : File) (n : Nat) : List Write → Nat → List Nat → List Nat
  | [], lo, acc => nonzero f lo (n-lo) acc
  | w::ws, lo, acc =>
    gaps f n ws (max lo (stop w)) (nonzero f lo (w.offset-lo) acc)

private theorem gaps_mem (f : File) (n i lo : Nat) (acc : List Nat) (ws : List Write)
    (sorted : ws.Pairwise fun x y => x.offset ≤ y.offset) (fits : Fits n ws) :
    i ∈ gaps f n ws lo acc ↔ i ∈ acc ∨
      (lo ≤ i ∧ i < n ∧ f i ≠ 0 ∧ ∀ w ∈ ws, i < w.offset ∨ stop w ≤ i) := by
  induction ws generalizing lo acc with
  | nil =>
    rw [gaps,nonzero_mem]
    simp only [List.not_mem_nil,false_implies,implies_true,and_true]
    apply or_congr_right
    by_cases h : lo ≤ i
    · have e : i < lo + (n-lo) ↔ i < n := by omega
      rw [e]
    · simp [h]
  | cons w ws ih =>
    rw [List.pairwise_cons] at sorted
    rw [gaps,ih _ _ sorted.2 (fun x m => fits x (List.mem_cons_of_mem _ m)),nonzero_mem,
      List.forall_mem_cons]
    have bound := (fits w (by simp)).1
    have h : w.offset ≤ stop w := Nat.le_add_right _ _
    constructor
    · rintro ((m|⟨l,u,non⟩)|⟨l,u,non,rest⟩)
      · exact .inl m
      · exact .inr ⟨l,by omega,non,.inl (by omega),
          fun x m => .inl (Nat.lt_of_lt_of_le (by omega) (sorted.1 x m))⟩
      · exact .inr ⟨by omega,u,non,.inr (by omega),rest⟩
    · rintro (m|⟨l,u,non,(left|right),rest⟩)
      · exact .inl (.inl m)
      · exact .inl (.inr ⟨l,by omega,non⟩)
      · exact .inr ⟨by omega,u,non,rest⟩

def erase (f : File) (n : Nat) (ws : List Write) :=
  gaps f n (ws.mergeSort (fun x y => x.offset ≤ y.offset)) 0 []

theorem erase_mem {f : File} {n i : Nat} {ws : List Write} (fits : Fits n ws) :
    i ∈ erase f n ws ↔ i < n ∧ f i ≠ 0 ∧ events i ws = [] := by
  let le (x y : Write) := decide (x.offset ≤ y.offset)
  have perm := List.mergeSort_perm ws le
  have sorted := List.pairwise_mergeSort (le := le)
    (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp [le,Nat.le_total]) ws
  simp only [le,decide_eq_true_eq] at sorted
  rw [erase,gaps_mem _ _ _ _ _ _ sorted (fun w m => fits w (perm.mem_iff.mp m))]
  simp only [List.not_mem_nil,false_or,Nat.zero_le,true_and,events,List.filterMap_eq_nil_iff,miss]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h w m => h w (perm.mem_iff.mpr m),fun h w m => h w (perm.mem_iff.mp m)⟩

def zero (p : Nat) : Write := ⟨p,[0]⟩

private theorem cleared (f : File) (ps : List Nat) (p : Nat) :
    queue f (ps.map zero) p = if p ∈ ps then 0 else f p := by
  induction ps generalizing f with
  | nil => simp
  | cons q ps ih =>
    rw [List.map_cons,queue_cons,ih]
    simp only [List.mem_cons]
    by_cases h : p = q
    · subst q
      simp [zero,applyWrite]
    · have far : p < (zero q).offset ∨ (zero q).offset + (zero q).bytes.length ≤ p := by
        simp only [zero,List.length_cons,List.length_nil]; omega
      simp only [unchanged _ _ _ far,h,false_or]

def delta (b : ByteArray) (ws : List Write) : List Write :=
  changed (bytes b) ws ++ (erase (bytes b) b.size ws).map zero

theorem delta_fits {b : ByteArray} {ws : List Write} (fits : Fits b.size ws) :
    Fits b.size (delta b ws) := by
  intro w m
  rcases List.mem_append.mp m with h | h
  · exact fits w (List.mem_filter.mp h).1
  · obtain ⟨p,stale,rfl⟩ := List.mem_map.mp h
    have bound := ((erase_mem fits).mp stale).1
    simp [zero,stop]
    exact bound

theorem effect {b : ByteArray} {ws : List Write}
    (apart : ws.Pairwise Apart) (fits : Fits b.size ws) (i : Nat) (inside : i < b.size) :
    queue (bytes b) (delta b ws) i = queue (bytes (Cell.zero b.size)) ws i := by
  rw [delta,queue_append,cleared,selective _ apart,last_byte,last_byte]
  simp only [erase_mem fits]
  have z : bytes (Cell.zero b.size) i = 0 := by
    rw [bytes,dite_eq_left (by simpa using inside)]
    simp [ByteArray.get,Cell.zero]
  rw [z]
  cases h : (events i ws).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp h]
    by_cases e : bytes b i = 0 <;> simp [inside,e]
  | some x =>
    have ne : events i ws ≠ [] := fun eq => by rw [eq] at h; contradiction
    simp [ne]

structure Patch where
  size : Nat
  writes : List Write

def Patch.run (p : Patch) (old : ByteArray) : Option ByteArray :=
  ByteStore.batch (resize old p.size) p.writes

def patch (old : ByteArray) (n : Nat) (ws : List Write) : Patch :=
  ⟨n,delta (resize old n) ws⟩

/-- Byte-array equality, including headers, alignment holes and the end
of file. This result has no premise on the previous output. -/
theorem patch_exact (old : ByteArray) {n : Nat} {ws : List Write}
    (apart : ws.Pairwise Apart) (fits : Fits n ws) :
    (patch old n ws).run old = ByteStore.batch (Cell.zero n) ws := by
  let b := resize old n
  have size : b.size = n := size_resize _ _
  have valid : Fits b.size ws := size.symm ▸ fits
  obtain ⟨left,a⟩ := ByteStore.batchTotal b (delta b ws) (delta_fits valid)
  obtain ⟨right,c⟩ := ByteStore.batchTotal (Cell.zero n) ws (by rw [Cell.size_zero]; exact fits)
  obtain ⟨l,first⟩ := ByteStore.batchExact _ _ _ a
  obtain ⟨r,last⟩ := ByteStore.batchExact _ _ _ c
  change ByteStore.batch b (delta b ws) = _
  rw [a,c]
  apply congrArg some
  rw [Cell.size_zero] at r
  refine ByteArray.ext_getElem (l.trans (size.trans r.symm)) fun i hi hi' => ?_
  have eq := effect apart valid i (l ▸ hi)
  rw [← first,size,← last] at eq
  exact UInt8.toNat_inj.mp (by simpa only [bytes,dite_eq_left hi,dite_eq_left hi'] using! eq)

private theorem written (f : File) {ws : List Write} (apart : ws.Pairwise Apart) :
    ∀ w ∈ ws, read (queue f ws) w.offset w.bytes.length = w.bytes := by
  induction ws generalizing f with
  | nil => simp
  | cons w ws ih =>
    rw [List.pairwise_cons] at apart
    rw [queue_cons,List.forall_mem_cons]
    exact ⟨(read_frame _ _ _ _ (fun x m => (apart.1 x m).symm)).trans (read_write ..),
      ih _ apart.2⟩

/-- A null plan after resizing is both sufficient and necessary for
the previous bytes to already be the complete fresh output. -/
theorem null_iff {b : ByteArray} {ws : List Write}
    (apart : ws.Pairwise Apart) (fits : Fits b.size ws) :
    delta b ws = [] ↔ ByteStore.batch (Cell.zero b.size) ws = some b := by
  constructor
  · intro empty
    rw [← patch_exact b apart fits,patch,Patch.run,resize,ite_eq_left rfl,empty]
    rfl
  · intro ok
    have h := (ByteStore.batchExact _ _ _ ok).2
    rw [delta,List.append_eq_nil_iff,List.map_eq_nil_iff]
    constructor
    · apply List.filter_eq_nil_iff.mpr
      intro w m
      simp [h,written _ apart w m]
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro i mem
      obtain ⟨inside,non,empty⟩ := (erase_mem fits).mp mem
      apply non
      rw [h,last_byte,empty]
      simp only [List.getLast?_nil,Option.getD_none]
      rw [bytes,dite_eq_left (by simpa using inside)]
      simp [ByteArray.get,Cell.zero]

theorem patch_null (old : ByteArray) {n : Nat} {ws : List Write}
    (apart : ws.Pairwise Apart) (fits : Fits n ws) :
    (patch old n ws).writes = [] ↔ ByteStore.batch (Cell.zero n) ws = some (resize old n) := by
  change delta (resize old n) ws = [] ↔ _
  rw [null_iff apart (by rw [size_resize]; exact fits),size_resize]

end LinkDelta
