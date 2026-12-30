import CoreLinkCodec
import MachoLinkRuntimeCompact

/-! The records in `__eh_frame`, read as libunwind reads them
(`CFI_Parser::findFDE`). The unwind program inside a record is copied
from the input, so it is reported here and not interpreted. -/
namespace MachoLink.Runtime.Frames
open CoreLink Relr.Elf

/-- What a CIE tells about its functions. -/
structure Common where
  /-- Encodings of code addresses and of exception table addresses. -/
  pointer : Nat
  lsda : Nat
  personality : Option Nat
  augmented : Bool
  /-- The alignment factors, the return address register and the first
  instructions, which start the program of each function. -/
  program : ByteArray
  deriving Inhabited, DecidableEq

structure Frame where
  start : Nat
  stop : Nat
  personality : Option Nat
  lsda : Option Nat
  program : ByteArray
  deriving Inhabited, DecidableEq

/-- A record and its offset. It is none for a CIE. -/
structure Record where
  offset : Nat
  frame : Option Frame
  deriving Inhabited, DecidableEq

/-- An unsigned number and the position after it. -/
def leb (b : ByteArray) (stop p : Nat) : Result (Nat × Nat) := (getUnsigned 64).within stop b p

/-- The size of a pointer by the low half of its encoding. -/
def width : Nat → Result Nat
  | 0 | 4 | 12 => .ok 8
  | 3 | 11 => .ok 4
  | 2 | 10 => .ok 2
  | _ => .error "unsupported unwind pointer encoding"

/-- Read the value at file position `p`, which is loaded at `at_`. The
flag for an indirect pointer is left to the caller. -/
def value (b : ByteArray) (encoding p at_ stop : Nat) : Result (Nat × Nat) := do
  let n ← width (encoding%16)
  require (p+n ≤ stop) "truncated unwind pointer"
  let raw := number b p n
  let raw := if encoding%16 ≥ 8 && raw ≥ 2^(8*n-1) then raw+2^64-2^(8*n) else raw
  match encoding/16%8 with
  | 0 => return (raw%2^64,p+n)
  | 1 => return ((raw+at_)%2^64,p+n)
  | _ => throw "unsupported unwind pointer base"

/-- What one letter of a CIE's augmentation says, and the position after
its data, which ends at `last`. -/
def letter (b : ByteArray) (t : Table) (last : Nat) (s : Common × Nat) (c : Char) : Result (Common × Nat) := do
  let (out,q) := s
  match c with
  | 'R' => require (q < last) "truncated CIE"; return ({out with pointer := (b.get! q).toNat},q+1)
  | 'L' => require (q < last) "truncated CIE"; return ({out with lsda := (b.get! q).toNat},q+1)
  | 'P' =>
    require (q < last) "truncated CIE"
    let encoding := (b.get! q).toNat
    require (encoding/128 == 1) "personality function without a pointer to it"
    let (v,next) ← value b encoding (q+1) (t.address+(q+1-t.offset)) last
    return ({out with personality := some v},next)
  | 'S' | 'B' | 'G' => return s
  | _ => throw "unsupported CIE augmentation"

/-- The position after the return address register, which is one byte in
version 1. -/
def register (b : ByteArray) (version : UInt8) (stop p : Nat) : Result Nat :=
  if version == 1 then .ok (p+1) else (·.2) <$> leb b stop p

def common (b : ByteArray) (t : Table) (p stop : Nat) : Result Common := do
  let version := b.get! p
  require (p < stop && (version == 1 || version == 3)) "unsupported CIE version"
  let letters := (text b (p+1) (stop-p-1)).toList
  let factors := p+letters.length+2
  require (factors ≤ stop) "truncated CIE"
  -- The alignment factors of code and data, and the return address register.
  let (_,q) ← leb b stop factors
  let (_,q) ← (getSigned 64).within stop b q
  let q ← register b version stop q
  if letters.isEmpty then return ⟨0,255,none,false,b.extract factors stop⟩
  require (letters.head? == some 'z') "unsupported CIE augmentation"
  let (n,start) ← leb b stop q
  let last := start+n
  require (last ≤ stop) "CIE augmentation outside its record"
  let (out,_) ← letters.tail.foldlM (letter b t last) (⟨0,255,none,true,.empty⟩,start)
  return {out with program := b.extract factors (start-1) ++ b.extract last stop}

def frame (b : ByteArray) (t : Table) (c : Common) (p stop : Nat) : Result Frame := do
  let (start,q) ← value b c.pointer p (t.address+(p-t.offset)) stop
  let (size,q) ← value b (c.pointer%16%8) q 0 stop
  require (0 < size && start+size ≤ 2^64) "invalid code range in __eh_frame"
  if !c.augmented then return ⟨start,start+size,c.personality,none,c.program ++ b.extract q stop⟩
  let (n,q) ← leb b stop q
  require (q+n ≤ stop) "FDE augmentation outside its record"
  let program := c.program ++ b.extract (q+n) stop
  if c.lsda == 255 then return ⟨start,start+size,c.personality,none,program⟩
  let (raw,_) ← value b (c.lsda%16) q 0 (q+n)
  if raw == 0 then return ⟨start,start+size,c.personality,none,program⟩
  require (c.lsda < 128) "indirect exception table address"
  let (lsda,_) ← value b c.lsda q (t.address+(q-t.offset)) (q+n)
  return ⟨start,start+size,c.personality,some lsda,program⟩

/-- The CIEs read so far, by position. -/
abbrev Commons := List (Nat × Common)

/-- The record that starts at `p` and ends at `next`. -/
def record (b : ByteArray) (t : Table) (commons : Commons) (p next : Nat) : Result (Option Frame × Commons) := do
  let id := number b (p+4) 4
  if id == 0 then return (none,(p,← common b t (p+8) next) :: commons)
  let some c := if id ≤ p+4 then commons.lookup (p+4-id) else none | throw "FDE without a CIE"
  return (some (← frame b t c (p+8) next),commons)

/-- Read on from `p`, after the records in `out`. -/
def walk (b : ByteArray) (t : Table) (stop p : Nat) (commons : Commons) (out : Array Record) :
    Result (Array Record) :=
  if p < stop then
    if p+4 ≤ stop then
      let n := number b p 4
      if n = 0 then do
        require ((List.range (stop-p)).all fun i => b.get! (p+i) == 0) "records after the end of __eh_frame"
        return out
      else if 4 < n ∧ n < 0xfffffff0 ∧ p+4+n ≤ stop then
        match record b t commons p (p+4+n) with
        | .ok (f,commons) => walk b t stop (p+4+n) commons (out.push ⟨p-t.offset,f⟩)
        | .error e => .error e
      else .error "invalid __eh_frame record"
    else .error "truncated __eh_frame record"
  else .ok out
termination_by stop-p

/-- Every record up to the terminator, or the end of the section. -/
def read (b : ByteArray) (t : Table) : Result (List Record) :=
  Array.toList <$> walk b t (t.offset+t.size) t.offset [] #[]

def Frame.covers (f : Frame) (pc : Nat) : Bool := f.start ≤ pc && pc < f.stop

def Record.covers (r : Record) (pc : Nat) : Bool := r.frame.any (·.covers pc)

/-- The first record that covers an address. -/
def scan (rs : List Record) (pc : Nat) : Option Frame := (rs.find? (·.covers pc)).bind (·.frame)

/-- libunwind starts at the offset in the compact row, which must be the
start of a record. Without an offset, or if that fails, it reads every record. -/
def lookup (rs : List Record) (hint pc : Nat) : Option Frame :=
  if hint = 0 then scan rs pc
  else match rs.dropWhile fun r => decide (r.offset < hint) with
  | [] => none
  | r :: rest => if r.offset = hint then (scan (r :: rest) pc).or (scan rs pc) else none

/-- Frames that cover the same address are the same. Folding functions can leave copies. -/
def Disjoint (rs : List Record) : Prop :=
  ∀ f, some f ∈ rs.map (·.frame) → ∀ g, some g ∈ rs.map (·.frame) → ∀ pc,
    f.covers pc = true → g.covers pc = true → f = g

private theorem scan_mem {rs : List Record} {pc : Nat} {f : Frame} (h : scan rs pc = some f) :
    some f ∈ rs.map (·.frame) ∧ f.covers pc = true := by
  simp only [scan,Option.bind_eq_some_iff] at h
  obtain ⟨r,found,eq⟩ := h
  have hit := List.find?_some found
  simp only [Record.covers,eq,Option.any_some] at hit
  exact ⟨List.mem_map.mpr ⟨r,List.mem_of_find?_eq_some found,eq⟩,hit⟩

theorem Disjoint.scan {rs : List Record} (d : Disjoint rs) {f : Frame} (mem : some f ∈ rs.map (·.frame))
    {pc : Nat} (hit : f.covers pc = true) : scan rs pc = some f := by
  cases h : Frames.scan rs pc with
  | some g =>
    obtain ⟨mem',hit'⟩ := scan_mem h
    rw [d f mem g mem' pc hit hit']
  | none =>
    obtain ⟨r,inside,eq⟩ := List.mem_map.mp mem
    simp only [Frames.scan] at h
    cases found : rs.find? (·.covers pc) with
    | none =>
      have := List.find?_eq_none.mp found r inside
      simp [Record.covers,eq,hit] at this
    | some s =>
      have hit' := List.find?_some found
      rw [found] at h
      simp only [Option.bind_some] at h
      simp [Record.covers,h] at hit'

theorem lookup_mem {rs : List Record} {hint pc : Nat} {f : Frame} (h : lookup rs hint pc = some f) :
    some f ∈ rs.map (·.frame) ∧ f.covers pc = true := by
  unfold lookup at h
  split at h
  · exact scan_mem h
  · split at h
    · cases h
    · rename_i r rest eq
      split at h
      · rcases Option.or_eq_some_iff.mp h with h | ⟨_,h⟩
        · obtain ⟨mem,hit⟩ := scan_mem h
          obtain ⟨s,inside,frame⟩ := List.mem_map.mp mem
          have sub : (rs.dropWhile fun r => decide (r.offset < hint)).Sublist rs := List.dropWhile_sublist _
          exact ⟨List.mem_map.mpr ⟨s,sub.subset (eq ▸ inside),frame⟩,hit⟩
        · exact scan_mem h
      · cases h

/-- If a hint works for one address of a function, it works for all of them. -/
theorem Disjoint.lookup {rs : List Record} (d : Disjoint rs) {hint first pc : Nat} {f : Frame}
    (h : lookup rs hint first = some f) (hit : f.covers pc = true) : lookup rs hint pc = some f := by
  have h' := h
  have all := d.scan (lookup_mem h).1 hit
  unfold Frames.lookup at h ⊢
  split at h
  · rw [ite_eq_left (by assumption)]; exact all
  · rw [ite_eq_right (by assumption)]
    split at h
    · cases h
    · rename_i r rest eq
      split at h
      next same =>
        rw [ite_eq_left same,all]
        cases part : Frames.scan (r :: rest) pc with
        | none => rfl
        | some g =>
          obtain ⟨mem,hit'⟩ := scan_mem part
          obtain ⟨s,inside,frame⟩ := List.mem_map.mp mem
          have sub : (rs.dropWhile fun r => decide (r.offset < hint)).Sublist rs := List.dropWhile_sublist _
          rw [d f (lookup_mem h').1 g (List.mem_map.mpr ⟨s,sub.subset (eq ▸ inside),frame⟩) pc hit hit']
          rfl
      · cases h

/-- Each frame ends before the next one starts. -/
def apart : List Frame → Bool
  | a :: b :: rest => a.start < a.stop && a.stop ≤ b.start && apart (b :: rest)
  | _ => true

private theorem apart_pairwise : ∀ fs, apart fs = true → fs.Pairwise fun a b => a.stop ≤ b.start
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [apart,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := apart_pairwise (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨fun c mem => ?_,tail⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.1.2
    · have := (List.pairwise_cons.mp tail).1 c mem
      match rest, h.2 with
      | _ :: _, g =>
        simp only [apart,Bool.and_eq_true,decide_eq_true_eq] at g
        omega

/-- Drop copies of the frame before. -/
def unique : List Frame → List Frame
  | a :: b :: rest => if a = b then unique (b :: rest) else a :: unique (b :: rest)
  | fs => fs

theorem mem_unique {f : Frame} : ∀ fs, f ∈ fs → f ∈ unique fs
  | [], h => h
  | [_], h => h
  | a :: b :: rest, h => by
    unfold unique
    split
    · rename_i eq
      rcases List.mem_cons.mp h with rfl | h
      · exact mem_unique (b :: rest) (eq ▸ List.mem_cons_self)
      · exact mem_unique (b :: rest) h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_unique (b :: rest) h)

theorem unique_mem {f : Frame} : ∀ fs, f ∈ unique fs → f ∈ fs
  | [], h => h
  | [_], h => h
  | a :: b :: rest, h => by
    unfold unique at h
    split at h
    · exact List.mem_cons_of_mem _ (unique_mem (b :: rest) h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (unique_mem (b :: rest) h)

/-- The different frames in order. -/
def sorted (rs : List Record) : List Frame :=
  unique ((rs.filterMap (·.frame)).mergeSort fun a b => a.start ≤ b.start)

theorem mem_sorted {rs : List Record} {f : Frame} (h : some f ∈ rs.map (·.frame)) : f ∈ sorted rs := by
  obtain ⟨r,inside,eq⟩ := List.mem_map.mp h
  exact mem_unique _ (List.mem_mergeSort.mpr (List.mem_filterMap.mpr ⟨r,inside,eq⟩))

theorem sorted_mem {rs : List Record} {f : Frame} (h : f ∈ sorted rs) : some f ∈ rs.map (·.frame) := by
  obtain ⟨r,inside,eq⟩ := List.mem_filterMap.mp (List.mem_mergeSort.mp (unique_mem _ h))
  exact List.mem_map.mpr ⟨r,inside,eq⟩

theorem disjoint {rs : List Record} (h : apart (sorted rs) = true) : Disjoint rs := by
  intro f hf g hg pc a b
  simp only [Frame.covers,Bool.and_eq_true,decide_eq_true_eq] at a b
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (mem_sorted hf)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (mem_sorted hg)
  have order := List.pairwise_iff_getElem.mp (apart_pairwise _ h)
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · have := order i j hi hj lt; omega
  · rfl
  · have := order j i hj hi gt; omega

private theorem dropWhile_at {hint : Nat} : ∀ (rs : List Record) (i : Nat) (lt : i < rs.length),
    (rs.map (·.offset)).Pairwise (· < ·) → rs[i].offset = hint →
    rs.dropWhile (fun r => decide (r.offset < hint)) = rs[i] :: rs.drop (i+1)
  | r :: rs, 0, _, _, eq => by
    simp only [List.getElem_cons_zero] at eq
    simp [eq]
  | r :: rs, i+1, lt, order, eq => by
    have lt : i < rs.length := by simpa using lt
    simp only [List.map_cons,List.pairwise_cons] at order
    simp only [List.getElem_cons_succ] at eq
    have before := order.1 rs[i].offset (List.mem_map.mpr ⟨_,List.getElem_mem _,rfl⟩)
    rw [eq] at before
    simp only [List.dropWhile_cons,before,decide_true,↓reduceIte,List.getElem_cons_succ,List.drop_succ_cons]
    exact dropWhile_at rs i lt order.2 eq

/-- The records as arrays, for bisection. `lookup` reads the list from its
start, which takes too long to do for each function of a large program. -/
structure Finder (rs : List Record) where
  records : Array Record
  same : records.toList = rs
  order : (rs.map (·.offset)).Pairwise (· < ·)
  frames : Array Frame
  inside : ∀ f ∈ frames, some f ∈ rs.map (·.frame)

def Finder.new (rs : List Record) : Result (Finder rs) := do
  let ⟨order⟩ ← CoreLink.need (increasing (rs.map (·.offset)) = true) "records of __eh_frame are out of order"
  return ⟨rs.toArray,rfl,increasing_pairwise _ order,(sorted rs).toArray,
    fun _ mem => sorted_mem (List.mem_toArray.mp mem)⟩

/-- `lookup`, by bisection where that finds the frame. -/
def Finder.lookup {rs : List Record} (x : Finder rs) (d : Disjoint rs) (hint pc : Nat) :
    {o : Option Frame // Frames.lookup rs hint pc = o} :=
  if zero : hint = 0 then
    let n := x.frames.size
    let i := bisect (fun i => x.frames[i]!.start) pc (n-1) n 0 n
    if lt : i < n then
      if hit : x.frames[i].covers pc = true then
        ⟨some x.frames[i],by
          rw [Frames.lookup,ite_eq_left zero,d.scan (x.inside _ (Array.getElem_mem lt)) hit]⟩
      else ⟨_,rfl⟩
    else ⟨_,rfl⟩
  else match exact_ (fun i => x.records[i]!.offset) hint x.records.size 0 x.records.size with
  | none => ⟨_,rfl⟩
  | some i =>
    if found : ∃ lt : i < x.records.size, x.records[i].offset = hint then
      match eq : (x.records[i]'found.1).frame with
      | none => ⟨_,rfl⟩
      | some f =>
        if hit : f.covers pc = true then ⟨some f,by
          obtain ⟨records,rfl,order,_,_⟩ := x
          obtain ⟨lt,here⟩ := found
          have first := dropWhile_at records.toList i (by simpa using lt) order (by simpa using here)
          simp only [Array.getElem_toList] at first
          rw [Frames.lookup,ite_eq_right zero,first]
          simp [here,scan,Record.covers,eq,hit]⟩
        else ⟨_,rfl⟩
    else ⟨_,rfl⟩

private def Finder.upTo {rs : List Record} (x : Finder rs) (stop i : Nat) :
    List {f : Frame // some f ∈ rs.map (·.frame)} :=
  if lt : i < x.frames.size then
    if x.frames[i].start < stop then ⟨x.frames[i],x.inside _ (Array.getElem_mem lt)⟩ :: x.upTo stop (i+1) else []
  else []
termination_by x.frames.size-i

/-- The frames that start between two addresses, in order. -/
def Finder.between {rs : List Record} (x : Finder rs) (start stop : Nat) : List {f : Frame // some f ∈ rs.map (·.frame)} :=
  let n := x.frames.size
  (x.upTo stop (bisect (fun i => x.frames[i]!.start) start (n-1) n 0 n)).filter fun f => start < f.val.start

theorem unique_sublist : ∀ fs, (unique fs).Sublist fs
  | [] => .refl _
  | [_] => .refl _
  | a :: b :: rest => by
    unfold unique
    split
    · exact .cons _ (unique_sublist (b :: rest))
    · exact .cons_cons _ (unique_sublist (b :: rest))

theorem sorted_ascending (rs : List Record) : (sorted rs).Pairwise fun a b => a.start ≤ b.start := by
  refine List.Pairwise.sublist (unique_sublist _) ?_
  have := List.pairwise_mergeSort (le := fun a b : Frame => decide (a.start ≤ b.start))
    (fun a b c => by simp only [decide_eq_true_eq]; omega) (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega)
    (rs.filterMap (·.frame))
  exact this.imp fun h => of_decide_eq_true h

theorem Finder.new_frames {rs : List Record} {x : Finder rs} (h : Finder.new rs = .ok x) : x.frames = (sorted rs).toArray := by
  unfold Finder.new at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  cases h; rfl

private theorem Finder.upTo_has {rs : List Record} (x : Finder rs) {stop : Nat}
    (sorted : ∀ i j (hi : i < x.frames.size) (hj : j < x.frames.size), i ≤ j → x.frames[i].start ≤ x.frames[j].start) {j : Nat}
    (hj : j < x.frames.size) (below : x.frames[j].start < stop) : ∀ n i, x.frames.size-i = n → i ≤ j → ∃ g ∈ x.upTo stop i, g.val = x.frames[j] := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i size le
    have hi : i < x.frames.size := by omega
    unfold Finder.upTo
    have := sorted i j hi hj le
    simp only [hi,↓reduceDIte,show x.frames[i].start < stop by omega,↓reduceIte]
    by_cases here : i = j
    · subst here; exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨g,mem,is⟩ := ih (i+1) (by omega) (by omega)
      exact ⟨g,List.mem_cons_of_mem _ mem,is⟩

/-- No frame that starts between the two addresses is missing. -/
theorem Finder.between_has {rs : List Record} {x : Finder rs} (new : Finder.new rs = .ok x) {start stop : Nat} {g : Frame}
    (mem : some g ∈ rs.map (·.frame)) (low : start < g.start) (high : g.start < stop) : ∃ f ∈ x.between start stop, f.val = g := by
  have frames := x.new_frames new
  have sorted : ∀ i j (hi : i < x.frames.size) (hj : j < x.frames.size), i ≤ j → x.frames[i].start ≤ x.frames[j].start := by
    intro i j hi hj le
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · have := List.pairwise_iff_getElem.mp (sorted_ascending rs) i j (by simpa [frames] using hi) (by simpa [frames] using hj) lt
      simpa [frames] using this
    · exact Nat.le_refl _
  obtain ⟨j,hj,is⟩ := List.mem_iff_getElem.mp (mem_sorted mem)
  have hj : j < x.frames.size := by simpa [frames] using hj
  have is : x.frames[j] = g := by simpa [frames] using is
  have before : bisect (fun i => x.frames[i]!.start) start (x.frames.size-1) x.frames.size 0 x.frames.size ≤ j := by
    refine Nat.le_of_not_lt fun lt => ?_
    have := bisect_below (key := fun i => x.frames[i]!.start) (q := start) (last := x.frames.size-1) (fun i k le lt => by
        simpa [show i < x.frames.size by omega,show k < x.frames.size by omega] using sorted i k (by omega) (by omega) le)
      x.frames.size 0 x.frames.size (by omega) (by simp) j lt
    simp only [getElem!_pos x.frames j hj,is] at this
    omega
  obtain ⟨f,inside,same⟩ := x.upTo_has sorted hj (stop := stop) (by rw [is]; exact high) _ _ rfl before
  refine ⟨f,List.mem_filter.mpr ⟨inside,?_⟩,same.trans is⟩
  rw [same,is]; exact decide_eq_true low

end MachoLink.Runtime.Frames
