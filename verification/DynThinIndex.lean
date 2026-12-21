import DynDirectory

/-! GNU archive maps use big-endian 32 or 64 bit header offsets even on
little-endian systems. Names form a separate NUL-delimited stream. -/
namespace Relr.Dynamic.Thin
open Elf

abbrev Row := Nat × NameBytes

def be (b : ByteArray) (p width : Nat) :=
  (Store.read (bytes b) p width).foldl (fun n d => 256*n+d) 0

def table (b : ByteArray) : Table := ⟨0,0,b.size⟩

def rows (b : ByteArray) (w : Nat) : Nat → Nat → Nat → Except String (List Row)
  | 0,_,_ => .ok []
  | count+1,word,pos => do
    let n ← Dir.nameAt b (table b) pos
    let tail ← rows b w count (word+w) (pos+n.length+1)
    return (be b word w,n)::tail

def decode (b : ByteArray) (wide : Bool) : Except String (List Row) := do
  let w := if wide then 8 else 4
  let n := be b 0 w
  let start := (n+1)*w
  need (start ≤ b.size && b.size < 2^64) "truncated or overflowing armap offset table"
  rows b w n w start

theorem passed {t : Bool} {err : String} {x : Unit} (h : need t err = .ok x) : t := by
  cases t
  · cases h
  · rfl

/-- Word and name cursors advance together. No gap, duplication or
cross-row name is allowed. Bytes after the requested names are ignored. -/
inductive Physical (b : ByteArray) (w : Nat) : Nat → Nat → List Row → Prop where
  | nil {a p} : p ≤ b.size → Physical b w a p []
  | cons {a p n xs} : Dir.StringAt b (table b) p n →
      Physical b w (a+w) (p+n.length+1) xs →
      Physical b w a p ((be b a w,n)::xs)

theorem physicalRows {b : ByteArray} {w count a p : Nat} {xs : List Row}
    (ok : rows b w count a p = .ok xs) (fit : p ≤ b.size) :
    xs.length = count ∧ Physical b w a p xs := by
  induction count generalizing a p xs with
  | zero => cases ok; exact ⟨rfl,.nil fit⟩
  | succ count ih =>
    rw [rows] at ok
    obtain ⟨n,h,ok⟩ := Dir.bound ok
    obtain ⟨tail,e,ok⟩ := Dir.bound ok
    cases ok
    have s := Dir.name_sound h
    obtain ⟨len,next⟩ := ih e s.fits
    exact ⟨congrArg Nat.succ len,.cons s next⟩

theorem decoded {b : ByteArray} {wide : Bool} {xs : List Row}
    (ok : decode b wide = .ok xs) :
    let w := if wide then 8 else 4
    let start := (xs.length+1)*w
    be b 0 w = xs.length ∧ start ≤ b.size ∧ b.size < 2^64 ∧ Physical b w w start xs := by
  unfold decode at ok
  dsimp only at ok
  obtain ⟨_,g,ok⟩ := Dir.bound ok
  have h := passed g
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,rs⟩ := physicalRows ok h.1
  dsimp only
  rw [e]
  exact ⟨rfl,h.1,h.2,rs⟩

theorem Physical.read {b w a p xs} (h : Physical b w a p xs) :
    rows b w xs.length a p = .ok xs := by
  induction h with
  | nil => rfl
  | cons str _ ih =>
    simp only [List.length_cons, rows, Dir.name_complete str, bind, Except.bind, ih, pure, Except.pure]

theorem decode_iff {b : ByteArray} {wide : Bool} {xs : List Row} :
    decode b wide = .ok xs ↔
      let w := if wide then 8 else 4
      let start := (xs.length+1)*w
      be b 0 w = xs.length ∧ start ≤ b.size ∧ b.size < 2^64 ∧ Physical b w w start xs := by
  refine ⟨decoded,?_⟩
  rintro ⟨count,fit,limit,physical⟩
  unfold decode
  dsimp only
  rw [count]
  simp only [need,decide_eq_true fit,decide_eq_true limit,Bool.and_self,↓reduceIte,
    bind,Except.bind]
  exact physical.read

theorem slot {b : ByteArray} {w a p i : Nat} {xs : List Row} {r : Row}
    (h : Physical b w a p xs) (hit : xs[i]? = some r) :
    r.1 = be b (a+i*w) w ∧ ∃ q ≥ p, Dir.StringAt b (table b) q r.2 := by
  induction h generalizing i with
  | nil => simp at hit
  | @cons a p n xs str _ ih =>
    cases i with
    | zero =>
      simp at hit; subst r
      exact ⟨by simp,p,Nat.le_refl _,str⟩
    | succ i =>
      obtain ⟨eq,q,lo,v⟩ := ih (i:=i) (by simpa using hit)
      rw [Nat.succ_mul,Nat.add_comm (i*w),← Nat.add_assoc]
      exact ⟨eq,q,by omega,v⟩

def atHeader (xs : List Row) (header : Nat) :=
  (xs.filter (fun r => r.1 == header)).map Prod.snd

theorem lookup (xs : List Row) (header : Nat) (n : NameBytes) :
    n ∈ atHeader xs header ↔ (header,n) ∈ xs := by
  simp [atHeader]

theorem shard (parts : List (List Row)) (header : Nat) :
    atHeader parts.flatten header = parts.flatMap (fun part => atHeader part header) := by
  induction parts with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons,List.flatMap_cons]
    unfold atHeader at *
    rw [List.filter_append,List.map_append,ih]

/-- A run in the Rust index consists of one offset and its consecutive
names. Encountering the offset again later appends another run. -/
def expand (run : Nat × List NameBytes) : List Row := run.2.map (run.1,·)

theorem grouped (runs : List (Nat × List NameBytes)) (header : Nat) :
    atHeader (runs.flatMap expand) header =
      ((runs.filter (fun r => r.1 == header)).map Prod.snd).flatten := by
  induction runs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨off,ns⟩ := x
    rw [List.flatMap_cons,List.filter_cons]
    unfold atHeader at *
    rw [List.filter_append,List.map_append,ih]
    by_cases h : off = header
    · simp [expand,h,Function.comp_def,List.filter_map]
    · simp [expand,h,Function.comp_def,List.filter_map]

end Relr.Dynamic.Thin
