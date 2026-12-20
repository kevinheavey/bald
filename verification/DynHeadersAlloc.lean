import DynHeaders

/-! Compose reservation, placement and allocation of the unloaded tail. -/
namespace Relr.Dynamic.Headers
open Place
set_option maxHeartbeats 800000

def high (ls : List Load) :=
  ls.foldr (fun l acc => max l.endPos.f acc) 0

theorem limit (ls : List Load) (l : Load) (h : l ∈ ls) : l.f+l.bytes ≤ high ls := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    change _ ≤ max a.endPos.f (high ls)
    rcases List.mem_cons.mp h with eq|mem
    · subst a; exact Nat.le_max_left ..
    · exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

structure Extra where
  align : Nat
  size : Nat
  nobits : Bool
  debug : Bool
  deriving DecidableEq, Repr

def start (c : Nat) (s : Extra) :=
  if s.nobits then c else Mir.up c (max s.align 1)

def successor (slack : Bool) (c : Nat) (s : Extra) :=
  if s.nobits then c else
  start c s + s.size + (if slack && s.debug && s.size != 0 then room s.size else 0)

def unloaded (slack : Bool) : Nat → List Extra → Option Nat
  | c, [] => some c
  | c, s :: ss =>
    let d := successor slack c s
    if d < bound then unloaded slack d ss else none

theorem step (c : Nat) (s : Extra) (slack : Bool) :
    c ≤ start c s ∧ start c s ≤ successor slack c s ∧
    (s.nobits = false → start c s % max s.align 1 = 0 ∧
      start c s + s.size ≤ successor slack c s) := by
  have a := aligned c (max s.align 1) (by omega)
  cases h : s.nobits <;> simp [successor,start,h,a.1,a.2.1] <;> omega

theorem after_data {c d : Nat} {ss : List Extra} {slack : Bool}
    (ok : unloaded slack c ss = some d) : c ≤ d := by
  induction ss generalizing c with
  | nil => simp [unloaded] at ok; omega
  | cons s ss ih =>
    rw [unloaded] at ok
    split at ok
    · obtain ⟨a,b,_⟩ := step c s slack
      exact Nat.le_trans (Nat.le_trans a b) (ih ok)
    · contradiction

structure Tail where
  small : Bool
  noSections : Bool
  strip : Bool
  extended : Bool
  sections : Nat
  localCount : Nat
  globalCount : Nat
  stringBytes : Nat
  nameBytes : Nat
  deriving Repr

def Tail.tables (t : Tail) := !t.strip && !t.noSections
def Tail.symbols (t : Tail) := if t.tables then 1+t.localCount+t.globalCount else 0
def Tail.strings (t : Tail) := if t.tables then 1+t.stringBytes else 0
def Tail.hasExt (t : Tail) := t.tables && t.extended
def Tail.stringAt (t : Tail) (e : Nat) := symStart e + t.symbols * sym t.small
def Tail.namesAt (t : Tail) (e : Nat) :=
  namesStart (t.stringAt e + t.strings) t.symbols t.hasExt
def Tail.shoff (t : Tail) (e : Nat) :=
  if t.noSections then 0 else shStart (t.namesAt e) t.nameBytes
def Tail.shnum (t : Tail) :=
  if t.noSections then 0 else sectionCount t.sections t.tables t.hasExt
def Tail.total (t : Tail) (e : Nat) :=
  if t.noSections then symStart e else t.shoff e + t.shnum * shdr t.small

theorem tail (t : Tail) (e : Nat) :
    e ≤ symStart e ∧ symStart e % 8 = 0 ∧ symStart e ≤ t.total e ∧
    (t.noSections → t.shoff e = 0 ∧ t.shnum = 0 ∧ t.total e = symStart e) ∧
    (t.noSections = false → symStart e ≤ t.stringAt e ∧
      t.stringAt e + t.strings ≤ t.namesAt e ∧ t.namesAt e+t.nameBytes ≤ t.shoff e ∧
      t.shoff e % 8 = 0 ∧ t.total e = t.shoff e + t.shnum * shdr t.small) := by
  have h0 := aligned e 8 (by decide)
  have h1 := aligned (t.stringAt e + t.strings) 4 (by decide)
  have h2 := aligned (t.namesAt e + t.nameBytes) 8 (by decide)
  have a : symStart e ≤ t.stringAt e := Nat.le_add_right ..
  have b : t.stringAt e + t.strings ≤ t.namesAt e := by
    unfold Tail.namesAt namesStart
    split
    · exact Nat.le_trans h1.1 (Nat.le_add_right ..)
    · exact Nat.le_refl _
  refine ⟨h0.1,h0.2.1,?_,?_,?_⟩
  · unfold Tail.total
    split
    · exact Nat.le_refl _
    · rename_i h
      have c : t.namesAt e+t.nameBytes ≤ t.shoff e := by rw [Tail.shoff,ite_eq_right h]; exact h2.1
      omega
  · intro h; simp [h,Tail.total,Tail.shnum,Tail.shoff]
  · intro h
    exact ⟨a,b,by simpa [Tail.shoff,shStart,h] using h2.1,
      by simpa [Tail.shoff,shStart,h] using h2.2.1,by simp [Tail.total,h]⟩

/-- This certificate computes the allocator's two split points. The
conservative host bound excludes overflow and oversized slices. -/
def allocate (t : Tail) (ls : List Load) (slack : Bool) (extra : List Extra) : Option (Nat × Nat) := do
  let e ← unloaded slack (high ls) extra
  let total := t.total e
  guard (total < 2^63)
  return (symStart e,total)

theorem allocated {t : Tail} {ls : List Load} {extra : List Extra} {slack : Bool}
    {cut stop : Nat} (ok : allocate t ls slack extra = some (cut,stop)) :
    high ls ≤ cut ∧ cut ≤ stop ∧ stop < 2^63 ∧ cut%8 = 0 ∧
    ∀ l ∈ ls, l.f+l.bytes ≤ cut := by
  cases h : unloaded slack (high ls) extra with
  | none => simp [allocate,h] at ok
  | some e =>
    have h0 := after_data h
    obtain ⟨a,b,c,_⟩ := tail t e
    by_cases k : t.total e < 2^63
    · simp [allocate,h,k,guard] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨by omega,c,k,b,fun l hl => Nat.le_trans (limit ls l hl) (by omega)⟩
    · simp [allocate,h,k,guard] at ok; contradiction

theorem member {t : Tail} {ls : List Load} {extra : List Extra} {slack : Bool}
    {cut stop page : Nat} {gs : List Group} {cur : Cursor}
    (ok : allocate t ls slack extra = some (cut,stop))
    (layout : loads page cur gs = some ls) {g : Group} {l : Load} (mem : (g,l) ∈ gs.zip ls)
    {x : Input} {r : Row} (input : (x,r) ∈ g.sections.zip l.rows)
    (fb : x.nobits = false) (live : x.removed = false) :
    r.f+x.size ≤ cut ∧ cut ≤ stop := by
  obtain ⟨_,_,sound,_⟩ := loads_sound layout
  have map := (sound _ mem).2.2.2.2.2.2 _ input
  have hi := (map.2.2 fb).2.2 live
  obtain ⟨_,lim,_,_,cover⟩ := allocated ok
  have bound := cover l (List.of_mem_zip mem).2
  exact ⟨Nat.le_trans hi bound,lim⟩

theorem composed {t : Tail} {ls : List Load} {extra : List Extra} {slack : Bool}
    {cut stop page base flags : Nat} {f : Features} {gs : List Group} {xs : List Input}
    (ok : allocate t ls slack extra = some (cut,stop)) (mode : policy f)
    (num : normalCount (count f (gs.length+1)))
    (layout : loads page ⟨base,0⟩ (first t.small f gs flags xs :: gs) = some ls) :
    let n := (ordered f ls.length).length
    reserve t.small n ≤ cut ∧ cut ≤ stop ∧ stop < 2^63 ∧
    ∃ l, ls.find? (covers t.small n) = some l ∧ l.f = 0 ∧ l.v = base ∧
      (∀ x r, (x,r) ∈ xs.zip l.rows → x.nobits = false → reserve t.small n ≤ r.f) ∧
      (∀ i < n, offset t.small i + phdr t.small ≤ l.bytes) := by
  have len := (loads_sound layout).2.1
  rw [List.length_cons] at len
  obtain ⟨_,lim,host,_,cover⟩ := allocated ok
  cases h : one page ⟨base,0⟩ (first t.small f gs flags xs) with
  | none => simp [loads,h] at layout
  | some l =>
    cases k : loads page l.endPos gs with
    | none => simp [loads,h,k] at layout
    | some rest =>
      simp [loads,h,k] at layout
      subst ls
      obtain ⟨v,z,ge,above⟩ := seeded h
      have lower := cover l (by simp)
      rw [counted f _ mode,←len]
      have hit : covers t.small (count f (gs.length+1)) l :=
        (maps _ _ _ num).mpr ⟨by omega,by omega⟩
      exact ⟨by omega,lim,host,l,by simp [hit],z,v,above,
        fun _ hi => Nat.le_trans (slot t.small hi).2.2 ge⟩

end Relr.Dynamic.Headers
