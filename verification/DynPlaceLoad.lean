import DynPlace

/-! Compose section walks into LOAD sequences, with the first LOAD's
header reservation, separate or shared file pages, declared address
groups and optional physical repacking. -/
namespace Relr.Dynamic.Place
open Mir

structure Cursor where
  v : Nat
  f : Nat
  deriving Repr, DecidableEq

inductive Start where
  | headers (bytes : Nat)
  | after (pad : Bool) (align : Nat)
  | declared (vma lma : Nat)
  deriving Repr, DecidableEq

structure Group where
  start : Start
  flags : Nat
  sections : List Input
  deriving Repr, DecidableEq

structure Load where
  v : Nat
  f : Nat
  p : Nat
  flags : Nat
  mem : Nat
  bytes : Nat
  rows : List Row
  deriving Repr, DecidableEq

def Load.endPos (l : Load) : Cursor := ⟨l.v+l.mem,l.f+l.bytes⟩
def Load.apart (l r : Load) := l.v+l.mem ≤ r.v ∧ l.f+l.bytes ≤ r.f

def origin (page : Nat) (cur : Cursor) : Start → Row
  | .headers _ => ⟨cur.v,cur.f,cur.v⟩
  | .after pad a =>
    let (v,f) := segment cur.v cur.f page pad
    let aligned := up v a
    ⟨aligned,f+(aligned-v),aligned⟩
  | .declared v p => ⟨v,skew cur.f v page,p⟩

def reserve : Start → Nat
  | .headers n => n
  | _ => 0

def seed (o : Row) (n : Nat) : State := {v := o.v + n, f := o.f + n}

def acceptStart (page : Nat) (cur : Cursor) : Start → Bool
  | .headers _ => cur.v % page == cur.f % page
  | .after _ align => valid align
  | .declared v _ => decide (cur.v ≤ v)

theorem start_bounds {page : Nat} {cur : Cursor} {start : Start} (hp : 0 < page)
    (ok : acceptStart page cur start) :
    let o := origin page cur start
    cur.v ≤ o.v ∧ cur.f ≤ o.f ∧ o.v % page = o.f % page := by
  cases start with
  | headers n => exact ⟨Nat.le_refl _,Nat.le_refl _,eq_of_beq ok⟩
  | declared v p =>
    have h := skew_min cur.f v page hp
    exact ⟨of_decide_eq_true ok,h.1,h.2.1.symm⟩
  | after pad a =>
    obtain ⟨hv,hf,eq,_,_⟩ := segment_start cur.v cur.f page pad hp
    let v := (segment cur.v cur.f page pad).1
    have ge := (aligned v a (valid_pos ok)).1
    refine ⟨Nat.le_trans hv ge,Nat.le_trans hf (Nat.le_add_right ..),?_⟩
    dsimp only [origin]
    change (segment cur.v cur.f page pad).1 % page = (segment cur.v cur.f page pad).2 % page at eq
    rw [← Nat.mod_add_mod,← eq,Nat.mod_add_mod,Nat.add_sub_of_le ge]

def asPhysical (p v : Nat) (r : Row) := {r with lma := p+(r.v-v)}

def one (page : Nat) (cur : Cursor) (g : Group) : Option Load := do
  let o := origin page cur g.start
  let s := seed o (reserve g.start)
  guard (valid page && acceptStart page cur g.start && s.v < bound && s.f < bound)
  let (rs,t) ← walk ⟨page,o.v,o.f,false⟩ s g.sections
  let finish := if t.prev then up t.v page else t.v
  guard (finish < bound && o.lma + (finish - o.v) < bound)
  return ⟨o.v,o.f,o.lma,g.flags,finish-o.v,t.f-o.f,rs.map (asPhysical o.lma o.v)⟩

def Mapped (l : Load) (p : Input × Row) :=
  let x := p.1
  let r := p.2
  r.v % x.align = 0 ∧
  (x.tb = false → l.v ≤ r.v ∧ r.lma+l.v = l.p+r.v ∧
    (x.removed = false → r.v+x.size ≤ l.v+l.mem ∧ r.lma+x.size ≤ l.p+l.mem)) ∧
  (x.nobits = false → l.f ≤ r.f ∧ r.f+l.v = r.v+l.f ∧
    (x.removed = false → r.f+x.size ≤ l.f+l.bytes))

def Sound (page : Nat) (g : Group) (l : Load) :=
  l.v%page = l.f%page ∧ l.bytes ≤ l.mem ∧ l.v+l.mem < bound ∧ l.p+l.mem < bound ∧
  l.f+l.bytes < bound ∧ g.sections.length = l.rows.length ∧
  ∀ r ∈ g.sections.zip l.rows, Mapped l r

private theorem zipped {xs : List Input} {ys : List Row} {f : Row → Row}
    {x : Input} {r : Row} (m : (x,r) ∈ xs.zip (ys.map f)) :
    ∃ y, (x,y) ∈ xs.zip ys ∧ r = f y := by
  induction xs generalizing ys with
  | nil => simp at m
  | cons a xs ih =>
    cases ys with
    | nil => simp at m
    | cons b ys =>
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at m
      rcases m with ⟨rfl,rfl⟩ | k
      · exact ⟨b,by simp,rfl⟩
      · obtain ⟨y,h,rfl⟩ := ih k
        exact ⟨y,by simp [h],rfl⟩

theorem one_sound {page : Nat} {cur : Cursor} {g : Group} {l : Load}
    (ok : one page cur g = some l) :
    cur.v ≤ l.v ∧ cur.f ≤ l.f ∧ Sound page g l := by
  let o := origin page cur g.start
  let s := seed o (reserve g.start)
  let c := Config.mk page o.v o.f false
  cases pre : (valid page && acceptStart page cur g.start && s.v < bound && s.f < bound) with
  | false => simp [one,guard,pre,o,s] at ok; contradiction
  | true =>
    cases h : walk c s g.sections with
    | none => simp [one,guard,pre,o,s,c,h] at ok
    | some pair =>
      obtain ⟨rs,t⟩ := pair
      let fin := if t.prev then up t.v page else t.v
      cases post : (decide (fin < bound) && decide (o.lma + (fin - o.v) < bound)) with
      | false =>
        simp only [one,show origin page cur g.start = o from rfl,
          show seed o (reserve g.start) = s from rfl,pre,guard,if_true,pure_bind,
          show Config.mk page o.v o.f false = c from rfl,h,Option.bind_eq_bind,Option.some_bind,
          show (if t.prev then up t.v page else t.v) = fin from rfl,post] at ok
        contradiction
      | true =>
        simp only [one,show origin page cur g.start = o from rfl,
          show seed o (reserve g.start) = s from rfl,pre,guard,if_true,pure_bind,
          show Config.mk page o.v o.f false = c from rfl,h,Option.bind_eq_bind,Option.some_bind,
          show (if t.prev then up t.v page else t.v) = fin from rfl,post] at ok
        cases ok
        simp only [Bool.and_eq_true,decide_eq_true_eq] at pre post
        have hp := valid_pos pre.1.1.1
        obtain ⟨v,f,mod⟩ := start_bounds hp pre.1.1.2
        have sv : o.v ≤ s.v := Nat.le_add_right ..
        have sf : o.f ≤ s.f := Nat.le_add_right ..
        have coh : Coherent c s := by
          refine ⟨sv,?_,pre.1.2,pre.2⟩
          dsimp [s,c,seed]
          omega
        obtain ⟨ct,⟨_,tf⟩,len,_,covered⟩ := stream coh h
        have last : t.v ≤ fin := by
          dsimp [fin]
          split
          · exact (aligned t.v page hp).1
          · exact Nat.le_refl _
        dsimp only [Coherent,c] at ct
        refine ⟨v,f,mod,?_,?_,post.2,?_,by simp [len],?_⟩
        · dsimp; omega
        · dsimp; omega
        · dsimp; omega
        · rintro ⟨x,r⟩ mem
          obtain ⟨y,mem',rfl⟩ := zipped mem
          obtain ⟨a,_,_,hv,hf⟩ := covered _ mem'
          dsimp only [c] at a hv hf
          refine ⟨a,?_,?_⟩
          · intro reg
            obtain ⟨lo,hi⟩ := hv reg
            dsimp only [asPhysical]
            refine ⟨by omega,by omega,?_⟩
            intro used
            have := hi used
            omega
          · intro backed
            obtain ⟨lo,eq,hi⟩ := hf backed
            exact ⟨Nat.le_trans sf lo,eq,fun used => by
              dsimp only [asPhysical]
              have := hi used
              omega⟩

def loads (page : Nat) : Cursor → List Group → Option (List Load)
  | _,[] => some []
  | cur,g::gs => do
    let l ← one page cur g
    let ls ← loads page l.endPos gs
    return l::ls

theorem loads_sound {page : Nat} {cur : Cursor} {gs : List Group} {ls : List Load}
    (h : loads page cur gs = some ls) :
    ls.Pairwise Load.apart ∧ gs.length = ls.length ∧
      (∀ p ∈ gs.zip ls, Sound page p.1 p.2) ∧
      ∀ l ∈ ls, cur.v ≤ l.v ∧ cur.f ≤ l.f := by
  induction gs generalizing cur ls with
  | nil =>
    simp [loads] at h
    subst ls; simp
  | cons g gs ih =>
    cases start : one page cur g with
    | none => simp [loads,start] at h
    | some l =>
      cases rest : loads page l.endPos gs with
      | none => simp [loads,start,rest] at h
      | some restLoads =>
        simp [loads,start,rest] at h
        subst ls
        obtain ⟨v,f,sound⟩ := one_sound start
        obtain ⟨pair,len,ss,above⟩ := ih rest
        rw [List.pairwise_cons,List.zip_cons_cons,List.forall_mem_cons,List.forall_mem_cons]
        refine ⟨⟨above,pair⟩,by simp [len],⟨sound,ss⟩,⟨v,f⟩,?_⟩
        intro other mem
        have bounds := above other mem
        dsimp only [Load.endPos] at bounds
        omega

def rebase (l : Load) (p : Nat) : Load :=
  {l with p := p, rows := l.rows.map (asPhysical p l.v)}

/-- The first address is the option's base. Once a segment is packed,
later segments can no longer resume the execute-in-place run. -/
def pack (page : Nat) : Bool → Nat → List Load → List Load
  | _,_,[] => []
  | sync,cursor,l::ls =>
    let linked := inPlace sync cursor l.v page
    let p := if linked then l.v else cursor
    rebase l p :: pack page linked (p+l.mem) ls

def physical (page base : Nat) : List Load → List Load
  | [] => []
  | l::ls => rebase l base :: pack page (l.v == base) (base+l.mem) ls

def Disjoint (a b : Load) := a.p+a.mem ≤ b.p

theorem packed (page : Nat) (sync : Bool) (cursor : Nat) (ls : List Load) :
    let result := pack page sync cursor ls
    result.Pairwise Disjoint ∧ result.length = ls.length ∧ ∀ l ∈ result, cursor ≤ l.p := by
  induction ls generalizing sync cursor with
  | nil => simp [pack]
  | cons l ls ih =>
    let linked := inPlace sync cursor l.v page
    let p := if linked then l.v else cursor
    have ge : cursor ≤ p := by
      dsimp only [p]
      by_cases gap : cursor ≤ l.v
      · split <;> omega
      · simp [linked,inPlace,gap]
    obtain ⟨pw,len,m⟩ := ih linked (p+l.mem)
    rw [pack]
    dsimp only
    rw [List.pairwise_cons,List.forall_mem_cons]
    refine ⟨⟨m,pw⟩,by simp only [List.length_cons,len],ge,?_⟩
    intro a ha
    exact Nat.le_trans (Nat.le_trans ge (Nat.le_add_right ..)) (m a ha)

theorem disjoint_physical (page base : Nat) (ls : List Load) :
    (physical page base ls).Pairwise Disjoint := by
  cases ls with
  | nil => simp [physical]
  | cons l ls =>
    obtain ⟨pw,_,m⟩ := packed page (l.v == base) (base+l.mem) ls
    rw [physical,List.pairwise_cons]
    exact ⟨m,pw⟩

theorem rebase_sound {page : Nat} {g : Group} {l : Load} {p : Nat}
    (h : Sound page g l) (fit : p+l.mem < bound) : Sound page g (rebase l p) := by
  obtain ⟨eq,sz,v,_,f,len,rows⟩ := h
  refine ⟨eq,sz,v,fit,f,by simp [rebase,len],?_⟩
  rintro ⟨x,r⟩ mem
  obtain ⟨y,m,rfl⟩ := zipped mem
  obtain ⟨a,b,c⟩ := rows (x,y) m
  refine ⟨a,?_,c⟩
  intro reg
  obtain ⟨lo,_,hi⟩ := b reg
  dsimp only [rebase,asPhysical] at *
  refine ⟨lo,by omega,?_⟩
  intro used
  have := (hi used).1
  omega

/-- Address and file calculation in a declared GNU LOAD, including
non-advancing TLS NOBITS, trailing NOBITS and an explicit AT address. -/
def declared (p f cursor old lma : Nat) (x : Input) (later : Bool) : Nat × Nat × Nat :=
  let atAddr := adjusted lma cursor
  let held := !x.tb && later
  let off := if x.nobits && !held then old else f + ((atAddr+bound-p)%bound)
  (atAddr,off,advance atAddr x.size cursor x.tb)

theorem declared_offset {p f cursor old lma : Nat} (x : Input) (later : Bool)
    (lower : p ≤ cursor) (width : max lma cursor < bound) :
    let (a,k,c) := declared p f cursor old lma x later
    a = max lma cursor ∧
    (if x.tb then c = cursor else c = a + x.size) ∧
    (if x.nobits ∧ (x.tb ∨ later = false) then k = old else k+p = f+a) := by
  have h : (max lma cursor + bound - p)%bound = max lma cursor - p := by
    rw [show max lma cursor + bound - p = max lma cursor - p + bound by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  cases tb : x.tb <;> cases no : x.nobits <;> cases later <;>
    simp [declared,tb,no,adjusted,advance,h] <;> omega

end Relr.Dynamic.Place
