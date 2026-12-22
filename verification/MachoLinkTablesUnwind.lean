import MachoLinkTables

/-! `__unwind_info`. A first index names the pages, and each page lists
functions in order with their compact encodings. Functions with a
language-specific data area (LSDA) are also in a list of their own. The
writer uses only regular pages. The reader also knows compressed ones. -/
namespace MachoLink.Tables
open CoreLink

/-- A row's `encoding` leaves out the three fields that the table fills in
from the other columns: the personality's number and the LSDA bit. -/
structure UnwindTable where
  rows : List Unwind
  /-- The address where the last row stops. -/
  finish : Nat
  deriving Inhabited

namespace Unwinding

/-- A row as it is stored. `start` and `lsda` count from the image's start. -/
structure Stored where
  start : Nat
  code : Nat
  lsda : Option Nat
  deriving Repr

/-- The low 28 bits, the personality's number, whether there is an LSDA,
and UNWIND_IS_NOT_FUNCTION_START. -/
def codeWidths : List Nat := [28,2,1,1]

def hasLsda (code : Nat) : Bool := (unpack codeWidths code)[2]? = some 1

/-- Personalities are numbered from one, and zero means none. -/
def number (personalities : List Nat) : Option Nat → Nat
  | none => 0
  | some p => personalities.idxOf p+1

def storeLsda (base : Nat) : Option Nat → Result (Option Nat)
  | none => .ok none
  | some a => do return some (← offset base a)

def store (base : Nat) (personalities : List Nat) (u : Unwind) : Result Stored := do
  let personality := number personalities u.personality
  let fields := [(28,u.encoding%2^28),(2,personality),(1,u.lsda.isSome.toNat),(1,u.encoding/2^31)]
  require (fits fields && u.encoding = u.encoding%2^28+2^31*(u.encoding/2^31))
    s!"unwind encoding {u.encoding} cannot be stored"
  require (u.personality.all fun p => personalities[personality-1]? = some p) "unknown personality"
  return ⟨← offset base u.start,pack fields,← storeLsda base u.lsda⟩

def load (base : Nat) (personalities : List Nat) (s : Stored) : Result Unwind :=
  match unpack codeWidths s.code with
  | [low,personality,_,top] => do
    let p ← if personality = 0 then pure none else
      match personalities[personality-1]? with
      | some p => pure (some p)
      | none => .error s!"there is no personality {personality}"
    return ⟨base+s.start,low+2^31*top,p,s.lsda.map (base+·)⟩
  | _ => .error "bad unwind encoding"

/-! Writing -/

def pageRows : Nat := 511

def split (l : List Stored) : List (List Stored) :=
  if l = [] then [] else l.take pageRows :: split (l.drop pageRows)
termination_by l.length
decreasing_by
  cases l
  · contradiction
  · simp [pageRows]; omega

def lsdaFields (g : List Stored) : List (Nat × Nat) :=
  g.flatMap fun r => match r.lsda with
    | none => []
    | some a => [(4,r.start),(4,a)]

def pageFields (g : List Stored) : List (Nat × Nat) :=
  [(4,2),(2,8),(2,g.length)] ++ g.flatMap fun r => [(4,r.start),(4,r.code)]

def first (g : List Stored) : Nat := (g.head?.map (·.start)).getD 0

/-- The index entries, LSDA lists and pages of the groups of rows, where
the first page is at `page` and its LSDA list at `lsda`. -/
def lay (finish : Nat) : Nat → Nat → List (List Stored) → Result (List UInt8 × List UInt8 × List UInt8)
  | _, lsda, [] => do return (← record [(4,finish),(4,0),(4,lsda)],[],[])
  | page, lsda, g :: r => do
    let entry ← record [(4,first g),(4,page),(4,lsda)]
    let lsdas ← record (lsdaFields g)
    let rows ← record (pageFields g)
    let (entries,lsdaRest,pages) ← lay finish (page+rows.length) (lsda+lsdas.length) r
    return (entry ++ entries,lsdas ++ lsdaRest,rows ++ pages)

/-- Whether each row starts after the one before it, and all by `finish`.
LLD puts an empty last row there. -/
def ordered (finish : Nat) : List Unwind → Bool
  | [] => true
  | [u] => u.start ≤ finish
  | u :: v :: r => u.start < v.start && ordered finish (v :: r)

end Unwinding
open Unwinding

def writeUnwind (base : Nat) (t : UnwindTable) : Result (List UInt8) := do
  require (t.rows ≠ [] && ordered t.finish t.rows) "unwind rows are missing or out of order"
  let personalities := (t.rows.filterMap (·.personality)).eraseDups
  require (personalities.length ≤ 3) "more than three personality functions"
  let known ← personalities.mapM (offset base)
  let rows ← t.rows.mapM (store base personalities)
  let groups := split rows
  let index := 28+4*known.length
  let lsda := index+12*(groups.length+1)
  let page := lsda+(lsdaFields rows).length*4
  let head ← record [(4,1),(4,28),(4,0),(4,28),(4,known.length),(4,index),(4,groups.length+1)]
  let names ← record (known.map fun p => (4,p))
  let (entries,lsdas,pages) ← lay (← offset base t.finish) page lsda groups
  return head ++ (names ++ (entries ++ (lsdas ++ pages)))

/-! Reading -/
namespace Unwinding

/-- Function offsets and encodings from a regular page. -/
def readRegular (b : ByteArray) : Nat → Nat → Result (List (Nat × Nat))
  | 0, _ => .ok []
  | n+1, p => do return (← field b p 4,← field b (p+4) 4) :: (← readRegular b n (p+8))

/-- The same from a compressed page, whose offsets count from `start`. Its
own encodings, at `own`, are numbered after the common ones. -/
def readCompressed (b : ByteArray) (common : Array Nat) (start own count : Nat) :
    Nat → Nat → Result (List (Nat × Nat))
  | 0, _ => .ok []
  | n+1, p => do
    let w ← field b p 4
    let e := w/2^24
    let code ← match common[e]? with
      | some c => pure c
      | none => do
        require (e-common.size < count) s!"there is no unwind encoding {e}"
        field b (own+4*(e-common.size)) 4
    return (start+w%2^24,code) :: (← readCompressed b common start own count n (p+4))

def readPage (b : ByteArray) (common : Array Nat) (start p : Nat) : Result (List (Nat × Nat)) := do
  let kind ← field b p 4
  let entries ← field b (p+4) 2
  let count ← field b (p+6) 2
  if kind = 2 then readRegular b count (p+entries)
  else if kind = 3 then
    readCompressed b common start (p+(← field b (p+8) 2)) (← field b (p+10) 2) count (p+entries)
  else .error s!"unknown kind of unwind page {kind}"

/-- Give the rows that have an LSDA the next one in the list. -/
def attach (b : ByteArray) : Nat → List (Nat × Nat) → Result (List Stored × Nat)
  | p, [] => .ok ([],p)
  | p, (start,code) :: r => do
    if hasLsda code then
      require ((← field b p 4) = start) s!"the LSDA of function {start} is missing"
      let a ← field b (p+4) 4
      let (rest,q) ← attach b (p+8) r
      return (⟨start,code,some a⟩ :: rest,q)
    else
      let (rest,q) ← attach b p r
      return (⟨start,code,none⟩ :: rest,q)

/-- The rows of `n` pages from the index entries at `p`, and the end of the
last row. The LSDA lists must follow each other from `lsda`. -/
def readPages (b : ByteArray) (common : Array Nat) : Nat → Nat → Nat → Result (List Stored × Nat)
  | 0, p, lsda => do
    require ((← field b (p+8) 4) = lsda) "the LSDA list has the wrong size"
    return ([],← field b p 4)
  | n+1, p, lsda => do
    let start ← field b p 4
    require ((← field b (p+8) 4) = lsda) "the LSDA list has the wrong size"
    let (rows,next) ← attach b lsda (← readPage b common start (← field b (p+4) 4))
    require (first rows = start) "an unwind page starts at another function"
    let (rest,finish) ← readPages b common n (p+12) next
    return (rows ++ rest,finish)

end Unwinding

def readUnwind (base : Nat) (b : ByteArray) : Result UnwindTable := do
  require ((← field b 0 4) = 1) "unknown version of unwind info"
  let common ← readMany b 4 (← field b 8 4) (← field b 4 4)
  let personalities ← readMany b 4 (← field b 16 4) (← field b 12 4)
  let index ← field b 20 4
  let count ← field b 24 4
  require (count ≠ 0) "the unwind index has no end"
  let (rows,finish) ← readPages b common.toArray (count-1) index (← field b (index+8) 4)
  let rows ← rows.mapM (load base (personalities.map (base+·)))
  require (ordered (base+finish) rows) "unwind rows are out of order"
  return ⟨rows,base+finish⟩

/-! Proofs -/
namespace Unwinding

theorem split_flatten : ∀ l, (split l).flatten = l := by
  intro l
  induction l using split.induct with
  | case1 => simp [split]
  | case2 l ne ih => rw [split]; simp [ne,ih]

theorem split_nonempty : ∀ l, ∀ g ∈ split l, g ≠ [] := by
  intro l
  induction l using split.induct with
  | case1 => simp [split]
  | case2 l ne ih =>
    rw [split]
    simp only [ne,ite_false,List.mem_cons]
    rintro g (rfl | hg)
    · cases l <;> simp_all [pageRows]
    · exact ih g hg

theorem load_store (h : store base ps u = .ok s) :
    load base ps s = .ok u ∧ s.lsda.isSome = hasLsda s.code := by
  simp only [store,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,⟨fit,whole⟩,_,known,start,hs,lsda,hl,rfl⟩ := h
  have parts := unpack_pack fit
  simp only [List.map_cons,List.map_nil] at parts
  have lsdaBack : lsda.map (base+·) = u.lsda ∧ lsda.isSome = u.lsda.isSome := by
    cases e : u.lsda with
    | none => rw [e] at hl; simp only [storeLsda,Except.ok.injEq] at hl; simp [← hl]
    | some a =>
      rw [e] at hl
      simp only [storeLsda,bind_ok,pure_ok] at hl
      obtain ⟨x,hx,rfl⟩ := hl
      simp [(offset_ok hx).1]
  constructor
  · obtain ⟨st,enc,pers,ls⟩ := u
    simp only at *
    simp only [load,codeWidths,parts,(offset_ok hs).1,lsdaBack.1,← whole]
    cases pers with
    | none => simp [number]
    | some p => simp only [Option.all_some,decide_eq_true_eq] at known; simp [number] at known ⊢; simp [known]
  · simp only [hasLsda,codeWidths,parts,lsdaBack.2]
    cases u.lsda <;> simp

theorem readRegular_holds : ∀ {g : List Stored} {l p},
    record (g.flatMap fun r => [(4,r.start),(4,r.code)]) = .ok l → Holds b p l →
    readRegular b g.length p = .ok (g.map fun r => (r.start,r.code))
  | [], _, _, _, _ => rfl
  | r :: g, l, p, h, at_ => by
    obtain ⟨f,m,hm,rest⟩ := record_read h at_
    obtain ⟨c,n,hn,rest⟩ := record_read hm rest
    simp [readRegular,f,c,readRegular_holds hn rest]

theorem readPage_holds {g : List Stored} (h : record (pageFields g) = .ok l) (at_ : Holds b p l) :
    readPage b common start p = .ok (g.map fun r => (r.start,r.code)) := by
  obtain ⟨a,_,k,at_⟩ := record_read h at_
  obtain ⟨c,_,k,at_⟩ := record_read k at_
  obtain ⟨d,_,k,at_⟩ := record_read k at_
  simp only [Nat.add_assoc,Nat.reduceAdd] at d at_
  simp [readPage,a,c,d,readRegular_holds k at_]

theorem attach_holds : ∀ {g : List Stored} {l p}, (∀ r ∈ g, r.lsda.isSome = hasLsda r.code) →
    record (lsdaFields g) = .ok l → Holds b p l →
    attach b p (g.map fun r => (r.start,r.code)) = .ok (g,p+l.length)
  | [], l, p, _, h, _ => by simp [lsdaFields,record] at h; simp [attach,← h]
  | ⟨s,c,none⟩ :: g, l, p, ok, h, at_ => by
    have bit := ok _ (by simp : (⟨s,c,none⟩ : Stored) ∈ _)
    have rest := attach_holds (g := g) (fun r hr => ok r (by simp [hr])) (by simpa [lsdaFields] using h) at_
    simp only [Option.isSome_none] at bit
    simp [attach,← bit,rest]
  | ⟨s,c,some a⟩ :: g, l, p, ok, h, at_ => by
    have bit := ok _ (by simp : (⟨s,c,some a⟩ : Stored) ∈ _)
    simp only [Option.isSome_some] at bit
    have h : record ((4,s) :: (4,a) :: lsdaFields g) = .ok l := by simpa [lsdaFields] using h
    have size := record_length h
    obtain ⟨f,m,hm,rest⟩ := record_read h at_
    obtain ⟨d,n,hn,rest⟩ := record_read hm rest
    have := record_length hn
    simp only [Nat.add_assoc,Nat.reduceAdd] at rest
    have rest := attach_holds (g := g) (fun r hr => ok r (by simp [hr])) hn rest
    simp only [List.map_cons,List.sum_cons] at size
    simp only [List.map_cons,attach,← bit,ite_true,f,d,rest,bind_ok,pure_ok,require_ok]
    exact ⟨_,rfl,(),by simp,_,rfl,_,rfl,by simp; omega⟩

theorem lay_length : ∀ {groups page lsda entries lsdas pages},
    lay finish page lsda groups = .ok (entries,lsdas,pages) →
    entries.length = 12*(groups.length+1) ∧ lsdas.length = (lsdaFields groups.flatten).length*4
  | [], _, _, _, _, _, h => by
    simp only [lay,bind_ok,pure_ok,Prod.mk.injEq] at h
    obtain ⟨_,h,rfl,rfl,_⟩ := h
    simp [record_length h,lsdaFields]
  | g :: r, page, lsda, _, _, _, h => by
    simp only [lay,bind_ok,pure_ok,Prod.mk.injEq] at h
    obtain ⟨_,e,_,l,_,_,⟨_,_,_⟩,rest,rfl,rfl,_⟩ := h
    have ⟨a,c⟩ := lay_length rest
    have words : ∀ g : List Stored, ((lsdaFields g).map (·.1)).sum = (lsdaFields g).length*4 := by
      intro g
      induction g with
      | nil => rfl
      | cons r g ih =>
        obtain ⟨s,c,_ | a⟩ := r
        · simpa [lsdaFields] using ih
        · have : lsdaFields (⟨s,c,some a⟩ :: g) = (4,s) :: (4,a) :: lsdaFields g := rfl
          rw [this]; simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
    have both : lsdaFields (g :: r).flatten = lsdaFields g ++ lsdaFields r.flatten := by simp [lsdaFields]
    rw [both]
    simp only [List.length_append,record_length e,record_length l,words,a,c,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_cons]
    omega

theorem readPages_holds : ∀ {groups : List (List Stored)} {page lsda entries lsdas pages p},
    (∀ g ∈ groups, ∀ r ∈ g, r.lsda.isSome = hasLsda r.code) →
    lay finish page lsda groups = .ok (entries,lsdas,pages) →
    Holds b p entries → Holds b lsda lsdas → Holds b page pages →
    field b (p+8) 4 = .ok lsda ∧
    readPages b common groups.length p lsda = .ok (groups.flatten,finish)
  | [], page, lsda, entries, lsdas, pages, p, _, h, e, _, _ => by
    simp only [lay,bind_ok,pure_ok,Prod.mk.injEq] at h
    obtain ⟨_,h,rfl,_,_⟩ := h
    obtain ⟨a,_,h,e⟩ := record_read h e
    obtain ⟨_,_,h,e⟩ := record_read h e
    obtain ⟨c,_,h,e⟩ := record_read h e
    simp only [Nat.add_assoc,Nat.reduceAdd] at c
    simp [readPages,a,c]
  | g :: r, page, lsda, _, _, _, p, ok, h, e, l, pg => by
    simp only [lay,bind_ok,pure_ok,Prod.mk.injEq] at h
    obtain ⟨_,he,_,hl,_,hp,⟨_,_,_⟩,rest,rfl,rfl,rfl⟩ := h
    have ⟨e,e'⟩ := holds_append.mp e
    have ⟨l,l'⟩ := holds_append.mp l
    have ⟨pg,pg'⟩ := holds_append.mp pg
    rw [record_length he] at e'
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd] at e'
    have later := (readPages_holds (common := common) (fun g hg => ok g (by simp [hg])) rest e' l' pg').2
    obtain ⟨a,_,he,e⟩ := record_read he e
    obtain ⟨c,_,he,e⟩ := record_read he e
    obtain ⟨d,_,_,_⟩ := record_read he e
    simp only [Nat.add_assoc,Nat.reduceAdd] at d
    refine ⟨d,?_⟩
    simp [readPages,a,c,d,readPage_holds hp pg,attach_holds (ok g (by simp)) hl l]
    exact ⟨_,_,⟨rfl,rfl⟩,rfl,by simp [later]⟩

end Unwinding

/-- Unwind info reads back as the rows that it was written from. -/
theorem readUnwind_write (h : writeUnwind base t = .ok l) : readUnwind base (file l) = .ok t := by
  simp only [writeUnwind,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,⟨_,sorted⟩,_,_,known,hk,rows,hr,head,hh,names,hn,finish,hf,⟨entries,lsdas,pages⟩,hl,rfl⟩ := h
  have flat := split_flatten rows
  have ⟨le,ll⟩ := lay_length hl
  rw [flat] at ll
  have ⟨h1,at_⟩ := holds_append.mp (holds_file (head ++ (names ++ (entries ++ (lsdas ++ pages)))))
  have ⟨h2,at_⟩ := holds_append.mp at_
  have ⟨h3,at_⟩ := holds_append.mp at_
  have ⟨h4,h5⟩ := holds_append.mp at_
  have ln : names.length = 4*known.length := by rw [record_length hn,many_size]
  rw [record_length hh] at h2 h3 h4 h5
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.zero_add,ln,le,ll]
    at h2 h3 h4 h5
  generalize file _ = b at h1 h2 h3 h4 h5 ⊢
  have good : ∀ g ∈ split rows, ∀ r ∈ g, r.lsda.isSome = hasLsda r.code := by
    intro g hg r hr'
    have : r ∈ rows := by rw [← flat]; exact List.mem_flatten.mpr ⟨g,hg,hr'⟩
    obtain ⟨u,_,hu⟩ := mapM_from hr r this
    exact (load_store hu).2
  have ⟨start,all⟩ := readPages_holds (common := #[]) good hl h3 h4 h5
  have ps := readMany_holds hn h2
  have back : known.map (base+·) = (t.rows.filterMap (·.personality)).eraseDups := by
    have := mapM_back (g := fun o => .ok (base+o)) (fun h => by rw [(offset_ok h).1]) hk
    have e : ∀ k : List Nat, k.mapM (fun o => (.ok (base+o) : Result Nat)) = .ok (k.map (base+·)) := by
      intro k
      induction k with
      | nil => rfl
      | cons a k ih => simp [List.mapM_cons,ih,bind,Except.bind,pure,Except.pure]
    rw [e] at this
    exact Except.ok.inj this
  have loaded := mapM_back (fun h => (load_store h).1) hr
  rw [← back] at loaded
  rw [flat] at all
  obtain ⟨f0,_,k,h1⟩ := record_read hh h1
  obtain ⟨f1,_,k,h1⟩ := record_read k h1
  obtain ⟨f2,_,k,h1⟩ := record_read k h1
  obtain ⟨f3,_,k,h1⟩ := record_read k h1
  obtain ⟨f4,_,k,h1⟩ := record_read k h1
  obtain ⟨f5,_,k,h1⟩ := record_read k h1
  obtain ⟨f6,_,_,_⟩ := record_read k h1
  simp only [Nat.zero_add,Nat.reduceAdd] at f0 f1 f2 f3 f4 f5 f6
  have e := (offset_ok hf).1
  simp [readUnwind,f0,f1,f2,f3,f4,f5,f6,ps,start,readMany,all]
  exact ⟨_,_,⟨rfl,rfl⟩,_,loaded,by simp [e,sorted]⟩

end MachoLink.Tables
