import MachoLinkWalked
import MachoLinkChosen

/-! A small link for examples. File `a.o` has a weak `_f`. File `b.o` has `_g`, which calls `_f`, and a strong `_f` in another section, so that one
counts. The section of `a.o` has S_ATTR_LIVE_SUPPORT. `-alias` gives `_f` a second name `_h`. -/
namespace MachoLink.TwoFiles
open CoreLink Std MachoLink.Meaning

def code (name : String) (flags address : Nat) (fixups : Array Fixup) : Section where
  segment := "__TEXT"
  name
  flags
  align := 4
  address
  size := 4
  data := ⟨#[0,0,0,0]⟩
  fixups
  reserved1 := 0
  reserved2 := 0

def file (path : String) (sections : Array Section) (symbols : Array Symbol) : ObjectFile :=
  { path, arch := .arm64, platforms := [], sections, symbols, atoms := true, options := [], dataInCode := #[] }
def global (name : String) (section_ value desc : Nat) : Symbol := ⟨name,.inside section_,value,true,false,desc⟩
def a : ObjectFile := file "a.o" #[code "__text" 0x88000400 0 #[]] #[global "_f" 0 0 0x80]
def call : Fixup := ⟨0,⟨2,4,true,none⟩,.symbol 1,0⟩
def b : ObjectFile := file "b.o" #[code "__text" 0x80000400 0 #[call],code "__cold" 0x80000400 4 #[]] #[global "_g" 0 0 0,global "_f" 1 4 0]
def second : ObjectFile := file "-alias" #[] #[⟨"_h",.alias "_f",0,true,false,0⟩]

def strong : Claim := {}
def r : Resolved where
  table := { files := #["a.o","b.o","-alias"],
             globals := #[{ name := "_f", chosen := some ⟨1,1,strong⟩ },{ name := "_g", chosen := some ⟨1,0,strong⟩ },{ name := "_h", chosen := some ⟨2,0,strong⟩ }],
             index := ((({} : HashMap String Nat).insert "_f" 0).insert "_g" 1).insert "_h" 2 }
  files := #[a,b,second]

theorem index (n : String) : r.table.index[n]? = if n = "_h" then some 2 else if n = "_g" then some 1 else if n = "_f" then some 0 else none := by
  show ((((({} : HashMap String Nat).insert "_f" 0).insert "_g" 1)).insert "_h" 2)[n]? = _
  rw [HashMap.getElem?_insert,HashMap.getElem?_insert,HashMap.getElem?_insert]
  simp only [beq_iff_eq,eq_comm (b := n),HashMap.getElem?_empty]

/-- One of the three names, or another. -/
theorem names (n : String) : n = "_f" ∨ n = "_g" ∨ n = "_h" ∨ (n ≠ "_f" ∧ n ≠ "_g" ∧ n ≠ "_h") := by
  by_cases f : n = "_f"
  · exact .inl f
  by_cases g : n = "_g"
  · exact .inr (.inl g)
  by_cases h : n = "_h"
  · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr ⟨f,g,h⟩))

theorem found {n : String} {k : Option Nat} (h : r.table.index[n]? = k) : r.chosen n = k.bind fun i => (r.table.globals[i]?).bind (·.chosen) := by
  unfold Resolved.chosen Table.find?
  rw [h]
  cases k <;> rfl

theorem chosen_f : r.chosen "_f" = some ⟨1,1,strong⟩ := found (k := some 0) ((index _).trans (by decide))
theorem chosen_g : r.chosen "_g" = some ⟨1,0,strong⟩ := found (k := some 1) ((index _).trans (by decide))
theorem chosen_h : r.chosen "_h" = some ⟨2,0,strong⟩ := found (k := some 2) ((index _).trans (by decide))
theorem chosen_no {n : String} (h : n ≠ "_f" ∧ n ≠ "_g" ∧ n ≠ "_h") : r.chosen n = none := found (k := none) ((index _).trans (by simp only [h,ite_false]))

theorem exact_ : r.table.Exact := by
  intro n i
  constructor
  · intro h
    rcases names n with rfl | rfl | rfl | no
    · rw [index] at h; cases h; exact ⟨_,rfl,rfl⟩
    · rw [index] at h; cases h; exact ⟨_,rfl,rfl⟩
    · rw [index] at h; cases h; exact ⟨_,rfl,rfl⟩
    · rw [index] at h; simp [no] at h
  · rintro ⟨g,hg,rfl⟩
    match i with
    | 0 => cases hg; exact (index _).trans (by decide)
    | 1 => cases hg; exact (index _).trans (by decide)
    | 2 => cases hg; exact (index _).trans (by decide)
    | i+3 => cases hg

/-- `_h` is an alias, and nothing else is. -/
theorem aliased (n : String) : r.aliased n = if n = "_h" then some "_f" else none := by
  unfold Resolved.aliased
  rcases names n with rfl | rfl | rfl | no
  · rw [chosen_f]; rfl
  · rw [chosen_g]; rfl
  · rw [chosen_h]; rfl
  · rw [chosen_no no,ite_eq_right no.2.2]; rfl

theorem from_ (lax : Bool) : r.From lax [a,b,second] id where
  files i f h := by
    match i with
    | 0 => exact h
    | 1 => exact h
    | 2 => exact h
    | i+3 => cases h
  all p f h := by
    match p with
    | 0 => exact ⟨0,h,rfl⟩
    | 1 => exact ⟨1,h,rfl⟩
    | 2 => exact ⟨2,h,rfl⟩
    | p+3 => cases h
  apart _ _ _ _ h := h
  chosen n := by
    rcases names n with rfl | rfl | rfl | no
    · rw [chosen_f]; cases lax <;> exact ⟨some ⟨1,1,strong⟩,rfl,rfl⟩
    · rw [chosen_g]; cases lax <;> exact ⟨some ⟨1,0,strong⟩,rfl,rfl⟩
    · rw [chosen_h]; cases lax <;> exact ⟨some ⟨2,0,strong⟩,rfl,rfl⟩
    · have none_ : offersOf ([a,b,second].map (·.defines)) n = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨i,o⟩ h => ?_
        obtain ⟨s,hs,ho,e⟩ := mem_offersOf.mp h
        match i with
        | 0 =>
          cases hs
          have ho : o ∈ #[(⟨"_f",0,{ weak := true }⟩ : Offer Claim)] := ho
          simp at ho; subst ho; exact no.1 e.symm
        | 1 =>
          cases hs
          have ho : o ∈ #[(⟨"_g",0,strong⟩ : Offer Claim),⟨"_f",1,strong⟩] := ho
          simp at ho
          rcases ho with rfl | rfl
          · exact no.2.1 e.symm
          · exact no.1 e.symm
        | 2 =>
          cases hs
          have ho : o ∈ #[(⟨"_h",0,strong⟩ : Offer Claim)] := ho
          simp at ho; subst ho; exact no.2.2 e.symm
        | i+3 => cases hs
      rw [none_]
      exact ⟨none,rfl,by rw [chosen_no no]; rfl⟩

/-- An alias in a file has its name. -/
theorem own : ∀ (i j : Nat) (p : ObjectFile) (s : Symbol) t, r.files[i]? = some p → p.symbols[j]? = some s → s.external = true → s.location = .alias t → r.aliased s.name = some t := by
  intro i j p s t hp hs _ loc
  match i, j with
  | 0, 0 => cases hp; cases hs; cases loc
  | 0, j+1 => cases hp; cases hs
  | 1, 0 => cases hp; cases hs; cases loc
  | 1, 1 => cases hp; cases hs; cases loc
  | 1, j+2 => cases hp; cases hs
  | 2, 0 => cases hp; cases hs; cases loc; exact aliased _
  | 2, j+1 => cases hp; cases hs
  | i+3, _ => cases hp

/-! ## What Bald has of the objects -/

open MachoLink.Bald MachoLink.Read

/-- A row of the symbol table. -/
def row (name : String) (section_ value desc : Nat) : Row := ⟨name,0xf,section_,desc,value,none⟩
def branch : Reloc.Record := ⟨0,1,true,2,true,2⟩

/-- Nothing in these files is cut. -/
def heldA : Held := ⟨.arm64,true,[code "__text" 0x88000400 0 #[]],[[]],[row "_f" 1 0 0x80]⟩
def heldB : Held := ⟨.arm64,true,[code "__text" 0x80000400 0 #[],code "__cold" 0x80000400 4 #[]],[[branch],[]],[row "_g" 1 0 0,row "_f" 2 4 0]⟩
def partsA : Parts := ⟨heldA,[[(0,4,0)]],[0]⟩
def partsB : Parts := ⟨heldB,[[(0,4,0)],[(0,4,1)]],[0,1]⟩

/-- The only entry of a list with one. -/
theorem one {α : Type} {x y : α} {n : Nat} (h : [x][n]? = some y) : n = 0 ∧ x = y := by
  match n with
  | 0 => cases h; exact ⟨rfl,rfl⟩
  | n+1 => cases h
theorem two {α : Type} {x z y : α} {n : Nat} (h : [x,z][n]? = some y) : n = 0 ∧ x = y ∨ n = 1 ∧ z = y := by
  match n with
  | 0 => cases h; exact .inl ⟨rfl,rfl⟩
  | 1 => cases h; exact .inr ⟨rfl,rfl⟩
  | n+2 => cases h

theorem meansA : heldA.Means a where
  arch := rfl
  atoms := rfl
  count := rfl
  records := rfl
  sections n s p hs hp := by
    obtain ⟨rfl,rfl⟩ := one hs
    cases hp
    exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Nat.dvd_refl _,fun _ => rfl⟩
  fixups n rs p hr hp _ := by
    obtain ⟨rfl,rfl⟩ := one hr
    cases hp; rfl
  symbols k r hr _ := by
    obtain ⟨rfl,rfl⟩ := one hr
    exact ⟨0,_,rfl,rfl,rfl⟩
  total := rfl

theorem meansB : heldB.Means b where
  arch := rfl
  atoms := rfl
  count := rfl
  records := rfl
  sections n s p hs hp := by
    rcases two hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hp <;> exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Nat.dvd_refl _,fun _ => rfl⟩
  fixups n rs p hr hp _ := by
    rcases two hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hp <;> rfl
  symbols k r hr _ := by
    rcases two hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨0,_,rfl,rfl,rfl⟩
    · exact ⟨1,_,rfl,rfl,rfl⟩
  total := rfl

/-- Where the pieces of each section start. -/
def starts (f : ObjectFile) : List (List Nat) := match f.divide with | .ok x => x.toList.map fun as => as.toList.map (·.start) | .error _ => []

theorem coarse {f : ObjectFile} {ns : List (List Nat)} (h : starts f = ns) {pieces : List (List Bald.Piece)}
    (all : ∀ (k : Nat) qs, pieces[k]? = some qs → ∀ q ∈ qs, ∀ m, ns[k]? = some m → q.1 ∈ m) :
    ∀ (atoms : Array (Array Atom)) (k : Nat) (as : Array Atom) (qs : List Bald.Piece), f.divide = .ok atoms → atoms[k]? = some as → pieces[k]? = some qs → Coarse as qs := by
  intro atoms k as qs ok has hq q mem _
  unfold starts at h
  rw [ok] at h
  have := all k qs hq q mem (as.toList.map (·.start)) (by rw [← h]; simp [has])
  obtain ⟨x,hx,e⟩ := List.mem_map.mp this
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hx
  exact ⟨i,x,by rw [← Array.getElem?_toList]; exact hi,e⟩

theorem readsA : partsA.Reads a where
  follow k s hs _ _ := by obtain ⟨rfl,rfl⟩ := one (show [code "__text" 0x88000400 0 #[]][k]? = some s from List.getElem?_toArray ▸ hs); exact ⟨_,rfl,by decide,by unfold Follow Follow; decide⟩
  known k ps h := by obtain ⟨rfl,rfl⟩ := one h; decide
  coarse := coarse (f := a) (ns := [[0]]) (by decide +kernel) fun k qs h => by obtain ⟨rfl,rfl⟩ := one h; intro q hq m hm; cases hm; revert q; decide
  empty k s ps hs h z := by obtain ⟨rfl,rfl⟩ := one h; decide
  named k s ps hs _ _ h := by
    obtain ⟨rfl,rfl⟩ := one h
    cases hs
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨_,rfl,rfl,rfl⟩
  fixups k s ps hs _ _ _ h := by
    obtain ⟨rfl,rfl⟩ := one h
    cases hs
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨_,_,rfl,rfl,.nil⟩
  rows j i num := by
    match j with
    | 0 =>
      cases num
      exact ⟨_,_,rfl,rfl,rfl,rfl,fun _ => (nomatch ·),fun _ _ => (nomatch ·),fun k loc => by cases loc; exact ⟨rfl,_,_,0,rfl,rfl,rfl,0,4,by decide,by decide,by decide⟩⟩
    | j+1 => cases num
  firm n m h := by
    have none_ : ∀ {rs : List Reloc.Record} {x}, partsA.held.records[n]? = some rs → x ∉ rs := by
      intro rs x hr; obtain ⟨_,rfl⟩ := one hr; simp
    cases h with
    | part hr mem => exact absurd mem (none_ hr)
    | own hr mem => exact absurd mem (none_ hr)
    | literal h => exact h.elim

theorem readsB : partsB.Reads b where
  follow k s hs _ _ := by
    rcases two (show [code "__text" 0x80000400 0 #[call],code "__cold" 0x80000400 4 #[]][k]? = some s from List.getElem?_toArray ▸ hs) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact ⟨_,rfl,by decide,by unfold Follow Follow; decide⟩
  known k ps h := by rcases two h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  coarse := coarse (f := b) (ns := [[0],[0]]) (by decide +kernel) fun k qs h => by rcases two h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (intro q hq m hm; cases hm; revert q; decide)
  empty k s ps hs h z := by rcases two h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  named k s ps hs _ _ h := by
    rcases two h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hs <;> (intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨_,rfl,rfl,rfl⟩)
  fixups k s ps hs _ _ _ h := by
    rcases two h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hs <;> (intro p hp; rw [List.mem_singleton.mp hp]; refine ⟨_,_,rfl,rfl,?_⟩)
    · show Pairs _ [call] (([call] : List Fixup).filter _)
      rw [show ([call] : List Fixup).filter (fun y => decide (0 ≤ y.offset) && decide (y.offset < 4)) = [call] by decide]
      exact .cons ⟨rfl,rfl,rfl,by decide,rfl,rfl,rfl,trivial⟩ .nil
    · exact .nil
  rows j i num := by
    match j with
    | 0 =>
      cases num
      exact ⟨_,_,rfl,rfl,rfl,rfl,fun _ => (nomatch ·),fun _ _ => (nomatch ·),fun k loc => by cases loc; exact ⟨rfl,_,_,0,rfl,rfl,rfl,0,4,by decide,by decide,by decide⟩⟩
    | 1 =>
      cases num
      exact ⟨_,_,rfl,rfl,rfl,rfl,fun _ => (nomatch ·),fun _ _ => (nomatch ·),fun k loc => by cases loc; exact ⟨rfl,_,_,1,rfl,rfl,rfl,0,4,by decide,by decide,by decide⟩⟩
    | j+2 => cases num
  firm n m _ k ps h := by
    rcases two h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (intro a b mem; simp only [List.mem_singleton,Prod.mk.injEq] at mem; obtain ⟨rfl,rfl,rfl⟩ := mem; exact .inl (by decide))

/-- The three pieces of the link: `_f` of `a.o`, and `_g` and `_f` of `b.o`. -/
def pieces : Pieces := match Pieces.make r with | .ok x => x | .error _ => {}
theorem made : Pieces.make r = .ok pieces := by
  unfold pieces
  have : (Pieces.make r).isOk = true := by decide +kernel
  cases h : Pieces.make r with
  | ok => rfl
  | error => rw [h] at this; cases this
theorem all_ : pieces.all.map (fun p => (p.file,p.section_,p.start,p.size,p.name,p.flags)) =
    #[(some 0,0,0,4,"__text",0x88000400),(some 1,0,0,4,"__text",0x80000400),(some 1,1,0,4,"__cold",0x80000400)] := by decide +kernel
theorem fixups : pieces.all.map (·.fixups) = #[#[],#[call],#[]] := by decide +kernel

/-! ## The link -/

/-- With `-dead_strip`, and `_g` is where the program starts. -/
def link : Link where
  job := { options := { entry := "_g", collect := true }, arch := .arm64, platform := default, linked := #[], resolved := r }
  pieces
  strict := default
  hints := #[]
  unseen := default

/-- Bald has no object for the file of `-alias`. -/
def selected : Selected where
  object f := if f < 2 then some f else none
  row _ k := some k
  names _ := none
  dropped _ := False

theorem object {f o : Nat} (h : selected.object f = some o) : f < 2 ∧ o = f := by
  unfold selected at h
  dsimp only at h
  split at h
  · rename_i lt; exact ⟨lt,(Option.some.inj h).symm⟩
  · cases h

theorem follow (n : String) : r.follow n = if n = "_h" then "_f" else n := by
  have next (k : String) : ∃ g : Nat → String → String, r.follow k = g 3 k ∧ ∀ fuel k, g (fuel+1) k = match r.aliased k with | some t => g fuel t | none => k :=
    ⟨_,rfl,fun _ _ => rfl⟩
  obtain ⟨g,is,step⟩ := next n
  rw [is,step,aliased]
  by_cases h : n = "_h"
  · rw [ite_eq_left h,ite_eq_left h]
    dsimp only
    rw [step,aliased]; rfl
  · rw [ite_eq_right h,ite_eq_right h]

theorem follows : ∀ g ∈ r.table.globals.toList, r.Follows g := by
  intro g _ t h
  rw [aliased] at h
  split at h
  · rename_i e; cases h; unfold Resolved.named; rw [e,follow,follow]; simp
  · cases h

theorem home_f {n : String} (h : n = "_f" ∨ n = "_h") : r.home (r.named n) = .inside 1 1 4 := by
  have : r.named n = .global "_f" := by unfold Resolved.named; rw [follow]; rcases h with rfl | rfl <;> rfl
  rw [this]
  unfold Resolved.home
  simp only [chosen_f]
  rfl
theorem home_g : r.home (r.named "_g") = .inside 1 0 0 := by
  have : r.named "_g" = .global "_g" := by unfold Resolved.named; rw [follow]; rfl
  rw [this]
  unfold Resolved.home
  simp only [chosen_g]
  rfl
theorem home_no {n : String} (h : n ≠ "_f" ∧ n ≠ "_g" ∧ n ≠ "_h") : r.home (r.named n) = .header ∨ r.home (r.named n) = .missing := by
  have : r.named n = .global n := by unfold Resolved.named; rw [follow,ite_eq_right h.2.2]
  rw [this]
  unfold Resolved.home
  simp only [chosen_no h]
  split
  · exact .inl rfl
  · refine .inr ?_
    rw [show r.offered[n]? = none from HashMap.getElem?_empty]
    rfl

/-- All names that are somewhere. -/
theorem homes {n : String} : (r.home (r.named n) = .inside 1 1 4 ∧ (n = "_f" ∨ n = "_h")) ∨ (r.home (r.named n) = .inside 1 0 0 ∧ n = "_g") ∨
    r.home (r.named n) = .header ∨ r.home (r.named n) = .missing := by
  rcases names n with rfl | rfl | rfl | no
  · exact .inl ⟨home_f (.inl rfl),.inl rfl⟩
  · exact .inr (.inl ⟨home_g,rfl⟩)
  · exact .inl ⟨home_f (.inr rfl),.inr rfl⟩
  · exact .inr (.inr (home_no no))

theorem asked : link.job.asked link.pieces = [1] := by
  show ([(pieces.of r (r.home (r.named "_g"))).map (·.1)]).filterMap id = [1]
  rw [home_g]
  decide +kernel

theorem size : pieces.all.size = 3 := by decide +kernel
theorem piece {i : Nat} {p : MachoLink.Piece} (h : pieces.all[i]? = some p) : p = pieces.all[i]! ∧ (i = 0 ∨ i = 1 ∨ i = 2) := by
  have lt := (Array.getElem?_eq_some_iff.mp h).1
  rw [size] at lt
  exact ⟨by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]; rfl,by omega⟩
/-- Every piece has a file with an object, and only the second one refers to something. -/
theorem owners : pieces.all[0]!.file = some 0 ∧ pieces.all[1]!.file = some 1 ∧ pieces.all[2]!.file = some 1 := by decide +kernel
theorem refers : pieces.all[0]!.fixups = #[] ∧ pieces.all[1]!.fixups = #[call] ∧ pieces.all[2]!.fixups = #[] := by decide +kernel
theorem ordinary : ∀ i < 3, pieces.all[i]!.name ≠ "__eh_frame" ∧ pieces.all[i]!.name ≠ "__compact_unwind" := by decide +kernel
theorem roots {i : Nat} (lt : i < 3) : link.root pieces.all[i]! = false := by
  have : link.job.root pieces.all[i]! = false := by
    match i with
    | 0 => unfold Job.root; split; · rfl
           decide +kernel
    | 1 => unfold Job.root; split; · rfl
           decide +kernel
    | 2 => unfold Job.root; split; · rfl
           decide +kernel
  unfold Link.root
  rw [this]; rfl
theorem functions : pieces.functions = #[] := by
  have : pieces.functions.isEmpty = true := by decide +kernel
  simpa using this
theorem sound : ∀ g ∈ r.files, g.WellFormed ∧ ∀ s ∈ g.sections, ∀ y ∈ s.fixups, 0 < y.kind.width := by decide +kernel
/-- The call is to `_f`, and no offset leads to a string. -/
theorem goes : ends r.files[1]! call (pieces.all[1]!.address+call.offset) ((CoreLink.field pieces.all[1]!.data call.offset call.kind.width).toOption.getD 0) = [(.symbol 1,0)] := by
  decide +kernel
theorem apart : pieces.apart r 1 1 (pieces.all[1]!.behind r.files[1]! call) 0 = none := by decide +kernel
/-- That is the third piece. -/
theorem leads : link.leadsTo pieces.all[1]! 1 call = [2] := by
  have to_ : pieces.of r (r.home (r.referent 1 1)) = some (2,0) := by
    have : r.referent 1 1 = r.named "_f" := by rfl
    rw [this,home_f (.inl rfl)]
    decide +kernel
  unfold Link.leadsTo
  rw [show link.files[1]! = r.files[1]! from rfl,goes]
  simp only [List.filterMap_cons,List.filterMap_nil]
  unfold Pieces.reach
  rw [show link.pieces = pieces from rfl,show link.job.resolved = r from rfl]
  dsimp only
  rw [apart]
  simp only [to_]
  rfl

end MachoLink.TwoFiles
