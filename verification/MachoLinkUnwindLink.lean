import MachoLinkTwoFiles
import MachoLinkHandlers

/-! A small link with compact unwind records, for examples. The program starts at `_main`, whose record names an exception table and the personality function
`own`, which other files can't see. The record of `own` names `_main` as its personality function. -/
namespace MachoLink.UnwindLink
open CoreLink Std MachoLink.Meaning MachoLink.Bald MachoLink.Read
open MachoLink.TwoFiles (file code global one starts coarse strong)

def pointer (offset : Nat) (target : Target) : Fixup := ⟨offset,⟨0,8,false,none⟩,target,0⟩
def fixups : Array Fixup := #[pointer 0 (.section_ 0),pointer 16 (.symbol 1),pointer 24 (.section_ 2),pointer 32 (.symbol 1),pointer 48 (.symbol 0)]
def text (name : String) (address : Nat) : Section := code name 0x80000400 address #[]
def table : Section := { code "__compact_unwind" 0x2000000 16 fixups with
  segment := "__LD", align := 8, size := 64
  data := ⟨#[0,0,0,0,0,0,0,0, 4,0,0,0, 0,0,0,2, 0,0,0,0,0,0,0,0, 8,0,0,0,0,0,0,0,
             0,0,0,0,0,0,0,0, 4,0,0,0, 0,0,0,2, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0]⟩ }
def f : ObjectFile := file "a.o" #[text "__text" 0,text "__own" 4,text "__gcc_except_tab" 8,table] #[global "_main" 0 0 0,⟨"own",.inside 1,4,false,false,0⟩]

def r : Resolved where
  table := { files := #["a.o"], globals := #[{ name := "_main", chosen := some ⟨0,0,strong⟩ }], index := ({} : HashMap String Nat).insert "_main" 0 }
  files := #[f]

/-! ## Resolution -/

theorem index (n : String) : r.table.index[n]? = if n = "_main" then some 0 else none := by
  show (({} : HashMap String Nat).insert "_main" 0)[n]? = _
  rw [HashMap.getElem?_insert]
  simp only [beq_iff_eq,eq_comm (b := n),HashMap.getElem?_empty]
theorem chosen (n : String) : r.chosen n = if n = "_main" then some ⟨0,0,strong⟩ else none := by
  unfold Resolved.chosen Table.find?
  rw [index]
  by_cases h : n = "_main"
  · subst h; rfl
  · rw [ite_eq_right h,ite_eq_right h]; rfl
theorem aliased (n : String) : r.aliased n = none := by
  unfold Resolved.aliased
  rw [chosen]
  by_cases h : n = "_main"
  · subst h; rfl
  · rw [ite_eq_right h]; rfl
theorem named (n : String) : r.named n = .global n := by
  have : r.follow n = n := by
    have next (k : String) : ∃ g : Nat → String → String, r.follow k = g 1 k ∧ ∀ fuel k, g (fuel+1) k = match r.aliased k with | some t => g fuel t | none => k :=
      ⟨_,rfl,fun _ _ => rfl⟩
    obtain ⟨g,is,step⟩ := next n
    rw [is,step,aliased]
  unfold Resolved.named; rw [this]
theorem home_main : r.home (r.named "_main") = .inside 0 0 0 := by
  rw [named]
  unfold Resolved.home
  simp only [show r.chosen "_main" = some ⟨0,0,strong⟩ from chosen _]
  rfl
theorem home_no {n : String} (h : n ≠ "_main") : r.home (r.named n) = .header ∨ r.home (r.named n) = .missing := by
  rw [named]
  unfold Resolved.home
  simp only [show r.chosen n = none from (chosen n).trans (ite_eq_right h)]
  split
  · exact .inl rfl
  · refine .inr ?_
    rw [show r.offered[n]? = none from HashMap.getElem?_empty]
    rfl
/-- Only `_main` is somewhere. -/
theorem home_only {n : String} {k s a : Nat} (h : r.home (r.named n) = .inside k s a) : n = "_main" ∧ k = 0 ∧ s = 0 ∧ a = 0 := by
  by_cases e : n = "_main"
  · subst e; rw [home_main] at h; cases h; exact ⟨rfl,rfl,rfl,rfl⟩
  · rcases home_no e with h' | h' <;> (rw [h'] at h; cases h)

/-! ## Pieces -/

def pieces : Pieces := match Pieces.make r with | .ok x => x | .error _ => {}
theorem made : Pieces.make r = .ok pieces := by
  unfold pieces
  have : (Pieces.make r).isOk = true := by decide +kernel
  cases h : Pieces.make r with
  | ok => rfl
  | error => rw [h] at this; cases this
theorem all_ : pieces.all.map (fun p => (p.file,p.section_,p.start,p.size,p.name,p.flags)) =
    #[(some 0,0,0,4,"__text",0x80000400),(some 0,1,0,4,"__own",0x80000400),(some 0,2,0,4,"__gcc_except_tab",0x80000400)] := by decide +kernel
theorem size : pieces.all.size = 3 := by decide +kernel
theorem bare : pieces.all.map (·.fixups) = #[#[],#[],#[]] := by decide +kernel
/-- Two functions, of which the first has an exception table. -/
theorem functions : pieces.functions.map (fun (f : Function) => (f.piece,f.offset,f.length,f.lsda)) = #[(0,0,4,some (2,0)),(1,0,4,none)] ∧
    pieces.functions.all (fun f => f.frame.isNone) = true := by decide +kernel
theorem person : (pieces.functions[0]!).personality = some (.own 0 1) := by decide +kernel

def link : Link where
  job := { options := { entry := "_main", collect := true }, arch := .arm64, platform := default, linked := #[], resolved := r }
  pieces
  strict := default
  hints := #[]
  unseen := default
def selected : Selected where
  object f := if f = 0 then some 0 else none
  row _ k := some k
  names _ := none
  dropped _ := False

/-! ## What Bald has of the object -/

/-- The records of the table, as they are in the file. -/
def records : List Reloc.Record := [⟨0,1,false,3,false,0⟩,⟨16,1,false,3,true,0⟩,⟨24,3,false,3,false,0⟩,⟨32,1,false,3,true,0⟩,⟨48,0,false,3,true,0⟩]
def bare_table : Section := { table with fixups := #[] }
def held : Held := ⟨.arm64,true,[text "__text" 0,text "__own" 4,text "__gcc_except_tab" 8,bare_table],[[],[],[],records],[⟨"_main",0xf,1,0,0,none⟩,⟨"own",0xe,2,0,4,none⟩]⟩
def parts : Parts := ⟨held,[[(0,4,0)],[(0,4,1)],[(0,4,2)],[(0,64,3)]],[0,1]⟩

theorem four {α : Type} {a b c d y : α} {n : Nat} (h : [a,b,c,d][n]? = some y) : n = 0 ∧ a = y ∨ n = 1 ∧ b = y ∨ n = 2 ∧ c = y ∨ n = 3 ∧ d = y := by
  match n with
  | 0 => cases h; exact .inl ⟨rfl,rfl⟩
  | 1 => cases h; exact .inr (.inl ⟨rfl,rfl⟩)
  | 2 => cases h; exact .inr (.inr (.inl ⟨rfl,rfl⟩))
  | 3 => cases h; exact .inr (.inr (.inr ⟨rfl,rfl⟩))
  | n+4 => cases h

theorem means : held.Means f where
  arch := rfl
  atoms := rfl
  count := rfl
  records := rfl
  sections n s p hs hp := by
    rcases four hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hp <;> exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Nat.dvd_refl _,fun _ => rfl⟩
  fixups n rs p hr hp _ := by
    rcases four hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hp <;> rfl
  symbols k r hr _ := by
    rcases MachoLink.TwoFiles.two hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨0,_,rfl,rfl,rfl⟩
    · exact ⟨1,_,rfl,rfl,rfl⟩
  total := rfl

theorem reads : parts.Reads f where
  follow k s hs _ _ := by
    rcases four (show [text "__text" 0,text "__own" 4,text "__gcc_except_tab" 8,table][k]? = some s from List.getElem?_toArray ▸ hs) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact ⟨_,rfl,by decide,by unfold Follow Follow; decide⟩
  known k ps h := by rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  coarse := coarse (f := f) (ns := [[0],[0],[0],[0,32]]) (by decide +kernel) fun k qs h => by
    rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (intro q hq m hm; cases hm; revert q; decide)
  empty k s ps hs h z := by rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  named k s ps hs _ _ h := by
    rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hs <;> (intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨_,rfl,rfl,rfl⟩)
  fixups k s ps hs loaded _ _ h := by
    rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hs
    case inr.inr.inr => exact absurd loaded (by decide)
    all_goals intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨_,_,rfl,rfl,.nil⟩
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
    rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      (intro a b mem; simp only [List.mem_singleton,Prod.mk.injEq] at mem; obtain ⟨rfl,rfl,rfl⟩ := mem; exact .inl (by decide))

/-- Nothing is cut, so records keep their numbers. -/
theorem alone (s : Section) (r : Reloc.Record) : Renamed held parts.pieces s r r where
  rest := rfl
  same _ := rfl
  named _ no ps t h _ := by
    rcases four h with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ <;> rw [e] <;> exact ⟨no,⟨_,_,List.mem_singleton_self _⟩,.inl ⟨_,_,rfl⟩⟩

theorem cut : CutFrom held (fun _ _ => False) parts where
  arch := rfl
  atoms := rfl
  rows := rfl
  count := rfl
  numbers := rfl
  records := rfl
  follow k s ps hs h := by
    rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hs <;> exact ⟨by decide,by unfold Follow Follow; decide⟩
  cuts k ps h q mem no := by
    rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (rw [List.mem_singleton.mp mem] at no; exact absurd rfl no)
  parts k s ps hs h q mem := by
    rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hs <;> (rw [List.mem_singleton.mp mem]; exact ⟨_,rfl,by constructor <;> decide +kernel⟩)
  moved k s rs ps hs hr h := by
    rcases four h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hs <;> cases hr
    case inr.inr.inr => exact ⟨records,.cons (alone _ _) (.cons (alone _ _) (.cons (alone _ _) (.cons (alone _ _) (.cons (alone _ _) .nil)))),
      fun q mem => by rw [List.mem_singleton.mp mem]; rfl⟩
    all_goals exact ⟨[],.nil,fun q mem => by rw [List.mem_singleton.mp mem]; rfl⟩
  clear k rs _ before r after _ _ _ ps h long := by
    rcases four h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact absurd rfl long
  home := by
    refine ⟨rfl,fun i r n hr _ _ _ hn ps s hp hs => ?_⟩
    rcases MachoLink.TwoFiles.two hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hn <;> cases hp <;> cases hs
    · exact ⟨0,4,by decide,by decide,by decide⟩
    · exact ⟨0,4,by decide,by decide,by decide⟩

/-- Bald has the records in one piece. -/
theorem tabled : ∃ s, UnwindTable parts f table 3 s records :=
  table_of cut means (by decide +kernel) (k := 3) rfl (by decide) rfl rfl ⟨by decide,by decide⟩
    (fun r mem _ => by
      have := (by decide +kernel : ∀ r ∈ records, r.external = true → (field table.data r.offset 8).toOption = some 0) r mem ‹_›
      cases h : field table.data r.offset 8 with
      | error => rw [h] at this; cases this
      | ok v => rw [h] at this; cases this; exact h) (by decide)

theorem compact {n s rs} (h : parts.Compact n s rs) : n = 3 ∧ s = bare_table ∧ rs = records := by
  rcases four h.there with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  case inr.inr.inr => cases h.records; exact ⟨rfl,rfl,rfl⟩
  all_goals exact absurd h.name (by decide)

/-! ## The walk -/

/-- `_main` leads to `own` and to its exception table. -/
def edge (o n m : Nat) : Prop := o = 0 ∧ n = 0 ∧ (m = 1 ∨ m = 2)

/-- Everything stays. -/
def walk : Walked where
  parts o := if o = 0 then some parts else none
  literals _ _ _ := False
  live o n := o = 0 ∧ n < 4
  uses s := s = "_main"
  leads s := if s = "_main" then some (0,0) else none

theorem only {o : Nat} {q : Parts} (h : walk.parts o = some q) : o = 0 ∧ q = parts := by
  unfold walk at h
  dsimp only at h
  split at h
  · next e => cases h; exact ⟨e,rfl⟩
  · cases h
theorem object {f o : Nat} (h : selected.object f = some o) : f = 0 ∧ o = 0 := by
  unfold selected at h
  dsimp only at h
  split at h
  · next e => cases h; exact ⟨e,rfl⟩
  · cases h

theorem leads_to {k n : Nat} {x : Reloc.Record} (hx : records[k]? = some x) (h : parts.Leads x n) : k = 0 ∧ n = 0 ∨ k = 1 ∧ n = 1 ∨ k = 2 ∧ n = 2 ∨ k = 3 ∧ n = 1 ∨ k = 4 ∧ n = 0 := by
  match k with
  | 0 | 2 => cases hx; have h : _ = n+1 := h; simp at h; omega
  | 1 | 3 | 4 => cases hx; obtain ⟨_,_,_,h⟩ := h; cases h; decide
  | k+5 => cases hx

theorem edged : Edged walk.parts edge := by
  intro o q n s rs hq table j room f mf at_ m lead r mr place t lead'
  obtain ⟨rfl,rfl⟩ := only hq
  obtain ⟨rfl,rfl,rfl⟩ := compact table
  have room : (j+1)*32 ≤ 64 := room
  obtain ⟨k,hk⟩ := List.getElem?_of_mem mf
  obtain ⟨k',hk'⟩ := List.getElem?_of_mem mr
  rcases leads_to hk lead with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hk <;> dsimp only at at_ <;>
    rcases leads_to hk' lead' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hk' <;> dsimp only at place <;>
    first
    | omega
    | exact ⟨rfl,rfl,.inl rfl⟩
    | exact ⟨rfl,rfl,.inr rfl⟩
    | (rcases place with place | ⟨_,own⟩
       · omega
       · exact absurd (own rfl _ rfl) (by decide))

theorem unwinds : walk.Unwinds edge where
  edges := edged
  follows o n m _ e := by obtain ⟨rfl,_,e⟩ := e; exact ⟨rfl,by omega⟩
  roots o q n s rs hq table := by
    obtain ⟨rfl,rfl⟩ := only hq
    obtain ⟨rfl,_,_⟩ := compact table
    exact ⟨rfl,by decide⟩
  names o q n s rs hq table _ r mr _ symbolic y hy others := by
    obtain ⟨rfl,rfl⟩ := only hq
    rcases MachoLink.TwoFiles.two hy with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · rfl
    · exact absurd others (by decide)

theorem closed : walk.Closed where
  fields o q n hq live plain e h := by
    obtain ⟨rfl,rfl⟩ := only hq
    have none_ : ∀ {rs : List Reloc.Record} {x}, parts.held.records[n]? = some rs → x ∉ rs := by
      intro rs x hr
      rcases four hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      case inr.inr.inr => exact absurd rfl (plain _ rfl).2
      all_goals simp
    cases h with
    | part hr mem => exact absurd mem (none_ hr)
    | own hr mem => exact absurd mem (none_ hr)
    | literal h => exact h.elim
    | «name» hr mem => exact absurd mem (none_ hr)
  names s r uses to_ := by
    cases uses
    cases to_
    exact ⟨rfl,by decide⟩
  supports o q n s hq hs flag := by
    obtain ⟨rfl,rfl⟩ := only hq
    rcases four hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact absurd rfl flag

/-! ## The link -/

theorem piece {i : Nat} {p : MachoLink.Piece} (h : pieces.all[i]? = some p) : p = pieces.all[i]! ∧ (i = 0 ∨ i = 1 ∨ i = 2) := by
  have lt := (Array.getElem?_eq_some_iff.mp h).1
  rw [size] at lt
  exact ⟨by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]; rfl,by omega⟩

theorem all_reads : walk.Reads link selected where
  files k o g ob hg := by
    obtain ⟨rfl,rfl⟩ := object ob
    cases hg
    exact ⟨parts,rfl,reads⟩
  own k o ob h := by cases h
  aliases k o g i s t ob hg hs loc := by
    obtain ⟨rfl,rfl⟩ := object ob
    cases hg
    match i with
    | 0 | 1 => cases hs; cases loc
    | i+2 => cases hs
  sound := by decide +kernel
  lsda := by decide +kernel
  apart i h := by
    have lt := needs_exists (Pieces.make_lists made) (l := link) (by decide +kernel) h
    rw [show link.pieces.all.size = 3 from size] at lt
    exact (by decide +kernel : ∀ i < 3, pieces.all[i]!.name ≠ "__eh_frame" ∧ pieces.all[i]!.name ≠ "__compact_unwind") i lt

theorem agrees : walk.Agrees link selected where
  leads n k s a o _ home ob := by
    obtain ⟨rfl,rfl⟩ := object ob
    obtain ⟨rfl,_,rfl,rfl⟩ := home_only home
    refine ⟨0,rfl,fun g q s ps hg hq hs hps => ?_⟩
    cases hg; cases hs
    obtain ⟨_,rfl⟩ := only hq
    cases hps
    exact ⟨0,4,by decide,by decide,by decide,.inl (by decide)⟩
  common n c _ home := by
    by_cases e : n = "_main"
    · subst e; have home : r.home (r.named "_main") = _ := home; rw [home_main] at home; cases home
    · rcases home_no e with h | h <;> (have home : r.home (r.named n) = _ := home; rw [h] at home; cases home)
  made n k s a t off _ home none_ := by
    obtain ⟨_,rfl,_,_⟩ := home_only home
    cases none_
  crosses i p k o n t e y hp _ _ _ _ mem := by
    obtain ⟨rfl,which⟩ := piece hp
    have none_ : ∀ i < 3, pieces.all[i]!.fixups.toList = [] := by decide +kernel
    rw [none_ i (by omega)] at mem; cases mem

theorem tidy : Pieces.Tidy pieces r 0 f table where
  plain := by decide
  wide := by decide
  inside i k v h := by
    obtain ⟨y,w,hy,_,_,read,to⟩ := h
    have mem : y ∈ fixups := Array.mem_of_find?_eq_some hy
    have is : y.offset = i := by simpa using Array.find?_some hy
    subst is
    have small : ∀ y ∈ fixups, ∀ w, field table.data y.offset 8 = .ok w → w = if y.offset = 24 then 8 else 0 := fun y m w h => by
      have := (by decide +kernel : ∀ y ∈ fixups, (field table.data y.offset 8).toOption = some (if y.offset = 24 then 8 else 0)) y m
      rw [h] at this; cases this; rfl
    have small := small y mem w read
    subst small
    simp only [fixups,List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> rcases to with ⟨to,rfl⟩ | ⟨j,to,loc,rfl⟩ <;> cases to
    · exact ⟨0,0,_,by decide +kernel,by decide +kernel,rfl,by decide,rfl⟩
    · cases loc; exact ⟨1,0,_,by decide +kernel,by decide +kernel,rfl,by decide,rfl⟩
    · exact ⟨2,0,_,by decide +kernel,by decide +kernel,rfl,by decide,rfl⟩
    · cases loc; exact ⟨1,0,_,by decide +kernel,by decide +kernel,rfl,by decide,rfl⟩
    · cases loc; exact ⟨0,0,_,by decide +kernel,by decide +kernel,rfl,by decide,rfl⟩

theorem file_ {k : Nat} {g : ObjectFile} (h : r.files[k]? = some g) : k = 0 ∧ g = f := by
  match k with
  | 0 => cases h; exact ⟨rfl,rfl⟩
  | k+1 => cases h
theorem table_ {p : Section} (mem : p ∈ f.sections) (unwind : isUnwind p = true) : p = table := by
  have mem : p ∈ [text "__text" 0,text "__own" 4,text "__gcc_except_tab" 8,table] := by simpa [f,file] using mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  case inr.inr.inr => rfl
  all_goals exact absurd unwind (by decide)

/-- **All that `compact` assumes holds here.** So what the two functions need stays, and that is the exception table and `own` for `_main`. -/
theorem holds : (∀ f ∈ pieces.functions, ∀ t ∈ link.handlers f, walk.Keeps link selected t) ∧ link.handlers pieces.functions[0]! = [2,1] := by
  have only_ : ∀ f ∈ pieces.functions, f.frame = none ∧ f.piece < 2 := by decide +kernel
  refine ⟨fun g mem t ht => closed.compact agrees all_reads made unwinds (fun k g hg p mp un => ?_) (by decide) (fun k g hg p mp un => ?_) mem (only_ g mem).1 ?_ t ht t .here,?_⟩
  · obtain ⟨rfl,rfl⟩ := file_ hg
    cases table_ mp un
    obtain ⟨s,tabled⟩ := tabled
    exact ⟨0,parts,3,s,records,rfl,rfl,tabled⟩
  · obtain ⟨rfl,rfl⟩ := file_ hg
    cases table_ mp un
    exact tidy
  · have has : ∀ i < 2, pieces.all[i]!.file = some 0 ∧ pieces.all[i]!.section_ = i ∧ pieces.all[i]!.start = 0 ∧ pieces.all[i]!.size = 4 := by decide +kernel
    generalize e : g.piece = i
    have lt : i < 2 := e ▸ (only_ g mem).2
    obtain ⟨own,sect,start,size⟩ := has i lt
    show match pieces.all[i]!.file with | none => _ | some f => _
    rw [own]
    refine ⟨i,⟨0,parts,[(0,4,i)],0,4,own,rfl,rfl,?_,List.mem_singleton_self _,by rw [show link.pieces.all[i]!.start = 0 from start]; exact Nat.le_refl _,
      by rw [show link.pieces.all[i]!.start = 0 from start,show link.pieces.all[i]!.size = 4 from size]; exact Nat.le_refl _⟩,rfl,by omega⟩
    rw [show link.pieces.all[i]!.section_ = i from sect]
    match i with
    | 0 | 1 => rfl
  · unfold Link.handlers
    rw [show link.pieces = pieces from rfl,person]
    decide +kernel

#print axioms holds
end MachoLink.UnwindLink
