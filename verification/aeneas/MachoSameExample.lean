import MachoPointerSame
import MachoPointerExample

/-! What reading, cutting and layout say of the small object in `MachoPointerExample`, so that `same_of` applies to it. -/
open Aeneas Aeneas.Std Lean Elab Tactic Meta Result bald_macho_link_util
open MachoPointerCases hiding object input rows
open MachoPointerFound MachoPointerSpots MachoPointerStage MachoPointerSame
open MachoPointerNeeds (rowOf nameOf Named)
open MachoTwoPointers MachoPointerExample
open MachoLink.Meaning (Seen)
open MachoLink.Bald (Held Parts CutFrom Cuts PieceOf Stands InCut Site shares)
namespace MachoSameExample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Lets the kernel compare two sides, which it does faster than the elaborator. -/
elab "kernel_eq" : tactic => do
  let g ← getMainGoal
  let some (_,l,_) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl l)
  setGoals []

theorem made : MachoLink.Pieces.make link.job.resolved = .ok link.pieces := by kernel_eq

def bare : MachoLink.Section := ⟨"__DATA","__data",0,8,0x100,16,stored16,#[],0,0⟩
def held_ : Held := ⟨.arm64,false,[bare],[[MachoRelocPairs.row far,MachoRelocPairs.row near]],[rowOf (text "_other") other]⟩
def parts_ : Parts := ⟨held_,[[(0,16,0)]],[0]⟩

theorem one {α : Type} {x y : α} {n : Nat} (h : [x][n]? = some y) : n = 0 ∧ x = y := by
  match n with
  | 0 => cases h; exact ⟨rfl,rfl⟩
  | n+1 => cases h

theorem means_ : held_.Means MachoTwoPointers.file where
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
    cases hp
    with_unfolding_all rfl
  symbols k r hr _ := by
    obtain ⟨rfl,rfl⟩ := one hr
    exact ⟨0,undefined_,by with_unfolding_all rfl,rfl,by unfold rowOf; rw [called_]; with_unfolding_all rfl⟩
  total := by with_unfolding_all rfl

theorem cut_ : CutFrom held_ (fun _ _ => False) parts_ where
  arch := rfl
  atoms := rfl
  rows := rfl
  count := rfl
  numbers := rfl
  records := rfl
  follow k s ps hs hp := by
    obtain ⟨rfl,rfl⟩ := one hs
    cases hp
    exact ⟨by simp,rfl,by decide,rfl⟩
  empty k s ps _ hp _ := by
    obtain ⟨rfl,rfl⟩ := one hp
    rfl
  cuts k ps hp q m nz := by
    obtain ⟨rfl,rfl⟩ := one hp
    cases List.mem_singleton.mp m
    exact absurd rfl nz
  parts k s ps hs hp q m := by
    obtain ⟨rfl,rfl⟩ := one hs
    cases hp
    cases List.mem_singleton.mp m
    exact ⟨bare,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,Nat.dvd_refl _,fun h => absurd rfl h⟩
  moved k s rs ps hs hr hp := by
    obtain ⟨rfl,rfl⟩ := one hs
    cases hr
    cases hp
    refine ⟨_,.cons ⟨rfl,fun _ => rfl,fun n => absurd n (by decide +kernel)⟩ (.cons ⟨rfl,fun _ => rfl,fun _ _ ps t hp _ => ?_⟩ .nil),fun q m => ?_⟩
    · have hp : [[((0,16,0) : MachoLink.Bald.Piece)]][0]? = some ps := hp
      cases hp
      exact ⟨by decide +kernel,⟨0,16,by decide +kernel⟩,.inl ⟨0,16,by decide +kernel⟩⟩
    · cases List.mem_singleton.mp m
      rfl
  clear k rs hr before r after eq named nz ps hp more := by
    obtain ⟨_,rfl⟩ := one hp
    exact absurd rfl more
  home := by
    refine ⟨rfl,fun i r n hr plain kind sect hn ps s hp hs => ?_⟩
    obtain ⟨rfl,rfl⟩ := one hr
    exact absurd kind (by with_unfolding_all decide)

theorem cuts_ : Cuts link 0 held_ (fun _ _ => False) parts_ MachoTwoPointers.file := ⟨rfl,means_,cut_,by decide +kernel⟩

theorem stood_ : Stood input x link 0#usize source 0 held_ (fun _ _ => False) parts_ MachoTwoPointers.file where
  object := by rw [objects_val]; rfl
  chosen := rfl
  cuts := cuts_
  arch := rfl
  cpu := rfl
  records n := by
    rw [sections_val]
    match n with
    | 0 => show some _ = some (data.relocs.val.map MachoRelocPairs.row); rw [relocs_val]; rfl
    | n+1 => rfl
  shaped n s sec hs hsec r m := by
    obtain ⟨rfl,rfl⟩ := one hs
    rw [sections_val] at hsec
    cases hsec
    rw [relocs_val] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨by with_unfolding_all rfl,by decide⟩
  bytes n s sec hs hsec _ := by
    obtain ⟨rfl,rfl⟩ := one hs
    exact ⟨source.data,rfl,by rw [data_val]; decide +kernel⟩
  flags n s sec hs hsec := by
    obtain ⟨rfl,rfl⟩ := one hs
    rw [sections_val] at hsec
    cases hsec; rfl
  named n r hr _ := by
    obtain ⟨zero,rfl⟩ := one hr
    obtain rfl : n = 0#u32 := UScalar.eq_of_val_eq zero
    exact ⟨other,text "_other",rfl,named_⟩

/-- A pointer of the claim is one of the two. -/
theorem site_is {s : Seen} {z file : Nat} {q : MachoLink.Fixup} {y stored} (h : Site link s placed places z file q y stored) : file = 0 ∧ Asked z q stored ∧ z = 0x8010+q.offset := by
  cases h with
  | entry at_ => cases at_
  | field is =>
    obtain ⟨rfl,rfl,asked⟩ := field_is is
    exact ⟨rfl,asked,by rcases asked with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> rfl⟩

theorem sound_ (s : Seen) : Sound x link s placed places 0 parts_ MachoTwoPointers.file where
  local_ r m plain := by
    cases List.mem_singleton.mp m
    intro h; exact absurd h (by with_unfolding_all decide)
  global i y at_ _ := by
    match i with
    | 0 => cases at_; exact referent_
    | i+1 => cases at_
  kept _ _ _ _ _ _ _ _ _ _ _ _ h := h
  small z q y stored site := by
    obtain ⟨_,at_,_⟩ := site_is site
    rcases at_ with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> decide +kernel
  threads i p at_ own thread := by
    match i with
    | 0 => cases at_; cases thread
    | i+1 => cases at_

def known (_ : Std.Usize) : Known := ⟨0,parts_,MachoTwoPointers.file⟩

theorem first_object {o : Std.Usize} {obj} (h : input.objects.val[o.val]? = some obj) : o = 0#usize ∧ obj = source := by
  rw [objects_val] at h
  obtain ⟨zero,rfl⟩ := one h
  exact ⟨UScalar.eq_of_val_eq zero,rfl⟩

theorem piece_is {i k : Nat} {s0 t} (h : link.pieces.all[i]? = some (MachoLink.Piece.ofAtom 0 k s0 t)) : i = 0 ∧ k = 0 ∧ t.start = 0 ∧ t.size = 16 := by
  match i with
  | 0 =>
    have e : piece = MachoLink.Piece.ofAtom 0 k s0 t := Option.some.inj h
    exact ⟨rfl,(congrArg MachoLink.Piece.section_ e).symm,(congrArg MachoLink.Piece.start e).symm,(congrArg MachoLink.Piece.size e).symm⟩
  | i+1 => cases h

theorem fields_ (s : Seen) : link.Fields s placed := by
  intro i a at_
  match i with
  | 0 =>
    cases (at_ : some 0x8010 = some a)
    refine ⟨[.pointer ⟨0,.bound 0 0,none⟩,.pointer ⟨8,.here 0x8010,none⟩],?_⟩
    have two : link.pieces.all[0]!.fixups.toList.zipIdx = [(MachoTwoPointers.q0,0),(MachoTwoPointers.q1,1)] := rfl
    unfold MachoLink.Meaning.Link.outputs
    simp only [two,List.mapM_cons,List.mapM_nil]
    rw [show link.pieces.all[0]! = MachoTwoPointers.piece from rfl]
    simp only [show MachoTwoPointers.piece.file = some 0 from rfl,field0 s,field1 s]
    rfl
  | i+1 => cases at_

theorem lies_ (s : Seen) : Lies input x link s placed places known where
  objects o obj h := by
    obtain ⟨rfl,rfl⟩ := first_object h
    exact ⟨_,_,stood_,sound_ s⟩
  found z file q y stored site _ := by
    obtain ⟨rfl,asked,at_⟩ := site_is site
    refine ⟨0#usize,source,q,y,stored,by rw [objects_val]; rfl,site,rfl,by rcases asked with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> exact inside_ (by decide) (by decide),?_⟩
    intro i k s0 t a b n fs v w cut
    obtain ⟨_,_,start_,_⟩ := piece_is cut.piece
    obtain ⟨ps,hps,m⟩ := cut.inside
    obtain ⟨_,rfl⟩ := one hps
    cases List.mem_singleton.mp m
    refine ⟨0#usize,0x8010#u64,rfl,⟨⟨_,here_⟩,owned⟩,?_⟩
    have := cut.same.offset
    rw [at_,cut.from_]
    show 0x8010+(v.offset-t.start) = 0x8010+w.offset
    omega
  back o obj h n start there := by
    obtain ⟨rfl,rfl⟩ := first_object h
    obtain ⟨⟨st,run⟩,_⟩ := there
    obtain ⟨_,rfl⟩ := only_data run
    cases ParFold.same (here_.symm.trans run)
    refine ⟨0,_,_,0,16,0,rfl,fun e => absurd (show "__DATA" = "__DWARF" from e) (by decide),rfl,List.mem_cons_self,rfl,fun i t y at_ _ _ _ _ _ => .inl ?_⟩
    obtain ⟨rfl,_,start_,_⟩ := piece_is at_
    exact ⟨0x8010,rfl,by rw [start_]; rfl⟩
  apart o k j obj sec start p o' k' j' obj' sec' start' p' h h' eq := by
    obtain ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := place_is h <;> obtain ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := place_is h'
    · rfl
    · exact absurd eq (by decide)
    · exact absurd eq (by decide)
    · rfl
  sized o k j obj sec start p h := by
    obtain ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := place_is h <;> decide
  whole z file q y stored site i a at_ _ _ := by
    obtain ⟨_,asked,_⟩ := site_is site
    match i with
    | 0 =>
      rcases asked with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
      · exact ⟨_,_,_,_,far_field s⟩
      · exact ⟨_,_,_,_,near_field s⟩
    | i+1 => cases at_

/-- **`same_of` applies to the small object**, and gives what `righted` starts from. -/
theorem stands (s : Seen) : Same input x link s placed places :=
  same_of (lies_ s) fits (by exact same_.laid) rfl made (by decide) (by decide) (fields_ s)
#print axioms stands

end MachoSameExample
