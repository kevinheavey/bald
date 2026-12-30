import Straight
import MachoLinkedit
import MachoLinkBaldReadable

/-! Where the tables of `__LINKEDIT` go. -/
open Aeneas Aeneas.Std Result
open bald_macho_linkedit
namespace MachoLinkeditPlace
set_option linter.unusedSimpArgs false

/-- The next multiple of `n` from `x` on. -/
def up (n x : Nat) : Nat := n*((x+n-1)/n)

/-- Where each table starts that has the sizes `l`, one behind the other. -/
def behind : Nat → List Nat → List Nat
  | at_, [] => [at_]
  | at_, n :: r => at_ :: behind (at_+n) r

/-- Where the tables end. -/
def tail (start : Nat) (l : List Nat) : Nat := start + l.sum

def stringsAt (start : Nat) (l : List Nat) (least : Nat) : Nat := up 8 (max (tail start l) least)

def end_ (start : Nat) (l : List Nat) (least strings : Nat) (signed : Bool) : Nat :=
  if signed then up 16 (stringsAt start l least + strings) else stringsAt start l least + strings

theorem added (x y : Std.U32) : (∃ z, U32.checked_add x y = some z ∧ z.val = x.val + y.val) ∨ (U32.checked_add x y = none ∧ 2^32 ≤ x.val + y.val) := by
  have spec := Std.U32.checked_add_bv_spec x y
  cases e : Std.U32.checked_add x y with
  | none => rw [e] at spec; exact .inr ⟨rfl,by have : Std.U32.max < _ := spec; scalar_tac⟩
  | some z => rw [e] at spec; exact .inl ⟨z,rfl,spec.2.1⟩

theorem rounded (x n : Std.U32) (some_ : 0 < n.val) : (∃ z, U32.checked_next_multiple_of x n = some z ∧ z.val = up n.val x.val) ∨
    (U32.checked_next_multiple_of x n = none ∧ 2^32 ≤ up n.val x.val) := by
  have spec := UScalar.checked_next_multiple_of_spec x n
  have same : UScalar.roundUp x.val n.val = up n.val x.val := rfl
  rw [same] at spec
  change (∃ z, UScalar.checked_next_multiple_of x n = some z ∧ _) ∨ (UScalar.checked_next_multiple_of x n = none ∧ _)
  cases e : UScalar.checked_next_multiple_of x n with
  | none => rw [e] at spec; exact .inr ⟨rfl,by rcases spec with h | h <;> scalar_tac⟩
  | some z => rw [e] at spec; exact .inl ⟨z,rfl,spec.2⟩

/-- `place` puts the tables one behind the other, then the strings at the next multiple of eight from `least` on, and then the
signature at a multiple of sixteen. It refuses exactly if the file ends past 4 GiB. -/
theorem place_exact (start : Std.U32) (sizes : Array Std.U32 9#usize) (least strings : Std.U32) (signed : Bool) :
    let l := sizes.val.map (·.val)
    ∃ r, place start sizes least strings signed = ok r ∧ match r with
      | .Ok a => end_ start.val l least.val strings.val signed < 2^32 ∧
          a.val.map (·.val) = behind start.val (l.take 8) ++ [stringsAt start.val l least.val,end_ start.val l least.val strings.val signed]
      | .Err _ => 2^32 ≤ end_ start.val l least.val strings.val signed := by
  intro l
  have size := sizes.property
  have get (i : Std.Usize) (h : i.val < 9) : ∃ x, Array.index_usize sizes i = ok x ∧ l[i.val]? = some x.val := by
    obtain ⟨x,run,x_⟩ := Straight.result (Array.index_usize_spec sizes i (by simpa using h))
    exact ⟨x,run,by rw [x_,List.getElem?_map,List.getElem?_eq_getElem (by rw [size]; exact h)]; rfl⟩
  obtain ⟨s0,g0,e0⟩ := get 0#usize (by decide)
  obtain ⟨s1,g1,e1⟩ := get 1#usize (by decide)
  obtain ⟨s2,g2,e2⟩ := get 2#usize (by decide)
  obtain ⟨s3,g3,e3⟩ := get 3#usize (by decide)
  obtain ⟨s4,g4,e4⟩ := get 4#usize (by decide)
  obtain ⟨s5,g5,e5⟩ := get 5#usize (by decide)
  obtain ⟨s6,g6,e6⟩ := get 6#usize (by decide)
  obtain ⟨s7,g7,e7⟩ := get 7#usize (by decide)
  obtain ⟨s8,g8,e8⟩ := get 8#usize (by decide)
  have long : l.length = 9 := by simp [l]
  have all : l = [s0.val,s1.val,s2.val,s3.val,s4.val,s5.val,s6.val,s7.val,s8.val] := by
    apply List.ext_getElem?
    intro i
    match i with
    | 0 => exact e0
    | 1 => exact e1
    | 2 => exact e2
    | 3 => exact e3
    | 4 => exact e4
    | 5 => exact e5
    | 6 => exact e6
    | 7 => exact e7
    | 8 => exact e8
    | i+9 => rw [List.getElem?_eq_none (by omega)]; rfl
  clear_value l
  subst all
  have total : tail start.val [s0.val,s1.val,s2.val,s3.val,s4.val,s5.val,s6.val,s7.val,s8.val] =
      start.val+s0.val+s1.val+s2.val+s3.val+s4.val+s5.val+s6.val+s7.val+s8.val := by simp only [tail,List.sum_cons,List.sum_nil]; omega
  have over8 (x : Nat) : x ≤ up 8 x := by unfold up; omega
  have over16 (x : Nat) : x ≤ up 16 x := by unfold up; omega
  simp only [end_,stringsAt,total]
  unfold place
  simp only [g0,g1,g2,g3,g4,g5,g6,g7,g8,lift,bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  have big := over8 (max (start.val+s0.val+s1.val+s2.val+s3.val+s4.val+s5.val+s6.val+s7.val+s8.val) least.val)
  have bigger := over16 (up 8 (max (start.val+s0.val+s1.val+s2.val+s3.val+s4.val+s5.val+s6.val+s7.val+s8.val) least.val) + strings.val)
  rcases added start s0 with ⟨v0,h0,z0⟩ | ⟨h0,z0⟩
  swap
  · simp only [h0,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h0,bind_ok]
  rcases added v0 s1 with ⟨v1,h1,z1⟩ | ⟨h1,z1⟩
  swap
  · simp only [h1,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h1,bind_ok]
  rcases added v1 s2 with ⟨v2,h2,z2⟩ | ⟨h2,z2⟩
  swap
  · simp only [h2,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h2,bind_ok]
  rcases added v2 s3 with ⟨v3,h3,z3⟩ | ⟨h3,z3⟩
  swap
  · simp only [h3,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h3,bind_ok]
  rcases added v3 s4 with ⟨v4,h4,z4⟩ | ⟨h4,z4⟩
  swap
  · simp only [h4,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h4,bind_ok]
  rcases added v4 s5 with ⟨v5,h5,z5⟩ | ⟨h5,z5⟩
  swap
  · simp only [h5,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h5,bind_ok]
  rcases added v5 s6 with ⟨v6,h6,z6⟩ | ⟨h6,z6⟩
  swap
  · simp only [h6,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h6,bind_ok]
  rcases added v6 s7 with ⟨v7,h7,z7⟩ | ⟨h7,z7⟩
  swap
  · simp only [h7,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h7,bind_ok]
  rcases added v7 s8 with ⟨v8,h8,z8⟩ | ⟨h8,z8⟩
  swap
  · simp only [h8,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h8,bind_ok]
  have most : (core.cmp.impls.OrdU32.max v8 least).val = max v8.val least.val := by simp
  have sums : v8.val = start.val+s0.val+s1.val+s2.val+s3.val+s4.val+s5.val+s6.val+s7.val+s8.val := by omega
  rw [← sums] at big bigger ⊢
  rcases rounded (core.cmp.impls.OrdU32.max v8 least) 8#u32 (by decide) with ⟨v9,h9,z9⟩ | ⟨h9,z9⟩ <;> rw [most] at z9
  swap
  · have z9 : 2^32 ≤ up 8 (max v8.val least.val) := z9
    simp only [h9,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  have z9 : v9.val = up 8 (max v8.val least.val) := z9
  simp only [h9,bind_ok]
  rw [← z9] at bigger ⊢
  rcases added v9 strings with ⟨v10,h10,z10⟩ | ⟨h10,z10⟩
  swap
  · simp only [h10,bind_ok]; refine ⟨_,Straight.pass rfl _,?_⟩; dsimp only; split_ifs <;> omega
  simp only [h10,bind_ok]
  rw [← z10] at bigger ⊢
  have places (last : Std.U32) : (Array.make 11#usize [start,v0,v1,v2,v3,v4,v5,v6,v7,v9,last] (by simp)).val.map (·.val) =
      behind start.val ([s0.val,s1.val,s2.val,s3.val,s4.val,s5.val,s6.val,s7.val,s8.val].take 8) ++ [v9.val,last.val] := by
    have raw : (Array.make 11#usize [start,v0,v1,v2,v3,v4,v5,v6,v7,v9,last] (by simp)).val = [start,v0,v1,v2,v3,v4,v5,v6,v7,v9,last] := by
      simp [Array.make]
    rw [raw]
    simp only [List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero,behind,List.cons_append,List.nil_append,z0,z1,z2,z3,z4,z5,z6,z7]
  cases signed with
  | false => exact ⟨_,rfl,v10.hBounds,places v10⟩
  | true =>
    simp only [ite_true]
    rcases rounded v10 16#u32 (by decide) with ⟨v11,h11,z11⟩ | ⟨h11,z11⟩
    swap
    · simp only [h11,bind_ok]; exact ⟨_,Straight.pass rfl _,z11⟩
    have z11 : v11.val = up 16 v10.val := z11
    simp only [h11,bind_ok]
    rw [← z11]
    exact ⟨_,rfl,v11.hBounds,places v11⟩

/-- **The tables follow one another**, from the start of `__LINKEDIT` to the end of the file, whatever is left free for the signature. With one, that starts
at a multiple of sixteen. This is what the header's proof asks for (`Sound.tables` in `MachoReadableStage`). -/
theorem place_follows {start : Std.U32} {sizes : Array Std.U32 9#usize} {least strings : Std.U32} {signed : Bool} {a : Array Std.U32 11#usize}
    (run : place start sizes least strings signed = ok (.Ok a)) {signature : Nat} (none_ : signed = false → signature = 0) :
    ∃ (at_ : List Nat) (names last : Nat), a.val.map (·.val) = at_ ++ [names,last] ∧ at_.length = 9 ∧ (signed = true → last%16 = 0) ∧
      MachoLink.Loads.Follow start.val (at_.zip (sizes.val.map (·.val)) ++ [(names,strings.val)] ++ (if signed then [(last,signature)] else [])) (last+signature) ∧
      names ≤ last ∧ ∀ x ∈ at_, x ≤ last := by
  obtain ⟨r,again,is⟩ := place_exact start sizes least strings signed
  rw [run] at again
  obtain rfl : core.result.Result.Ok a = r := by simpa using again
  obtain ⟨_,is⟩ := is
  have long : (sizes.val.map (·.val)).length = 9 := by simp
  generalize sizes.val.map (·.val) = l at *
  match l, long with
  | [s0,s1,s2,s3,s4,s5,s6,s7,s8], _ =>
    have over8 (x : Nat) : x ≤ up 8 x := by unfold up; omega
    have over16 (x : Nat) : x ≤ up 16 x := by unfold up; omega
    have low := over8 (max (tail start.val [s0,s1,s2,s3,s4,s5,s6,s7,s8]) least.val)
    refine ⟨_,_,_,is,rfl,?_,?_,?_,?_⟩
    · rintro rfl
      show up 16 _%16 = 0
      unfold up; omega
    · simp only [tail,List.sum_cons,List.sum_nil] at low
      have run_ : MachoLink.Loads.Follow start.val ((behind start.val [s0,s1,s2,s3,s4,s5,s6,s7]).zip [s0,s1,s2,s3,s4,s5,s6,s7,s8] ++
          ((stringsAt start.val [s0,s1,s2,s3,s4,s5,s6,s7,s8] least.val,strings.val) ::
            (if signed then [(end_ start.val [s0,s1,s2,s3,s4,s5,s6,s7,s8] least.val strings.val signed,signature)] else [])))
          (end_ start.val [s0,s1,s2,s3,s4,s5,s6,s7,s8] least.val strings.val signed+signature) := by
        refine .inr ⟨Nat.le_refl _,.inr ⟨Nat.le_refl _,.inr ⟨Nat.le_refl _,.inr ⟨Nat.le_refl _,.inr ⟨Nat.le_refl _,.inr ⟨Nat.le_refl _,.inr ⟨Nat.le_refl _,
          .inr ⟨Nat.le_refl _,.inr ⟨Nat.le_refl _,.inr ⟨?_,?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        · simp only [stringsAt,tail,List.sum_cons,List.sum_nil]; omega
        · cases signed with
          | true => exact .inr ⟨over16 _,Nat.le_refl _⟩
          | false => rw [none_ rfl]; exact Nat.le_refl _
      simpa using run_
    · unfold end_; split
      · exact Nat.le_trans (Nat.le_add_right _ _) (over16 _)
      · exact Nat.le_add_right _ _
    · have names : tail start.val [s0,s1,s2,s3,s4,s5,s6,s7,s8] ≤ end_ start.val [s0,s1,s2,s3,s4,s5,s6,s7,s8] least.val strings.val signed := by
        have : tail start.val [s0,s1,s2,s3,s4,s5,s6,s7,s8] ≤ stringsAt start.val [s0,s1,s2,s3,s4,s5,s6,s7,s8] least.val := by unfold stringsAt; omega
        unfold end_; split
        · exact Nat.le_trans this (Nat.le_trans (Nat.le_add_right _ _) (over16 _))
        · omega
      simp only [tail,List.sum_cons,List.sum_nil] at names
      intro x hx
      simp only [behind,List.take,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega

/-- An example: only 8 bytes of strings, and a signature of 48. -/
theorem follows : ∃ (at_ : List Nat) (names last : Nat), at_.length = 9 ∧ last%16 = 0 ∧
    MachoLink.Loads.Follow 0x4000 (at_.zip (List.replicate 9 0) ++ [(names,8),(last,48)]) (last+48) := by
  let none_ : Array Std.U32 9#usize := Array.make 9#usize (List.replicate 9 0#u32) (by simp)
  have zeros : none_.val.map (·.val) = List.replicate 9 0 := by simp [none_]
  obtain ⟨r,run,is⟩ := place_exact 0x4000#u32 none_ 0#u32 8#u32 true
  rw [zeros] at is
  cases r with
  | Err _ =>
    have is : 2^32 ≤ end_ 0x4000 (List.replicate 9 0) 0 8 true := is
    exact absurd is (by decide)
  | Ok a =>
    obtain ⟨at_,names,last,_,long,aligned,f,_⟩ := place_follows run (signature := 48) (fun h => absurd h (by decide))
    rw [zeros] at f
    exact ⟨at_,names,last,long,aligned rfl,by simpa using f⟩

/-- The tables that are written are the payload's, each at its own offset. -/
theorem pieces_exact (l : LinkeditLayout) (p : LinkeditPayload) : ∃ a, LinkeditLayout.pieces l p = ok a ∧
    a.val.map (fun x => (x.1.val,x.2)) = (l.places.val.map (·.val)).zip [p.rebase,p.bind,p.weak_bind,p.chained,p.export,p.function_starts,p.data_in_code,p.symtab,
      p.indirect,p.strtab] := by
  have get (i : Std.Usize) (h : i.val < 11) : Array.index_usize l.places i = ok l.places.val[i.val]! := by
    obtain ⟨x,run,x_⟩ := Straight.result (Array.index_usize_spec l.places i (by simpa using h))
    rw [run,x_,getElem!_pos l.places.val i.val (by simpa using h)]
  unfold LinkeditLayout.pieces
  simp only [lift,bind_ok,get 0#usize (by decide),get 1#usize (by decide),get 2#usize (by decide),get 3#usize (by decide),get 4#usize (by decide),
    get 5#usize (by decide),get 6#usize (by decide),get 7#usize (by decide),get 8#usize (by decide),get 9#usize (by decide)]
  refine ⟨_,rfl,?_⟩
  have long : l.places.val.length = 11 := by simp
  generalize l.places.val = ps at long
  match ps, long with
  | [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10], _ => simp [Array.make]

#print axioms place_exact
#print axioms place_follows
#print axioms follows
#print axioms pieces_exact

end MachoLinkeditPlace
