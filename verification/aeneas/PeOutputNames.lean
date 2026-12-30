import PeSectionDiscovery
import SliceParts

/-! The output section and the sort key of each name. -/
open Aeneas Aeneas.Std Result bald_pe_section_discovery PartialLoop SliceParts
namespace PeOutputNames

/-- Output sections whose input sections have orders of their own: `.text`, `.data`, `.rdata`, `.pdata`, `.xdata`, `.eh_frame` and `.fini`. No program walks what is in them by name. -/
def standard : List (List Nat) :=
  [[46,116,101,120,116],[46,100,97,116,97],[46,114,100,97,116,97],[46,112,100,97,116,97],[46,120,100,97,116,97],[46,101,104,95,102,114,97,109,101],[46,102,105,110,105]]

def bytes (s : List Std.U8) : List Nat := s.map (·.val)

theorem branch {α : Type} {c : Prop} [Decidable c] {a b : Result α} {post : α → Prop} (yes : c → Gives a post) (no : ¬c → Gives b post) : Gives (if c then a else b) post := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- The key of a name of eight bytes is those bytes. -/
theorem whole_key (text : Slice Std.U8) (a : Std.Array Std.U8 8#usize) (same : a.val = text.val) : bald_pe_section_order.name_key text = ok (core.num.U64.from_be_bytes a) := by
  have len : text.val.length = 8 := by rw [← same]; exact a.property
  obtain ⟨k,run,is⟩ := Straight.result (p := fun k : Std.U64 => k = core.num.U64.from_be_bytes a) (m := bald_pe_section_order.name_key text) (by
    unfold bald_pe_section_order.name_key
    step*
    congr 1
    refine Std.Array.ext _ _ ?_
    have copied : ∀ x : List Std.U8, x.length = 8 → (List.replicate 8 0#u8).setSlice! 0 x = x := by
      intro x h
      simp [List.setSlice!,h]
    have cut : text.val.take 8 = text.val := List.take_of_length_le (by omega)
    simp_all [List.replicate])
  rw [run,is]

private theorem use {α : Type} {m : Result α} {x : α} {post : α → Prop} (h : m = ok x) (all : Gives m post) : post x := all x h

/-- What GNU's script moves elsewhere has the key of its name, or goes to a standard section. -/
theorem placed_ok (n : Slice Std.U8) (l : Bool) : Gives (gnu_placement n l) fun r => ∀ o k, r = some (o,k) → bald_pe_section_order.name_key n = ok k ∨ bytes o.val ∈ standard := by
  unfold gnu_placement
  refine Gives.step fun key hk => ?_
  repeat' first
    | refine Gives.ret fun o k e => ?_
    | (refine Gives.step fun _ h => ?_; try obtain rfl := ok_same h)
    | refine branch (fun _ => ?_) fun _ => ?_
    | split
  all_goals cases e
  all_goals first
    | exact .inl hk
    | exact .inr (by simp [bytes,standard,Array.to_slice,Array.make])

/-- A slice as long as another that agrees with it up to there is the same. -/
private theorem same_text {out s : Slice Std.U8} {n : Std.Usize} {i : Std.I32} (len : Slice.len out = n) (h : core.intrinsics.slice_prefix_mismatch out s n = ok i) (zero : i = 0#i32) (len' : s.val.length = n.val) : out.val = s.val := by
  unfold core.intrinsics.slice_prefix_mismatch at h
  split at h
  · have e := ok_same h
    split at e
    · rename_i same
      rwa [List.take_of_length_le (by rw [← len]; simp),List.take_of_length_le (by omega)] at same
    · rw [zero] at e; simp at e
  · simp at h

/-- What LLD's MinGW mode does. -/
theorem mingw_ok (n : Slice Std.U8) (c : Bool) : Gives (mingw_output n c) fun r => bald_pe_section_order.name_key n = ok r.2 ∨ bytes r.1.val ∈ standard := by
  unfold mingw_output
  refine Gives.step fun _ _ => Gives.step fun last _ => Gives.step fun out _ => Gives.step fun grouped h1 => Gives.step fun from_ h2 => Gives.step fun key h3 => Gives.ret ?_
  cases grouped with
  | false =>
    obtain rfl := ok_same h2
    exact .inl h3
  | true =>
    refine .inr ?_
    refine use (post := fun b => b = true → bytes out.val ∈ standard) h1 ?_ rfl
    repeat' first
      | refine Gives.ret fun yes => ?_
      | (refine Gives.step fun _ h => ?_; try obtain rfl := ok_same h)
      | refine branch (fun _ => ?_) fun _ => ?_
      | split
    all_goals cases yes
    all_goals
      rw [show bytes out.val = _ from congrArg bytes (same_text ‹_› ‹_› rfl (by simp [Array.to_slice,Array.make]))]
      simp [bytes,standard,Array.to_slice,Array.make]

private theorem allEq (xs ys : List Std.U8) (h : xs.length = ys.length) :
    List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) = ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      simp [ih ys h]
      split <;> simp_all; rfl

private theorem compared {n : Std.Usize} (s : Slice Std.U8) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · exact allEq _ _ (by assumption)
  · rename_i h
    simp [show s.val ≠ a.val from fun e => h (congrArg List.length e)]

/-- The first byte that GNU mode gives the key of `.CRT$XC`, by the byte after `X`. The lists come in this order. -/
def group : Option Std.U8 → Nat
  | some b => if b.val = 67 then 1 else if b.val = 73 then 2 else if b.val = 76 then 3 else if b.val = 80 then 4 else if b.val = 84 then 5 else 6
  | none => 6

/-- What GNU's script orders itself. -/
theorem script_ok (n out : Slice Std.U8) (key : Std.U64) : Gives (script_key n out key) fun k => k = key ∨ bytes out.val ∈ standard ∨ bytes n.val = [46,116,108,115,36,65,65,65] ∨
    n.val.take 5 = [46#u8,67#u8,82#u8,84#u8,36#u8] ∧ k.val = key.val % 2^56 + group n.val[6]? * 2^56 := by
  unfold script_key
  refine Gives.step fun b h1 => ?_
  rw [compared] at h1
  obtain rfl := ok_same h1
  refine branch (fun yes => Gives.ret (.inr (.inl ?_))) fun _ => ?_
  · rw [show out.val = _ by simpa using yes]; simp [bytes,standard]
  refine Gives.step fun b h2 => ?_
  rw [compared] at h2
  obtain rfl := ok_same h2
  refine branch (fun yes => Gives.ret (.inr (.inr (.inl ?_)))) fun _ => ?_
  · rw [show n.val = _ by simpa using yes]; simp [bytes]
  refine Gives.step fun s h3 => ?_
  obtain rfl := ok_same h3
  refine Gives.step fun b h4 => ?_
  refine branch (fun yes => ?_) fun _ => Gives.ret (.inl rfl)
  have front : n.val.take 5 = [46#u8,67#u8,82#u8,84#u8,36#u8] := by
    rw [yes,core.slice.Slice.starts_with_u8] at h4
    have h4 : [46,67,82,84,36] <+: bytes n.val := by simpa [Array.to_slice,Array.make,bytes] using h4
    have h4 := (List.prefix_iff_eq_take.mp h4).symm
    unfold bytes at h4
    rw [← List.map_take] at h4
    exact List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) (h4.trans (by simp))
  refine Gives.step fun o h5 => Gives.step fun g h6 => Gives.step fun low h7 => Gives.step fun high h8 => Gives.ret (.inr (.inr (.inr ⟨front,?_⟩)))
  have ov : o = n.val[6]? := by
    have : ok n.val[6]? = ok o := by simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get] using h5
    exact (ok_same this).symm
  have gv : g.val = group n.val[6]? ∧ g.val ≤ 6 := by
    rw [← ov]
    refine use (post := fun g : Std.U64 => g.val = group o ∧ g.val ≤ 6) h6 ?_
    cases o with
    | none => exact Gives.ret (by simp [group])
    | some b_ =>
      dsimp only
      split
      all_goals first
        | exact Gives.ret ⟨rfl,by decide⟩
        | rename_i a b c d e
          refine Gives.ret ⟨?_,by decide⟩
          have other : ∀ x : Std.U8, b_ ≠ x → b_.val ≠ x.val := fun x ne e => ne (UScalar.eq_of_val_eq e)
          simp only [group]
          rw [ite_eq_right (show b_.val ≠ 67 from other _ a),ite_eq_right (show b_.val ≠ 73 from other _ b),ite_eq_right (show b_.val ≠ 76 from other _ c),
            ite_eq_right (show b_.val ≠ 80 from other _ d),ite_eq_right (show b_.val ≠ 84 from other _ e)]
          rfl
  have lv : low.val = key.val % 2^56 := by
    obtain rfl := ok_same h7
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod key.val 56
  have hv : high.val = g.val * 2^56 := by
    obtain ⟨z,run,zv,bits⟩ := Straight.result (U64.ShiftLeft_IScalar_spec g 56#i32 (by simp) (by simp))
    have zv : z.val = g.val * 2^56 := by
      rw [zv,show U64.size = 2^64 by simp [U64.size,U64.numBits]]
      change (g.val <<< 56) % 2^64 = _
      rw [Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have wrap : Std.U64.wrapping_shl g (IScalar.hcast .U32 56#i32) = z := by rw [Straight.shlU64 _ _ (by simp),← bits]
    rw [show high = z by simp_all [lift]]
    exact zv
  rw [UScalar.val_or,lv,hv,← gv.1,Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by simp)),Nat.add_comm]

/-- **The key of a name,** unless it goes to a standard section: its own, but GNU mode puts the number of the list in place of the first byte of `.CRT$`.
`.tls$AAA` is ahead of `.tls` there, as in GNU's script. -/
theorem keyed_ok (n : Slice Std.U8) (comdat gnu lld mingw : Bool) : Gives (output_of n comdat (gnu,lld,mingw)) fun r =>
    bytes r.1.val ∈ standard ∨ bytes n.val = [46,116,108,115,36,65,65,65] ∨ ∃ key, bald_pe_section_order.name_key n = ok key ∧
      (r.2 = key ∨ n.val.take 5 = [46#u8,67#u8,82#u8,84#u8,36#u8] ∧ r.2.val = key.val % 2^56 + group n.val[6]? * 2^56) := by
  unfold output_of
  refine Gives.step fun ⟨out,key⟩ h1 => ?_
  have first : bald_pe_section_order.name_key n = ok key ∨ bytes out.val ∈ standard := by
    refine use (post := fun r : Slice Std.U8 × Std.U64 => bald_pe_section_order.name_key n = ok r.2 ∨ bytes r.1.val ∈ standard) h1 ?_
    have other : ∀ o : Option (Slice Std.U8 × Std.U64), gnu_placement n lld = ok o → ∀ p, o = some p → bald_pe_section_order.name_key n = ok p.2 ∨ bytes p.1.val ∈ standard :=
      fun o h p e => placed_ok n lld o h p.1 p.2 e
    refine branch (fun eight => Gives.step fun s _ => Gives.step fun b _ => branch (fun _ => Gives.step fun s1 _ => Gives.step fun r hr => Gives.step fun a ha => Gives.step fun k hk => Gives.ret (.inl ?_)) fun _ => ?_) fun _ => ?_
    · obtain rfl := ok_same hk
      refine whole_key n a ?_
      unfold core.array.TryFromArrayCopySlice.try_from at hr
      split at hr
      · obtain rfl := ok_same hr
        obtain rfl := ok_same (show ok _ = ok a from ha)
        exact Std.Array.from_val _ _
      · rename_i no; exact absurd (by simpa using congrArg UScalar.val eight) no
    all_goals
      refine branch (fun _ => mingw_ok n comdat) fun _ => Gives.step fun o h2 => ?_
      cases o with
      | none => exact Gives.step fun s _ => Gives.step fun i h3 => Gives.ret (.inl h3)
      | some p => exact Gives.ret (other _ h2 p rfl)
  refine branch (fun _ => Gives.step fun key1 h2 => Gives.ret ?_) fun _ => Gives.ret ?_
  · rcases first with own | std
    · rcases script_ok n out key key1 h2 with e | e | e | e
      · exact .inr (.inr ⟨key,own,.inl e⟩)
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨key,own,.inr e⟩)
    · exact .inl std
  · rcases first with own | std
    · exact .inr (.inr ⟨key,own,.inl rfl⟩)
    · exact .inl std

#print axioms keyed_ok
end PeOutputNames
