import MachoCutNames

/-! Relocations that name sections come to name pieces, at the same address. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input ParseRun ControlFlow
open MachoInput (Inside recordOf)
open MachoLink.Bald (Follow Around Renamed Held Tells)
open bald_macho_types (RelocationInfo)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The pieces in plain numbers. -/
def plain (pieces : List (alloc.vec.Vec Cell)) : List (List MachoLink.Bald.Piece) := pieces.map fun v => v.val.map cell

/-- What the steps after `number` use of the pieces. -/
structure Sound (old : List MachoSection) (pieces : List (alloc.vec.Vec Cell)) : Prop where
  long : pieces.length = old.length
  full : ∀ v ∈ pieces, v.val ≠ []
  follow : ∀ (k : Nat) (s : MachoSection) v, old[k]? = some s → pieces[k]? = some v → Follow s.size.val 0 (v.val.map cell)
  room : ∀ (k : Nat) (s : MachoSection) v, old[k]? = some s → pieces[k]? = some v → v.val.length ≠ 1 → s.addr.val + s.size.val < 2^64
  small : ∀ v ∈ pieces, ∀ q ∈ v.val, q.2.2.val < 0xffffff

/-- The number of a symbol or a section takes 24 bits. -/
theorem symbolnum_put {x v y : Std.U32} (h : with_symbolnum x v = ok y) : y.val % 2^24 = v.val % 2^24 ∧ y.val / 2^24 = x.val / 2^24 := by
  unfold with_symbolnum at h
  peel h with m not_
  peel h with a keep
  peel h with b new
  cases same not_
  cases same keep
  cases same new
  rw [← same h]
  have mask : (~~~ 16777215#u32).val = 4278190080 := by decide
  have high := x.hBounds
  simp only [UScalarTy.numBits] at high
  rw [UScalar.val_or,UScalar.val_and,UScalar.val_and,mask]
  constructor
  · rw [Nat.or_mod_two_pow,Nat.and_mod_two_pow]
    show _ ||| (v.val &&& (2^24-1)) % 2^24 = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]
    simp
  · rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_or_distrib,Nat.shiftRight_and_distrib,Nat.shiftRight_and_distrib]
    show (x.val >>> 24 &&& (2^8-1)) ||| (v.val >>> 24 &&& 0) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_zero,Nat.or_zero,Nat.shiftRight_eq_div_pow]
    omega

theorem renumbered {r : RelocationInfo} {v y : Std.U32} (small : v.val < 2^24) (h : with_symbolnum r.r_info v = ok y) :
    recordOf { r with r_info := y } = { recordOf r with number := v.val } := by
  obtain ⟨low,high⟩ := symbolnum_put h
  unfold recordOf
  dsimp only
  rw [high,low,Nat.mod_eq_of_lt small]
  have e1 : y.val/2^25 = y.val/2^24/2 := by omega
  have e2 : r.r_info.val/2^25 = r.r_info.val/2^24/2 := by omega
  have e3 : y.val/2^27 = y.val/2^24/8 := by omega
  have e4 : r.r_info.val/2^27 = r.r_info.val/2^24/8 := by omega
  have e5 : y.val/2^28 = y.val/2^24/16 := by omega
  have e6 : r.r_info.val/2^28 = r.r_info.val/2^24/16 := by omega
  rw [e1,e2,e3,e4,e5,e6,high]

theorem less_at_most (a b : Std.U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  change (BitVec.ofNat 64 (max 0 (a.val - b.val))).toNat = _
  have := a.hBounds
  simp only [UScalarTy.numBits] at this
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem around_in {ps : List Cell} {off : Nat} {n : Std.Usize} (h : Around (ps.map cell) off n.val) : ∃ q ∈ ps, q.2.2 = n := by
  obtain ⟨a,b,m,_⟩ := h
  obtain ⟨q,m,e⟩ := List.mem_map.mp m
  exact ⟨q,m,UScalar.eq_of_val_eq (congrArg (·.2.2) e)⟩

/-- What `retarget` does to one relocation. -/
def Retargeted (h : Held) (pieces : List (alloc.vec.Vec Cell)) (d : List Std.U8) (holder : MachoSection) (_ : Nat) (r r' : RelocationInfo) : Prop :=
  r'.r_address = r.r_address ∧ Renamed h (plain pieces) (MachoInput.sectionOf d holder) (recordOf r) (recordOf r')

theorem retarget_ok {cputype : Std.I32} {h : Held} (is : IsArch cputype h.arch) {d : Slice Std.U8} {old : Slice MachoSection} {holder : MachoSection} {pieces : Slice (alloc.vec.Vec Cell)}
    (sound : Sound old.val pieces.val) (sections : h.sections = old.val.map (MachoInput.sectionOf d.val)) (inside : Inside d.val holder) {near near' : Slice Std.Usize} {relocs relocs' : Slice RelocationInfo}
    (low : ∀ r ∈ relocs.val, 0 ≤ r.r_address.val) (run : retarget cputype d old holder pieces near relocs = ok (near',relocs')) :
    Every (Retargeted h pieces.val d.val holder) relocs.val relocs'.val := by
  unfold retarget at run
  two run with it into start
  cases same start
  two run with near1 back all
  cases same run
  unfold retarget_loop at all
  refine loop_ok (Inv := fun x => ∃ k, Walked (Retargeted h pieces.val d.val holder) relocs k x.1 x.2.1) (left := fun x => relocs.val.length - x.1.i)
    (Post := fun x => Every (Retargeted h pieces.val d.val holder) relocs.val x.2.slice.val) ?goes ?stops _ _ ⟨0,.start _ _⟩ all
  case stops =>
    rintro ⟨it,back,near⟩ ⟨near',im⟩ ⟨k,at_⟩ run
    try dsimp only at at_ run ⊢
    unfold retarget_loop.body at run
    three run with o it1 put_ step
    rcases at_.next step with ⟨rfl,_,all⟩ | ⟨r,rfl,hr,next_,more⟩
    · cases same run; exact all
    · exfalso
      try dsimp only at run
      peel run with o1 named
      cases o1 with
      | none => cases same run
      | some t =>
        dsimp only at run
        peel run with v get
        peel run with s whole
        three run with near1 piece back1 chosen
        peel run with i cast_
        peel run with i1 plus1
        peel run with i2 put1
        cases same run
  case goes =>
    rintro ⟨it,back,near⟩ ⟨it',back',near'⟩ ⟨k,at_⟩ run
    try dsimp only at at_ run ⊢
    unfold retarget_loop.body at run
    three run with o it1 put_ step
    rcases at_.next step with ⟨rfl,_,all⟩ | ⟨r,rfl,hr,next_,more⟩
    · cases same run
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    have left_ : relocs.val.length - it1.i < relocs.val.length - it.i := by
      rw [next_,at_.place]; omega
    try dsimp only at run
    peel run with o1 named
    rcases named_piece_ok is sound.full named with ⟨rfl,nothing⟩ | ⟨t,rfl,names_,number,known⟩
    · cases same run
      refine ⟨⟨k+1,more r ⟨rfl,rfl,fun _ => rfl,fun a b ps s hp _ => ?_⟩⟩,left_⟩
      unfold plain at hp
      rw [List.getElem?_map] at hp
      obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp hp
      exact absurd hv (nothing v a b)
    · dsimp only at run
      peel run with v get
      have get := entry get
      peel run with s whole
      three run with near1 piece back1 chosen
      peel run with i cast_
      peel run with i1 plus1
      peel run with i2 put1
      cases same run
      have hold : ∃ s0, old.val[t.val]? = some s0 := ⟨_,List.getElem?_eq_getElem (by rw [← sound.long]; exact known)⟩
      obtain ⟨s0,hs0⟩ := hold
      have mine := List.mem_of_getElem? get
      have full := sound.full v mine
      have follow := sound.follow _ s0 v hs0 get
      have s_ : s = v.slice := (same whole).symm
      subst s_
      -- The number is that of a piece, which holds the address if there are several.
      have good : (∃ q ∈ v.val, q.2.2 = piece) ∧ ((∃ a b, v.val = [(a,b,piece)]) ∨ ∀ x : Int, Tells h.arch (MachoInput.sectionOf d.val holder) (recordOf r) x → s0.addr.val ≤ x →
          x ≤ s0.addr.val + s0.size.val → Around (v.val.map cell) (x-s0.addr.val).toNat piece.val) ∧ ∀ y im, back1 y im = put_ im (some y) := by
        rcases tested chosen with ⟨one,chosen⟩ | ⟨several,chosen⟩
        · three chosen with a b c first
          cases same chosen
          have first := entry first
          have one : v.val.length = 1 := congrArg UScalar.val one
          obtain ⟨q,all⟩ := List.length_eq_one_iff.mp one
          have first : v.val[0]? = some (a,b,piece) := first
          rw [all] at first ⊢
          cases first
          exact ⟨⟨_,List.mem_singleton.mpr rfl,rfl⟩,.inl ⟨_,_,rfl⟩,fun _ _ => rfl⟩
        · peel chosen with address where_
          peel chosen with x given
          peel chosen with s1 get1
          peel chosen with offset less
          two chosen with z back2 open_
          two chosen with piece1 z1 look
          cases same chosen
          have get1 := entry get1
          rw [hs0] at get1
          cases get1
          rw [deref_is] at look
          have found := piece_at_ok follow look full
          refine ⟨around_in found,.inr fun x tells low_ high => ?_,fun _ _ => rfl⟩
          have room := sound.room _ s0 v hs0 get fun e => several (UScalar.eq_of_val_eq e)
          obtain ⟨w,rfl,w_⟩ := address_ok is inside (low r (List.mem_of_getElem? hr)) tells (by omega) (by omega) where_
          have : offset.val = (x-s0.addr.val).toNat := by
            rw [← same less,less_at_most,← same given]
            show w.val - _ = _
            omega
          rw [← this]
          exact found
      obtain ⟨⟨q,mq,rfl⟩,where_,write⟩ := good
      have tiny := sound.small v mine q mq
      have i_ : i.val = q.2.2.val := by
        rw [← same cast_,UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      have i1_ : i1.val = q.2.2.val + 1 := by
        rw [← i_]
        sum32 plus1 using (by simp; omega)
      have new := renumbered (by omega) put1
      refine ⟨⟨k+1,?_⟩,left_⟩
      have walked := more { r with r_info := i2 } ⟨rfl,?_⟩
      · simp only [write]; exact walked
      rw [new]
      refine ⟨rfl,fun no => absurd names_ (by rw [no]; simp),fun _ _ ps s1 hp ht => ?_⟩
      have number_ : (recordOf r).number - 1 = t.val := by omega
      rw [number_] at hp ht
      unfold plain at hp
      rw [List.getElem?_map,get] at hp
      cases hp
      rw [sections,List.getElem?_map,hs0] at ht
      cases ht
      dsimp only
      rw [i1_]
      refine ⟨by omega,⟨_,_,List.mem_map_of_mem mq⟩,?_⟩
      rcases where_ with ⟨a,b,one⟩ | go
      · exact .inl ⟨a.val,b.val,by rw [one]; rfl⟩
      · exact .inr fun x tells a b => go x tells a b

#print axioms retarget_ok

end MachoCut
