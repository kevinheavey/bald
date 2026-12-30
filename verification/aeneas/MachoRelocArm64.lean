import MachoRelocPointer
import MachoRelocAims

/-! arm64 relocations of the shipped Rust against the reference's `apply`. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open MachoLink.Reloc (Context Site Resolved Reach Rule Form rule)
namespace MachoRelocArm64
open MachoRelocBytes MachoRelocNames MachoRelocPointer
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

variable {N E : Type} {find : Names N E} {names : N}

/-- An instruction's relocation and its entry in the reference's table. -/
def Entry (kind : Nat) (r : Rule) : Prop :=
  (kind = 2 ∧ r = ⟨.call,.branch,false⟩) ∨ (kind = 3 ∧ r = ⟨.address,.page,false⟩) ∨ (kind = 4 ∧ r = ⟨.address,.low,false⟩) ∨
  (kind = 5 ∧ r = ⟨.slot,.page,true⟩) ∨ (kind = 6 ∧ r = ⟨.slot,.low,true⟩) ∨ (kind = 7 ∧ r = ⟨.slot,.relative 0,false⟩) ∨
  (kind = 8 ∧ r = ⟨.thread,.page,true⟩) ∨ (kind = 9 ∧ r = ⟨.thread,.low,true⟩)

theorem entry_rule {arch : MachoLink.Arch} (arm : arch ≠ .x64) {kind width : Nat} {pcrel : Bool} {minus : Option MachoLink.Target}
    {r : Rule} (h : Entry kind r) : rule arch ⟨kind,width,pcrel,minus⟩ = some r := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases arch <;> first | rfl | exact absurd rfl arm

theorem kind_is {k : Std.U8} {n : Nat} (small : n < 256) (h : k.val = n) : k = ⟨BitVec.ofNat 8 n⟩ :=
  UScalar.eq_of_val_eq (by rw [h]; change n = (BitVec.ofNat 8 n).toNat; rw [BitVec.toNat_ofNat]; omega)

/-- Bald found what the reference's formula refers to, before the field is written. -/
def Meets (find : Names N E) (names : N) (addend : Std.I64) (r : Rule) (x : core.result.Result Aim (Failure E))
    (y : CoreLink.Result (Rule × MachoLink.Reloc.Aim)) : Prop :=
  match y with
  | .ok (r',.address t direct) => r' = r ∧
      ((∃ cell, x = .Ok (.Cell cell) ∧ direct = false ∧ ((Std.U64.wrapping_add_signed cell addend).val : Int) = t % 2 ^ 64) ∨
        ∃ u v, x = .Ok (.Place u direct) ∧ offset find u addend names = ok v ∧ (v.val : Int) = t % 2 ^ 64)
  | .ok _ => False
  | .error _ => ∃ e, x = .Err e

private theorem to_place {c : Context} {i : Nat} {d : Resolved} {reach : Reach} {f : Fixup} {r : Rule}
    (sym : Symbol find names c i d reach f.addend.val) (ordinary : d.descriptor = false) :
    ∃ x, place find names false = ok x ∧ Meets find names f.addend r x
      (c.place (.symbol i) f.addend.val >>= fun t => .ok (r,.address t false)) := by
  have at_ := sym.address
  have found : (∃ u, find.address names = ok (.Ok u)) ∨ (d.home = .outside ∧ ∃ e, find.address names = ok (.Err e)) := by
    cases home : d.home <;> rw [home] at at_
    · obtain ⟨u,run,_⟩ := at_; exact .inl ⟨u,run⟩
    · obtain ⟨u,run,_⟩ := at_; exact .inl ⟨u,run⟩
    · exact .inr ⟨rfl,at_⟩
  rcases found with ⟨u,run⟩ | ⟨home,e,run⟩
  · obtain ⟨t,v,placed,off,is⟩ := offset_is sym ordinary run f.addend
    refine ⟨_,by follow [place,run],?_⟩
    rw [placed]
    exact ⟨rfl,.inr ⟨u,v,rfl,off,is⟩⟩
  · refine ⟨_,by follow [place,run],?_⟩
    simp only [Context.place,sym.known,ordinary,home]
    exact ⟨_,rfl⟩

private theorem home_cell {d : Resolved} {load : Bool} {a : Int} (h : d.home = .outside) :
    MachoLink.Reloc.cell d none load a = .error "only an address in this image can replace a load" := by
  simp only [MachoLink.Reloc.cell,h]

/-- The choice between a symbol, its stub and its slots. -/
theorem aim_is {c : Context} {s : Site} {i : Nat} {d : Resolved} {f : Fixup} {r : Rule} {pcrel : Bool} (arm : c.arch ≠ .x64)
    (entry : Entry f.kind.val r) (sym : Symbol find names c i d r.reach f.addend.val) (stored : Nat) :
    ∃ x, arm64.aim find f.kind f.addend names = ok x ∧
      Meets find names f.addend r x (MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) stored) := by
  have table := entry_rule (width := f.width.val) (pcrel := pcrel) (minus := none) arm entry
  have none_stored : MachoLink.Reloc.implicit c.arch f.kind.val r.form stored = 0 := by
    rcases entry with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      first | rfl | simp [MachoLink.Reloc.implicit,arm]
  have imported := sym.imported
  -- A cell, or the refusal of a load that needs one.
  have celled (o : Option Std.U64) (own : Option Int) (load : Bool) (is : own = o.map (fun u => (u.val : Int)))
      (home : d.home ≠ .outside) (relaxed : own = none → (∃ a, d.home = .image a) ∧ d.coalesced = false ∧ f.addend.val = 0) :
      ∃ x, (match o with
          | some cell => ok (.Ok (.Cell cell))
          | none => if load then place find names true else ok (.Err Failure.NoSlot)) = ok x ∧
        Meets find names f.addend r x (MachoLink.Reloc.cell d own load f.addend.val >>= fun a => .ok (r,a)) := by
    cases o with
    | some cell =>
      subst is
      exact ⟨_,rfl,rfl,.inl ⟨cell,rfl,rfl,wrapped _ _⟩⟩
    | none =>
      subst is
      obtain ⟨⟨a,image⟩,keeps,zero⟩ := relaxed rfl
      cases load with
      | false =>
        simp only [MachoLink.Reloc.cell,Option.map_none,image]
        exact ⟨_,rfl,_,rfl⟩
      | true =>
        have at_ := sym.address
        rw [image] at at_
        obtain ⟨u,run,is,_⟩ := at_
        simp only [MachoLink.Reloc.cell,Option.map_none,image,keeps,zero]
        have zero : f.addend = 0#i64 := IScalar.eq_of_val_eq zero
        refine ⟨_,by follow [place,run],rfl,.inr ⟨u,u,rfl,by simp only [offset,zero,ite_true],?_⟩⟩
        rw [← is]; exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (small64 u)).symm
  have whole : MachoRelocAims.total c (fixup f pcrel (.symbol i)) r stored = f.addend.val := by
    change MachoLink.Reloc.implicit c.arch f.kind.val r.form stored + f.addend.val = _
    rw [none_stored,Int.zero_add]
  rcases entry with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
    have kind := kind_is (by decide) k
  · -- BRANCH26
    have ordinary := sym.ordinary nofun
    rw [MachoRelocAims.called table rfl rfl sym.known ordinary rfl,whole]
    obtain ⟨x,run,meets⟩ := to_place (r := ⟨.call,.branch,false⟩) sym ordinary
    obtain ⟨selector,stub⟩ := sym.stub rfl
    have there (a : Std.U64) (zero : f.addend.val = 0) :
        Meets find names f.addend ⟨.call,.branch,false⟩ (.Ok (.Cell a)) (.ok (⟨.call,.branch,false⟩,.address a.val false)) :=
      ⟨rfl,.inl ⟨a,rfl,rfl,by rw [wrapped,zero,Int.add_zero]⟩⟩
    by_cases zero : f.addend = 0#i64
    · have zero' : f.addend.val = 0 := by rw [zero]; rfl
      by_cases home : d.home = .outside
      · rw [ite_eq_left home] at stub
        obtain ⟨u,found,is,_⟩ := stub
        refine ⟨_,by rw [kind]; follow [arm64.aim,imported,home,zero,found],?_⟩
        simp only [is,zero',Option.isSome_some,Option.map_some,Option.getD_some,and_self,ite_true]; exact there u zero'
      · rw [ite_eq_right home] at stub
        obtain ⟨o,found,is,_⟩ := stub
        cases o with
        | some u =>
          refine ⟨_,by rw [kind]; follow [arm64.aim,imported,home,zero,found],?_⟩
          simp only [is,zero',Option.isSome_some,Option.map_some,Option.getD_some,and_self,ite_true]; exact there u zero'
        | none =>
          refine ⟨x,by rw [kind]; follow [arm64.aim,imported,home,zero,found,selector,run],?_⟩
          rw [is,ite_eq_right (by simp)]; exact meets
    · have other : f.addend.val ≠ 0 := fun h => zero (IScalar.eq_of_val_eq h)
      refine ⟨x,by rw [kind]; follow [arm64.aim,imported,zero,selector,run],?_⟩
      rw [ite_eq_right (fun h => other h.2)]; exact meets
  · -- PAGE21
    have ordinary := sym.ordinary nofun
    rw [MachoRelocAims.placed table rfl rfl sym.known ordinary rfl (fun _ h => by cases h),whole]
    obtain ⟨x,run,meets⟩ := to_place (r := ⟨.address,.page,false⟩) sym ordinary
    exact ⟨x,by rw [kind]; follow [arm64.aim,imported,run],meets⟩
  · -- PAGEOFF12
    have ordinary := sym.ordinary nofun
    rw [MachoRelocAims.placed table rfl rfl sym.known ordinary rfl (fun _ h => by cases h),whole]
    obtain ⟨x,run,meets⟩ := to_place (r := ⟨.address,.low,false⟩) sym ordinary
    exact ⟨x,by rw [kind]; follow [arm64.aim,imported,run],meets⟩
  · -- GOT_LOAD_PAGE21
    rw [MachoRelocAims.slotted table rfl rfl sym.known (sym.ordinary nofun) rfl,whole]
    have slot := sym.slot rfl
    by_cases home : d.home = .outside
    · rw [ite_eq_left home] at slot
      obtain ⟨u,found,is,_⟩ := slot
      refine ⟨.Ok (.Cell u),by rw [kind]; follow [arm64.aim,imported,home,found],?_⟩
      rw [is]; exact ⟨rfl,.inl ⟨u,rfl,rfl,wrapped _ _⟩⟩
    · rw [ite_eq_right home] at slot
      obtain ⟨o,found,is,_⟩ := slot
      obtain ⟨x,run,meets⟩ := celled o d.slot true is home fun h => sym.relaxed (.inl ⟨rfl,h⟩) home
      refine ⟨x,?_,meets⟩
      rw [← run,kind]
      cases o <;> follow [arm64.aim,imported,home,found,bald_macho_types.ARM64_RELOC_POINTER_TO_GOT]
  · -- GOT_LOAD_PAGEOFF12
    rw [MachoRelocAims.slotted table rfl rfl sym.known (sym.ordinary nofun) rfl,whole]
    have slot := sym.slot rfl
    by_cases home : d.home = .outside
    · rw [ite_eq_left home] at slot
      obtain ⟨u,found,is,_⟩ := slot
      refine ⟨.Ok (.Cell u),by rw [kind]; follow [arm64.aim,imported,home,found],?_⟩
      rw [is]; exact ⟨rfl,.inl ⟨u,rfl,rfl,wrapped _ _⟩⟩
    · rw [ite_eq_right home] at slot
      obtain ⟨o,found,is,_⟩ := slot
      obtain ⟨x,run,meets⟩ := celled o d.slot true is home fun h => sym.relaxed (.inl ⟨rfl,h⟩) home
      refine ⟨x,?_,meets⟩
      rw [← run,kind]
      cases o <;> follow [arm64.aim,imported,home,found,bald_macho_types.ARM64_RELOC_POINTER_TO_GOT]
  · -- POINTER_TO_GOT
    rw [MachoRelocAims.slotted table rfl rfl sym.known (sym.ordinary nofun) rfl,whole]
    have slot := sym.slot rfl
    by_cases home : d.home = .outside
    · rw [ite_eq_left home] at slot
      obtain ⟨u,found,is,_⟩ := slot
      refine ⟨.Ok (.Cell u),by rw [kind]; follow [arm64.aim,imported,home,found],?_⟩
      rw [is]; exact ⟨rfl,.inl ⟨u,rfl,rfl,wrapped _ _⟩⟩
    · rw [ite_eq_right home] at slot
      obtain ⟨o,found,is,_⟩ := slot
      obtain ⟨x,run,meets⟩ := celled o d.slot false is home fun h => sym.relaxed (.inl ⟨rfl,h⟩) home
      refine ⟨x,?_,meets⟩
      rw [← run,kind]
      cases o <;> follow [arm64.aim,imported,home,found,bald_macho_types.ARM64_RELOC_POINTER_TO_GOT]
  · -- TLVP_LOAD_PAGE21
    have formula := MachoRelocAims.threaded (s := s) (stored := stored) (f := fixup f pcrel (.symbol i)) table rfl rfl sym.known rfl
    rw [whole] at formula
    obtain ⟨⟨o,found,is,_⟩,⟨y,local_,fine⟩,checked⟩ := sym.thread rfl
    by_cases right : d.descriptor = true ∨ d.home = .outside
    · rw [ite_eq_left right] at formula
      rw [formula]
      cases o with
      | some u =>
        refine ⟨.Ok (.Cell u),by rw [kind]; follow [arm64.aim,imported,found],?_⟩
        rw [is]; exact ⟨rfl,.inl ⟨u,rfl,rfl,wrapped _ _⟩⟩
      | none =>
        by_cases home : d.home = .outside
        · have bad : y ≠ .Ok () := fun h => (fine.mp h).2 home
          cases y with
          | Ok _ => exact absurd rfl bad
          | Err e =>
            refine ⟨_,by rw [kind]; follow [arm64.aim,imported,found,local_],?_⟩
            rw [is,Option.map_none,home_cell home]; exact ⟨_,rfl⟩
        · have good : y = .Ok () := fine.mpr ⟨right.resolve_right home,home⟩
          obtain ⟨x,run,meets⟩ := celled none d.thread true is home
            fun h => sym.relaxed (.inr ⟨rfl,h,right.resolve_right home⟩) home
          exact ⟨x,by rw [← run,kind]; follow [arm64.aim,imported,found,local_,good],meets⟩
    · rw [ite_eq_right right] at formula
      obtain ⟨m,formula⟩ := formula
      rw [formula]
      cases o with
      | some u => exact absurd (checked (by rw [is]; rfl)) right
      | none =>
        cases y with
        | Ok _ => exact absurd (.inl (fine.mp rfl).1) right
        | Err e => exact ⟨_,by rw [kind]; follow [arm64.aim,imported,found,local_],_,rfl⟩
  · -- TLVP_LOAD_PAGEOFF12
    have formula := MachoRelocAims.threaded (s := s) (stored := stored) (f := fixup f pcrel (.symbol i)) table rfl rfl sym.known rfl
    rw [whole] at formula
    obtain ⟨⟨o,found,is,_⟩,⟨y,local_,fine⟩,checked⟩ := sym.thread rfl
    by_cases right : d.descriptor = true ∨ d.home = .outside
    · rw [ite_eq_left right] at formula
      rw [formula]
      cases o with
      | some u =>
        refine ⟨.Ok (.Cell u),by rw [kind]; follow [arm64.aim,imported,found],?_⟩
        rw [is]; exact ⟨rfl,.inl ⟨u,rfl,rfl,wrapped _ _⟩⟩
      | none =>
        by_cases home : d.home = .outside
        · have bad : y ≠ .Ok () := fun h => (fine.mp h).2 home
          cases y with
          | Ok _ => exact absurd rfl bad
          | Err e =>
            refine ⟨_,by rw [kind]; follow [arm64.aim,imported,found,local_],?_⟩
            rw [is,Option.map_none,home_cell home]; exact ⟨_,rfl⟩
        · have good : y = .Ok () := fine.mpr ⟨right.resolve_right home,home⟩
          obtain ⟨x,run,meets⟩ := celled none d.thread true is home
            fun h => sym.relaxed (.inr ⟨rfl,h,right.resolve_right home⟩) home
          exact ⟨x,by rw [← run,kind]; follow [arm64.aim,imported,found,local_,good],meets⟩
    · rw [ite_eq_right right] at formula
      obtain ⟨m,formula⟩ := formula
      rw [formula]
      cases o with
      | some u => exact absurd (checked (by rw [is]; rfl)) right
      | none =>
        cases y with
        | Ok _ => exact absurd (.inl (fine.mp rfl).1) right
        | Err e => exact ⟨_,by rw [kind]; follow [arm64.aim,imported,found,local_],_,rfl⟩

/-- The instruction is one that this kind of field belongs to. The assembler
sees to it, and Bald does not check it. -/
def Suits (form : Form) (old : BitVec 32) : Prop :=
  match form with
  | .branch => MachoLink.Reloc.isBranch old = true
  | .page => MachoLink.Reloc.isAdrp old = true
  | .low => (MachoLink.Reloc.scale old).isSome = true
  | _ => True

theorem word_is {r : Rule} {f : Fixup} (entry : Entry f.kind.val r) (old : Std.U32) (t : Std.U64) (direct : Bool)
    (suits : Suits r.form old.bv) :
    ∃ x, arm64.word E old f t direct = ok x ∧
      MachoRelocWords.Gives (·.val) x (MachoLink.Reloc.lower r.form direct old.val f.place.val t.val) := by
  rcases entry with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
    have kind := kind_is (by decide) k <;> unfold arm64.word <;> rw [kind]
  · obtain ⟨x,run,is⟩ := MachoRelocWords.branch_is (E := E) old f.place t suits
    refine ⟨x,run,?_⟩
    cases direct <;> exact is
  · obtain ⟨x,run,is⟩ := MachoRelocWords.page_is (E := E) old f.place t suits
    refine ⟨x,run,?_⟩
    cases direct <;> exact is
  · exact MachoRelocWords.low_is old t direct _ fun _ => suits
  · obtain ⟨x,run,is⟩ := MachoRelocWords.page_is (E := E) old f.place t suits
    refine ⟨x,run,?_⟩
    cases direct <;> exact is
  · exact MachoRelocWords.low_is old t direct _ fun _ => suits
  · obtain ⟨d,far,vd⟩ := MachoRelocWords.distance_is t f.place
    obtain ⟨x,run,is⟩ := MachoRelocWords.signed32_is (E := E) d
    refine ⟨x,by follow [far,run],?_⟩
    have same : MachoLink.Reloc.lower (.relative 0) direct old.val f.place.val t.val =
        if MachoLink.Reloc.fits 32 ((t.val : Int) - f.place.val) then .ok (BitVec.ofInt 32 ((t.val : Int) - f.place.val)).toNat
        else .error "PC-relative target is out of range" := by
      have prepared : MachoLink.Reloc.lower (.relative 0) direct old.val f.place.val t.val =
        (Form.relative 0).write old.val f.place.val t.val := by cases direct <;> rfl
      rw [prepared]
      simp only [Form.write,Int.natCast_zero,Int.add_zero]
      cases MachoLink.Reloc.fits 32 ((t.val : Int) - f.place.val) <;> rfl
    rw [same,← vd]
    cases h : MachoLink.Reloc.fits 32 d.val <;> simp only [h] at is ⊢ <;> exact is
  · obtain ⟨x,run,is⟩ := MachoRelocWords.page_is (E := E) old f.place t suits
    refine ⟨x,run,?_⟩
    cases direct <;> exact is
  · exact MachoRelocWords.low_is old t direct _ fun _ => suits

theorem store_is {r : Rule} {f : Fixup} (entry : Entry f.kind.val r) (out : Slice Std.U8) (t : Std.U64) (direct : Bool)
    (room : f.at.val + 4 ≤ out.val.length) (suits : Suits r.form (BitVec.ofNat 32 (word out.val f.at.val 4))) :
    ∃ x after, arm64.store E out f t direct = ok (x,after) ∧
      Fills out after x f.at.val 4 (MachoLink.Reloc.lower r.form direct (word out.val f.at.val 4) f.place.val t.val) := by
  obtain ⟨a,back,run,old,same,put⟩ := inside E 4#usize (n := 4) rfl out f.at room
  have value : (core.num.U32.from_le_bytes a).val = word out.val f.at.val 4 := (Stub.word32 a).trans old
  have bits : (core.num.U32.from_le_bytes a).bv = BitVec.ofNat 32 (word out.val f.at.val 4) := by
    rw [← value]; change _ = BitVec.ofNat 32 (core.num.U32.from_le_bytes a).bv.toNat; simp
  obtain ⟨x,made,is⟩ := word_is (E := E) entry (core.num.U32.from_le_bytes a) t direct (bits ▸ suits)
  rw [value] at is
  unfold MachoRelocWords.Gives at is
  split at is
  · rename_i given
    obtain ⟨w,rfl,vw⟩ := is
    refine ⟨_,_,by follow [arm64.store,run,made],?_⟩
    rw [given]
    refine ⟨rfl,room,?_⟩
    have := put (core.num.U32.to_le_bytes w)
    rw [LeFields.value32] at this
    exact (show w.val = _ from vw) ▸ this
  · rename_i given
    obtain ⟨e,rfl⟩ := is
    exact ⟨_,_,by follow [arm64.store,run,made],by rw [given]; exact ⟨_,rfl⟩⟩

variable {T : Type} {sites : section.Sites T N E} {v : T} {index : Std.Usize}

/-- An instruction, or a distance to a slot, after the reference's `aim`. -/
theorem finish {c : Context} {s : Site} {r : Rule} {f : Fixup} {pcrel : Bool} {i : Nat} {out : Slice Std.U8}
    (arm : c.arch ≠ .x64) (entry : Entry f.kind.val r) (place : s.address = f.place.val)
    (room : f.at.val + 4 ≤ out.val.length) (four : f.width.val = 4)
    (suits : Suits r.form (BitVec.ofNat 32 (word out.val f.at.val 4))) (u : Std.U64) (direct : Bool) :
    ∃ x after, arm64.store E out f u direct = ok (x,after) ∧
      Does out after x (do
        CoreLink.require (r.form.width == (fixup f pcrel (.symbol i)).kind.width) "relocation has the wrong width"
        MachoLink.Reloc.emit c s (fixup f pcrel (.symbol i)) (bytes out.val) (word out.val f.at.val 4) r.form (.address u.val direct)) := by
  obtain ⟨x,after,run,is⟩ := store_is (E := E) entry out u direct room suits
  refine ⟨x,after,run,?_⟩
  have shape : r.form.width = 4 ∧ ∀ w, r.form ≠ .number w := by
    rcases entry with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      exact ⟨rfl,fun _ h => by cases h⟩
  have wide : (r.form.width == (fixup f pcrel (.symbol i)).kind.width) = true := by
    rw [shape.1]; exact beq_iff_eq.mpr four.symm
  have x64 : (direct && c.arch == .x64) = false := by simp [arm]
  have emitted : MachoLink.Reloc.emit c s (fixup f pcrel (.symbol i)) (bytes out.val) (word out.val f.at.val 4) r.form (.address u.val direct) =
      (MachoLink.Reloc.lower r.form direct (word out.val f.at.val 4) f.place.val u.val >>= fun w =>
        .ok (.store [⟨f.at.val,4,w⟩])) := by
    unfold MachoLink.Reloc.emit MachoLink.Reloc.store
    rw [place]
    cases form : r.form with
    | number w => exact absurd form (shape.2 w)
    | _ =>
      have four' := shape.1
      rw [form] at four'
      simp only [x64,four']
      rfl
  rw [wide,emitted]
  cases lowered : MachoLink.Reloc.lower r.form direct (word out.val f.at.val 4) f.place.val u.val with
  | error e =>
    rw [lowered] at is
    exact is
  | ok w =>
    rw [lowered] at is
    obtain ⟨done,_,put⟩ := is
    exact ⟨done,(stores_one _ _ _ _).trans put⟩

/-- A call has to go through a thunk, but none serves it. Bald reports that. -/
def Lost (sites : section.Sites T N E) (v : T) (index : Std.Usize) (at_ : Std.U64) (x : core.result.Result Unit (Failure E)) : Prop :=
  ∃ (t : Std.U64) (e : E) (v' : T), sites.route v index at_ t = ok (.Err e,v') ∧ x = .Err (.Name e)

theorem instruction_symbol {via : Int → Int} {c : Context} {s : Site} {i : Nat} {d : Resolved} {r : Rule} {f : Fixup} {pcrel : Bool}
    {out : Slice Std.U8} (arm : c.arch ≠ .x64) (entry : Entry f.kind.val r)
    (sym : Symbol find names c i d r.reach f.addend.val)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.symbol i)) = true) (place : s.address = f.place.val)
    (room : f.at.val + 4 ≤ out.val.length) (four : f.width.val = 4)
    (suits : Suits r.form (BitVec.ofNat 32 (word out.val f.at.val 4)))
    (near : ∀ r' a, MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word out.val f.at.val 4) = .ok (r',a) → Near a)
    {Kept : T → Prop} (kept : Kept v)
    (sent : f.kind.val = 2 → ∀ t : Std.U64, (∃ w v', sites.route v index f.place t = ok (.Ok w,v') ∧ (w.val : Int) = via t.val ∧ Kept v') ∨
      ∃ e v', sites.route v index f.place t = ok (.Err e,v') ∧ Kept v') :
    ∃ x after v', arm64.apply find sites out f names index v = ok (x,after,v') ∧ Kept v' ∧
      (f.kind.val = 2 ∧ Lost sites v index f.place x ∨ Does out after x (applyVia via c s (fixup f pcrel (.symbol i)) (bytes out.val))) := by
  obtain ⟨x,run,meets⟩ := aim_is (s := s) (pcrel := pcrel) arm entry sym (word out.val f.at.val 4)
  have stored : CoreLink.field (bytes out.val) (fixup f pcrel (.symbol i)).offset (fixup f pcrel (.symbol i)).kind.width =
      .ok (word out.val f.at.val 4) := by
    change CoreLink.field _ f.at.val f.width.val = _
    rw [four]; exact read room
  have whole : applyVia via c s (fixup f pcrel (.symbol i)) (bytes out.val) =
      (MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word out.val f.at.val 4) >>= fun (r,a) => do
        CoreLink.require (r.form.width == (fixup f pcrel (.symbol i)).kind.width) "relocation has the wrong width"
        MachoLink.Reloc.emit c s (fixup f pcrel (.symbol i)) (bytes out.val) (word out.val f.at.val 4) r.form (match r.reach, a with
          | .call, .address t direct => .address (via t) direct
          | _, a => a)) := by
    unfold applyVia
    rw [legal,stored]; rfl
  rw [whole]
  cases aimed : MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word out.val f.at.val 4) with
  | error e =>
    rw [aimed] at meets
    obtain ⟨e',rfl⟩ := meets
    exact ⟨_,_,_,by follow [arm64.apply,run],kept,.inr (⟨_,rfl⟩ : ∃ e, core.result.Result.Err _ = .Err e)⟩
  | ok pair =>
    obtain ⟨r',a⟩ := pair
    rw [aimed] at meets
    cases a with
    | constant v => exact meets.elim
    | bound j v => exact meets.elim
    | address t direct =>
      obtain ⟨rfl,meets⟩ := meets
      obtain ⟨lo,hi⟩ := near _ _ aimed
      have exact_ (v : Std.U64) (h : (v.val : Int) = t % 2 ^ 64) : (v.val : Int) = t := by
        rw [h]; exact Int.emod_eq_of_lt lo (by omega)
      have data : f.kind ≠ 0#u8 ∧ f.kind ≠ 11#u8 := by
        constructor <;> (intro h; rw [h] at entry; simp [Entry] at entry)
      -- What happens to the address, whether it comes from a cell or not.
      have rest (u : Std.U64) (is : (u.val : Int) = t) : ∃ x after v',
          (if f.kind = 2#u8 then do
              let (y,v1) ← sites.route v index f.place u
              match y with
              | .Ok target => do
                let (r2,out1) ← arm64.store E out f target direct
                ok (r2,out1,v1)
              | .Err error => ok (.Err (.Name error),out,v1)
            else do
              let (r1,out1) ← arm64.store E out f u direct
              ok (r1,out1,v)) = ok (x,after,v') ∧ Kept v' ∧ (f.kind.val = 2 ∧ Lost sites v index f.place x ∨ Does out after x (do
              CoreLink.require (r'.form.width == (fixup f pcrel (.symbol i)).kind.width) "relocation has the wrong width"
              MachoLink.Reloc.emit c s (fixup f pcrel (.symbol i)) (bytes out.val) (word out.val f.at.val 4) r'.form
                (match r'.reach, MachoLink.Reloc.Aim.address t direct with
                | .call, .address t direct => .address (via t) direct
                | _, a => a))) := by
        by_cases calls : f.kind = 2#u8
        · have reach : r'.reach = .call := by
            rw [calls] at entry
            simp only [Entry] at entry
            rcases entry with ⟨_,rfl⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ <;> first | rfl | exact absurd k (by decide)
          rcases sent (by rw [calls]; rfl) u with ⟨w,v',went,vw,kept'⟩ | ⟨e,v',went,kept'⟩
          swap
          · exact ⟨_,_,v',by simp only [calls,ite_true,went,bind_ok,uncurry]; rfl,kept',.inl ⟨by rw [calls]; rfl,u,e,v',went,rfl⟩⟩
          obtain ⟨x,after,run,does⟩ := finish (E := E) (pcrel := pcrel) (i := i) arm entry place room four suits w direct
          refine ⟨x,after,v',by simp only [calls,ite_true,went,bind_ok,uncurry,run],kept',.inr ?_⟩
          rw [vw,is] at does
          rw [reach]; exact does
        · have reach : r'.reach ≠ .call := by
            rcases entry with ⟨k,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
              first | exact absurd (kind_is (by decide) k) calls | exact nofun
          obtain ⟨x,after,run,does⟩ := finish (E := E) (pcrel := pcrel) (i := i) arm entry place room four suits u direct
          refine ⟨x,after,v,by simp only [calls,ite_false,run,bind_ok,uncurry],kept,.inr ?_⟩
          rw [is] at does
          convert does using 5
          split
          · exact absurd (by assumption) reach
          · rfl
      rcases meets with ⟨cell,rfl,rfl,vc⟩ | ⟨u,v,rfl,off,vv⟩
      · obtain ⟨x,after,v',run',kept',does⟩ := rest _ (exact_ _ vc)
        refine ⟨x,after,v',?_,kept',does⟩
        rw [← run']
        follow [arm64.apply,run,bald_macho_types.ARM64_RELOC_BRANCH26]
      · obtain ⟨x,after,v',run',kept',does⟩ := rest _ (exact_ _ vv)
        refine ⟨x,after,v',?_,kept',does⟩
        rw [← run']
        have no : ∀ g : Bool → Result (core.result.Result Unit (Failure E) × Slice Std.U8 × T),
            (do let b ← (match f.kind with
                  | 0#uscalar => ok true
                  | 11#uscalar => ok true
                  | _ => ok false : Result Bool)
                g b) = g false := by
          intro g
          split
          · exact absurd (by assumption) data.1
          · exact absurd (by assumption) data.2
          · simp only [bind_ok]
        simp only [arm64.apply,run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        refine (no _).trans ?_
        follow [off,bald_macho_types.ARM64_RELOC_BRANCH26]

#print axioms aim_is
#print axioms instruction_symbol

end MachoRelocArm64
