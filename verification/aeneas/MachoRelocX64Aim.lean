import MachoRelocX64
import MachoRelocData
import MachoLinkRelocProofs

/-! What an x86-64 relocation refers to, and the whole of `x86_64::apply`. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open MachoLink.Reloc (Context Site Resolved Reach Rule Form rule)
namespace MachoRelocX64
open MachoRelocBytes MachoRelocNames MachoRelocPointer MachoRelocData
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

variable {N E : Type} {find : Names N E} {names : N}

/-- `starts` reads the field that the reference reads. -/
theorem starts_is (out : Slice Std.U8) (p : Std.Usize) (room : p.val + 4 ≤ out.val.length) :
    x86_64.starts out p = ok (decide (word out.val p.val 4 = 0)) := by
  obtain ⟨a,back,run,old,_,_⟩ := inside Unit 4#usize (n := 4) rfl out p room
  have start : p ≤ out.length := by simp only [Slice.length]; omega
  have small : (4#usize : Std.Usize).val ≤ (out.drop p).val.length := by
    change 4 ≤ _; simp; omega
  have got : ∃ c : Std.Array Std.U8 4#usize, core.slice.Slice.first_chunk 4#usize (out.drop p) = ok (some c) ∧
      Stub.unsigned c.val = word out.val p.val 4 := by
    refine ⟨_,by simp only [core.slice.Slice.first_chunk,small,↓reduceDIte]; rfl,?_⟩
    simp [word,Stub.field]
  obtain ⟨c,first,vc⟩ := got
  have value : (core.num.U32.from_le_bytes c).val = word out.val p.val 4 := (Stub.word32 c).trans vc
  have test : (core.num.U32.from_le_bytes c = 0#u32) ↔ word out.val p.val 4 = 0 := by
    rw [← value]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  simp only [x86_64.starts,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,start,ite_true,bind_ok,
    first,lift,test]

/-- The address `addend` past what Bald chose, exactly. -/
theorem cell_exact (cell : Std.U64) (a : Std.I64) (input : Std.U64) :
    ∃ y, x86_64.target find (.Cell cell) a input names = ok y ∧ Exact y (.ok ((cell.val : Int) + a.val)) := by
  obtain ⟨vc,_,_⟩ := WideInts.nat64 cell
  have := a.bv.le_toInt
  have := a.bv.toInt_lt
  have lo : -2 ^ 63 ≤ a.val := a.bv.le_toInt
  have hi : a.val < 2 ^ 63 := a.bv.toInt_lt
  obtain ⟨z,p,p',vz⟩ := WideInts.plus (core.convert.num.FromI128U64.from cell) (core.convert.num.FromI128I64.from a)
    vc (b := a.val) (by simp) (by omega)
  exact ⟨_,by follow [x86_64.target,p,p'],⟨z,rfl,vz⟩,by omega,by omega⟩

/-- The same for a symbol. A constant is read without a sign here. -/
theorem symbol_exact {c : Context} {i : Nat} {d : Resolved} {reach : Reach} {addend : Int} (sym : Symbol find names c i d reach addend)
    (ordinary : d.descriptor = false) (positive : ∀ v, d.home = .constant v → 0 ≤ v) {u : Std.U64}
    (run : find.address names = ok (.Ok u)) (direct : Bool) (a : Std.I64) (input : Std.U64) :
    ∃ y, x86_64.target find (.Place u direct) a input names = ok y ∧ Exact y (c.place (.symbol i) a.val) := by
  obtain ⟨vu,_,big⟩ := WideInts.nat64 u
  have lo : -2 ^ 63 ≤ a.val := a.bv.le_toInt
  have hi : a.val < 2 ^ 63 := a.bv.toInt_lt
  obtain ⟨z,p,p',vz⟩ := WideInts.plus (core.convert.num.FromI128U64.from u) (core.convert.num.FromI128I64.from a)
    vu (b := a.val) (by simp) (by omega)
  have at_ := sym.address
  cases home : d.home with
  | outside =>
    rw [home] at at_
    obtain ⟨e,run'⟩ := at_
    cases once run run'
  | constant v =>
    rw [home] at at_
    obtain ⟨u',run',is⟩ := at_
    cases once run run'
    have placed : c.place (.symbol i) a.val = .ok (v + a.val) := by
      simp only [Context.place,sym.known,ordinary,home]; rfl
    have value : (u.val : Int) = v := by
      have := positive v home
      have small := small64 u
      change ((u.bv : BitVec 64).toNat : Int) < _ at small
      change ((u.bv : BitVec 64).toNat : Int) = v
      rw [BitVec.toInt_eq_toNat_cond] at is
      split_ifs at is <;> omega
    rw [placed]
    have done : ∃ y, x86_64.target find (.Place u direct) a input names = ok y ∧ y = .Ok z := by
      by_cases h : a = 0#i64
      · subst h
        exact ⟨_,by follow [x86_64.target,sym.plain,bne_self_eq_false,p,p'],rfl⟩
      · obtain ⟨o,found,_,is'⟩ := sym.apart a h
        rw [home] at is'
        have : o = none := by simpa using is'
        subst this
        exact ⟨_,by follow [x86_64.target,sym.plain,bne_iff_ne.mpr h,found,p,p'],rfl⟩
    obtain ⟨y,ran,rfl⟩ := done
    exact ⟨_,ran,⟨z,rfl,by rw [vz,value]⟩,by omega,by omega⟩
  | image x =>
    rw [home] at at_
    obtain ⟨u',run',is,_⟩ := at_
    cases once run run'
    have placed : c.place (.symbol i) a.val = .ok (c.offset i x a.val) := by
      simp only [Context.place,sym.known,ordinary,home]; rfl
    rw [placed]
    by_cases h : a = 0#i64
    · subst h
      have zero : (0#i64 : Std.I64).val = 0 := rfl
      have offset_ : c.offset i x (0#i64 : Std.I64).val = z.val := by
        rw [Context.offset,zero,sym.start,vz,zero,is]; rfl
      rw [offset_]
      exact ⟨_,by follow [x86_64.target,sym.plain,bne_self_eq_false,p,p'],⟨z,rfl,rfl⟩,by omega,by omega⟩
    · obtain ⟨o,found,_,is'⟩ := sym.apart a h
      rw [home] at is'
      replace is' : o.map (fun u => (u.val : Int)) = c.apart i a.val := is'
      cases o with
      | none =>
        have offset_ : c.offset i x a.val = z.val := by rw [Context.offset,← is',vz,is]; rfl
        rw [offset_]
        exact ⟨_,by follow [x86_64.target,sym.plain,bne_iff_ne.mpr h,found,p,p'],⟨z,rfl,rfl⟩,by omega,by omega⟩
      | some t =>
        obtain ⟨vt,_,_⟩ := WideInts.nat64 t
        have offset_ : c.offset i x a.val = t.val := by rw [Context.offset,← is']; rfl
        rw [offset_]
        exact ⟨_,by follow [x86_64.target,sym.plain,bne_iff_ne.mpr h,found],⟨_,rfl,vt⟩,by omega,by omega⟩

/-- The same for a section, whose field holds a distance in the object file. -/
theorem section_exact {c : Context} {i : Nat} {base : Std.U64} (sec : Section find names c i base) {u : Std.U64}
    (run : find.address names = ok (.Ok u)) (direct : Bool) (a : Std.I64) (input : Std.U64) :
    ∃ y, x86_64.target find (.Place u direct) a input names = ok y ∧ Exact y (c.place (.section_ i) (a.val + input.val + 4)) := by
  obtain ⟨vu,_,bu⟩ := WideInts.nat64 u
  obtain ⟨vb,_,bb⟩ := WideInts.nat64 base
  obtain ⟨vi,_,bi⟩ := WideInts.nat64 input
  have lo : -2 ^ 63 ≤ a.val := a.bv.le_toInt
  have hi : a.val < 2 ^ 63 := a.bv.toInt_lt
  have four : (4#i128 : Std.I128).val = 4 := rfl
  obtain ⟨m,p1,p1',vm⟩ := WideInts.plus _ _ vi four (by omega)
  obtain ⟨n,p2,p2',vn⟩ := WideInts.plus m (core.convert.num.FromI128I64.from a) vm (b := a.val) (by simp) (by omega)
  rcases sec.place with ⟨u',run',_,all⟩ | ⟨⟨e,no⟩,_⟩
  · cases once run run'
    obtain ⟨y,asked,is⟩ := all n
    have same : n.val = a.val + input.val + 4 := by rw [vn]; omega
    rw [same] at is
    cases there : c.inside i (a.val + input.val + 4) with
    | none =>
      rw [there] at is
      obtain ⟨e,rfl⟩ := is
      refine ⟨_,by follow [x86_64.target,sec.named,p1,p1',p2,p2',asked],?_⟩
      simp only [Context.place,there]
      exact (⟨_,rfl⟩ : ∃ e, core.result.Result.Err _ = .Err e)
    | some b =>
      rw [there] at is
      obtain ⟨rfl,at_⟩ := is
      obtain ⟨q,p3,p3',vq⟩ := WideInts.plus _ n vu rfl (by omega)
      obtain ⟨r,p4,p4',vr⟩ := WideInts.minus q _ vq vb (by omega)
      refine ⟨_,by follow [x86_64.target,sec.named,p1,p1',p2,p2',asked,p3,p3',p4,p4'],?_⟩
      simp only [Context.place,there]
      exact ⟨⟨r,rfl,by rw [vr,at_]; omega⟩,by omega,by omega⟩
  · cases once run no

/-- Bald found what the reference's formula refers to. -/
def Finds (find : Names N E) (names : N) (f : Fixup) (held : Int) (r : Rule) (x : core.result.Result Aim (Failure E))
    (y : CoreLink.Result (Rule × MachoLink.Reloc.Aim)) : Prop :=
  ((∃ e, x = .Err e) ∧ ∃ e, y = .error e) ∨
    ∃ aim goal, ∃ direct : Bool, x = .Ok aim ∧ aim ≠ .Bound ∧ (direct = match aim with | .Place _ d => d | _ => false) ∧
      (direct = true → r.load = true) ∧
      y = (goal >>= fun t => .ok (r,.address t direct)) ∧
      ∀ a : Std.I64, a.val = held → ∃ y, x86_64.target find aim a f.input names = ok y ∧ Exact y goal

theorem finds_cell {f : Fixup} {held : Int} {r : Rule} (u : Std.U64) :
    Finds find names f held r (.Ok (.Cell u)) (.ok (r,.address (u.val + held) false)) :=
  .inr ⟨_,.ok _,false,rfl,nofun,rfl,nofun,rfl,fun a h => by rw [← h]; exact cell_exact u a _⟩

theorem finds_place {c : Context} {i : Nat} {d : Resolved} {reach : Reach} {f : Fixup} {r : Rule} {held : Int}
    (sym : Symbol find names c i d reach held) (ordinary : d.descriptor = false)
    (positive : ∀ v, d.home = .constant v → 0 ≤ v) :
    ∃ x, place find names false = ok x ∧ Finds find names f held r x
      (c.place (.symbol i) held >>= fun t => .ok (r,.address t false)) := by
  have at_ := sym.address
  have found : (∃ u, find.address names = ok (.Ok u)) ∨ (d.home = .outside ∧ ∃ e, find.address names = ok (.Err e)) := by
    cases home : d.home <;> rw [home] at at_
    · obtain ⟨u,run,_⟩ := at_; exact .inl ⟨u,run⟩
    · obtain ⟨u,run,_⟩ := at_; exact .inl ⟨u,run⟩
    · exact .inr ⟨rfl,at_⟩
  rcases found with ⟨u,run⟩ | ⟨home,e,run⟩
  · exact ⟨.Ok (.Place u false),by follow [place,run],.inr ⟨_,_,false,rfl,nofun,rfl,nofun,rfl,fun a h => by
      rw [← h]; exact symbol_exact sym ordinary positive run false a _⟩⟩
  · refine ⟨_,by follow [place,run],.inl ⟨⟨_,rfl⟩,?_⟩⟩
    simp only [Context.place,sym.known,ordinary,home]
    exact ⟨_,rfl⟩

/-- A slot, or the address itself for a load that has none. -/
theorem finds_slot {c : Context} {i : Nat} {d : Resolved} {reach : Reach} {f : Fixup} {r : Rule} {held : Int}
    (sym : Symbol find names c i d reach held) (o : Option Std.U64) (own : Option Int) (load : Bool)
    (is : own = o.map (fun u => (u.val : Int))) (shape : r.load = load)
    (relaxed : own = none → (∃ a, d.home = .image a) ∧ d.coalesced = false ∧ held = 0) :
    ∃ x, (match o with
        | some cell => ok (.Ok (.Cell cell))
        | none => if load then place find names true else ok (.Err Failure.NoSlot)) = ok x ∧
      Finds find names f held r x (MachoLink.Reloc.cell d own load held >>= fun a => .ok (r,a)) := by
  cases o with
  | some cell => subst is; exact ⟨_,rfl,finds_cell cell⟩
  | none =>
    subst is
    obtain ⟨⟨a,image⟩,keeps,zero⟩ := relaxed rfl
    cases load with
    | false =>
      refine ⟨_,rfl,.inl ⟨⟨_,rfl⟩,?_⟩⟩
      simp only [MachoLink.Reloc.cell,Option.map_none,image]
      exact ⟨_,rfl⟩
    | true =>
      have at_ := sym.address
      rw [image] at at_
      obtain ⟨u,run,is,_⟩ := at_
      obtain ⟨vu,_,_⟩ := WideInts.nat64 u
      refine ⟨.Ok (.Place u true),by follow [place,run],.inr ⟨_,.ok a,true,rfl,nofun,rfl,fun _ => shape,?_,fun x h => ?_⟩⟩
      · simp only [MachoLink.Reloc.cell,Option.map_none,image,keeps,zero]; rfl
      · have h : x = 0#i64 := IScalar.eq_of_val_eq (h.trans zero)
        subst h
        obtain ⟨z,p,p',vz⟩ := WideInts.plus (core.convert.num.FromI128U64.from u) (core.convert.num.FromI128I64.from 0#i64)
          vu (b := 0) (by simp) (by omega)
        exact ⟨_,by follow [x86_64.target,sym.plain,bne_self_eq_false,p,p'],⟨z,rfl,by rw [vz,is]; omega⟩,by omega,by omega⟩

theorem aim_symbol {c : Context} {s : Site} {i : Nat} {d : Resolved} {f : Fixup} {r : Rule} {past : Nat} {pcrel : Bool}
    {out : Slice Std.U8} (x64 : c.arch = .x64) (entry : Entry f.kind.val r past) (alone : f.addend.val = 0)
    (room : f.at.val + 4 ≤ out.val.length) (sym : Symbol find names c i d r.reach (held f out past))
    (positive : ∀ v, d.home = .constant v → 0 ≤ v) :
    ∃ x, x86_64.aim find out f names = ok x ∧ Finds find names f (held f out past) r x
      (MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word out.val f.at.val 4)) := by
  have whole : MachoRelocAims.total c (fixup f pcrel (.symbol i)) r (word out.val f.at.val 4) = held f out past := by
    obtain ⟨_,form,_,_⟩ := entry_rule (width := 4) (pcrel := true) (minus := none) entry
    unfold MachoRelocAims.total MachoLink.Reloc.implicit held
    rw [form,x64]
    change _ + f.addend.val = _
    rw [alone]; simp
  have table : rule c.arch (fixup f pcrel (.symbol i)).kind = some r := by rw [x64]; exact (entry_rule entry).1
  have imported := sym.imported
  rcases entry with ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩ <;>
    have kind := kind_is (by decide) k
  · -- SIGNED
    have ordinary := sym.ordinary nofun
    rw [MachoRelocAims.placed table rfl rfl sym.known ordinary rfl (fun _ h => by cases h),whole]
    obtain ⟨x,run,finds⟩ := finds_place (f := f) (r := ⟨.address,.relative 4,false⟩) sym ordinary positive
    exact ⟨x,by rw [← run]; unfold x86_64.aim; rw [kind]; follow [imported],finds⟩
  · -- BRANCH
    have ordinary := sym.ordinary nofun
    rw [MachoRelocAims.called table rfl rfl sym.known ordinary rfl,whole]
    obtain ⟨x,run,finds⟩ := finds_place (f := f) (r := ⟨.call,.relative 4,false⟩) sym ordinary positive
    obtain ⟨selector,stub⟩ := sym.stub rfl
    have small : word out.val f.at.val 4 < 2 ^ 32 := word_lt out.val f.at.val 4
    have empty : word out.val f.at.val 4 = 0 ↔ held f out 4 = 0 := by
      unfold held
      rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
      split_ifs <;> omega
    have starts := starts_is out f.at room
    by_cases zero : word out.val f.at.val 4 = 0
    · have zero' := empty.mp zero
      by_cases home : d.home = .outside
      · rw [ite_eq_left home] at stub
        obtain ⟨u,found,is,_⟩ := stub
        refine ⟨.Ok (.Cell u),by unfold x86_64.aim; rw [kind]; follow [imported,home,starts,zero,found],?_⟩
        rw [is,ite_eq_left (by simp [zero'])]
        have := finds_cell (find := find) (names := names) (f := f) (held := held f out 4) (r := ⟨.call,.relative 4,false⟩) u
        rw [zero',Int.add_zero] at this; rw [zero']; exact this
      · rw [ite_eq_right home] at stub
        obtain ⟨o,found,is,_⟩ := stub
        cases o with
        | some u =>
          refine ⟨.Ok (.Cell u),by unfold x86_64.aim; rw [kind]; follow [imported,home,starts,zero,found],?_⟩
          rw [is,ite_eq_left (by simp [zero'])]
          have := finds_cell (find := find) (names := names) (f := f) (held := held f out 4) (r := ⟨.call,.relative 4,false⟩) u
          rw [zero',Int.add_zero] at this; rw [zero']; exact this
        | none =>
          refine ⟨x,by rw [← run]; unfold x86_64.aim; rw [kind]; follow [imported,home,starts,zero,found,selector],?_⟩
          rw [is,ite_eq_right (by simp)]; exact finds
    · refine ⟨x,by rw [← run]; unfold x86_64.aim; rw [kind]; follow [imported,starts,zero,selector],?_⟩
      rw [ite_eq_right (fun h => zero (empty.mpr h.2))]; exact finds
  · -- GOT_LOAD
    rw [MachoRelocAims.slotted table rfl rfl sym.known (sym.ordinary nofun) rfl,whole]
    have slot := sym.slot rfl
    by_cases home : d.home = .outside
    · rw [ite_eq_left home] at slot
      obtain ⟨u,found,is,_⟩ := slot
      refine ⟨.Ok (.Cell u),by unfold x86_64.aim; rw [kind]; follow [imported,home,found],?_⟩
      rw [is]; exact finds_cell u
    · rw [ite_eq_right home] at slot
      obtain ⟨o,found,is,_⟩ := slot
      obtain ⟨x,run,finds⟩ := finds_slot (f := f) (r := ⟨.slot,.relative 4,true⟩) sym o d.slot true is rfl
        fun h => sym.relaxed (.inl ⟨rfl,h⟩) home
      refine ⟨x,?_,finds⟩
      rw [← run]; unfold x86_64.aim; rw [kind]
      cases o <;> follow [imported,home,found,bald_macho_types.X86_64_RELOC_GOT]
  · -- GOT
    rw [MachoRelocAims.slotted table rfl rfl sym.known (sym.ordinary nofun) rfl,whole]
    have slot := sym.slot rfl
    by_cases home : d.home = .outside
    · rw [ite_eq_left home] at slot
      obtain ⟨u,found,is,_⟩ := slot
      refine ⟨.Ok (.Cell u),by unfold x86_64.aim; rw [kind]; follow [imported,home,found],?_⟩
      rw [is]; exact finds_cell u
    · rw [ite_eq_right home] at slot
      obtain ⟨o,found,is,_⟩ := slot
      obtain ⟨x,run,finds⟩ := finds_slot (f := f) (r := ⟨.slot,.relative 4,false⟩) sym o d.slot false is rfl
        fun h => sym.relaxed (.inl ⟨rfl,h⟩) home
      refine ⟨x,?_,finds⟩
      rw [← run]; unfold x86_64.aim; rw [kind]
      cases o <;> follow [imported,home,found,bald_macho_types.X86_64_RELOC_GOT]
  · -- SIGNED_1
    have ordinary := sym.ordinary nofun
    rw [MachoRelocAims.placed table rfl rfl sym.known ordinary rfl (fun _ h => by cases h),whole]
    obtain ⟨x,run,finds⟩ := finds_place (f := f) (r := ⟨.address,.relative 5,false⟩) sym ordinary positive
    exact ⟨x,by rw [← run]; unfold x86_64.aim; rw [kind]; follow [imported],finds⟩
  · -- SIGNED_2
    have ordinary := sym.ordinary nofun
    rw [MachoRelocAims.placed table rfl rfl sym.known ordinary rfl (fun _ h => by cases h),whole]
    obtain ⟨x,run,finds⟩ := finds_place (f := f) (r := ⟨.address,.relative 6,false⟩) sym ordinary positive
    exact ⟨x,by rw [← run]; unfold x86_64.aim; rw [kind]; follow [imported],finds⟩
  · -- SIGNED_4
    have ordinary := sym.ordinary nofun
    rw [MachoRelocAims.placed table rfl rfl sym.known ordinary rfl (fun _ h => by cases h),whole]
    obtain ⟨x,run,finds⟩ := finds_place (f := f) (r := ⟨.address,.relative 8,false⟩) sym ordinary positive
    exact ⟨x,by rw [← run]; unfold x86_64.aim; rw [kind]; follow [imported],finds⟩
  · -- TLV
    have formula := MachoRelocAims.threaded (s := s) (stored := word out.val f.at.val 4) (f := fixup f pcrel (.symbol i)) table rfl rfl sym.known rfl
    rw [whole] at formula
    obtain ⟨⟨o,found,is,_⟩,⟨y,local_,fine⟩,checked⟩ := sym.thread rfl
    by_cases right : d.descriptor = true ∨ d.home = .outside
    · rw [ite_eq_left right] at formula
      rw [formula]
      cases o with
      | some u =>
        refine ⟨.Ok (.Cell u),by unfold x86_64.aim; rw [kind]; follow [imported,found],?_⟩
        rw [is]; exact finds_cell u
      | none =>
        by_cases home : d.home = .outside
        · have bad : y ≠ .Ok () := fun h => (fine.mp h).2 home
          cases y with
          | Ok _ => exact absurd rfl bad
          | Err e =>
            refine ⟨_,by unfold x86_64.aim; rw [kind]; follow [imported,found,local_],.inl ⟨⟨_,rfl⟩,?_⟩⟩
            rw [is]
            simp only [MachoLink.Reloc.cell,Option.map_none,home]
            exact ⟨_,rfl⟩
        · have good : y = .Ok () := fine.mpr ⟨right.resolve_right home,home⟩
          obtain ⟨x,run,finds⟩ := finds_slot (f := f) (r := ⟨.thread,.relative 4,true⟩) sym none d.thread true is rfl
            fun h => sym.relaxed (.inr ⟨rfl,h,right.resolve_right home⟩) home
          exact ⟨x,by rw [← run]; unfold x86_64.aim; rw [kind]; follow [imported,found,local_,good],finds⟩
    · rw [ite_eq_right right] at formula
      obtain ⟨m,formula⟩ := formula
      rw [formula]
      cases o with
      | some u => exact absurd (checked (by rw [is]; rfl)) right
      | none =>
        cases y with
        | Ok _ => exact absurd (.inl (fine.mp rfl).1) right
        | Err e => exact ⟨_,by unfold x86_64.aim; rw [kind]; follow [imported,found,local_],.inl ⟨⟨_,rfl⟩,_,rfl⟩⟩

/-- What the reference assumes of the code around a field. The assembler
writes GOT_LOAD and TLV only on `movq` from a PC-relative address. -/
structure Code (r : Rule) (f : Fixup) (out : Slice Std.U8) : Prop where
  thread : f.kind.val = 9 → Loads out f.at.val
  load : r.load = true → Loads out f.at.val → ∃ p, MachoLink.Reloc.loadToLea (bytes out.val) f.at.val = .ok p

/-- The reference only takes the opcode that Bald looks for. -/
theorem lea_loads {out : Slice Std.U8} {p : Nat} {q : MachoLink.Reloc.Patch}
    (h : MachoLink.Reloc.loadToLea (bytes out.val) p = .ok q) : q = ⟨p - 2,1,0x8d⟩ ∧ Loads out p := by
  obtain ⟨three,is⟩ := MachoLink.Reloc.loadToLea_patch h
  refine ⟨is,by omega,?_⟩
  obtain ⟨_,h⟩ := MachoLink.Reloc.require_then h
  obtain ⟨before,got,h⟩ := CoreLink.bind_ok.mp h
  have test := (MachoLink.Reloc.require_then h).1
  have opcode : before / 2 ^ 8 % 2 ^ 8 = 0x8b := by
    simp only [Bool.and_eq_true,beq_iff_eq] at test; exact test.1.1.2
  by_cases room : p - 3 + 3 ≤ out.val.length
  · rw [read room] at got
    cases got
    have cut : Stub.field out.val (p - 3) 3 = [out.val[p - 3],out.val[p - 2],out.val[p - 1]] := by
      unfold Stub.field
      apply List.ext_getElem
      · simp; omega
      · intro n h _
        simp at h
        have : n < 3 := h.1
        interval_cases n <;> simp <;> congr 1 <;> omega
    rw [word,cut] at opcode
    simp only [Stub.unsigned] at opcode
    have a : out.val[p - 3].val < 256 := out.val[p - 3].hBounds
    have b : out.val[p - 2].val < 256 := out.val[p - 2].hBounds
    rw [List.getElem?_eq_getElem (by omega)]
    exact congrArg some (UScalar.eq_of_val_eq (by change _ = 139; omega))
  · obtain ⟨e,bad⟩ := unread room
    rw [bad] at got; cases got

theorem lea_is {r : Rule} {f : Fixup} {out : Slice Std.U8} (code : Code r f out) (load : r.load = true) :
    if Loads out f.at.val then MachoLink.Reloc.loadToLea (bytes out.val) f.at.val = .ok ⟨f.at.val - 2,1,0x8d⟩
    else ∃ e, MachoLink.Reloc.loadToLea (bytes out.val) f.at.val = .error e := by
  split
  · rename_i yes
    obtain ⟨p,h⟩ := code.load load yes
    rw [h,(lea_loads h).1]
  · rename_i no
    cases h : MachoLink.Reloc.loadToLea (bytes out.val) f.at.val with
    | ok p => exact absurd (lea_loads h).2 no
    | error e => exact ⟨e,rfl⟩

/-- `apply` once Bald's choice is known. -/
theorem apply_found {c : Context} {s : Site} {f : Fixup} {r : Rule} {past : Nat} {pcrel : Bool} {target : MachoLink.Target}
    {out : Slice Std.U8} (x64 : c.arch = .x64) (entry : Entry f.kind.val r past)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true) (place : s.address = f.place.val)
    (room : f.at.val + 4 ≤ out.val.length) (four : f.width.val = 4) (code : Code r f out)
    {x : core.result.Result Aim (Failure E)} (run : x86_64.aim find out f names = ok x)
    (finds : Finds find names f (held f out past) r x (MachoLink.Reloc.aim c s (fixup f pcrel target) (word out.val f.at.val 4))) :
    ∃ y after, x86_64.apply find out f names = ok (y,after) ∧
      Does out after y (MachoLink.Reloc.apply c s (fixup f pcrel target) (bytes out.val)) := by
  obtain ⟨_,form,_,_⟩ := entry_rule (width := 4) (pcrel := true) (minus := none) entry
  have whole : MachoLink.Reloc.apply c s (fixup f pcrel target) (bytes out.val) =
      (MachoLink.Reloc.aim c s (fixup f pcrel target) (word out.val f.at.val 4) >>= fun (r,a) => do
        CoreLink.require (r.form.width == f.width.val) "relocation has the wrong width"
        MachoLink.Reloc.emit c s (fixup f pcrel target) (bytes out.val) (word out.val f.at.val 4) r.form a) := by
    unfold MachoLink.Reloc.apply
    rw [legal]
    change (CoreLink.field (bytes out.val) f.at.val f.width.val >>= _) = _
    rw [show CoreLink.field (bytes out.val) f.at.val f.width.val = .ok (word out.val f.at.val 4) by rw [four]; exact read room]
    rfl
  rw [whole]
  rcases finds with ⟨⟨e,rfl⟩,e',is⟩ | ⟨aim,goal,direct,rfl,known,flag,loads,is,value⟩
  · rw [is]
    exact ⟨_,_,by follow [x86_64.apply,run],(⟨_,rfl⟩ : ∃ e, core.result.Result.Err _ = .Err e)⟩
  · have lea := fun h => lea_is code (loads h)
    obtain ⟨y,after,ran,does⟩ := store_is (c := c) (s := s) (pcrel := pcrel) (target := target) x64 entry place room aim direct flag
      code.thread lea goal value
    have reaches : x86_64.apply find out f names = x86_64.store find out f aim names := by
      have k : ¬f.kind = 0#u8 := by
        intro h; rw [h] at entry; simp [Entry] at entry
      cases aim with
      | Bound => exact absurd rfl known
      | Cell _ => simp only [x86_64.apply,run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      | Place _ _ => simp only [x86_64.apply,run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bald_macho_types.X86_64_RELOC_UNSIGNED,k,ite_false]
    refine ⟨y,after,reaches.trans ran,?_⟩
    rw [is]
    cases goal with
    | error _ => exact does
    | ok t =>
      change Does out after y (do
        CoreLink.require (r.form.width == f.width.val) "relocation has the wrong width"
        MachoLink.Reloc.emit c s (fixup f pcrel target) (bytes out.val) (word out.val f.at.val 4) r.form (.address t direct))
      rw [form,four]
      exact does

theorem relative_symbol {c : Context} {s : Site} {i : Nat} {d : Resolved} {f : Fixup} {r : Rule} {past : Nat} {pcrel : Bool}
    {out : Slice Std.U8} (x64 : c.arch = .x64) (entry : Entry f.kind.val r past) (alone : f.addend.val = 0)
    (sym : Symbol find names c i d r.reach (held f out past)) (positive : ∀ v, d.home = .constant v → 0 ≤ v)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.symbol i)) = true) (place : s.address = f.place.val)
    (room : f.at.val + 4 ≤ out.val.length) (four : f.width.val = 4) (code : Code r f out) :
    ∃ y after, x86_64.apply find out f names = ok (y,after) ∧
      Does out after y (MachoLink.Reloc.apply c s (fixup f pcrel (.symbol i)) (bytes out.val)) := by
  obtain ⟨x,run,finds⟩ := aim_symbol (s := s) (pcrel := pcrel) x64 entry alone room sym positive
  exact apply_found x64 entry legal place room four code run finds

/-- A distance to a place in a section, which the field holds as it was in the
object file. -/
theorem relative_section {c : Context} {s : Site} {i : Nat} {base : Std.U64} {f : Fixup} {r : Rule} {past : Nat} {pcrel : Bool}
    {out : Slice Std.U8} (x64 : c.arch = .x64) (entry : Entry f.kind.val r past) (alone : f.addend.val = 0)
    (sec : Section find names c i base)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.section_ i)) = true) (place : s.address = f.place.val)
    (source : s.source = f.input.val) (room : f.at.val + 4 ≤ out.val.length) (four : f.width.val = 4) :
    ∃ y after, x86_64.apply find out f names = ok (y,after) ∧
      Does out after y (MachoLink.Reloc.apply c s (fixup f pcrel (.section_ i)) (bytes out.val)) := by
  -- Only a symbol can have a slot.
  have reach : r.load = false ∧ (r.reach = .address ∨ r.reach = .call) ∧ f.kind.val ≠ 9 := by
    unfold MachoLink.Reloc.legal at legal
    rw [x64] at legal
    change (match MachoLink.Reloc.shape .x64 f.kind.val with
      | none => false
      | some s => pcrel == s.pcrel && s.widths.contains f.width.val && (!s.symbol || false)) = true at legal
    rcases entry with ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ <;>
      rw [k] at legal ⊢ <;> simp [MachoLink.Reloc.shape] at legal ⊢
  obtain ⟨load,reach,thread⟩ := reach
  have whole : MachoRelocAims.total c (fixup f pcrel (.section_ i)) r (word out.val f.at.val 4) = held f out past := by
    obtain ⟨_,form,_,_⟩ := entry_rule (width := 4) (pcrel := true) (minus := none) entry
    unfold MachoRelocAims.total MachoLink.Reloc.implicit held
    rw [form,x64]
    change _ + f.addend.val = _
    rw [alone]; simp
  have table : rule c.arch (fixup f pcrel (.section_ i)).kind = some r := by rw [x64]; exact (entry_rule entry).1
  have aimed := MachoRelocAims.sectioned (s := s) (stored := word out.val f.at.val 4) table rfl rfl reach
  obtain ⟨_,form,_,_⟩ := entry_rule (width := 4) (pcrel := true) (minus := none) entry
  rw [whole,form,source] at aimed
  dsimp only at aimed
  have chosen : x86_64.aim find out f names = bald_macho_reloc_field.place find names false := by
    have starts := starts_is out f.at room
    unfold x86_64.aim
    rcases entry with ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩ | ⟨k,rfl,_⟩
    · rw [kind_is (by decide) k]; follow [sec.imported]
    · rw [kind_is (by decide) k]
      by_cases zero : word out.val f.at.val 4 = 0 <;> follow [sec.imported,starts,zero,sec.weak_stub,sec.selector_stub]
    · cases load
    · simp at reach
    · rw [kind_is (by decide) k]; follow [sec.imported]
    · rw [kind_is (by decide) k]; follow [sec.imported]
    · rw [kind_is (by decide) k]; follow [sec.imported]
    · cases load
  have code : Code r f out := ⟨fun h => absurd h thread,fun h => by rw [load] at h; cases h⟩
  have found : ∃ x, x86_64.aim find out f names = ok x ∧
      Finds find names f (held f out past) r x (MachoLink.Reloc.aim c s (fixup f pcrel (.section_ i)) (word out.val f.at.val 4)) := by
    rw [chosen,aimed]
    rcases sec.place with ⟨u,run,_⟩ | ⟨⟨e,run⟩,none_⟩
    · exact ⟨.Ok (.Place u false),by follow [bald_macho_reloc_field.place,run],.inr ⟨_,_,false,rfl,nofun,rfl,nofun,rfl,fun a h => by
        rw [← h]; exact section_exact sec run false a _⟩⟩
    · refine ⟨_,by follow [bald_macho_reloc_field.place,run],.inl ⟨⟨_,rfl⟩,?_⟩⟩
      simp only [Context.place,none_]
      exact ⟨_,rfl⟩
  obtain ⟨x,run,finds⟩ := found
  exact apply_found x64 entry legal place room four code run finds

/-! ### Pointers -/

/-- What a pointer adds to the address. -/
def stored (f : Fixup) (out : Slice Std.U8) : Int :=
  (BitVec.ofNat (8 * f.width.val) (word out.val f.at.val f.width.val)).toInt

theorem pointer_shape {c : Context} {s : Site} {f : Fixup} {pcrel : Bool} {target : MachoLink.Target} {out : Slice Std.U8}
    (x64 : c.arch = .x64) (kind : f.kind.val = 0) (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true)
    (whole : s.template = none) (room : f.at.val + f.width.val ≤ out.val.length) :
    Pointer c s f pcrel target out (stored f out) := by
  have form : (fixup f pcrel target).kind = ⟨f.kind.val,f.width.val,pcrel,none⟩ := rfl
  have sizes : f.width.val = 4 ∨ f.width.val = 8 := by
    have legal := legal
    unfold MachoLink.Reloc.legal at legal
    rw [x64] at legal
    change (match MachoLink.Reloc.shape .x64 f.kind.val with
      | none => false
      | some s => pcrel == s.pcrel && s.widths.contains f.width.val && _) = true at legal
    rw [kind] at legal
    simp_all [MachoLink.Reloc.shape]
  refine ⟨legal,by rw [form,kind,x64]; rfl,sizes,fun k => by omega,room,?_,whole⟩
  unfold MachoRelocAims.total MachoLink.Reloc.implicit stored
  change (if c.arch = .arm64e ∧ f.kind.val = 11 then _ else _) + f.addend.val = _
  rw [ite_eq_right (by omega)]

theorem pointer_reaches {out : Slice Std.U8} {f : Fixup} (kind : f.kind.val = 0) {u : Std.U64}
    (here : find.imported names = ok false) (run : find.address names = ok (.Ok u)) :
    x86_64.apply find out f names = pointer find out f u names := by
  have k := kind_is (by decide) kind
  have aimed : x86_64.aim find out f names = ok (.Ok (.Place u false)) := by
    unfold x86_64.aim; rw [k]; follow [here,bald_macho_reloc_field.place,run]
  have k : f.kind = 0#u8 := k
  simp only [x86_64.apply,aimed,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bald_macho_types.X86_64_RELOC_UNSIGNED,k,ite_true]

theorem absolute_symbol {c : Context} {s : Site} {i : Nat} {d : Resolved} {f : Fixup} {pcrel : Bool} {out : Slice Std.U8}
    (x64 : c.arch = .x64) (kind : f.kind.val = 0) (sym : Symbol find names c i d .address f.addend.val)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.symbol i)) = true) (whole : s.template = none)
    (room : f.at.val + f.width.val ≤ out.val.length) (sum : Sums (stored f out) f.addend.val)
    (narrow : f.width.val = 4 → Fixed c d ∧
      ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.symbol i)) (word out.val f.at.val f.width.val) = .ok (r,a) → Near a) :
    ∃ x after, x86_64.apply find out f names = ok (x,after) ∧
      Does out after x (MachoLink.Reloc.apply c s (fixup f pcrel (.symbol i)) (bytes out.val)) := by
  rw [← applyVia_id]
  have shape := pointer_shape x64 kind legal whole room
  refine symbol_core (run := fun x after => x86_64.apply find out f names = ok (x,after)) shape sym sum narrow (fun k => by omega) ?_ ?_
  · intro home
    have imported := sym.imported
    have aim_ : x86_64.aim find out f names = ok (.Ok .Bound) := by
      unfold x86_64.aim; rw [kind_is (by decide) kind]; follow [imported,home]
    follow [x86_64.apply,aim_,bound_width shape.width]
  · intro u place home run near value
    have imported := sym.imported
    simp only [home,decide_false] at imported
    obtain ⟨x,after,did,fills⟩ := pointer_is out f u shape.width room place near value
    exact ⟨x,after,(pointer_reaches kind imported run).trans did,fills⟩

theorem absolute_section {c : Context} {s : Site} {i : Nat} {base : Std.U64} {f : Fixup} {pcrel : Bool} {out : Slice Std.U8}
    (x64 : c.arch = .x64) (kind : f.kind.val = 0) (sec : Section find names c i base)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.section_ i)) = true) (whole : s.template = none)
    (room : f.at.val + f.width.val ≤ out.val.length) (sum : Sums (stored f out) f.addend.val)
    (narrow : f.width.val = 4 → c.slides = false ∧
      ∀ r a, MachoLink.Reloc.aim c s (fixup f pcrel (.section_ i)) (word out.val f.at.val f.width.val) = .ok (r,a) → Near a) :
    ∃ x after, x86_64.apply find out f names = ok (x,after) ∧
      Does out after x (MachoLink.Reloc.apply c s (fixup f pcrel (.section_ i)) (bytes out.val)) := by
  rw [← applyVia_id]
  have shape := pointer_shape x64 kind legal whole room
  refine section_core (run := fun x after => x86_64.apply find out f names = ok (x,after)) shape sec sum narrow ?_ ?_
  · intro e run
    have aim_ : x86_64.aim find out f names = ok (.Err (.Name e)) := by
      unfold x86_64.aim; rw [kind_is (by decide) kind]; follow [sec.imported,bald_macho_reloc_field.place,run]
    exact ⟨_,_,by follow [x86_64.apply,aim_]⟩
  · intro u place run near value
    obtain ⟨x,after,did,fills⟩ := pointer_is out f u shape.width room place near value
    exact ⟨x,after,(pointer_reaches kind sec.imported run).trans did,fills⟩

#print axioms section_exact
#print axioms relative_symbol
#print axioms relative_section
#print axioms absolute_symbol
#print axioms absolute_section

end MachoRelocX64
