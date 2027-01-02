import CrelTables
import ParseLoops
import ParseSymbols

/-! The addends that a compact relocation table leaves in the contents of the section. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (Section)
open bald_elf_abi (Rela Shdr)
open bald_elf_crel (Same)
open bald_input_relocations
open LinkCrel (Record)
open LinkReference.StaticRelocations (implicitWord width)
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem bind_read {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

/-- A type has 32 bits. The records of a table without addends start with the addend zero. -/
theorem bare {b : ByteArray} {t : LinkCrel.Table} (h : LinkCrel.decode b = .ok t) :
    ∀ r ∈ t.rows, (t.hasAddends = false → r.addend = 0) ∧ r.code < 2^32 := by
  have one {h c x next} (zero : LinkCrel.explicit h = false → c.addend = 0) (few : c.code < 2^32) (run : LinkCrel.read b h c = .ok (x,next)) :
      ((LinkCrel.explicit h = false → x.addend = 0) ∧ x.code < 2^32) ∧ (LinkCrel.explicit h = false → next.addend = 0) ∧ next.code < 2^32 := by
    unfold LinkCrel.read at run
    split at run
    case h_2 => cases run
    dsimp only at run
    split at run
    all_goals
      obtain ⟨⟨_,_⟩,_,run⟩ := bind_read run
      dsimp only at run
      obtain ⟨⟨_,_⟩,_,run⟩ := bind_read run
      dsimp only at run
      obtain ⟨⟨code,_⟩,kind,run⟩ := bind_read run
      dsimp only at run
      obtain ⟨⟨addend,_⟩,last,run⟩ := bind_read run
      dsimp only at run
      cases run
      have code_ : code < 2^32 := by
        unfold LinkCrel.delta at kind
        split at kind
        · cases kind; exact few
        · obtain ⟨⟨_,_⟩,_,kind⟩ := bind_read kind
          cases kind
          exact Nat.mod_lt _ (by decide)
      have addend_ (plain : LinkCrel.explicit h = false) : addend = 0 := by
        rw [plain] at last
        simp only [Bool.false_and] at last
        cases last
        exact zero plain
      exact ⟨⟨addend_,code_⟩,addend_,code_⟩
  have all {h} : ∀ n c acc xs stop, (LinkCrel.explicit h = false → c.addend = 0) → c.code < 2^32 →
      (∀ r ∈ acc, (LinkCrel.explicit h = false → r.addend = 0) ∧ r.code < 2^32) →
      LinkCrel.many b h n c acc = .ok (xs,stop) → ∀ r ∈ xs, (LinkCrel.explicit h = false → r.addend = 0) ∧ r.code < 2^32 := by
    intro n
    induction n with
    | zero =>
      intro c acc xs stop _ _ good run
      cases run
      simpa using good
    | succ n ih =>
      intro c acc xs stop zero few good run
      unfold LinkCrel.many at run
      obtain ⟨⟨x,next⟩,step,run⟩ := bind_read run
      obtain ⟨a,b,c⟩ := one zero few step
      exact ih _ _ _ _ b c (List.forall_mem_cons.mpr ⟨a,good⟩) run
  unfold LinkCrel.decode at h
  obtain ⟨⟨head,start⟩,_,h⟩ := bind_read h
  dsimp only at h
  obtain ⟨_,_,h⟩ := bind_read h
  obtain ⟨⟨xs,stop⟩,run,h⟩ := bind_read h
  dsimp only at h
  obtain ⟨_,_,h⟩ := bind_read h
  cases h
  exact all _ _ _ _ _ (fun _ => rfl) (by show (0 : Nat) < 2^32; decide) (by simp) run

theorem rtype_ok {x : Rela} {k : Std.U32} (h : bald_elf_abi.Rela.rtype x = ok k) : k.val = x.r_info.val % 2^32 := by
  unfold bald_elf_abi.Rela.rtype at h
  peel h with i mask
  cases same mask
  peel h with i1 low
  cases same low
  peel h with r narrow
  have low : (x.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = x.r_info.val % 2^32 := by
    change x.r_info.val &&& (2^32-1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  rw [← low]
  obtain ⟨r',run,fits,-⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec (x.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX))
  obtain ⟨y,rfl,is⟩ := fits (by scalar_tac)
  cases same (run.symm.trans narrow)
  cases same h
  exact is

theorem range_get {c f : Slice Std.U8} {p q : Std.Usize}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) c { start := p, «end» := q } = ok (some f)) :
    p.val ≤ q.val ∧ q.val ≤ c.val.length ∧ f.val = field c.val p.val (q.val-p.val) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at h
  split at h
  · rename_i ok_
    cases same h
    refine ⟨ok_.1,ok_.2,?_⟩
    simp [field,List.slice,List.take_drop]
  · cases same h

theorem not_two {d : Slice Std.U8} {i : Std.Usize} {o b} (other : ∀ x, d.val[i.val]? = some x → x ≠ 2#u8)
    (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) d i = ok o)
    (test : core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some 2#u8) = ok b) : b = false := by
  have here := got get
  cases o with
  | none => simpa [core.option.PartialEqOption.eq] using (same test).symm
  | some x =>
    have other := other x here.symm
    rw [← same test]
    simpa [core.cmp.impls.PartialEqU8.eq] using other

theorem supplied_else {T E F : Type} {i : core.ops.function.FnOnce F Unit E} {o : Option T} {f : F} {v}
    (h : core.option.Option.ok_or_else i o f = ok (.Ok v)) : o = some v := by
  cases o with
  | none =>
    simp only [core.option.Option.ok_or_else] at h
    peel h with e _e
    cases same h
  | some y => cases same h; rfl

/-- The row after its addend was read. -/
def Reads (d : Slice Std.U8) (s : Section) (x y : Rela) : Prop :=
  ∀ r a, Same x r → r.addend = 0 → r.code < 2^32 → implicitWord (bytes d.val) s r = .ok a → Same y {r with addend := a}

/-- What the loop does to the rows before `k`, and only to those. -/
def Turns (R : Rela → Rela → Prop) (l : List Rela) (k : Nat) (back : core.slice.iter.IterMut Rela → core.slice.iter.IterMut Rela) : Prop :=
  ∀ im, im.slice.val.length = l.length → (back im).slice.val.length = l.length ∧ ∀ j : Nat,
    (j < k → ∀ x y, l[j]? = some x → (back im).slice.val[j]? = some y → R x y) ∧
    (k ≤ j → (back im).slice.val[j]? = im.slice.val[j]?)

omit [Foreign σ] [Calls σ] in
theorem Turns.next {R l k back x y} (seen : Turns R l k back) (here : l[k]? = some x) (is : R x y) :
    Turns R l (k+1) fun im => back { im with slice := im.slice.setAtNat k y } := by
  have lt := (List.getElem?_eq_some_iff.mp here).1
  intro im len
  obtain ⟨size,rest⟩ := seen ⟨im.slice.setAtNat k y,im.i⟩ (by simpa [Slice.setAtNat] using len)
  refine ⟨size,fun j => ?_⟩
  obtain ⟨a,b⟩ := rest j
  constructor
  · intro less x' y' get got
    by_cases eq : j = k
    · dsimp only at got
      rw [b (by omega)] at got
      rw [eq,here] at get
      cases get
      simp only [Slice.setAtNat,Slice.from_val,eq] at got
      rw [List.getElem?_set_self (by omega)] at got
      cases got
      exact is
    · exact a (by omega) x' y' get got
  · intro le
    dsimp only
    rw [b (by omega)]
    simp only [Slice.setAtNat,Slice.from_val]
    exact List.getElem?_set_ne (by omega)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- One row. -/
theorem addend_step {d : Slice Std.U8} {contents : Option (Slice Std.U8)} {target : Shdr} {s : Section} {l : List Rela} {it : core.slice.iter.IterMut Rela} {back k top y}
    (kind : target.sh_type.val = s.kind) (size : target.sh_size.val = s.size) (nobits : s.kind ≠ 8 ∨ l = [])
    (from_ : ∀ c, contents = some c → c.val = field d.val s.start s.size ∧ s.start + s.size ≤ d.val.length)
    (native : ∀ x, d.val[14]? = some x → x ≠ 2#u8) (little : ∀ x, d.val[5]? = some x → x ≠ 2#u8)
    (at_ : it.i = k) (cur : it.slice.val = l) (seen : Turns (Reads d s) l k back)
    (h : bald_input_relocation_rows.read_addends_loop.body d contents target.sh_size target 62#u16 it back top = ok y) :
    (∃ it' back' top', y = .cont (it',back',top') ∧ it'.i = k+1 ∧ k < l.length ∧ it'.slice.val = l ∧ Turns (Reads d s) l (k+1) back') ∨
    ∃ r im, y = .done (r,im) ∧ ∀ v, r = .Ok v → List.Forall₂ (Reads d s) l im.slice.val := by
  obtain ⟨sl,i⟩ := it
  dsimp only at at_ cur
  subst at_ cur
  unfold bald_input_relocation_rows.read_addends_loop.body core.slice.iter.IteratorIterMut.next at h
  by_cases lt : i < sl.val.length
  · have lt' : i < sl.len.val := lt
    have here : sl.val[i]? = some sl[i] := List.getElem?_eq_getElem lt
    simp only [lt',_root_.dite_true] at h
    generalize sl[i] = x at h here
    replace h := bind_ok.mp h
    obtain ⟨r,first,h⟩ := h
    cases same first
    dsimp only [Std.uncurry] at h
    peel h with sym _s
    peel h with top' _t
    peel h with code coded
    peel h with r fielded
    peel h with cf go
    obtain ⟨p,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr => peel h with r1 left; cases same h; exact .inr ⟨_,_,rfl,fun v is => by subst is; exact (residual left).elim⟩
    obtain ⟨w,skip⟩ := p
    dsimp only at h
    have finish {y' : Rela} (is : Reads d s x y') : Turns (Reads d s) sl.val (i+1) fun im => back { im with slice := im.slice.setAtNat i y' } := seen.next here is
    peel h with q room
    obtain ⟨b,back1⟩ := q
    dsimp only [Std.uncurry] at h
    have fits : back1 = (fun r1 im => { im with slice := im.slice.setAtNat i r1 }) ∧
        (b = true → x.r_offset.val ≤ target.sh_size.val ∧ ∃ i2 i3, (w + skip = ok i2 ∨ lift (Std.U64.wrapping_add w skip) = ok i2) ∧
          (target.sh_size - x.r_offset = ok i3 ∨ lift (Std.U64.wrapping_sub target.sh_size x.r_offset) = ok i3) ∧ i2.val ≤ i3.val) := by
      obtain ⟨le,room⟩ | ⟨_,room⟩ := tested room
      · peel room with i2 sum_
        peel room with i3 rest_
        cases same room
        exact ⟨rfl,fun yes => ⟨le,i2,i3,by first | exact .inl sum_ | exact .inr sum_,by first | exact .inl rest_ | exact .inr rest_,by simpa using yes⟩⟩
      · cases same room
        exact ⟨rfl,nofun⟩
    obtain ⟨rfl,fits⟩ := fits
    peel h with b1 neg
    obtain ⟨_,h⟩ | ⟨in_,h⟩ := tested h
    · peel h with a _a
      peel h with e _e
      cases same h
      exact .inr ⟨_,_,rfl,nofun⟩
    have yes : b = true := by
      cases b
      · exact (in_ (same neg).symm).elim
      · rfl
    obtain ⟨le,i2,i3,sum_,rest_,within⟩ := fits yes
    obtain ⟨some_,h⟩ | ⟨none_,h⟩ := tested h
    case inr =>
      cases same h
      refine .inl ⟨_,_,_,rfl,rfl,lt,rfl,finish ?_⟩
      intro r a same_ zero few ref
      unfold implicitWord at ref
      obtain ⟨n',wide,ref⟩ := bind_read ref
      obtain ⟨_,_,ref⟩ := bind_read ref
      have is : code.val = r.code := by
        rw [rtype_ok coded,same_.info]; omega
      rw [← is] at wide
      obtain ⟨wn,_⟩ := field_ok fielded wide
      have : w.val = 0 := by simpa [UScalar.eq_equiv] using none_
      rw [ite_eq_left (by simp; omega)] at ref
      injection ref with ref
      subst ref
      exact ⟨same_.offset,same_.info,same_.addend.trans zero⟩
    obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
    case inr =>
      rcases nobits with nobits | none_
      case inr => rw [none_] at here; cases here
      refine (nobits ?_).elim
      rw [← kind]
      have : target.sh_type = bald_elf_types.SHT_NOBITS := by simpa only [bne_iff_ne,ne_eq,not_not] using no
      rw [this]; simp [bald_elf_types.SHT_NOBITS]
    peel h with at_ start_
    peel h with r1 narrow
    peel h with cf1 go1
    obtain ⟨p,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
    case inr => peel h with r2 left; cases same h; exact .inr ⟨_,_,rfl,fun v is => by subst is; exact (residual left).elim⟩
    peel h with r2 there
    peel h with cf2 go2
    obtain ⟨c,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go2
    case inr => peel h with r3 left; cases same h; exact .inr ⟨_,_,rfl,fun v is => by subst is; exact (residual left).elim⟩
    peel h with n narrow_
    peel h with stop stop_
    peel h with o1 cut
    peel h with r3 found
    peel h with cf3 go3
    obtain ⟨f,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go3
    case inr => peel h with r4 left; cases same h; exact .inr ⟨_,_,rfl,fun v is => by subst is; exact (residual left).elim⟩
    peel h with o2 mark
    peel h with b2 marked
    peel h with big flag
    peel h with code' coded'
    cases same (coded.symm.trans coded')
    peel h with a made
    cases same h
    refine .inl ⟨_,_,_,rfl,rfl,lt,rfl,finish ?_⟩
    intro r word same_ zero few ref
    unfold implicitWord at ref
    obtain ⟨n',wide,ref⟩ := bind_read ref
    obtain ⟨_,inside,ref⟩ := bind_read ref
    have is : code.val = r.code := by
      rw [rtype_ok coded,same_.info]; omega
    rw [← is] at wide
    obtain ⟨wn,skip0⟩ := field_ok fielded wide
    subst wn
    have at' : at_.val = x.r_offset.val := by
      have : at_.val = x.r_offset.val + skip.val := by
        first
          | exact plus start_
          | (rw [← same start_,Std.U64.wrapping_add_val_eq]
             exact Nat.mod_eq_of_lt (by have := x.r_offset.hBounds; rw [skip0]; simpa [UScalar.size_def] using this))
      omega
    have p' : p.val = x.r_offset.val := by rw [usize_ok narrow,at']
    have size_ : w.val = 1 ∨ w.val = 2 ∨ w.val = 4 ∨ w.val = 8 := by
      have : w.val ≠ 0 := by simpa [UScalar.eq_equiv] using some_
      exact (field_sizes wide).resolve_left this
    have n_ : n.val = w.val := by
      rw [← same narrow_,UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega : w.val ≤ 8) (by simp; scalar_tac))
    cases supplied_else there
    cases supplied_else found
    obtain ⟨_,in2,cut_⟩ := range_get cut
    obtain ⟨whole,fits_⟩ := from_ c rfl
    have flat : b2 = false := not_two (i := bald_elf_types.EI_TRANSCODED_MSB) (by simpa [bald_elf_types.EI_TRANSCODED_MSB] using native) mark marked
    subst flat
    have small : big = false := by
      obtain ⟨no,_⟩ | ⟨_,flag⟩ := tested flag
      · cases no
      · peel flag with o3 five
        exact not_two (i := 5#usize) little five flag
    subst small
    have within' : x.r_offset.val + w.val ≤ s.size := by
      have a2 : i2.val = w.val := by
        rcases sum_ with h | h
        · rw [plus h,skip0]; rfl
        · rw [← same h,Std.U64.wrapping_add_val_eq,skip0]
          exact Nat.mod_eq_of_lt (by have := w.hBounds; simpa [UScalar.size_def] using this)
      have a3 : i3.val = target.sh_size.val - x.r_offset.val := by
        have le : x.r_offset.val ≤ target.sh_size.val := le
        rcases rest_ with h | h
        · obtain ⟨z,run,is⟩ := Straight.result (UScalar.sub_spec (x := target.sh_size) (y := x.r_offset) le)
          cases same (run.symm.trans h)
          simpa using is.1
        · rw [← same h]
          show (UScalar.wrapping_sub _ _).val = _
          rw [UScalar.wrapping_sub_val_eq,UScalar.size_def]
          have a := target.sh_size.hBounds
          have b := x.r_offset.hBounds
          simp only [UScalarTy.numBits] at a b ⊢
          omega
      have le : x.r_offset.val ≤ target.sh_size.val := le
      omega
    have end_ : stop.val = p.val + n.val := by
      first
        | exact plus stop_
        | exact wrapped (m := c.len) stop_ (by show p.val + n.val ≤ c.val.length; rw [p',n_,whole]; simp [field]; omega)
    have cut' : f.val = field d.val (s.start+r.offset) w.val := by
      rw [cut_,whole,end_,p',n_,same_.offset]
      rw [show r.offset + w.val - r.offset = w.val by omega]
      exact field_field _ _ _ _ _ (by rw [end_,p',n_,same_.offset,whole] at in2; simp [field] at in2; omega)
    have room_ : s.start + r.offset + w.val ≤ d.val.length := by
      rw [end_,p',n_,same_.offset,whole] at in2
      simp [field] at in2
      omega
    have long : f.val.length = w.val := by rw [cut']; simp [field]; omega
    have got_ := addend_ok (by rw [long]; exact size_) made
    rw [long,cut',← LinkFields.number_unsigned _ _ _ room_] at got_
    rw [ite_eq_right (by simp; omega)] at ref
    injection ref with ref
    exact ⟨same_.offset,same_.info,got_.trans ref⟩
  · have lt' : ¬i < sl.len.val := lt
    simp only [lt',_root_.dite_false] at h
    replace h := bind_ok.mp h
    obtain ⟨r,first,h⟩ := h
    cases same first
    cases same h
    refine .inr ⟨_,_,rfl,fun _ _ => ?_⟩
    obtain ⟨size,rest⟩ := seen ⟨sl,i⟩ rfl
    rw [List.forall₂_iff_get]
    refine ⟨size.symm,?_⟩
    intro j a b
    exact (rest j).1 (by omega) _ _ (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b)

theorem joined_rows {d : Slice Std.U8} {s : Section} {xs : List Rela} {rs0 : List Record} (same_ : List.Forall₂ Same xs rs0) (bare_ : ∀ r ∈ rs0, r.addend = 0 ∧ r.code < 2^32) :
    ∀ {ys rs}, List.Forall₂ (Reads d s) xs ys → rs0.mapM (fun r => do return {r with addend := ← implicitWord (bytes d.val) s r}) = .ok rs → List.Forall₂ Same ys rs := by
  induction same_ with
  | nil => intro ys rs read ref; cases read; cases ref; exact .nil
  | cons one _ ih =>
    intro ys rs read ref
    cases read with
    | cons first rest =>
      rw [List.mapM_cons] at ref
      obtain ⟨r,made,ref⟩ := bind_read ref
      obtain ⟨more,rest_,ref⟩ := bind_read ref
      obtain ⟨a,word,made⟩ := bind_read made
      cases made
      cases ref
      obtain ⟨zero,few⟩ := bare_ _ (List.mem_cons_self ..)
      exact .cons (first _ _ one zero few word) (ih (fun r mem => bare_ r (List.mem_cons_of_mem _ mem)) rest rest_)

/-- The parser adds the addends that the reference finds in the contents. -/
theorem addends_ok {lld} {d : Slice Std.U8} {target : Shdr} {s : Section} {storage rows m} {xs : alloc.vec.Vec Rela} {rs0 : List Record}
    (kind : target.sh_type.val = s.kind) (flags : target.sh_flags.val = s.flags) (start : target.sh_offset.val = s.start) (size : target.sh_size.val = s.size)
    (plain : s.flags &&& 0x800 = 0) (nobits : s.kind ≠ 8 ∨ rs0 = [])
    (native : ∀ x, d.val[14]? = some x → x ≠ 2#u8) (little : ∀ x, d.val[5]? = some x → x ≠ 2#u8)
    (same_ : List.Forall₂ Same xs.val rs0) (bare_ : ∀ r ∈ rs0, r.addend = 0 ∧ r.code < 2^32)
    (h : bald_input_relocation_rows.addends (σ := σ) storage d target 62#u16 lld xs = ok (.Ok (rows,m))) :
    ∀ rs, rs0.mapM (fun r => do return {r with addend := ← implicitWord (bytes d.val) s r}) = .ok rs →
      ∃ l, rows = .Full l ∧ List.Forall₂ Same l.val rs := by
  unfold bald_input_relocation_rows.addends at h
  peel h with contents cut
  peel h with i mask
  cases same ((show bald_elf_types.SHF_COMPRESSED = ok 0x800#u64 by unfold bald_elf_types.SHF_COMPRESSED; rfl).symm.trans mask)
  peel h with i1 cut_
  cases same cut_
  replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by
    simp only [bne_iff_ne,ne_eq,UScalar.eq_equiv,UScalar.val_and] at yes
    exact yes (by rw [flags]; exact plain)
  obtain ⟨_,h⟩ := h
  peel h with p open_
  cases same open_
  peel h with r run
  obtain ⟨r,out⟩ := r
  dsimp only [Std.uncurry] at h
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (residual h).elim
  peel h with so _so
  peel h with v1 kept
  cases same kept
  peel h with s2 whole
  cases same whole
  cases same h
  intro rs ref
  refine ⟨_,rfl,?_⟩
  refine joined_rows (d := d) (s := s) same_ bare_ ?_ ref
  have nobits' : s.kind ≠ 8 ∨ xs.val = [] := nobits.imp id fun e => by rw [e] at same_; exact List.forall₂_nil_right_iff.mp same_
  have from_ : ∀ c, contents = some c → c.val = field d.val s.start s.size ∧ s.start + s.size ≤ d.val.length := by
    intro c is
    subst is
    obtain ⟨fits,eq⟩ := slice64_ok cut
    rw [start,size] at fits eq
    exact ⟨eq,fits⟩
  unfold bald_input_relocation_rows.read_addends at run
  peel run with p open2
  cases same open2
  dsimp only [Std.uncurry] at run
  peel run with q looped
  obtain ⟨r,it⟩ := q
  cases same run
  unfold bald_input_relocation_rows.read_addends_loop at looped
  have done_ := loop_ok (fun p => ∃ k, p.1.i = k ∧ Turns (Reads d s) xs.val k p.2.1 ∧ p.1.slice.val = xs.val) (fun p => xs.val.length - p.1.i)
    (fun q => ∀ v, q.1 = .Ok v → List.Forall₂ (Reads d s) xs.val q.2.slice.val) ?_ ?_ _ _ ⟨0,rfl,fun im len => ⟨len,fun j => ⟨by omega,fun _ => rfl⟩⟩,rfl⟩ looped
  · simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val] using done_ _ rfl
  · rintro ⟨it,back,top⟩ y ⟨k,at_,seen,cur⟩ step
    obtain ⟨it',back',top',e,at',lt,cur',rest⟩ | ⟨_,_,e,_⟩ := addend_step kind size nobits' from_ native little at_ cur seen step
    · cases e
      refine ⟨⟨k+1,at',rest,cur'⟩,?_⟩
      dsimp only at at_ ⊢
      omega
    · cases e
  · rintro ⟨it,back,top⟩ y ⟨k,at_,seen,cur⟩ step
    obtain ⟨_,_,_,e,_⟩ | ⟨_,_,e,rest⟩ := addend_step kind size nobits' from_ native little at_ cur seen step
    · cases e
    · cases e
      exact rest

#print axioms addends_ok

end bald_input_parse
