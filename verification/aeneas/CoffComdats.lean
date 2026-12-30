import CoffSymbols

/-! What Bald notes of the definition of a section: how a linker chooses among copies of it, and which symbol comes next. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open LinkBytes (bytes)
open Stub (unsigned)
open Relr.Elf (number)
open CoffRecords
namespace CoffComdats
set_option linter.unusedSimpArgs false

/-- An entry of Bald's list in plain numbers. -/
structure Definition where
  /-- The section, counted from zero. -/
  part : Nat
  /-- The checksum, or the number of the parent for a section that follows another. -/
  detail : Nat
  /-- The index of the symbol after the definition. -/
  next : Nat
  selection : Nat
  leader : comdats.Leader

def seen (d : comdats.ComdatDefinition) : Definition :=
  ⟨d.section.val,(core.num.U32.from_le_bytes d.detail).val,d.next.val,d.selection.val,d.leader⟩

/-- What the symbol after a definition is, if it belongs to that section. -/
def leaderOf (storage aux : Nat) : comdats.Leader :=
  if storage = 2 then .External else if (storage = 3 ∨ storage = 6) ∧ aux = 0 then .Local else .Elsewhere

/-- The symbol at `at_` in section `i` may be the leader of the last definition. -/
def touch (at_ i : Nat) (k : comdats.Leader) : List Definition → List Definition
  | [] => []
  | [d] => [if d.next = at_ ∧ d.part = i then { d with leader := k } else d]
  | d :: ds => d :: touch at_ i k ds

theorem touch_last (at_ i : Nat) (k : comdats.Leader) (d : Definition) : ∀ l : List Definition,
    touch at_ i k (l ++ [d]) = l ++ [if d.next = at_ ∧ d.part = i then { d with leader := k } else d]
  | [] => rfl
  | [x] => rfl
  | x :: y :: l => by
    have := touch_last at_ i k d (y :: l)
    rw [List.cons_append] at this ⊢
    rw [List.cons_append,touch,this]
    · rfl
    · intro h; simp at h

theorem touch_length (at_ i : Nat) (k : comdats.Leader) (l : List Definition) : (touch at_ i k l).length = l.length := by
  fun_induction touch at_ i k l <;> simp_all

/-- The parent of a section that follows another, or the checksum, in the auxiliary record at `p`. -/
def detailAt (l : List Std.U8) (p width : Nat) : Nat :=
  if number (bytes l) (p+14) 1 = 5 then number (bytes l) (p+12) 2 + 65536*(if width = 20 then number (bytes l) (p+16) 2 else 0) else number (bytes l) (p+8) 4

private theorem then_ {α β : Type} {m : Result α} {f : α → Result β} {p : α → Prop} {q : β → Prop} (h : ∃ x, m = ok x ∧ p x)
    (g : ∀ x, p x → ∃ y, f x = ok y ∧ q y) : ∃ y, (m >>= f) = ok y ∧ q y := by
  obtain ⟨x,run,is⟩ := h
  obtain ⟨y,run',is'⟩ := g x is
  exact ⟨y,by rw [run,bind_tc_ok]; exact run',is'⟩

private theorem saturated (a b : Std.U32) : (core.num.U32.saturating_add a b).val = min Std.U32.max (a.val+b.val) := by
  have : (core.num.U32.saturating_add a b).val = (BitVec.ofNat UScalarTy.U32.numBits (min (UScalar.max .U32) (a.val+b.val))).toNat := rfl
  have top : UScalar.max .U32 = Std.U32.max := by scalar_tac
  rw [this,BitVec.toNat_ofNat,top]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by scalar_tac))

/-- **What a symbol adds to the list.** -/
theorem note_exact {T U : Type} (section_ : core.ops.function.Fn T Std.Usize Bool) (first : core.ops.function.FnOnce U Unit (Option (Slice Std.U8)))
    (v : comdats.Collector) (room : v.val.length < Std.Usize.max) (at_ : Std.U32) (s : bald_coff_types.Symbol) (c : T) (a : U) {i : Nat}
    (is : s.section_number.val = i+1) {flag : Bool} (hc : ∀ j : Std.Usize, j.val = i → section_.call c j = ok flag)
    {l : List Std.U8} {p width : Nat} (wide : width = 18 ∨ width = 20) (small : at_.val+1+s.aux_count.val < 2^32)
    (ha : s.aux_count ≠ 0#u8 → ∃ x : Slice Std.U8, first.call_once a () = ok (some x) ∧ x.val.length = width ∧ ∀ k < width, x.val[k]? = l[p+k]?) :
    ∃ w, comdats.Collector.note section_ first v at_ s c a = ok w ∧
      w.val.map seen = touch at_.val i (leaderOf s.storage_class.val s.aux_count.val) (v.val.map seen) ++
        if s.aux_count.val ≠ 0 ∧ s.storage_class.val = 3 ∧ s.value.val = 0 ∧ s.sym_type.val = 0 ∧ flag then
          [⟨i,detailAt l p width,at_.val+1+s.aux_count.val,number (bytes l) (p+14) 1,.Elsewhere⟩] else [] := by
  unfold comdats.Collector.note
  have low : ¬ s.section_number ≤ 0#i32 := by rw [IScalar.le_equiv]; simp; omega
  have cast : (IScalar.hcast .U32 s.section_number : Std.U32).val = s.section_number.val.toNat := by
    have top : s.section_number.val < 2^31 := by have := s.section_number.hBounds; simp at this; omega
    rw [IScalar.hcast_val_eq]
    congr 1
    exact Int.emod_eq_of_lt (by omega) (Int.lt_of_lt_of_le top (by simp [UScalarTy.numBits]))
  obtain ⟨n,m1,m2,nv⟩ := Straight.minus32 (IScalar.hcast .U32 s.section_number) 1#u32 (by rw [cast]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [cast] at nv
  simp only [UScalar.ofNatCore_val_eq] at nv
  have nv : n.val = i := by omega
  have hc := hc (UScalar.cast .Usize n) (by
    rw [UScalar.cast_val_eq,← nv]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le n.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits]))))
  have one : (core.convert.num.FromU32U8.from s.aux_count).val = s.aux_count.val := by simp
  obtain ⟨m,q1,q2,mv⟩ := Straight.plus32 1#u32 (core.convert.num.FromU32U8.from s.aux_count) (by
    rw [one]
    have : (1#u32 : Std.U32).val = 1 := rfl
    have : s.aux_count.val < 256 := by simpa using s.aux_count.bv.isLt
    rw [U32.max_eq]; omega)
  rw [one] at mv
  simp only [low,ite_false,lift,bind_ok,bind_tc_ok,m1,m2,uncurry_apply_pair,core.slice.Slice.last_mut,alloc.vec.Vec.deref_mut,hc]
  let want := touch at_.val i (leaderOf s.storage_class.val s.aux_count.val) (v.val.map seen)
  let Good : Option comdats.ComdatDefinition → Prop := fun o =>
    (match o with | some x => v.val.set (v.val.length-1) x | none => v.val).map seen = want
  refine then_ (p := fun y => y.1 = none ∧ Good (y.2 none) ∨ ∃ x, y.1 = some x ∧ Good (y.2 (some { x with leader := leaderOf s.storage_class.val s.aux_count.val }))) ?_ ?_
  · have split_ (x : comdats.ComdatDefinition) (last : v.val.getLast? = some x) : v.val = v.val.dropLast ++ [x] := by
      obtain ⟨ys,is⟩ := List.getLast?_eq_some_iff.mp last
      rw [is]; simp
    cases last : v.slice.val.getLast? with
    | none =>
      have none_ : v.val = [] := List.getLast?_eq_none_iff.mp last
      exact ⟨_,rfl,.inl ⟨rfl,by simp [Good,want,none_,touch]⟩⟩
    | some x =>
      have parts := split_ x last
      have back_ (y : comdats.ComdatDefinition) : v.val.set (v.val.length-1) y = v.val.dropLast ++ [y] := by
        have : v.val.length-1 = v.val.dropLast.length := by simp
        rw [this]; conv => lhs; arg 1; rw [parts]
        simp
      have wants : want = v.val.dropLast.map seen ++ [if x.next = at_ ∧ x.section = n then { seen x with leader := leaderOf s.storage_class.val s.aux_count.val } else seen x] := by
        show touch _ _ _ (v.val.map seen) = _
        rw [parts,List.map_append,List.dropLast_append_of_ne_nil (by simp)]
        simp only [List.map_cons,List.map_nil,touch_last]
        simp [seen,← nv,UScalar.eq_equiv]
      simp only [core.option.Option.filter_mut,comdats.Collector.note.closure.Insts.CoreOpsFunctionFnOnceTupleShared5Mut2ComdatDefinitionBool,
        comdats.Collector.note.closure.Insts.CoreOpsFunctionFnOnceTupleShared5Mut2ComdatDefinitionBool.call_once]
      by_cases d : x.next = at_ <;> by_cases e : x.section = n
      · refine ⟨_,by simp only [d,e,ite_true,decide_true,uncurry_apply_pair,bind_ok,bind_tc_ok]; rfl,.inr ⟨x,rfl,?_⟩⟩
        show List.map seen (v.val.set _ _) = want
        rw [back_,wants]; simp [d,e,seen]
      all_goals
        refine ⟨_,by simp only [d,e,ite_true,ite_false,decide_false,Bool.false_eq_true,uncurry_apply_pair,bind_ok,bind_tc_ok]; rfl,.inl ⟨rfl,?_⟩⟩
        show List.map seen (v.val.set _ _) = want
        rw [back_,wants]; simp [d,e,seen]
  rintro ⟨o1,fb⟩ good
  refine then_ (p := fun r => r.2 = (fun s1 => s1) ∧ Good r.1) ?_ fun ⟨r,back1⟩ ⟨same,good⟩ => ?_
  · dsimp only at good ⊢
    rcases good with ⟨rfl,good⟩ | ⟨x,rfl,good⟩
    · exact ⟨_,rfl,rfl,good⟩
    · have back_ : ∀ k, leaderOf s.storage_class.val s.aux_count.val = k → Good (fb (some { x with leader := k })) := fun k e => e ▸ good
      have num : s.aux_count = 0#u8 ↔ s.aux_count.val = 0 := by rw [UScalar.eq_equiv]; rfl
      by_cases z : s.aux_count = 0#u8
      all_goals
        have zv := z
        rw [num] at zv
        simp only [z,ite_true,ite_false]
        split
        all_goals refine ⟨_,rfl,rfl,back_ _ ?_⟩
        · rename_i h; have h : s.storage_class.val = 2 := by rw [h]; rfl
          simp [leaderOf,h]
        · rename_i h; have h : s.storage_class.val = 3 := by rw [h]; rfl
          simp [leaderOf,h,zv]
        · rename_i h; have h : s.storage_class.val = 6 := by rw [h]; rfl
          simp [leaderOf,h,zv]
        · rename_i h2 h3 h6
          have h2 : ¬ s.storage_class.val = 2 := fun e => h2 (UScalar.eq_of_val_eq e)
          have h3 : ¬ s.storage_class.val = 3 := fun e => h3 (UScalar.eq_of_val_eq e)
          have h6 : ¬ s.storage_class.val = 6 := fun e => h6 (UScalar.eq_of_val_eq e)
          simp [leaderOf,h2,h3,h6]
  dsimp only at same
  subst same
  have good : Good r := good
  have all (u : comdats.Collector) (um : u.val.map seen = want) : u.val.length < Std.Usize.max := by
    have : u.val.length = v.val.length := by
      have := congrArg List.length um
      rw [List.length_map,touch_length,List.length_map] at this; exact this
    omega
  have flags : (s.aux_count.val ≠ 0 ∧ s.storage_class.val = 3 ∧ s.value.val = 0 ∧ s.sym_type.val = 0 ∧ flag = true) ↔
      (s.aux_count != 0#u8) = true ∧ s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_STATIC ∧ s.value = 0#u32 ∧ s.sym_type = 0#u16 ∧ flag = true := by
    simp [UScalar.eq_equiv,bald_coff_types.IMAGE_SYM_CLASS_STATIC]
  rw [if_congr flags rfl rfl]
  rw [show touch at_.val i (leaderOf s.storage_class.val s.aux_count.val) (v.val.map seen) = want from rfl]
  rcases r with _ | y
  all_goals simp only [uncurry_apply_pair]
  on_goal 1 =>
    generalize hu : ({ slice := v.slice } : comdats.Collector) = u
    have um : u.val.map seen = want := by rw [← hu]; exact good
    have ul := all u um
  on_goal 2 =>
    generalize hu : ({ slice := Slice.from _ _ } : comdats.Collector) = u
    have um : u.val.map seen = want := by rw [← hu]; show List.map seen (Slice.val _) = _; rw [Slice.from_val]; exact good
    have ul := all u um
  all_goals
    by_cases yes : (s.aux_count != 0#u8) = true ∧ s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_STATIC ∧ s.value = 0#u32 ∧ s.sym_type = 0#u16 ∧ flag = true
    · rw [ite_eq_left yes]
      obtain ⟨y1,y2,y3,y4,y5⟩ := yes
      obtain ⟨x,run,len,xs⟩ := ha (by simpa using y1)
      have at_byte (k : Std.Usize) (lt : k.val < width) : ∃ y, Slice.index_usize x k = ok y ∧ l[p+k.val]? = some y := by
        obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec x k (show k.val < x.val.length by omega))
        exact ⟨y,run,by rw [← xs _ lt,is]; exact List.getElem?_eq_getElem _⟩
      obtain ⟨x14,r14,e14⟩ := at_byte 14#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨x12,r12,e12⟩ := at_byte 12#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨x13,r13,e13⟩ := at_byte 13#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨x8,r8,e8⟩ := at_byte 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨x9,r9,e9⟩ := at_byte 9#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨x10,r10,e10⟩ := at_byte 10#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨x11,r11,e11⟩ := at_byte 11#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at e14 e12 e13 e8 e9 e10 e11
      have enough : x.len ≥ 18#usize := by
        show (18#usize).val ≤ x.len.val
        rw [show x.len.val = x.val.length by simp,len]; simp only [UScalar.ofNatCore_val_eq]; omega
      have five : x14 = comdats.ASSOCIATIVE ↔ number (bytes l) (p+14) 1 = 5 := by
        have := number1 e14
        rw [← this,UScalar.eq_equiv]; simp [comdats.ASSOCIATIVE]
      simp only [y1,y2,y3,y4,y5,run,ite_true,bind_ok,bind_tc_ok,core.option.Option.filter,
        comdats.Collector.note.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3Shared2SliceU8Bool,
        comdats.Collector.note.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3Shared2SliceU8Bool.call_once,enough,decide_true,r14,q1,q2]
      refine then_ (p := fun r => r.1.val.map seen = want ++ _) ?_ fun ⟨w,b⟩ le => ⟨w,by cases b <;> rfl,le⟩
      refine then_ (p := fun w => w.val.map seen = want ++ _) ?_ fun w le => ⟨_,rfl,le⟩
      refine then_ (p := fun d => (core.num.U32.from_le_bytes d).val = detailAt l p width) ?_ fun d dv => ?_
      · by_cases f : x14 = comdats.ASSOCIATIVE
        · rw [detailAt,ite_eq_left (five.mp f),ite_eq_left f]
          refine then_ (p := fun h => h.val.length = 2 ∧ unsigned h.val = if width = 20 then number (bytes l) (p+16) 2 else 0) ?_ fun h ⟨hl,hv⟩ => ?_
          · split
            · rename_i more
              have w : width = 20 := by
                have : (20#usize).val ≤ x.len.val := more
                rw [show x.len.val = x.val.length by simp,len] at this; simp only [UScalar.ofNatCore_val_eq] at this; omega
              obtain ⟨x16,r16,e16⟩ := at_byte 16#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
              obtain ⟨x17,r17,e17⟩ := at_byte 17#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
              simp only [UScalar.ofNatCore_val_eq] at e16 e17
              simp only [r16,r17,bind_ok,bind_tc_ok]
              refine ⟨_,rfl,rfl,?_⟩
              rw [ite_eq_left w,← number2 e16 e17,Stub.word16]
            · rename_i more
              have w : ¬ width = 20 := fun e => more (by
                show (20#usize).val ≤ x.len.val
                rw [show x.len.val = x.val.length by simp,len,e]; rfl)
              refine ⟨_,rfl,by simp,?_⟩
              rw [ite_eq_right w]; rfl
          · obtain ⟨z0,z1,hz⟩ : ∃ z0 z1, h.val = [z0,z1] := by
              rcases hh : h.val with _ | ⟨z0,_ | ⟨z1,_ | ⟨_,_⟩⟩⟩ <;> rw [hh] at hl <;> simp at hl
              exact ⟨z0,z1,rfl⟩
            obtain ⟨y0,s0,t0⟩ := Straight.result (Array.index_usize_spec h 0#usize (by simp))
            obtain ⟨y1,s1,t1⟩ := Straight.result (Array.index_usize_spec h 1#usize (by simp))
            have t0 : y0 = z0 := by rw [t0]; simp [hz]
            have t1 : y1 = z1 := by rw [t1]; simp [hz]
            simp only [r12,r13,s0,s1,bind_ok,bind_tc_ok]
            refine ⟨_,rfl,?_⟩
            rw [← hv,← number2 e12 e13,Stub.word16,Stub.word32,hz,t0,t1]
            show unsigned [x12,x13,z0,z1] = unsigned [x12,x13]+65536*unsigned [z0,z1]
            simp only [unsigned]; omega
        · rw [detailAt,ite_eq_right fun e => f (five.mpr e),ite_eq_right f]
          simp only [r8,r9,r10,r11,bind_ok,bind_tc_ok]
          exact ⟨_,rfl,number4 e8 e9 e10 e11⟩
      · obtain ⟨w,pushed,wv⟩ := Straight.result (alloc.vec.Vec.push_spec u { «section» := n, detail := d, next := _, selection := x14, leader := .Elsewhere } (by clear * - ul; scalar_tac))
        refine ⟨w,pushed,?_⟩
        rw [wv,List.map_append,um]
        congr 1
        simp only [List.map_cons,List.map_nil,seen,dv,nv,← number1 e14]
        have sum : (core.num.U32.saturating_add at_ m).val = at_.val+1+s.aux_count.val := by
          rw [saturated,mv]
          simp only [U32.max_eq,UScalar.ofNatCore_val_eq]; omega
        rw [sum]
    · rw [ite_eq_right yes,List.append_nil]
      refine ⟨u,?_,um⟩
      repeat' split
      all_goals first | (simp; done) | exact absurd ⟨by assumption,by assumption,by assumption,by assumption,by assumption⟩ yes

/-! ### Along the rows of the Lean linker -/

/-- What a row adds to the list, if `flag` says which sections are COMDATs. -/
def track (data : Slice Std.U8) (h : PeLink.Header) (flag : Nat → Bool) (done : List Definition) (r : PeLink.Row) : List Definition :=
  if 0 < r.sect then
    touch r.place (r.sect.toNat-1) (leaderOf r.storage r.aux) done ++
      if r.aux ≠ 0 ∧ r.storage = 3 ∧ r.value = 0 ∧ r.type = 0 ∧ flag (r.sect.toNat-1) then
        [⟨r.sect.toNat-1,detailAt data.val (h.row (r.place+1)) h.width,r.place+1+r.aux,number (bytes data.val) (h.row (r.place+1)+14) 1,.Elsewhere⟩] else []
  else done

/-- A symbol of another section leads none of these. -/
theorem touch_other (at_ i : Nat) (k : comdats.Leader) (l : List Definition) (other : ∀ d ∈ l, d.part ≠ i) : touch at_ i k l = l := by
  fun_induction touch at_ i k l <;> simp_all

theorem touch_parts (at_ i : Nat) (k : comdats.Leader) (l : List Definition) : (touch at_ i k l).map (·.part) = l.map (·.part) := by
  fun_induction touch at_ i k l <;> simp_all
  split <;> simp_all

theorem track_parts {data : Slice Std.U8} {h : PeLink.Header} {flag : Nat → Bool} {done : List Definition} {r : PeLink.Row} (sect : r.sect ≤ h.sections)
    (low : ∀ d ∈ done, d.part < h.sections) : ∀ d ∈ track data h flag done r, d.part < h.sections := by
  intro d hd
  unfold track at hd
  split at hd
  · rcases List.mem_append.mp hd with hd | hd
    · have := List.mem_map_of_mem (f := (·.part)) hd
      rw [touch_parts] at this
      obtain ⟨e,he,is⟩ := List.mem_map.mp this
      rw [← is]; exact low e he
    · split at hd
      · cases List.mem_singleton.mp hd; show r.sect.toNat-1 < _; omega
      · cases hd
  · exact low d hd

theorem track_length {data : Slice Std.U8} {h : PeLink.Header} {flag : Nat → Bool} {done : List Definition} {r : PeLink.Row} :
    (track data h flag done r).length ≤ done.length+1 := by
  unfold track
  split
  · rw [List.length_append,touch_length]; split <;> simp
  · omega

#print axioms note_exact
end CoffComdats
