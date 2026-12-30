import CoffRecords
import ShortArchiveTables
import PeLinkReadProof

/-! **Bald reads the header of a member of an archive as the Lean linker does.** -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_archive
open Stub (field)
open LinkBytes (bytes raw)
open CoffRecords
namespace ArchiveHeader
set_option linter.unusedSimpArgs false

/-- Bald's digits. -/
def digit (b : Std.U8) : Bool := 48 ≤ b.val && b.val < 58

/-- The number that digits spell after `v`. -/
def spelled (v : Nat) (l : List Std.U8) : Nat := l.foldl (fun v b => 10*v+(b.val-48)) v

private theorem spelled_le (l : List Std.U8) : ∀ v, v ≤ spelled v l := by
  induction l with
  | nil => intro v; exact Nat.le_refl v
  | cons b l ih => intro v; exact Nat.le_trans (by omega) (ih (10*v+(b.val-48)))

theorem prefix_run (t : Slice Std.U8) : ∀ (n : Nat) (v c : Std.Usize), t.val.length-c.val = n → c.val ≤ t.val.length →
    spelled v.val ((t.val.drop c.val).takeWhile digit) ≤ Std.Usize.max →
    ∃ w d, bald_ar.decimal_prefix_loop t v c = ok (if d.val = 0 then none else some (w,d)) ∧ w.val = spelled v.val ((t.val.drop c.val).takeWhile digit) ∧
      d.val = c.val+((t.val.drop c.val).takeWhile digit).length := by
  intro n
  induction n with
  | zero =>
    intro v c left le small
    have none_ : t.val.drop c.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨v,c,?_,by rw [none_]; rfl,by rw [none_]; rfl⟩
    unfold bald_ar.decimal_prefix_loop
    refine LoopRounds.last ?_
    unfold bald_ar.decimal_prefix_loop.body
    have out : ¬ c < t.len := by rw [UScalar.lt_equiv]; simp; omega
    by_cases z : c.val = 0
    · have : c = 0#usize := UScalar.eq_of_val_eq z
      subst this
      have out : ¬ 0#usize < t.len := out
      simp only [out,ite_false]
      simp [core.bool.Bool.then_some]
    · have : c ≠ 0#usize := fun e => z (by rw [e]; rfl)
      simp [out,this,z,core.bool.Bool.then_some]
  | succ n ih =>
    intro v c left le small
    have lt : c.val < t.val.length := by omega
    obtain ⟨b,at_,is⟩ := Straight.result (Slice.index_usize_spec t c lt)
    have cons : t.val.drop c.val = b :: t.val.drop (c.val+1) := by rw [is]; exact List.drop_eq_getElem_cons lt
    have in_ : c < t.len := by rw [UScalar.lt_equiv]; simpa using lt
    have top := t.property
    by_cases d : digit b = true
    · have range : 48 ≤ b.val ∧ b.val < 58 := by simpa [digit] using d
      have asks : core.num.U8.is_ascii_digit b = ok true := congrArg ok (decide_eq_true (by omega))
      rw [cons,List.takeWhile_cons_of_pos d] at small ⊢
      have more : 10*v.val+(b.val-48) ≤ Std.Usize.max := (spelled_le _ _).trans small
      obtain ⟨m,mul,mv⟩ : ∃ m, Usize.checked_mul v 10#usize = some m ∧ m.val = v.val*10 := by
        have spec := Usize.checked_mul_bv_spec v 10#usize
        cases e : Usize.checked_mul v 10#usize with
        | none => rw [e] at spec; simp at spec; omega
        | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
      have dv : (UScalar.cast .Usize (Std.U8.wrapping_sub b 48#u8) : Std.Usize).val = b.val-48 := by
        have sub : (Std.U8.wrapping_sub b 48#u8).val = b.val-48 := by
          have := b.bv.isLt
          rw [U8.wrapping_sub_val_eq]
          have : UScalar.size .U8 = 256 := by scalar_tac
          rw [this]
          simp only [UScalar.ofNatCore_val_eq]; omega
        rw [UScalar.cast_val_eq,sub]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have less : b - 48#u8 = ok (Std.U8.wrapping_sub b 48#u8) := by
        obtain ⟨z,ran,zv⟩ := Straight.result (Std.U8.sub_spec (x := b) (y := 48#u8) (by simp only [UScalar.ofNatCore_val_eq]; omega))
        rw [ran]
        have low : (Std.U8.wrapping_sub b 48#u8).val = b.val-48 := by
          rw [UScalar.cast_val_eq] at dv
          rwa [Nat.mod_eq_of_lt (by scalar_tac)] at dv
        exact congrArg ok (UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq] at zv; omega))
      obtain ⟨w,add,wv⟩ : ∃ w, Usize.checked_add m (UScalar.cast .Usize (Std.U8.wrapping_sub b 48#u8)) = some w ∧ w.val = m.val+(b.val-48) := by
        have spec := Usize.checked_add_bv_spec m (UScalar.cast .Usize (Std.U8.wrapping_sub b 48#u8))
        cases e : Usize.checked_add m (UScalar.cast .Usize (Std.U8.wrapping_sub b 48#u8)) with
        | none => rw [e] at spec; rw [dv] at spec; simp only [UScalar.max] at spec; scalar_tac
        | some z => rw [e] at spec; simp only [dv] at spec; exact ⟨z,rfl,spec.2.1⟩
      obtain ⟨c',p1,p2,cv⟩ := Straight.plusSize c 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at cv
      have same : 10*v.val+(b.val-48) = w.val := by omega
      have small' : spelled w.val ((t.val.drop c'.val).takeWhile digit) ≤ Std.Usize.max := by
        rw [cv,← same]; exact small
      obtain ⟨x,y,run,xv,yv⟩ := ih w c' (by omega) (by omega) small'
      refine ⟨x,y,?_,by rw [xv,cv,← same]; rfl,by rw [yv,cv,List.length_cons]; omega⟩
      rw [← run]
      unfold bald_ar.decimal_prefix_loop
      refine LoopRounds.more ?_
      simp only [bald_ar.decimal_prefix_loop.body,in_,ite_true,at_,asks,lift,less,mul,add,p1,p2,core.option.Try.branch,bind_ok,bind_tc_ok]
    · have asks : core.num.U8.is_ascii_digit b = ok false := congrArg ok (decide_eq_false (by simp only [digit,Bool.and_eq_true,decide_eq_true_eq] at d; omega))
      rw [cons,List.takeWhile_cons_of_neg d]
      refine ⟨v,c,?_,rfl,rfl⟩
      unfold bald_ar.decimal_prefix_loop
      refine LoopRounds.last ?_
      by_cases z : c.val = 0
      · have : c = 0#usize := UScalar.eq_of_val_eq z
        subst this
        simp only [bald_ar.decimal_prefix_loop.body,in_,ite_true,at_,asks,bind_ok,bind_tc_ok]
        simp [core.bool.Bool.then_some]
      · have : c ≠ 0#usize := fun e => z (by rw [e]; rfl)
        simp only [bald_ar.decimal_prefix_loop.body,in_,ite_true,at_,asks,bind_ok,bind_tc_ok]
        simp [this,z,core.bool.Bool.then_some]

theorem decimal_exact {t : Slice Std.U8} {s : String} {n : Nat} (ok_ : CoreLink.Archive.decimal s = .ok n) (codes : s.toList.map Char.toNat = t.val.map (·.val))
    (high : ∀ b ∈ t.val, 32 ≤ b.val) (small : n ≤ Std.Usize.max) : ∃ v, bald_ar.decimal_field t = ok (some v) ∧ v.val = n := by
  have number := Short.decimal_same ok_
  obtain ⟨ds,ws,whole,some_,digits,spaces,_⟩ := Short.decimal_digits ok_
  rw [codes] at number
  have asks : (fun c : Nat => 48 ≤ c && c < 58) ∘ (fun b : Std.U8 => b.val) = digit := rfl
  have value : spelled 0 (t.val.takeWhile digit) = n := by
    rw [← number]
    unfold Short.decimal spelled
    rw [List.takeWhile_map,asks,List.foldl_map]
  rw [whole,List.map_append] at codes
  obtain ⟨a,b,ab,av,bv⟩ := List.map_eq_append_iff.mp codes.symm
  have all_a : ∀ x ∈ a, digit x = true := by
    intro x hx
    obtain ⟨c,hc,e⟩ := List.mem_map.mp (show x.val ∈ ds.map Char.toNat by rw [← av]; exact List.mem_map_of_mem hx)
    have := Short.digit_code.mp (digits c hc)
    unfold digit; simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  have all_b : ∀ x ∈ b, x.val = 32 := by
    intro x hx
    obtain ⟨c,hc,e⟩ := List.mem_map.mp (show x.val ∈ ws.map Char.toNat by rw [← bv]; exact List.mem_map_of_mem hx)
    have := Short.space_code (spaces c hc)
    have := high x (by rw [ab]; exact List.mem_append_right _ hx)
    omega
  have front : t.val.takeWhile digit = a := by
    rw [ab,List.takeWhile_append_of_pos all_a]
    cases b with
    | nil => simp
    | cons x b =>
      have := all_b x (List.mem_cons_self ..)
      rw [List.takeWhile_cons_of_neg (by simp [digit,this]),List.append_nil]
  have count : (t.val.takeWhile digit).length = ds.length := by
    rw [front]
    have := congrArg List.length av
    simpa using this
  obtain ⟨w,d,run,wv,dv⟩ := prefix_run t _ 0#usize 0#usize rfl (by simp) (by simpa [value] using small)
  simp only [UScalar.ofNatCore_val_eq,List.drop_zero,value,Nat.zero_add] at wv dv
  have some_' : ¬ d.val = 0 := by rw [dv,count]; exact fun e => some_ (List.length_eq_zero_iff.mp e)
  rw [ite_eq_right some_'] at run
  obtain ⟨r,cut,rv⟩ := Stub.tail t d (by rw [dv]; exact (List.takeWhile_sublist _).length_le)
  refine ⟨w,?_,wv⟩
  unfold bald_ar.decimal_field bald_ar.decimal_prefix
  simp only [run,core.option.Try.branch,core.slice.index.Slice.index,cut,core.slice.Slice.iter,bind_ok,bind_tc_ok,uncurry_apply_pair]
  have blank := core.slice.iter.IteratorSliceIter.all_eq bald_ar.decimal_field.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () (fun b => decide (b = 32#u8))
    (fun b => rfl) r 0
  have rest : r.val = b := by rw [rv,dv,front,ab]; simp
  have : ((r.val.drop 0).all fun b => decide (b = 32#u8)) = true := by
    rw [List.drop_zero,rest,List.all_eq_true]
    intro x hx
    exact decide_eq_true (UScalar.eq_of_val_eq (all_b x hx))
  rw [blank,this]
  simp only [bind_ok,bind_tc_ok,uncurry_apply_pair,core.bool.Bool.then_some,ite_true]

private theorem codes_of {l : List Std.U8} {p n : Nat} (fits : p+n ≤ l.length) : Short.slice (bytes l) p n = (field l p n).map (·.val) := by
  apply List.ext_getElem
  · simp [Short.slice,field]; omega
  · intro i h1 h2
    have lt : i < n := by simpa [Short.slice] using h1
    have size : (bytes l).size = l.length := LinkBytes.bytes_size l
    simp only [Short.slice,List.getElem_map,List.getElem_range,Short.byte]
    rw [dite_eq_left (by rw [size]; omega)]
    simp only [field,List.getElem_take,List.getElem_drop]
    simp [bytes,raw,ByteArray.getElem_eq_getElem_data]

private theorem clear_one {w : Nat} (x m : BitVec w) (h : m.toNat = 1) : (x &&& ~~~m).toNat = x.toNat/2*2 := by
  have same : x &&& ~~~m = (x >>> 1) <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    have bit : m.getLsbD i = decide (i < 1) := by
      have := Nat.testBit_two_pow_sub_one 1 i
      rw [BitVec.getLsbD,h]; exact this
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,bit,lt]
    by_cases low : i < 1
    · simp [low]
    · simp [low,Nat.add_sub_cancel' (Nat.le_of_not_lt low)]
  rw [same,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) x.isLt)

/-- Headers are at even places. -/
theorem even_exact (x : Std.Usize) (small : x.val < Std.Usize.max) : ∃ y, bald_ar.align2 x = ok (some y) ∧ y.val = x.val+x.val%2 := by
  obtain ⟨m,add,mv⟩ : ∃ m, Usize.checked_add x 1#usize = some m ∧ m.val = x.val+1 := by
    have spec := Usize.checked_add_bv_spec x 1#usize
    cases e : Usize.checked_add x 1#usize with
    | none => rw [e] at spec; simp at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
  refine ⟨m &&& ~~~1#usize,?_,?_⟩
  · unfold bald_ar.align2
    simp only [add,lift,core.option.Option.map,bald_ar.align2.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize,
      bald_ar.align2.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once,bind_ok,bind_tc_ok]
  · have low : (m &&& ~~~1#usize).val = m.val/2*2 := clear_one m.bv (1#usize : Std.Usize).bv rfl
    rw [low,mv]; omega

/-- A header of 60 bytes ends in a mark. -/
theorem marked_exact {data : Slice Std.U8} {off : Std.Usize} (room : off.val+60 ≤ data.val.length)
    (mark : CoreLink.field (bytes data.val) (off.val+58) 2 = .ok 0x0a60) :
    ∃ h start, bald_ar.Header.at data off = ok (.Ok ⟨h,start⟩) ∧ h.val = field data.val off.val 60 ∧ start.val = off.val+60 := by
  obtain ⟨h,cut,hv⟩ := slice_at data off 60#usize (by simpa using room)
  simp only [UScalar.ofNatCore_val_eq] at hv
  have hl : h.val.length = 60 := by rw [hv,field,List.length_take,List.length_drop]; omega
  obtain ⟨m,part,mv⟩ := Stub.middle h 58#usize 60#usize (by simp) (by simp [hl])
  obtain ⟨start,p1,p2,sv⟩ := Straight.plusSize off 60#usize (by have := data.property; simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at sv mv
  have same : m.val = [96#u8,10#u8] := by
    have tail : m.val = field data.val (off.val+58) 2 := by
      rw [mv,hv,field,field,List.drop_take,List.drop_drop,List.take_take]; rfl
    have value := (PeLink.field_ok mark).2
    rw [LinkFields.number_unsigned _ _ _ (by omega),← tail] at value
    have two : m.val.length = 2 := by rw [tail,field,List.length_take,List.length_drop]; omega
    rcases hm : m.val with _ | ⟨x,_ | ⟨y,_ | ⟨_,_⟩⟩⟩ <;> rw [hm] at two value <;> simp at two
    simp only [Stub.unsigned] at value
    have hx := x.bv.isLt
    have hy := y.bv.isLt
    have hx : x.val < 256 := by simpa using hx
    have hy : y.val < 256 := by simpa using hy
    rw [show x = 96#u8 from UScalar.eq_of_val_eq (by show x.val = 96; omega),show y = 10#u8 from UScalar.eq_of_val_eq (by show y.val = 10; omega)]
  refine ⟨h,start,?_,hv,sv⟩
  have eq : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqArray 2#usize core.cmp.PartialEqU8) m (Array.make 2#usize [96#u8,10#u8]) = ok false := by
    refine (Stub.differ m (Array.make 2#usize [96#u8,10#u8])).trans ?_
    simp [same]
  unfold bald_ar.Header.at
  simp only [cut,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.slice.index.Slice.index,part,eq,p1,p2,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

private theorem trims {p : Std.U8 → Bool} {q : Nat → Bool} : ∀ {l : List Std.U8}, (∀ b ∈ l, p b = q b.val) → (l.dropWhile p).map (·.val) = (l.map (·.val)).dropWhile q
  | [], _ => rfl
  | b :: l, same => by
    have h := same b (List.mem_cons_self ..)
    rw [List.map_cons]
    cases e : p b with
    | true => rw [List.dropWhile_cons_of_pos e,List.dropWhile_cons_of_pos (h ▸ e),trims fun x hx => same x (List.mem_cons_of_mem _ hx)]
    | false => rw [List.dropWhile_cons_of_neg (by simp [e]),List.dropWhile_cons_of_neg (by simp [← h,e]),List.map_cons]

/-- **Bald reads a member's header as the Lean linker does.** What follows the header has no number at the name. -/
theorem stored_exact {data : Slice Std.U8} {off : Std.Usize} {names : Option ByteArray} {s : CoreLink.Archive.Step}
    (step : CoreLink.Archive.step false (bytes data.val) names off.val = .ok s) (gnu : Short.Gnu (Short.slice (bytes data.val) off.val 16) = true)
    (clean : ∀ c ∈ Short.slice (bytes data.val) (off.val+48) 10, 32 ≤ c) (even : off.val%2 = 0) (short : data.val.length < Std.Usize.max) :
    ∃ (t : Stored) (size : Nat), stored data off false = ok (.Ok t) ∧ t.external = false ∧ t.«name».val.map (·.val) = Short.unpadded (Short.slice (bytes data.val) off.val 16) ∧
      off.val+60+size ≤ data.val.length ∧ t.body.val = field data.val (off.val+60) size ∧ t.next.val = s.next ∧ t.next.val%2 = 0 ∧
      (t.at_eof = true ↔ off.val+60+size = data.val.length) ∧ off.val+60+size ≤ s.next ∧ size = Short.decimal (Short.slice (bytes data.val) (off.val+48) 10) := by
  obtain ⟨d,e,size,_,mark,sized,number,room,next⟩ := Short.step_parts step gnu
  rw [LinkBytes.bytes_size] at room
  obtain ⟨h,start,made,hv,sv⟩ := marked_exact (by omega) mark
  have hl : h.val.length = 60 := by rw [hv,field,List.length_take,List.length_drop]; omega
  have within (p n : Nat) (le : p+n ≤ 60) : (h.val.drop p).take n = field data.val (off.val+p) n := by
    rw [hv,field,field,List.drop_take,List.drop_drop,List.take_take]; congr 1; omega
  -- The name.
  obtain ⟨f,cutf,fv⟩ := Stub.head h 16#usize (by simp [hl])
  simp only [UScalar.ofNatCore_val_eq] at fv
  have fv : f.val = field data.val off.val 16 := by have := within 0 16 (by omega); simpa [← fv] using this
  have fc := codes_of (l := data.val) (p := off.val) (n := 16) (by omega)
  rw [← fv] at fc
  have high : ∀ b ∈ f.val, 32 ≤ b.val := by
    intro b hb
    rw [fc] at gnu
    unfold Short.Gnu at gnu
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at gnu
    exact gnu.1 b.val (List.mem_map_of_mem hb)
  obtain ⟨n,trim,nv,np⟩ : ∃ n, core.slice.ascii.SliceU8.trim_ascii_end f = ok n ∧ n.val.map (·.val) = Short.unpadded (f.val.map (·.val)) ∧ n.val <+: f.val := by
    refine ⟨_,rfl,?_,by
      show (Slice.from _ _).val <+: _
      rw [Slice.from_val]
      have := List.reverse_prefix.mpr (List.dropWhile_suffix (fun b : Std.U8 => decide (b.val = 32 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 12 ∨ b.val = 13)) (l := f.val.reverse))
      rwa [List.reverse_reverse] at this⟩
    unfold Short.unpadded
    show List.map _ (Slice.from _ _).val = _
    rw [Slice.from_val,List.map_reverse,show (f.val.map (·.val)).reverse = f.val.reverse.map (·.val) from List.map_reverse.symm]
    congr 1
    refine trims fun b hb => ?_
    have := high b (List.mem_reverse.mp hb)
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,beq_iff_eq]; omega
  -- Its size.
  obtain ⟨g,cutg,gv⟩ := Stub.middle h 48#usize 58#usize (by simp) (by simp [hl])
  simp only [UScalar.ofNatCore_val_eq] at gv
  have gv : g.val = field data.val (off.val+48) 10 := by rw [gv]; exact within 48 10 (by omega)
  obtain ⟨w,counted,wv⟩ := decimal_exact number (by rw [(Short.spelled_codes sized).1,codes_of (by omega),← gv]) (t := g) (by
    intro b hb
    rw [gv] at hb
    exact clean b.val (by rw [codes_of (by omega)]; exact List.mem_map_of_mem hb)) (by have := data.property; omega)
  obtain ⟨body,cutb,bv⟩ := slice_at data start w (by omega)
  obtain ⟨stop,q1,q2,ev⟩ := Straight.plusSize start w (by have := data.property; omega)
  have plain : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 3#usize) core.cmp.PartialEqU8 n (Array.make 3#usize [35#u8,49#u8,47#u8]) = ok none := by
    rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Array.make 3#usize [35#u8,49#u8,47#u8]).to_slice rfl,ite_eq_right]
    intro front
    have front : n.val.take 3 = [35#u8,49#u8,47#u8] := by simpa [Array.make] using front
    rw [fc] at gnu
    unfold Short.Gnu at gnu
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at gnu
    refine gnu.2.1 (List.isPrefixOf_iff_prefix.mpr ?_)
    have : [35#u8,49#u8,47#u8] <+: f.val := (front ▸ List.take_prefix 3 n.val).trans np
    exact this.map (·.val)
  obtain ⟨on,align,on_⟩ : ∃ on, bald_ar.align2 stop = ok (some on) ∧ on.val = stop.val+stop.val%2 := even_exact stop (by omega)
  refine ⟨⟨n,body,false,decide (stop = data.len),on⟩,size,?_,rfl,by rw [fc]; exact nv,room,by rw [bv,sv,wv],by show on.val = _; omega,by show on.val%2 = 0; omega,?_,by omega,by
    rw [← (Short.spelled_codes sized).1,Short.decimal_same number]⟩
  rotate_left
  · show decide (stop = data.len) = true ↔ _
    rw [decide_eq_true_eq,UScalar.eq_equiv,ev,sv,wv]; simp
  unfold stored
  simp only [made,bald_ar.Header.name_field,core.slice.index.Slice.index,cutf,trim,bald_ar.Header.size_field,cutg,counted,bald_ar.Header.impl.body_start,
    bald_ar.member_body,cutb,core.option.Option.Insts.AnyhowContextTNever.with_context,core.option.Option.Insts.AnyhowContextTNever.context,align,core.result.Result.Insts.CoreOpsTry.branch,q1,q2,plain,lift,bind_ok,bind_tc_ok,
    Bool.false_eq_true,ite_false]

#print axioms prefix_run
#print axioms decimal_exact
#print axioms marked_exact
#print axioms even_exact
#print axioms stored_exact
end ArchiveHeader
