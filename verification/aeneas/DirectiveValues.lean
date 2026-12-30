import CoffDirectiveOption
import ByteSearch
import NumberWords
import OwnedText
import LiteralText
import Straight
import StubBytes
import PeLinkOptions

/-! **Bald reads the values of `.drectve` options as the Lean linker does:** `A=B`, which `/alternatename`, `/merge` and `/failifmismatch`
take, and the alignment of `/aligncomm`. -/
open Aeneas Aeneas.Std Result bald_coff_directive_option
open ByteText (text)
open PeLink (equation)
namespace DirectiveValues
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

private theorem chars (l : List Std.U8) : (text l).toList = l.map fun b => Char.ofNat b.val := by simp [text]

private theorem apart {l : List Std.U8} {c : Std.U8} (no : c ∉ l) : Char.ofNat c.val ∉ l.map fun b => Char.ofNat b.val := by
  intro m
  obtain ⟨b,mem,e⟩ := List.mem_map.mp m
  have := (ByteText.is_char b (Char.ofNat c.val)).mp e
  rw [ByteText.code (ByteText.low c)] at this
  exact no (UScalar.eq_of_val_eq this ▸ mem)

/-- `span` up to a character that is there. -/
private theorem span_at {c : Char} {l r : List Char} (no : c ∉ l) : (l ++ c :: r).span (· != c) = (l,c :: r) := by
  rw [List.span_eq_takeWhile_dropWhile]
  have all : ∀ x ∈ l, (x != c) = true := fun x m => by simpa using fun e : x = c => no (e ▸ m)
  rw [List.takeWhile_append_of_pos all,List.dropWhile_append_of_pos all]
  simp

private theorem span_no {c : Char} {l : List Char} (no : c ∉ l) : l.span (· != c) = (l,[]) := by
  rw [List.span_eq_takeWhile_dropWhile]
  have all : ∀ x ∈ l, (x != c) = true := fun x m => by simpa using fun e : x = c => no (e ▸ m)
  have a := List.takeWhile_append_of_pos (l₂ := []) all
  have b := List.dropWhile_append_of_pos (l₂ := []) all
  simp only [List.append_nil,List.takeWhile_nil,List.dropWhile_nil] at a b
  rw [a,b]

/-- **Both find the same two sides, or both find none.** -/
theorem pair_exact (v : Slice Std.U8) : ∃ o, key_value v = ok o ∧ o.map (fun p => (text p.1.val,text p.2.val)) = equation (text v.val) := by
  have eq : Char.ofNat (61#u8 : Std.U8).val = '=' := rfl
  unfold key_value equation
  rw [chars]
  rcases ByteSearch.search key_value.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () 61#u8 (fun b => rfl) v with ⟨k,it,found,lt,no,parts⟩ | ⟨⟨it,found⟩,no⟩
  · obtain ⟨a,cut,av⟩ := Stub.head v k (by omega)
    obtain ⟨n,n1,n2,nv⟩ := Straight.plusSize k 1#usize (by have := v.property; simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at nv
    obtain ⟨b,cut',bv⟩ := Stub.tail v n (by omega)
    rw [nv] at bv
    rw [← av] at no
    rw [← av,← bv] at parts
    have cut_ := span_at (r := b.val.map fun b => Char.ofNat b.val) (eq ▸ apart no)
    rw [parts,List.map_append,List.map_cons,eq,cut_]
    simp only [core.slice.Slice.iter,found,core.option.Try.branch,core.slice.index.Slice.index,cut,cut',n1,n2,lift,bind_ok,bind_tc_ok,uncurry_apply_pair]
    cases ha : a.val <;> cases hb : b.val <;>
      simp [core.slice.Slice.is_empty,core.bool.Bool.then_some,ha,hb,text,Slice.len,Slice.length]
  · rw [span_no (eq ▸ apart no)]
    refine ⟨none,?_,?_⟩
    · simp [core.slice.Slice.iter,found,core.option.Try.branch,core.option.FromResidual.from_residual]
    · cases v.val <;> rfl
#print axioms pair_exact

/-! ### Alignments -/

private theorem minus : core.str.pattern.character '-' = [45#u8] := by decide +kernel
private theorem plus : core.str.pattern.character '+' = [43#u8] := by decide +kernel

/-- LLVM reads each number that the Lean linker reads, if it has 64 bits. -/
theorem unsigned_exact {t : Str} {m : Nat} (h : PeLink.Link.number (text (Slice.val t)) = .ok m) (fits : m < 2^64) :
    NumberWords.Ascii (Slice.val t) ∧ (Slice.val t).head? ≠ some 45#u8 ∧ bald_args_spelling.numbers.llvm_unsigned t 0#u32 = ok (some (.ofNatCore m fits)) := by
  open NumberWords core.num.radix in
  obtain ⟨lo,hi,read,rest⟩ := number_parts h
  obtain ⟨full,plain,value_⟩ := WordText.inBase_value hi read
  rw [chars_codes] at value_
  have ascii : Ascii (Slice.val t) := by
    intro b mem
    rcases rest b mem with inside | low
    · have := plain _ (List.mem_map_of_mem (f := fun b : Std.U8 => Char.ofNat b.val) inside)
      rwa [ByteText.code (ByteText.low b)] at this
    · exact low
  refine ⟨ascii,?_,?_⟩
  · intro first
    cases ts : Slice.val t with
    | nil => rw [ts] at first; cases first
    | cons b bs =>
      rw [ts] at first h
      cases first
      have dash : Char.ofNat (45#u8 : Std.U8).val = '-' := rfl
      unfold PeLink.Link.number text at h
      rw [String.toList_ofList,List.map_cons,dash] at h
      have none_ (cs : List Char) : PeLink.Link.inBase 10 ('-'::cs) = none := by
        unfold PeLink.Link.inBase
        have : PeLink.Link.digitOf '-' = none := by decide
        simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.foldlM_cons,this,Option.bind_none]; rfl
      simp only [none_] at h
      cases h
  · obtain ⟨r,d,run,rv,dv⟩ := radix_exact t ascii
    have run : bald_args_spelling.auto_radix_digits t = ok (r,d) := run
    rw [← dv,← rv] at value_
    rw [← dv] at full
    rw [← rv] at lo hi
    cases ds : Slice.val d with
    | nil => rw [ds] at full; simp at full
    | cons b bs =>
      rw [ds] at value_
      have first : digit b.val < r.val := by
        rw [NumberWords.code,List.map_cons,value] at value_
        by_contra no; rw [ite_eq_right no] at value_; cases value_
      have noplus : b.val ≠ 43 := by
        intro e; rw [e] at first; have : digit 43 = 36 := by decide
        omega
      let big : Std.U64 := .ofNatCore m fits
      have parsed : core.num.U64.from_str_radix d r = ok (.Ok big) := by
        unfold core.num.U64.from_str_radix
        rw [ite_eq_left ⟨lo,hi⟩]
        show ok (unsigned r.val ((Slice.val d).map UScalar.val)) = _
        rw [ds,List.map_cons]
        have : unsigned r.val (b.val :: bs.map UScalar.val) = accumulate r.val 0#u64 (b.val :: bs.map UScalar.val) := by cases bs <;> simp [unsigned,noplus]
        rw [this]
        exact congrArg ok ((accumulate_iff r.val (by omega) 0#u64 big _).mpr value_)
      have signs : core.str.Str.starts_with core.str.pattern.PatternChar d '+' = ok false := by
        have np : ¬ (43#u8 = b) := fun e => noplus (by rw [← e]; rfl)
        simp [core.str.Str.starts_with,core.str.pattern.width,plus,ds,np]
      have some_ : core.str.Str.is_empty d = ok false := by simp [core.str.Str.is_empty,ds]
      unfold bald_args_spelling.numbers.llvm_unsigned
      simp only [ite_true,run,some_,parsed,signs,Bool.false_eq_true,ite_false,core.result.Result.ok,
        core.option.Try.branch,core.bool.Bool.then_some,uncurry_apply_pair,bind_ok,bind_tc_ok]
      simp [big]

private theorem signed_exact {t : Str} {m : Nat} (h : PeLink.Link.number (text (Slice.val t)) = .ok m) (fits : m < 31) :
    ∃ i : Std.I64, bald_args_spelling.numbers.llvm_signed 0#u32 t = ok (some i) ∧ i.val = m := by
  obtain ⟨_,first,run⟩ := unsigned_exact h (by omega)
  have none_ : core.str.Str.strip_prefix core.str.pattern.PatternChar t '-' = ok none := by
    unfold core.str.Str.strip_prefix
    have : core.str.pattern.width (core.str.pattern.PatternChar.literals '-') (Slice.val t) = none := by
      rw [core.str.pattern.width_none]
      intro p mem pre
      have : p = [45#u8] := by simpa [minus] using mem
      subst this
      obtain ⟨r,e⟩ := pre
      exact first (by rw [← e]; rfl)
    rw [this]; rfl
  have le : (U64.ofNatCore m (by show m < 2^64; omega)).val < 2^63 := by show m < 2^63; omega
  refine ⟨.ofIntCore ((U64.ofNatCore m (by show m < 2^64; omega)).val : Int) (by constructor <;> simp <;> omega),?_,?_⟩
  · unfold bald_args_spelling.numbers.llvm_signed
    simp only [none_,run,core.option.Option.and_then,bald_args_spelling.numbers.llvm_signed.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionI64.call_once,
      core.convert.num.TryFromI64U64.try_from,dite_eq_left le,core.result.Result.ok,bind_ok,bind_tc_ok]
  · simp

private theorem fits {n : Nat} (h : n < 31) : -2^(IScalarTy.I32.numBits-1) ≤ (n : Int) ∧ (n : Int) < 2^(IScalarTy.I32.numBits-1) := by
  constructor
  · simp
  · simp; omega

private theorem shifted_all : ∀ n : Fin 31,
    (IScalar.hcast .U64 (core.cmp.impls.OrdI32.max (core.num.I32.wrapping_shl 1#i32 (IScalar.hcast .U32 (.ofIntCore (ty := .I32) n.val (fits n.isLt)))) 1#i32)).val = 2^n.val := by
  decide +kernel

private theorem shifted {n : Nat} (small : n < 31) {i : Std.I32} (is : i.val = n) :
    (IScalar.hcast .U64 (core.cmp.impls.OrdI32.max (core.num.I32.wrapping_shl 1#i32 (IScalar.hcast .U32 i)) 1#i32)).val = 2^n := by
  have : i = IScalar.ofIntCore (ty := .I32) n (fits small) := IScalar.eq_of_val_eq (by rw [is]; simp)
  rw [this]
  exact shifted_all ⟨n,small⟩

/-- The name without quotation marks around it. -/
private theorem aligned_exact {x : Slice Std.U8} {n : Nat} {i : Std.I32} (bare : x.val.head? ≠ some 34#u8) (full : x.val ≠ []) (small : n < 31) (is : i.val = n) :
    ∃ w, aligned x i = ok (some (x,w)) ∧ w.val = 2^n := by
  refine ⟨_,?_,shifted small is⟩
  have none_ : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 1#usize) core.cmp.PartialEqU8 x (Array.make 1#usize [34#u8]) = ok none := by
    rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Array.to_slice (Array.make 1#usize [34#u8])) rfl]
    have : ¬ x.val.take 1 = [34#u8] := by
      intro e
      cases h : x.val with
      | nil => exact full h
      | cons b bs => rw [h] at e bare; simp at e bare; exact bare (congrArg UScalar.val e)
    simp [Slice.length,this]
  have there : core.slice.Slice.is_empty x = ok false := by
    cases h : x.val with
    | nil => exact absurd h full
    | cons b bs => simp [core.slice.Slice.is_empty,Slice.len,Slice.length,h]
  unfold aligned
  simp only [none_,core.option.Option.and_then,core.option.Option.unwrap_or,there,lift,core.bool.Bool.then_some,bind_ok,bind_tc_ok]
  simp

/-- **Bald takes each `/aligncomm` that the Lean linker takes, for the same name and alignment.** -/
theorem alignment_exact {v : Slice Std.U8} {word : String} {n : Nat} (h : PeLink.Link.aligned (text v.val) = some (word,n)) (bare : word.toList.head? ≠ some '"') :
    ∃ x w, common_alignment v = ok (some (x,w)) ∧ text x.val = word ∧ w.val = 2^n := by
  unfold PeLink.Link.aligned at h
  split at h
  case h_2 => cases h
  rename_i a b parts
  split at h
  case h_2 => cases h
  rename_i m read
  split at h
  · cases h
  rename_i ok_
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,not_le] at ok_
  obtain ⟨whole,noa,nob⟩ := WordText.fields_two parts
  rw [chars] at whole
  obtain ⟨l,r',e,la,lb⟩ := List.map_eq_append_iff.mp whole
  obtain ⟨c,r,rfl,cv,rb⟩ := List.map_eq_cons_iff.mp lb
  have cv : c = 44#u8 := UScalar.eq_of_val_eq ((ByteText.is_char c ',').mp cv)
  subst cv
  have ta : text l = a := by unfold text; rw [la,String.ofList_toList]
  have tb : text r = b := by unfold text; rw [rb,String.ofList_toList]
  have nor : 44#u8 ∉ r := fun m => nob (by rw [← rb]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
  obtain ⟨o,next,search,last,_,_⟩ := core.slice.iter.IteratorSliceIter.rposition.spec common_alignment.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ()
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Std.U8) (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U8)
    (fun b => decide (b = 44#u8)) ⟨v,0⟩ (fun b _ => rfl)
  simp only [List.drop_zero] at last
  cases o with
  | none => exact absurd (last 44#u8 (by rw [e]; simp)) (by simp)
  | some k =>
    obtain ⟨before,y,after,shape,kv,yes,rest⟩ := last
    have yes : y = 44#u8 := by simpa using yes
    subst yes
    have noafter : 44#u8 ∉ after := fun m => by simpa using rest _ m
    obtain ⟨rfl,rfl⟩ : before = l ∧ after = r := by
      have same := congrArg List.reverse (shape.symm.trans e)
      simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at same
      obtain ⟨x,y⟩ := ByteSearch.same_cut (by simpa using noafter) (by simpa using nor) same
      exact ⟨List.reverse_injective y,List.reverse_injective x⟩
    have len := congrArg List.length e
    simp only [List.length_append,List.length_cons] at len
    have bound := v.property
    obtain ⟨z,p1,p2,zv⟩ := Straight.plusSize k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at zv
    obtain ⟨s,tail,sv⟩ := Stub.tail v z (by omega)
    obtain ⟨x,head,xv⟩ := Stub.head v k (by omega)
    have sv : s.val = after := by rw [sv,zv,kv,e]; simp
    have xv : x.val = before := by rw [xv,kv,e]; simp
    rw [← tb,← sv] at read
    obtain ⟨ascii,_,_⟩ := unsigned_exact (t := s) read (by omega)
    have valid : (Str.utf8 s).validateUTF8 = true := ByteArray.validateUTF8_eq_true_iff.mpr (OwnedText.ascii s ascii)
    obtain ⟨i,run,iv⟩ := signed_exact (t := s) read ok_.2
    have room : -2^31 ≤ i.val ∧ i.val < 2^31 := by rw [iv]; omega
    obtain ⟨w,made,wv⟩ := aligned_exact (x := x) (i := .ofIntCore i.val room) (n := m)
      (by
        intro q
        apply bare
        rw [xv] at q
        rw [← ta,chars,List.head?_map,q]; rfl)
      (by
        intro q
        rw [xv] at q
        apply ok_.1
        rw [← ta,q]; rfl) ok_.2 (by simp [iv])
    refine ⟨x,w,?_,by rw [xv,ta],wv⟩
    unfold common_alignment
    simp only [core.slice.Slice.iter,search,core.option.Try.branch,p1,p2,lift,core.slice.index.Slice.index,tail,head,core.str.converts.from_utf8,valid,ite_true,core.result.Result.ok,run,
      core.convert.num.TryFromI32I64.try_from,dite_eq_left room,made,uncurry_apply_pair,bind_ok,bind_tc_ok]
#print axioms alignment_exact

end DirectiveValues
