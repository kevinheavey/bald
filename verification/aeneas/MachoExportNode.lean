import MachoExportEdges
import LinkFields

/-! A node of the export trie: the export whose name ends there and where its edges start. -/
open Aeneas Aeneas.Std Result ControlFlow
open MachoLink (ExportTarget Export)
open MachoLink.Tables (readUleb spelled)
open MachoLink.Tables.Trie (readExport readTarget)
open LinkBytes (bytes raw)
open bald_macho_incr_exports (Terminal)
namespace MachoExportFind
set_option linter.unusedSimpArgs false

/-- What a terminal says in the reference's words, with addresses that count from the image's start. -/
def target (t : Terminal) : ExportTarget := match t.kind with
  | .Regular => .regular t.addr.val
  | .ThreadLocal => .threadLocal t.addr.val
  | .Absolute => .absolute t.addr.val

def exported (path : List UInt8) (t : Terminal) : Export := ⟨spelled path,target t,t.weak⟩

/-- An export that names no other image and runs no resolver. Bald writes only these. -/
def plain (e : Export) : Bool := match e.target with
  | .reexport .. | .resolver .. => false
  | _ => true

/-- The export at a node, if the reference can read it and it is plain. -/
def leafOf (path : List UInt8) (leaf : ByteArray) : Option Export := (readExport 0 (path,leaf)).toOption.filter plain

private theorem foreign {path : List UInt8} {b : ByteArray} {f q : Nat} {x : Export} (first : readUleb b 0 = .ok (f,q)) (high : f/8 ≠ 0)
    (h : readExport 0 (path,b) = .ok x) : plain x = false := by
  simp only [readExport,first,CoreLink.bind_ok,MachoLink.Tables.pure_ok] at h
  obtain ⟨_,rfl_,⟨t,e⟩,read,_,_,rfl⟩ := h
  obtain rfl := Except.ok.inj rfl_
  simp only [readTarget,CoreLink.bind_ok] at read
  obtain ⟨⟨v,p⟩,_,read⟩ := read
  generalize f/8 = form at high read
  generalize f%4 = kind at read
  simp only at read
  split at read
  · exact absurd rfl high
  · exact absurd rfl high
  · exact absurd rfl high
  · simp only [CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq] at read
    obtain ⟨_,_,_,_,rfl,_⟩ := read; rfl
  · simp only [CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq] at read
    obtain ⟨_,_,_,_,rfl,_⟩ := read; rfl
  · simp only [CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq] at read
    obtain ⟨_,_,rfl,_⟩ := read; rfl
  · cases read

/-- The reference's reader on a terminal whose two numbers are known. -/
theorem leaf_numbers (path : List UInt8) {b : ByteArray} {f q : Nat} (first : readUleb b 0 = .ok (f,q)) :
    leafOf path b = match (readUleb b q).toOption with
      | none => none
      | some (v,e) => if f/8 = 0 ∧ f%4 ≠ 3 ∧ e = b.size then
          some ⟨spelled path,if f%4 = 0 then .regular v else if f%4 = 1 then .threadLocal v else .absolute v,f/4%2 = 1⟩ else none := by
  by_cases high : f/8 = 0
  case neg =>
    have : leafOf path b = none := by
      unfold leafOf
      cases h : readExport 0 (path,b) with
      | error _ => rfl
      | ok x => simp [Except.toOption,foreign first high h]
    rw [this]
    split
    · rfl
    · rw [ite_eq_right (fun h => high h.1)]
  simp only [leafOf,readExport,first,Bind.bind,Except.bind,readTarget]
  cases readUleb b q with
  | error _ => rfl
  | ok a =>
    obtain ⟨v,e⟩ := a
    simp only [Except.toOption]
    have kind : f%4 = 0 ∨ f%4 = 1 ∨ f%4 = 2 ∨ f%4 = 3 := by omega
    generalize f%4 = k at kind
    simp only [high]
    by_cases size : e = b.size <;> rcases kind with rfl | rfl | rfl | rfl <;>
      simp [Pure.pure,Except.pure,CoreLink.require,size,plain]

theorem decode_read (s : Slice Std.U8) (path : List UInt8) :
    ∃ r, bald_macho_incr_exports.TerminalBytes.decode s = ok r ∧ r.map (exported path) = leafOf path (bytes s.val) := by
  obtain ⟨f,q,flags,isf⟩ := number_read s 0#usize
  have isf : (readUleb (bytes s.val) 0).toOption = f.map fun v => (v.val,q.val) := isf
  unfold bald_macho_incr_exports.TerminalBytes.decode
  rw [flags]
  simp only [bind_ok,uncurry]
  cases f with
  | none =>
    refine ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],?_⟩
    cases h : readUleb (bytes s.val) 0 with
    | ok _ => rw [h] at isf; simp [Except.toOption] at isf
    | error _ => simp [leafOf,readExport,h,Bind.bind,Except.bind,Except.toOption]
  | some f =>
    obtain ⟨v,e,value,isv⟩ := number_read s q
    have readf : readUleb (bytes s.val) 0 = .ok (f.val,q.val) := by
      cases h : readUleb (bytes s.val) 0 with
      | error _ => rw [h] at isf; simp [Except.toOption] at isf
      | ok a => rw [h] at isf; simpa [Except.toOption] using isf
    have flag : bald_macho_incr_exports.WEAK_DEFINITION = 4#u64 := by simp only [bald_macho_incr_exports.WEAK_DEFINITION]
    have high : (f &&& ~~~(3#u64 ||| bald_macho_incr_exports.WEAK_DEFINITION) != 0#u64) = decide (8 ≤ f.val) := by
      have shift : (f.bv &&& ~~~(3#64 ||| 4#64) : BitVec 64) = f.bv >>> 3 <<< 3 := by
        have : (~~~(3#64 ||| 4#64) : BitVec 64) = BitVec.allOnes 64 <<< 3 := by decide
        rw [this]
        ext i hi
        simp only [BitVec.getElem_and,BitVec.getElem_shiftLeft,BitVec.getElem_ushiftRight,BitVec.getElem_allOnes]
        by_cases small : i < 3
        · simp [small]
        · simp [small,show 3 + (i - 3) = i by omega,BitVec.getLsbD_eq_getElem hi]
      have all : (f &&& ~~~(3#u64 ||| bald_macho_incr_exports.WEAK_DEFINITION)).val = f.val / 8 * 8 := by
        rw [flag]
        change (f.bv &&& ~~~(3#64 ||| 4#64) : BitVec 64).toNat = _
        rw [shift,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
        have := f.hBounds
        simp only [UScalarTy.U64_numBits_eq] at this
        change f.val / 2^3 * 2^3 % 2^64 = _
        omega
      rw [Bool.eq_iff_iff]
      simp only [bne_iff_ne,ne_eq,decide_eq_true_eq,UScalar.eq_equiv,all]
      change ¬ f.val/8*8 = 0 ↔ _
      omega
    have low : (f &&& 3#u64).val = f.val % 4 := by
      rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
    have weak : (f &&& bald_macho_incr_exports.WEAK_DEFINITION != 0#u64) = decide (f.val/4%2 = 1) := by
      have bit : (f &&& bald_macho_incr_exports.WEAK_DEFINITION).val = f.val/4%2*4 := by
        rw [flag,UScalar.val_and]
        change f.val &&& 2^2 = _
        rw [Nat.and_two_pow,Nat.toNat_testBit]; rfl
      rw [Bool.eq_iff_iff]
      simp only [bne_iff_ne,ne_eq,decide_eq_true_eq,UScalar.eq_equiv,bit]
      change ¬ f.val/4%2*4 = 0 ↔ _
      omega
    simp only [core.option.Try.branch,bind_ok,lift,high,weak,value,uncurry,bald_macho_incr_exports.Terminal.new]
    rw [leaf_numbers path readf,isv]
    cases v with
    | none =>
      refine ⟨none,?_,rfl⟩
      split_ifs <;> simp [core.option.Try.branch,core.option.FromResidual.from_residual]
    | some v =>
      simp only [Option.map_some]
      by_cases big : 8 ≤ f.val
      · exact ⟨none,by simp [big],by rw [ite_eq_right (by omega)]; rfl⟩
      · have form : f.val/8 = 0 := by omega
        have size : (bytes s.val).size = s.val.length := by simp
        have ended : (e = Slice.len s) ↔ e.val = s.val.length := by rw [UScalar.eq_equiv]; simp
        simp only [big,decide_false,Bool.false_eq_true,ite_false,form,true_and,size]
        generalize f &&& 3#u64 = k at low
        split
        case h_1 =>
          have : f.val%4 = 0 := low.symm
          by_cases stop : e.val = s.val.length <;> simp [this,core.bool.Bool.then_some,ended,stop,exported,target]
        case h_2 =>
          have : f.val%4 = 1 := low.symm
          by_cases stop : e.val = s.val.length <;> simp [this,core.bool.Bool.then_some,ended,stop,exported,target]
        case h_3 =>
          have : f.val%4 = 2 := low.symm
          by_cases stop : e.val = s.val.length <;> simp [this,core.bool.Bool.then_some,ended,stop,exported,target]
        case h_4 n0 n1 n2 =>
          have ne (y : Std.U64) (h : k ≠ y) : f.val%4 ≠ y.val := fun q => h (UScalar.eq_of_val_eq (low.trans q))
          have : f.val%4 ≠ 0 := ne 0#u64 n0
          have : f.val%4 ≠ 1 := ne 1#u64 n1
          have : f.val%4 ≠ 2 := ne 2#u64 n2
          exact ⟨none,by simp,by rw [ite_eq_right (by omega)]; rfl⟩

/-- The start of a node as the reference reads it: its export, and where its edges start. None if the export
cannot be read or is not plain. -/
def start (b : ByteArray) (path : List UInt8) (p : Nat) : Option (Option Export × Nat) :=
  (readUleb b p).toOption.bind fun (n,q) =>
    if n = 0 then some (none,q) else (CoreLink.slice b q n).toOption.bind fun leaf => (leafOf path leaf).map fun e => (some e,q+n)

theorem node_read (wide : Wide) (d : Slice Std.U8) (p : Std.Usize) (path : List UInt8) :
    ∃ r, bald_macho_incr_exports.node d p = ok r ∧
      r.map (fun (t,q) => (t.map (exported path),q.val)) = start (bytes d.val) path p.val := by
  obtain ⟨n,q,run,number⟩ := number_read d p
  unfold bald_macho_incr_exports.node start
  rw [run,number]
  simp only [bind_ok,uncurry]
  cases n with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
  | some n =>
    obtain ⟨m,small,mv⟩ := offset wide n
    simp only [core.option.Try.branch,bind_ok,small,core.result.Result.ok,lift,Option.map_some,Option.bind_some]
    have sum := Std.Usize.checked_add_bv_spec q m
    have cap := d.property
    have zero : (m = 0#usize) ↔ n.val = 0 := by rw [UScalar.eq_equiv,mv]; rfl
    cases add : Std.Usize.checked_add q m with
    | none =>
      rw [add] at sum
      have over : Std.Usize.max < q.val + m.val := sum
      have some_ : ¬ n.val = 0 := by have := q.hBounds; scalar_tac
      refine ⟨none,by simp [core.option.FromResidual.from_residual],?_⟩
      have : ¬ q.val + n.val ≤ d.val.length := by omega
      simp [some_,CoreLink.slice,this,Except.toOption]
    | some e =>
      rw [add] at sum
      have ev : e.val = q.val + m.val := sum.2.1
      by_cases none_ : n.val = 0
      · exact ⟨some (none,e),by simp [zero.mpr none_],by simp [none_,ev,mv]⟩
      · have some_ : ¬ m = 0#usize := fun h => none_ (zero.mp h)
        simp only [some_,none_,ite_false]
        by_cases fits : q.val + n.val ≤ d.val.length
        · obtain ⟨s,cut,part⟩ : ∃ s : Slice Std.U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d
              {start := q, «end» := e} = ok (some s) ∧ s.val = Stub.field d.val q.val n.val := by
            have inside : q ≤ e ∧ e ≤ d.length := ⟨by scalar_tac,by change e.val ≤ d.val.length; omega⟩
            refine ⟨.from (d.val.slice q.val e.val) (by scalar_tac),?_,by simp [List.slice,Stub.field,ev,mv]⟩
            simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,inside,and_self,ite_true]
          have whole : CoreLink.slice (bytes d.val) q.val n.val = .ok (bytes s.val) := by
            simp only [CoreLink.slice,LinkBytes.bytes_size,fits,ite_true,LinkFields.bytes_extract,part]
          obtain ⟨t,decoded,is⟩ := decode_read s path
          rw [whole]
          simp only [bind_ok,cut,decoded,Except.toOption,Option.bind_some,← is]
          cases t with
          | none => exact ⟨none,by simp [core.option.FromResidual.from_residual],rfl⟩
          | some t => exact ⟨some (some t,e),by simp,by simp [ev,mv]⟩
        · have outside : ¬ (q ≤ e ∧ e ≤ d.length) := by
            rintro ⟨_,h⟩
            have : e.val ≤ d.val.length := h
            omega
          refine ⟨none,?_,by simp [CoreLink.slice,fits,Except.toOption]⟩
          simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,show ¬ (q.val ≤ e.val ∧ e.val ≤ d.val.length) by omega,core.option.FromResidual.from_residual]

#print axioms decode_read
end MachoExportFind
