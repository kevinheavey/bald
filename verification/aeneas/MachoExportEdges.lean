import MachoExportNumber
import StubBytes

/-! The edges of a node in the export trie: each label with its child, and the one that a name follows. -/
open Aeneas Aeneas.Std Result ControlFlow
open MachoLink.Tables (readUleb readName)
open MachoLink.Tables.Trie (children)
open LinkBytes (bytes raw)
namespace MachoExportFind
set_option linter.unusedSimpArgs false

/-- A 64-bit host, on which every offset in the trie is a `usize`. -/
abbrev Wide : Prop := System.Platform.numBits = 64

theorem offset (wide : Wide) (v : Std.U64) : ∃ n : Std.Usize,
    core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from v = ok (.Ok n) ∧ n.val = v.val := by
  obtain ⟨r,run,fits,-⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec v)
  have : v.val ≤ Std.Usize.max := by
    have small := v.hBounds
    have top : Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Std.Usize.max,Std.Usize.numBits]
    rw [top,wide]
    simp only [UScalarTy.U64_numBits_eq] at small
    omega
  obtain ⟨n,rfl,is⟩ := fits this
  exact ⟨n,run,is⟩

theorem byte_at (l : List Std.U8) (p : Nat) (h : p < l.length) :
    (bytes l).get p (by simpa using h) = raw l[p] := by
  change (bytes l).data[p]'_ = _
  simp [bytes]

theorem name_read (l : List Std.U8) (p : Nat) (before : List UInt8) :
    let i := (l.drop p).findIdx (· = 0#u8)
    (readName (bytes l) p before).toOption =
      if i < (l.drop p).length then some (before.reverse ++ ((l.drop p).take i).map raw,p + i + 1) else none := by
  induction h : l.length - p generalizing p before with
  | zero =>
    rw [readName]
    have : ¬ p < (bytes l).size := by simp; omega
    rw [dite_eq_right this,List.drop_eq_nil_of_le (by omega)]
    simp [Except.toOption]
  | succ n ih =>
    have small : p < l.length := by omega
    rw [readName]
    rw [dite_eq_left (by simpa using small),byte_at l p small,List.drop_eq_getElem_cons small]
    simp only [List.findIdx_cons]
    by_cases zero : l[p] = 0#u8
    · have : raw l[p] = 0 := by rw [zero]; rfl
      simp [zero,this,Except.toOption]
      rfl
    · have : raw l[p] ≠ 0 := fun e => zero ((UScalar.eq_equiv_bv_eq _ _).mpr (congrArg UInt8.toBitVec e))
      have next := ih (p+1) (raw l[p] :: before) (by omega)
      simp only at next
      simp only [this,ite_false,zero,decide_false,Bool.false_eq_true,next,List.length_cons,Nat.add_lt_add_iff_right]
      split_ifs
      · simp only [List.reverse_cons,List.append_assoc,List.take_succ_cons,List.map_cons,List.singleton_append,Option.some.injEq,Prod.mk.injEq,true_and]
        omega
      · rfl

/-- An edge's label, child and end, as the reference reads them. -/
def link (b : ByteArray) (p : Nat) : Option (List UInt8 × Nat × Nat) :=
  (readName b p).toOption.bind fun (l,q) => (readUleb b q).toOption.map fun (c,q) => (l,c,q)

theorem edge_read (wide : Wide) (d : Slice Std.U8) (p : Std.Usize) : ∃ r, bald_macho_incr_exports.edge d p = ok r ∧
    r.map (fun (l,c,q) => (l.val.map raw,c.val,q.val)) = link (bytes d.val) p.val := by
  have named := name_read d.val p.val []
  simp only [List.reverse_nil,List.nil_append] at named
  unfold bald_macho_incr_exports.edge link
  rw [named]
  by_cases h : p.val ≤ d.val.length
  · obtain ⟨s,cut,part⟩ : ∃ s : Slice Std.U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) d {start := p} = ok (some s) ∧
        s.val = d.val.drop p.val := by
      refine ⟨d.drop p,?_,by simp⟩
      simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,h]
    rw [cut]
    simp only [bind_ok,core.option.Try.branch,core.slice.Slice.iter,uncurry]
    rw [core.slice.iter.IteratorSliceIter.position_eq _ () (fun b => decide (b = 0#u8)) (fun _ => rfl)]
    simp only [part]
    by_cases ends : (d.val.drop p.val).findIdx (fun b => decide (b = 0#u8)) < (d.val.drop p.val).length
    · rw [dite_eq_left ends,ite_eq_left ends]
      generalize i_ : (Usize.ofNatCore ((d.val.drop p.val).findIdx fun b => decide (b = 0#u8)) _) = i
      have is : (d.val.drop p.val).findIdx (fun b => decide (b = 0#u8)) = i.val := by rw [← i_]; simp
      clear i_
      simp only [is] at ends ⊢
      rw [List.length_drop] at ends
      have cap := d.property
      obtain ⟨m,add,wadd,mv⟩ := Straight.plusSize p i (by omega)
      obtain ⟨q,next,wnext,qv⟩ := Straight.plusSize m 1#usize (by change _ + 1 ≤ _; omega)
      have qv : q.val = p.val + i.val + 1 := by rw [qv,mv]; rfl
      obtain ⟨c,e,run,number⟩ := number_read d q
      obtain ⟨label,head,lv⟩ := Stub.head s i (by rw [part,List.length_drop]; omega)
      simp only [bind_ok,uncurry,core.option.Try.branch,add,wadd,next,wnext,run,lift]
      rw [← qv,Option.bind_some,number]
      cases c with
      | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
      | some c =>
        obtain ⟨n,small,nv⟩ := offset wide c
        refine ⟨some (label,n,e),?_,by simp [lv,part,nv]⟩
        simp only [core.option.Try.branch,bind_ok,small,core.result.Result.ok]
        change (do let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index {«end» := i} s; ok (some (s,n,e))) = _
        rw [head]; simp
    · rw [dite_eq_right ends,ite_eq_right ends]
      exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
  · rw [List.drop_eq_nil_of_le (by omega)]
    refine ⟨none,?_,by simp⟩
    simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,h,core.option.Try.branch,core.option.FromResidual.from_residual]

/-- The first of the edges whose label starts `rest`: its label's length and its child. -/
def pick (rest : List UInt8) (path : List UInt8) (kids : List (List UInt8 × Nat)) : Option (List UInt8 × Nat) :=
  kids.find? fun (q,_) => q ≠ path ∧ q <+: path ++ rest

theorem raw_inj : Function.Injective raw := fun _ _ e => (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg UInt8.toBitVec e)

theorem starts (x y : Slice Std.U8) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 x y = ok (decide (y.val.map raw <+: x.val.map raw)) := by
  rw [core.slice.Slice.starts_with_u8]
  congr 1
  rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_eq,
    List.prefix_map_iff_of_injective (fun _ _ e => UScalar.eq_of_val_eq e),List.prefix_map_iff_of_injective raw_inj]

theorem edges_read (wide : Wide) (d rest : Slice Std.U8) (path : List UInt8) : ∀ (n : Nat) (left : Std.U8) (p : Std.Usize)
    (found : Option (Std.Usize × Std.Usize)), left.val = n → ∃ r,
      bald_macho_incr_exports.matching_edge_loop d rest left p found = ok r ∧
      match (children (bytes d.val) path n p.val).toOption with
      | none => r = none
      | some kids => ∃ o, r = some o ∧ match found with
        | some f => o = some f
        | none => o.map (fun (l,c) => (path.length + l.val,c.val)) = (pick (rest.val.map raw) path kids).map fun (q,c) => (q.length,c)
  | 0, left, p, found, is => by
    obtain rfl : left = 0#u8 := UScalar.eq_of_val_eq is
    refine ⟨some found,?_,found,rfl,by cases found <;> rfl⟩
    unfold bald_macho_incr_exports.matching_edge_loop bald_macho_incr_exports.matching_edge_loop.body
    rw [loop.eq_def]
    simp
  | n+1, left, p, found, is => by
    obtain ⟨r,run,linked⟩ := edge_read wide d p
    have more : left > 0#u8 := by scalar_tac
    obtain ⟨less,sub,wsub,lv⟩ : ∃ less : Std.U8, left - 1#u8 = ok less ∧ Std.U8.wrapping_sub left 1#u8 = less ∧ less.val = n := by
      have := left.hBounds
      obtain ⟨z,go,zv⟩ := Straight.result (UScalar.sub_spec (x := left) (y := 1#u8) (by scalar_tac))
      have bits := UScalar.sub_equiv left 1#u8
      rw [go] at bits
      exact ⟨z,go,((UScalar.eq_equiv_bv_eq _ _).mpr bits.2.2).symm,by scalar_tac⟩
    have kids : (children (bytes d.val) path (n+1) p.val).toOption = (link (bytes d.val) p.val).bind fun (l,c,q) =>
        (children (bytes d.val) path n q).toOption.map ((path ++ l,c) :: ·) := by
      simp only [children,link]
      cases readName (bytes d.val) p.val with
      | error _ => rfl
      | ok a =>
        obtain ⟨l,q⟩ := a
        change (do let (c,q) ← readUleb (bytes d.val) q; _ : CoreLink.Result _).toOption = ((readUleb (bytes d.val) q).toOption.map _).bind _
        cases readUleb (bytes d.val) q with
        | error _ => rfl
        | ok a =>
          obtain ⟨c,q⟩ := a
          change (do return (path ++ l,c) :: (← children (bytes d.val) path n q) : CoreLink.Result _).toOption = Option.map _ (children (bytes d.val) path n q).toOption
          cases children (bytes d.val) path n q <;> rfl
    rw [kids,← linked]
    unfold bald_macho_incr_exports.matching_edge_loop
    rw [loop.eq_def]
    simp only
    cases r with
    | none =>
      refine ⟨none,?_,rfl⟩
      simp [bald_macho_incr_exports.matching_edge_loop.body,more,run,core.option.Try.branch,core.option.FromResidual.from_residual]
    | some e =>
      obtain ⟨label,c,q⟩ := e
      simp only [Option.map_some,Option.bind_some]
      let next : Option (Std.Usize × Std.Usize) := match found with
        | some f => some f
        | none => if label.val ≠ [] ∧ label.val.map raw <+: rest.val.map raw then some (label.len,c) else none
      have body : bald_macho_incr_exports.matching_edge_loop.body d rest left p found = ok (cont (less,q,next)) := by
        have empty : core.slice.Slice.is_empty label = ok (decide (label.val = [])) := by
          simp [core.slice.Slice.is_empty,List.length_eq_zero_iff]
        simp only [bald_macho_incr_exports.matching_edge_loop.body,more,ite_true,run,bind_ok,core.option.Try.branch,uncurry]
        cases found with
        | some f => simp [sub,wsub,next,lift]
        | none =>
          by_cases none_ : label.val = []
          · simp [empty,none_,sub,wsub,next,lift]
          · by_cases first : label.val.map raw <+: rest.val.map raw
            · simp [empty,none_,starts,first,sub,wsub,next,lift]
            · simp [empty,none_,starts,first,sub,wsub,next,lift]
      rw [body]
      simp only [bind_ok]
      obtain ⟨r,go,is⟩ := edges_read wide d rest path n less q next lv
      refine ⟨r,go,?_⟩
      cases h : (children (bytes d.val) path n q.val).toOption with
      | none => rw [h] at is; exact is
      | some kids =>
        rw [h] at is
        obtain ⟨o,rfl,is⟩ := is
        refine ⟨o,rfl,?_⟩
        cases found with
        | some f => exact is
        | none =>
          simp only [pick,List.find?_cons,List.prefix_append_right_inj,ne_eq,List.append_right_eq_self,List.map_eq_nil_iff] at is ⊢
          by_cases fits : label.val ≠ [] ∧ label.val.map raw <+: rest.val.map raw
          · have : next = some (label.len,c) := ite_eq_left fits
            rw [this] at is
            simp only at is
            subst is
            simp [fits.1,fits.2]
          · have : next = none := ite_eq_right fits
            rw [this] at is
            simp only at is
            rw [is]
            have : decide (¬label.val = [] ∧ label.val.map raw <+: rest.val.map raw) = false := decide_eq_false fits
            simp only [this]

#print axioms edges_read
end MachoExportFind
