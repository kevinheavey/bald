import ResourceMatch
import PeLinkCollected

/-! The data that Bald takes for a resource of an object file are those that the claim finds there. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resources_read
open ResourceRows (got step next_none next_some pushed passed)
open PeLink PeLink.Meaning.Collected
namespace ResourceTake
set_option linter.unusedSimpArgs false

private theorem added {a b c : Std.Usize} (h : Usize.checked_add a b = some c) : c.val = a.val+b.val := by
  have := Usize.checked_add_bv_spec a b
  rw [h] at this
  exact this.2.1

private theorem wide (a : Std.U32) : (UScalar.cast .Usize a).val = a.val := by simp

/-- What `tree::data` returns: the bytes from the symbol and the addend on. -/
theorem data_is {s d : Slice Std.U8} {value addend size : Std.U32} (run : tree.data s value addend size = ok (some d)) :
    value.val+addend.val+size.val ≤ s.val.length ∧ d.val = (s.val.drop (value.val+addend.val)).take size.val := by
  unfold tree.data at run
  simp only [lift,bind_ok] at run
  cases e1 : Usize.checked_add (UScalar.cast .Usize value) (UScalar.cast .Usize addend) with
  | none => rw [e1] at run; simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run
  | some a =>
  rw [e1] at run
  simp only [core.option.Try.branch,bind_ok] at run
  cases e2 : Usize.checked_add a (UScalar.cast .Usize size) with
  | none => rw [e2] at run; simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run
  | some b =>
  rw [e2] at run
  have ha := added e1
  have hb := added e2
  rw [wide,wide] at ha
  rw [wide] at hb
  simp only [bind_ok,core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at run
  split at run
  · rename_i fits
    simp only [ok.injEq,Option.some.injEq] at run
    subst run
    have := fits.2
    have : b.val ≤ s.val.length := by scalar_tac
    refine ⟨by omega,?_⟩
    rw [Slice.from_val,List.slice,← ha]
    congr 1
    omega
  · simp at run

/-- **The data are right.** `s` has the bytes of the section that the claim calls `(sec,k)`, `t` is the symbol of the relocation `q` of a data entry, and `m` is the
memory from which the claim reads the resources. `addend` is what the file has in the entry. -/
theorem data_right {l : Meaning.Link} {o : ObjectFile} {starts : Std.HashMap Nat Nat} {m : PeLink.Memory} (h : Memory l o starts m) (small : m.size < 2^32)
    {p : PeLink.Section × Nat} (tree_ : p ∈ (parts o).head?) (usual : Usual p.1) {q : Fixup} (hq : q ∈ p.1.fixups.toList) (acts : l.rule? q ≠ .ok none) (plain : q.addend = 0)
    {t : Symbol} {sec : PeLink.Section} {k : Nat} (ht : o.symbols[q.target]? = some t) (loc : t.location = .inside k) (mem : (sec,k) ∈ parts o) (usual' : Usual sec)
    {s d : Slice Std.U8} {value addend size : Std.U32} (run : tree.data s value addend size = ok (some d))
    (bytes : sec.data.data.toList.map (·.toNat) = s.val.map (·.val)) (at_ : t.value = value.val) (has : Relr.Elf.number (filled p.1) q.offset 4 = addend.val)
    (free : ∀ r ∈ sec.fixups.toList, ∀ i < size.val, ¬Under r (value.val+addend.val+i)) {address : Nat} (leads : m.number q.offset 4 = .ok address) :
    (List.range size.val).mapM (fun i => m.number (address+i) 1) = .ok (d.val.map (·.val)) := by
  obtain ⟨room,is⟩ := data_is run
  have len : sec.data.size = s.val.length := by
    have := congrArg List.length bytes
    simpa using this
  have := h.data small tree_ usual hq acts plain ht loc mem usual' (n := size.val) leads (by rw [at_,has]; have := usual'.size; omega) (by rw [at_,has]; exact free)
  rw [this]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map,List.getElem?_map,is]
  by_cases lt : i < size.val
  · have there : value.val+addend.val+i < s.val.length := by omega
    have in_ : value.val+addend.val+i < sec.data.size := by omega
    have e : (sec.data.data[value.val+addend.val+i]'in_).toNat = (s.val[value.val+addend.val+i]).val := by
      have := congrArg (·[value.val+addend.val+i]?) bytes
      simp only [List.getElem?_map,List.getElem?_eq_getElem there,Option.map_some,Array.getElem?_toList,Array.getElem?_eq_getElem (show value.val+addend.val+i < sec.data.data.size from in_)] at this
      exact Option.some.inj this
    rw [List.getElem?_range lt,List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_eq_getElem there]
    rw [Option.map_some,Option.map_some,at_,has,← e]
    exact congrArg some (filled_byte in_)
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]; rfl

/-- The bytes `d` are what the entry of `row` leads to. `symbol` found the symbol for the relocation at the entry, and `part` the bytes of the symbol's section. Sections
count from one in the file. -/
def Taken {S P : Type} (symbol : core.ops.function.FnMut S Std.Usize (core.result.Result (Std.I32 × Std.U32) Str)) (part : core.ops.function.Fn P Std.Usize (Option (Slice Std.U8)))
    (p : P) (row : tree.Row) (d : Slice Std.U8) : Prop :=
  ∃ (f f' : S) (number : Std.I32) (value : Std.U32) (k : Std.Usize) (s : Slice Std.U8), symbol.call_mut f row.leaf = ok (.Ok (number,value),f') ∧ (k.val : Int)+1 = number.val ∧
    part.call p k = ok (some s) ∧ tree.data s value row.addend row.size = ok (some d)

private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

private theorem datas_loop {S P : Type} {symbol : core.ops.function.FnMut S Std.Usize (core.result.Result (Std.I32 × Std.U32) Str)}
    {part : core.ops.function.Fn P Std.Usize (Option (Slice Std.U8))} {rows : Slice tree.Row} {p : P} (n : Nat) : ∀ (i hi : Std.Usize) (f : S) (v w : alloc.vec.Vec (Slice Std.U8)),
    hi.val-i.val = n → hi.val = rows.val.length → i.val ≤ hi.val → tree.datas_loop symbol part ⟨i,hi⟩ rows f p v = ok (.Ok w) →
      ∃ ds, w.val = v.val ++ ds ∧ List.Forall₂ (Taken symbol part p) (rows.val.drop i.val) ds := by
  induction n with
  | zero =>
    intro i hi f v w left top le h
    unfold tree.datas_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [tree.datas_loop.body,next_none i hi (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    simp at h
    subst h
    exact ⟨[],by simp,by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil⟩
  | succ n ih =>
    intro i hi f v w left top le h
    unfold tree.datas_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i hi (by omega)
    simp only [tree.datas_loop.body,next,bind_ok,uncurry_apply_pair] at run
    have lt : i.val < rows.val.length := by omega
    obtain ⟨row,hr,run⟩ := got run
    have row_ : rows.val[i.val]? = some row := by
      obtain ⟨x,hx,is⟩ := Straight.result (Slice.index_usize_spec rows i lt)
      rw [hr] at hx
      cases ok_inj hx
      rw [is]; exact List.getElem?_eq_getElem lt
    obtain ⟨⟨r1,f1⟩,h1,run⟩ := got run
    simp only [uncurry_apply_pair] at run
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      obtain ⟨r2,h2,run⟩ := got run
      cases ok_inj run
      rw [passed h2] at h; simp at h
    | Ok found =>
    obtain ⟨number,value⟩ := found
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry_apply_pair] at run
    by_cases none_ : number < 1#i32
    · rw [ite_eq_left none_] at run
      cases ok_inj run
      simp at h
    rw [ite_eq_right none_] at run
    have one : 1 ≤ number.val := by scalar_tac
    have wide : (IScalar.hcast .Usize number).val = number.val.toNat := by
      rw [IScalar.hcast_val_eq]
      have top : number.val < 2^31 := by have := number.hBounds; simpa using this.2
      have : (number.val : Int)%2^(UScalarTy.Usize.numBits) = number.val := by
        refine Int.emod_eq_of_lt (by omega) ?_
        show _ < (2:Int)^System.Platform.numBits
        rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
      rw [this]
    obtain ⟨k,sub,wsub,kv⟩ := Straight.minusSize (IScalar.hcast .Usize number) 1#usize (by rw [wide]; simp; omega)
    simp only [lift,bind_ok,sub,wsub] at run
    obtain ⟨o1,ho,run⟩ := got run
    cases o1 with
    | none =>
      simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      obtain ⟨r2,h2,run⟩ := got run
      cases ok_inj run
      rw [passed h2] at h; simp at h
    | some bs =>
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨o2,hd,run⟩ := got run
    cases o2 with
    | none =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      obtain ⟨r2,h2,run⟩ := got run
      cases ok_inj run
      rw [passed h2] at h; simp at h
    | some d =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨v',push,run⟩ := got run
    cases ok_inj run
    obtain ⟨ds,all,are⟩ := ih j hi f1 v' w (by omega) top (by omega) h
    refine ⟨d :: ds,by rw [all,pushed push]; simp,?_⟩
    rw [List.drop_eq_getElem_cons lt,show rows.val[i.val] = row from (List.getElem?_eq_some_iff.mp row_).2,← jv]
    exact .cons ⟨f,f1,number,value,k,bs,h1,by rw [kv,wide]; simp; omega,ho,hd⟩ are

/-- **Every resource gets the data of its own entry.** -/
theorem datas_taken {S P : Type} {symbol : core.ops.function.FnMut S Std.Usize (core.result.Result (Std.I32 × Std.U32) Str)}
    {part : core.ops.function.Fn P Std.Usize (Option (Slice Std.U8))} {rows : Slice tree.Row} {f : S} {p : P} {out : alloc.vec.Vec (Slice Std.U8)}
    (h : tree.datas symbol part rows f p = ok (.Ok out)) : List.Forall₂ (Taken symbol part p) rows.val out.val := by
  unfold tree.datas at h
  obtain ⟨ds,all,are⟩ := datas_loop _ 0#usize _ f _ out rfl (by simp) (by simp) h
  have : out.val = ds := by simpa [alloc.vec.Vec.with_capacity] using all
  rw [this]
  simpa using are

#print axioms data_right
#print axioms datas_taken
end ResourceTake
