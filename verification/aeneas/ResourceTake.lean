import ResourceMatch
import PeLinkCollected

/-! The data that Bald takes for a resource of an object file are those that the claim finds there. -/
open Aeneas Aeneas.Std Result bald_pe_resources_read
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

#print axioms data_right
end ResourceTake
