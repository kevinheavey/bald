import StaticIfunc
import StaticIfuncCases

/-! `StaticIfunc.counted` for a file with four sites, of which two need a row. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_got
open StaticIfuncCases StaticIfunc
namespace StaticIfuncExample

/-- What a site of the file says, by the number of its relocation. -/
theorem told {k : Std.U32} {r : bald_elf_abi.Rela} (at_ : rows[(UScalar.cast .Usize k).val]? = some r) {a : Option (Target Unit)}
    (h : Answers (σ := Unit) () (Slice.from [] (by simp)) () 0 () ⟨1#u32,k⟩ a) : a = if r.r_info.val % 2^32 = 1 ∧ r.r_addend = 0#i64 then some (.Global (7#u32 : Std.U32)) else none := by
  obtain ⟨t,r',look,read,rest⟩ := h
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective look)
  have read : (match rows[(UScalar.cast .Usize k).val]? with | some r => ok r | none => fail .panic) = ok r' := read
  rw [at_] at read
  obtain rfl := Result.ok_injective read
  split at rest
  · rename_i yes
    obtain ⟨_,_,_,answer⟩ := rest
    rw [ite_eq_left yes]
    exact (Result.ok_injective answer).symm
  · rename_i no
    rw [ite_eq_right no]; exact rest

theorem two {n : Std.U64} (run : static_ifunc.static_ifunc_words files () (Slice.from [] (by simp)) () sites = ok (.Ok n)) : n.val = 2 := by
  obtain ⟨answers,long,is,each⟩ := counted (by simp [sites]) run
  obtain ⟨here,own,at_,own_,all⟩ := each 0 () (by simp [files])
  have only_ : answers = [own] := by
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (long.trans (by simp [files]))
    exact congrArg (fun y => [y]) (Option.some.inj own_)
  have listed : here.val = [⟨1#u32,0#u32⟩,⟨1#u32,1#u32⟩,⟨1#u32,2#u32⟩,⟨1#u32,3#u32⟩] := by
    simp only [sites,Slice.from_val,List.getElem?_cons_zero,Option.some.injEq] at at_
    rw [← at_,alloc.vec.Vec.from_val]
  rw [listed] at all
  match own, all with
  | [a,b,c,d], .cons ha (.cons hb (.cons hc (.cons hd .nil))) =>
    have ha := told (r := ⟨0#u64,0x100000001#u64,0#i64⟩) (by simp [rows]) ha
    have hb := told (r := ⟨8#u64,0x100000001#u64,0#i64⟩) (by simp [rows]) hb
    have hc := told (r := ⟨16#u64,0x100000001#u64,8#i64⟩) (by simp [rows]) hc
    have hd := told (r := ⟨24#u64,0x10000000a#u64,0#i64⟩) (by simp [rows]) hd
    rw [is,only_,ha,hb,hc,hd]
    simp [count]

#print axioms two
end StaticIfuncExample
