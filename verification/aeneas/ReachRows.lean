import ElfReplaceReach
import Straight

/-! What one relocation keeps alive, and which of the loaded definitions of a name wins. -/
open Aeneas Aeneas.Std Result bald_elf_replace_reach
namespace ReachRows
set_option linter.unusedSimpArgs false

/-- The ELF meaning of a static x86-64 relocation (R_X86_64_64, PC32 or PLT32) for liveness. `none` refuses the row, and
`some none` is a row without a target. A local symbol stays in its own file, a global one goes to the selected definition,
and only an undefined weak name may be without one. -/
def target {N : Type} (kind : Nat) (symbol : Option bald_elf_replace_elf.Symbol) (local_ : Nat → Option N)
    (global : Option N) : Option (Option N) :=
  if kind ∈ [1,2,4] then symbol.bind fun s =>
    if s.info.val / 16 = 0 then if 0 < s.shndx.val ∧ s.shndx.val < 0xff00 then (local_ s.shndx.val).map some else none
    else match global with
      | some t => some (some t)
      | none => if s.info.val / 16 = 2 ∧ s.shndx.val = 0 then some none else none
  else none

theorem binding_ok (s : bald_elf_replace_elf.Symbol) :
    ∃ b, bald_elf_replace_elf.Symbol.binding s = ok b ∧ b.val = s.info.val / 16 := by
  refine ⟨_,Straight.shr s.info 4#i32 (by decide),?_⟩
  change (s.info.bv >>> 4).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl

theorem in_section_ok (s : bald_elf_replace_elf.Symbol) : bald_elf_replace_elf.Symbol.in_section s =
    ok (decide (0 < s.shndx.val ∧ s.shndx.val < 0xff00)) := by
  have zero : (core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF) = 0#u32 := by
    unfold bald_elf_types.SHN_UNDEF; rfl
  have low : (core.convert.num.FromU32U16.from bald_elf_types.SHN_LORESERVE) = 65280#u32 := by
    unfold bald_elf_types.SHN_LORESERVE; rfl
  by_cases h : s.shndx = 0#u32
  · simp [bald_elf_replace_elf.Symbol.in_section,lift,zero,h]
  · have : 0 < s.shndx.val := by
      rcases Nat.eq_zero_or_pos s.shndx.val with e | e
      · exact absurd (UScalar.eq_of_val_eq e) h
      · exact e
    simp [bald_elf_replace_elf.Symbol.in_section,lift,zero,low,h,this,UScalar.lt_equiv]
    omega

/-- `edge` asks for exactly the target of the row, and leaves the callback alone otherwise. -/
theorem edge_exact {N T1 T2 T3 : Type} (copy : core.marker.Copy N) (l : core.ops.function.FnOnce T1 Std.Usize (Option N))
    (g : core.ops.function.FnOnce T2 Std.Usize (Option N)) (a : core.ops.function.FnMut T3 N Unit)
    (row : bald_elf_replace_elf.Rela) (symbols : Slice bald_elf_replace_elf.Symbol) (t1 : T1) (t2 : T2) (ask : T3)
    (local_ : Nat → Option N) (global : Nat → Option N) (hl : ∀ s, symbols.val[row.sym.val]? = some s → s.info.val / 16 = 0 → 0 < s.shndx.val ∧ s.shndx.val < 0xff00 →
      ∀ i : Std.Usize, i.val = s.shndx.val → l.call_once t1 i = ok (local_ i.val))
    (hg : ∀ s, symbols.val[row.sym.val]? = some s → s.info.val / 16 ≠ 0 →
      ∀ i : Std.Usize, i.val = row.sym.val → g.call_once t2 i = ok (global i.val)) :
    input.edge copy l g a row symbols t1 t2 ask =
      match target row.kind.val symbols.val[row.sym.val]? local_ (global row.sym.val) with
      | none => ok (.Err .Unproven,ask)
      | some none => ok (.Ok (),ask)
      | some (some t) => (do let r ← a.call_mut ask t; ok (.Ok (),r.2)) := by
  obtain ⟨offset,sym,kind,addend⟩ := row
  have index : (UScalar.cast .Usize sym : Std.Usize).val = sym.val := by
    simp
  unfold input.edge
  by_cases k : kind.val ∈ [1,2,4]
  · have known : kind = 2#u32 ∨ kind = 4#u32 ∨ kind = 1#u32 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with k | k | k
      · exact .inr (.inr (UScalar.eq_of_val_eq k))
      · exact .inl (UScalar.eq_of_val_eq k)
      · exact .inr (.inl (UScalar.eq_of_val_eq k))
    simp only [target,k,ite_true]
    clear k
    have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_replace_elf.Symbol) symbols
        (UScalar.cast .Usize sym) = ok symbols.val[sym.val]? := by
      rw [← index]; rfl
    rcases known with rfl | rfl | rfl
    all_goals
    refine (Straight.pass (x := true) rfl _).trans ?_
    simp only [bind_ok,ite_true,lift,found]
    cases here : symbols.val[sym.val]? with
    | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | some s =>
      obtain ⟨b,run,value⟩ := binding_ok s
      have hl := fun z i => hl s here z i (UScalar.cast .Usize s.shndx) (by simp)
      have hg := fun z => hg s here z (UScalar.cast .Usize sym) (by simp)
      simp only [bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,run,Option.bind_some,in_section_ok,index]
      have zero : (b = bald_elf_types.STB_LOCAL) ↔ s.info.val / 16 = 0 := by
        rw [← value]; unfold bald_elf_types.STB_LOCAL; exact ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
      have weak : (b = bald_elf_types.STB_WEAK) ↔ s.info.val / 16 = 2 := by
        rw [← value]; unfold bald_elf_types.STB_WEAK; exact ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
      have undefined : (s.shndx = 0#u32) ↔ s.shndx.val = 0 := ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
      have cast : (UScalar.cast .Usize s.shndx : Std.Usize).val = s.shndx.val := by
        simp
      by_cases z : s.info.val / 16 = 0
      · simp only [zero.mpr z,z,ite_true]
        by_cases i : 0 < s.shndx.val ∧ s.shndx.val < 0xff00
        · simp only [i,and_self,decide_true,ite_true,hl z i,cast,bind_ok]
          cases local_ s.shndx.val with
          | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          | some t => simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Option.map_some]; congr 1
        · simp only [i,decide_false,Bool.false_eq_true,ite_false]
      · simp only [mt zero.mp z,z,ite_false,hg z,index,bind_ok]
        cases global sym.val with
        | some t => simp only []; congr 1
        | none =>
          by_cases w : s.info.val / 16 = 2 <;> by_cases u : s.shndx.val = 0 <;> simp [weak,w,undefined,u,bne_iff_ne]
  · simp only [target,k,ite_false]
    split
    · exact absurd (by decide) k
    · exact absurd (by decide) k
    · exact absurd (by decide) k
    · exact Straight.pass rfl _

/-- The definition that wins among the loaded ones, first loaded first: the only strong one, or else the first. Two
strong ones conflict. -/
def winner (ds : List archive.ordered.Definition) : Option (Option archive.ordered.Definition) :=
  match ds.filter (fun d => match d.binding with | .Strong => true | .Weak => false) with
  | [] => some ds.head?
  | [d] => some (some d)
  | _ => none

/-- Taking the definitions one at a time, as extraction does. -/
def taken : Option archive.ordered.Definition → List archive.ordered.Definition → Result (Option (Option archive.ordered.Definition))
  | now, [] => ok (some now)
  | none, d :: ds => taken (some d) ds
  | some now, d :: ds => do
    let both ← archive.ordered.Definition.with now d
    match both with
    | none => ok none
    | some next => taken (some next) ds

theorem winner_from (d : archive.ordered.Definition) (ds : List archive.ordered.Definition) :
    taken (some d) ds = ok (winner (d :: ds)) := by
  induction ds generalizing d with
  | nil => obtain ⟨o,b⟩ := d; cases b <;> rfl
  | cons e ds ih =>
    obtain ⟨o,b⟩ := d
    obtain ⟨o',b'⟩ := e
    cases b' with
    | Weak =>
      simp only [taken,archive.ordered.Definition.with,bind_ok,ih]
      cases b <;> simp [winner]
    | Strong =>
      cases b with
      | Weak =>
        simp only [taken,archive.ordered.Definition.with,bind_ok,ih]
        simp only [winner,List.filter_cons,ite_true,Bool.false_eq_true,ite_false]
        generalize List.filter _ ds = strong
        cases strong <;> rfl
      | Strong => simp [taken,archive.ordered.Definition.with,winner]

theorem winner_exact (ds : List archive.ordered.Definition) : taken none ds = ok (winner ds) := by
  cases ds with
  | nil => rfl
  | cons d ds => exact winner_from d ds

#print axioms edge_exact
#print axioms winner_exact

end ReachRows
