import ResolveTarget.Funs

/-! Link-time binding in the replacement linker. Keep the three name
lookups and the escape test abstract, as they are in the Rust method.
The public lemmas constrain only lookups on the path taken. -/
open Aeneas Aeneas.Std Result
open bald_elf_replace_resolve
namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Sym := bald_elf_replace_elf.Symbol
abbrev Target := bald_elf_replace_reloc.Target
abbrev Pinned := bald_elf_replace_copies.entry.Pinned
abbrev Bytes := Slice Std.U8
abbrev Locations := Slice (Option Std.U64)
abbrev Reply := core.result.Result Target TargetError

structure Query where
  C : Type
  G : Type
  I : Type
  F : Type
  changed : Names C Pinned
  globals : Names G Sym
  imports : slots.ImportNames I
  callback : core.ops.function.Fn F Unit Bool
  context : Bindings C G I
  escape : F
  key : Bytes
  bases : Locations

def Query.run (q : Query) (s : Sym) : Result Reply :=
  Bindings.impl.target q.changed q.globals q.imports q.callback q.context s q.key q.bases q.escape

abbrev tag (s : Sym) := s.info &&& 15#u8
abbrev bindOf (s : Sym) : Std.U8 := ⟨s.info.bv.ushiftRight 4⟩
abbrev vis (s : Sym) := s.other &&& 3#u8
def hidden (x : Std.U8) : Bool := match x with
  | 1#uscalar | 2#uscalar => true
  | _ => false

def defined (s : Sym) (address size : Std.U64) : Target :=
  ⟨address,size,false,none,none,none,false,false,tag s != 10#u8,hidden (vis s),false,none,none⟩

def zero : Target := ⟨0#u64,0#u64,false,none,none,none,true,false,false,false,false,none,none⟩

theorem binding (s : Sym) : bald_elf_replace_elf.Symbol.impl.binding s = ok (bindOf s) := by rfl

theorem header (s : Sym) :
    (bindOf s).val = s.info.val / 16 ∧ (tag s).val = s.info.val % 16 ∧
    (vis s).val = s.other.val % 4 := by
  refine ⟨?_,Nat.and_two_pow_sub_one_eq_mod s.info.val 4,
    Nat.and_two_pow_sub_one_eq_mod s.other.val 2⟩
  change s.info.val >>> 4 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem defaults :
    bald_elf_replace_reloc.Target.Insts.CoreDefaultDefault.default =
      ok ⟨0#u64,0#u64,false,none,none,none,false,false,false,false,false,none,none⟩ := by
  simp [bald_elf_replace_reloc.Target.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default,core.default.DefaultU64.default]
  decide +kernel

theorem define (q : Query) (s : Sym) (a z : Std.U64) :
    Bindings.target.closure.Insts.CoreOpsFunctionFnPairU64U64Target.call
      q.changed q.globals q.imports q.callback s (a,z) = ok (defined s a z) := by
  simp only [Bindings.target.closure.Insts.CoreOpsFunctionFnPairU64U64Target.call,
    bald_elf_replace_elf.Symbol.impl.kind,bald_elf_replace_elf.Symbol.impl.visibility,
    bald_elf_types.STT_GNU_IFUNC,defaults,bind_ok,defined,tag,vis,hidden]
  generalize s.other &&& 3#u8 = b
  split <;> simp_all

theorem abs_code :
    lift (core.convert.num.FromU32U16.from bald_elf_types.SHN_ABS) = ok 65521#u32 := by
  rw [bald_elf_types.SHN_ABS]
  rfl

theorem common_code :
    lift (core.convert.num.FromU32U16.from bald_elf_types.SHN_COMMON) = ok 65522#u32 := by
  rw [bald_elf_types.SHN_COMMON]
  rfl

theorem absolute {q : Query} {s : Sym} (h : s.shndx = 65521#u32) :
    q.run s = ok (.Ok {defined s s.value s.size with absolute := true}) := by
  rw [Query.run,Bindings.impl.target,abs_code,bind_ok,ite_eq_left h,define q,bind_ok]

theorem common {q : Query} {s : Sym} (h : s.shndx = 65522#u32) :
    q.run s = ok (.Err (.Unsupported (toStr "a changed object has common symbols"))) := by
  rw [Query.run,Bindings.impl.target,abs_code,bind_ok,ite_eq_right (by rw [h]; decide),
      common_code,bind_ok,ite_eq_left h]

theorem kind (s : Sym) : bald_elf_replace_elf.Symbol.impl.kind s = ok (tag s) := rfl

theorem ifunc {q : Query} {s : Sym} (a : s.shndx ≠ 65521#u32) (c : s.shndx ≠ 65522#u32)
    (h : tag s = 10#u8) :
    q.run s = ok (.Err (.Unsupported (toStr "a changed object uses an indirect function"))) := by
  rw [Query.run,Bindings.impl.target,abs_code,bind_ok,ite_eq_right a,
      common_code,bind_ok,ite_eq_right c,kind,
      bind_ok,bald_elf_types.STT_GNU_IFUNC,ite_eq_left h]

def Ordinary (s : Sym) : Prop :=
  s.shndx ≠ 65521#u32 ∧ s.shndx ≠ 65522#u32 ∧ tag s ≠ 10#u8

def External (s : Sym) : Prop :=
  Ordinary s ∧ bindOf s ≠ 0#u8 ∧ tag s ≠ 3#u8

/-- Eliminate the common symbol classification prefix of the generated method. -/
macro "enter_lookup " sym:ident preempt:ident : tactic =>
  `(tactic| (
  obtain ⟨⟨ab,co,fn⟩,loc,sect⟩ := $sym
  rw [Query.run,Bindings.impl.target,abs_code,bind_ok,ite_eq_right ab,common_code,bind_ok,
    ite_eq_right co,kind,bind_ok,bald_elf_types.STT_GNU_IFUNC,
    ite_eq_right fn,binding,bind_ok,bald_elf_types.STB_LOCAL,ite_eq_right loc,
    bald_elf_types.STT_SECTION,ite_eq_right sect,($preempt),bind_ok]))

theorem missing {q : Query} {s : Sym} (sym : External s)
    (preempt : q.imports.preemptible q.context.imports q.key = ok none)
    (own : q.changed.named q.context.changed q.key = ok none)
    (image : q.globals.named q.context.globals q.key = ok none)
    (absent : q.imports.get q.context.imports q.key = ok none)
    (strong : bindOf s ≠ 2#u8) : q.run s = ok (.Err .Missing) := by
  enter_lookup sym preempt
  simp only [own,bind_ok,image,absent,bald_elf_types.STB_WEAK,ite_eq_right strong]

def sectionTarget (q : Query) (s : Sym) : Result Reply := do
  match q.bases.val[s.shndx.val]? with
  | some (some base) =>
    let addr ← base + s.value
    ok (.Ok (defined s addr s.size))
  | _ => ok (.Err .Dropped)

/-- A section symbol takes the same route as a local, including either
way to encounter a dropped section. No global lookup is assumed. -/
theorem in_section {q : Query} {s : Sym} (ordinary : Ordinary s)
    (here : bindOf s = 0#u8 ∨ tag s = 3#u8) : q.run s = sectionTarget q s := by
  obtain ⟨ab,co,fn⟩ := ordinary
  have idx : (UScalar.cast .Usize s.shndx).val = s.shndx.val := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
    change s.shndx.val < 2^System.Platform.numBits
    have bound : s.shndx.val < 2^32 := s.shndx.bv.isLt
    rcases System.Platform.numBits_eq with eq|eq <;> rw [eq] <;> omega
  rw [Query.run,Bindings.impl.target,abs_code,bind_ok,ite_eq_right ab,common_code,bind_ok,
    ite_eq_right co,kind,bind_ok,bald_elf_types.STT_GNU_IFUNC,
    ite_eq_right fn,binding,bind_ok,bald_elf_types.STB_LOCAL]
  split
  case' isFalse h => rw [bald_elf_types.STT_SECTION,ite_eq_left (here.resolve_left h)]
  all_goals
    simp only [lift,bind_ok,core.slice.Slice.get,core.slice.index.Usize.get,
      Slice.getElem?_Usize_eq,idx,core.option.Option.copied,sectionTarget]
    match q.bases.val[s.shndx.val]? with
    | none | some none =>
      simp [core.option.OptionOption.flatten,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | some (some _) =>
      simp [core.option.OptionOption.flatten,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,define q]

theorem dropped {q : Query} {s : Sym} (ordinary : Ordinary s)
    (here : bindOf s = 0#u8 ∨ tag s = 3#u8) (missing : q.bases.val[s.shndx.val]?.join = none) :
    q.run s = ok (.Err .Dropped) := by
  rw [in_section ordinary here,sectionTarget]
  cases h : q.bases.val[s.shndx.val]? with
  | none => rfl
  | some addr =>
    have n : addr = none := by simpa [h] using missing
    rw [n]

theorem placed {q : Query} {s : Sym} {base addr : Std.U64} (ordinary : Ordinary s)
    (here : bindOf s = 0#u8 ∨ tag s = 3#u8) (found : q.bases.val[s.shndx.val]? = some (some base))
    (value : addr.val = base.val + s.value.val) : q.run s = ok (.Ok (defined s addr s.size)) := by
  have sum : base + s.value = ok addr := by
    have fits : base.val + s.value.val ≤ UScalar.max .U64 := by rw [← value]; scalar_tac
    have ok := UScalar.add_spec (x := base) (y := s.value) fits
    cases h : base + s.value <;> simp [h] at ok
    apply congrArg Result.ok
    exact UScalar.eq_of_val_eq (ok.trans value.symm)
  rw [in_section ordinary here,sectionTarget,found]
  simp [sum]

end LinkReference.Binding
