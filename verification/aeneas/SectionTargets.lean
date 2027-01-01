import ElfReplaceReferences
import Straight

/-! What a section keeps. `of` tells what its relocations refer to: each other section of the object, and each symbol that is
not local. `group` tells the ring of a section group, where each section keeps the next one. Nothing is assumed about the
callbacks. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_references
namespace SectionTargets
set_option linter.unusedSimpArgs false

abbrev Symbol := bald_elf_replace_elf.Symbol
abbrev Rela := bald_elf_replace_elf.Rela

/-- The object defines the symbol in a section. -/
def Here (s : Symbol) : Prop := 0 < s.shndx.val ∧ s.shndx.val < 0xff00
def Local (s : Symbol) : Prop := s.info.val / 16 = 0
instance (s : Symbol) : Decidable (Here s) := by unfold Here; infer_instance
instance (s : Symbol) : Decidable (Local s) := by unfold Local; infer_instance

/-- What one relocation refers to. A symbol that the table does not have counts for nothing. -/
def targets (from_ : Std.Usize) (symbols : List Symbol) (row : Rela) : List Target :=
  match symbols[row.sym.val]? with
  | none => []
  | some s => (if Here s ∧ s.shndx.val ≠ from_.val then [.Section (UScalar.cast .Usize s.shndx)] else []) ++
      if Local s then [] else [.Name (UScalar.cast .Usize row.sym)]

/-- What a callback answers. -/
abbrev Answer := core.result.Result Unit bald_failure.Failure

/-- Tell a list, up to the first that has no answer. -/
def told {T : Type} (tell : core.ops.function.FnMut T Target Answer) : T → List Target → Result (Answer × T)
  | t,[] => ok (.Ok (),t)
  | t,x :: rest => do
    let r ← tell.call_mut t x
    match r.1 with
    | .Err e => ok (.Err e,r.2)
    | .Ok _ => told tell r.2 rest

private theorem next (i n : Std.Usize) (h : i.val < n.val) : ∃ j : Std.Usize, (i + 1#usize = ok j ∧ Std.Usize.wrapping_add i 1#usize = j) ∧
    j.val = i.val + 1 := by
  obtain ⟨j,run,is⟩ := Straight.result (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have is : j.val = i.val + 1 := is
  refine ⟨j,⟨run,UScalar.eq_of_val_eq ?_⟩,is⟩
  rw [is,Std.Usize.wrapping_add_val_eq,UScalar.size_def]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (UScalar.hBounds n))

private theorem here (s : Symbol) : bald_elf_replace_elf.Symbol.in_section s = ok (decide (Here s)) := by
  have zero : (core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF) = 0#u32 := by unfold bald_elf_types.SHN_UNDEF; rfl
  have low : (core.convert.num.FromU32U16.from bald_elf_types.SHN_LORESERVE) = 65280#u32 := by unfold bald_elf_types.SHN_LORESERVE; rfl
  by_cases h : s.shndx = 0#u32
  · simp [bald_elf_replace_elf.Symbol.in_section,lift,zero,h,Here]
  · have : 0 < s.shndx.val := by
      rcases Nat.eq_zero_or_pos s.shndx.val with z | z
      · exact absurd (UScalar.eq_of_val_eq z) h
      · exact z
    simp [bald_elf_replace_elf.Symbol.in_section,lift,zero,low,h,Here,this]
    omega

private theorem local_ (s : Symbol) : ∃ b, bald_elf_replace_elf.Symbol.binding s = ok b ∧ (b.val = bald_elf_types.STB_LOCAL.val ↔ Local s) := by
  refine ⟨_,Straight.shr s.info 4#i32 (by decide),?_⟩
  change (⟨s.info.bv >>> 4⟩ : Std.U8).val = _ ↔ _
  have val : (⟨s.info.bv >>> 4⟩ : Std.U8).val = s.info.val / 16 := by
    change (s.info.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  have zero : bald_elf_types.STB_LOCAL.val = 0 := by unfold bald_elf_types.STB_LOCAL; rfl
  rw [zero,Local,← val]

private theorem same {A B : Type} (x : Result A) {f g : A → Result B} (h : ∀ a, f a = g a) : (x >>= f) = (x >>= g) := by
  rw [funext h]

theorem of_exact {T : Type} (tell : core.ops.function.FnMut T Target Answer) (from_ : Std.Usize) (rows : Slice Rela)
    (symbols : Slice Symbol) (t : T) :
    bald_elf_replace_references.of tell from_ rows symbols t = told tell t (rows.val.flatMap (targets from_ symbols.val)) := by
  have unroll (t : T) (i : Std.Usize) : of_loop tell from_ rows symbols t i = (do
      let r ← of_loop.body tell from_ rows symbols t i
      match r with
      | cont x => of_loop tell from_ rows symbols x.1 x.2
      | done r => ok r) := by
    unfold of_loop
    rw [loop.eq_def]
    refine congrArg (of_loop.body tell from_ rows symbols t i >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  suffices ∀ (n : Nat) (i : Std.Usize) (t : T), rows.val.length - i.val = n →
      of_loop tell from_ rows symbols t i = told tell t ((rows.val.drop i.val).flatMap (targets from_ symbols.val)) by
    simpa using this _ 0#usize t rfl
  intro n
  induction n with
  | zero =>
    intro i t left
    have out : ¬i.val < rows.val.length := by omega
    rw [unroll,List.drop_eq_nil_of_le (by omega)]
    simp [of_loop.body,out,told]
  | succ n ih =>
    intro i t left
    have lt : i.val < rows.val.length := by omega
    obtain ⟨j,step,isj⟩ := next i (Slice.len rows) (by simpa using lt)
    rw [unroll,List.drop_eq_getElem_cons lt,List.flatMap_cons,← isj]
    have row : Slice.index_usize rows i = ok rows.val[i.val] := by simp [Slice.index_usize,lt]
    have cast : (UScalar.cast .Usize rows.val[i.val].sym : Std.Usize).val = rows.val[i.val].sym.val := by simp
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Symbol) symbols (UScalar.cast .Usize rows.val[i.val].sym) =
        ok symbols.val[rows.val[i.val].sym.val]? := by rw [← cast]; rfl
    have go := fun t => ih j t (by omega)
    cases known : symbols.val[rows.val[i.val].sym.val]? with
    | none => simp [of_loop.body,lt,row,lift,get,known,step,go,targets]
    | some s =>
      obtain ⟨b,run,is⟩ := local_ s
      by_cases h : Here s <;> by_cases other : s.shndx.val = from_.val <;> by_cases l : Local s <;>
        simp [of_loop.body,lt,row,lift,get,known,step,go,targets,here,run,is,h,other,l,told,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_assoc_eq]
      all_goals
        refine same _ fun ⟨answer,t⟩ => ?_
        cases answer <;> simp [go]
      refine same _ fun ⟨answer,t⟩ => ?_
      cases answer <;> simp [go]

/-- Each member with the next one, and the last with the first. -/
def ring (l : List Std.Usize) : List (Std.Usize × Std.Usize) := l.zip (l.rotate 1)

/-- Tell all of a list. -/
def tellAll {T : Type} (tell : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit) : T → List (Std.Usize × Std.Usize) → Result T
  | t,[] => ok t
  | t,x :: rest => do
    let r ← tell.call_mut t x
    tellAll tell r.2 rest

theorem group_exact {T : Type} (tell : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit) (members : Slice Std.Usize) (t : T) :
    group tell members t = tellAll tell t (ring members.val) := by
  have unroll (t : T) (i : Std.Usize) : group_loop tell members t i = (do
      let r ← group_loop.body tell members t i
      match r with
      | cont x => group_loop tell members x.1 x.2
      | done r => ok r) := by
    unfold group_loop
    rw [loop.eq_def]
    refine congrArg (group_loop.body tell members t i >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  have size : (ring members.val).length = members.val.length := by simp [ring]
  suffices ∀ (n : Nat) (i : Std.Usize) (t : T), members.val.length - i.val = n →
      group_loop tell members t i = tellAll tell t ((ring members.val).drop i.val) by
    simpa using this _ 0#usize t rfl
  intro n
  induction n with
  | zero =>
    intro i t left
    have out : ¬i.val < members.val.length := by omega
    rw [unroll,List.drop_eq_nil_of_le (by omega)]
    simp [group_loop.body,out,tellAll]
  | succ n ih =>
    intro i t left
    have lt : i.val < members.val.length := by omega
    obtain ⟨j,step,isj⟩ := next i (Slice.len members) (by simpa using lt)
    have here : Slice.index_usize members i = ok members.val[i.val] := by simp [Slice.index_usize,lt]
    have pair : (ring members.val)[i.val]'(by omega) = (members.val[i.val],members.val[(i.val + 1) % members.val.length]'(Nat.mod_lt _ (by omega))) := by
      simp [ring,List.getElem_rotate]
    rw [unroll,List.drop_eq_getElem_cons (by omega),pair,← isj]
    have go := fun t => ih j t (by omega)
    by_cases last : j = Slice.len members
    · have val : j.val = members.val.length := by rw [last]; simp
      have first : Slice.index_usize members 0#usize = ok (members.val[0]'(by omega)) := by simp [Slice.index_usize,show 0 < members.val.length by omega]
      simp [group_loop.body,lt,step,last,here,first,val,tellAll,lift]
      refine same _ fun ⟨_,t⟩ => ?_
      have := go t
      rw [last] at this
      simpa using this
    · have less : j.val < members.val.length := by
        have : j.val ≠ (Slice.len members).val := fun e => last (UScalar.eq_of_val_eq e)
        simp at this; omega
      have after : Slice.index_usize members j = ok members.val[j.val] := by simp [Slice.index_usize,less]
      simp [group_loop.body,lt,step,last,here,after,tellAll,lift]
      simp only [← isj,Nat.mod_eq_of_lt less]
      refine same _ fun ⟨_,t⟩ => ?_
      simpa using go t

/-- So the sections of a group keep each other: from any of them the ring comes to every other one. -/
theorem ring_reaches {l : List Std.Usize} {a b : Std.Usize} (ha : a ∈ l) (hb : b ∈ l) :
    Relation.ReflTransGen (fun x y => (x,y) ∈ ring l) a b := by
  have step (i : Nat) (h : i < l.length) : (l[i],l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∈ ring l := by
    have : (ring l)[i]'(by simp [ring,h]) = (l[i],l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
      simp only [ring,List.getElem_zip,List.getElem_rotate]
    exact this ▸ List.getElem_mem _
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hb
  have walk (n : Nat) : Relation.ReflTransGen (fun x y => (x,y) ∈ ring l) l[i] (l[(i + n) % l.length]'(Nat.mod_lt _ (by omega))) := by
    induction n with
    | zero => simp only [Nat.add_zero,Nat.mod_eq_of_lt hi]; exact .refl
    | succ n ih =>
      refine ih.tail ?_
      have := step ((i + n) % l.length) (Nat.mod_lt _ (by omega))
      simpa only [Nat.mod_add_mod,Nat.add_assoc] using this
  have := walk (l.length - i + k)
  have same : (i + (l.length - i + k)) % l.length = k := by
    rw [show i + (l.length - i + k) = k + l.length by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hk]
  simpa only [same] using this

#print axioms of_exact
#print axioms group_exact
#print axioms ring_reaches
end SectionTargets
