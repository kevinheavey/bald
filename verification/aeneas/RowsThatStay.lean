import ElfReplaceSymtabRows
import ParseRun
import PartialLoop
import ScanOn

/-! Which of the image's rows stay in `.symtab` when a patch lays objects out again. `keep` decides about each row by itself. -/
open Aeneas Aeneas.Std Result bald_elf_replace_symtab_rows
open PartialLoop (Gives)
namespace RowsThatStay
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] [Calls σ] {T S N : Type} (thread : core.ops.function.Fn T bald_elf_replace_elf.Symbol Bool)
  (place : core.ops.function.Fn S Std.U64 Std.U32) (number : core.ops.function.Fn N Std.U32 Std.U32)
abbrev Sym := bald_elf_replace_elf.Symbol
abbrev Text := Slice Std.U8

/-- The name of a row. One that can't be read is empty. -/
def Name (r : Rows (σ := σ) T S N) (s : Sym) (n : Text) : Prop := Rows.name thread place number r s = ok n

open Classical in
theorem same_text (q x : Text) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 q x = ok (decide (q = x)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  have : (q.val.map UScalar.val = x.val.map UScalar.val) ↔ q = x :=
    ⟨fun h => Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h),fun h => by rw [h]⟩
  by_cases h : q = x <;> simp [h,this]

open Classical in
theorem has_text (s : std.collections.hash.set.HashSet Text) (n : Text) :
    std.collections.hash.set.HashSet.contains (Shared0T.Insts.CoreBorrowBorrow Text) (Slice.Insts.CoreCmpEq core.cmp.EqU8) s n = ok (decide (n ∈ s.keys)) := by
  have := std.collections.hash.set.HashSet.contains.spec (Shared0T.Insts.CoreBorrowBorrow Text) (Slice.Insts.CoreCmpEq core.cmp.EqU8) s n id
    (fun _ _ => rfl) (fun x => same_text x n)
  simpa using this

open Classical in
/-- What a map has for a name. -/
noncomputable def look {K V : Type} (key : K → Text) (m : std.collections.hash.map.HashMap K V) (n : Text) : Option V :=
  (m.entries.find? fun e => n = key e.1).map (·.2)

/-- An object that the patch lays out again had a row of this name: a global, or a local or a jump if the row is a local. -/
def Recorded (r : Rows (σ := σ) T S N) (s : Sym) : Prop := ∃ n, Name thread place number r s n ∧
  (n ∈ r.globals.keys ∨ s.binding = ok 0#u8 ∧ (n ∈ r.locals.keys ∨ jump n = ok true))

/-- The patch lays the definition out elsewhere, or drops it, and other sections folded with it keep its address. -/
def Left (r : Rows (σ := σ) T S N) (s : Sym) : Prop := ∃ n, Name thread place number r s n ∧ look id r.shared n = some s.value ∧
  ∀ names ∈ r.defined.val, ∀ p, look alloc.vec.Vec.deref names n = some p → p.address ≠ s.value

/-- The patch lays out again what is at the row's address, or an empty section there. -/
def Touched (r : Rows (σ := σ) T S N) (s : Sym) : Prop :=
  bald_elf_replace_spans.Spans.contains r.old s.value = ok true ∨ ∃ n, Name thread place number r s n ∧ (n,s.value) ∈ r.empty.keys

/-- The patch names again what stays at the row's address. -/
def Again (r : Rows (σ := σ) T S N) (s : Sym) : Prop := ∃ n, Name thread place number r s n ∧ (n,s.value) ∈ r.again.keys

variable {thread place number}
theorem Name.one {r : Rows (σ := σ) T S N} {s : Sym} {n : Text} (named : Name thread place number r s n) (p : Text → Prop) :
    (∃ m, Name thread place number r s m ∧ p m) ↔ p n :=
  ⟨fun ⟨_,h,x⟩ => ParseRun.same (h.symm.trans named) ▸ x,fun x => ⟨n,named,x⟩⟩

open Classical in
theorem has_pair (s : std.collections.hash.set.HashSet (Text × Std.U64)) (q : Text × Std.U64) :
    std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket (Text × Std.U64))
      (Pair.Insts.CoreCmpEq (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) core.cmp.EqU64) s q = ok (decide (q ∈ s.keys)) := by
  have := std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket (Text × Std.U64))
    (Pair.Insts.CoreCmpEq (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) core.cmp.EqU64) s q id (fun _ _ => rfl) (fun x => by
      show (do let same ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x.1 q.1
               if same then core.cmp.PartialEqU64.eq x.2 q.2 else ok false) = _
      rw [same_text]
      obtain ⟨a,b⟩ := x
      obtain ⟨c,d⟩ := q
      by_cases h : a = c <;> simp [h,core.cmp.PartialEqU64,core.cmp.impls.PartialEqU64.eq])
  simpa using this

theorem recorded (r : Rows (σ := σ) T S N) (s : Sym) : Gives (Rows.recorded thread place number r s) fun b => b = true ↔ Recorded thread place number r s := by
  unfold Rows.recorded Recorded
  refine Gives.step fun n named => ?_
  rw [Name.one named]
  refine Gives.step fun b has => ?_
  obtain rfl := ParseRun.same ((has_text _ _).symm.trans has)
  split
  · rename_i h; exact Gives.ret (by simpa using .inl (by simpa using h))
  rename_i no
  have no : n ∉ r.globals.keys := by simpa using no
  refine Gives.step fun i binding => ?_
  simp only [binding,no,false_or,bald_elf_types.STB_LOCAL]
  split
  · rename_i h
    refine Gives.step fun b has => ?_
    obtain rfl := ParseRun.same ((has_text _ _).symm.trans has)
    split
    · rename_i h'; exact Gives.ret (by simp [h]; exact .inl (by simpa using h'))
    · rename_i no
      intro b jumps
      have no : n ∉ r.locals.keys := by simpa using no
      simp [h,no,jumps]
  · rename_i h; exact Gives.ret (by simp [h])

theorem again (r : Rows (σ := σ) T S N) (s : Sym) : Gives (Rows.impl.again thread place number r s) fun b => b = true ↔ Again thread place number r s := by
  unfold Rows.impl.again Again
  refine Gives.step fun b none_ => ?_
  obtain rfl := ParseRun.same none_
  split
  · rename_i h; exact Gives.ret (by simp [show r.again.keys = [] by simpa using h])
  · refine Gives.step fun n named b has => ?_
    rw [Name.one named]
    obtain rfl := ParseRun.same ((has_pair _ _).symm.trans has)
    simp

theorem touched (r : Rows (σ := σ) T S N) (s : Sym) : Gives (Rows.touched thread place number r s) fun b => b = true ↔ Touched thread place number r s := by
  unfold Rows.touched Touched
  refine Gives.step fun b old => ?_
  rw [old]
  cases b with
  | true => exact Gives.ret (by simp)
  | false =>
  refine Gives.step fun b none_ => ?_
  obtain rfl := ParseRun.same none_
  split
  · rename_i h; exact Gives.ret (by simp [show r.empty.keys = [] by simpa using h])
  · refine Gives.step fun n named b has => ?_
    rw [Name.one named]
    obtain rfl := ParseRun.same ((has_pair _ _).symm.trans has)
    simp

theorem left (r : Rows (σ := σ) T S N) (s : Sym) : Gives (Rows.left thread place number r s) fun b => b = true ↔ Left thread place number r s := by
  unfold Rows.left Left
  refine Gives.step fun n named => ?_
  rw [Name.one named]
  refine Gives.step fun o got => ?_
  obtain rfl : look id r.shared n = o := ParseRun.same (by
    rw [← got]; exact (std.collections.hash.map.HashMap.get.spec _ _ r.shared n id (fun _ _ => rfl) (same_text n)).symm)
  refine Gives.step fun b same => ?_
  obtain rfl : decide (look id r.shared n = some s.value) = b := ParseRun.same (by
    rw [← same]
    cases look id r.shared n <;> simp [core.option.PartialEqOption.eq,core.cmp.PartialEqU64,core.cmp.impls.PartialEqU64.eq])
  split
  · rename_i there
    refine Gives.step fun it start => Gives.step fun ⟨b,_⟩ any => Gives.ret ?_
    obtain rfl := ParseRun.same start
    obtain ⟨j,known⟩ := ScanOn.any (Rows.left.closure.Insts.CoreOpsFunctionFnMutTupleShared3HashMapVecU8PinnedFxBuildHasherGlobalBool thread place number) (n,s)
      (fun names => ((look alloc.vec.Vec.deref names n).map fun p => decide (p.address = s.value)).getD false) r.defined (fun names _ => by
        have := std.collections.hash.map.HashMap.get.spec (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8 alloc.alloc.Global)
          (Slice.Insts.CoreCmpEq core.cmp.EqU8) names n alloc.vec.Vec.deref (fun _ _ => rfl) (same_text n)
        refine (Straight.pass this _).trans ?_
        show (do let b ← core.option.Option.is_some_and _ (look alloc.vec.Vec.deref names n) s; ok (b,(n,s))) = _
        cases look alloc.vec.Vec.deref names n <;>
          simp [core.option.Option.is_some_and,Rows.left.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared6PinnedBool.call_once] <;> rfl)
    obtain ⟨rfl,_⟩ := Prod.mk.inj (ParseRun.same (any.symm.trans known))
    have there : look id r.shared n = some s.value := by simpa using there
    simp only [there,true_and]
    constructor
    · intro no names hn p is
      have := List.any_eq_false.mp (by simpa using no) names hn
      simpa [is] using this
    · intro no
      simp only [decide_not,Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not] 
      intro yes
      obtain ⟨names,hn,h⟩ := List.any_eq_true.mp (by simpa using yes)
      cases is : look alloc.vec.Vec.deref names n with
      | none => simp [is] at h
      | some p => exact no names hn p is (by simpa [is] using h)
  · rename_i no; exact Gives.ret (by simp at no; simp [no])

/-- The row of a definition goes. File and section names never do. -/
def Gone (r : Rows (σ := σ) T S N) (s : Sym) : Prop := s.info &&& 15#u8 ≠ 4#u8 ∧ s.info &&& 15#u8 ≠ 3#u8 ∧
  (Left thread place number r s ∨ (Touched thread place number r s ∨ Again thread place number r s) ∧ Recorded thread place number r s)

theorem gone (r : Rows (σ := σ) T S N) (s : Sym) (t : Bool) (is : t = true ↔ Touched thread place number r s) :
    Gives (Rows.gone thread place number r s t) fun b => b = true ↔ Gone (thread := thread) (place := place) (number := number) r s := by
  unfold Rows.gone Gone
  refine Gives.step fun i kind => Gives.step fun b file => ?_
  obtain rfl : s.info &&& 15#u8 = i := ParseRun.same kind
  have file : b = true ↔ s.info &&& 15#u8 = 4#u8 ∨ s.info &&& 15#u8 = 3#u8 := by
    generalize s.info &&& 15#u8 = i at file
    split at file <;> obtain rfl := ParseRun.same file
    · exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
    · exact ⟨fun _ => .inr rfl,fun _ => rfl⟩
    · rename_i a b; exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (Or.elim h a b).elim⟩
  cases b with
  | true => exact Gives.ret (by exact ⟨fun h => (Bool.false_ne_true h).elim,fun ⟨a,b,_⟩ => ((file.mp rfl).elim a b).elim⟩)
  | false =>
  have file : s.info &&& 15#u8 ≠ 4#u8 ∧ s.info &&& 15#u8 ≠ 3#u8 := by simpa using file
  simp only [file,ne_eq,not_false_eq_true,true_and]
  -- What is left to ask once the row is not left.
  have ask : Gives (if t = true then Rows.recorded thread place number r s else do
      let b ← Rows.impl.again thread place number r s
      if b = true then Rows.recorded thread place number r s else ok false) fun b => b = true ↔
        (Touched thread place number r s ∨ Again thread place number r s) ∧ Recorded thread place number r s := by
    cases t with
    | true => exact (recorded r s).imp fun b h => by simp [h,is.mp rfl]
    | false =>
      have no : ¬Touched thread place number r s := by simpa using is
      refine Gives.step fun b one => ?_
      have one := again r s b one
      cases b with
      | true => exact (recorded r s).imp fun b h => by simp [h,one.mp rfl]
      | false => exact Gives.ret (by simp [no,show ¬Again thread place number r s by simpa using one])
  refine Gives.step fun b none_ => ?_
  obtain rfl := ParseRun.same none_
  split
  · rename_i h
    have : ¬Left thread place number r s := by
      rintro ⟨n,_,h',_⟩
      simp [look,show r.shared.entries = [] by simpa using h] at h'
    simpa only [this,false_or] using ask
  · refine Gives.step fun b one => ?_
    have one := left r s b one
    cases b with
    | true => exact Gives.ret (by simp [one.mp rfl])
    | false =>
      simp only [show ¬Left thread place number r s by simpa using one,false_or]
      exact ask

omit [Calls σ] in
theorem placed (r : Rows (σ := σ) T S N) (s : Sym) (t : Bool) :
    Gives (Rows.placed thread place number r s t) fun k => k = { s with shndx := k.shndx } ∧
      (number.call r.number s.shndx = ok k.shndx ∨ place.call r.section_of s.value = ok k.shndx) ∧ (t = true → place.call r.section_of s.value = ok k.shndx) := by
  unfold Rows.placed
  cases t with
  | true => exact Gives.step fun i at_ => Gives.ret ⟨rfl,.inr at_,fun _ => at_⟩
  | false =>
  refine Gives.step fun i _ => Gives.step fun o _ => Gives.step fun b _ => ?_
  cases b with
  | true => exact Gives.step fun i at_ => Gives.ret ⟨rfl,.inr at_,fun h => by cases h⟩
  | false =>
    unfold Rows.renumbered
    exact Gives.step fun i new => Gives.ret ⟨rfl,.inl new,fun h => by cases h⟩

/-- The row names data that moves, and no linker defines names like it. A script or `--defsym` gave the name to another input's data. -/
def Stranded (r : Rows (σ := σ) T S N) (s : Sym) : Prop :=
  (∃ m ∈ r.moved.val, m.2.1.val ≤ s.value.val ∧ s.value.val < m.2.1.val + m.2.2.val) ∧ ∃ n, Name thread place number r s n ∧
    bald_elf_reserved_symbols.is_linker_defined n = ok false ∧ (r.riscv = true → bound_of_riscv n = ok false)

theorem stranded (r : Rows (σ := σ) T S N) (s : Sym) :
    Gives (Rows.stranded thread place number r s) fun b => b = true ↔ Stranded (thread := thread) (place := place) (number := number) r s := by
  unfold Rows.stranded Stranded
  refine Gives.step fun it start => Gives.step fun ⟨b,_⟩ any => ?_
  obtain rfl := ParseRun.same start
  obtain ⟨j,known⟩ := ScanOn.any (Rows.stranded.closure.Insts.CoreOpsFunctionFnMutTupleShared3TupleVecU8U64U64Bool thread place number) s
    (fun m => decide (m.2.1.val ≤ s.value.val ∧ s.value.val < m.2.1.val + m.2.2.val)) r.moved (fun ⟨n,a,room⟩ _ => by
      show (if a ≤ s.value then _ else _) = _
      by_cases h : a ≤ s.value
      · have le : a.val ≤ s.value.val := h
        obtain ⟨z,run,wrap,val⟩ := Straight.minus64 s.value a (by omega)
        rw [ite_eq_left h]
        have : (z < room) ↔ (a.val ≤ s.value.val ∧ s.value.val < a.val + room.val) := by
          show z.val < room.val ↔ _
          omega
        simp only [run,wrap,lift,bind_ok]
        simp only [decide_eq_decide.mpr this]
      · have : ¬ a.val ≤ s.value.val := h
        rw [ite_eq_right h]; simp [this])
  obtain ⟨rfl,_⟩ := Prod.mk.inj (ParseRun.same (any.symm.trans known))
  cases found : r.moved.val.any fun m => decide (m.2.1.val ≤ s.value.val ∧ s.value.val < m.2.1.val + m.2.2.val) with
  | false =>
    refine Gives.ret ?_
    have := List.any_eq_false.mp found
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨⟨m,hm,h⟩,_⟩
    exact this m hm (by simpa using h)
  | true =>
  obtain ⟨m,hm,h⟩ := List.any_eq_true.mp found
  have there : ∃ m ∈ r.moved.val, m.2.1.val ≤ s.value.val ∧ s.value.val < m.2.1.val + m.2.2.val := ⟨m,hm,by simpa using h⟩
  refine Gives.step fun n named => Gives.step fun b own => ?_
  rw [Name.one named]
  simp only [there,own,true_and]
  cases b with
  | true => exact Gives.ret (by simp)
  | false =>
  refine Gives.step fun b bound => Gives.ret ?_
  cases riscv : r.riscv with
  | true => rw [riscv] at bound; simp only [ite_true] at bound; cases b <;> simp [bound]
  | false => rw [riscv] at bound; obtain rfl := ParseRun.same bound; simp

/-- The row of an undefined name goes: the patch binds a weak one anew that nothing defined, or it takes the import out. -/
def Dropped (r : Rows (σ := σ) T S N) (s : Sym) (global : Bool) : Prop :=
  s.shndx = 0#u32 ∧ (global = true ∧ Rows.bound thread place number r s = ok true ∨ Rows.removed thread place number r s = ok true)

/-- The row stands for a definition that is not thread-local. -/
def Ordinary (s : Sym) : Prop := s.shndx ≠ 0#u32 ∧ s.shndx.val < 65280 ∧ s.info &&& 15#u8 ≠ 6#u8

/-- The row of a thread-local name goes. -/
def Local (r : Rows (σ := σ) T S N) (s : Sym) : Prop :=
  s.shndx ≠ 0#u32 ∧ s.shndx.val < 65280 ∧ s.info &&& 15#u8 = 6#u8 ∧ thread.call r.thread_local s = ok true

/-- **Which rows stay.** A row goes exactly for the reasons in `Gone`, `Local` and `Dropped`. One that stays is the old one but for its
section: that is where its address is now, if the patch laid out again what is there, or the same one, which can have a new number. No row that stays is `Stranded`: the patch is
refused then. -/
theorem keep_exact (r : Rows (σ := σ) T S N) (s : Sym) (global : Bool) :
    Gives (Rows.keep thread place number r s global) fun o => ∀ k, o = .Ok k →
      (k = none ↔ Ordinary s ∧ Gone (thread := thread) (place := place) (number := number) r s ∨ Local (thread := thread) r s ∨ Dropped (thread := thread) (place := place) (number := number) r s global) ∧
      ∀ n, k = some n → n = { s with shndx := n.shndx } ∧
        (number.call r.number s.shndx = ok n.shndx ∨ Ordinary s ∧ place.call r.section_of s.value = ok n.shndx) ∧
        (Ordinary s → (Touched thread place number r s → place.call r.section_of s.value = ok n.shndx) ∧ (global = true → ¬Stranded (thread := thread) (place := place) (number := number) r s)) := by
  have ran_section : Gives s.in_section fun b => b = true ↔ s.shndx ≠ 0#u32 ∧ s.shndx.val < 65280 := by
    unfold bald_elf_replace_elf.Symbol.in_section bald_elf_types.SHN_UNDEF bald_elf_types.SHN_LORESERVE
    refine Gives.step fun i zero => ?_
    obtain rfl : 0#u32 = i := ParseRun.same (by rw [← zero]; rfl)
    by_cases h : s.shndx = 0#u32
    · simp only [h,bne_self_eq_false,Bool.false_eq_true,ite_false]
      exact Gives.ret (by simp)
    · simp only [show (s.shndx != 0#u32) = true by simpa using h,ite_true]
      refine Gives.step fun j top => Gives.ret ?_
      obtain rfl : 65280#u32 = j := ParseRun.same (by rw [← top]; rfl)
      show decide (s.shndx.val < 65280) = true ↔ _
      simp [h]
  unfold Rows.keep
  refine Gives.step fun b one => ?_
  have one := ran_section b one
  cases b with
  | true =>
    have inside := one.mp rfl
    refine Gives.step fun i kind => ?_
    obtain rfl : s.info &&& 15#u8 = i := ParseRun.same kind
    simp only [bald_elf_types.STT_TLS]
    by_cases tls : s.info &&& 15#u8 = 6#u8
    · simp only [tls,bne_self_eq_false,Bool.false_eq_true,ite_false]
      have not_ordinary : ¬Ordinary s := fun h => h.2.2 tls
      refine Gives.step fun goes asked => ?_
      cases goes with
      | true =>
        refine Gives.ret ?_
        rintro k ⟨rfl⟩
        exact ⟨⟨fun _ => .inr (.inl ⟨inside.1,inside.2,tls,asked⟩),fun _ => rfl⟩,by simp⟩
      | false =>
        refine Gives.step fun m new => Gives.ret ?_
        unfold Rows.renumbered at new
        obtain ⟨i,number_,new⟩ := PartialLoop.bound new
        obtain rfl := ParseRun.same new
        rintro k ⟨rfl⟩
        refine ⟨⟨by simp,fun h => ?_⟩,fun n is => ?_⟩
        · rcases h with h | h | h
          · exact (not_ordinary h.1).elim
          · have := h.2.2.2; rw [asked] at this; exact (Bool.false_ne_true (ParseRun.same this)).elim
          · exact (inside.1 h.1).elim
        · obtain rfl := Option.some.inj is
          exact ⟨rfl,.inl number_,fun h => (not_ordinary h).elim⟩
    · simp only [show (s.info &&& 15#u8 != 6#u8) = true by simpa using tls,ite_true]
      have ordinary : Ordinary s := ⟨inside.1,inside.2,tls⟩
      have just : (Ordinary s ∧ Gone (thread := thread) (place := place) (number := number) r s ∨ Local (thread := thread) r s ∨ Dropped (thread := thread) (place := place) (number := number) r s global) ↔
          Gone (thread := thread) (place := place) (number := number) r s :=
        ⟨fun h => h.elim (·.2) (fun h => h.elim (fun h => (tls h.2.2.1).elim) fun h => (inside.1 h.1).elim),fun h => .inl ⟨ordinary,h⟩⟩
      simp only [just]
      unfold Rows.definition
      refine Gives.step fun t asked => Gives.step fun b goes => ?_
      have t_ := touched r s t asked
      have goes := gone r s t t_ b goes
      cases b with
      | true =>
        refine Gives.ret ?_
        rintro k ⟨rfl⟩
        exact ⟨⟨fun _ => goes.mp rfl,fun _ => rfl⟩,by simp⟩
      | false =>
      have stays : ¬Gone (thread := thread) (place := place) (number := number) r s := by simpa using goes
      have last (no : global = true → ¬Stranded (thread := thread) (place := place) (number := number) r s) : Gives (do
          let n ← Rows.placed thread place number r s t
          ok (core.result.Result.Ok (some n) : core.result.Result (Option Sym) String)) fun o => ∀ k, o = .Ok k → (k = none ↔ Gone (thread := thread) (place := place) (number := number) r s) ∧
            ∀ n, k = some n → n = { s with shndx := n.shndx } ∧
              (number.call r.number s.shndx = ok n.shndx ∨ Ordinary s ∧ place.call r.section_of s.value = ok n.shndx) ∧
              (Ordinary s → (Touched thread place number r s → place.call r.section_of s.value = ok n.shndx) ∧
                (global = true → ¬Stranded (thread := thread) (place := place) (number := number) r s)) := by
        refine Gives.step fun m done_ => Gives.ret ?_
        obtain ⟨same,where_,now⟩ := placed r s t m done_
        rintro k ⟨rfl⟩
        refine ⟨by simp [stays],fun n is => ?_⟩
        obtain rfl := Option.some.inj is
        exact ⟨same,where_.imp id fun h => ⟨ordinary,h⟩,fun _ => ⟨fun h => now (t_.mpr h),no⟩⟩
      cases global with
      | false => exact last (by simp)
      | true =>
      refine Gives.step fun b asks => ?_
      have asks := stranded r s b asks
      cases b with
      | true =>
        exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ =>
          Gives.ret (by rintro k ⟨⟩)
      | false => exact last fun _ => by simpa using asks
  | false =>
    have outside : ¬(s.shndx ≠ 0#u32 ∧ s.shndx.val < 65280) := by simpa using one
    have just : (Ordinary s ∧ Gone (thread := thread) (place := place) (number := number) r s ∨ Local (thread := thread) r s ∨ Dropped (thread := thread) (place := place) (number := number) r s global) ↔
        Dropped (thread := thread) (place := place) (number := number) r s global :=
      ⟨fun h => h.elim (fun h => (outside ⟨h.1.1,h.1.2.1⟩).elim) (fun h => h.elim (fun h => (outside ⟨h.1,h.2.1⟩).elim) id),fun h => .inr (.inr h)⟩
    simp only [just]
    refine Gives.step fun goes asked => ?_
    have goes_ : goes = true ↔ Dropped (thread := thread) (place := place) (number := number) r s global := by
      unfold Dropped
      by_cases h : s.shndx = 0#u32
      · simp only [h,ite_true,true_and] at asked ⊢
        cases global with
        | false => simp only [Bool.false_eq_true,ite_false] at asked; simp [asked]
        | true =>
          simp only [ite_true] at asked
          obtain ⟨b,first,asked⟩ := PartialLoop.bound asked
          cases b with
          | true => obtain rfl := ParseRun.same asked; simp [first]
          | false => simp only [Bool.false_eq_true,ite_false] at asked; simp [asked,first]
      · simp only [h,ite_false] at asked
        obtain rfl := ParseRun.same asked
        simp [h]
    cases goes with
    | true =>
      refine Gives.ret ?_
      rintro k ⟨rfl⟩
      exact ⟨⟨fun _ => goes_.mp rfl,fun _ => rfl⟩,by simp⟩
    | false =>
      refine Gives.step fun m new => Gives.ret ?_
      unfold Rows.renumbered at new
      obtain ⟨i,number_,new⟩ := PartialLoop.bound new
      obtain rfl := ParseRun.same new
      rintro k ⟨rfl⟩
      refine ⟨⟨by simp,fun h => by simpa using goes_.mpr h⟩,fun n is => ?_⟩
      obtain rfl := Option.some.inj is
      exact ⟨rfl,.inl number_,fun h => (outside ⟨h.1,h.2.1⟩).elim⟩

#print axioms keep_exact
end RowsThatStay
