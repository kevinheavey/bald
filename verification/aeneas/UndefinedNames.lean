import ResolveBindUndefined
import LoopRounds
import Straight
import LinkReserved
import OwnNames

/-! What Bald binds a name to if no object defines it. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_bind_undefined
universe u v w
open bald_resolve_types (Global Definition)
open NameBytes (bytes literal)
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem bound {α : Type v} {β : Type w} {m : Result α} {f : α → Result β} {out : β} (h : Std.bind m f = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

/-- Follow each branch of a run. -/
local macro "walk" ran:ident : tactic => `(tactic|
  repeat' first
    | (split at $ran:ident)
    | (with_reducible have more := bound $ran:ident
       clear $ran:ident
       obtain ⟨x,step,$ran:ident⟩ := more
       try obtain ⟨_,_⟩ : _ × _ := x
       try simp only [uncurry] at $ran:ident))

private theorem same {α : Type v} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem indexed {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  by_cases inside : i.val < s.val.length
  · simp [Slice.index_usize,inside] at h
    rw [List.getElem?_eq_getElem inside,h]
  · simp [Slice.index_usize,inside] at h

/-- Nothing has defined the global with this number, and it is no second spelling. -/
def Open (globals : List (Global (σ := σ))) (i : Nat) : Bool := (globals[i]?).any fun g => g.rank.val == 0 && !g.version_alias

private theorem index_exact {c : bald_input_types.GlobalId} {i : Std.Usize} (h : bald_input_types.GlobalId.index c = ok i) :
    i.val = (show Std.U32 from c).val := by
  simp only [bald_input_types.GlobalId.index] at h
  rw [← same h]
  simp

private theorem open_exact {globals : Slice (Global (σ := σ))} {i : Std.Usize} {b : Bool} (h : bind.is_pending globals i = ok b) :
    b = Open globals.val i.val := by
  obtain ⟨g,at_,h⟩ := bound h
  rw [Open,indexed at_]
  have zero : g.rank = 0#u8 ↔ g.rank.val = 0 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  simp only [bald_resolve_types.RANK_UNDEF,zero] at h
  split at h <;> rename_i r <;> rw [← same h] <;> simp [r]

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  by_cases room : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true
  · rw [dite_eq_left room] at h
    rw [← same h]; simp
  · rw [dite_eq_right room] at h
    simp at h

private theorem loop_exact {globals : Slice (Global (σ := σ))} {candidates : Slice bald_input_types.GlobalId} (n : Nat) {a b : Std.Usize}
    (left : b.val - a.val = n) (stop : b.val = candidates.val.length) {v out : alloc.vec.Vec Std.Usize}
    (ran : bind.pending_loop ⟨a,b⟩ globals candidates v = ok out) :
    out.val.map (·.val) = v.val.map (·.val) ++ ((candidates.val.drop a.val).map fun c => (show Std.U32 from c).val).filter (Open globals.val) := by
  induction n generalizing a v with
  | zero =>
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [bind.pending_loop,LoopRounds.last (y := v) (by simp [bind.pending_loop.body,done_])] at ran
    rw [← same ran,List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    rw [bind.pending_loop,loop.eq_1] at ran
    simp only [bind.pending_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨c,at_,body⟩ := bound body
    obtain ⟨i,number,body⟩ := bound body
    obtain ⟨b1,open_,body⟩ := bound body
    have here := indexed at_
    have wide : i.val = (show Std.U32 from c).val := index_exact number
    have step : (candidates.val.drop a.val).map (fun c => (show Std.U32 from c).val) =
        i.val :: (candidates.val.drop j.val).map fun c => (show Std.U32 from c).val := by
      obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp here
      rw [List.drop_eq_getElem_cons inside,List.map_cons,eq,val,wide]
    rw [step,List.filter_cons,← open_exact open_]
    cases b1 with
    | false =>
      have body := same body
      subst body
      simpa using ih (by omega) ran
    | true =>
      obtain ⟨v1,push,body⟩ := bound body
      have body := same body
      subst body
      rw [ih (by omega) ran,pushed push]
      simp

/-- Bald binds exactly the candidates that nothing has defined, in order. -/
theorem pending_exact {globals : Slice (Global (σ := σ))} {candidates : Slice bald_input_types.GlobalId} {out : alloc.vec.Vec Std.Usize}
    (ran : bind.pending globals candidates = ok out) :
    out.val.map (·.val) = (candidates.val.map fun c => (show Std.U32 from c).val).filter (Open globals.val) := by
  simpa using loop_exact _ rfl (by simp) ran

#print axioms pending_exact

/-! ## Names that the linker defines -/

/-- The names that the reference never takes for ordinary ones of the program. -/
def Reserved (n : List Nat) : Prop := LinkReserved.ordinary n = false

instance (n) : Decidable (Reserved n) := by unfold Reserved; infer_instance

private theorem one_of_loop {names : Slice (Slice Std.U8)} {n : Slice Std.U8} (k : Nat) {i : Nat} {b : Bool}
    (left : names.val.length - i = k)
    (ran : bald_elf_reserved_symbols.one_of_loop ⟨names,i⟩ n = ok b) :
    b = true ↔ ∃ c ∈ names.val.drop i, bytes n = bytes c := by
  induction k generalizing i with
  | zero =>
    have past : names.val.drop i = [] := List.drop_eq_nil_of_le (by omega)
    have done_ := LoopRounds.noItem names i past
    rw [bald_elf_reserved_symbols.one_of_loop,LoopRounds.last (y := false) (by
      simp [bald_elf_reserved_symbols.one_of_loop.body,done_])] at ran
    simp [← same ran,past]
  | succ k ih =>
    have inside : i < names.val.length := by omega
    obtain ⟨next,_,_⟩ := LoopRounds.item names i _ _ (List.drop_eq_getElem_cons inside)
    by_cases eq : n.val.map UScalar.val = names.val[i].val.map UScalar.val
    · rw [bald_elf_reserved_symbols.one_of_loop,LoopRounds.last (y := true) (by
        simp [bald_elf_reserved_symbols.one_of_loop.body,next,core.slice.cmp.PartialEqSlice.eq_u8,eq])] at ran
      simp only [← same ran,true_iff]
      exact ⟨_,by rw [List.drop_eq_getElem_cons inside]; exact List.mem_cons_self,eq⟩
    · rw [bald_elf_reserved_symbols.one_of_loop,LoopRounds.more (y := ⟨names,i+1⟩) (by
        simp [bald_elf_reserved_symbols.one_of_loop.body,next,core.slice.cmp.PartialEqSlice.eq_u8,eq])] at ran
      rw [ih (by omega) ran]
      have differ : ¬ bytes n = bytes names.val[i] := eq
      rw [List.drop_eq_getElem_cons inside]
      simp only [List.mem_cons,exists_eq_or_imp,differ,false_or]

private theorem one_of_exact {names : Slice (Slice Std.U8)} {n : Slice Std.U8} {b : Bool}
    (ran : bald_elf_reserved_symbols.one_of n names = ok b) : b = true ↔ ∃ c ∈ names.val, bytes n = bytes c :=
  one_of_loop (i := 0) _ rfl (by
    simpa [bald_elf_reserved_symbols.one_of,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using ran)

/-- One of a few literals. -/
private theorem among {names : Slice (Slice Std.U8)} {n : Slice Std.U8} {p : List Nat → Prop}
    (ran : bald_elf_reserved_symbols.one_of n names = ok true) (all : ∀ c ∈ names.val, p (bytes c)) : p (bytes n) := by
  obtain ⟨c,m,eq⟩ := (one_of_exact ran).mp rfl
  rw [eq]; exact all c m

private theorem linker_name {n : Slice Std.U8} (ran : bald_elf_reserved_symbols.is_linker_defined n = ok true) :
    Reserved (bytes n) ∨ bytes n = LinkReserved.ascii ".TOC." := by
  obtain ⟨b,_,ran⟩ := bound ran
  cases b with
  | false => cases same ran
  | true =>
    simp only [ite_true,lift,bind_ok] at ran
    exact among (p := fun n => Reserved n ∨ n = LinkReserved.ascii ".TOC.") ran (by decide)

private theorem bound_name {n : Slice Std.U8} (ran : bald_elf_reserved_symbols.is_gnu_bound n = ok true) :
    Reserved (bytes n) ∧ bytes n ≠ LinkReserved.ascii "_SDA_BASE_" := by
  simp only [bald_elf_reserved_symbols.is_gnu_bound,lift,bind_ok] at ran
  exact among (p := fun n => Reserved n ∧ n ≠ LinkReserved.ascii "_SDA_BASE_") ran (by decide)


private theorem on_x86 {p : bald_elf_reserved_symbols.Policy} (arch : p.arch = some .X86_64) {n : Slice Std.U8}
    (ran : bald_elf_reserved_symbols.Policy.on_target p n = ok true) :
    bytes n ≠ LinkReserved.ascii ".TOC." ∧ bytes n ≠ LinkReserved.ascii "_SDA_BASE_" := by
  simp only [bald_elf_reserved_symbols.Policy.on_target,arch,lift,bind_ok,bald_elf_types.Arch.is_arm,
    bald_elf_types.Arch.is_ppc64,bald_elf_types.Arch.is_riscv,Bool.false_eq_true,ite_false] at ran
  obtain ⟨b1,_,ran⟩ := bound ran
  cases b1 with
  | true => simp at ran
  | false =>
    obtain ⟨b2,two,ran⟩ := bound ran
    cases b2 with
    | true => simp at ran
    | false =>
      obtain ⟨b3,three,ran⟩ := bound ran
      cases b3 with
      | true => simp at ran
      | false =>
        refine ⟨fun h => ?_,fun h => ?_⟩
        · exact absurd ((literal three).mpr (h.trans (by decide))) (by simp)
        · refine absurd ((one_of_exact two).mpr ⟨_,List.mem_cons_self,h.trans (by decide)⟩) (by simp)

/-- On x86-64, the names that Bald defines itself are reserved. -/
theorem image_name {p : bald_elf_reserved_symbols.Policy} (arch : p.arch = some .X86_64) {n : Slice Std.U8}
    (ran : bald_elf_reserved_symbols.Policy.defines p n = ok true) :
    Reserved (bytes n) ∧ bytes n ≠ LinkReserved.ascii "_SDA_BASE_" := by
  have listed (a : bald_elf_reserved_symbols.is_linker_defined n = ok true)
      (b : bald_elf_reserved_symbols.Policy.on_target p n = ok true) :
      Reserved (bytes n) ∧ bytes n ≠ LinkReserved.ascii "_SDA_BASE_" :=
    ⟨(linker_name a).resolve_right (on_x86 arch b).1,(on_x86 arch b).2⟩
  have placed (a : bald_elf_reserved_symbols.is_gnu_bound n = ok true) :
      Reserved (bytes n) ∧ bytes n ≠ LinkReserved.ascii "_SDA_BASE_" := bound_name a
  unfold bald_elf_reserved_symbols.Policy.defines at ran
  repeat' first
    | (simp at ran; done)
    | (split at ran)
    | (with_reducible have more := bound ran
       clear ran
       obtain ⟨x,step,ran⟩ := more; cases x <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ran)
  all_goals first | exact listed ‹_› ‹_› | exact placed ‹_›

private theorem stripped {n r : Slice Std.U8} {k : Std.Usize} {a : Array Std.U8 k}
    (ran : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 k) core.cmp.PartialEqU8 n a = ok (some r)) :
    ∃ t, bytes n = a.val.map (·.val) ++ t := by
  have e : (Array.to_slice a).val = a.val := by simp
  unfold core.slice.Slice.strip_prefix at ran
  obtain ⟨needle,is,ran⟩ := bound ran
  cases same is
  split at ran
  · obtain ⟨b,found,ran⟩ := bound ran
    cases b with
    | false => simp at ran
    | true =>
      rw [core.slice.cmp.PartialEqSlice.eq_u8] at found
      have found := beq_iff_eq.mp (same found)
      refine ⟨(n.val.drop a.val.length).map (·.val),?_⟩
      rw [bytes]
      conv_lhs => rw [← List.take_append_drop a.val.length n.val]
      rw [List.map_append]
      congr 1
      simpa [Slice.cutAt] using found
  · simp at ran

private theorem headed {n : Slice Std.U8} {l t : List Nat} (h : bytes n = l ++ t)
    (first : l ∈ ["__start_","__stop_",".startof.",".sizeof."].map LinkReserved.ascii) : Reserved (bytes n) := by
  have starts : l.isPrefixOf (bytes n) = true := by rw [h]; exact List.isPrefixOf_iff_prefix.mpr ⟨t,rfl⟩
  have special : LinkReserved.special (bytes n) = true := by
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at first
    rcases first with rfl | rfl | rfl | rfl <;> simp [LinkReserved.special,starts]
  simp [Reserved,LinkReserved.ordinary,special]

theorem marker {n r : Slice Std.U8} (ran : bald_resolve_types.start_stop_target n = ok (some r)) :
    Reserved (bytes n) := by
  obtain ⟨o,first,ran⟩ := bound ran
  cases o with
  | some x => obtain ⟨t,h⟩ := stripped first; exact headed h (by decide)
  | none =>
    obtain ⟨o,second,ran⟩ := bound ran
    cases o with
    | some x => obtain ⟨t,h⟩ := stripped second; exact headed h (by decide)
    | none => simp at ran

private theorem measured {n r : Slice Std.U8} (ran : bald_resolve_types.startof_sizeof_target n = ok (some r)) :
    Reserved (bytes n) := by
  obtain ⟨o,first,ran⟩ := bound ran
  cases o with
  | some x =>
    obtain ⟨t,h⟩ := stripped first
    exact headed h (by decide)
  | none =>
    obtain ⟨o,second,ran⟩ := bound ran
    cases o with
    | some x =>
      obtain ⟨t,h⟩ := stripped second
      exact headed h (by decide)
    | none => simp at ran

private theorem suffixed {n r : Slice Std.U8} (ran : bald_resolve_types.start_stop_suffix n = ok (some r)) :
    Reserved (bytes n) := by
  obtain ⟨o,first,ran⟩ := bound ran
  cases o with
  | some x => obtain ⟨t,h⟩ := stripped first; exact headed h (by decide)
  | none =>
    obtain ⟨o,second,ran⟩ := bound ran
    cases o with
    | some x => obtain ⟨t,h⟩ := stripped second; exact headed h (by decide)
    | none => simp [core.option.Option.filter] at ran

/-! ## One name -/

/-- An ordinary x86-64 link, whatever kind of file it makes. -/
structure Usual (rules : bind.Rules) : Prop where
  arch : rules.reserved.arch = some .X86_64
  relocatable : rules.relocatable = false
  /-- `--physical-image-base` makes `__phys_start_X`, which the reference does not know. -/
  physical : rules.phys_start_stop = false

/-- A static x86-64 link: no shared library is made, and none is given. -/
structure Static {S : Type} (inst : bind.Surroundings (σ := σ) S) (rules : bind.Rules) : Prop extends Usual rules where
  shared : rules.shared = false
  alone : ∀ s at_ g o s', inst.provided s at_ g = ok (o,s') → o = none

/-- What becomes of a name that nothing defines. -/
inductive Becomes (g : Global (σ := σ)) : Definition → Prop
  | stays : Becomes g g.def
  | made {n} : bald_resolve_types.Global.impl.name g = ok n → Reserved (bytes n) → Becomes g .LinkerDefined
  /-- TLS relaxation should remove every use of this name, `__tls_get_addr`. -/
  | deferred : Becomes g .DeferredUndef

/-- Bald forgets a strong reference only for `--unresolved-symbols` with weak names, and in LLD mode if the name lost a weak definition. -/
def Loose (rules : bind.Rules) : Prop := rules.symbols.ld_lld = true ∨ rules.symbols.weak_unresolved = true

/-- Only the reference and the visibility differ. -/
structure Kept (rules : bind.Rules) (g g' : Global (σ := σ)) : Prop where
  same : g'.name = g.name ∧ g'.rank = g.rank ∧ g'.version_alias = g.version_alias ∧ g'.lost_copy = g.lost_copy
  strong : g'.strong = g.strong ∨ g'.strong = 0#u32 ∧ Loose rules

private theorem Kept.refl (g : Global (σ := σ)) : Kept rules g g := ⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩

theorem Kept.trans {a b c : Global (σ := σ)} (h : Kept rules a b) (k : Kept rules b c) : Kept rules a c := by
  obtain ⟨⟨a1,a2,a3,a4⟩,a5⟩ := h
  obtain ⟨⟨b1,b2,b3,b4⟩,b5⟩ := k
  refine ⟨⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4⟩,?_⟩
  rcases b5 with h | h
  · rw [h]; exact a5
  · exact .inr h

variable {S : Type} {inst : bind.Surroundings (σ := σ) S} {rules : bind.Rules}

theorem image {S : Type u} {inst : bind.Surroundings (σ := σ) S} {s s' : S} {n : Slice Std.U8} (usual : Usual rules)
    (ran : bind.is_image_symbol inst rules s n = ok (true,s')) :
    Reserved (bytes n) ∧ bytes n ≠ LinkReserved.ascii "_SDA_BASE_" := by
  have policy {a b c} (h : bald_elf_reserved_symbols.Policy.defines_image rules.reserved n a b c = ok true) :
      Reserved (bytes n) ∧ bytes n ≠ LinkReserved.ascii "_SDA_BASE_" := by
    obtain ⟨d,yes,h⟩ := bound h
    cases d with
    | false => simp at h
    | true => exact image_name usual.arch yes
  have text {k} {a : Array Std.U8 k} (h : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n a = ok true)
      (is : a.val.map (·.val) = LinkReserved.ascii "__etext") :
      Reserved (bytes n) ∧ bytes n ≠ LinkReserved.ascii "_SDA_BASE_" := by
    rw [(literal h).mp rfl,is]; decide
  obtain ⟨own,_,ran⟩ := bound ran
  cases header : rules.header_start <;> cases lld : rules.reserved.lld <;>
    simp only [header,lld,usual.relocatable,lift,bind_ok,Bool.false_eq_true,ite_false,ite_true] at ran
  all_goals repeat' first
    | (simp at ran; done)
    | (split at ran)
    | (with_reducible have more := bound ran
       clear ran
       obtain ⟨x,step,ran⟩ := more
       try obtain ⟨x,_⟩ : _ × _ := x
       try simp only [uncurry] at ran
       cases x <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ran)
  all_goals first
    | exact policy ‹_›
    | exact text (by assumption) (by decide)

private theorem bounds {s s' : S} {g g' : Global (σ := σ)} {b : Bool}
    (ran : bind.bounds_section inst rules s g = ok (b,g',s')) :
    Kept rules g g' ∧ g'.def = g.def ∧ (b = true → ∃ n, bald_resolve_types.Global.impl.name g = ok n ∧ Reserved (bytes n)) := by
  obtain ⟨n,named,ran⟩ := bound ran
  obtain ⟨o,target,ran⟩ := bound ran
  cases o with
  | none => cases same ran; exact ⟨.refl g,rfl,by simp⟩
  | some r =>
    have name_ := marker target
    walk ran
    all_goals
      cases same ran
      exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,rfl,fun _ => ⟨n,named,name_⟩⟩

private theorem imported {s s' : S} {at_ : Std.Usize} {index} {g g' : Global (σ := σ)} {out out'} (static_ : Static inst rules)
    (ran : bind.import inst rules s at_ index g out = ok (g',out',s')) :
    Kept rules g g' ∧ (g'.def = g.def ∨ g'.def = .DeferredUndef) := by
  obtain ⟨o,_,ran⟩ := bound ran
  simp only [static_.shared,static_.relocatable,Bool.false_eq_true,ite_false] at ran
  have cleared {h : Global (σ := σ)} (e : bald_resolve_types.Global.set_strong_ref g none = ok h) (weak : rules.symbols.weak_unresolved = true) :
      Kept rules g h ∧ (h.def = g.def ∨ h.def = .DeferredUndef) := by
    cases same e; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inr ⟨rfl,.inr weak⟩⟩,.inl rfl⟩
  walk ran
  all_goals first
    | (have none_ := static_.alone _ _ _ _ _ (by assumption); cases none_; done)
    | (cases same ran; exact cleared (by assumption) (by assumption))
    | (cases same ran; exact ⟨.refl g,.inl rfl⟩)
    | (cases same ran; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,.inr rfl⟩)

private theorem taken {n v : Slice Std.U8} {x} (a : bald_resolve_types.start_stop_suffix n = ok x)
    (b : core.option.Try.branch x = ok (.Continue v)) : Reserved (bytes n) := by
  cases x with
  | none => simp at b
  | some r => exact suffixed a

private theorem broken {α : Type} {r : Option Never} {x : α} (h : core.option.FromResidual.from_residual α r = ok (some x)) :
    False := by
  cases r with
  | none => simp at h
  | some v => exact nomatch v

theorem spelled {S : Type u} {inst : bind.Surroundings (σ := σ) S} {s s' : S} {n : Slice Std.U8} {r}
    (ran : bind.bounds_spelled inst rules s n = ok (some r,s')) : Reserved (bytes n) := by
  unfold bind.bounds_spelled at ran
  walk ran
  all_goals first
    | exact taken (by assumption) (by assumption)
    | (cases same ran; exact (broken (by assumption)).elim)
    | simp at ran

theorem mapped {S : Type u} {inst : bind.Surroundings (σ := σ) S} {s s' : S} {n : Slice Std.U8} (usual : Usual rules) :
    bind.bounds_load_image inst rules s n ≠ ok (true,s') := by
  simp [bind.bounds_load_image,usual.physical]

theorem sized {S : Type u} {inst : bind.Surroundings (σ := σ) S} {s s' : S} {n : Slice Std.U8}
    (ran : bind.measures_section inst rules s n = ok (true,s')) : Reserved (bytes n) := by
  unfold bind.measures_section at ran
  walk ran
  all_goals first
    | exact measured (by assumption)
    | simp at ran

private theorem drawn {g g' : Global (σ := σ)} {n} (named : bald_resolve_types.Global.impl.name g = ok n)
    (other : bytes n ≠ LinkReserved.ascii "_SDA_BASE_") (ran : bind.define_image_symbol rules g = ok g') :
    Kept rules g g' ∧ g'.def = .LinkerDefined := by
  unfold bind.define_image_symbol at ran
  split at ran
  · obtain ⟨m,again,ran⟩ := bound ran
    cases same (named.symm.trans again)
    obtain ⟨b,sda,ran⟩ := bound ran
    cases b with
    | true => exact absurd (((literal sda).mp rfl).trans (by decide)) other
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      walk ran
      all_goals cases same ran; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,rfl⟩
  · walk ran
    all_goals cases same ran; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,rfl⟩

private theorem bounded {g g' : Global (σ := σ)} (ran : bind.define_bound rules g = ok g') :
    Kept rules g g' ∧ g'.def = .LinkerDefined := by
  unfold bind.define_bound at ran
  walk ran
  all_goals cases same ran; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,rfl⟩

private theorem name_same {g h : Global (σ := σ)} (k : Kept rules g h) :
    bald_resolve_types.Global.impl.name h = bald_resolve_types.Global.impl.name g := by
  simp only [bald_resolve_types.Global.impl.name,k.same.1]

/-- GNU ld's default script and no position-independent image, with an ELF header in memory. -/
structure Scripted (rules : bind.Rules) : Prop where
  arch : rules.reserved.arch = some .X86_64
  gnu : rules.reserved.lld = false
  standard : rules.reserved.standard = true
  header : rules.header_start = true
  pic : rules.pic = false

/-- Bald surely defines this name in such a link. -/
def Sure (rules : bind.Rules) (n : List Nat) : Prop := Scripted rules ∧ n ∈ gnuImage

private theorem sure_image (static_ : Static inst rules) {s : S} {n : Slice Std.U8} (sure : Sure rules (bytes n)) :
    bind.is_image_symbol inst rules s n = ok (true,s) := by
  obtain ⟨⟨arch,gnu,standard,header,pic⟩,mem⟩ := sure
  simp [bind.is_image_symbol,static_.shared,gnu,header,pic,image_own arch gnu standard mem]

/-- In a static x86-64 link, a name that nothing defines stays undefined, is left to TLS
relaxation, or is defined by Bald. Then the reference lets a linker define it too. The names of `Sure` are always defined. -/
theorem bind_exact (static_ : Static inst rules) {s s' : S} {at_ : Std.Usize} {index} {g g' : Global (σ := σ)} {out out'}
    (ran : bind.bind inst rules s at_ index g out = ok (g',out',s')) : Becomes g g'.def ∧ Kept rules g g' ∧
      ∀ n, bald_resolve_types.Global.impl.name g = ok n → Sure rules (bytes n) → g'.def = .LinkerDefined := by
  obtain ⟨t,start_,ran⟩ := bound ran
  obtain ⟨h,kept,def_,rfl⟩ : ∃ h : Global (σ := σ), Kept rules g h ∧ h.def = g.def ∧
      t = (h.name,h.strong,h.def,h.rank,h.undef_type,h.visibility,h.tls,h.lost_copy,h.version_alias,h.variant_cc,h.unique) := by
    walk start_
    all_goals first
      | exact ⟨g,.refl g,rfl,(same start_).symm⟩
      | exact ⟨{g with strong := 0#u32},⟨⟨rfl,rfl,rfl,rfl⟩,.inr ⟨rfl,.inl (by assumption)⟩⟩,rfl,by
          rename_i cleared; cases same cleared; exact (same start_).symm⟩
  simp only [uncurry] at ran
  change (bald_resolve_types.Global.impl.name h >>= _) = _ at ran
  obtain ⟨n,named,ran⟩ := bound ran
  have own := (name_same kept).symm.trans named
  have made {g'} (r : Reserved (bytes n)) (k : Kept rules h g') (d : g'.def = .LinkerDefined) :
      Becomes g g'.def ∧ Kept rules g g' ∧ ∀ n, bald_resolve_types.Global.impl.name g = ok n → Sure rules (bytes n) → g'.def = .LinkerDefined :=
    ⟨d ▸ .made own r,kept.trans k,fun _ _ _ => d⟩
  obtain ⟨⟨b,s1⟩,first_,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases b with
  | true =>
    obtain ⟨g1,step,ran⟩ := bound ran
    cases same ran
    obtain ⟨r,other⟩ := image static_.toUsual first_
    obtain ⟨k,d⟩ := drawn named other step
    exact made r k d
  | false =>
    have unsure : ¬ Sure rules (bytes n) := fun sure => by simp [sure_image static_ sure] at first_
    simp only [Bool.false_eq_true,ite_false] at ran
    obtain ⟨⟨b,g1,s2⟩,second,ran⟩ := bound ran
    simp only [uncurry] at ran
    obtain ⟨k1,d1,r1⟩ := bounds second
    cases b with
    | true =>
      obtain ⟨g2,step,ran⟩ := bound ran
      obtain ⟨v,_,ran⟩ := bound ran
      cases same ran
      obtain ⟨m,again,r⟩ := r1 rfl
      cases same (named.symm.trans again)
      obtain ⟨k,d⟩ := bounded step
      exact made r (k1.trans k) d
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      obtain ⟨m,again,ran⟩ := bound ran
      rw [name_same k1] at again
      cases same (named.symm.trans again)
      obtain ⟨⟨o,s3⟩,third,ran⟩ := bound ran
      simp only [uncurry] at ran
      cases o with
      | some r =>
        have res := spelled third
        obtain ⟨g2,step,ran⟩ := bound ran
        obtain ⟨k,d⟩ := bounded step
        walk ran
        all_goals cases same ran; exact made res (k1.trans k) d
      | none =>
        obtain ⟨⟨b,s4⟩,fourth,ran⟩ := bound ran
        simp only [uncurry] at ran
        cases b with
        | true => exact absurd fourth (mapped static_.toUsual)
        | false =>
          simp only [Bool.false_eq_true,ite_false] at ran
          obtain ⟨⟨b,s5⟩,fifth,ran⟩ := bound ran
          simp only [uncurry] at ran
          cases b with
          | true =>
            have res := sized fifth
            simp only [ite_true] at ran
            walk ran
            all_goals cases same ran; exact made res (k1.trans ⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩) rfl
          | false =>
            simp only [Bool.false_eq_true,ite_false] at ran
            obtain ⟨k2,d2⟩ := imported static_ ran
            refine ⟨?_,(kept.trans k1).trans k2,fun m again sure => absurd ((same (own.symm.trans again)) ▸ sure) unsure⟩
            rcases d2 with d | d
            · rw [d,d1,def_]; exact .stays
            · rw [d]; exact .deferred

#print axioms bind_exact

/-- Each name of the list has had one step. Bald gives distinct numbers, so none has two. -/
def Bound (rules : bind.Rules) (before after : List (Global (σ := σ))) (done : List Nat) : Prop :=
  after.length = before.length ∧ ∀ (i : Nat) g g', before[i]? = some g → after[i]? = some g' →
    if i ∈ done then Becomes g g'.def ∧ Kept rules g g' ∧ ∀ n, bald_resolve_types.Global.impl.name g = ok n → Sure rules (bytes n) → g'.def = .LinkerDefined
    else g' = g

private theorem at_exact (static_ : Static inst rules) {s s' : S} {at_ i : Std.Usize}
    {gs gs' : Slice (Global (σ := σ))} {out out'} (ran : bind.bind_at inst rules s at_ i gs out = ok (gs',out',s'))
    {start_ : List (Global (σ := σ))} {done : List Nat} (prior : Bound rules start_ gs.val done) (new : i.val ∉ done) :
    Bound rules start_ gs'.val (done ++ [i.val]) := by
  obtain ⟨id,_,ran⟩ := bound ran
  obtain ⟨⟨g,back⟩,read,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨⟨g1,out1,s1⟩,step,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases same ran
  by_cases inside : i.val < gs.val.length
  · obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec gs i inside)
    cases same (read.symm.trans run)
    refine ⟨by simpa using prior.1,?_⟩
    intro j g g' was now
    have now : (gs.val.set i.val g1)[j]? = some g' := by simpa using now
    by_cases here : i.val = j
    · subst here
      rw [List.getElem?_set_self inside] at now
      cases now
      have old := prior.2 _ _ _ was (List.getElem?_eq_getElem inside)
      rw [ite_eq_right new] at old
      rw [ite_eq_left (by simp),← old]
      exact bind_exact static_ step
    · rw [List.getElem?_set_ne here] at now
      have old := prior.2 _ _ _ was now
      have : j ∈ done ++ [i.val] ↔ j ∈ done := by simp [Ne.symm here]
      simpa only [this] using old
  · have wrong : Slice.index_mut_usize gs i = fail .arrayOutOfBounds := by
      simp [Slice.index_mut_usize,Slice.index_usize,inside]
    rw [wrong] at read
    simp at read

private theorem all_loop (static_ : Static inst rules) {undefined : Slice Std.Usize} (n : Nat) {a b : Std.Usize}
    (left : b.val - a.val = n) (stop : b.val = undefined.val.length) (once : (undefined.val.map (·.val)).Nodup)
    {start_ : List (Global (σ := σ))} {gs : Slice (Global (σ := σ))} {s : S} {v v1 v2 v3 v4 out}
    (prior : Bound rules start_ gs.val ((undefined.val.take a.val).map (·.val)))
    (ran : bind.bind_all_loop inst ⟨a,b⟩ rules s gs undefined v v1 v2 v3 v4 = ok out) :
    Bound rules start_ out.2.1.val (undefined.val.map (·.val)) := by
  induction n generalizing a gs s v v1 v2 v3 v4 with
  | zero =>
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [bind.bind_all_loop,LoopRounds.last (y := (s,gs,v,v1,v2,v3,v4)) (by simp [bind.bind_all_loop.body,done_])] at ran
    rw [← same ran]
    rwa [List.take_of_length_le (by omega)] at prior
  | succ n ih =>
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    rw [bind.bind_all_loop,loop.eq_1] at ran
    simp only [bind.bind_all_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨i,read,body⟩ := bound body
    obtain ⟨⟨gs1,out1,s1⟩,step,body⟩ := bound body
    simp only [uncurry] at body
    cases same body
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp (indexed read)
    have grown : (undefined.val.take j.val).map (·.val) = (undefined.val.take a.val).map (·.val) ++ [i.val] := by
      rw [val,List.take_add_one,List.getElem?_eq_getElem inside,eq]; simp
    refine ih (by omega) ?_ ran
    rw [grown]
    refine at_exact static_ step prior ?_
    intro m
    have whole := once.sublist ((List.take_sublist j.val undefined.val).map (·.val))
    rw [grown] at whole
    exact (List.nodup_append.mp whole).2.2 _ m _ List.mem_cons_self rfl

/-- Bald takes one step for each name on its list and changes no other. -/
theorem all_exact (static_ : Static inst rules) {undefined : Slice Std.Usize} (once : (undefined.val.map (·.val)).Nodup)
    {gs gs' : Slice (Global (σ := σ))} {s s' : S} {out out'}
    (ran : bind.bind_all inst rules s gs undefined out = ok (gs',out',s')) :
    Bound rules gs.val gs'.val (undefined.val.map (·.val)) := by
  obtain ⟨t,walk_,ran⟩ := bound ran
  have := all_loop static_ _ rfl (by simp) once (gs := gs) (start_ := gs.val) ⟨rfl,fun i g g' a b => by simp_all⟩ walk_
  obtain ⟨s1,gs1,v,v1,v2,v3,v4⟩ := t
  simp only [uncurry] at ran
  cases same ran
  exact this

#print axioms all_exact
end bald_resolve_bind_undefined
