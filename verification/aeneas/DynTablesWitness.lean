import DynTables
import LayoutWitness
/-! A small link for which the theorems about the loader's tables say something: the functions return, one after the other as Bald calls them. It is a program with the
loader's path, one symbol of a library with a version, one relocation and packed relative relocations. -/
open Aeneas Aeneas.Std Result bald_layout_dyn bald_layout_dyn.bald_layout_dyn_sections AllPaths PayloadSections GotSizes LayoutWitness LayoutWitness.Example
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open LayoutSeats (Told Makes text)
set_option linter.unusedSimpArgs false
-- Sums, products and shifts are checked or wrap, depending on the overflow checks.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DynTablesWitness
section
variable {σ : Type} [Foreign σ]

/-- Names of different lengths differ, and so do these of the same length. -/
macro "other_" : tactic => `(tactic| (try simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
                                      repeat' apply And.intro
                                      all_goals (intro e; have := congrArg Slice.val e; simp at this)))
/-- A step of which only the end matters here. -/
macro "any_" : tactic => `(tactic| refine Gives.step (P := fun _ => True) (.value trivial) fun _ _ => ?_)

theorem sum_ (a b : Std.U64) {n m : Nat} (x : a.val ≤ n) (y : b.val ≤ m) (small : n+m < 2^64) : Gives (a+b) (fun c => c.val ≤ n+m) ∧ Gives (lift (core.num.U64.wrapping_add a b)) fun c => c.val ≤ n+m :=
  ⟨(add_ a b (by omega)).imp fun _ e => by omega,(addw_ a b (by omega)).imp fun _ e => by omega⟩

/-- The names of the sections, in the words of the code. -/
abbrev interp := (Array.make 7#usize [46#u8,105#u8,110#u8,116#u8,101#u8,114#u8,112#u8]).to_slice
abbrev dynsym := (Array.make 7#usize [46#u8,100#u8,121#u8,110#u8,115#u8,121#u8,109#u8]).to_slice
abbrev dynstr := (Array.make 7#usize [46#u8,100#u8,121#u8,110#u8,115#u8,116#u8,114#u8]).to_slice
abbrev hashes := (Array.make 9#usize [46#u8,103#u8,110#u8,117#u8,46#u8,104#u8,97#u8,115#u8,104#u8]).to_slice
abbrev versym := (Array.make 12#usize [46#u8,103#u8,110#u8,117#u8,46#u8,118#u8,101#u8,114#u8,115#u8,105#u8,111#u8,110#u8]).to_slice
abbrev verneed := (Array.make 14#usize [46#u8,103#u8,110#u8,117#u8,46#u8,118#u8,101#u8,114#u8,115#u8,105#u8,111#u8,110#u8,95#u8,114#u8]).to_slice
abbrev rela := (Array.make 9#usize [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,100#u8,121#u8,110#u8]).to_slice
abbrev relr := (Array.make 9#usize [46#u8,114#u8,101#u8,108#u8,114#u8,46#u8,100#u8,121#u8,110#u8]).to_slice
abbrev tags := (Array.make 8#usize [46#u8,100#u8,121#u8,110#u8,97#u8,109#u8,105#u8,99#u8]).to_slice

/-- The path of the loader. -/
def path : Str := toStr "/lib64/ld-linux-x86-64.so.2"

theorem interpreter_returns {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) (few : ns.length < 200) (no : interp ∉ ns) :
    Gives (bald_layout_dyn_init.configure_interpreter out true path) fun o => o.1.isSome ∧ Only o.2 (interp :: ns) := by
  unfold bald_layout_dyn_init.configure_interpreter
  simp only [allocated,bytes_,bind_ok,uncurry,ite_true]
  refine .step (P := fun b => b = false) (.value (by decide +kernel)) ?_
  rintro _ rfl
  simp only [Bool.false_eq_true,ite_false]
  refine .step (plain_ (h.fresh few no) _ _ (flat _ (by simp) (by simp))) fun ⟨k,mid⟩ x => ?_
  refine .step (P := fun i => i.val ≤ 100) (.value (by decide +kernel)) fun i i_ => ?_
  refine .step (P := fun v => v.val ≤ 100) (.value (by rw [UScalar.cast_val_eq]; exact (Nat.mod_le _ _).trans i_)) fun v v_ => ?_
  have k_ : k.val < mid.secs.val.length := by rw [x.at_,x.more]; omega
  first
  | (refine .step (P := fun _ => True) (sum_ v 1#u64 v_ (Nat.le_refl 1) (by decide)).1.anything fun _ _ => ?_
     refine .step (changed_ _ k k_) fun ⟨s,b⟩ l => ?_)
  | (refine .step (changed_ _ k k_) fun ⟨s,b⟩ l => ?_
     refine .step (P := fun _ => True) (sum_ v 1#u64 v_ (Nat.le_refl 1) (by decide)).2.anything fun _ _ => ?_)
  dsimp only at l ⊢
  refine .step (changed_ _ k (by rw [l]; exact k_)) fun ⟨s2,b2⟩ l2 => ?_
  exact .step (aligned_ _ _) fun _ _ => .value ⟨rfl,h.more x ((l2 _).trans (l _))⟩

/-- The size of a hash table without symbols: 28 bytes. -/
theorem shape_returns (bits : Std.U32) : ∃ g size, bald_elf_hash.GnuHashShape.new 0#u32 bits = ok g ∧ bald_elf_hash.GnuHashShape.table_size g 0#u32 8#u64 = ok size := by
  have four : ∃ q, (0#u32 / 4#u32 : Result Std.U32) = ok q ∧ q.val = 0 := by
    obtain ⟨q,run,is⟩ := Straight.result (Std.U32.div_spec (0#u32) (y := 4#u32) (by decide))
    exact ⟨q,run,by simpa using is⟩
  obtain ⟨q,run,zero⟩ := four
  obtain rfl : q = 0#u32 := UScalar.eq_of_val_eq zero
  refine ⟨⟨1#u32,1#u32⟩,28#u64,?_,?_⟩
  · unfold bald_elf_hash.GnuHashShape.new
    simp only [ite_true,bind_ok,run]
    simp [core.cmp.impls.OrdU32.max,lift]
  · unfold bald_elf_hash.GnuHashShape.table_size
    have one : (core.convert.num.FromU64U32.from 1#u32) = 1#u64 := by simp [core.convert.num.FromU64U32.from]; rfl
    have zero : (core.convert.num.FromU64U32.from 0#u32) = 0#u64 := by simp [core.convert.num.FromU64U32.from]; rfl
    simp only [one,zero,lift,bind_ok]
    first
    | rfl
    | (simp only [show (8#u64 * 1#u64 : Result Std.U64) = ok 8#u64 from rfl,show (16#u64 + 8#u64 : Result Std.U64) = ok 24#u64 from rfl,show (4#u64 * 1#u64 : Result Std.U64) = ok 4#u64 from rfl,
         show (24#u64 + 4#u64 : Result Std.U64) = ok 28#u64 from rfl,show (4#u64 * 0#u64 : Result Std.U64) = ok 0#u64 from rfl,show (28#u64 + 0#u64 : Result Std.U64) = ok 28#u64 from rfl,bind_ok])

theorem symbols_return {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) (few : ns.length < 190) (no : dynsym ∉ ns ∧ dynstr ∉ ns ∧ hashes ∉ ns)
    (metadata : bald_layout_types.DynamicMetadata) (none_ : metadata.gnu_hash_nexports = 0#u32) (nsym : Std.U64) (_small : nsym.val < 1000)
    (opts : bald_layout_dyn_options.DynamicOutputOptions) (x86 : opts.arch = .X86_64) (gnu : opts.policy.hash_style = .Gnu) :
    Gives (configure_symbol_tables metadata out nsym opts) fun o => Only o.2 (hashes :: dynstr :: dynsym :: ns) := by
  obtain ⟨word_,sym_,hash_,_,_⟩ := DynTables.facts
  unfold configure_symbol_tables
  simp only [x86,gnu,word_,sym_,hash_,allocated,bytes_,bind_ok,uncurry]
  refine .step (plain_ (h.fresh (by omega) no.1) _ _ (flat _ (by simp) (by simp))) fun ⟨k,o1⟩ x => ?_
  refine .step (changed_ _ k (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
  refine .step (P := fun _ => True) (by times_) fun v _ => .step (aligned_ _ _) fun s1 _ => ?_
  have h1 := h.more x (l s1)
  refine .step (plain_ (h1.fresh (by simp; omega) (by simp only [List.mem_cons,not_or]; exact ⟨by other_,no.2.1⟩)) _ _ (flat _ (by simp) (by simp))) fun ⟨k2,o2⟩ x2 => ?_
  have k2_ : k2.val < o2.secs.val.length := by rw [x2.at_,x2.more]; omega
  refine .step (P := fun _ => True) (.value trivial) fun _ _ => .step (changed_ _ k2 k2_) fun ⟨s2,b2⟩ l2 => ?_
  any_
  dsimp only at l2 ⊢
  refine .step (changed_ _ k2 (by rw [l2]; exact k2_)) fun ⟨s3,b3⟩ l3 => .step (aligned_ _ _) fun s4 _ => ?_
  have h2 := h1.more x2 ((l3 s4).trans (l2 _))
  refine .step (P := fun b => b = false) ⟨false,by simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_args_elf.HashStyle.Insts.CoreCmpPartialEqHashStyle.eq,Discriminant.read_discriminant,bald_args_elf.HashStyle.read_discriminant],rfl⟩ ?_
  rintro _ rfl
  simp only [Bool.false_eq_true,ite_false,bind_ok,uncurry]
  refine .step (P := fun b => b = true) ⟨true,by simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_args_elf.HashStyle.Insts.CoreCmpPartialEqHashStyle.eq,Discriminant.read_discriminant,bald_args_elf.HashStyle.read_discriminant],rfl⟩ ?_
  rintro _ rfl
  simp only [ite_true]
  refine .step (plain_ (h2.fresh (by simp; omega) (by simp only [List.mem_cons,not_or]; exact ⟨by other_,by other_,no.2.2⟩)) _ _ (flat _ (by simp) (by simp))) fun ⟨k3,o3⟩ x3 => ?_
  refine .step (changed_ _ k3 (by rw [x3.at_,x3.more]; omega)) fun ⟨s5,b5⟩ l5 => ?_
  refine .step (P := fun i => i = 8#u32) (.value (UScalar.eq_of_val_eq (by simp))) ?_
  rintro _ rfl
  refine .step (P := fun _ => True) ⟨_,rfl,trivial⟩ fun bits _ => ?_
  obtain ⟨g,size,run,run2⟩ := shape_returns bits
  simp only [none_,run,run2,bind_ok]
  exact .step (aligned_ _ _) fun _ _ => .value (h2.more x3 (l5 _))

/-- One version of one library. -/
def need : bald_layout_types.VerNeed := ⟨0#u32,.from [⟨0#u32,2#u16,0#u16,0#u32⟩] (by simp; scalar_tac)⟩

theorem versions_return {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) (few : ns.length < 190) (no : versym ∉ ns ∧ verneed ∉ ns)
    (metadata : bald_layout_types.DynamicMetadata) (none_ : metadata.verdefs.val = []) (one : metadata.verneeds.val = [need]) (nsym : Std.U64) (_small : nsym.val < 1000) :
    Gives (configure_version_sections metadata out nsym .X86_64 false) fun o => Only o.2 (verneed :: versym :: ns) := by
  have a : alloc.vec.Vec.is_empty metadata.verdefs = ok true := by simp [alloc.vec.Vec.is_empty,none_]
  have b : alloc.vec.Vec.is_empty metadata.verneeds = ok false := by simp [alloc.vec.Vec.is_empty,one]
  unfold configure_version_sections
  simp only [DynTables.facts.1,allocated,bytes_,a,b,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true]
  refine .step (P := fun r => Only r.1 (versym :: ns)) ?_ fun ⟨o1,v⟩ h1 => ?_
  · refine .step (plain_ (h.fresh (by omega) no.1) _ _ (flat _ (by simp) (by simp))) fun ⟨k,o1⟩ x => ?_
    refine .step (changed_ _ k (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
    exact .step (P := fun _ => True) (by times_) fun _ _ => .step (aligned_ _ _) fun _ _ => .value (h.more x (l _))
  dsimp only at h1 ⊢
  refine .step (plain_ (h1.fresh (by simp; omega) (by simp only [List.mem_cons,not_or]; exact ⟨by other_,no.2⟩)) _ _ (DynTables.flat14 _ (by simp) (by simp))) fun ⟨k,o2⟩ x => ?_
  refine .step (P := fun m => m = ⟨alloc.vec.Vec.deref metadata.verneeds,0⟩) (.value rfl) ?_
  rintro _ rfl
  refine .step (P := fun m => m = ⟨⟨alloc.vec.Vec.deref metadata.verneeds,0⟩,()⟩) (.value rfl) ?_
  rintro _ rfl
  have sum := DynTables.total configure_version_sections.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VerNeedU64 metadata.verneeds (fun _ => 32) (by rw [one]; simp) (by
    intro x m _
    obtain rfl : x = need := by simpa [one] using m
    have len : (UScalar.cast .U64 (alloc.vec.Vec.len need.auxes) : Std.U64) = 1#u64 := UScalar.eq_of_val_eq (by simp [need])
    refine ⟨32#u64,?_,rfl⟩
    simp only [configure_version_sections.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VerNeedU64,configure_version_sections.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VerNeedU64.call_mut,len,lift,bind_ok]
    first
    | rfl
    | simp only [show (1#u64 * 16#u64 : Result Std.U64) = ok 16#u64 from rfl,show (16#u64 + 16#u64 : Result Std.U64) = ok 32#u64 from rfl,bind_ok])
  obtain ⟨n,n1,n2,_⟩ := sum
  refine .step (P := fun _ => True) (by first | exact ⟨n,n1,trivial⟩ | exact ⟨n,n2,trivial⟩) fun _ _ => ?_
  refine .step (changed_ _ k (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
  exact .step (aligned_ _ _) fun _ _ => .value (h1.more x (l _))

/-- No section has the name yet, in the words of the table of names. -/
theorem Only.unknown {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) {n : Slice Std.U8} (no : n ∉ ns) : out.by_name.find? (·.1 = n) = none := by
  rw [List.find?_eq_none]
  intro x mem is
  exact no (by rw [← h.named]; exact List.mem_map.mpr ⟨x,mem,of_decide_eq_true is⟩)

theorem relocations_return {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) (few : ns.length < 190) (no : rela ∉ ns ∧ relr ∉ ns) (plan : DynamicRelocationPlan)
    (is : plan = ⟨1#u64,some 8#u64,.X86_64,false,false⟩) : Gives (configure_dynamic_relocations out plan) fun o => Only o.2 (relr :: rela :: ns) := by
  obtain ⟨word_,_,_,entry_,rela_⟩ := DynTables.facts
  subst is
  unfold configure_dynamic_relocations configure_relative_relocations
  simp only [word_,entry_,rela_,allocated,bytes_,bind_ok,uncurry,Bool.false_eq_true,ite_true,ite_false]
  refine .step (P := fun r => Only r.1 (rela :: ns)) ?_ fun ⟨o1,v⟩ h1 => ?_
  · rw [ite_eq_left (show (1#u64 : Std.U64) > 0#u64 by decide)]
    refine .step (payload_ (h.fresh (by omega) no.1) _ _ (flat _ (by simp) (by simp))) fun ⟨k,o1⟩ x => ?_
    refine .step (changed_ _ k (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
    first
    | exact .step (P := fun _ => True) (by times_) fun _ _ => .step (aligned_ _ _) fun _ _ => .value (h.more x (l _))
    | exact .step (aligned_ _ _) fun _ _ => .value (h.more x (l _))
  dsimp only at h1 ⊢
  have fresh_ : relr ∉ rela :: ns := by simp only [List.mem_cons,not_or]; exact ⟨by other_,no.2⟩
  simp only [DynTables.looked,Only.unknown h1 fresh_,Option.map_none,bind_ok,uncurry]
  refine .step (P := fun r => Only r.2 (relr :: rela :: ns)) ?_ fun ⟨_,_⟩ h2 => .value h2
  refine .step (P := fun b => b = false) (.value rfl) ?_
  rintro _ rfl
  simp only [Bool.false_eq_true,ite_false]
  refine .step (P := fun r => Added o1 relr (r.2,r.1)) (.step (payload_ (h1.fresh (by simp; omega) fresh_) _ _ (flat _ (by simp) (by simp))) fun ⟨k,o2⟩ x => .value x) fun ⟨o2,k⟩ x => ?_
  refine .step (changed_ _ k (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
  exact .step (aligned_ _ _) fun _ _ => .value (h1.more x (l _))

theorem flag_ (b : Bool) : Gives (lift (core.convert.num.FromU64Bool.from b)) fun v => v.val ≤ 1 := .value (by cases b <;> simp [core.convert.num.FromU64Bool.from])

theorem masked_ (b : Std.U64) : Gives (lift (0#u64 &&& b)) fun v => v.val ≤ 0 := .value (by simp)

theorem tags_return {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) (few : ns.length < 190) (no : tags ∉ ns)
    (metadata : bald_layout_types.DynamicMetadata) (needed : metadata.needed_off.val.length ≤ 1000) (filters : metadata.filter_offs.val.length ≤ 1000) (helpers : metadata.auxiliary_offs.val.length ≤ 1000)
    (symbols : Option OutputSectionId × Option OutputSectionId) (versions : Option OutputSectionId × Option OutputSectionId × Option OutputSectionId) :
    Gives (bald_layout_dyn_init.table.configure_dynamic_table metadata out symbols versions false 1#u64 true 0#u64 1#u64 (0#u64,false) 0#u64 .X86_64 false false 0#u64) fun o =>
      o.1.2.val < 2^59 ∧ Only o.2 (tags :: ns) := by
  have length_ {T : Type} (v : alloc.vec.Vec T) (few : v.val.length ≤ 1000) : Gives (lift (UScalar.cast .U64 (alloc.vec.Vec.len v))) fun n => n.val ≤ 1000 :=
    .value (by rw [UScalar.cast_val_eq]; exact (Nat.mod_le _ _).trans (by simpa using few))
  have l0 : (0#u64 : Std.U64).val ≤ 0 := Nat.le_refl _
  have l1 : (1#u64 : Std.U64).val ≤ 1 := Nat.le_refl _
  have l4 : (4#u64 : Std.U64).val ≤ 4 := Nat.le_refl _
  obtain ⟨a,b⟩ := symbols
  obtain ⟨c,d,e⟩ := versions
  unfold bald_layout_dyn_init.table.configure_dynamic_table
  simp only [DynTables.looked,Only.unknown h no,Option.map_none,allocated,writable,bytes_,bind_ok,uncurry,DynTables.facts.1]
  repeat first
    | refine .step (length_ _ (by assumption)) fun _ _ => ?_
    | refine .step (sum_ _ _ (by assumption) (by assumption) (by decide)).1 fun _ _ => ?_
    | refine .step (sum_ _ _ (by assumption) (by assumption) (by decide)).2 fun _ _ => ?_
    | refine .step (flag_ _) fun _ _ => ?_
    | refine .step (masked_ _) fun _ _ => ?_
    | refine .step (P := fun v : Std.U64 => v.val ≤ 4) (by split <;> exact .value (by decide)) fun _ _ => ?_
    | refine .step (P := fun _ : Bool => True) (by (repeat' split) <;> first | exact .value trivial | exact .step (P := fun _ => True) (.value trivial) fun _ _ => .value trivial) fun _ _ => ?_
  refine .step (payload_ (h.fresh (by omega) no) _ _ (flat _ (by simp) (by simp))) fun ⟨k,mid⟩ x => ?_
  refine .step (changed_ _ k (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
  have v8 : (8#u64 : Std.U64).val = 8 := rfl
  have v2 : (2#u64 : Std.U64).val = 2 := rfl
  refine .step (P := fun _ => True) (.value trivial) fun _ _ => ?_
  refine .step (P := fun v => v.val < 2^40) (by first
    | exact (mul_ _ _ (by rw [v8]; omega)).imp fun _ is => by rw [is,v8]; omega
    | exact (mulw_ _ _ (by rw [v8]; omega)).imp fun _ is => by rw [is,v8]; omega) fun _ _ => ?_
  refine .step (P := fun _ => True) (by first
    | exact (mul_ _ _ (by rw [v2]; omega)).anything
    | exact (mulw_ _ _ (by rw [v2]; omega)).anything) fun _ _ => ?_
  exact .step (aligned_ _ _) fun _ _ => .value ⟨by dsimp only; omega,h.more x (l _)⟩

/-- Every section after the step was there before, or belongs to one of its tables. -/
theorem named {a b : OutSecs} {told : List Told} {ids : List OutputSectionId} (h : Makes a b told ids) (names : Names a) (P : List Std.U8 → Prop)
    (old : ∀ (j : Nat) s, a.secs.val[j]? = some s → P s.name.val) (new : ∀ t ∈ told, P t.2.1) : Names b ∧ ∀ (j : Nat) s, b.secs.val[j]? = some s → P s.name.val := by
  obtain ⟨rows,rfl,-,chain,-⟩ := h
  induction chain with
  | nil => exact ⟨names,old⟩
  | @cons a mid b r rest label is table _ ih =>
    refine ih table.names (fun j s at_ => ?_) fun t m => new t (List.mem_cons_of_mem _ m)
    by_cases k : j = r.id.val
    · obtain ⟨t,there,name_,_⟩ := table.here
      obtain rfl : t = s := Option.some.inj (there.symm.trans (k ▸ at_))
      rw [name_,is]
      exact new r.told List.mem_cons_self
    · by_cases inside : j < a.secs.val.length
      · obtain ⟨u,there,alike,_⟩ := table.others j _ k (List.getElem?_eq_getElem inside)
        obtain rfl : u = s := Option.some.inj (there.symm.trans at_)
        rw [alike.2.2.1]
        exact old j _ (List.getElem?_eq_getElem inside)
      · exact absurd (table.sole j (by omega) (List.getElem?_eq_some_iff.1 at_).1) k

end

/-- What the tables hold: one symbol of a library, with its version. -/
def link : bald_layout_types.DynamicMetadata (σ := World) := {metadata with verneeds := .from [need] (by simp; scalar_tac)}

/-- Something of a type that these functions only hand on. -/
macro "whatever_" : tactic => `(tactic| repeat' first
  | exact false | exact none | exact () | exact 0#u64 | exact 0#u32 | exact 0#usize | exact 0#u8 | exact alloc.vec.Vec.new _ | exact Slice.new _ | exact ⟨[]⟩ | exact path | constructor!)
def policy : bald_layout_options.DynamicOptions (σ := World) := {(by whatever_ : bald_layout_options.DynamicOptions (σ := World)) with hash_style := .Gnu, lld_exports := false}
def opts : bald_layout_dyn_options.DynamicOutputOptions (σ := World) := ⟨policy,false,.X86_64,false,true,path,false,false,false,false,false,false,false,false,false,false,none⟩
def plan : DynamicRelocationPlan := ⟨1#u64,some 8#u64,.X86_64,false,false⟩

/-- **The assumptions about the loader's tables hold together**: in this small program each function returns for the sections that the one before it leaves, and the
sections at the end are the tables of all of them. -/
theorem tables_hold : ∃ (k : OutputSectionId) (o1 : OutSecs) (s : SymbolSections) (o2 : OutSecs) (v : VersionSections) (o3 : OutSecs) (r : RelocationSections) (o4 : OutSecs) (d : OutputSectionId × Std.U64)
    (o5 : OutSecs) (ids : List OutputSectionId) (bytes : Nat),
    bald_layout_dyn_init.configure_interpreter nothing true path = ok (some k,o1) ∧ configure_symbol_tables link o1 2#u64 opts = ok (s,o2) ∧
    configure_version_sections link o2 2#u64 .X86_64 false = ok (v,o3) ∧ configure_dynamic_relocations o3 plan = ok (r,o4) ∧
    bald_layout_dyn_init.table.configure_dynamic_table link o4 (s.hash,s.gnu_hash) (v.symbol_versions,v.requirements,v.definitions) false 1#u64 true 0#u64 1#u64 (0#u64,false) 0#u64 .X86_64 false false
      0#u64 = ok (d,o5) ∧
    Makes nothing o5 [(.interpreter,text ".interp",28,1),(.symbols,text ".dynsym",48,8),(.strings,text ".dynstr",0,1),(.gnuHashes,text ".gnu.hash",bytes,8),(.versions,text ".gnu.version",4,2),
      (.needs,text ".gnu.version_r",32,8),(.relocations,text ".rela.dyn",24,8),(.packed,text ".relr.dyn",8,8),(.dynamic,text ".dynamic",d.2.val*16,8)] ids := by
  have h0 : Only nothing [] := ⟨rfl,rfl,by simp [nothing]⟩
  obtain ⟨⟨_ | k,o1⟩,run1,some_,h1⟩ := interpreter_returns h0 (by simp) (by simp)
  · cases some_
  obtain ⟨⟨s,o2⟩,run2,h2⟩ := symbols_return h1 (by simp) (by refine ⟨?_,?_,?_⟩ <;> other_) link rfl 2#u64 (by decide) opts rfl rfl
  obtain ⟨⟨v,o3⟩,run3,h3⟩ := versions_return h2 (by simp) (by refine ⟨?_,?_⟩ <;> other_) link rfl (by simp [link]) 2#u64 (by decide)
  obtain ⟨⟨r,o4⟩,run4,h4⟩ := relocations_return h3 (by simp) (by refine ⟨?_,?_⟩ <;> other_) plan rfl
  obtain ⟨⟨d,o5⟩,run5,few,h5⟩ := tags_return h4 (by simp) (by other_) link (by simp [link,metadata]) (by simp [link,metadata]) (by simp [link,metadata]) (s.hash,s.gnu_hash)
    (v.symbol_versions,v.requirements,v.definitions)
  have m1 : ∃ ids, Makes nothing o1 [(.interpreter,text ".interp",28,1)] ids := by
    rcases DynTables.interpreter h0.mode names (by rw [h0.size]; decide) true path _ run1 with ⟨no,_⟩ | ⟨j,size,_,len,made⟩
    · cases no
    · have : size.val = 27 := by rw [← ParseRun.same len]; decide +kernel
      rw [this] at made
      exact ⟨_,made (by decide)⟩
  obtain ⟨i1,m1⟩ := m1
  have n1 := (named m1 names (fun _ => True) (fun _ _ _ => trivial) fun _ _ => trivial).1
  obtain ⟨bytes,_,m2⟩ := DynTables.symbol_tables h1.mode n1 (by rw [h1.size]; decide) link 2#u64 (by decide) opts rfl _ run2
  have n2 := (named m2 n1 (fun _ => True) (fun _ _ _ => trivial) fun _ _ => trivial).1
  have none_ : link.verdefs.val = [] := rfl
  have one : link.verneeds.val = [need] := by simp [link]
  have size_ : DynTables.need need = 32 := by simp [DynTables.need,need]
  have m3 := DynTables.version_tables h2.mode n2 (by rw [h2.size]; decide) link 2#u64 (by decide) false (by simp [none_]) (by simp [one,size_]) _ run3
  have n3 := (named m3 n2 (fun _ => True) (fun _ _ _ => trivial) fun _ _ => trivial).1
  have m4 := DynTables.relocation_tables h3.mode n3 (by rw [h3.size]; decide) plan rfl (by decide) rfl _ run4
  have m := ((m1.append m2).append m3).append m4
  have told : [(.interpreter,text ".interp",28,1)] ++ DynTables.symbols (2#u64 : Std.U64).val link.dynstr.val.length opts.policy.hash_style opts.policy.lld_exports bytes ++
      DynTables.versions (2#u64 : Std.U64).val (link.verdefs.val.map DynTables.definition) (link.verneeds.val.map DynTables.need) false ++ DynTables.relocations plan.count.val (plan.relr_size.map (·.val)) =
      ([(.interpreter,text ".interp",28,1),(.symbols,text ".dynsym",48,8),(.strings,text ".dynstr",0,1),(.gnuHashes,text ".gnu.hash",bytes,8),(.versions,text ".gnu.version",4,2),
      (.needs,text ".gnu.version_r",32,8),(.relocations,text ".rela.dyn",24,8),(.packed,text ".relr.dyn",8,8)] : List Told) := by
    rw [none_,one,List.map_nil,List.map_cons,List.map_nil,size_]
    rfl
  rw [told] at m
  obtain ⟨n4,all⟩ := named m names (· ≠ text ".dynamic") (by simp [nothing]) (by
    simp only [List.forall_mem_cons]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel)
  have m5 := DynTables.dynamic h4.mode n4 (by rw [h4.size]; decide) all link _ _ _ _ _ _ _ _ _ _ _ _ _ run5 few
  exact ⟨k,o1,s,o2,v,o3,r,o4,d,o5,_,bytes,run1,run2,run3,run4,run5,m.append m5⟩
#print axioms tables_hold

end DynTablesWitness
