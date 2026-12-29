import Straight
import WideInts
import MachoReloc
import MachoLinkResolve

/-! What Bald takes for S: the address in the output of what a relocation
names. The definition is the one that the reference's `Resolved.home` finds. -/
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_reloc_target
open MachoLink (Home Referent)
namespace MachoTargets
set_option linter.unusedSimpArgs false

abbrev Info := bald_macho_types.RelocationInfo
abbrev Object := bald_macho_input.MachoObject
abbrev Sect := bald_macho_input.MachoSection
abbrev Def := bald_macho_core.Def
abbrev Entry := bald_macho_types.Nlist64

/-- The section starts at `a` in the output. -/
def Went (T : RelocTargetContext) (o : bald_macho_ids.ObjectId) (k : bald_macho_ids.InputSectionId) (a : Nat) : Prop :=
  ∃ p out, bald_macho_core.MachoPlacements.get T.placements ⟨o,k⟩ = ok (some p) ∧
    T.out_secs.val[p.out_sec.val]? = some out ∧ a = out.addr.val + p.offset.val ∧ a < 2 ^ 62

/-- The section of the object file. -/
def Has (T : RelocTargetContext) (o k : Nat) (s : Sect) : Prop :=
  ∃ x, T.objects.val[o]? = some x ∧ x.sections.val[k]? = some s

/-- Where a definition is in the output. One in a section keeps its distance from the start. -/
def Put (T : RelocTargetContext) : Def → Nat → Prop
  | .Section o k v, a => ∃ s b, Has T o.val k.val s ∧ Went T o k b ∧ s.addr.val ≤ v.val ∧ v.val < 2 ^ 62 ∧ a = b + (v.val - s.addr.val)
  | .Common x, a => a = x.val
  | .Absolute x, a => a = x.val

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac

theorem at_slice {α : Type} {l : Slice α} {i : Std.Usize} {x : α} (h : l.val[i.val]? = some x) : Slice.index_usize l i = ok x := by
  simp only [Slice.index_usize,Slice.getElem?_Usize_eq,h]

theorem at_vec {α : Type} {l : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : l.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) l i = ok x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,core.slice.index.SliceIndexUsizeSlice,Slice.index_usize]
  rw [show l.slice[i]? = some x from h]

theorem finals {T : RelocTargetContext} {d : Def} {a : Nat} (put : Put T d a) :
    ∃ u, final_addr T.out_secs T.placements T.objects d = ok u ∧ u.val = a := by
  cases d with
  | Common x => exact ⟨x,rfl,put.symm⟩
  | Absolute x => exact ⟨x,rfl,put.symm⟩
  | «Section» o k v =>
    obtain ⟨s,b,⟨x,obj,sec⟩,⟨p,out,placed,inside,rfl,low⟩,start,small,rfl⟩ := put
    have top : U64.max = 2 ^ 64 - 1 := by simp [U64.max,U64.numBits,UScalarTy.numBits]
    obtain ⟨i,run,w1,is⟩ := Straight.plus64 out.addr p.offset (by omega)
    obtain ⟨j,run',w2,is'⟩ := Straight.minus64 v s.addr start
    obtain ⟨u,run'',w3,is''⟩ := Straight.plus64 i j (by omega)
    refine ⟨u,?_,by omega⟩
    rw [← wide] at obj sec inside
    simp only [final_addr,bald_macho_ids.AtomId.new,bind_ok,placed,bald_macho_ids.OutputSectionId.index,at_slice inside,
      bald_macho_ids.ObjectId.index,at_slice obj,bald_macho_ids.InputSectionId.index,at_vec sec,run,run',run'',
      lift,w1,w2,w3]

/-! ### What a record and a symbol say -/

/-- The record names a symbol. -/
def external (r : Info) : Prop := r.r_info.val/2^27 % 2 = 1
def number (r : Info) : Nat := r.r_info.val % 2^24

theorem flag {n : Nat} (x : BitVec n) (k : Nat) : x &&& BitVec.twoPow n k ≠ 0#n ↔ x.getLsbD k = true ∧ k < n := by
  rw [BitVec.and_twoPow]
  by_cases h : x.getLsbD k = true
  · have small : k < n := BitVec.lt_of_getLsbD h
    simp only [h,ite_true,true_and,small,iff_true,ne_eq]
    intro zero
    have := congrArg (·.getLsbD k) zero
    simp only [BitVec.getLsbD_twoPow,BitVec.getLsbD_zero] at this
    simp [small] at this
  · simp [h]

private theorem same {t} (x y : UScalar t) : x = y ↔ x.bv = y.bv := by
  cases x; cases y; simp

theorem extern_is (r : Info) : ∃ b, bald_macho_types.RelocationInfo.is_extern r = ok b ∧ (b = true ↔ external r) := by
  refine ⟨_,by straight [bald_macho_types.RelocationInfo.is_extern],?_⟩
  rw [bne_iff_ne,ne_eq,same]
  change ¬((r.r_info.bv >>> 27) &&& 1#32 = 0#32) ↔ r.r_info.bv.toNat/2^27 % 2 = 1
  rw [← ne_eq,show (1#32) = BitVec.twoPow 32 0 from rfl,flag]
  simp [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

theorem number_is (r : Info) : ∃ n : Std.U32, bald_macho_types.RelocationInfo.symbolnum r = ok n ∧ n.val = number r := by
  refine ⟨_,rfl,?_⟩
  change (r.r_info.bv &&& 16777215#32).toNat = r.r_info.bv.toNat % 2^24
  rw [BitVec.toNat_and,show (16777215#32).toNat = 2^24 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]

/-- A symbol's type, and N_EXT and N_WEAK_DEF. -/
def type (y : Entry) : Nat := y.n_type.val/2 % 8
def shared (y : Entry) : Prop := y.n_type.val % 2 = 1
def weak (y : Entry) : Prop := type y = 7 ∧ y.n_desc.val/2^7 % 2 = 1

private theorem bytes : ∀ b : BitVec 8, (b &&& 14#8 = 14#8 ↔ b.toNat/2 % 8 = 7) ∧ (b &&& 14#8 = 2#8 ↔ b.toNat/2 % 8 = 1) ∧
    (b &&& 1#8 ≠ 0#8 ↔ b.toNat % 2 = 1) := by decide

theorem defined_is (y : Entry) : ∃ b, bald_macho_types.Nlist64.is_defined_sect y = ok b ∧ (b = true ↔ type y = 7) := by
  refine ⟨_,by simp only [bald_macho_types.Nlist64.is_defined_sect,bald_macho_types.Nlist64.n_type_field,bind_ok]; rfl,?_⟩
  rw [decide_eq_true_iff,same]
  simp only [bald_macho_types.N_TYPE,bald_macho_types.N_SECT]
  exact (bytes y.n_type.bv).1

theorem absolute_is (y : Entry) : ∃ b, bald_macho_types.Nlist64.is_absolute y = ok b ∧ (b = true ↔ type y = 1) := by
  refine ⟨_,by simp only [bald_macho_types.Nlist64.is_absolute,bald_macho_types.Nlist64.n_type_field,bind_ok]; rfl,?_⟩
  rw [decide_eq_true_iff,same]
  simp only [bald_macho_types.N_TYPE,bald_macho_types.N_ABS]
  exact (bytes y.n_type.bv).2.1

theorem shared_is (y : Entry) : ∃ b, bald_macho_types.Nlist64.is_ext y = ok b ∧ (b = true ↔ shared y) := by
  refine ⟨_,by simp only [bald_macho_types.Nlist64.is_ext,lift,bind_ok]; rfl,?_⟩
  rw [bne_iff_ne,ne_eq,same]
  simp only [bald_macho_types.N_EXT]
  exact (bytes y.n_type.bv).2.2

theorem weak_is (y : Entry) : ∃ b, bald_macho_types.Nlist64.is_weak_def y = ok b ∧ (b = true ↔ weak y) := by
  obtain ⟨b,run,is⟩ := defined_is y
  cases b with
  | false =>
    refine ⟨false,by simp only [bald_macho_types.Nlist64.is_weak_def,run,bind_ok]; rfl,?_⟩
    simp only [weak,← is]; simp
  | true =>
    refine ⟨_,by simp only [bald_macho_types.Nlist64.is_weak_def,run,bind_ok,lift]; rfl,?_⟩
    rw [bne_iff_ne,ne_eq,same]
    simp only [bald_macho_types.N_WEAK_DEF,weak,← is,true_and]
    change ¬(y.n_desc.bv &&& BitVec.twoPow 16 7 = 0#16) ↔ y.n_desc.bv.toNat/2^7 % 2 = 1
    rw [← ne_eq,flag]
    simp [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]

/-- A message is made of steps that all return. -/
theorem glue {α β : Type} (x : α) (f : α → Result β) {y : Result β} (h : f x = y) : (ok x >>= f) = y := by
  rw [← h]; simp

/-! ### Symbols -/

/-- What a table has for a name. -/
def entry {V : Type} (m : bald_macho_name_map.NameMap V) (id : bald_macho_names.NameId) : Option V :=
  (m.entries.val.find? (fun e => decide (id = e.1))).map Prod.snd

/-- The global table's definition of a name. -/
def lookup (T : RelocTargetContext) (id : bald_macho_names.NameId) : Option Def := entry T.globals id

/-- The table lists each name once, and its slot says where, counted from one. A slot of zero has no name. -/
structure Filed {V : Type} (m : bald_macho_name_map.NameMap V) : Prop where
  slot : ∀ (i : Nat) e, m.entries.val[i]? = some e → ∃ s, m.slots.val[e.1.val]? = some s ∧ s.val = i + 1
  entry : ∀ (id : bald_macho_names.NameId) s, m.slots.val[id.val]? = some s → s.val ≠ 0 →
    ∃ v, m.entries.val[s.val - 1]? = some (id,v)

theorem entry_is {V : Type} {m : bald_macho_name_map.NameMap V} (filed : Filed m) (id : bald_macho_names.NameId) :
    bald_macho_name_map.NameMap.get m id = ok (entry m id) := by
  -- What the list has for the name is what its slot points at.
  have found : ∀ {v}, (id,v) ∈ m.entries.val → ∃ s, m.slots.val[id.val]? = some s ∧ s.val ≠ 0 ∧
      m.entries.val[s.val - 1]? = some (id,v) := fun mem => by
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨s,slot,is⟩ := filed.slot i _ at_
    exact ⟨s,slot,by omega,by rw [is]; exact at_⟩
  have none_ (no : ∀ s, m.slots.val[id.val]? = some s → s.val = 0) : entry m id = none := by
    simp only [entry,Option.map_eq_none_iff,List.find?_eq_none]
    rintro ⟨n,v⟩ mem same
    obtain rfl : id = n := of_decide_eq_true same
    obtain ⟨s,slot,ne,_⟩ := found mem
    exact ne (no s slot)
  have reach : (alloc.vec.Vec.deref m.slots).val[(UScalar.cast .Usize id : Std.Usize).val]? = m.slots.val[id.val]? := by
    rw [wide]; simp [alloc.vec.Vec.deref]
  simp only [bald_macho_name_map.NameMap.get,bald_macho_name_map.NameMap.find,bald_macho_names.NameId.index,bind_ok,
    core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,reach]
  cases slot : m.slots.val[id.val]? with
  | none =>
    rw [none_ (by simp [slot])]
    simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  | some s =>
    by_cases zero : s = 0#u32
    · subst zero
      rw [none_ fun s is => by cases slot.symm.trans is; rfl]
      split <;> first | contradiction | rename_i got; cases got
      split
      · simp [core.option.Try.branch,core.option.FromResidual.from_residual]
      · rename_i no; exact absurd rfl no
    have pos : s.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨v,at_⟩ := filed.entry id s slot pos
    have have_ : entry m id = some v := by
      cases is : m.entries.val.find? (fun e => decide (id = e.1)) with
      | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp is (id,v) (List.mem_of_getElem? at_))
      | some e =>
        obtain ⟨n,w⟩ := e
        obtain rfl : id = n := by simpa using List.find?_some is
        obtain ⟨s',slot',_,at'⟩ := found (List.mem_of_find?_eq_some is)
        cases slot.symm.trans slot'
        cases at_.symm.trans at'
        simp [entry,is]
    obtain ⟨i,less,wraps,vi⟩ := Straight.minusSize (UScalar.cast .Usize s) 1#usize (by rw [wide]; scalar_tac)
    rw [wide,show (1#usize : Std.Usize).val = 1 from rfl] at vi
    rw [← vi] at at_
    rw [have_]
    split
    · simp_all
    · rename_i t _ same
      cases same
      split
      · exact absurd rfl zero
      · simp only [lift,bind_ok,less,wraps,core.option.Try.branch,at_vec at_]
        rfl

theorem lookup_is {T : RelocTargetContext} (filed : Filed T.globals) (id : bald_macho_names.NameId) :
    bald_macho_name_map.NameMap.get T.globals id = ok (lookup T id) := entry_is filed id

/-- Bald's form of a definition. Without one, a dylib has the symbol or it is missing. -/
def Means : Home → Option Def → Prop
  | .inside f k v, d => ∃ o k' v', d = some (.Section o k' v') ∧ o.val = f ∧ k'.val = k ∧ v'.val = v
  | .common _, d | .header, d => ∃ a, d = some (.Common a)
  | .absolute v, d => ∃ v', d = some (.Absolute v') ∧ v'.val = v
  | .outside _, d | .missing, d => d = none

/-- Entry `i` of an object's symbol table says what the reference reads there. -/
structure Reads (x : Object) (i : Nat) (y : Entry) (s : MachoLink.Symbol) : Prop where
  external : s.external = true ↔ shared y
  value : s.value = y.n_value.val
  location : match s.location with
    | .inside k => type y = 7 ∧ ∃ k', x.sym_sect.val[i]? = some k' ∧ k'.val = k
    | .absolute => type y = 1
    | .undefined | .common .. => type y ≠ 7 ∧ type y ≠ 1 ∧ shared y
    | .alias _ => False

/-- Bald's tables have the reference's choices, as far as symbol `i` of an object needs them. -/
structure Agrees (T : RelocTargetContext) (r : MachoLink.Resolved) (o : bald_macho_ids.ObjectId) (i : Std.U32) (y : Entry) : Prop where
  table : Filed T.globals
  entry : ∃ x s, T.objects.val[o.val]? = some x ∧ x.symbols.val[i.val]? = some y ∧
    (r.files[o.val]?).bind (·.symbols[i.val]?) = some s ∧ Reads x i.val y s ∧
    ∃ id, bald_macho_names.ObjectNames.get T.object_names ⟨o,i⟩ = ok id ∧
      (shared y → Means (r.home (r.named s.name)) (lookup T id) ∧
        /- A definition that no other one can replace is the chosen one, and a weak one has a choice. -/
        (type y = 7 ∨ type y = 1 → ¬weak y → r.home (r.named s.name) = MachoLink.Resolved.symbolHome o.val s) ∧
        (weak y → lookup T id ≠ none))

/-- The definition that Bald takes. -/
theorem chosen {T : RelocTargetContext} {r : MachoLink.Resolved} {o : bald_macho_ids.ObjectId} {i : Std.U32} {y : Entry}
    (agrees : Agrees T r o i y) {rel : Info} (names : external rel) (is : number rel = i.val) :
    ∃ d, Means (r.home (r.referent o.val i.val)) d ∧ match d with
      | some d => reloc_target T o rel = (final_addr T.out_secs T.placements T.objects d >>= fun u => ok (.Ok u))
      | none => ∃ e, reloc_target T o rel = ok (.Err e) := by
  obtain ⟨x,s,obj,sym,file,reads,id,named,global⟩ := agrees.entry
  obtain ⟨b,extern,hb⟩ := extern_is rel
  obtain ⟨n,num,hn⟩ := number_is rel
  have : n = i := UScalar.eq_of_val_eq (hn.trans is)
  subst this
  have : b = true := hb.mpr names
  subst this
  obtain ⟨abs,absolute,habs⟩ := absolute_is y
  obtain ⟨def_,defined,hdef⟩ := defined_is y
  obtain ⟨w,weak_,hw⟩ := weak_is y
  obtain ⟨e,ext,he⟩ := shared_is y
  have obj' := obj
  rw [← wide] at obj sym
  have refers : r.referent o.val n.val = if s.external then r.named s.name else .own o.val n.val := by
    have := reads.location
    simp only [MachoLink.Resolved.referent,file]
    split <;> simp_all
  have own : r.home (.own o.val n.val) = MachoLink.Resolved.symbolHome o.val s := by simp only [MachoLink.Resolved.home,file]
  -- What is in the object itself.
  have mine : type y = 7 → ∃ k, x.sym_sect.val[n.val]? = some k ∧
      Means (MachoLink.Resolved.symbolHome o.val s) (some (.Section o k y.n_value)) := by
    intro seven
    have at_ := reads.location
    cases place : s.location <;> rw [place] at at_ <;> simp only [seven] at at_
    case inside k =>
      obtain ⟨_,k',found,rfl⟩ := at_
      refine ⟨k',found,?_⟩
      simp only [MachoLink.Resolved.symbolHome,place]
      exact ⟨o,k',y.n_value,rfl,rfl,rfl,reads.value.symm⟩
    all_goals simp at at_
  have constant : type y = 1 → Means (MachoLink.Resolved.symbolHome o.val s) (some (.Absolute y.n_value)) := by
    intro one
    have at_ := reads.location
    cases place : s.location <;> rw [place] at at_ <;> simp only [one] at at_
    case absolute =>
      simp only [MachoLink.Resolved.symbolHome,place]
      exact ⟨y.n_value,rfl,reads.value.symm⟩
    all_goals simp at at_
  -- A definition that counts is the object's own.
  have settled : type y = 7 ∨ type y = 1 → ¬(weak y ∧ shared y) → r.home (r.referent o.val n.val) = MachoLink.Resolved.symbolHome o.val s := by
    intro here alone
    rw [refers]
    split
    · rename_i out
      have out := reads.external.mp out
      exact (global out).2.1 here fun w => alone ⟨w,out⟩
    · exact own
  have table : shared y → r.home (r.referent o.val n.val) = r.home (r.named s.name) := fun out => by
    rw [refers,ite_eq_left (reads.external.mpr out)]
  simp only [reloc_target,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,extern,ite_true,num,
    bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.SymbolId.index,at_vec sym,absolute,defined,weak_,ext,
    bald_macho_ids.InputSymbolId.new,named,lookup_is agrees.table]
  by_cases one : type y = 1
  · refine ⟨some (.Absolute y.n_value),?_,?_⟩
    · rw [settled (.inr one) fun w => by have := w.1.1; omega]; exact constant one
    · simp [habs.mpr one,final_addr]
  have no : abs = false := by simpa using fun h => one (habs.mp h)
  by_cases seven : type y = 7
  · obtain ⟨k,found,means⟩ := mine seven
    rw [← wide] at found
    by_cases both : weak y ∧ shared y
    · obtain ⟨is_,_,some_⟩ := global both.2
      cases have_ : lookup T id with
      | none => exact absurd have_ (some_ both.1)
      | some d =>
        refine ⟨some d,by rw [table both.2,← have_]; exact is_,?_⟩
        simp only [no,hdef.mpr seven,hw.mpr both.1,he.mpr both.2,ite_true,Bool.false_eq_true,ite_false]
        rfl
    · refine ⟨some (.Section o k y.n_value),by rw [settled (.inl seven) both]; exact means,?_⟩
      have : w = false ∨ e = false := by
        rw [← hw,← he] at both; cases w <;> cases e <;> simp_all
      rcases this with rfl | rfl <;>
        simp only [no,hdef.mpr seven,ite_true,Bool.false_eq_true,ite_false,ite_self,at_vec found,bind_ok] <;> rfl
  · have none_ : def_ = false := by simpa using fun h => seven (hdef.mp h)
    have out : shared y := by
      have at_ := reads.location
      cases place : s.location <;> rw [place] at at_ <;> simp only [seven,one] at at_ <;> simp at at_ <;> exact at_.2.2
    obtain ⟨is_,_,_⟩ := global out
    refine ⟨lookup T id,by rw [table out]; exact is_,?_⟩
    simp only [no,none_,Bool.false_eq_true,ite_false]
    cases lookup T id with
    | some d => rfl
    | none =>
      simp [bald_macho_input.MachoObject.sym_name,bald_macho_names.diagnostic_symbol,alloc.string.String.from_utf8_lossy,
        core.fmt.rt.Argument.new_display,core.fmt.Arguments.new,alloc.fmt.format,core.hint.must_use,bald_error.resolution]
      split <;> exact ⟨(),by repeat first | rfl | refine glue _ _ ?_⟩

/-- Bald's S for a symbol is the address of the definition that the reference
chose, and Bald refuses a symbol without one. The caller asks for the imports first. -/
theorem symbol_is {T : RelocTargetContext} {r : MachoLink.Resolved} {o : bald_macho_ids.ObjectId} {i : Std.U32} {y : Entry}
    (agrees : Agrees T r o i y) {rel : Info} (names : external rel) (is : number rel = i.val) :
    match r.home (r.referent o.val i.val) with
    | .outside _ | .missing => ∃ e, reloc_target T o rel = ok (.Err e)
    | h => ∃ d, Means h (some d) ∧ ∀ a, Put T d a → ∃ u, reloc_target T o rel = ok (.Ok u) ∧ u.val = a := by
  obtain ⟨d,means,does⟩ := chosen agrees names is
  have good (h : d ≠ none) : ∃ d', Means (r.home (r.referent o.val i.val)) (some d') ∧
      ∀ a, Put T d' a → ∃ u, reloc_target T o rel = ok (.Ok u) ∧ u.val = a := by
    obtain ⟨d,rfl⟩ := Option.ne_none_iff_exists'.mp h
    refine ⟨d,means,fun a put => ?_⟩
    obtain ⟨u,run,val⟩ := finals put
    exact ⟨u,by rw [does,run]; simp,val⟩
  cases home : r.home (r.referent o.val i.val) <;> rw [home] at means good
  case outside | missing => cases (show d = none from means); exact does
  all_goals
    apply good
    simp only [Means] at means
    rintro rfl
    simp at means

/-- An unwind record is about the code beside it, also where the linker chose another file's copy. -/
theorem own_is {T : RelocTargetContext} {o : bald_macho_ids.ObjectId} {i : Std.U32} {x : Object} {y : Entry}
    {k : bald_macho_ids.InputSectionId} (obj : T.objects.val[o.val]? = some x) (sym : x.symbols.val[i.val]? = some y)
    (defined : type y = 7) (sect : x.sym_sect.val[i.val]? = some k) {rel : Info} (names : external rel) (is : number rel = i.val)
    {a : Nat} (put : Put T (.Section o k y.n_value) a) : ∃ u, own_reloc_target T o rel = ok (.Ok u) ∧ u.val = a := by
  obtain ⟨b,extern,hb⟩ := extern_is rel
  obtain ⟨n,num,hn⟩ := number_is rel
  have : n = i := UScalar.eq_of_val_eq (hn.trans is)
  subst this
  obtain ⟨d,run,hd⟩ := defined_is y
  obtain ⟨u,final,val⟩ := finals put
  rw [← wide] at obj sym sect
  refine ⟨u,?_,val⟩
  simp only [own_reloc_target,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,extern,hb.mpr names,ite_true,num,
    bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.SymbolId.index,at_vec sym,run,hd.mpr defined,
    at_vec sect,final]

/-! ### Sections -/

theorem ordinal {n : Std.U32} {k : Nat} (h : n.val = k + 1) :
    ∃ i : bald_macho_ids.InputSectionId, bald_macho_ids.InputSectionId.from_macho_ordinal n = ok (some i) ∧ i.val = k := by
  have spec := U32.checked_sub_bv_spec n 1#u32
  have one : (1#u32 : Std.U32).val = 1 := rfl
  simp only [bald_macho_ids.InputSectionId.from_macho_ordinal,lift,bind_ok]
  cases h : U32.checked_sub n 1#u32 with
  | none => rw [h] at spec; simp only at spec; omega
  | some i =>
    rw [h] at spec
    exact ⟨i,by simp only [bald_macho_ids.InputSectionId.from_u32,bind_ok],by simp only at spec; omega⟩

/-- S for a section is where it went. -/
theorem section_is {T : RelocTargetContext} {o : bald_macho_ids.ObjectId} {x : Object} (obj : T.objects.val[o.val]? = some x)
    {rel : Info} (names : ¬external rel) {k : bald_macho_ids.InputSectionId} (is : number rel = k.val + 1) :
    (∀ a, Went T o k a → ∃ u, reloc_target T o rel = ok (.Ok u) ∧ u.val = a) ∧
    (bald_macho_core.MachoPlacements.get T.placements ⟨o,k⟩ = ok none → ∃ e, reloc_target T o rel = ok (.Err e)) := by
  obtain ⟨b,extern,hb⟩ := extern_is rel
  have : b = false := by simpa using fun h => names (hb.mp h)
  subst this
  obtain ⟨n,num,hn⟩ := number_is rel
  obtain ⟨i,ord,vi⟩ := ordinal (hn.trans is)
  have : i = k := UScalar.eq_of_val_eq vi
  subst this
  rw [← wide] at obj
  constructor
  · rintro a ⟨p,out,placed,inside,rfl,low⟩
    have top : U64.max = 2 ^ 64 - 1 := by simp [U64.max,U64.numBits,UScalarTy.numBits]
    obtain ⟨u,run,wraps,val⟩ := Straight.plus64 out.addr p.offset (by omega)
    rw [← wide] at inside
    refine ⟨u,?_,val⟩
    simp [reloc_target,bald_macho_ids.ObjectId.index,at_slice obj,extern,num,ord,core.option.Option.ok_or_else,
      core.result.Result.Insts.CoreOpsTry.branch,section_out_addr,bald_macho_ids.AtomId.new,placed,core.option.Try.branch,
      bald_macho_ids.OutputSectionId.index,at_slice inside,run,lift,wraps]
  · intro none_
    refine ⟨(),?_⟩
    simp [reloc_target,bald_macho_ids.ObjectId.index,at_slice obj,extern,num,ord,core.option.Option.ok_or_else,
      core.result.Result.Insts.CoreOpsTry.branch,section_out_addr,bald_macho_ids.AtomId.new,none_,core.option.Try.branch,
      core.option.FromResidual.from_residual,reloc_target.closure_1.Insts.CoreOpsFunctionFnOnceTupleError.call_once]
    repeat first | rfl | refine glue _ _ ?_

/-- Where the section was in the object file. -/
theorem start_is {T : RelocTargetContext} {o : bald_macho_ids.ObjectId} {rel : Info} (names : ¬external rel) {k : Nat} {s : Sect}
    (is : number rel = k + 1) (has : Has T o.val k s) : section_in_addr T.objects o rel = ok s.addr := by
  obtain ⟨x,obj,sec⟩ := has
  obtain ⟨b,extern,hb⟩ := extern_is rel
  have : b = false := by simpa using fun h => names (hb.mp h)
  subst this
  obtain ⟨n,num,hn⟩ := number_is rel
  obtain ⟨i,ord,rfl⟩ := ordinal (hn.trans is)
  have found : (alloc.vec.Vec.deref x.sections).val[i.val]? = some s := by simpa [alloc.vec.Vec.deref] using sec
  rw [← wide] at obj
  simp [section_in_addr,bald_macho_ids.ObjectId.index,at_slice obj,extern,num,ord,bald_macho_ids.InputSectionId.index,
    core.slice.Slice.get,core.option.Option.map_or,found,wide,
    section_in_addr.closure.Insts.CoreOpsFunctionFnOnceTupleShared2MachoSectionU64.call_once]

theorem type_is (s : Sect) : ∃ t, bald_macho_input.MachoSection.sect_type s = ok t ∧ t.val = s.flags.val % 256 := by
  refine ⟨_,rfl,?_⟩
  simp only [bald_macho_types.SECTION_TYPE]
  change (s.flags.bv &&& 255#32).toNat = s.flags.bv.toNat % 2^8
  rw [BitVec.toNat_and,show (255#32).toNat = 2^8 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]

private theorem contains (s : Slice Std.U32) (b : Std.U32) :
    core.slice.Slice.contains core.cmp.PartialEqU32 s b = ok (decide (b ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : b = c <;> simp [List.anyM,h,ih]
    rfl

/-- A section of strings or of constants of one size. -/
def literal (s : Sect) : Prop := s.flags.val % 256 ∈ [2,3,4,14]

instance (s : Sect) : Decidable (literal s) := inferInstanceAs (Decidable (_ ∈ _))

/-- A place outside a section that the linker divides by content has no address. -/
theorem literal_is {T : RelocTargetContext} {o : bald_macho_ids.ObjectId} {rel : Info} (names : ¬external rel) {k : Nat} {s : Sect}
    (is : number rel = k + 1) (has : Has T o.val k s) (t : Std.I128) :
    ∃ r, check_literal_target T.objects o rel t = ok r ∧
      (r = .Ok () ↔ (literal s → (s.addr.val : Int) ≤ t.val ∧ t.val ≤ s.addr.val + s.size.val)) := by
  obtain ⟨x,obj,sec⟩ := has
  obtain ⟨b,extern,hb⟩ := extern_is rel
  have : b = false := by simpa using fun h => names (hb.mp h)
  subst this
  obtain ⟨n,num,hn⟩ := number_is rel
  obtain ⟨i,ord,rfl⟩ := ordinal (hn.trans is)
  have found : (alloc.vec.Vec.deref x.sections).val[i.val]? = some s := by simpa [alloc.vec.Vec.deref] using sec
  rw [← wide] at obj
  obtain ⟨u,typed,vu⟩ := type_is s
  have one : (decide (u ∈ (Array.to_slice check_literal_target.LITERALS).val) = true) ↔ literal s := by
    have : (Array.to_slice check_literal_target.LITERALS).val = [2#u32,3#u32,4#u32,14#u32] := by
      rw [Array.val_to_slice,check_literal_target.LITERALS]; rfl
    rw [decide_eq_true_iff,this,literal,← vu]
    simp only [List.mem_cons,List.not_mem_nil,or_false,UScalar.eq_equiv]
    rfl
  obtain ⟨va,_,la⟩ := WideInts.nat64 s.addr
  obtain ⟨vs,_,ls⟩ := WideInts.nat64 s.size
  obtain ⟨e,sum,sum',ve⟩ := WideInts.plus _ _ va vs (by omega)
  have before : t < core.convert.num.FromI128U64.from s.addr ↔ t.val < s.addr.val := by rw [IScalar.lt_equiv,va]
  have after : t > e ↔ (s.addr.val : Int) + s.size.val < t.val := by rw [gt_iff_lt,IScalar.lt_equiv,ve]
  have step : check_literal_target T.objects o rel t = if literal s ∧ (t.val < s.addr.val ∨ (s.addr.val : Int) + s.size.val < t.val)
      then ok (.Err ()) else ok (.Ok ()) := by
    simp only [check_literal_target,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,extern,num,ord,bald_macho_ids.InputSectionId.index,
      core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,found,wide,typed,contains,lift,one,before,sum,sum',after,
      Bool.false_eq_true,ite_false]
    by_cases lit : literal s
    · by_cases low : t.val < s.addr.val
      · simp only [lit,low,true_and,true_or,ite_true]
        repeat first | rfl | refine glue _ _ ?_
      · by_cases high : (s.addr.val : Int) + s.size.val < t.val
        · simp only [lit,low,high,true_and,false_or,ite_true,ite_false]
          repeat first | rfl | refine glue _ _ ?_
        · simp only [lit,low,high,true_and,false_or,ite_true,ite_false]
    · simp only [lit,false_and,ite_false]
  rw [step]
  split
  · rename_i bad
    refine ⟨_,rfl,iff_of_false (by simp) fun h => ?_⟩
    have := h bad.1; omega
  · rename_i good
    refine ⟨_,rfl,iff_of_true rfl fun lit => ?_⟩
    have := not_and.mp good lit; omega

/-- Whether an offset stays in the symbol's own part of the file. Its end belongs to it, except in strings. -/
theorem within_is (s : Sect) (t : Std.U64) :
    ∃ b, liveness.within_own_atom s t = ok b ∧
      (b = true ↔ s.addr.val ≤ t.val ∧ (t.val < s.addr.val + s.size.val ∨ t.val = s.addr.val + s.size.val ∧ s.flags.val % 256 ≠ 2)) := by
  simp only [liveness.within_own_atom]
  by_cases after : s.addr.val ≤ t.val
  · obtain ⟨d,run,wraps,vd⟩ := Straight.minus64 t s.addr after
    obtain ⟨u,typed,vu⟩ := type_is s
    have strings : (u != bald_macho_types.S_CSTRING_LITERALS) = true ↔ s.flags.val % 256 ≠ 2 := by
      rw [bne_iff_ne,ne_eq,UScalar.eq_equiv,vu,bald_macho_types.S_CSTRING_LITERALS]; rfl
    have starts : t ≥ s.addr := by rw [ge_iff_le,UScalar.le_equiv]; exact after
    have less : d < s.size ↔ t.val < s.addr.val + s.size.val := by rw [UScalar.lt_equiv]; omega
    have equal : d = s.size ↔ t.val = s.addr.val + s.size.val := by rw [UScalar.eq_equiv]; omega
    by_cases inside : t.val < s.addr.val + s.size.val
    · exact ⟨true,by simp only [starts,run,lift,wraps,less.mpr inside,bind_ok,ite_true],by simp [after,inside]⟩
    · by_cases last : t.val = s.addr.val + s.size.val
      · refine ⟨u != bald_macho_types.S_CSTRING_LITERALS,
          by simp only [starts,run,lift,wraps,mt less.mp inside,equal.mpr last,typed,lt_irrefl s.size,bind_ok,ite_true,ite_false],?_⟩
        rw [strings]; simp [last]
      · exact ⟨false,by simp only [starts,run,lift,wraps,mt less.mp inside,mt equal.mp last,bind_ok,ite_true,ite_false],
          by simp [inside,last]⟩
  · refine ⟨false,?_,by simp [after]⟩
    simp [after]

/-! ### Differences -/

/-- In unwind records the first end is the file's own copy. -/
theorem ends_symbols {T : RelocTargetContext} {o : bald_macho_ids.ObjectId} {sec : Sect} {from_ to_ : Info} {uf ut input : Std.U64}
    (second : reloc_target T o from_ = ok (.Ok uf)) (start : section_in_addr T.objects o from_ = ok input)
    (first : (if sec.sectname = toStr "__eh_frame" then own_reloc_target T o to_ else reloc_target T o to_) = ok (.Ok ut)) :
    difference_ends T o sec from_ to_ = ok (.Ok ⟨ut,uf,input⟩) := by
  split at first <;> rename_i eh <;>
    simp [difference_ends,second,start,first,core.result.Result.Insts.CoreOpsTry.branch,bald_macho_input.MachoSection.is_section,
      bald_macho_types.SectionKind.name,bald_macho_section_name.SectionName.Insts.CoreCmpPartialEqShared0Str.eq,eh]

#print axioms finals
#print axioms symbol_is
#print axioms own_is
#print axioms section_is
#print axioms start_is
#print axioms literal_is
#print axioms within_is
#print axioms ends_symbols

end MachoTargets
