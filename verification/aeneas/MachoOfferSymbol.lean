import Straight
import MachoOctets
import ParPicks
import MachoExports
import MachoLinkExported

/-! What Bald exports for one symbol, in the words of `MachoLinkExported`. -/
open Aeneas Aeneas.Std Result bald_macho_exports
open MachoLink (ExportTarget)
open MachoLink.Bald (Offering Selected)
open MachoLink.Read (Row)
open MachoOctets (octets)
open PartialLoop (bound)
open ParFold (same)
namespace MachoOfferSymbol
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

abbrev Entry := bald_macho_types.Nlist64

def nameOf (s : Slice Std.U8) : String := MachoLink.Image.letters (octets s.val)

/-- A row of a symbol table. -/
def rowOf (s : Slice Std.U8) (y : Entry) : Row := ⟨nameOf s,y.n_type.val,y.n_sect.val,y.n_desc.val,y.n_value.val,none⟩

/-- What dyld finds for an export that isn't passed on: the trie has offsets from the header. -/
def seen (base : Nat) (e : bald_macho_dyld.Export) : MachoLink.Export :=
  ⟨nameOf e.name,match e.kind with
    | .Regular => .regular (base+e.addr.val)
    | .Absolute => .absolute e.addr.val
    | .ThreadLocal => .threadLocal (base+e.addr.val),e.weak⟩

private theorem same_ {t} (x y : UScalar t) : (x != y) = (x.val != y.val) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,UScalar.eq_equiv]

theorem stab_is (s) (y : Entry) : bald_macho_types.Nlist64.is_stab y = ok (rowOf s y).stab := by
  simp only [bald_macho_types.Nlist64.is_stab,lift,bind_ok,Row.stab,rowOf,same_,UScalar.val_and,bald_macho_types.N_STAB]
  rfl
theorem ext_is (s) (y : Entry) : bald_macho_types.Nlist64.is_ext y = ok (rowOf s y).external := by
  simp only [bald_macho_types.Nlist64.is_ext,lift,bind_ok,Row.external,rowOf,same_,UScalar.val_and,bald_macho_types.N_EXT]
  rfl
theorem hides_is (s) (y : Entry) : bald_macho_types.Nlist64.is_private_ext y = ok (rowOf s y).hides := by
  simp only [bald_macho_types.Nlist64.is_private_ext,lift,bind_ok,Row.hides,rowOf,same_,UScalar.val_and,bald_macho_types.N_PEXT]
  rfl
theorem absolute_is (s) (y : Entry) : bald_macho_types.Nlist64.is_absolute y = ok (decide ((rowOf s y).kind = 2)) := by
  simp only [bald_macho_types.Nlist64.is_absolute,bald_macho_types.Nlist64.n_type_field,lift,bind_ok,Row.kind,rowOf,UScalar.eq_equiv,UScalar.val_and,
    bald_macho_types.N_TYPE,bald_macho_types.N_ABS]
  rfl
theorem defined_is (s) (y : Entry) : bald_macho_types.Nlist64.is_defined_sect y = ok (decide ((rowOf s y).kind = 0xe)) := by
  simp only [bald_macho_types.Nlist64.is_defined_sect,bald_macho_types.Nlist64.n_type_field,lift,bind_ok,Row.kind,rowOf,UScalar.eq_equiv,UScalar.val_and,
    bald_macho_types.N_TYPE,bald_macho_types.N_SECT]
  rfl
theorem weak_is (s) (y : Entry) : bald_macho_types.Nlist64.is_weak_def y = ok (rowOf s y).weak := by
  simp only [bald_macho_types.Nlist64.is_weak_def,defined_is s,bind_ok,lift]
  by_cases kind : (rowOf s y).kind = 0xe
  · simp only [kind,decide_true,ite_true,Row.weak,beq_self_eq_true,Bool.true_and,same_,UScalar.val_and,bald_macho_types.N_WEAK_DEF]
    rfl
  · have : ((rowOf s y).kind == 0xe) = false := by simpa using kind
    simp only [Row.weak,this,kind,decide_false,Bool.false_eq_true,ite_false,Bool.false_and]
/-- The address that layout gives to `value` in a section that starts at `start` in the object. None if it doesn't fit. -/
def placed (out offset start value base : Nat) : Option Nat :=
  let a := out+offset+(value-start)
  if out+offset < 2^64 ∧ start ≤ value ∧ a < 2^64 ∧ base ≤ a then some a else none

/-- What a definition in Bald's table stands for. -/
def senseOf (called : String) : bald_macho_core.Def → MachoLink.Bald.Sense
  | .Section o _ v => .place o.val v.val
  | .Common _ => .common called
  | .Absolute v => .number v.val

/-- What Bald's tables have for symbol `k` of object `o`, whose entry is `y`. -/
structure Known (input : ExportInputs) (t : Offering) (x : Selected) (o k : Std.Usize) (obj : bald_macho_input.MachoObject) (y : Entry)
    (s : Slice Std.U8) : Prop where
  object : input.objects.val[o.val]? = some obj
  symbol : obj.symbols.val[k.val]? = some y
  called : bald_macho_input.MachoObject.sym_name obj y = ok s
  /-- No 32-bit ARM, where an address also says how code is encoded. -/
  arch : obj.cputype ≠ bald_macho_types.CPU_TYPE_ARM
  /-- The name's number leads to its definition. Only names that others may see have one. -/
  definition : (rowOf s y).stab = false → (rowOf s y).external = true → ∃ i n d, bald_macho_ids.InputSymbolId.from_indices_unchecked o k = ok i ∧ bald_macho_names.ObjectNames.get input.object_names i = ok n ∧
    bald_macho_name_map.NameMap.get input.globals n = ok d ∧ bald_macho_name_map.NameMap.contains_key input.globals n = ok d.isSome ∧
    bald_macho_name_map.NameSet.contains input.hidden_weak n = ok (t.hidden (nameOf s)) ∧
    (match d with
      | some d => x.names (nameOf s) = some (senseOf (nameOf s) d) ∧ ((rowOf s y).kind = 2 → x.defines (nameOf s) = true) ∧
          ∀ a q v, d = .Section a q v → a.val = o.val → v = y.n_value → obj.sym_sect.val[k.val]? = some q
      | none => x.defines (nameOf s) = false)
  /-- A symbol in a section goes where that is put. -/
  place : (rowOf s y).kind = 0xe → ∃ (q : bald_macho_ids.InputSectionId), ∃ sec a p, obj.sym_sect.val[k.val]? = some q ∧ obj.sections.val[q.val]? = some sec ∧
    bald_macho_ids.AtomId.from_indices_unchecked o (UScalar.cast .Usize q) = ok a ∧ bald_macho_core.MachoPlacements.get input.placements a = ok p ∧
    match p with
      | none => t.own o.val k.val = none
      | some p => ∃ out, input.sections.val[p.out_sec.val]? = some out ∧
          t.own o.val k.val = placed out.addr.val p.offset.val sec.addr.val y.n_value.val input.base.val ∧ t.thread o.val k.val = decide (out.flags.val%256 = 0x13)

variable {input : ExportInputs} {t : Offering} {x : Selected} {o k : Std.Usize} {obj : bald_macho_input.MachoObject} {y : Entry}
  {s : Slice Std.U8}

theorem at_slice {α : Type} {l : Slice α} {i : Std.Usize} {x : α} (h : l.val[i.val]? = some x) : Slice.index_usize l i = ok x := by
  simp only [Slice.index_usize,Slice.getElem?_Usize_eq,h]

theorem at_vec {α : Type} {l : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : l.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) l i = ok x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,core.slice.index.SliceIndexUsizeSlice,Slice.index_usize]
  rw [show l.slice[i]? = some x from h]

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac

private theorem sum (a b : Std.U64) : (∃ c, U64.checked_add a b = some c ∧ c.val = a.val+b.val ∧ a.val+b.val < 2^64) ∨
    U64.checked_add a b = none ∧ 2^64 ≤ a.val+b.val := by
  have := U64.checked_add_bv_spec a b
  cases e : U64.checked_add a b with
  | none => rw [e] at this; simp only at this; exact .inr ⟨rfl,by scalar_tac⟩
  | some c => rw [e] at this; exact .inl ⟨c,rfl,this.2.1,by scalar_tac⟩

private theorem difference (a b : Std.U64) : (∃ c, U64.checked_sub a b = some c ∧ c.val = a.val-b.val ∧ b.val ≤ a.val) ∨
    U64.checked_sub a b = none ∧ a.val < b.val := by
  have := U64.checked_sub_bv_spec a b
  cases e : U64.checked_sub a b with
  | none => rw [e] at this; simp only at this; exact .inr ⟨rfl,by scalar_tac⟩
  | some c => rw [e] at this; exact .inl ⟨c,rfl,this.2.1,by scalar_tac⟩

theorem section_shown (h : Known input t x o k obj y s) (kind : (rowOf s y).kind = 0xe) :
    ∃ r, section_export input o k s = ok r ∧ r.map (seen input.base.val) = (t.meant o.val k.val (rowOf s y)).map (fun m => ⟨nameOf s,m.1,m.2⟩) ∧
      ∀ e ∈ r, e.reexport = none := by
  obtain ⟨q,sec,a,p,sect,there,id,get,rest⟩ := h.place kind
  have two : (rowOf s y).kind ≠ 2 := by omega
  unfold section_export
  simp only [at_slice h.object,at_vec h.symbol,at_vec sect,bind_ok,bald_macho_ids.InputSectionId.index,lift,id,get,core.option.Try.branch]
  cases p with
  | none =>
    simp only [bind_ok]
    refine ⟨none,rfl,?_,by simp⟩
    simp only at rest
    simp [Offering.meant,two,kind,rest]
  | some p =>
    obtain ⟨out,sections,own,thread⟩ := rest
    rw [← wide] at sections there
    simp only [at_vec there,bald_macho_ids.OutputSectionId.index,bind_ok,lift,at_slice sections]
    have gone : t.own o.val k.val = none → (t.meant o.val k.val (rowOf s y)).map (fun m => (⟨nameOf s,m.1,m.2⟩ : MachoLink.Export)) = none := fun e => by
      simp [Offering.meant,two,kind,e]
    rcases sum out.addr p.offset with ⟨a1,e1,v1,_⟩ | ⟨e1,v1⟩ <;> simp only [e1,bind_ok]
    swap
    · exact ⟨none,rfl,(gone (by rw [own]; unfold placed; rw [ite_eq_right (by omega)])).symm ▸ rfl,by simp⟩
    rcases difference y.n_value sec.addr with ⟨a2,e2,v2,_⟩ | ⟨e2,v2⟩ <;> simp only [e2,bind_ok]
    swap
    · exact ⟨none,rfl,(gone (by rw [own]; unfold placed; rw [ite_eq_right (by omega)])).symm ▸ rfl,by simp⟩
    rcases sum a1 a2 with ⟨a3,e3,v3,_⟩ | ⟨e3,v3⟩ <;> simp only [e3,bind_ok]
    swap
    · exact ⟨none,rfl,(gone (by rw [own]; unfold placed; rw [ite_eq_right (by omega)])).symm ▸ rfl,by simp⟩
    rcases difference a3 input.base with ⟨a4,e4,v4,_⟩ | ⟨e4,v4⟩ <;> simp only [e4,bind_ok]
    swap
    · exact ⟨none,rfl,(gone (by rw [own]; unfold placed; rw [ite_eq_right (by omega)])).symm ▸ rfl,by simp⟩
    have own : t.own o.val k.val = some (input.base.val+a4.val) := by
      rw [own]; unfold placed
      rw [ite_eq_left (by omega)]
      exact congrArg some (by omega)
    simp only [h.arch,decide_false,ite_false,bind_ok,weak_is s]
    have no_bit : a4 ||| core.convert.num.FromU64Bool.from false = a4 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_or]
      exact Nat.or_zero _
    have type : (out.flags &&& bald_macho_types.SECTION_TYPE = bald_macho_types.S_THREAD_LOCAL_VARIABLES) ↔ out.flags.val%256 = 0x13 := by
      rw [UScalar.eq_equiv,UScalar.val_and]
      have mask : bald_macho_types.SECTION_TYPE.val = 2^8-1 := by unfold bald_macho_types.SECTION_TYPE; rfl
      have thread : bald_macho_types.S_THREAD_LOCAL_VARIABLES.val = 0x13 := by unfold bald_macho_types.S_THREAD_LOCAL_VARIABLES; rfl
      rw [mask,thread,Nat.and_two_pow_sub_one_eq_mod]
    simp only [no_bit,type]
    have meant : t.meant o.val k.val (rowOf s y) =
        some (if out.flags.val%256 = 0x13 then .threadLocal (input.base.val+a4.val) else .regular (input.base.val+a4.val),(rowOf s y).weak) := by
      simp [Offering.meant,two,kind,own,thread]
    rw [meant]
    by_cases tls : out.flags.val%256 = 0x13
    · simp only [tls,ite_true]
      exact ⟨_,rfl,rfl,by simp⟩
    · simp only [tls,ite_false]
      exact ⟨_,rfl,rfl,by simp⟩

/-- What `kept` leaves of an export. -/
def Leaves (kept : Kept) (whole r : Option bald_macho_dyld.Export) : Prop :=
  (∀ e, r = some e → whole = some e) ∧ ∀ e, whole = some e → r = some e ∨ kept.keeps e = ok false

/-- **What Bald exports for a symbol** is what `Offering` says of its row, if it is `kept`. -/
theorem symbol_shown (h : Known input t x o k obj y s) {kept : Kept} {r} (run : symbol_export input obj y o k kept = ok r) :
    ∃ whole, (∀ e ∈ whole, e.reexport = none) ∧ whole.map (seen input.base.val) = (if t.shows x o.val (rowOf s y) then
      (t.meant o.val k.val (rowOf s y)).map (fun m => ⟨nameOf s,m.1,m.2⟩) else none) ∧ Leaves kept whole r := by
  have nothing (is : (none : Option bald_macho_dyld.Export) = r) (no : (if t.shows x o.val (rowOf s y) then
      (t.meant o.val k.val (rowOf s y)).map (fun m => (⟨nameOf s,m.1,m.2⟩ : MachoLink.Export)) else none) = none) :
      ∃ whole, (∀ e ∈ whole, e.reexport = none) ∧ whole.map (seen input.base.val) = (if t.shows x o.val (rowOf s y) then
        (t.meant o.val k.val (rowOf s y)).map (fun m => ⟨nameOf s,m.1,m.2⟩) else none) ∧ Leaves kept whole r := by
    subst is
    exact ⟨none,by simp,by rw [no]; rfl,by simp [Leaves]⟩
  unfold symbol_export at run
  simp only [bind_ok,stab_is s,ext_is s,hides_is s,weak_is s,absolute_is s,defined_is s,h.called] at run
  cases stab : (rowOf s y).stab
  swap
  · simp only [stab,ite_true] at run
    exact nothing (same run) (by simp [Offering.shows,stab])
  cases ext : (rowOf s y).external
  · simp only [stab,ext,Bool.false_eq_true,ite_false] at run
    exact nothing (same run) (by simp [Offering.shows,stab,ext])
  simp only [stab,ext,Bool.false_eq_true,ite_false,ite_true] at run
  obtain ⟨i,n,d,id,num,get,has,hidden,means⟩ := h.definition stab ext
  simp only [id,num,get,has,hidden,bind_ok] at run
  -- A weak definition has to be the one in the table.
  have winner (tail : Result (Option bald_macho_dyld.Export)) (q : bald_macho_ids.InputSectionId) (sect : obj.sym_sect.val[k.val]? = some q) : (do
      let chosen ← match d with
        | none => ok false
        | some d => match d with
          | .Section a sect v => do
            let i ← bald_macho_ids.ObjectId.index a
            if i = o then do
              let b6 ← bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq sect q
              if b6 = true then if v = y.n_value then ok true else ok false else ok false
            else ok false
          | .Common _ => ok false
          | .Absolute _ => ok false
      if chosen = true then if t.hidden (nameOf s) = true then ok none else tail else ok none) =
      if x.names (nameOf s) == some (.place o.val y.n_value.val) && !t.hidden (nameOf s) then tail else ok none := by
    cases d with
    | none =>
      have : (x.names (nameOf s) == some (.place o.val y.n_value.val)) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        simp [Selected.defines,e] at means
      simp [this]
    | some d =>
      obtain ⟨names,_,same⟩ := means
      cases d with
      | Common a => simp [names,senseOf]
      | Absolute a => simp [names,senseOf]
      | «Section» a sect' v =>
        by_cases ob : a.val = o.val
        · have io : (UScalar.cast .Usize a : Std.Usize) = o := UScalar.eq_of_val_eq (by rw [wide]; exact ob)
          by_cases val : v = y.n_value
          · have : sect' = q := by
              have := same a sect' v rfl ob val
              rw [sect] at this
              exact (Option.some.inj this).symm
            subst this val
            simp only [bald_macho_ids.ObjectId.index,lift,bind_ok,io,ite_true,
              bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,decide_true,names,senseOf,ob,beq_self_eq_true,Bool.true_and]
            cases t.hidden (nameOf s) <;> simp
          · have other : (x.names (nameOf s) == some (.place o.val y.n_value.val)) = false := by
              rw [names,beq_eq_false_iff_ne]
              intro e
              simp only [senseOf,Option.some.injEq,MachoLink.Bald.Sense.place.injEq] at e
              exact val (UScalar.eq_of_val_eq e.2)
            simp only [bald_macho_ids.ObjectId.index,lift,bind_ok,io,ite_true,val,ite_false,other,
              bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,Bool.false_and,Bool.false_eq_true]
            cases decide (sect' = q) <;> simp
        · have io : (UScalar.cast .Usize a : Std.Usize) ≠ o := fun e => ob (by rw [← e,wide])
          have other : (x.names (nameOf s) == some (.place o.val y.n_value.val)) = false := by
            rw [names,beq_eq_false_iff_ne]
            intro e
            simp only [senseOf,Option.some.injEq,MachoLink.Bald.Sense.place.injEq] at e
            exact ob e.1
          simp [bald_macho_ids.ObjectId.index,lift,io,other]
  have kinds : (rowOf s y).name = nameOf s ∧ (rowOf s y).value = y.n_value.val := ⟨rfl,rfl⟩
  · by_cases abs : (rowOf s y).kind = 2
    · -- An absolute symbol, which is never weak.
      have weak : (rowOf s y).weak = false := by simp [Row.weak,abs]
      have known : d.isSome = x.defines (nameOf s) := by
        cases d with
        | none => exact means.symm
        | some d => exact (means.2.1 abs).symm
      have meant : t.meant o.val k.val (rowOf s y) = some (.absolute y.n_value.val,false) := by
        unfold Offering.meant
        rw [ite_eq_left abs]; rfl
      have shows : t.shows x o.val (rowOf s y) = (!(rowOf s y).hides && x.defines (nameOf s)) := by
        simp [Offering.shows,stab,ext,abs,weak,kinds]
      simp only [weak,abs,decide_true,ite_true,known,Bool.false_eq_true,ite_false] at run
      rw [shows,meant]
      cases hides : (rowOf s y).hides <;> cases defines : x.defines (nameOf s) <;>
        simp only [hides,defines,Bool.false_eq_true,ite_false,ite_true] at run <;> cases same run
      · exact ⟨none,by simp,by simp,by simp [Leaves]⟩
      · exact ⟨some ⟨s,y.n_value,false,.Absolute,none⟩,by rintro _ ⟨⟩; rfl,by simp [seen],by simp [Leaves]⟩
      · exact ⟨none,by simp,by simp,by simp [Leaves]⟩
      · exact ⟨none,by simp,by simp,by simp [Leaves]⟩
    · by_cases sect : (rowOf s y).kind = 0xe
      · obtain ⟨q,_,_,_,at_,_⟩ := h.place sect
        obtain ⟨whole,made,is,plain⟩ := section_shown h sect
        have shows : t.shows x o.val (rowOf s y) = (!((rowOf s y).hides && !(rowOf s y).weak) &&
            (!(rowOf s y).weak || x.names (nameOf s) == some (.place o.val y.n_value.val) && !t.hidden (nameOf s))) := by
          simp [Offering.shows,stab,ext,abs,kinds]
        have two : decide ((rowOf s y).kind = 2) = false := by simpa using abs
        have fourteen : decide ((rowOf s y).kind = 0xe) = true := by simpa using sect
        simp only [two,fourteen,ite_true,Bool.false_eq_true,ite_false,at_vec at_,bind_ok] at run
        -- The export of the section, less what isn't kept.
        have kept_ {T : Type} {c : T} {f : core.ops.function.FnOnce T bald_macho_dyld.Export Bool} (h : (do
            let o ← section_export input o k s
            core.option.Option.filter f o c) = ok r) (is_ : ∀ e, f.call_once c e = ok false → kept.keeps e = ok false) : Leaves kept whole r := by
          rw [made,bind_ok] at h
          obtain ⟨a,b⟩ := PartialPicks.filtered h
          exact ⟨a,fun e w => (b e w).imp_right (is_ e)⟩
        rw [shows]
        cases weak : (rowOf s y).weak with
        | false =>
          cases hides : (rowOf s y).hides with
          | false =>
            simp only [weak,hides,Bool.false_eq_true,ite_false,ite_true] at run
            exact ⟨whole,plain,by simpa using is,kept_ run fun _ h => h⟩
          | true =>
            simp only [weak,hides,Bool.false_eq_true,ite_false,ite_true] at run
            cases same run
            exact ⟨none,by simp,by simp,by simp [Leaves]⟩
        | true =>
          cases right : x.names (nameOf s) == some (.place o.val y.n_value.val) && !t.hidden (nameOf s) with
          | false =>
            cases hides : (rowOf s y).hides <;> simp only [weak,hides,Bool.false_eq_true,ite_false,ite_true] at run <;>
              (have run := (winner _ q at_).symm.trans run
               rw [right,ite_eq_right Bool.false_ne_true] at run
               cases same run
               exact ⟨none,by simp,by simp,by simp [Leaves]⟩)
          | true =>
            cases hides : (rowOf s y).hides <;> simp only [weak,hides,ite_true,Bool.false_eq_true,ite_false] at run <;>
              (have run := (winner _ q at_).symm.trans run
               rw [right,ite_eq_left rfl] at run
               exact ⟨whole,plain,by simpa using is,kept_ run fun _ h => h⟩)
      · refine nothing ?_ (by simp [Offering.meant,abs,sect])
        simp only [abs,sect,decide_false,Bool.false_eq_true,ite_false,ite_true] at run
        cases hides : (rowOf s y).hides <;> cases weak : (rowOf s y).weak <;> simp only [hides,weak,Bool.false_eq_true,ite_false,ite_true] at run <;> exact same run

#print axioms symbol_shown
end MachoOfferSymbol
