import MachoPointerNeeds
import MachoLinkBaldPointers

/-! The rows that Bald makes for pointers, as orders to dyld. -/
open Aeneas Aeneas.Std Result bald_macho_link_util
open PartialLoop ParFold
open MachoPointerFound MachoPointerSpots
open MachoPointerNeeds (record nameOf rowOf Named Needs need_section need_symbol)
open MachoLink.Bald (Selected Sense Order orderBy)
open MachoOctets (octets)
namespace MachoPointerRows
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The field that a row is for. -/
def At (input : PointerInputs) (z : Nat) : MachoPointerFound.Row → Prop
  | .slide r => spot input.data_segments.val input.text_segment_index.val r.seg.val r.seg_off.val = some z
  | .bind r => spot input.data_segments.val input.text_segment_index.val r.bind.seg.val r.bind.seg_off.val = some z
  | .share r => spot input.data_segments.val input.text_segment_index.val r.seg.val r.seg_off.val = some z

def textOf (v : alloc.vec.Vec Std.U8) : String := MachoLink.Image.letters (octets v.val)

/-- The order that a row stands for. -/
def asOrder : MachoPointerFound.Row → Order
  | .slide _ => .slide
  | .bind r => .bind (textOf r.bind.name) r.bind.addend.val
  | .share r => .share (textOf r.name) r.addend.val

/-- What a relocation of the object refers to. -/
def Target (input : PointerInputs) (x : Selected) (shared : String → Bool) (final : String → String) (o : Std.Usize) (obj : bald_macho_input.MachoObject)
    (r : bald_macho_types.RelocationInfo) : Option MachoLink.Read.Row → Prop
  | none => (record r).external = false
  | some row => (record r).external = true ∧ ∃ k y s, bald_macho_types.RelocationInfo.symbolnum r = ok k ∧ Named input x shared final o k obj y s ∧
      row = rowOf s y

private theorem copied {s : Slice Std.U8} {v : alloc.vec.Vec Std.U8} (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v) : v.val = s.val := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s fun _ _ => rfl)
  rw [← same (run.symm.trans h),is]; rfl

/-- What a need says of the order. -/
def Asked (input : PointerInputs) (x : Selected) (shared : String → Bool) (final : String → String) (o : Std.Usize) (obj : bald_macho_input.MachoObject)
    (reloc : bald_macho_types.RelocationInfo) (target : Option MachoLink.Read.Row) (addend : Int) : Need → Prop
  | .Constant => orderBy x shared final target addend = none
  | .Import n _ => ∃ row c, target = some row ∧ orderBy x shared final target addend = some (.bind (final row.name) addend) ∧
      bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index input.names n = ok c ∧ nameOf c = final row.name
  | .Shared => (∃ k y s, target = some (rowOf s y) ∧ bald_macho_types.RelocationInfo.symbolnum reloc = ok k ∧ Named input x shared final o k obj y s ∧
      orderBy x shared final target addend = some (.share (nameOf s) addend)) ∧ ∀ row g, target = some row → x.names row.name ≠ some (.import_ g)
  | .Own => orderBy x shared final target addend = some .slide ∧ ∀ row g, target = some row → row.external = true → x.names row.name ≠ some (.import_ g)

theorem asked_is {input : PointerInputs} {x : Selected} {shared : String → Bool} {final : String → String} {o : Std.Usize} {obj}
    {reloc : bald_macho_types.RelocationInfo} {target} (names : Target input x shared final o obj reloc target) (addend : Int) {asks}
    (needs : need input o reloc = ok asks) : Asked input x shared final o obj reloc target addend asks := by
  cases target with
  | none => rw [need_section names needs]; exact ⟨rfl,by simp⟩
  | some row =>
    obtain ⟨ext,k,y,s,num,named,rfl⟩ := names
    have := need_symbol named ext num needs
    cases asks with
    | Constant =>
      simp only [Needs] at this
      cases e : (rowOf s y).external with
      | true =>
        rw [e,ite_eq_left rfl] at this
        obtain ⟨v,is⟩ := this
        simp [Asked,orderBy,e,is]
      | false => simp_all [Asked,orderBy]
    | Import n g =>
      obtain ⟨e,⟨g,is⟩,_,c,at_,called⟩ := this
      exact ⟨_,c,rfl,by simp [orderBy,e,is],at_,called⟩
    | Shared =>
      obtain ⟨e,no,none_,share⟩ := this
      refine ⟨⟨k,y,s,rfl,num,named,?_⟩,by rintro _ g ⟨⟩; exact none_ g⟩
      show orderBy x shared final (some (rowOf s y)) addend = some (.share (rowOf s y).name addend)
      simp only [orderBy,e,ite_true,share]
    | Own =>
      simp only [Needs] at this
      cases e : (rowOf s y).external with
      | true =>
        rw [e,ite_eq_left rfl] at this
        obtain ⟨no,none_,share⟩ := this
        refine ⟨?_,by rintro _ g ⟨⟩ _; exact none_ g⟩
        simp only [orderBy,e,ite_true,share]
        split <;> simp_all
      | false =>
        rw [e] at this
        refine ⟨by simp_all [orderBy],by rintro _ g ⟨⟩ h; rw [e] at h; cases h⟩

/-- What the row for a pointer at `z` is, by its order. There is none for a number, or if the pointer isn't among the data. -/
def Fits (input : PointerInputs) (z : Nat) (r : Option MachoPointerFound.Row) : Option Order → Prop
  | none => r = none
  | some order => (r = none ∧ ¬ Inside input.data_segments.val z) ∨ ∃ q, r = some q ∧ At input z q ∧ asOrder q = order

theorem address_is {start address : Std.U64} {n : Std.I32} (room : start.val+n.val.toNat < 2^64) (positive : 0 ≤ n.val)
    (sum : Sum start (IScalar.hcast .U64 n) address) : address.val = start.val+n.val.toNat := by
  have cast : (IScalar.hcast .U64 n : Std.U64).val = n.val.toNat := by
    have small : n.val < 2^31 := by have := n.hBounds; scalar_tac
    rw [IScalar.hcast_val_eq]
    show (n.val % 2^64).toNat = _
    rw [Int.emod_eq_of_lt positive (by omega)]
  rw [sum.val (by rw [cast]; exact room),cast]

/-- A row is for the field of its pointer. -/
theorem makes_at {input : PointerInputs} (laid : Laid input) {o : Std.Usize} {obj sec} {start : Std.U64} {p : bald_macho_read.pairs.PairedRelocation} {q}
    (makes : Makes input o obj sec start p (some q)) (room : start.val+p.reloc.r_address.val.toNat < 2^64) (positive : 0 ≤ p.reloc.r_address.val) :
    At input (start.val+p.reloc.r_address.val.toNat) q := by
  obtain ⟨asks,still,_,_,rest⟩ := makes
  cases still with
  | true => cases rest
  | false =>
    obtain ⟨signing,address,narrow,place,_,sum,_,spotted,rest⟩ := rest
    obtain ⟨_,_,at_⟩ := spot_is laid spotted
    rw [address_is room positive sum] at at_
    cases place with
    | none => cases rest
    | some place =>
      cases asks with
      | Constant => cases rest
      | Own => cases rest; exact at_
      | Import n g => obtain ⟨_,_,_,_,_,_,_,_,is⟩ := rest; cases is; exact at_
      | Shared => obtain ⟨_,_,_,_,_,_,_,_,_,_,is⟩ := rest; cases is; exact at_

/-- **The row for a pointer is what its target asks for.** -/
theorem row_right {input : PointerInputs} (laid : Laid input) {x : Selected} {shared : String → Bool} {final : String → String} {o : Std.Usize} {obj sec}
    {start : Std.U64} {p : bald_macho_read.pairs.PairedRelocation} {r} (makes : Makes input o obj sec start p r) {target}
    (names : Target input x shared final o obj p.reloc target) {addend : Int}
    (arch : obj.cputype ≠ bald_macho_types.CPU_TYPE_ARM) (pie : input.no_pie = false)
    (adds : ∀ signing a, auth_and_addend obj sec p.reloc = ok (.Ok signing) → bind_addend obj sec p signing = ok (.Ok a) → a.val = addend)
    (room : start.val+p.reloc.r_address.val.toNat < 2^64) (positive : 0 ≤ p.reloc.r_address.val)
    (descriptor : holds_descriptors sec = ok true → ∃ row g, target = some row ∧ row.external = true ∧ x.names row.name = some (.import_ g)) :
    Fits input (start.val+p.reloc.r_address.val.toNat) r (orderBy x shared final target addend) := by
  obtain ⟨asks,still,needs,rests,rest⟩ := makes
  have order := asked_is names addend needs
  have no_descriptor (none_ : ∀ row g, target = some row → row.external = true → x.names row.name ≠ some (.import_ g)) : holds_descriptors sec ≠ ok true := by
    intro h
    obtain ⟨row,g,is,ext,names⟩ := descriptor h
    exact none_ row g is ext names
  cases still with
  | true =>
    simp only [ite_true] at rest
    subst rest
    cases asks with
    | Constant => rw [show orderBy x shared final target addend = none from order]; rfl
    | Import n g => cases same rests
    | Shared => exact absurd rests (no_descriptor fun row g is _ => order.2 row g is)
    | Own =>
      unfold stays at rests
      simp only [pie,Bool.false_eq_true,ite_false] at rests
      exact absurd rests (no_descriptor order.2)
  | false =>
    obtain ⟨signing,address,narrow,place,signed,sum,_,spotted,rest⟩ := rest
    have z := address_is room positive sum
    obtain ⟨_,_,at_⟩ := spot_is laid spotted
    rw [z] at at_
    cases place with
    | none =>
      simp only at rest
      subst rest
      cases o : orderBy x shared final target addend with
      | none => rfl
      | some _ => exact .inl ⟨rfl,at_⟩
    | some place =>
      cases asks with
      | Constant => cases same rests
      | Own =>
        rw [order.1]
        exact .inr ⟨_,rest,at_,rfl⟩
      | Import n g =>
        obtain ⟨row,c,_,is,index,called⟩ := order
        obtain ⟨a,c',text,weak,added,index',copy,_,rfl⟩ := rest
        rw [index] at index'
        cases same index'
        rw [is]
        refine .inr ⟨_,rfl,at_,?_⟩
        simp only [asOrder,textOf,copied copy,adds _ _ signed added]
        rw [← called]; rfl
      | Shared =>
        obtain ⟨⟨k,y,s,_,num,named,is⟩,_⟩ := order
        obtain ⟨a,y',c,text,last,added,index,called,copy,thumb,rfl⟩ := rest
        obtain rfl : y = y' := by
          rw [num,bind_ok] at index
          have at' := got _ (by simpa only [bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.SymbolId.index,bind_ok] using index)
          have w : (UScalar.cast .Usize k : Std.Usize).val = k.val := by rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac
          rw [w,named.symbol] at at'
          exact Option.some.inj at'
        obtain rfl := same (named.called.symm.trans called)
        have last_ : last = a := by
          unfold without_thumb at thumb
          simp only [arch,decide_false,ite_false,bind_ok,Bool.false_eq_true] at thumb
          exact (same thumb).symm
        subst last_
        rw [is]
        refine .inr ⟨_,rfl,at_,?_⟩
        simp only [asOrder,textOf,copied copy,adds _ _ signed added]
        rfl
#print axioms row_right

/-- A row by name has what the tables say of the name. -/
def Imported (input : PointerInputs) (r : NamedBind) : Prop := ∃ n c,
  bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index input.names n = ok c ∧ textOf r.bind.name = nameOf c ∧
    bald_macho_name_map.NameMap.get input.imports n = ok (some r.bind.dylib_ordinal) ∧ bald_macho_name_map.NameSet.contains input.weak_imports n = ok r.bind.weak

theorem imported_is {input : PointerInputs} {x : Selected} {shared : String → Bool} {final : String → String} {o : Std.Usize} {obj sec}
    {start : Std.U64} {p : bald_macho_read.pairs.PairedRelocation} {r} (makes : Makes input o obj sec start p (some (.bind r))) {target}
    (names : Target input x shared final o obj p.reloc target) : Imported input r := by
  obtain ⟨asks,still,needs,_,rest⟩ := makes
  cases still with
  | true => cases rest
  | false =>
    obtain ⟨signing,address,narrow,place,_,_,_,_,rest⟩ := rest
    cases place with
    | none => cases rest
    | some place =>
      cases asks with
      | Constant => cases rest
      | Own => cases rest
      | Shared => obtain ⟨_,_,_,_,_,_,_,_,_,_,is⟩ := rest; cases is
      | Import n g =>
        obtain ⟨_,c,text,weak,_,index,copy,marked,is⟩ := rest
        cases is
        cases target with
        | none => cases need_section names needs
        | some row =>
          obtain ⟨ext,k,y,s,num,named,rfl⟩ := names
          obtain ⟨_,_,get,_⟩ := need_symbol named ext num needs
          exact ⟨n,c,index,by simp only [textOf,copied copy]; rfl,get,marked⟩
#print axioms imported_is
end MachoPointerRows
