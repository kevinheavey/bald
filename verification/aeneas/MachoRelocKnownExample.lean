import MachoRelocExample
import MachoRelocPlaced
import MachoKnownTables

/-! What Bald knows about the example's link: `Known` can hold. -/
open Aeneas Aeneas.Std Result ControlFlow RunForward
open bald_macho_reloc hiding Site
open MachoLink (Section Symbol ObjectFile Fixup)
namespace MachoRelocKnownExample
open MachoTargets (Object Sect Entry Def Filed entry lookup type shared weak)
open MachoRelocLookups (targets Tidy)
open MachoRelocWorld MachoRelocExample

theorem nothing {α : Type} : Filed (MachoRelocExample.empty : bald_macho_name_map.NameMap α) := by
  have (α : Type) : (vec ([] : List α)).val = [] := Slice.from_val _ _
  constructor <;> intro _ _ h <;> simp [MachoRelocExample.empty,this] at h

theorem entries_ : context.globals.entries.val = [(1#u32,.Section 0#u32 0#u32 0#u64)] := Slice.from_val _ _
theorem slots_ : context.globals.slots.val = [0#u32,1#u32] := Slice.from_val _ _
theorem looks (id : bald_macho_names.NameId) : lookup (targets context) id = if id = 1#u32 then some (.Section 0#u32 0#u32 0#u64) else none := by
  unfold lookup entry
  rw [show (targets context).globals.entries.val = _ from entries_]
  by_cases h : id = 1#u32 <;> simp [h]
theorem stub_entries : context.imports.stub.entries.val = [(2#u32,0x10000c000#u64)] := Slice.from_val _ _
theorem stub_slots : context.imports.stub.slots.val = [0#u32,0#u32,1#u32] := Slice.from_val _ _

/-! ### The table of known addresses is right -/

open bald_macho_known_addresses (find_moves find_address UNKNOWN)
open MachoKnownTables (Filled Lies)

theorem blank_ : (18446744073709551615#u64 : Std.U64) = UNKNOWN := by unfold UNKNOWN; rfl

theorem moves : find_moves (slice [UNKNOWN,UNKNOWN,UNKNOWN,UNKNOWN]) object.sections.deref (slice places (by simp [places]; scalar_tac)) context.out_secs =
    ok (slice [0x100004000#u64,0x100004002#u64,0x100003ffe#u64,0x100007ff0#u64]) := by
  set_option maxRecDepth 100000 in
  forward [slice,vec,object,text,string1,string2,data,places,context,outs,bald_macho_types.S_THREAD_LOCAL_VARIABLES,bald_macho_types.SECTION_TYPE]

theorem context_objects : context.objects.val = [object] := Slice.from_val _ _
theorem single {o : bald_macho_ids.ObjectId} {x} (at_ : context.objects.val[o.val]? = some x) : o = 0#u32 ∧ x = object := by
  rw [show context.objects.val = [object] from Slice.from_val _ _] at at_
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  have : o.val = 0 := by simpa using lt
  exact ⟨UScalar.eq_of_val_eq this,by simpa [this] using is.symm⟩

def rows_ : Slice (Option bald_macho_core.Placement) := slice places (by simp [places]; scalar_tac)
def moved_ : Slice Std.U64 := slice [0x100004000#u64,0x100004002#u64,0x100003ffe#u64,0x100007ff0#u64]
theorem place_row : bald_ragged_table.RaggedTable.get context.placements.entries 0#usize = ok (some rows_) := by
  set_option maxRecDepth 100000 in
  forward [slice,context,places,vec,rows_]
theorem atom_row : bald_ragged_table.RaggedTable.get known_.atoms 0#usize = ok (some moved_) := by
  set_option maxRecDepth 100000 in
  forward [slice,known_,vec,moved_]
/-- There is no second row. -/
theorem outside {α : Type} {l : alloc.vec.Vec α} {o : bald_macho_ids.ObjectId} (h : 1 ≤ o.val) :
    bald_ragged_table.RaggedTable.get ⟨slice [0#usize,4#usize],l⟩ (UScalar.cast .Usize o) = ok none := by
  have count : bald_ragged_table.RaggedTable.row_count ⟨slice [0#usize,4#usize],l⟩ = ok 1#usize := by forward [slice,bald_ragged_table.RaggedTable.row_count]
  have high : ¬(UScalar.cast .Usize o : Std.Usize) < 1#usize := by
    rw [UScalar.lt_equiv,MachoTargets.wide]; exact Nat.not_lt.mpr h
  simp only [bald_ragged_table.RaggedTable.get,count,bind_ok,high,ite_false]
theorem zero : (UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (MachoTargets.wide _)

theorem different : (0x100004000#u64 = UNKNOWN) = False := by rw [← blank_]; decide
theorem main_found : find_address known_.atoms (slice []) (.Section 0#u32 0#u32 0#u64) = ok 0x100004000#u64 := by
  set_option maxRecDepth 100000 in
  forward [slice,known_,vec,different,core.option.Option.unwrap_or]

theorem filled_ : Filled known_ (targets context) (slice []) := by
  refine ⟨fun o x at_ => ?_,fun o h => outside (Nat.pos_of_ne_zero (by simpa [show (targets context).objects.val = [object] from context_objects] using h)),fun id a at_ known => ?_⟩
  · obtain ⟨rfl,rfl⟩ := single at_
    exact ⟨slice [UNKNOWN,UNKNOWN,UNKNOWN,UNKNOWN],moved_,rows_,fun m h => by simpa [slice,Slice.from_val] using h,zero ▸ place_row,moves,zero ▸ atom_row⟩
  · have names_ : known_.names.val = [18446744073709551615#u64,0x100004000#u64,18446744073709551615#u64] := Slice.from_val _ _
    rw [names_] at at_
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    have lt : id.val < 3 := lt
    rcases (show id.val = 0 ∨ id.val = 1 ∨ id.val = 2 by omega) with h | h | h <;> simp only [h] at is
    · subst is; exact absurd blank_ known
    · obtain rfl : id = 1#u32 := UScalar.eq_of_val_eq h
      subst is; exact ⟨_,looks _,main_found⟩
    · subst is; exact absurd blank_ known

theorem lies_ : Lies (targets context) := by
  have outs_ : (targets context).out_secs.val = outs := Slice.from_val _ _
  constructor
  · intro o ps got p mem
    by_cases first : o.val = 0
    · obtain rfl : o = 0#u32 := UScalar.eq_of_val_eq first
      rw [zero] at got
      cases Option.some.inj (Result.ok_injective (place_row.symm.trans got))
      rw [show rows_.val = places from Slice.from_val _ _] at mem
      rw [outs_]
      simp only [places,List.mem_cons,Option.some.injEq,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨_,rfl,by decide⟩
    · cases Result.ok_injective ((outside (by omega)).symm.trans got)
  · intro id o k v at_
    rw [looks] at at_
    split at at_
    · cases at_
      exact ⟨text,⟨object,by rw [show (targets context).objects.val = [object] from context_objects]; rfl,by rw [sections_]; rfl⟩,by decide,by decide⟩
    · cases at_

theorem tidy : Tidy context := by
  refine ⟨?_,?_,nothing,nothing,nothing,nothing,nothing,?_⟩
  · constructor
    · intro i e at_
      rw [entries_] at at_
      match i with
      | 0 => cases at_; exact ⟨1#u32,by rw [slots_]; rfl,rfl⟩
      | _+1 => cases at_
    · intro id s at_ some_
      rw [slots_] at at_
      rw [entries_]
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
      have lt : id.val < 2 := lt
      rcases (show id.val = 0 ∨ id.val = 1 by omega) with h | h <;> simp only [h] at is
      · subst is; exact absurd rfl some_
      · obtain rfl : id = 1#u32 := UScalar.eq_of_val_eq h
        subst is; exact ⟨_,rfl⟩
  · constructor
    · intro i e at_
      rw [stub_entries] at at_
      match i with
      | 0 => cases at_; exact ⟨1#u32,by rw [stub_slots]; rfl,rfl⟩
      | _+1 => cases at_
    · intro id s at_ some_
      rw [stub_slots] at at_
      rw [stub_entries]
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
      have lt : id.val < 3 := lt
      rcases (show id.val = 0 ∨ id.val = 1 ∨ id.val = 2 by omega) with h | h | h <;> simp only [h] at is
      · subst is; exact absurd rfl some_
      · subst is; exact absurd rfl some_
      · obtain rfl : id = 2#u32 := UScalar.eq_of_val_eq h
        subst is; exact ⟨_,rfl⟩
  · rintro K ⟨⟩; exact MachoKnownTables.tells filled_ lies_

theorem first_file {f o : Nat} (h : world.sel.object f = some o) : f = 0 ∧ o = 0 := by
  change (if f = 0 then some 0 else none) = some o at h
  split at h
  · cases h; exact ⟨‹_›,rfl⟩
  · cases h

theorem selected : world.sel.Fits world.l := by
  constructor
  · intro f g o hf hg
    rw [(first_file hf).1,(first_file hg).1]
  · intro f p hp no
    match f with
    | 0 => cases no
    | _+1 => cases hp
  · intro f o p hf hp
    obtain ⟨rfl,rfl⟩ := first_file hf
    cases hp
    refine ⟨3,by decide,fun i => ⟨fun lt => ⟨i,ite_eq_left lt⟩,fun ⟨k,is⟩ => ?_⟩,fun i s le hs => ?_⟩
    · change (if k < 3 then some k else none) = some i at is
      split at is
      · cases is; assumption
      · cases is
    · match i with
      | 0 | 1 | 2 => omega
      | _+3 => cases hs
  · intro f o p i s hf hp hs out _
    obtain ⟨rfl,rfl⟩ := first_file hf
    cases hp
    right
    match i with
    | 0 =>
      cases hs
      refine ⟨.place 0 0,rfl,0,0,rfl,?_⟩
      exact (congrArg _ named_main).trans home_main
    | 1 =>
      cases hs
      refine ⟨.import_ (.library 0),rfl,⟨.library 0,false,false⟩,?_,rfl⟩
      exact (congrArg _ named_f).trans home_f
    | 2 => cases hs; cases out
    | _+3 => cases hs

/-- The two symbols that are in a section. -/
theorem valid {o : bald_macho_ids.ObjectId} {q : bald_macho_ids.InputSectionId} {v : Std.U64} (h : Valid context o q v) :
    o = 0#u32 ∧ (q = 0#u32 ∧ v = 0#u64 ∨ q = 2#u32 ∧ v = 10#u64) := by
  obtain ⟨x,i,y,at_,hy,hq,seven,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := single at_
  rw [symbols_] at hy
  rw [show object.sym_sect.val = [0#u32,0#u32,2#u32] from Slice.from_val _ _] at hq
  refine ⟨rfl,?_⟩
  match i with
  | 0 => cases hy; cases hq; exact .inl ⟨rfl,rfl⟩
  | 1 => cases hy; exact absurd seven (by decide)
  | 2 => cases hy; cases hq; exact .inr ⟨rfl,rfl⟩
  | _+3 => cases hy

/-- No part is far from its piece. -/
theorem near {f k t i offset : Nat} (h : link.pieces.locate link.job.resolved f k t = some (i,offset)) : offset ≤ 8 := by
  have some_ {k : Nat} {s : Section} {as_ : Array MachoLink.Atom} {first : Nat} (n : MachoLink.Bald.Numbered link.pieces link.job.resolved 0 k s as_ first)
      (small : ∀ a ∈ as_, a.size ≤ 8) (h : link.pieces.locate link.job.resolved 0 k t = some (i,offset)) : offset ≤ 8 := by
    rw [MachoLink.Bald.locate_is n] at h
    split at h
    · cases h
    · obtain ⟨m,found,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a,at_,_,high⟩ := MachoLink.Read.atomAt_contains found
      rw [at_] at h
      cases h
      have := small a (Array.mem_of_getElem? at_)
      omega
  match f, k with
  | 0, 0 => exact some_ numbers0 (by simp [atoms,atom]) h
  | 0, 1 => exact some_ numbers1 (by simp [atoms,atom]) h
  | 0, 2 => exact some_ numbers2 (by simp [atoms,atom]) h
  | 0, _+3 => cases h
  | _+1, _ => cases h

theorem starts_ {q : bald_macho_ids.InputSectionId} (p : bald_macho_core.Placement) (out : bald_macho_core.OutSec) (lt : q.val < 4) (at_ : places[q.val]! = some p)
    (sect : outs[p.out_sec.val]? = some out) (low : out.addr.val+p.offset.val < 2^62) : MachoTargets.Went (targets context) 0#u32 q (out.addr.val+p.offset.val) :=
  ⟨p,out,(MachoRelocExample.placed q lt).trans (congrArg ok at_),(congrArg (·[p.out_sec.val]?) (Slice.from_val _ _)).trans sect,rfl,low⟩

theorem imported (id : bald_macho_names.NameId) : ∃ b, bald_macho_name_map.NameSet.contains context.imports.names id = ok b ∧ (b = true ↔ id = 2#u32) := by
  have words : context.imports.names.words.val = [4#u64] := Slice.from_val _ _
  obtain ⟨i,div,vi⟩ := UScalar.div_spec (UScalar.cast .Usize id : Std.Usize) (y := 64#usize) (by decide)
  obtain ⟨r,rem,vr⟩ := Straight.result (UScalar.rem_spec (UScalar.cast .Usize id : Std.Usize) (y := 64#usize) (by decide))
  rw [MachoTargets.wide] at vi vr
  change i.val = id.val/64 at vi
  change r.val = id.val%64 at vr
  simp only [bald_macho_name_map.NameSet.contains,bald_macho_names.NameId.index,bind_ok,div,core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,
    show (alloc.vec.Vec.deref context.imports.names.words).val = [4#u64] from words]
  by_cases first : i.val = 0
  · rw [first]
    simp only [List.getElem?_cons_zero,core.option.Option.is_some_and,
      bald_macho_name_map.NameSet.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U64Bool.call_once,rem,bind_ok,
      Shared0U64.Insts.CoreOpsBitShrUsizeU64.shr]
    obtain ⟨z,shift,-,vz⟩ := Straight.result (UScalar.ShiftRight_spec (4#u64 : Std.U64) r (by show _ < 64; omega))
    simp only [shift,bind_ok,lift]
    refine ⟨_,rfl,?_⟩
    have lt : id.val < 64 := by omega
    have bits : ∀ n < 64, ((4#64 : BitVec 64) >>> n) &&& 1#64 ≠ 0#64 ↔ n = 2 := by decide
    have := bits id.val lt
    have same : id = 2#u32 ↔ id.val = 2 := UScalar.eq_equiv ..
    rw [same,← this,bne_iff_ne,ne_eq,ne_eq,not_iff_not,show id.val = r.val by omega]
    obtain ⟨z⟩ := z
    cases vz
    exact ⟨fun h => congrArg UScalar.bv h,fun h => congrArg UScalar.mk h⟩
  · have : ([4#u64] : List Std.U64)[i.val]? = none := List.getElem?_eq_none (by simp; omega)
    rw [this]
    refine ⟨false,rfl,by simp,fun two => ?_⟩
    subst two
    exact absurd vi (by simpa using first)

/-- Which sections have the addresses of the two symbols. -/
theorem finds : link.pieces.locate link.job.resolved 0 0 0 = some (0,0) ∧ link.pieces.locate link.job.resolved 0 1 0 = none ∧
    link.pieces.locate link.job.resolved 0 2 0 = none ∧ link.pieces.locate link.job.resolved 0 0 10 = none ∧
      link.pieces.locate link.job.resolved 0 1 10 = some (2,0) ∧ link.pieces.locate link.job.resolved 0 2 10 = none := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> with_unfolding_all rfl

theorem tables : Tables context world := by
  constructor
  · exact tidy
  · exact selected
  · intro id
    rw [looks]
    by_cases one : id = 1#u32
    · subst one; exact ⟨.place 0 0,rfl,rfl,rfl⟩
    · rw [ite_eq_right one]
      intro h is
      by_cases two : id = 2#u32
      · subst two; cases is; exact .inl ⟨_,rfl⟩
      · by_cases zero : id = 0#u32
        · subst zero; cases is
        · exfalso
          have : world.text id = "" := by simp [world,zero,one,two]
          rw [this] at is
          cases is
  · intro id
    obtain ⟨b,run,is⟩ := imported id
    refine ⟨b,run,is.trans ⟨?_,?_⟩⟩
    · rintro rfl; exact ⟨_,rfl⟩
    · rintro ⟨origin,h⟩
      by_contra two
      by_cases one : id = 1#u32
      · subst one; cases h
      · by_cases zero : id = 0#u32
        · subst zero; cases h
        · have : world.text id = "" := by simp [world,zero,one,two]
          rw [this] at h
          cases h
  · intro id o q v at_
    rw [looks] at at_
    split at at_
    · cases at_
      exact ⟨object,0,main_,by rw [show context.objects.val = [object] from Slice.from_val _ _]; rfl,by rw [symbols_]; rfl,
        by rw [show object.sym_sect.val = [0#u32,0#u32,2#u32] from Slice.from_val _ _]; rfl,by decide,rfl⟩
    · cases at_
  · intro f o q v k i offset b hf is of_ at_
    obtain ⟨rfl,-⟩ := first_file hf
    obtain ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := valid is
    · match k with
      | 0 =>
        cases finds.1.symm.trans of_; cases at_
        exact ⟨text,_,⟨object,by rw [show (targets context).objects.val = [object] from context_objects]; rfl,by rw [sections_]; rfl⟩,
          starts_ (q := 0#u32) ⟨0#u32,0#u64⟩ _ (by decide) rfl rfl (by decide),by decide,by decide,rfl⟩
      | 1 => cases finds.2.1.symm.trans of_
      | 2 => cases finds.2.2.1.symm.trans of_
      | _+3 => cases of_
    · match k with
      | 0 => cases finds.2.2.2.1.symm.trans of_
      | 1 =>
        cases finds.2.2.2.2.1.symm.trans of_; cases at_
        exact ⟨string2,_,⟨object,by rw [show (targets context).objects.val = [object] from context_objects]; rfl,by rw [sections_]; rfl⟩,
          starts_ (q := 2#u32) ⟨1#u32,0#u64⟩ _ (by decide) rfl rfl (by decide),by decide,by decide,rfl⟩
      | 2 => cases finds.2.2.2.2.2.symm.trans of_
      | _+3 => cases of_
  · intro f o q v k i offset hf is of_
    obtain ⟨rfl,-⟩ := first_file hf
    have no : MachoLink.Bald.describes world.l (.inside 0 k v.val) = false := by
      match k with
      | 0 | 1 | 2 => rfl
      | _+3 => rfl
    rw [no]
    refine iff_of_false ?_ (by decide)
    rintro ⟨s,⟨x,hx,hs⟩,kind⟩
    obtain ⟨-,rfl⟩ := single hx
    obtain ⟨-,⟨rfl,-⟩ | ⟨rfl,-⟩⟩ := valid is <;> rw [sections_] at hs <;> cases hs <;> exact absurd kind (by decide)
  · intro id u at_
    rw [looks] at at_
    split at at_ <;> cases at_
  · intro h i offset b of_ at_
    have : b ≤ 0x100008000 := by
      match i with
      | 0 | 1 | 2 | 3 => cases at_; decide
      | _+4 => cases at_
    have : offset ≤ 8 := by
      match h with
      | .inside f k t => exact near of_
      | .common n => simp [MachoLink.Pieces.of,world,link] at of_
      | .absolute _ | .header | .outside _ | .missing => cases of_
    omega
  · decide

theorem words (id : bald_macho_names.NameId) : id = 2#u32 ∧ world.text id = "_f" ∨ id ≠ 2#u32 ∧ world.text id ≠ "_f" ∧ ∀ origin, world.sel.names (world.text id) ≠ some (.import_ origin) := by
  by_cases two : id = 2#u32
  · subst two; exact .inl ⟨rfl,rfl⟩
  · refine .inr ⟨two,?_⟩
    by_cases one : id = 1#u32
    · subst one; exact ⟨by decide,fun _ => nofun⟩
    · by_cases zero : id = 0#u32
      · subst zero; exact ⟨by decide,fun _ => nofun⟩
      · have : world.text id = "" := by simp [world,zero,one,two]
        rw [this]
        exact ⟨by decide,fun _ => nofun⟩

theorem no_entry {α : Type} (id : bald_macho_names.NameId) : entry (MachoRelocExample.empty : bald_macho_name_map.NameMap α) id = none := by
  unfold entry
  rw [show (MachoRelocExample.empty : bald_macho_name_map.NameMap α).entries.val = [] from Slice.from_val _ _]
  rfl

theorem stub_is (id : bald_macho_names.NameId) : entry context.imports.stub id = if id = 2#u32 then some 0x10000c000#u64 else none := by
  unfold entry
  rw [stub_entries]
  by_cases h : id = 2#u32 <;> simp [h]

theorem cells : Cells context world := by
  constructor
  · intro id
    rcases words id with ⟨rfl,_⟩ | ⟨no,other,plain⟩
    · rw [ite_eq_left ⟨_,rfl⟩,stub_is]; rfl
    · rw [ite_eq_right (fun ⟨o,h⟩ => plain o h)]
      rw [show entry context.imports.weak_stub id = none from no_entry id]
      exact ite_eq_right other
  · intro id
    rw [show entry context.imports.got id = none from no_entry id,show entry context.imports.local_got id = none from no_entry id,ite_self]
    rfl
  · intro id
    rw [show entry context.imports.tlv id = none from no_entry id]
    rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro id _; exact no_entry id
  · rintro v (⟨n,h⟩ | ⟨k,h | h⟩)
    · change (if n = "_f" then some 0x10000c000 else none) = some v at h
      split at h <;> cases h
      decide
    · cases h
    · cases h

theorem settled : MachoRelocApart.Settled context 0#u32 object := by
  intro q lt
  rw [sections_] at lt
  have lt : q.val < 4 := lt
  right
  rcases (show q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 by omega) with h | h | h | h
  · exact ⟨_,starts_ ⟨0#u32,0#u64⟩ _ lt (by rw [h]; rfl) rfl (by decide)⟩
  · exact ⟨_,starts_ ⟨1#u32,2#u64⟩ _ lt (by rw [h]; rfl) rfl (by decide)⟩
  · exact ⟨_,starts_ ⟨1#u32,0#u64⟩ _ lt (by rw [h]; rfl) rfl (by decide)⟩
  · exact ⟨_,starts_ ⟨2#u32,0#u64⟩ _ lt (by rw [h]; rfl) rfl (by decide)⟩

/-- The only sections with strings are those two. -/
theorem which {q : Nat} {p : Sect} (at_ : object.sections.val[q]? = some p) (kind : p.flags.val % 256 = 2) : q = 1 ∧ p = string1 ∨ q = 2 ∧ p = string2 := by
  rw [sections_] at at_
  match q with
  | 0 => cases at_; exact absurd kind (by decide)
  | 1 => cases at_; exact .inl ⟨rfl,rfl⟩
  | 2 => cases at_; exact .inr ⟨rfl,rfl⟩
  | 3 => cases at_; exact absurd kind (by decide)
  | _+4 => cases at_

/-- Where the claim has the places of the two strings. -/
theorem located : ∀ t < 14, link.pieces.locate link.job.resolved 0 1 t =
    if t < 8 then none else if t < 10 then some (1,t-8) else if t ≤ 12 then some (2,t-10) else none := by
  intro t lt
  interval_cases t <;> with_unfolding_all rfl

theorem shown : MachoRelocPlaced.Shown context world 0#u32 0 object := by
  intro q p t i off at_ kind from_ to_ of_
  rcases which at_ kind with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · obtain rfl : q = 1#u32 := UScalar.eq_of_val_eq h
    have from_ : 8 ≤ t := from_
    have to_ : t < 10 := to_
    rw [show world.l.pieces.locate world.l.job.resolved 0 string1.input_section.val t = _ from located t (by omega),ite_eq_right (by omega),ite_eq_left to_] at of_
    cases of_
    exact iff_of_true rfl ⟨_,starts_ (q := 1#u32) ⟨1#u32,2#u64⟩ _ (by decide) rfl rfl (by decide)⟩
  · obtain rfl : q = 2#u32 := UScalar.eq_of_val_eq h
    have from_ : 10 ≤ t := from_
    have to_ : t < 12 := to_
    rw [show world.l.pieces.locate world.l.job.resolved 0 string2.input_section.val t = _ from located t (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)] at of_
    cases of_
    exact iff_of_true rfl ⟨_,starts_ (q := 2#u32) ⟨1#u32,0#u64⟩ _ (by decide) rfl rfl (by decide)⟩

theorem strings : MachoRelocRuns.Strings context world 0#u32 0 object := by
  have cut_ : MachoRelocRead.Atoms allowed 1 file.sections[1]! atoms[1]! := ⟨MachoLink.Read.divide_tiles divided.2.1,by simp [atoms,atom],
    fun c _ may => .inr ⟨(atoms[1]!)[1]!,(show (atoms[1]!)[1]! ∈ atoms[1]! by simp [atoms]),may.2.symm⟩⟩
  refine MachoRelocPlaced.strings_is cuts means well rfl (by rw [sections_]; decide) (by rw [sections_]; simp; scalar_tac) spots shown fun q p at_ kind => ?_
  rcases which at_ kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by decide,_,_,_,rfl,numbers1,cut_⟩
  · exact ⟨by decide,_,_,_,rfl,numbers1,cut_⟩

theorem known : MachoRelocReady.Known context world 0#u32 0 object := by
  refine ⟨tables,cells,strings,spots,searched.1,settled,by rw [context_objects]; rfl,fun q p at_ => ?_⟩
  rw [sections_] at at_
  match q with
  | 0 | 1 | 2 | 3 => cases at_; show _ < _; decide
  | _+4 => cases at_

#print axioms known

end MachoRelocKnownExample
