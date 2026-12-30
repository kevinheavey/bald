import MachoRelocExample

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

theorem tidy : Tidy context := by
  refine ⟨?_,?_,nothing,nothing,nothing,nothing,nothing,nofun⟩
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

/-! ### What the names mean -/

theorem chosen_main : link.job.resolved.chosen "_main" = some ⟨0,0,{}⟩ := by
  simp [MachoLink.Resolved.chosen,CoreLink.Table.find?,link]
theorem chosen_f : link.job.resolved.chosen "_f" = none := by
  simp [MachoLink.Resolved.chosen,CoreLink.Table.find?,link]
theorem named_main : link.job.resolved.named "_main" = .global "_main" := by
  have : link.job.resolved.aliased "_main" = none := by unfold MachoLink.Resolved.aliased; rw [chosen_main]; rfl
  change MachoLink.Referent.global (match link.job.resolved.aliased "_main" with | some t => _ | none => "_main") = _
  rw [this]
theorem named_f : link.job.resolved.named "_f" = .global "_f" := by
  have : link.job.resolved.aliased "_f" = none := by unfold MachoLink.Resolved.aliased; rw [chosen_f]; rfl
  change MachoLink.Referent.global (match link.job.resolved.aliased "_f" with | some t => _ | none => "_f") = _
  rw [this]
theorem home_main : link.job.resolved.home (.global "_main") = .inside 0 0 0 := by
  simp only [MachoLink.Resolved.home,chosen_main]; rfl
theorem home_f : link.job.resolved.home (.global "_f") = .outside ⟨.library 0,false,false⟩ := by
  simp [MachoLink.Resolved.home,chosen_f,MachoLink.headerNames]
  simp [link]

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

theorem context_objects : context.objects.val = [object] := Slice.from_val _ _
theorem single {o : bald_macho_ids.ObjectId} {x} (at_ : context.objects.val[o.val]? = some x) : o = 0#u32 ∧ x = object := by
  rw [show context.objects.val = [object] from Slice.from_val _ _] at at_
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  have : o.val = 0 := by simpa using lt
  exact ⟨UScalar.eq_of_val_eq this,by simpa [this] using is.symm⟩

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

/-- What has an address of the strings: the first until the second starts. -/
theorem held_ {p : Sect} (from_ : p.input_section = 1#u32) (t q : Nat) : MachoRelocStrings.Holds object p t q ↔ q = 1 ∧ 8 ≤ t ∧ t < 10 ∨ q = 2 ∧ 10 ≤ t ∧ t ≤ 12 := by
  unfold MachoRelocStrings.Holds
  rw [sections_,from_]
  constructor
  · rintro ⟨s,at_,own,low,high,later⟩
    match q with
    | 0 => cases at_; cases own
    | 1 => cases at_; exact .inl ⟨rfl,low,later 2 string2 (by decide) rfl rfl⟩
    | 2 => cases at_; exact .inr ⟨rfl,low,high⟩
    | 3 => cases at_; cases own
    | _+4 => cases at_
  · rintro (⟨rfl,low,high⟩ | ⟨rfl,low,high⟩)
    · refine ⟨_,rfl,rfl,low,Nat.le_of_lt high,fun j n lt at_ own => ?_⟩
      match j with
      | 0 | 1 => omega
      | 2 => cases at_; exact high
      | 3 => cases at_; cases own
      | _+4 => cases at_
    · refine ⟨_,rfl,rfl,low,high,fun j n lt at_ own => ?_⟩
      match j with
      | 0 | 1 | 2 => omega
      | 3 => cases at_; cases own
      | _+4 => cases at_

/-- The same for the claim. -/
theorem located : ∀ t < 14, link.pieces.locate link.job.resolved 0 1 t =
    if t < 8 then none else if t < 10 then some (1,t-8) else if t ≤ 12 then some (2,t-10) else none := by
  intro t lt
  interval_cases t <;> with_unfolding_all rfl

theorem strings : MachoRelocRuns.Strings context world 0#u32 0 object := by
  constructor
  · intro q p at_ kind
    rcases which at_ kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,_,numbers1,whole.1⟩
    · exact ⟨_,_,_,numbers1,whole.2.1⟩
  · intro q p at_
    rw [sections_] at at_
    match q with
    | 0 | 1 | 2 | 3 => cases at_; decide
    | _+4 => cases at_
  · intro q p at_
    rw [sections_] at at_
    match q with
    | 0 | 1 | 2 | 3 => cases at_; exact ⟨_,rfl,by decide⟩
    | _+4 => cases at_
  · intro q p at_ kind t low high
    rcases which at_ kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (held_ rfl t 1).mpr (.inl ⟨rfl,low,high⟩)
    · exact (held_ rfl t 2).mpr (.inr ⟨rfl,low,Nat.le_of_lt high⟩)
  · intro q p at_ kind t
    have from_ : p.input_section = 1#u32 := by rcases which at_ kind with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> rfl
    rw [from_]
    constructor
    · intro some_
      obtain ⟨⟨i,off⟩,is⟩ := Option.isSome_iff_exists.mp some_
      have range : 8 ≤ t ∧ t ≤ 12 := by
        have := is
        rw [show world.l.pieces.locate world.l.job.resolved 0 (1#u32 : Std.U32).val t = _ from MachoLink.Bald.locate_is numbers1 t] at this
        split at this
        · cases this
        · rename_i low
          obtain ⟨m,found,_⟩ := Option.bind_eq_some_iff.mp this
          obtain ⟨a,at_,_,high⟩ := MachoLink.Read.atomAt_contains found
          have : a.start+a.size ≤ 4 := (show ∀ a ∈ atoms[1]!, a.start+a.size ≤ 4 by simp [atoms,atom]) a (Array.mem_of_getElem? at_)
          have low : ¬t < 8 := low
          change t-8 ≤ _ at high
          omega
      by_cases first : t < 10
      · exact ⟨1#u32,(held_ from_ t 1).mpr (.inl ⟨rfl,range.1,first⟩)⟩
      · exact ⟨2#u32,(held_ from_ t 2).mpr (.inr ⟨rfl,by omega,range.2⟩)⟩
    · rintro ⟨q',holds⟩
      have := (held_ from_ t _).mp holds
      rw [show world.l.pieces.locate world.l.job.resolved 0 (1#u32 : Std.U32).val t = _ from located t (by omega),ite_eq_right (by omega)]
      split
      · rfl
      · rw [ite_eq_left (by omega)]; rfl
  · intro q p at_ kind t q' p' i off holds at' of_ v
    have from_ : p.input_section = 1#u32 := by rcases which at_ kind with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> rfl
    have range := (held_ from_ t _).mp holds
    rw [from_,show world.l.pieces.locate world.l.job.resolved 0 (1#u32 : Std.U32).val t = _ from located t (by omega),ite_eq_right (by omega)] at of_
    rw [sections_] at at'
    rcases range with ⟨h,low,high⟩ | ⟨h,low,high⟩
    · obtain rfl : q' = 1#u32 := UScalar.eq_of_val_eq h
      rw [ite_eq_left high] at of_
      cases of_; cases at'
      constructor
      · rintro ⟨b,hb,rfl⟩
        cases hb
        exact ⟨_,starts_ (q := 1#u32) ⟨1#u32,2#u64⟩ _ (by decide) rfl rfl (by decide),rfl⟩
      · rintro ⟨start,h,rfl⟩
        obtain rfl := went (by decide) h
        exact ⟨_,rfl,rfl⟩
    · obtain rfl : q' = 2#u32 := UScalar.eq_of_val_eq h
      rw [ite_eq_right (by omega),ite_eq_left high] at of_
      cases of_; cases at'
      constructor
      · rintro ⟨b,hb,rfl⟩
        cases hb
        exact ⟨_,starts_ (q := 2#u32) ⟨1#u32,0#u64⟩ _ (by decide) rfl rfl (by decide),rfl⟩
      · rintro ⟨start,h,rfl⟩
        obtain rfl := went (by decide) h
        exact ⟨_,rfl,rfl⟩

theorem known : MachoRelocReady.Known context world 0#u32 0 object := by
  refine ⟨tables,cells,strings,spots,searched.1,settled,by rw [context_objects]; rfl,fun q p at_ => ?_⟩
  rw [sections_] at at_
  match q with
  | 0 | 1 | 2 | 3 => cases at_; show _ < _; decide
  | _+4 => cases at_

#print axioms known

end MachoRelocKnownExample
