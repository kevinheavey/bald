import DelayLayout
import ImportGranted

/-! **Bald's plan of delayed imports and its writers together.** The loader and the delay helper find the imports that were asked for and no others,
each in the slot that the plan says. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeBytes (raw)
open PeLink.Meaning (ImportNeed shown)
open ImportGranted (need)
open MapLooks (look)
open PeParts DelayStore DelayRead DelayTables
open DelayPlaces DelayArranged DelayLayout
namespace DelayGranted

/-! ## The same imports in both translations -/

/-- An import in the translation of this crate. -/
def here (n : _root_.bald_pe_import.Needed) : bald_pe_delay_import.bald_pe_import.Needed :=
  ⟨⟨n.dll.bytes⟩,⟨n.symbol.bytes⟩,⟨n.name.bytes⟩,n.hint,n.by_ordinal⟩

/-- The same library. -/
def Alike (g : ImportSizes.Library) (h : Library) : Prop := h.1 = g.1 ∧ h.2.val = g.2.val.map here

/-- Where a symbol has its slot. The writable data starts at `from_`. -/
def slot (needed : List _root_.bald_pe_import.Needed) (t : Plan) (from_ : Nat) (symbol_ : String) : Option Nat :=
  (needed.find? fun n => spelled n.symbol.bytes.val == symbol_).bind fun n => (look t.slots ⟨n.symbol.bytes⟩).map fun v => from_+v.val

/-! ## From the groups to the needs -/

variable {gs : List ImportSizes.Library} {hs : List Library} {needed : List _root_.bald_pe_import.Needed} {machine : Machine} {t : Plan} {places : write.Places}

theorem sound (alike : List.Forall₂ Alike gs hs) (h : ImportArranged.Sound gs) : DelayArranged.Sound hs := by
  have flat : DelayArranged.all hs = (ImportArranged.all gs).map here := by
    clear h
    induction alike with
    | nil => rfl
    | cons one _ ih => simp only [DelayArranged.all,ImportArranged.all,List.flatMap_cons,List.map_append,one.2] at ih ⊢; rw [ih]
  refine ⟨fun n mem => ?_,fun g mem => ?_,?_⟩
  · rw [flat] at mem
    obtain ⟨n,inside,rfl⟩ := List.mem_map.mp mem
    exact h.names n inside
  · obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at'
    have lt' : j < gs.length := alike.length_eq ▸ lt
    have := alike.get lt' lt
    simp only [List.get_eq_getElem,is] at this
    rw [this.1]
    exact h.libraries _ (List.getElem_mem lt')
  · rw [flat,List.pairwise_map]
    refine h.apart.imp fun {a b} ne same => ne ?_
    have : a.symbol.bytes = b.symbol.bytes := congrArg (·.bytes) same
    exact ImportPlaces.same_name.mpr (by rw [this])

private theorem shown_called {n : _root_.bald_pe_import.Needed} {p : Import} (h : Copies (here n) p) : nameOf p = shown true (ImportPlanned.called n) := by
  unfold nameOf ImportPlanned.called
  rw [h.called,h.hint,h.ordinal]
  cases ord : n.by_ordinal <;> simp [here,shown,ord]

private theorem slot_eq {from_ : Nat} {n : _root_.bald_pe_import.Needed} (mem : n ∈ needed) :
    slot needed t from_ (need n).symbol = (look t.slots (here n).symbol).map fun v => from_+v.val := by
  unfold slot
  cases e : needed.find? fun m => spelled m.symbol.bytes.val == (need n).symbol with
  | none => simpa [need] using List.find?_eq_none.mp e n mem
  | some m =>
    have same_ : m.symbol = n.symbol := ImportPlaces.same_name.mpr (SpelledOrder.spelled_inj (by simpa [need] using List.find?_some e))
    rw [Option.bind_some,same_]
    rfl

/-- One import of a library in the plan: its slot, and what is in it. -/
private theorem one_slot (alike : List.Forall₂ Alike gs hs) (h : Arranged machine hs t) {j k : Nat} {g : ImportSizes.Library} {d : Dll}
    {n : _root_.bald_pe_import.Needed} (at' : gs[j]? = some g) (there : t.dlls.val[j]? = some d) (nth : g.2.val[k]? = some n) :
    ∃ v, look t.slots (here n).symbol = some v ∧ v.val = d.iat.val+width machine*k ∧ (namesOf d)[k]? = some (shown true (ImportPlanned.called n)) := by
  obtain ⟨g',at_',fits⟩ := origin h there
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at'
  obtain ⟨lt',is'⟩ := List.getElem?_eq_some_iff.mp at_'
  have same_ := alike.get lt lt'
  simp only [List.get_eq_getElem,is,is'] at same_
  have nth' : g'.2.val[k]? = some (here n) := by rw [same_.2,List.getElem?_map,nth]; rfl
  obtain ⟨v,found,val⟩ := h.slots j g' k (here n) at_' nth'
  refine ⟨v,found,by rw [val,fits.iat,Nat.mul_comm (width machine)],?_⟩
  obtain ⟨small,e⟩ := List.getElem?_eq_some_iff.mp nth'
  have small' : k < d.imports.val.length := fits.imports.length_eq ▸ small
  have copy := fits.imports.get small small'
  simp only [List.get_eq_getElem,e] at copy
  unfold namesOf
  rw [List.getElem?_map,List.getElem?_eq_getElem small']
  exact congrArg some (shown_called copy)

private theorem same_library (alike : List.Forall₂ Alike gs hs) (named : ImportGroups.Named gs) (h : Arranged machine hs t) {j : Nat} {g : ImportSizes.Library} {d : Dll}
    {n : _root_.bald_pe_import.Needed} (at' : gs[j]? = some g) (there : t.dlls.val[j]? = some d) (mem : n ∈ g.2.val) :
    (spelled d.name.bytes.val).toLower = (spelled n.dll.bytes.val).toLower := by
  obtain ⟨g',at_',fits⟩ := origin h there
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at'
  obtain ⟨lt',is'⟩ := List.getElem?_eq_some_iff.mp at_'
  have same_ := alike.get lt lt'
  simp only [List.get_eq_getElem,is,is'] at same_
  rw [ImportPlanned.lowered,ImportPlanned.lowered,fits.called,same_.1,named g (List.mem_of_getElem? at') n mem]

theorem grants (alike : List.Forall₂ Alike gs hs) (named : ImportGroups.Named gs) (full : ImportGroups.Full gs) (perm : (ImportArranged.all gs).Perm needed)
    (h : Arranged machine hs t) :
    ImportNeed.Grants ((t.dlls.val.map (libraryOf machine places)).map (·.imports)) (needed.map need) (slot needed t places.writable.val) true := by
  have len := alike.length_eq
  constructor
  · intro n mem
    obtain ⟨n,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨g,hg,mem'⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr inside)
    obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp hg
    obtain ⟨k,nth⟩ := List.mem_iff_getElem?.mp mem'
    have lt : j < t.dlls.val.length := by rw [h.count,← len]; exact (List.getElem?_eq_some_iff.mp at').1
    have there := List.getElem?_eq_getElem lt
    obtain ⟨v,found,is,name_⟩ := one_slot alike h at' there nth
    refine ⟨_,by rw [slot_eq inside,found]; rfl,_,List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem lt)),same_library alike named h at' there mem',
      ImportPlanned.slot_mem.mpr ⟨k,name_,?_⟩⟩
    dsimp only
    omega
  · intro l mem
    obtain ⟨_,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp inside
    obtain ⟨j,there⟩ := List.mem_iff_getElem?.mp hd
    have lt : j < gs.length := by rw [len,← h.count]; exact (List.getElem?_eq_some_iff.mp there).1
    have at' := List.getElem?_eq_getElem lt
    have hg := List.getElem_mem lt
    refine ⟨rfl,fun none_ => ?_,fun s hs => ?_⟩
    · obtain ⟨n,mem⟩ := List.exists_mem_of_ne_nil _ (full _ hg)
      obtain ⟨k,nth⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨v,_,_,name_⟩ := one_slot alike h at' there nth
      have := ImportPlanned.slot_mem (w := width machine) (first := places.writable.val+d.iat.val)
        (s := (places.writable.val+d.iat.val+width machine*k,shown true (ImportPlanned.called n))) |>.mpr ⟨k,name_,rfl⟩
      unfold libraryOf at none_
      dsimp only at none_
      rw [none_] at this
      simp at this
    · obtain ⟨k,name_,is⟩ := ImportPlanned.slot_mem.mp hs
      obtain ⟨g',at_',fits⟩ := origin h there
      obtain ⟨lt',is'⟩ := List.getElem?_eq_some_iff.mp at_'
      have same_ := alike.get lt lt'
      simp only [List.get_eq_getElem,is'] at same_
      have small : k < gs[j].2.val.length := by
        have a := (List.getElem?_eq_some_iff.mp name_).1
        have b := fits.imports.length_eq
        rw [same_.2,List.length_map] at b
        rw [b]
        simpa [namesOf] using a
      have nth := List.getElem?_eq_getElem small
      obtain ⟨v,found,val,name'⟩ := one_slot alike h at' there nth
      have mem' := List.getElem_mem small
      have inside := perm.mem_iff.mp (List.mem_flatMap.mpr ⟨_,hg,mem'⟩)
      refine ⟨_,List.mem_map_of_mem inside,by rw [slot_eq inside,found,is]; exact congrArg some (by dsimp only; omega),same_library alike named h at' there mem',?_⟩
      rw [name_] at name'
      exact Option.some.inj name'

/-- Slots come one after another, so each has its own. -/
theorem apart {from_ : Nat} (alike : List.Forall₂ Alike gs hs) (perm : (ImportArranged.all gs).Perm needed) (h : Arranged machine hs t) :
    ImportNeed.Apart (needed.map need) (slot needed t from_) := by
  have pos : 0 < width machine := by cases machine <;> simp [width]
  refine ⟨fun n hn m hm a one two => ?_⟩
  obtain ⟨n,inside,rfl⟩ := List.mem_map.mp hn
  obtain ⟨m,inside',rfl⟩ := List.mem_map.mp hm
  rw [slot_eq inside] at one
  rw [slot_eq inside'] at two
  obtain ⟨v,p,p'⟩ := Option.map_eq_some_iff.mp one
  obtain ⟨u,q,q'⟩ := Option.map_eq_some_iff.mp two
  have same_ : v = u := by scalar_tac
  subst same_
  congr 1
  obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr inside)
  obtain ⟨g',hg',mem'⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr inside')
  obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp hg
  obtain ⟨j',at''⟩ := List.mem_iff_getElem?.mp hg'
  obtain ⟨k,nth⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨k',nth'⟩ := List.mem_iff_getElem?.mp mem'
  have place {j k : Nat} {g : ImportSizes.Library} {n : _root_.bald_pe_import.Needed} {v : Std.U64} (at' : gs[j]? = some g) (nth : g.2.val[k]? = some n)
      (is : look t.slots (here n).symbol = some v) :
      v.val = 8*hs.length+room (width machine) (hs.take j)+k*width machine ∧ room (width machine) (hs.take j)+k*width machine < room (width machine) (hs.take (j+1)) := by
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp at'
    have lt' : j < hs.length := alike.length_eq ▸ lt
    have same_ := alike.get lt lt'
    simp only [List.get_eq_getElem,e] at same_
    have there := List.getElem?_eq_getElem lt'
    have nth' : hs[j].2.val[k]? = some (here n) := by rw [same_.2,List.getElem?_map,nth]; rfl
    obtain ⟨u,found,val⟩ := h.slots j _ k _ there nth'
    cases is.symm.trans found
    refine ⟨val,?_⟩
    rw [taken there]
    have : k*width machine ≤ hs[j].2.val.length*width machine := Nat.mul_le_mul_right _ (Nat.le_of_lt (List.getElem?_eq_some_iff.mp nth').1)
    omega
  obtain ⟨a1,a2⟩ := place at' nth p
  obtain ⟨b1,b2⟩ := place at'' nth' q
  rcases Nat.lt_trichotomy j j' with less | rfl | less
  · have := room_up hs (width machine) (show j+1 ≤ j' from less); dsimp only at this; omega
  · cases at'.symm.trans at''
    have : k*width machine = k'*width machine := by omega
    cases Nat.eq_of_mul_eq_mul_right pos this
    exact Option.some.inj (nth.symm.trans nth')
  · have := room_up hs (width machine) (show j'+1 ≤ j from less); dsimp only at this; omega

/-- Good names stay so, and the plan has a place for each part. -/
theorem placed {groups : Slice Library} {guard : Bool} {gnu : Bool} {asked : Slice _root_.bald_pe_import.Needed} {made : alloc.vec.Vec ImportSizes.Library}
    (grouped : _root_.bald_pe_import.group asked gnu = ok made) (same : List.Forall₂ Alike made.val groups.val) (ran : place.place groups machine guard = ok (.Ok t))
    (some_ : asked.val ≠ []) (good : ImportPlanned.Good asked.val) (above : 0 < places.data.val) (below : places.data.val+t.size.val < 2^31)
    (code : places.text.val+t.text_size.val < 2^31) :
    Arranged machine groups.val t ∧ DelayTables.Placed machine places t.dlls.val t.size.val t.writable_size.val t.text_size.val := by
  obtain ⟨named,full,perm⟩ := ImportGroups.group_ok grouped
  obtain ⟨sound_,clean⟩ := ImportPlanned.sound named full perm good
  have h := place_ok (sound same sound_) ran
  have len := same.length_eq
  have many : groups.val.length ≠ 0 := by
    intro none_
    rw [← len,List.length_eq_zero_iff] at none_
    rw [none_] at perm
    exact some_ (List.nil_perm.mp (by simpa using perm))
  refine ⟨h,above,below,code,fun k d at' => ?_,fun d mem => ?_,tables_laid h many places,slots_laid h places,code_laid h.code⟩
  · obtain ⟨_,_,fits⟩ := origin h at'
    exact fits.row
  · obtain ⟨k,at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨g',there,fits⟩ := origin h at'
    obtain ⟨lt',is'⟩ := List.getElem?_eq_some_iff.mp there
    have lt : k < made.val.length := len ▸ lt'
    have alike := same.get lt lt'
    simp only [List.get_eq_getElem,is'] at alike
    have hg := List.getElem_mem lt
    refine ⟨by rw [fits.called,alike.1]; exact clean _ hg,fun i hi ord => ?_⟩
    obtain ⟨j,small,is⟩ := List.getElem_of_mem hi
    have small' : j < g'.2.val.length := fits.imports.length_eq ▸ small
    have copy := fits.imports.get small' small
    simp only [List.get_eq_getElem,is] at copy
    have small'' : j < made.val[k].2.val.length := by have := small'; rw [alike.2,List.length_map] at this; exact this
    have from_ : g'.2.val[j] = here made.val[k].2.val[j] := by simp only [alike.2,List.getElem_map]
    rw [from_] at copy
    have inside := perm.mem_iff.mp (List.mem_flatMap.mpr ⟨_,hg,List.getElem_mem small''⟩)
    rw [copy.called]
    exact (good.names _ inside).2 (copy.ordinal.symm.trans ord)

/-- **Delayed imports are what the claim asks for.** From the needed imports that `group` sorts into libraries, `place` makes a plan. Once the three
buffers that the writers fill for it are in memory, the helper finds the needs and nothing else, each at the address that the rest of the link uses for
its slot. -/
theorem planned_grants {groups : Slice Library} {guard : Bool} {gnu : Bool} {asked : Slice _root_.bald_pe_import.Needed} {made : alloc.vec.Vec ImportSizes.Library}
    (grouped : _root_.bald_pe_import.group asked gnu = ok made) (same : List.Forall₂ Alike made.val groups.val) (ran : place.place groups machine guard = ok (.Ok t))
    (some_ : asked.val ≠ []) (good : ImportPlanned.Good asked.val) (above : 0 < places.data.val) (below : places.data.val+t.size.val < 2^31)
    (low : places.text.val+t.text_size.val < 2^31) {a b c x y z : Slice Std.U8} {m : PeLink.Tables.Memory}
    (sizes : a.val.length = t.size.val ∧ b.val.length = t.writable_size.val ∧ c.val.length = t.text_size.val)
    (zero : raw a.val = List.replicate a.val.length 0)
    (tables : write.tables a t.dlls.deref places machine = ok (.Ok (),x)) (slots : write.slots b t.dlls.deref places machine = ok (.Ok (),y))
    (code : write.code c t.dlls.deref places machine = ok (.Ok (),z))
    (hx : m.Holds places.data.val (raw x.val)) (hy : m.Holds places.writable.val (raw y.val)) (hz : m.Holds places.text.val (raw z.val)) :
    ImportNeed.Apart (asked.val.map need) (slot asked.val t places.writable.val) ∧ Found m machine places t.dlls.val ∧
      ∃ libraries, m.delayImports (reference machine) places.base.val places.data.val = .ok libraries ∧
        ImportNeed.Grants (libraries.map (·.imports)) (asked.val.map need) (slot asked.val t places.writable.val) true := by
  obtain ⟨named,full,perm⟩ := ImportGroups.group_ok grouped
  obtain ⟨h,placed_⟩ := placed grouped same ran some_ good above below low
  have view : (alloc.vec.Vec.deref t.dlls).val = t.dlls.val := PeBytes.viewed _
  have found := write_reads (dlls := t.dlls.deref) (by rw [view,sizes.1,sizes.2.1,sizes.2.2]; exact placed_) zero tables slots code hx hy hz
  rw [view] at found
  exact ⟨apart same perm h,found,_,found.imports,grants same named full perm h⟩

#print axioms planned_grants
#print axioms grants
#print axioms apart
end DelayGranted
