import ImportLayout
import ImportTables
import ImportMoved

/-! **Bald's plan and Bald's writer together.** The loader finds the imports that were asked for and no others. Each comes from its library,
whose name may be in other case, and its slot is where the plan says. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_import
open PartialLoop (bound)
open ParseRun (same branched)
open MapLooks (look)
open ImportSizes ImportGroups ImportPlaces ImportArranged ImportLayout ImportTables ImportWrites
open PeBytes (raw)
open PeParts
namespace ImportPlanned

/-- What the loader calls an import that a program needs. -/
def called (n : Needed) : PeLink.ImportName :=
  if n.by_ordinal then .ordinal n.hint.val else .named (spelled n.name.bytes.val) n.hint.val

/-- The names of a library in the program and in the table. The loader doesn't mind their case. -/
def SameLibrary (l : PeLink.Import) (n : Needed) : Prop := l.library.toLower = (spelled n.dll.bytes.val).toLower

/-- **What a loader that finds `libraries` does for the imports `needed`.** The plan `t` counts the slots from `from_` on, where the address tables start.
An address has `w` bytes. -/
structure Given (w : Nat) (libraries : List PeLink.Import) (needed : List Needed) (from_ : Nat) (t : Idata) : Prop where
  every : ∀ n ∈ needed, ∃ v, look t.iat_slots n.symbol = some v ∧ ∃ l ∈ libraries, SameLibrary l n ∧ (from_+v.val,called n) ∈ l.slots
  nothing_else : ∀ l ∈ libraries, l.delayed = false ∧ l.slots ≠ #[] ∧
    ∀ s ∈ l.slots, ∃ n ∈ needed, ∃ v, look t.iat_slots n.symbol = some v ∧ SameLibrary l n ∧ s = (from_+v.val,called n)
  /-- The slots are inside the address tables. -/
  inside : ∀ l ∈ libraries, ∀ s ∈ l.slots, from_ ≤ s.1 ∧ s.1+w ≤ from_+t.iat_size.val

/-- What a table owes to its names: the loader can read them, and they fit in memory. No symbol comes twice. -/
structure Good (needed : List Needed) : Prop where
  names : ∀ n ∈ needed, Short n.name ∧ (n.by_ordinal = false → Clean n.name.bytes.val)
  libraries : ∀ n ∈ needed, Short n.dll ∧ Clean n.dll.bytes.val
  apart : needed.Pairwise fun a b => a.symbol ≠ b.symbol

theorem lowered (l : List Std.U8) : (spelled l).toLower = String.ofList ((lower l).map Char.ofNat) := by
  apply String.toList_inj.mp
  simp only [spelled,String.toLower,String.toList_map,String.toList_ofList,List.map_map,lower]
  refine List.map_congr_left fun b _ => ?_
  have all : ∀ n < 256, (Char.ofNat n).toLower = Char.ofNat (if 65 ≤ n ∧ n ≤ 90 then n+32 else n) := by decide +kernel
  exact all b.val b.hmax

private theorem copied {n : Needed} {p : ImportPlan} (h : Copies n p) : ImportRead.nameOf p = called n := by
  unfold ImportRead.nameOf called
  rw [h.called,h.hint,h.ordinal]

theorem slot_mem {w first : Nat} {names : List PeLink.ImportName} {s} :
    s ∈ PeLink.Tables.slotsAt w first names ↔ ∃ k, names[k]? = some s.2 ∧ s.1 = first+w*k := by
  unfold PeLink.Tables.slotsAt
  rw [List.mem_toArray,List.mem_iff_getElem?]
  refine exists_congr fun k => ?_
  rw [List.getElem?_zip_eq_some]
  constructor
  · rintro ⟨a,b⟩
    rw [List.getElem?_range' (List.getElem?_eq_some_iff.mp b).1] at a
    exact ⟨b,(Option.some.inj a).symm⟩
  · rintro ⟨a,b⟩
    rw [List.getElem?_range' (List.getElem?_eq_some_iff.mp a).1,b]
    exact ⟨rfl,a⟩

theorem given {dir size ilt iat w iatRva : Nat} {gs : List Library} {t : Idata} {needed : List Needed} (h : Arranged dir size ilt iat w gs t)
    (named : Named gs) (full : Full gs) (perm : (all gs).Perm needed) :
    Given w (t.dlls.val.map (ImportRead.libraryOf w iatRva)) needed (iatRva+iat) t := by
  have slot {j k : Nat} {g : Library} {d : DllPlan} {n : Needed} (at_ : gs[j]? = some g) (fits : Placed dir ilt iat w gs j g d)
      (nth : g.2.val[k]? = some n) : ∃ v, look t.iat_slots n.symbol = some v ∧ iat+v.val = d.iat_off.val+w*k ∧ (ImportRead.namesOf d)[k]? = some (called n) := by
    obtain ⟨v,there,is⟩ := h.slots j g k n at_ nth
    refine ⟨v,there,by rw [is,fits.iat,Nat.mul_comm w]; omega,?_⟩
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp nth
    have lt' : k < d.imports.val.length := fits.imports.length_eq ▸ lt
    have := fits.imports.get lt lt'
    simp only [List.get_eq_getElem,e] at this
    have := copied this
    unfold ImportRead.namesOf
    rw [List.getElem?_map,List.getElem?_eq_getElem lt']
    exact congrArg some this
  have library {j : Nat} {g : Library} {d : DllPlan} {n : Needed} (at_ : gs[j]? = some g) (fits : Placed dir ilt iat w gs j g d) (mem : n ∈ g.2.val) :
      SameLibrary (ImportRead.libraryOf w iatRva d) n := by
    change (spelled d.name.bytes.val).toLower = _
    rw [lowered,lowered,fits.called,named g (List.mem_of_getElem? at_) n mem]
  constructor
  · intro n mem
    obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr mem)
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp hg
    obtain ⟨k,nth⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨d,there,fits⟩ := h.placed j g at_
    obtain ⟨v,found,is,name_⟩ := slot at_ fits nth
    refine ⟨v,found,_,List.mem_map_of_mem (List.mem_of_getElem? there),library at_ fits mem,slot_mem.mpr ⟨k,name_,?_⟩⟩
    dsimp only
    omega
  · intro l mem
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,there⟩ := List.mem_iff_getElem?.mp hd
    have lt : j < gs.length := h.count ▸ (List.getElem?_eq_some_iff.mp there).1
    have at_ := List.getElem?_eq_getElem lt
    obtain ⟨e,there',fits⟩ := h.placed j _ at_
    cases there.symm.trans there'
    refine ⟨rfl,fun none_ => ?_,fun s hs => ?_⟩
    · obtain ⟨n,mem⟩ := List.exists_mem_of_ne_nil _ (full _ (List.mem_of_getElem? at_))
      obtain ⟨k,nth⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨v,_,_,name_⟩ := slot at_ fits nth
      have := slot_mem (w := w) (first := iatRva+d.iat_off.val) (s := (iatRva+d.iat_off.val+w*k,called n)) |>.mpr ⟨k,name_,rfl⟩
      change _ = _ at none_
      unfold ImportRead.libraryOf at none_
      dsimp only at none_
      rw [none_] at this
      simp at this
    obtain ⟨k,name_,is⟩ := slot_mem.mp hs
    have lt' : k < d.imports.val.length := by
      have := (List.getElem?_eq_some_iff.mp name_).1
      simpa [ImportRead.namesOf] using this
    have nth := List.getElem?_eq_getElem (show k < gs[j].2.val.length from fits.imports.length_eq ▸ lt')
    obtain ⟨v,found,is',name'⟩ := slot at_ fits nth
    have inside := List.mem_of_getElem? nth
    refine ⟨_,perm.mem_iff.mp (List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? at_,inside⟩),v,found,library at_ fits inside,?_⟩
    rw [name_] at name'
    exact Prod.ext (by rw [is]; dsimp only; omega) (Option.some.inj name')
  · intro l mem s hs
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,there⟩ := List.mem_iff_getElem?.mp hd
    have lt : j < gs.length := h.count ▸ (List.getElem?_eq_some_iff.mp there).1
    obtain ⟨e,there',fits⟩ := h.placed j _ (List.getElem?_eq_getElem lt)
    cases there.symm.trans there'
    obtain ⟨k,name_,is⟩ := slot_mem.mp hs
    have lt' : k < gs[j].2.val.length := by
      rw [fits.imports.length_eq]
      simpa [ImportRead.namesOf] using (List.getElem?_eq_some_iff.mp name_).1
    have parts : room w gs = room w (gs.take j)+((gs[j].2.val.length+1)*w+room w (gs.drop (j+1))) := by
      have split : gs = gs.take j ++ (gs[j] :: gs.drop (j+1)) := by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
      refine (congrArg (room w) split).trans ?_
      rw [room_append]
      simp only [room,List.map_cons,List.sum_cons]
    have row : (k+1)*w ≤ (gs[j].2.val.length+1)*w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul,Nat.mul_comm k,Nat.one_mul] at row
    rw [is,h.slots_size,fits.iat,parts]
    omega

/-- Good names stay so in their libraries. -/
theorem sound {gs : List Library} {needed : List Needed} (named : Named gs) (full : Full gs) (perm : (all gs).Perm needed) (good : Good needed) :
    Sound gs ∧ ∀ g ∈ gs, Clean g.1.val := by
  have borrowed : ∀ g ∈ gs, ∃ n ∈ needed, lower n.dll.bytes.val = lower g.1.val := by
    intro g mem
    obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil _ (full g mem)
    exact ⟨n,perm.mem_iff.mp (List.mem_flatMap.mpr ⟨g,mem,hn⟩),named g mem n hn⟩
  refine ⟨⟨fun n mem => (good.names n (perm.mem_iff.mp mem)).1,fun g mem => ?_,
    (perm.pairwise_iff fun h => Ne.symm h).mpr good.apart⟩,fun g mem => ?_⟩
  · obtain ⟨n,hn,same_⟩ := borrowed g mem
    have len := congrArg List.length same_
    simp only [lower,List.length_map] at len
    have := (good.libraries n hn).1
    unfold Short at this
    omega
  · obtain ⟨n,hn,same_⟩ := borrowed g mem
    intro b hb zero
    have : (0 : Nat) ∈ lower g.1.val := List.mem_map.mpr ⟨b,hb,by simp [zero]⟩
    rw [← same_] at this
    obtain ⟨c,hc,is⟩ := List.mem_map.mp this
    exact (good.libraries n hn).2 c hc (by split at is <;> omega)

theorem width_ok {entry : Std.U64} {width : ThunkWidth} (ran : ThunkWidth.checked entry = ok (.Ok width)) :
    (entry.val = 4 ∧ width = .Pe32) ∨ (entry.val = 8 ∧ width = .Pe32Plus) := by
  unfold ThunkWidth.checked at ran
  split at ran <;> cases same ran
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem wide {t : Idata} {w entry : Std.U64} (run : Idata.entry_width t = ok w) (is : (entry.val = 4 ∧ t.entry = .Pe32) ∨ (entry.val = 8 ∧ t.entry = .Pe32Plus)) :
    w.val = entry.val := by
  unfold Idata.entry_width at run
  rcases is with ⟨e,is⟩ | ⟨e,is⟩ <;> rw [is] at run <;> cases same run <;> exact e.symm

/-- What a planned table at `rva` has to be for its writer. -/
theorem placed {dir_ size ilt iat w : Nat} {gs : List Library} {t : Idata} {rva : Nat} (h : Arranged dir_ size ilt iat w gs t) (clean : ∀ g ∈ gs, Clean g.1.val)
    (names : ∀ n ∈ all gs, n.by_ordinal = false → Clean n.name.bytes.val) (rows : dir_+(20*gs.length+20) ≤ ilt ∧ dir_+(20*gs.length+20) ≤ iat)
    (addresses : ilt+room w gs ≤ iat ∨ iat+room w gs ≤ ilt) (above : 0 < rva) (below : rva+t.size.val < 2^31) :
    ImportTable.Placed t.size.val t.size.val w rva rva t ∧ (ImportTable.table w rva rva t).Pairwise Clear := by
  obtain ⟨apart,inside⟩ := table_clear h rows addresses rva rva
  have origin {k : Nat} {d : DllPlan} (at_ : t.dlls.val[k]? = some d) : ∃ g : Library, gs[k]? = some g ∧ ImportPlaces.Placed dir_ ilt iat w gs k g d := by
    have lt : k < gs.length := h.count ▸ (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨e,there,fits⟩ := h.placed k _ (List.getElem?_eq_getElem lt)
    cases at_.symm.trans there
    exact ⟨_,List.getElem?_eq_getElem lt,fits⟩
  refine ⟨⟨above,above,below,by omega,fun k d at_ => ?_,fun d mem => ?_,fun p mem => by rw [ite_self]; exact inside p mem⟩,apart⟩
  · obtain ⟨g,_,fits⟩ := origin at_
    rw [fits.row,h.directory]
  · obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨g,here,fits⟩ := origin at_
    have hg := List.mem_of_getElem? here
    refine ⟨by rw [fits.called]; exact clean g hg,fun i hi ord => ?_⟩
    obtain ⟨j,lt,is⟩ := List.getElem_of_mem hi
    have lt' : j < g.2.val.length := fits.imports.length_eq ▸ lt
    have copy := fits.imports.get lt' lt
    simp only [List.get_eq_getElem,is] at copy
    rw [copy.called]
    exact names _ (List.mem_flatMap.mpr ⟨g,hg,List.getElem_mem lt'⟩) (by rw [← copy.ordinal]; exact ord)

/-- **A plan for the imports `needed`**: they are in libraries, whose tables follow each other. -/
def Planned (w : Nat) (needed : List Needed) (t : Idata) : Prop := ∃ (size ilt iat : Nat) (gs : List Library), Named gs ∧ Full gs ∧ (all gs).Perm needed ∧
  size = 20*gs.length+20 ∧ size ≤ ilt ∧ ilt+room w gs ≤ iat ∧ Arranged 0 size ilt iat w gs t

theorem planned {gnu : Bool} {needed : Slice Needed} {entry : Std.U64} {t} (ran : plan_inner gnu needed entry = ok (.Ok t))
    (there : needed.val ≠ []) (good : Good needed.val) {machine : PeLink.Machine} (width : entry.val = machine.width) :
    Fits machine t ∧ Planned machine.width needed.val t := by
  unfold plan_inner at ran
  obtain ⟨r,checked,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨wd,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  have wd_ := width_ok checked
  obtain ⟨none_,asked,ran⟩ := bound ran
  cases none_ with
  | true => exact absurd (by simpa using same asked) there
  | false =>
  simp only [Bool.false_eq_true,ite_false] at ran
  obtain ⟨gs,grouped,ran⟩ := bound ran
  obtain ⟨named,full,perm⟩ := group_ok grouped
  obtain ⟨r1,rows,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨size,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨r2,up,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨ilt,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨r3,tables,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨total,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨r4,sum,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨iat,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  have view : (alloc.vec.Vec.deref gs).val = gs.val := PeBytes.viewed gs
  obtain ⟨snd,clean⟩ := sound named full perm good
  obtain ⟨w,run,entry_,arranged⟩ := plan_at_ok (gs := alloc.vec.Vec.deref gs) (by rw [view]; exact snd) ran
  rw [view] at arranged
  have same_ : w.val = machine.width := by rw [← width]; exact wide run (entry_ ▸ wd_)
  have size_ : size.val = (gs.val.length+1)*20 := bytes_ok rows
  have up := (align_ok up).1
  have tables := tables_ok tables
  have sum := add_ok sum
  have addresses : ilt.val+room machine.width gs.val ≤ iat.val := by
    rw [sum,tables,width,view]
  rw [same_] at arranged
  have arranged : Arranged 0 size.val ilt.val iat.val machine.width gs.val t := arranged
  exact ⟨by rw [width,← entry_] at wd_; exact wd_,size.val,ilt.val,iat.val,gs.val,named,full,perm,by omega,up,addresses,arranged⟩

/-- A loader finds the imports of a plan in the bytes that Bald writes for it. -/
def Loads (machine : PeLink.Machine) (needed : List Needed) (rva : Std.U64) (t : Idata) : Prop :=
  ∃ buf, write_inner t rva = ok (.Ok buf) ∧ buf.val.length = t.size.val ∧
    ∀ m : PeLink.Tables.Memory, m.Holds rva.val (raw buf.val) → ∃ libraries, m.imports machine rva.val = .ok libraries ∧
      Given machine.width libraries needed (rva.val+t.iat_off.val) t ∧ ImportTable.Reads m machine rva rva t

theorem loads {needed : List Needed} {t : Idata} {machine : PeLink.Machine} {rva : Std.U64} (fit : Fits machine t) (plan_ : Planned machine.width needed t)
    (good : Good needed) (above : 0 < rva.val) (below : rva.val+t.size.val < 2^31) : Loads machine needed rva t := by
  obtain ⟨size,ilt,iat,gs,named,full,perm,rows,before,addresses,arranged⟩ := plan_
  obtain ⟨_,clean⟩ := sound named full perm good
  obtain ⟨placed_,apart⟩ := placed arranged clean (fun n mem => (good.names n (perm.mem_iff.mp mem)).2) (by omega) (.inl addresses) above below
  obtain ⟨buf,run,len,reads⟩ := write_reads t rva machine fit placed_ apart
  refine ⟨buf,run,len,fun m holds => ?_⟩
  have read := reads m holds
  refine ⟨_,by have := read.1; rw [arranged.directory] at this; exact this,by rw [arranged.slots_from]; exact given arranged named full perm,read⟩

/-- **A new import table gives a program the imports it needs.** Without any, only GNU ld's table is there, and it has no library. -/
theorem planned_reads {gnu : Bool} {needed : Slice Needed} {entry : Std.U64} {t} (ran : plan_inner gnu needed entry = ok (.Ok t))
    (there : needed.val ≠ [] ∨ gnu = true) (good : Good needed.val) {machine : PeLink.Machine} (width : entry.val = machine.width)
    {rva : Std.U64} (above : 0 < rva.val) (below : rva.val+t.size.val < 2^31) : Loads machine needed.val rva t := by
  by_cases empty_ : needed.val = []
  case neg =>
    obtain ⟨fit,plan_⟩ := planned ran empty_ good width
    exact loads fit plan_ good above below
  obtain rfl := there.resolve_left (fun h => h empty_)
  unfold plan_inner at ran
  obtain ⟨r,checked,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨wd,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  have wd_ := width_ok checked
  obtain ⟨none_,asked,ran⟩ := bound ran
  cases none_ with
  | false => exact absurd empty_ (by simpa using same asked)
  | true =>
  simp only [ite_true] at ran
  obtain ⟨r1,up,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨sz,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨sz',e',rfl⟩ | ⟨e,e',rfl⟩ := branched.mp go
  case inr => cases e'
  cases e'
  obtain ⟨hm,_,ran⟩ := bound ran
  cases same ran
  have big : 20 ≤ sz.val := (align_ok up).1
  rw [width] at wd_
  obtain ⟨buf,run,len,reads⟩ := write_reads (⟨sz,0#u64,sz,0#u64,0#u64,hm,wd,alloc.vec.Vec.new DllPlan,false⟩) rva machine wd_
    ⟨above,above,below,by dsimp only at below ⊢; omega,by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by
      simpa [ImportTable.table,ImportTable.nullPart,ImportWrites.parts,alloc.vec.Vec.new] using big⟩
    (by simp [ImportTable.table,ImportWrites.parts,alloc.vec.Vec.new])
  refine ⟨buf,run,len,fun m holds => ?_⟩
  have read := reads m holds
  exact ⟨[],by simpa [alloc.vec.Vec.new] using read.1,⟨by simp [empty_],by simp,by simp⟩,read⟩

/-- **The same holds after the table joined another section**, for which it may have moved a little. -/
theorem aligned_reads {gnu : Bool} {needed : Slice Needed} {entry : Std.U64} {t t'} (ran : plan_inner gnu needed entry = ok (.Ok t))
    (there : needed.val ≠ []) (good : Good needed.val) {machine : PeLink.Machine} (width : entry.val = machine.width)
    {base : Std.U64} (moved : Idata.align_tables t base = ok t') (small : t.size.val < 2^61) (low : base.val < 2^61)
    {rva : Std.U64} (above : 0 < rva.val) (below : rva.val+t'.size.val < 2^31) : Loads machine needed.val rva t' := by
  obtain ⟨fit,size,ilt,iat,gs,named,full,perm,rows,before,addresses,arranged⟩ := planned ran there good width
  obtain ⟨power,w,run,same_⟩ := fit.wide
  rw [← same_] at arranged addresses power
  obtain ⟨entry_,ilt',iat',rows',addresses',arranged'⟩ := ImportMoved.aligned_ok arranged before addresses run power small low moved
  rw [same_] at arranged' addresses'
  exact loads (by unfold Fits; rw [entry_]; exact fit) ⟨size,ilt',iat',gs,named,full,perm,rows,rows',addresses',arranged'⟩ good above below

#print axioms aligned_reads
#print axioms planned_reads
#print axioms given
#print axioms sound
#print axioms planned
#print axioms loads
end ImportPlanned
