import DelayPlaces

/-! **The whole plan of delayed imports**: a library for each group, tables one after another, names behind them, and code in its own section. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_delay_import
open bald_pe_import (Needed)
open std.collections.hash.map (HashMap)
open PartialLoop (bound returns next_element pushed)
open ParseRun (same branched)
open MapLooks (look)
open DelayStore (width)
open DelayPlaces
namespace DelayArranged
set_option linter.unusedSimpArgs false

/-- The imports of all libraries. -/
abbrev all (gs : List Library) : List Needed := gs.flatMap fun g => g.2.val

/-- What names of imports and libraries owe: they fit in memory, and no symbol comes twice. -/
structure Sound (gs : List Library) : Prop where
  names : ∀ n ∈ all gs, Short n.name
  libraries : ∀ g ∈ gs, g.1.val.length < 2^62
  apart : (all gs).Pairwise fun a b => a.symbol ≠ b.symbol

/-- The size of a resolver. -/
def resolverSize : Machine → Nat | .I386 => 17 | .Amd64 => 119 | .Arm64 => 116

/-- A library as the plan has it, but not where its name is. The writable data has eight bytes for each of the `n` libraries in front of the slots,
and the read-only data a directory of `dir` bytes in front of the lookup tables. -/
structure Placed (machine : Machine) (dir n : Nat) (gs : List Library) (j : Nat) (g : Library) (d : Dll) : Prop where
  called : d.name.bytes.val = g.1.val
  row : d.descriptor.val = 32*j
  handle : d.module.val = 8*j
  int : d.int.val = dir+room (width machine) (gs.take j)
  iat : d.iat.val = 8*n+room (width machine) (gs.take j)
  unload : d.unload = none
  imports : List.Forall₂ Copies g.2.val d.imports.val

/-- The thunks of each library in order, with its resolver behind them. -/
def Resolved (machine : Machine) : Nat → List Dll → Nat → Prop
  | a, [], b => a = b
  | a, d :: ds, b => Coded (thunkSize machine) a d.imports.val d.resolver.val ∧ Resolved machine (d.resolver.val+resolverSize machine) ds b

theorem Resolved.append {machine : Machine} : ∀ {ds : List Dll} {d : Dll} {a b c : Nat}, Resolved machine a ds b → Resolved machine b [d] c → Resolved machine a (ds ++ [d]) c
  | [], _, _, _, _, h, k => by cases h; exact k
  | _ :: _, _, _, _, _, ⟨own,rest⟩, k => ⟨own,rest.append k⟩

/-- **How the plan `t` puts the libraries `gs`.** -/
structure Arranged (machine : Machine) (gs : List Library) (t : Plan) : Prop where
  kind : t.machine = machine
  directory : t.directory_size.val = if gs.length = 0 then 0 else 32*gs.length+32
  writable : t.writable_size.val = 8*gs.length+room (width machine) gs
  count : t.dlls.val.length = gs.length
  placed : ∀ (j : Nat) (g : Library), gs[j]? = some g → ∃ d, t.dlls.val[j]? = some d ∧ Placed machine t.directory_size.val gs.length gs j g d
  texts : ∃ second, Hinted (t.directory_size.val+room (width machine) gs) (t.dlls.val.flatMap fun d => d.imports.val) second ∧ Strung second t.dlls.val t.size.val
  code : Resolved machine 0 t.dlls.val t.text_size.val
  slots : ∀ (j : Nat) (g : Library) (k : Nat) (n : Needed), gs[j]? = some g → g.2.val[k]? = some n →
    ∃ v, look t.slots n.symbol = some v ∧ v.val = 8*gs.length+room (width machine) (gs.take j)+k*width machine
  small : t.size.val < 2^32 ∧ t.writable_size.val < 2^32 ∧ t.text_size.val < 2^32

theorem resolver_ok {m : Machine} {v : Std.U64} (ran : resolver_size m = ok v) : v.val = resolverSize m := by
  unfold resolver_size at ran
  cases m <;>
  · obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    cases same ran
    refine (ParseRun.widened64 _).trans ?_
    simp [resolverSize]

private theorem copied (s : bstr.bstr.BStr) {b : bstr.bstring.BString} (ran : bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from s = ok b) :
    b.bytes.val = s.val := by
  obtain ⟨v,run,e⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (fun _ _ => rfl))
  subst e
  have : bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from s = ok ⟨⟨s⟩⟩ := by
    simp [bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from,alloc.slice.Slice.to_vec,run,bstr.bstring.BString.new,
      bstr.bstring.BString.Insts.CoreConvertFromVecU8.from]
  cases same (this.symm.trans ran)
  rfl

private theorem Resolved.moved {machine : Machine} {ds es : List Dll} (h : List.Forall₂ Moved ds es) : ∀ {a b : Nat}, Resolved machine a ds b → Resolved machine a es b := by
  induction h with
  | nil => exact id
  | cons one _ ih =>
    obtain ⟨_,rfl⟩ := one
    rintro a b ⟨own,rest⟩
    exact ⟨own,ih rest⟩

private theorem same_imports {ds es : List Dll} (h : List.Forall₂ Moved ds es) : (es.flatMap fun d => d.imports.val) = ds.flatMap fun d => d.imports.val := by
  induction h with
  | nil => rfl
  | cons one _ ih => obtain ⟨_,rfl⟩ := one; simp only [List.flatMap_cons,ih]

private theorem small_ok {v m : Std.U64} (is : lift (UScalar.cast .U64 core.num.U32.MAX) = ok m) (no : ¬v > m) : v.val < 2^32 := by
  have : m.val = 2^32-1 := by rw [← same is]; decide +kernel
  have : ¬m.val < v.val := no
  omega

/-- The loop over the libraries. -/
theorem libraries_ok {gs : Slice Library} {machine : Machine} {guard : Bool} {w dir modules writable names : Std.U64} {t} (sound : Sound gs.val)
    (wide : w.val = width machine) (handles : modules.val = 8*gs.val.length)
    (ran : place.place_loop ⟨gs,0⟩ machine guard w dir modules writable names 0#u64 ⟨[]⟩ ⟨[]⟩ (alloc.vec.Vec.with_capacity Dll gs.len) 0#u64 = ok (.Ok t)) :
    t.machine = machine ∧ t.directory_size = dir ∧ t.writable_size = writable ∧ t.dlls.val.length = gs.val.length ∧
      (∀ (j : Nat) (g : Library), gs.val[j]? = some g → ∃ d, t.dlls.val[j]? = some d ∧ Placed machine dir.val gs.val.length gs.val j g d) ∧
      (∃ second, Hinted names.val (t.dlls.val.flatMap fun d => d.imports.val) second ∧ Strung second t.dlls.val t.size.val) ∧
      Resolved machine 0 t.dlls.val t.text_size.val ∧
      (∀ (j : Nat) (g : Library) (k : Nat) (n : Needed), gs.val[j]? = some g → g.2.val[k]? = some n →
        ∃ v, look t.slots n.symbol = some v ∧ v.val = 8*gs.val.length+room (width machine) (gs.val.take j)+k*width machine) ∧
      t.size.val < 2^32 ∧ t.writable_size.val < 2^32 ∧ t.text_size.val < 2^32 := by
  unfold place.place_loop at ran
  refine returns (fun s => s.1.slice = gs ∧ s.1.i ≤ gs.val.length ∧ s.2.2.2.2.2.2.val = room (width machine) (gs.val.take s.1.i) ∧ s.2.2.2.2.2.1.val.length = s.1.i ∧
      (∀ (j : Nat) (g : Library), j < s.1.i → gs.val[j]? = some g → ∃ d, s.2.2.2.2.2.1.val[j]? = some d ∧ Placed machine dir.val gs.val.length gs.val j g d) ∧
      Hinted names.val (s.2.2.2.2.2.1.val.flatMap fun d => d.imports.val) s.2.1.val ∧ Resolved machine 0 s.2.2.2.2.2.1.val s.2.2.1.val ∧
      ∀ (j : Nat) (g : Library) (k : Nat) (n : Needed), j < s.1.i → gs.val[j]? = some g → g.2.val[k]? = some n →
        ∃ v, look s.2.2.2.1 n.symbol = some v ∧ v.val = 8*gs.val.length+room (width machine) (gs.val.take j)+k*width machine)
    (fun r => ∀ t, r = .Ok t → t.machine = machine ∧ t.directory_size = dir ∧ t.writable_size = writable ∧ t.dlls.val.length = gs.val.length ∧
      (∀ (j : Nat) (g : Library), gs.val[j]? = some g → ∃ d, t.dlls.val[j]? = some d ∧ Placed machine dir.val gs.val.length gs.val j g d) ∧
      (∃ second, Hinted names.val (t.dlls.val.flatMap fun d => d.imports.val) second ∧ Strung second t.dlls.val t.size.val) ∧
      Resolved machine 0 t.dlls.val t.text_size.val ∧
      (∀ (j : Nat) (g : Library) (k : Nat) (n : Needed), gs.val[j]? = some g → g.2.val[k]? = some n →
        ∃ v, look t.slots n.symbol = some v ∧ v.val = 8*gs.val.length+room (width machine) (gs.val.take j)+k*width machine) ∧
      t.size.val < 2^32 ∧ t.writable_size.val < 2^32 ∧ t.text_size.val < 2^32) ?_ ?_ ran t rfl
  case refine_2 =>
    exact ⟨rfl,by simp,by simp [room],by simp [alloc.vec.Vec.with_capacity],by simp,by simp [alloc.vec.Vec.with_capacity,Hinted],
      by simp [alloc.vec.Vec.with_capacity,Resolved],by simp⟩
  rintro ⟨it,tx,cd,m,m1,ds,used⟩ r ⟨whole,within,used_,count,placed,hinted,coded,slots⟩ ran
  dsimp only at whole within used_ count placed hinted coded slots
  unfold place.place_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  obtain ⟨same_,stop,go⟩ := next_element _ took
  cases o with
  | none =>
    have over := (stop rfl).1
    rw [whole] at over
    have at_end : it.i = gs.val.length := Nat.le_antisymm within over
    obtain ⟨⟨s,put⟩,e,ran⟩ := bound ran
    cases same e
    obtain ⟨⟨r1,s1⟩,strings,ran⟩ := bound ran
    obtain ⟨cf,go1,ran⟩ := bound ran
    obtain ⟨last,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨m1,most1,ran⟩ := bound ran
    rcases ParseRun.tested ran with ⟨_,ran⟩ | ⟨no1,ran⟩
    · cases same ran; rintro t h; cases h
    obtain ⟨m2,most2,ran⟩ := bound ran
    rcases ParseRun.tested ran with ⟨_,ran⟩ | ⟨no2,ran⟩
    · cases same ran; rintro t h; cases h
    obtain ⟨m3,most3,ran⟩ := bound ran
    rcases ParseRun.tested ran with ⟨_,ran⟩ | ⟨no3,ran⟩
    · cases same ran; rintro t h; cases h
    cases same ran
    rintro t ⟨⟩
    have lib_short : ∀ d ∈ ds.val, Short d.name := by
      intro d mem
      obtain ⟨j,lt,is⟩ := List.getElem_of_mem mem
      have lt' : j < gs.val.length := by omega
      obtain ⟨e,at_,fits⟩ := placed j _ (by omega) (List.getElem?_eq_getElem lt')
      rw [List.getElem?_eq_getElem lt,is] at at_
      cases at_
      unfold Short
      rw [fits.called]
      exact sound.libraries _ (List.getElem_mem lt')
    obtain ⟨moved,strung⟩ := names_ok (ds := (alloc.vec.Vec.deref_mut ds).1) lib_short strings
    have moved : List.Forall₂ Moved ds.val s1.val := moved
    refine ⟨rfl,rfl,rfl,by change s1.val.length = _; rw [← moved.length_eq,count,at_end],fun j g at_ => ?_,⟨tx.val,?_,strung⟩,coded.moved moved,fun j g k n at_ => ?_,
      small_ok most1 no1,small_ok most2 no2,small_ok most3 no3⟩
    · have small := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨e,there,fits⟩ := placed j g (by omega) at_
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp there
      have lt' : j < s1.val.length := moved.length_eq ▸ lt
      obtain ⟨_,turned⟩ := moved.get lt lt'
      simp only [List.get_eq_getElem,is] at turned
      exact ⟨_,List.getElem?_eq_getElem lt',by rw [turned]; exact ⟨fits.called,fits.row,fits.handle,fits.int,fits.iat,fits.unload,fits.imports⟩⟩
    · change Hinted _ (s1.val.flatMap fun d => d.imports.val) _
      rw [same_imports moved]
      exact hinted
    · have small := (List.getElem?_eq_some_iff.mp at_).1
      exact slots j g k n (by omega) at_
  | some g =>
    obtain ⟨here,more⟩ := go g rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have mem : g ∈ gs.val := List.mem_of_getElem? here
    -- Each sum has a value, or the plan has an error.
    obtain ⟨index,isi,ran⟩ := bound ran
    have isi : index.val = it.i := by rw [← same isi,ParseRun.widened64,← count]; rfl
    obtain ⟨r1,s1,ran⟩ := bound ran
    obtain ⟨cf,go1,ran⟩ := bound ran
    obtain ⟨iat,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨⟨r2,p'⟩,s2,ran⟩ := bound ran
    obtain ⟨cf,go2,ran⟩ := bound ran
    obtain ⟨entries,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go2
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨rs,sized,ran⟩ := bound ran
    obtain ⟨r3,s3,ran⟩ := bound ran
    obtain ⟨cf,go3,ran⟩ := bound ran
    obtain ⟨code',rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go3
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨r4,s4,ran⟩ := bound ran
    obtain ⟨cf,go4,ran⟩ := bound ran
    obtain ⟨row,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go4
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨r5,s5,ran⟩ := bound ran
    obtain ⟨cf,go5,ran⟩ := bound ran
    obtain ⟨handle,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go5
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨r6,s6,ran⟩ := bound ran
    obtain ⟨cf,go6,ran⟩ := bound ran
    obtain ⟨lookup,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go6
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    obtain ⟨b,name_,ran⟩ := bound ran
    obtain ⟨ds',push,ran⟩ := bound ran
    obtain ⟨r7,s7,ran⟩ := bound ran
    obtain ⟨cf,go7,ran⟩ := bound ran
    obtain ⟨bytes,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go7
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨r8,s8,ran⟩ := bound ran
    obtain ⟨cf,go8,ran⟩ := bound ran
    obtain ⟨used',rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go8
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    cases same ran
    have parts : all gs.val = all (gs.val.take it.i) ++ (g.2.val ++ all (gs.val.drop (it.i+1))) := by
      unfold all
      rw [← List.flatMap_cons (f := fun g : Library => g.2.val),← is,← List.drop_eq_getElem_cons lt,← List.flatMap_append,List.take_append_drop]
    have apart := sound.apart
    rw [parts] at apart
    obtain ⟨_,later,cross⟩ := List.pairwise_append.mp apart
    have own := (List.pairwise_append.mp later).1
    have view : g.2.deref.val = g.2.val := PeBytes.viewed _
    obtain ⟨copies,hints,thunks,here_slots,others⟩ := imports_ok (ns := g.2.deref)
      (fun n mn => sound.names n (List.mem_flatMap.mpr ⟨g,mem,view ▸ mn⟩)) (by rw [view]; exact own) s2
    rw [view] at copies here_slots others
    have push := pushed _ push
    have more : it'.i = it.i+1 := more
    have iat_ : iat.val = 8*gs.val.length+room (width machine) (gs.val.take it.i) := by rw [sum_val s1,handles,used_]
    refine ⟨same_.trans whole,by dsimp only; omega,?_,by dsimp only; rw [push,List.length_append,count,more]; rfl,fun j h small at_ => ?_,?_,?_,
      fun j h k n small at_ there => ?_⟩
    · dsimp only
      rw [sum_val s8,size_ok s7,used_,more,List.take_succ_eq_append_getElem lt,room_append,is,wide]
      simp [room]
    · dsimp only at small ⊢
      rw [push]
      by_cases last : j = it.i
      · subst last
        cases Option.some.inj (here.symm.trans at_)
        refine ⟨_,by rw [List.getElem?_append_right (Nat.le_of_eq count),count]; simp; rfl,?_⟩
        have rows : (32#u64 : Std.U64).val = 32 := rfl
        have eight : (8#u64 : Std.U64).val = 8 := rfl
        refine ⟨copied _ name_,?_,?_,by rw [sum_val s6,used_],iat_,rfl,copies⟩
        · dsimp only
          rw [product_val s4,isi,rows]; omega
        · dsimp only
          rw [product_val s5,isi,eight]; omega
      · obtain ⟨d,at',fits⟩ := placed j h (by omega) at_
        exact ⟨d,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1]; exact at',fits⟩
    · dsimp only
      rw [push,List.flatMap_append]
      refine hinted.append ?_
      simpa using hints
    · dsimp only
      rw [push]
      exact coded.append ⟨thunks,by rw [sum_val s3,resolver_ok sized]; rfl⟩
    · dsimp only at small ⊢
      by_cases last : j = it.i
      · subst last
        cases Option.some.inj (here.symm.trans at_)
        obtain ⟨v,looked,val⟩ := here_slots k n there
        exact ⟨v,looked,by rw [val,iat_]⟩
      · obtain ⟨v,looked,val⟩ := slots j h k n (by omega) at_ there
        refine ⟨v,?_,val⟩
        rw [others,looked]
        intro n' mn eq
        have earlier : n ∈ all (gs.val.take it.i) := by
          refine List.mem_flatMap.mpr ⟨h,?_,List.mem_of_getElem? there⟩
          exact List.mem_of_getElem? (i := j) (by rw [List.getElem?_take_of_lt (by omega)]; exact at_)
        exact cross n earlier n' (List.mem_append_left _ mn) eq.symm

theorem place_ok {gs : Slice Library} {machine : Machine} {guard : Bool} {t} (sound : Sound gs.val) (ran : place.place gs machine guard = ok (.Ok t)) :
    Arranged machine gs.val t := by
  unfold place.place at ran
  obtain ⟨w,wide,ran⟩ := bound ran
  have wide := width_val wide
  obtain ⟨count,isc,ran⟩ := bound ran
  have isc : count.val = gs.val.length := by rw [← same isc,ParseRun.widened64]; rfl
  obtain ⟨r1,s1,ran⟩ := bound ran
  obtain ⟨cf,go1,ran⟩ := bound ran
  obtain ⟨dir,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨r2,s2,ran⟩ := bound ran
  obtain ⟨cf,go2,ran⟩ := bound ran
  obtain ⟨modules,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go2
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨r3,s3,ran⟩ := bound ran
  obtain ⟨cf,go3,ran⟩ := bound ran
  obtain ⟨tables,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go3
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨r4,s4,ran⟩ := bound ran
  obtain ⟨cf,go4,ran⟩ := bound ran
  obtain ⟨writable,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go4
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨r5,s5,ran⟩ := bound ran
  obtain ⟨cf,go5,ran⟩ := bound ran
  obtain ⟨names,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go5
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  have dir_ := directory_ok s1
  have tables_ := tables_ok s3
  have eight : (8#u64 : Std.U64).val = 8 := rfl
  have handles : modules.val = 8*gs.val.length := by rw [product_val s2,isc,eight]; omega
  rw [isc] at dir_
  rw [wide] at tables_
  obtain ⟨a,b,c,d,e,⟨second,f,g⟩,h,i,j⟩ := libraries_ok sound wide handles ran
  exact ⟨a,by rw [b,dir_],by rw [c,sum_val s4,handles,tables_],d,by rw [b]; exact e,⟨second,by rw [b,← tables_,← sum_val s5]; exact f,g⟩,h,i,j⟩

#print axioms libraries_ok
#print axioms place_ok
end DelayArranged
