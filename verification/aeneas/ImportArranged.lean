import ImportPlaces

/-! **The whole plan of an import table**: a library for each group, tables one after another, and then hints and names. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_import
open std.collections.hash.map (HashMap)
open PartialLoop (bound returns next_element pushed)
open ParseRun (same branched)
open MapLooks (look)
open ImportSizes ImportGroups ImportPlaces
namespace ImportArranged
set_option linter.unusedSimpArgs false

/-- The imports of all libraries. -/
abbrev all (gs : List Library) : List Needed := gs.flatMap fun g => g.2.val

/-- What names of imports and libraries owe: they fit in memory, and no symbol comes twice. -/
structure Sound (gs : List Library) : Prop where
  names : ∀ n ∈ all gs, Short n.name
  libraries : ∀ g ∈ gs, g.1.val.length < 2^62
  apart : (all gs).Pairwise fun a b => a.symbol ≠ b.symbol

/-- **How the plan `t` puts the libraries `gs`.** The rows are from `dir` on, lookup tables from `ilt`, address tables from `iat`. -/
structure Arranged (dir size ilt iat w : Nat) (gs : List Library) (t : Idata) : Prop where
  directory : t.dir_off.val = dir
  extent : t.dir_size.val = size
  whole : t.detached = false
  slots_from : t.iat_off.val = iat
  slots_size : t.iat_size.val = room w gs
  count : t.dlls.val.length = gs.length
  placed : ∀ (j : Nat) (g : Library), gs[j]? = some g → ∃ d, t.dlls.val[j]? = some d ∧ Placed dir ilt iat w gs j g d
  texts : ∃ first second, dir+size ≤ first ∧ ilt+room w gs ≤ first ∧ iat+room w gs ≤ first ∧
    Hinted first (t.dlls.val.flatMap fun d => d.imports.val) second ∧ Strung second t.dlls.val t.size.val
  slots : ∀ (j : Nat) (g : Library) (k : Nat) (n : Needed), gs[j]? = some g → g.2.val[k]? = some n →
    ∃ v, look t.iat_slots n.symbol = some v ∧ v.val = room w (gs.take j)+k*w

private theorem copied (s : bstr.bstr.BStr) {b : bstr.bstring.BString} (ran : bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from s = ok b) :
    b.bytes.val = s.val := by
  obtain ⟨v,run,e⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (fun _ _ => rfl))
  subst e
  have : bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from s = ok ⟨⟨s⟩⟩ := by
    simp [bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from,alloc.slice.Slice.to_vec,run,bstr.bstring.BString.new,
      bstr.bstring.BString.Insts.CoreConvertFromVecU8.from]
  cases same (this.symm.trans ran)
  rfl

/-- The loop over the libraries. -/
theorem libraries_ok {gs : Slice Library} {dir size ilt iat w tables text : Std.U64} {width : ThunkWidth} {t} (sound : Sound gs.val)
    (ran : plan_at_loop ⟨gs,0⟩ dir size ilt iat width w tables text ⟨[]⟩ (alloc.vec.Vec.with_capacity DllPlan gs.len) 0#u64 = ok (.Ok t)) :
    t.entry = width ∧ t.dir_off = dir ∧ t.dir_size = size ∧ t.detached = false ∧ t.iat_off = iat ∧ t.iat_size = tables ∧ t.dlls.val.length = gs.val.length ∧
      (∀ (j : Nat) (g : Library), gs.val[j]? = some g → ∃ d, t.dlls.val[j]? = some d ∧ Placed dir.val ilt.val iat.val w.val gs.val j g d) ∧
      (∃ second, Hinted text.val (t.dlls.val.flatMap fun d => d.imports.val) second ∧ Strung second t.dlls.val t.size.val) ∧
      ∀ (j : Nat) (g : Library) (k : Nat) (n : Needed), gs.val[j]? = some g → g.2.val[k]? = some n →
        ∃ v, look t.iat_slots n.symbol = some v ∧ v.val = room w.val (gs.val.take j)+k*w.val := by
  unfold plan_at_loop at ran
  refine returns (fun s => s.1.slice = gs ∧ s.1.i ≤ gs.val.length ∧ s.2.2.2.2.val = room w.val (gs.val.take s.1.i) ∧ s.2.2.2.1.val.length = s.1.i ∧
      (∀ (j : Nat) (g : Library), j < s.1.i → gs.val[j]? = some g → ∃ d, s.2.2.2.1.val[j]? = some d ∧ Placed dir.val ilt.val iat.val w.val gs.val j g d) ∧
      Hinted text.val (s.2.2.2.1.val.flatMap fun d => d.imports.val) s.2.1.val ∧
      ∀ (j : Nat) (g : Library) (k : Nat) (n : Needed), j < s.1.i → gs.val[j]? = some g → g.2.val[k]? = some n →
        ∃ v, look s.2.2.1 n.symbol = some v ∧ v.val = room w.val (gs.val.take j)+k*w.val)
    (fun r => ∀ t, r = .Ok t → t.entry = width ∧ t.dir_off = dir ∧ t.dir_size = size ∧ t.detached = false ∧ t.iat_off = iat ∧ t.iat_size = tables ∧ t.dlls.val.length = gs.val.length ∧
      (∀ (j : Nat) (g : Library), gs.val[j]? = some g → ∃ d, t.dlls.val[j]? = some d ∧ Placed dir.val ilt.val iat.val w.val gs.val j g d) ∧
      (∃ second, Hinted text.val (t.dlls.val.flatMap fun d => d.imports.val) second ∧ Strung second t.dlls.val t.size.val) ∧
      ∀ (j : Nat) (g : Library) (k : Nat) (n : Needed), gs.val[j]? = some g → g.2.val[k]? = some n →
        ∃ v, look t.iat_slots n.symbol = some v ∧ v.val = room w.val (gs.val.take j)+k*w.val) ?_ ?_ ran t rfl
  case refine_2 =>
    exact ⟨rfl,by simp,by simp [room],by simp [alloc.vec.Vec.with_capacity],by simp,by simp [alloc.vec.Vec.with_capacity,Hinted],by simp⟩
  rintro ⟨it,tx,m,ds,used⟩ r ⟨whole,within,used_,count,placed,hinted,slots⟩ ran
  dsimp only at whole within used_ count placed hinted slots
  unfold plan_at_loop.body at ran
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
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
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
    have same_imports : (ds.val.flatMap fun d => d.imports.val) = s1.val.flatMap fun d => d.imports.val := by
      clear * - moved
      generalize ds.val = xs at moved
      generalize s1.val = ys at moved
      induction moved with
      | nil => rfl
      | cons h _ ih => simp only [List.flatMap_cons,ih,h.2.2.2.2]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,by change s1.val.length = _; rw [← moved.length_eq,count,at_end],fun j g at_ => ?_,⟨tx.val,?_,strung⟩,fun j g k n at_ => ?_⟩
    · have small := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨e,there,fits⟩ := placed j g (by omega) at_
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp there
      have lt' : j < s1.val.length := moved.length_eq ▸ lt
      exact ⟨_,List.getElem?_eq_getElem lt',fits.moved (is ▸ moved.get lt lt')⟩
    · change Hinted _ (s1.val.flatMap fun d => d.imports.val) _
      rw [← same_imports]
      exact hinted
    · have small := (List.getElem?_eq_some_iff.mp at_).1
      exact slots j g k n (by omega) at_
  | some g =>
    obtain ⟨here,more⟩ := go g rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have mem : g ∈ gs.val := List.mem_of_getElem? here
    -- Each sum has a value, or the plan has an error.
    obtain ⟨r2,s2,ran⟩ := bound ran
    obtain ⟨cf,go2,ran⟩ := bound ran
    obtain ⟨rows,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go2
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨r3,s3,ran⟩ := bound ran
    obtain ⟨cf,go3,ran⟩ := bound ran
    obtain ⟨row,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go3
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    obtain ⟨b,name_,ran⟩ := bound ran
    obtain ⟨r4,s4,ran⟩ := bound ran
    obtain ⟨cf,go4,ran⟩ := bound ran
    obtain ⟨lookup,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go4
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨r1,s1,ran⟩ := bound ran
    obtain ⟨cf,go1,ran⟩ := bound ran
    obtain ⟨first,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨⟨r5,tx',m'⟩,s5,ran⟩ := bound ran
    obtain ⟨cf,go5,ran⟩ := bound ran
    obtain ⟨ps,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go5
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨ds',push,ran⟩ := bound ran
    obtain ⟨r6,s6,ran⟩ := bound ran
    obtain ⟨cf,go6,ran⟩ := bound ran
    obtain ⟨bytes,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go6
    case inr => obtain ⟨_,back,ran⟩ := bound ran; cases same ran; rintro t rfl; exact (ParseRun.residual back).elim
    obtain ⟨r7,s7,ran⟩ := bound ran
    obtain ⟨cf,go7,ran⟩ := bound ran
    obtain ⟨used',rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go7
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
    obtain ⟨copies,hints,here_slots,others⟩ := imports_ok (ns := g.2.deref)
      (fun n mn => sound.names n (List.mem_flatMap.mpr ⟨g,mem,view ▸ mn⟩)) (by rw [view]; exact own) s5
    rw [view] at copies here_slots others
    have push := pushed _ push
    have more : it'.i = it.i+1 := more
    refine ⟨same_.trans whole,by dsimp only; omega,?_,by dsimp only; rw [push,List.length_append,count,more]; rfl,fun j h small at_ => ?_,?_,
      fun j h k n small at_ there => ?_⟩
    · dsimp only
      rw [add_ok s7,bytes_ok s6,used_,more,List.take_succ_eq_append_getElem lt,room_append,is]
      simp [room]
    · dsimp only at small ⊢
      rw [push]
      by_cases last : j = it.i
      · subst last
        cases Option.some.inj (here.symm.trans at_)
        refine ⟨_,by rw [List.getElem?_append_right (Nat.le_of_eq count),count]; simp; rfl,?_⟩
        refine ⟨copied _ name_,?_,by rw [add_ok s4,used_],by rw [add_ok s1,used_],copies⟩
        dsimp only
        rw [add_ok s3,bytes_ok s2]
        change _+(ds.val.length+0)*20 = _
        rw [count]
        omega
      · obtain ⟨d,at',fits⟩ := placed j h (by omega) at_
        exact ⟨d,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1]; exact at',fits⟩
    · dsimp only
      rw [push,List.flatMap_append]
      refine hinted.append ?_
      simpa using hints
    · dsimp only at small ⊢
      by_cases last : j = it.i
      · subst last
        cases Option.some.inj (here.symm.trans at_)
        obtain ⟨v,looked,val⟩ := here_slots k n there
        exact ⟨v,looked,by rw [val,used_]⟩
      · obtain ⟨v,looked,val⟩ := slots j h k n (by omega) at_ there
        refine ⟨v,?_,val⟩
        rw [others,looked]
        intro n' mn eq
        have earlier : n ∈ all (gs.val.take it.i) := by
          refine List.mem_flatMap.mpr ⟨h,?_,List.mem_of_getElem? there⟩
          exact List.mem_of_getElem? (i := j) (by rw [List.getElem?_take_of_lt (by omega)]; exact at_)
        exact cross n earlier n' (List.mem_append_left _ mn) eq.symm

theorem plan_at_ok {gs : Slice Library} {dir size ilt iat : Std.U64} {width : ThunkWidth} {t} (sound : Sound gs.val)
    (ran : plan_at gs dir size ilt iat width = ok (.Ok t)) :
    ∃ w : Std.U64, Idata.entry_width t = ok w ∧ t.entry = width ∧ Arranged dir.val size.val ilt.val iat.val w.val gs.val t := by
  unfold plan_at at ran
  obtain ⟨w,wide,ran⟩ := bound ran
  obtain ⟨r1,tables,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨total,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨r2,ends1,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨end1,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨r3,ends2,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨end2,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨m1,most1,ran⟩ := bound ran
  obtain ⟨r4,ends3,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨end3,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  obtain ⟨text,most2,ran⟩ := bound ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  have total_ := tables_ok tables
  have top (a b : Std.U64) {c} (h : lift (core.cmp.impls.OrdU64.max a b) = ok c) : a.val ≤ c.val ∧ b.val ≤ c.val := by
    rw [← same h]
    simp only [core.cmp.impls.OrdU64.max]
    split <;> rename_i h <;> simp [UScalar.lt_equiv] at h ⊢ <;> omega
  have m1_ := top _ _ most1
  have m2_ := top _ _ most2
  have e1 := add_ok ends1
  have e2 := add_ok ends2
  have e3 := add_ok ends3
  obtain ⟨a,b,b1,b2,c,d,e,f,⟨second,g,h⟩,i⟩ := libraries_ok sound ran
  refine ⟨w,?_,a,by rw [b],by rw [b1],b2,by rw [c],by rw [d,total_],e,f,⟨text.val,second,by omega,by omega,by omega,g,h⟩,i⟩
  unfold Idata.entry_width
  rw [a]
  exact wide

#print axioms plan_at_ok
#print axioms libraries_ok
end ImportArranged
