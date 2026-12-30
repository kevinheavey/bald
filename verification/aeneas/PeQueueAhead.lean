import PeQueueFirsts
import PeQueueFill

/-! What each object of the command line adds to those before it, worked out ahead by every worker (`Fresh::of_command_line`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Job Skim News)
open PeLevelRust (saturates add_checked add_usize cast_long short32)
open bald_pe_extract_fresh (Fresh)
open bald_pe_extract_types (ArchiveSymbols)

def short (l : List Std.U32) : List Nat := l.map (·.val)

/-- **`Fresh::of_object`** leaves out the names that have an earlier place. -/
theorem of_object_ok (wide : System.Platform.numBits = 64) {object : ArchiveSymbols} {first0 first1 : Slice Std.U32} {a b : Std.Usize} {f : Fresh}
    (h : bald_pe_extract_fresh.Fresh.of_object object (first0,first1) (a,b) = ok f) (len0 : first0.val.length < 2^32) (_len1 : first1.val.length < 2^32)
    (_small : a.val + object.defined.val.length < 2^64) :
    short f.defined.val = (names object.defined.val).filter (fun id => decide (a.val ≤ entryAt first0.val id)) ∧
      short f.undefined.val = (names object.undefined.val).filter (fun id => decide (b.val ≤ entryAt first1.val id) && decide (a.val + object.defined.val.length ≤ entryAt first0.val id)) := by
  unfold bald_pe_extract_fresh.Fresh.of_object at h
  dsimp only at h
  obtain ⟨stop,add,h⟩ := bind_ok.mp h
  have stop_ : stop.val = a.val + object.defined.val.length := by
    have len : (alloc.vec.Vec.len object.defined).val = object.defined.val.length := by simp
    rw [← len]
    first
    | exact add_checked add
    | exact add_usize wide add (by rw [len]; exact _small)
  obtain ⟨new,start,h⟩ := bind_ok.mp h
  have new_ : new.defined.val = [] ∧ new.undefined.val = [] := by
    unfold bald_pe_extract_fresh.Fresh.Insts.CoreDefaultDefault.default at start
    obtain ⟨v,one,start⟩ := bind_ok.mp start
    cases same start
    cases same one
    exact ⟨rfl,rfl⟩
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨new1,ran,h⟩ := bind_ok.mp h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  have look : ∀ {s : Slice Std.U32} {id : Std.Usize} {w : Std.U32}, Slice.index_usize s id = ok w → id.val < s.val.length ∧ entryAt s.val id.val = w.val := by
    intro s id w get
    unfold Slice.index_usize at get
    split at get
    · simp at get
    · rename_i y e
      cases same get
      rw [Slice.getElem?_Usize_eq] at e
      exact ⟨(List.getElem?_eq_some_iff.mp e).1,by unfold entryAt; rw [e]; rfl⟩
  have whole : ∀ v : alloc.vec.Vec Std.Usize, ForLoops.left (⟨v.deref,0⟩ : core.slice.iter.Iter Std.Usize) = v.val := fun v => by rw [← deref_val v]; simp [ForLoops.left]
  have one : short new1.defined.val = (names object.defined.val).filter (fun id => decide (a.val ≤ entryAt first0.val id)) ∧ new1.undefined.val = [] := by
    unfold bald_pe_extract_fresh.Fresh.of_object_loop0 at ran
    rw [← whole object.defined]
    refine ForLoops.over (rem := ForLoops.left)
      (inv := fun seen (x : Fresh) => short x.defined.val = (names seen).filter (fun id => decide (a.val ≤ entryAt first0.val id)) ∧ x.undefined.val = [])
      (post := fun x : Fresh => short x.defined.val = (names (ForLoops.left (⟨object.defined.deref,0⟩ : core.slice.iter.Iter Std.Usize))).filter
        (fun id => decide (a.val ≤ entryAt first0.val id)) ∧ x.undefined.val = []) ran ⟨by rw [new_.1]; rfl,new_.2⟩ ?_
    rintro seen jt x r cut ⟨here,none_⟩ run
    unfold bald_pe_extract_fresh.Fresh.of_object_loop0.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads _ _ _ next
    cases o with
    | none => cases same run; exact ⟨next,fun x => x⟩
    | some id =>
      obtain ⟨w,get,run⟩ := bind_ok.mp run
      obtain ⟨lt,entry_⟩ := look get
      obtain ⟨i,cast,run⟩ := bind_ok.mp run
      have cast : i.val = w.val := by rw [← same cast]; exact cast_long wide _
      split at run
      · rename_i yes
        have yes : a.val ≤ i.val := yes
        obtain ⟨i3,cast3,run⟩ := bind_ok.mp run
        have cast3 : i3.val = id.val := by rw [← same cast3]; exact short32 (by omega)
        obtain ⟨v,push,run⟩ := bind_ok.mp run
        cases same run
        refine ⟨id,next,?_,none_⟩
        dsimp only
        rw [PartialLoop.pushed _ push]
        unfold short names at *
        rw [List.map_append,here,List.map_append,List.filter_append]
        congr 1
        simp only [List.map_cons,List.map_nil,cast3]
        rw [List.filter_cons_of_pos (by rw [entry_]; simp; omega)]; rfl
      · rename_i no
        have no : ¬a.val ≤ i.val := no
        cases same run
        refine ⟨id,next,?_,none_⟩
        rw [here]
        unfold names
        rw [List.map_append,List.filter_append]
        simp only [List.map_cons,List.map_nil]
        rw [List.filter_cons_of_neg (by rw [entry_]; simp; omega)]; simp
  unfold bald_pe_extract_fresh.Fresh.of_object_loop1 at h
  rw [← whole object.undefined]
  rw [← one.1,← stop_]
  refine ForLoops.over (rem := ForLoops.left)
    (inv := fun seen (x : Fresh) => x.defined.val = new1.defined.val ∧
      short x.undefined.val = (names seen).filter (fun id => decide (b.val ≤ entryAt first1.val id) && decide (stop.val ≤ entryAt first0.val id)))
    (post := fun x : Fresh => short x.defined.val = short new1.defined.val ∧ short x.undefined.val = (names (ForLoops.left (⟨object.undefined.deref,0⟩ : core.slice.iter.Iter Std.Usize))).filter
      (fun id => decide (b.val ≤ entryAt first1.val id) && decide (stop.val ≤ entryAt first0.val id))) h ⟨rfl,by rw [one.2]; rfl⟩ ?_
  rintro seen jt x r cut ⟨keep,here⟩ run
  unfold bald_pe_extract_fresh.Fresh.of_object_loop1.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads _ _ _ next
  -- A name that is left out.
  have out_ : ∀ {id : Std.Usize}, (decide (b.val ≤ entryAt first1.val id.val) && decide (stop.val ≤ entryAt first0.val id.val)) = false →
      short x.undefined.val = (names (seen ++ [id])).filter (fun id => decide (b.val ≤ entryAt first1.val id) && decide (stop.val ≤ entryAt first0.val id)) := fun no => by
    rw [here]
    unfold names
    rw [List.map_append,List.filter_append]
    simp only [List.map_cons,List.map_nil]
    rw [List.filter_cons_of_neg (by rw [no]; exact Bool.false_ne_true)]; simp
  cases o with
  | none => cases same run; exact ⟨next,fun x => ⟨by rw [x.1],x.2⟩⟩
  | some id =>
    obtain ⟨w,get,run⟩ := bind_ok.mp run
    obtain ⟨lt,entry_⟩ := look get
    obtain ⟨i,cast,run⟩ := bind_ok.mp run
    have cast : i.val = w.val := by rw [← same cast]; exact cast_long wide _
    split at run
    · rename_i yes
      have yes : b.val ≤ i.val := yes
      obtain ⟨w2,get2,run⟩ := bind_ok.mp run
      obtain ⟨lt2,entry2⟩ := look get2
      obtain ⟨i2,cast2,run⟩ := bind_ok.mp run
      have cast2 : i2.val = w2.val := by rw [← same cast2]; exact cast_long wide _
      split at run
      · rename_i yes2
        have yes2 : stop.val ≤ i2.val := yes2
        obtain ⟨i3,cast3,run⟩ := bind_ok.mp run
        have cast3 : i3.val = id.val := by rw [← same cast3]; exact short32 (by omega)
        obtain ⟨v,push,run⟩ := bind_ok.mp run
        cases same run
        refine ⟨id,next,keep,?_⟩
        dsimp only
        rw [PartialLoop.pushed _ push]
        unfold short names at *
        rw [List.map_append,here,List.map_append,List.filter_append]
        congr 1
        simp only [List.map_cons,List.map_nil,cast3]
        rw [List.filter_cons_of_pos (by rw [entry_,entry2]; simp; omega)]; rfl
      · rename_i no
        have no : ¬stop.val ≤ i2.val := no
        cases same run
        exact ⟨id,next,keep,out_ (by rw [entry2,Bool.and_eq_false_iff]; right; exact decide_eq_false (by omega))⟩
    · rename_i no
      have no : ¬b.val ≤ i.val := no
      cases same run
      exact ⟨id,next,keep,out_ (by rw [entry_,Bool.and_eq_false_iff]; left; exact decide_eq_false (by omega))⟩

/-- The names that some objects define, and those that they refer to. -/
def definedBy (l : List ArchiveSymbols) : List Nat := l.flatMap fun o => names o.defined.val
def neededBy (l : List ArchiveSymbols) : List Nat := l.flatMap fun o => names o.undefined.val

/-- What was worked out for an object leaves out only names that those before it have, or that it defines itself. -/
def Skims (before : List ArchiveSymbols) (o : ArchiveSymbols) (f : Fresh) : Prop :=
  Skim (· ∈ definedBy before) (names o.defined.val) (short f.defined.val) ∧
    Skim (fun id => id ∈ definedBy before ∨ id ∈ neededBy before ∨ id ∈ names o.defined.val) (names o.undefined.val) (short f.undefined.val)

theorem early {ids : List Nat} {id start : Nat} (h : ¬start ≤ placeOf (fun _ => true) ids id) (_small : start ≤ 2^32-1) : id ∈ ids.take start := by
  unfold placeOf at h
  rw [ite_eq_left rfl] at h
  cases f : ids.findIdx? (· = id) with
  | none => rw [f] at h; exact absurd _small h
  | some k =>
    rw [f] at h
    obtain ⟨lt,is,_⟩ := List.findIdx?_eq_some_iff_getElem.mp f
    have h : ¬start ≤ k := h
    rw [List.mem_take_iff_getElem]
    exact ⟨k,by omega,by simpa using is⟩

/-- **`Fresh::of_command_line`** -/
theorem of_command_line_ok (wide : System.Platform.numBits = 64) {par} {objects : Slice ArchiveSymbols} {count : Std.Usize} {fresh : alloc.vec.Vec Fresh}
    (h : bald_pe_extract_fresh.Fresh.of_command_line par objects count = ok fresh) :
    ∀ (k : Nat) (o : ArchiveSymbols) (f : Fresh), objects.val[k]? = some o → fresh.val[k]? = some f → Skims (objects.val.take k) o f := by
  unfold bald_pe_extract_fresh.Fresh.of_command_line at h
  dsimp only at h
  have nothing : ∀ {v : alloc.vec.Vec Fresh}, v.val = [] → ∀ (k : Nat) (o : ArchiveSymbols) (f : Fresh), objects.val[k]? = some o → v.val[k]? = some f → Skims (objects.val.take k) o f :=
    fun e k o f _ get => by rw [e] at get; cases get
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact nothing rfl
  obtain ⟨m2,cast2,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact nothing rfl
  rename_i less
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨⟨ds,us,starts,n0,n1⟩,ran,h⟩ := bind_ok.mp h
  obtain ⟨total,add,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact nothing rfl
  obtain ⟨m,cast,h⟩ := bind_ok.mp h
  split at h
  · cases same h; exact nothing rfl
  rename_i few
  obtain ⟨first0,places0,h⟩ := bind_ok.mp h
  obtain ⟨first1,places1,h⟩ := bind_ok.mp h
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  have max_ : Std.Usize.max = 2^64-1 := by simp only [Std.Usize.max,Std.Usize.numBits,UScalarTy.numBits,wide]
  have m_ : m.val = 2^32-1 := by rw [← same cast]; exact cast_long wide _
  have m2_ : m2.val = 2^32-1 := by rw [← same cast2]; exact cast_long wide _
  -- What the loop collects.
  have lists : ds.val.flatMap (·.val) = objects.val.flatMap (·.defined.val) ∧ us.val.flatMap (·.val) = objects.val.flatMap (·.undefined.val) ∧
      n0.val = min Std.Usize.max (definedBy objects.val).length ∧ n1.val = min Std.Usize.max (neededBy objects.val).length ∧
      ∀ (k : Nat) (x : Std.Usize × Std.Usize), starts.val[k]? = some x → x.1.val = min Std.Usize.max (definedBy (objects.val.take k)).length ∧
        x.2.val = min Std.Usize.max (neededBy (objects.val.take k)).length := by
    unfold bald_pe_extract_fresh.Fresh.of_command_line_loop at ran
    have whole : ForLoops.left (⟨objects,0⟩ : core.slice.iter.Iter ArchiveSymbols) = objects.val := by simp [ForLoops.left]
    rw [← whole]
    let good := fun (seen : List ArchiveSymbols) (x : alloc.vec.Vec (Slice Std.Usize) × alloc.vec.Vec (Slice Std.Usize) × alloc.vec.Vec (Std.Usize × Std.Usize) × Std.Usize × Std.Usize) =>
      x.1.val.flatMap (·.val) = seen.flatMap (·.defined.val) ∧ x.2.1.val.flatMap (·.val) = seen.flatMap (·.undefined.val) ∧
      x.2.2.2.1.val = min Std.Usize.max (definedBy seen).length ∧ x.2.2.2.2.val = min Std.Usize.max (neededBy seen).length ∧
      ∀ (k : Nat) (y : Std.Usize × Std.Usize), x.2.2.1.val[k]? = some y → y.1.val = min Std.Usize.max (definedBy (seen.take k)).length ∧
        y.2.val = min Std.Usize.max (neededBy (seen.take k)).length
    refine ForLoops.over (rem := ForLoops.left) (inv := fun seen x => x.2.2.1.val.length = seen.length ∧ good seen x)
      (post := good (ForLoops.left (⟨objects,0⟩ : core.slice.iter.Iter ArchiveSymbols))) ran
      ⟨by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity],by simp [definedBy],by simp [neededBy],by simp [alloc.vec.Vec.with_capacity]⟩ ?_
    rintro seen jt ⟨d,u,ss,i0,i1⟩ r cut ⟨size,one,two,three,four,five⟩ run
    dsimp only at size one two three four five run
    unfold bald_pe_extract_fresh.Fresh.of_command_line_loop.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads _ _ _ next
    cases o with
    | none => cases same run; exact ⟨next,fun x => x.2⟩
    | some o =>
      obtain ⟨ss1,push1,run⟩ := bind_ok.mp run
      obtain ⟨_,c,run⟩ := bind_ok.mp run
      cases same c
      obtain ⟨_,c,run⟩ := bind_ok.mp run
      cases same c
      obtain ⟨s0,index0,run⟩ := bind_ok.mp run
      have index0 : s0.val = o.defined.val := by
        simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFullSlice.index] at index0; cases same index0; rfl
      obtain ⟨d1,push2,run⟩ := bind_ok.mp run
      obtain ⟨s1,index1,run⟩ := bind_ok.mp run
      have index1 : s1.val = o.undefined.val := by
        simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFullSlice.index] at index1; cases same index1; rfl
      obtain ⟨u1,push3,run⟩ := bind_ok.mp run
      cases same run
      have push1 := PartialLoop.pushed _ push1
      refine ⟨o,next,by rw [push1]; simp [size],?_,?_,?_,?_,fun k y get => ?_⟩
      · rw [PartialLoop.pushed _ push2,List.flatMap_append,one,List.flatMap_append]; simp [index0]
      · rw [PartialLoop.pushed _ push3,List.flatMap_append,two,List.flatMap_append]; simp [index1]
      · show (core.num.Usize.saturating_add _ _).val = _
        rw [saturates,three]
        unfold definedBy
        rw [List.flatMap_append,List.length_append,show ([o].flatMap fun o => names o.defined.val).length = o.defined.val.length by simp [names],
          show (alloc.vec.Vec.len o.defined).val = o.defined.val.length by simp]
        omega
      · show (core.num.Usize.saturating_add _ _).val = _
        rw [saturates,four]
        unfold neededBy
        rw [List.flatMap_append,List.length_append,show ([o].flatMap fun o => names o.undefined.val).length = o.undefined.val.length by simp [names],
          show (alloc.vec.Vec.len o.undefined).val = o.undefined.val.length by simp]
        omega
      · dsimp only at get
        rw [push1] at get
        by_cases lt : k < ss.val.length
        · rw [List.getElem?_append_left lt] at get
          rw [List.take_append_of_le_length (by omega)]
          exact five k y get
        · have : k = ss.val.length := by
            have := (List.getElem?_eq_some_iff.mp get).1
            simp at this; omega
          subst this
          simp only [List.getElem?_concat_length,Option.some.injEq] at get
          subst get
          rw [size,List.take_left]; exact ⟨three,four⟩
  obtain ⟨ds_,us_,n0_,n1_,starts_⟩ := lists
  have total_ : total.val = min Std.Usize.max (n0.val + n1.val) := by rw [← same add]; exact saturates _ _
  have few : ¬m.val ≤ total.val := few
  have less : ¬m2.val < count.val := less
  have d0 : ((ds.deref.val.flatMap (·.val)).map (·.val)) = definedBy objects.val := by
    rw [deref_val,ds_]; unfold definedBy names; rw [List.map_flatMap]
  have u0 : ((us.deref.val.flatMap (·.val)).map (·.val)) = neededBy objects.val := by
    rw [deref_val,us_]; unfold neededBy names; rw [List.map_flatMap]
  obtain ⟨len0,_,at0,_⟩ := places_ok (N := fun x : Std.Usize => x.val) (O := fun _ => true) (fun x i call => by rw [← same call]) (fun i b call => (same call).symm) places0
  obtain ⟨len1,_,at1,_⟩ := places_ok (N := fun x : Std.Usize => x.val) (O := fun _ => true) (fun x i call => by rw [← same call]) (fun i b call => (same call).symm) places1
  rw [d0] at at0
  rw [u0] at at1
  -- What each worker did.
  obtain ⟨zs,num,_n1,_n2⟩ := ParLaws.numbered_ok objects.val 0 (by have := objects.property; omega)
  have gives := ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT ArchiveSymbols) (ParLaws.gives_iter par objects) num
  have calls := PeLevelRust.each_all (ParLaws.collect_map gives _ _ h)
  have nums := PeLevelRust.numbered_all num
  intro k o f here there
  obtain ⟨ltf,there⟩ := List.getElem?_eq_some_iff.mp there
  have ltz : k < zs.length := by rw [calls.length_eq]; exact ltf
  have call := (List.forall₂_iff_get.mp calls).2 k ltz ltf
  simp only [List.get_eq_getElem,there] at call
  have item := congrArg (·[k]?) nums
  simp only [List.getElem?_map,List.getElem?_eq_getElem ltz,Option.map_some,List.getElem?_zipIdx,Nat.zero_add,here] at item
  generalize zs[k] = z at call item
  obtain ⟨at_,o'⟩ := z
  obtain ⟨rfl,k_⟩ := Prod.mk.inj (Option.some.inj item)
  dsimp only at k_
  obtain ⟨⟨a,b⟩,get,call⟩ := bind_ok.mp call
  have get := index_vec get
  rw [k_] at get
  obtain ⟨a_,b_⟩ := starts_ k _ get
  dsimp only at a_ b_
  -- This object's names among all.
  have split_ : objects.val = objects.val.take k ++ o' :: objects.val.drop (k+1) := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    conv => lhs; rw [← List.take_append_drop k objects.val,List.drop_eq_getElem_cons lt,is]
  have d_ : definedBy objects.val = definedBy (objects.val.take k) ++ (names o'.defined.val ++ definedBy (objects.val.drop (k+1))) := by
    conv => lhs; rw [split_]
    unfold definedBy; rw [List.flatMap_append,List.flatMap_cons]
  have u_ : neededBy objects.val = neededBy (objects.val.take k) ++ (names o'.undefined.val ++ neededBy (objects.val.drop (k+1))) := by
    conv => lhs; rw [split_]
    unfold neededBy; rw [List.flatMap_append,List.flatMap_cons]
  have dl := congrArg List.length d_
  have ul := congrArg List.length u_
  rw [List.length_append,List.length_append,show (names o'.defined.val).length = o'.defined.val.length by simp [names]] at dl
  rw [List.length_append,List.length_append] at ul
  have a_ : a.val = (definedBy (objects.val.take k)).length := by omega
  have b_ : b.val = (neededBy (objects.val.take k)).length := by omega
  obtain ⟨def_,need_⟩ := of_object_ok wide call (by rw [deref_val,len0]; omega) (by rw [deref_val,len1]; omega) (by omega)
  rw [deref_val] at def_ need_
  rw [deref_val] at need_
  have beyond : ∀ (l : List Std.U32) (id : Nat), ¬id < l.length → entryAt l id = 2^32-1 := fun l id no => by unfold entryAt; rw [List.getElem?_eq_none_iff.mpr (by omega)]; rfl
  have low0 : ∀ id start, ¬start ≤ entryAt first0.val id → start ≤ 2^32-1 → id ∈ (definedBy objects.val).take start := fun id start no small => by
    by_cases lt : id < count.val
    · rw [at0 id lt] at no; exact early no small
    · rw [beyond _ _ (by rw [len0]; exact lt)] at no; exact absurd small no
  have low1 : ∀ id start, ¬start ≤ entryAt first1.val id → start ≤ 2^32-1 → id ∈ (neededBy objects.val).take start := fun id start no small => by
    by_cases lt : id < count.val
    · rw [at1 id lt] at no; exact early no small
    · rw [beyond _ _ (by rw [len1]; exact lt)] at no; exact absurd small no
  refine ⟨by
    rw [def_]
    refine Skim.filter _ (fun id no => ?_) _
    have := low0 id a.val (of_decide_eq_false no) (by omega)
    rwa [d_,a_,List.take_left] at this,?_⟩
  rw [need_]
  refine Skim.filter _ (fun id no => ?_) _
  rcases Bool.and_eq_false_iff.mp no with no | no
  · have := low1 id b.val (of_decide_eq_false no) (by omega)
    rw [u_,b_,List.take_left] at this
    exact .inr (.inl this)
  · have := low0 id _ (of_decide_eq_false no) (by omega)
    rw [d_,a_,← List.append_assoc,show (definedBy (objects.val.take k)).length + o'.defined.val.length = (definedBy (objects.val.take k) ++ names o'.defined.val).length by simp [names],
      List.take_left] at this
    exact (List.mem_append.mp this).elim .inl fun x => .inr (.inr x)
#print axioms of_object_ok

/-- What may be left to do of the file `i` if the files before it in `jobs` were read. -/
def newsOf (w : PeQueue.World) (jobs : List Job) (i : Nat) (new : PeQueue.Reads) : Prop := ∀ pre post, jobs = pre ++ .file i :: post →
  News (fun id => ∃ j, .file j ∈ pre ∧ id ∈ (w.file j).defines) (fun id => ∃ j, .file j ∈ pre ∧ (id ∈ (w.file j).defines ∨ id ∈ (w.file j).needs)) (w.file i) new

/-- Each file comes once. -/
def Once (jobs : List Job) : Prop := ∀ (a b i : Nat), jobs[a]? = some (.file i) → jobs[b]? = some (.file i) → a = b

/-- With the files in the queue in this order, that holds at each one's turn. -/
theorem ahead_start {w : PeQueue.World} {jobs : List Job} {s : State} (queue : s.queue = jobs) : PeQueue.Ahead w (newsOf w jobs) s := by
  intro pre i post e new is
  exact (is pre post (queue ▸ e)).mono (fun _ => .inr) fun _ => .inr

def symbolsOf : bald_pe_extract_steps.Step → Option ArchiveSymbols
  | .Object p => some p.symbols
  | _ => none

/-- **`ahead`** works out what the objects of the command line add. -/
theorem ahead_ok (wide : System.Platform.numBits = 64) {par} {steps : Slice bald_pe_extract_steps.Step} {count : Std.Usize} {fresh : alloc.vec.Vec Fresh}
    (h : ahead par steps count = ok fresh) :
    ∀ (k : Nat) (o : ArchiveSymbols) (f : Fresh), (steps.val.filterMap symbolsOf)[k]? = some o → fresh.val[k]? = some f → Skims ((steps.val.filterMap symbolsOf).take k) o f := by
  unfold ahead at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨objects,ran,h⟩ := bind_ok.mp h
  have objects_ : objects.val = steps.val.filterMap symbolsOf := by
    unfold ahead_loop at ran
    have whole : ForLoops.left (⟨steps,0⟩ : core.slice.iter.Iter bald_pe_extract_steps.Step) = steps.val := by simp [ForLoops.left]
    rw [← whole]
    refine ForLoops.over (rem := ForLoops.left) (inv := fun seen (x : alloc.vec.Vec ArchiveSymbols) => x.val = seen.filterMap symbolsOf)
      (post := fun x : alloc.vec.Vec ArchiveSymbols => x.val = (ForLoops.left (⟨steps,0⟩ : core.slice.iter.Iter bald_pe_extract_steps.Step)).filterMap symbolsOf) ran rfl ?_
    rintro seen jt x r cut here run
    unfold ahead_loop.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads _ _ _ next
    cases o with
    | none => cases same run; exact ⟨next,fun x => x⟩
    | some step =>
      cases step with
      | Object p =>
        obtain ⟨_,c,run⟩ := bind_ok.mp run
        cases same c
        obtain ⟨v,push,run⟩ := bind_ok.mp run
        cases same run
        exact ⟨_,next,by rw [PartialLoop.pushed _ push,here,List.filterMap_append]; rfl⟩
      | Imports p => cases same run; exact ⟨_,next,by rw [here,List.filterMap_append]; simp [symbolsOf]⟩
      | Library p => cases same run; exact ⟨_,next,by rw [here,List.filterMap_append]; simp [symbolsOf]⟩
      | Loaded m p => cases same run; exact ⟨_,next,by rw [here,List.filterMap_append]; simp [symbolsOf]⟩
  have := of_command_line_ok wide h
  rwa [deref_val,objects_] at this

theorem worked_from {spot : Place} {all : List Job} (news : ∀ i r, newsOf spot.w all i r → spot.news i r) (once : Once all) :
    ∀ {js : List Job} {ss : List bald_pe_extract_steps.Step}, List.Forall₂ (Enters spot) js ss → ∀ (pre : List Job) (before : List ArchiveSymbols) (fs : List Fresh), all = pre ++ js →
      (∀ id ∈ definedBy before, ∃ j, .file j ∈ pre ∧ id ∈ (spot.w.file j).defines) → (∀ id ∈ neededBy before, ∃ j, .file j ∈ pre ∧ id ∈ (spot.w.file j).needs) →
      (∀ (k : Nat) (o : ArchiveSymbols) (f : Fresh), (ss.filterMap symbolsOf)[k]? = some o → fs[k]? = some f → Skims (before ++ (ss.filterMap symbolsOf).take k) o f) →
      Worked spot js ss fs := by
  intro js ss enters
  induction enters with
  | nil => intro _ _ _ _ _ _ _; unfold Worked; trivial
  | @cons j step js ss one rest ih =>
    intro pre before fs all_ hd hn skims
    have next : all = (pre ++ [j]) ++ js := by rw [all_]; simp
    have hd1 : ∀ id ∈ definedBy before, ∃ i, .file i ∈ pre ++ [j] ∧ id ∈ (spot.w.file i).defines := fun id m => by
      obtain ⟨i,a,b⟩ := hd id m; exact ⟨i,List.mem_append_left _ a,b⟩
    have hn1 : ∀ id ∈ neededBy before, ∃ i, .file i ∈ pre ++ [j] ∧ id ∈ (spot.w.file i).needs := fun id m => by
      obtain ⟨i,a,b⟩ := hn id m; exact ⟨i,List.mem_append_left _ a,b⟩
    cases one with
    | @imports i p reads alone => simp only [Worked]; exact ih _ before fs next hd1 hn1 skims
    | @loaded i m p reads whole => simp only [Worked]; exact ih _ before fs next hd1 hn1 skims
    | library l => simp only [Worked]; exact ih _ before fs next hd1 hn1 skims
    | @object i p reads alone =>
      have mine := reads.reads
      have def_ : ∀ id ∈ names p.symbols.defined.val, id ∈ (spot.w.file i).defines := fun id m => by rw [← mine]; exact List.mem_append_left _ m
      have need_ : (spot.w.file i).needs = names p.symbols.undefined.val := by rw [← mine]; rfl
      have deeper : ∀ fs : List Fresh, (∀ (k : Nat) (o : ArchiveSymbols) (f : Fresh), (ss.filterMap symbolsOf)[k]? = some o → fs[k]? = some f →
          Skims ((before ++ [p.symbols]) ++ (ss.filterMap symbolsOf).take k) o f) → Worked spot js ss fs := fun fs skims => by
        refine ih _ (before ++ [p.symbols]) fs next (fun id m => ?_) (fun id m => ?_) skims
        · unfold definedBy at m
          rw [List.flatMap_append] at m
          rcases List.mem_append.mp m with m | m
          · exact hd1 id m
          · exact ⟨i,by simp,def_ id (by simpa using m)⟩
        · unfold neededBy at m
          rw [List.flatMap_append] at m
          rcases List.mem_append.mp m with m | m
          · exact hn1 id m
          · exact ⟨i,by simp,by rw [need_]; simpa using m⟩
      cases fs with
      | nil => simp only [Worked]; exact deeper [] fun k o f _ get => by simp at get
      | cons f fs =>
        simp only [Worked]
        refine ⟨news _ _ fun pre' post' e => ?_,deeper fs fun k o f a b => ?_⟩
        · -- It is this place in the list.
          have same_ : pre' = pre := by
            have here : all[pre.length]? = some (.file i) := by rw [all_]; simp
            have there : all[pre'.length]? = some (.file i) := by rw [e]; simp
            have len := once _ _ _ here there
            have := congrArg (List.take pre.length) (all_.symm.trans e)
            rw [List.take_left,len,List.take_left] at this
            exact this.symm
          subst same_
          obtain ⟨a,b⟩ := skims 0 p.symbols f rfl rfl
          rw [List.take_zero,List.append_nil] at a b
          rw [← mine]
          refine ⟨?_,?_,rfl⟩
          · exact (Skim.append (a.mono hd) (Skim.refl _ _)).covers
          · refine b.mono fun id x => ?_
            rcases x with x | x | x
            · obtain ⟨j,m,y⟩ := hd id x; exact .inl ⟨j,m,.inl y⟩
            · obtain ⟨j,m,y⟩ := hn id x; exact .inl ⟨j,m,.inr y⟩
            · exact .inr (List.mem_append_left _ x)
        · have := skims (k+1) o f (by simpa [symbolsOf] using a) (by simpa using b)
          simpa [symbolsOf] using this
#print axioms ahead_ok

end PeQueueRust
