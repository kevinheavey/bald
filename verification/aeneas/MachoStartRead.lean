import ParPicks
import MachoInitOffsets

/-! Which functions Bald takes from the tables of initializers, and in what order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_init_offsets
open PartialLoop ParFold
namespace MachoStartRead
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

abbrev Info := bald_macho_types.RelocationInfo

/-- A record for the pointer at place `i` of a table: it names a function, and there is no addend. -/
structure Plain (bytes : Slice Std.U8) (i : Nat) (r : Info) : Prop where
  kind : bald_macho_types.RelocationInfo.r_type r = ok 0#u8
  width : bald_macho_types.RelocationInfo.field_width r = ok 8#usize
  absolute : bald_macho_types.RelocationInfo.pcrel r = ok false
  symbol : bald_macho_types.RelocationInfo.is_extern r = ok true
  place : (IScalar.hcast .Usize r.r_address : Std.Usize).val = 8*i
  zero : ∀ k < 8, bytes.val[8*i+k]? = some 0#u8

private theorem all_same : ∀ {xs ys : List Std.U8}, xs.length = ys.length → List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) = ok true → xs = ys
  | [],[],_,_ => rfl
  | x :: xs,y :: ys,len,h => by
    rw [List.zip_cons_cons,List.allM_cons] at h
    obtain ⟨b,one,h⟩ := bound h
    cases b with
    | false => cases same h
    | true =>
      have : x = y := by
        have := same one
        simpa using this
      rw [this,all_same (by simpa using len) h]

theorem zeros_is {bytes s : Slice Std.U8} {i j : Std.Usize} (width : j.val = i.val+8)
    (part : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes { start := i, «end» := j } = ok s)
    (alike : core.array.equality.SliceArray.ne core.cmp.PartialEqU8 s (Array.repeat 8#usize 0#u8) = ok false) : ∀ k < 8, bytes.val[i.val+k]? = some 0#u8 := by
  obtain ⟨b,eq,alike⟩ := bound alike
  obtain rfl : b = true := by simpa using same alike
  unfold core.array.equality.SliceArray.eq at eq
  split at eq
  swap; · cases same eq
  rename_i len
  have eq := all_same len eq
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at part
  split at part
  swap; · simp at part
  rename_i fits
  intro k small
  have there : s.val[k]? = some 0#u8 := by
    rw [eq]
    have : (Array.repeat 8#usize 0#u8).val = List.replicate 8 0#u8 := by simp [Array.repeat]
    rw [this,List.getElem?_replicate,ite_eq_left small]
  have is : s.val = (bytes.val.drop i.val).take 8 := by
    rw [← same part]; simp [List.slice,width]
  rw [is,List.getElem?_take_of_lt small,List.getElem?_drop] at there
  exact there

theorem fault_is {bytes : Slice Std.U8} {rs : Slice Info} (room : rs.val.length*8 < Std.Usize.max) (run : table_fault bytes rs = ok none) :
    ∀ (i : Nat) r, rs.val[i]? = some r → Plain bytes i r := by
  unfold table_fault at run
  obtain ⟨b,whole,run⟩ := bound run
  cases b with
  | false => cases same run
  | true =>
    simp only [ite_true] at run
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨⟨o,last⟩,inner,run⟩ := bound run
    obtain rfl : o = none := by cases last <;> exact same run
    · obtain ⟨xs,yields,are,has⟩ := PartialPicks.enumerated rs 0#usize _ rfl
      unfold table_fault_loop at inner
      have all := PartialPicks.sweeps (S := Unit) (pack := fun i _ => i) (fun rest _ => ∃ before, xs = before++rest ∧ ∀ p ∈ before, Plain bytes p.1.val p.2)
        (fun r => r.1 = none → ∀ p ∈ xs, Plain bytes p.1.val p.2) ?_ ?_ yields (s := ()) ⟨[],rfl,by simp⟩ inner rfl
      · intro i r at_
        obtain ⟨p,m,rfl,rfl⟩ := has i r (Nat.zero_le _) at_
        exact all p m
      · rintro i j ⟨k,r⟩ rest _ q next ⟨before,split_,each⟩ h
        unfold table_fault_loop.body at h
        obtain ⟨_,one,h⟩ := bound h
        obtain rfl := same (one.symm.trans next)
        have at_ := are (k,r) (by rw [split_]; simp)
        have small : k.val < rs.val.length := (List.getElem?_eq_some_iff.mp at_).1
        obtain ⟨t,kind,h⟩ := bound h
        split at h
        · exact .inr ⟨_,(same h).symm,nofun⟩
        rename_i t0
        obtain rfl : t = 0#u8 := Decidable.not_not.mp fun h => t0 (bne_iff_ne.mpr h)
        obtain ⟨w,width,h⟩ := bound h
        split at h
        · exact .inr ⟨_,(same h).symm,nofun⟩
        rename_i w0
        obtain rfl : w = 8#usize := Decidable.not_not.mp fun h => w0 (bne_iff_ne.mpr h)
        obtain ⟨b,absolute,h⟩ := bound h
        split at h
        · exact .inr ⟨_,(same h).symm,nofun⟩
        rename_i b0
        obtain rfl : b = false := by simpa using b0
        obtain ⟨b,symbol,h⟩ := bound h
        split at h
        swap; · exact .inr ⟨_,(same h).symm,nofun⟩
        rename_i b1
        obtain rfl : b = true := b1
        obtain ⟨i4,times,h⟩ := bound h
        obtain ⟨_,h1,h⟩ := bound h
        cases same h1
        have eight : i4.val = k.val*8 := by
          obtain ⟨y,checked,wraps,value⟩ := Straight.timesSize k 8#usize (by have : (8#usize : Std.Usize).val = 8 := rfl; rw [this]; omega)
          have : i4 = y := by first
            | exact same (times.symm.trans checked)
            | exact (same times).symm.trans wraps
          rw [this,value]; rfl
        split at h
        · exact .inr ⟨_,(same h).symm,nofun⟩
        rename_i a0
        have place : (IScalar.hcast .Usize r.r_address : Std.Usize) = i4 := Decidable.not_not.mp fun h => a0 (bne_iff_ne.mpr h)
        obtain ⟨i5,sum,h⟩ := bound h
        obtain ⟨s,part,h⟩ := bound h
        obtain ⟨b,differs,h⟩ := bound h
        split at h
        · exact .inr ⟨_,(same h).symm,nofun⟩
        rename_i d0
        obtain rfl : b = false := by simpa using d0
        refine .inl ⟨(),(same h).symm,before++[(k,r)],by simp [split_],?_⟩
        intro p m
        rcases List.mem_append.mp m with m | m
        · exact each p m
        · rw [List.mem_singleton.mp m]
          refine ⟨kind,width,absolute,symbol,by rw [place,eight,Nat.mul_comm],fun k' lt => ?_⟩
          have wide : i5.val = i4.val+8 := by
            obtain ⟨y,checked,wraps,value⟩ := Straight.plusSize i4 8#usize (by have : (8#usize : Std.Usize).val = 8 := rfl; rw [this,eight]; omega)
            have : i5 = y := by first
              | exact same (sum.symm.trans checked)
              | exact (same sum).symm.trans wraps
            rw [this,value]; rfl
          have := zeros_is wide part differs k' lt
          rw [eight,Nat.mul_comm] at this
          exact this
      · rintro i j _ q next ⟨before,split_,each⟩ h
        unfold table_fault_loop.body at h
        obtain ⟨_,one,h⟩ := bound h
        obtain rfl := same (one.symm.trans next)
        refine ⟨_,(same h).symm,fun _ => ?_⟩
        rw [split_,List.append_nil]; exact each
#print axioms fault_is

private theorem cloned {α : Type} {c : core.clone.Clone α} (law : ∀ x, c.clone x = ok x) {v w : alloc.vec.Vec α} (h : alloc.vec.CloneVec.clone c v = ok w) : w = v := by
  obtain ⟨u,run,is⟩ := Straight.result (Slice.clone_spec (clone := c.clone) (s := v.slice) fun x _ => law x)
  unfold alloc.vec.CloneVec.clone at h
  rw [run,← is] at h
  obtain ⟨_,one,h⟩ := bound h
  cases same one
  exact (same h).symm

/-- Sorting keeps all records. -/
theorem sorted_perm {rs out : Slice Info} (h : alloc.slice.Slice.sort_by_key functions.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoI32
    core.cmp.OrdI32 rs () = ok out) : out.val.Perm rs.val := by
  have law : bald_par.sort.Order (fun a b : Info => do
      let (x,_) ← functions.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoI32.call_mut () a
      let (y,_) ← functions.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoI32.call_mut () b
      core.cmp.OrdI32.cmp x y) rs.val (fun a b => decide (a.r_address.val < b.r_address.val)) := by
    refine ⟨?_,?_,?_⟩
    · intro a _ b _
      refine ⟨compare a.r_address.val b.r_address.val,?_,by simp [compare_lt_iff_lt]⟩
      simp only [functions.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoI32,functions.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoI32.call_mut,
        bind_ok,uncurry_apply_pair]
    · intro a _ b _ lt
      simp at lt ⊢; omega
    · intro a _ b _ c _ ab bc
      simp at ab bc ⊢; omega
  obtain ⟨o,run,is⟩ := ParLaws.stable_ok law
  have : o = out := same (run.symm.trans h)
  rw [← this,is]
  exact List.mergeSort_perm ..

/-- The functions of a table are those of its records, by the places that they name. -/
structure Functions (object : bald_macho_input.MachoObject) (si : Std.Usize) (rs : List Info) : Prop where
  table : ∃ sec bytes, object.sections.val[si.val]? = some sec ∧ bald_macho_input.MachoObject.section_bytes object sec = ok bytes ∧ rs.Perm sec.relocs.val ∧
    ∀ (i : Nat) r, rs[i]? = some r → Plain bytes i r

theorem functions_is {object : bald_macho_input.MachoObject} {si : Std.Usize} {rs}
    (room : ∀ sec, object.sections.val[si.val]? = some sec → sec.relocs.val.length*8 < Std.Usize.max) (run : functions object si = ok (.Ok rs)) :
    Functions object si rs.val := by
  unfold functions at run
  obtain ⟨sec,part,run⟩ := bound run
  have part := got _ part
  obtain ⟨copy,h,run⟩ := bound run
  obtain rfl := cloned (fun _ => rfl) h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨out,sort,run⟩ := bound run
  obtain ⟨bytes,data,run⟩ := bound run
  obtain ⟨o,fault,run⟩ := bound run
  cases o with
  | some f =>
    obtain ⟨_,_,run⟩ := bound run
    cases same run
  | none =>
    cases same run
    have perm := sorted_perm sort
    have view : (alloc.vec.Vec.deref ({ slice := out } : alloc.vec.Vec Info)).val = out.val := by unfold alloc.vec.Vec.deref; simp [alloc.vec.Vec.val]
    have each := fault_is (by rw [view,perm.length_eq]; exact room sec part) fault
    rw [view] at each
    exact ⟨sec,bytes,part,data,perm,each⟩
#print axioms functions_is
end MachoStartRead
