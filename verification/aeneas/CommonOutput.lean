import OutputLookup
import SectionCourse

/-! The output section of tentative definitions, for GNU mode without a linker script. `common_output` finds the section of this name or adds one, and the driver makes it
writable. This is a step of the output sections (`SectionCourse.Step`). -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open bald_layout_merge_types bald_layout_script_types
namespace CommonOutput
open OutputLookup
open SectionCourse (Sec Step Grown)

def sec (s : OutputSection) : Sec := ⟨s.name.val.map (·.val),s.size.val,s.align.val,s.flags.val,s.sh_type.val⟩

theorem appended (xs : List OutputSection) (s : OutputSection) : Step (xs.map sec) ((xs ++ [s]).map sec) (fun _ => 0) [(sec s).name] := by
  refine ⟨fun k x at_ => ⟨x,?_,.same x⟩,fun k t le at_ => ?_⟩
  · rw [List.map_append]
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1).trans at_
  · rw [List.map_append,List.getElem?_append_right le] at at_
    have : t ∈ [sec s] := List.mem_of_getElem? at_
    rw [List.mem_singleton.mp this]; exact List.mem_singleton.mpr rfl

/-- **`get_default_sec` finds the section or adds one**, and leaves all others as they were. `statement` holds for the names in GNU ld's script, such as `.bss`. -/
theorem output_step (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (t : Table out) (mode : out.append_descriptions = false) (room : out.secs.val.length + 1 < 2^32) :
    ∃ i out' s, out.get_default_sec n flags ty = ok (i,out') ∧ (Table out' ∧ out'.append_descriptions = false ∧ out'.secs.val.length ≤ out.secs.val.length + 1) ∧ Step (out.secs.val.map sec) (out'.secs.val.map sec) (fun _ => 0) [n.val.map (·.val)] ∧
      out'.secs.val[i.val]? = some s ∧ s.name = n ∧ (s ∈ out.secs.val ∨ Fresh s n flags (typed n ty)) := by
  have same : out.get_default_sec n flags ty = out.get_or_add true n flags ty := by
    unfold OutSecs.get_default_sec
    rw [mode]; rfl
  have pick := get_exact true out n flags ty t room
  rw [same]
  unfold Picks at pick
  split at pick
  · rename_i k found
    obtain ⟨i,call,rfl⟩ := pick
    obtain ⟨low,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    refine ⟨i,out,_,call,⟨t,mode,Nat.le_succ _⟩,⟨(Step.same _).kept,fun k x le at_ => absurd (List.getElem?_eq_some_iff.mp at_).1 (by omega)⟩,List.getElem?_eq_getElem low,?_,.inl (List.getElem_mem low)⟩
    unfold takes named at hit
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    exact hit.1
  · obtain ⟨i,out',call,here,mode',⟨s,secs,fresh⟩,table⟩ := pick
    refine ⟨i,out',s,call,⟨table,mode'.trans mode,by rw [secs]; simp⟩,?_,by rw [secs,here]; simp,fresh.called,.inr fresh⟩
    rw [secs]
    have := appended out.secs.val s
    rwa [show (sec s).name = n.val.map (·.val) by show s.name.val.map _ = _; rw [fresh.called]] at this

/-- **Making the section writable changes nothing**, if each section of this name already takes memory that the program can write, as `.bss` does. A new one gets these flags. -/
theorem writable {out : OutSecs} {i : OutputSectionId} {n : Slice Std.U8} {s : OutputSection} {ty : Std.U32} (at_ : out.secs.val[i.val]? = some s)
    (own : (s.flags.val.testBit 0 = true ∧ s.flags.val.testBit 1 = true) ∨ Fresh s n 3#u64 ty) : out.secs.val.modify i.val (fun s => {s with flags := s.flags ||| 3#u64}) = out.secs.val := by
  have bits : s.flags.val.testBit 0 = true ∧ s.flags.val.testBit 1 = true := by
    rcases own with h | h
    · exact h
    · rcases h.flags with e | e <;> rw [e] <;> decide
  have keep : s.flags ||| 3#u64 = s.flags := by
    rw [UScalar.eq_equiv_bv_eq]
    show s.flags.bv ||| 3#64 = s.flags.bv
    refine BitVec.eq_of_getLsbD_eq fun k low => ?_
    rw [BitVec.getLsbD_or]
    match k with
    | 0 => rw [show s.flags.bv.getLsbD 0 = true from bits.1]; rfl
    | 1 => rw [show s.flags.bv.getLsbD 1 = true from bits.2]; rfl
    | k+2 =>
      have : (3#64).getLsbD (k+2) = false := by
        rw [BitVec.getLsbD_ofNat]
        have : Nat.testBit 3 (k+2) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2^2) (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this,Bool.and_false]
      rw [this,Bool.or_false]
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_modify]
  by_cases e : i.val = k
  · subst e
    rw [at_,Option.map_eq_map,Option.map_some,ite_eq_left rfl,keep]
  · simp [e]

/-- **A link without sections gets a `.bss`**, which a second call finds. Both are steps, and making it writable changes nothing. -/
theorem example_output : ∃ n : Slice Std.U8, n.val = word ".bss" ∧ ∃ i out j last, OutSecs.get_default_sec ⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩ n 3#u64 8#u32 = ok (i,out) ∧
    out.get_default_sec n 3#u64 8#u32 = ok (j,last) ∧ Step [] (out.secs.val.map sec) (fun _ => 0) [n.val.map (·.val)] ∧
    out.secs.val.modify i.val (fun s => {s with flags := s.flags ||| 3#u64}) = out.secs.val := by
  refine ⟨.from (word ".bss") (by simp [word]; scalar_tac),Slice.from_val _ _,?_⟩
  obtain ⟨i,out,s,run,⟨table,mode,few⟩,step,at_,_,origin⟩ := output_step ⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩ (.from (word ".bss") (by simp [word]; scalar_tac)) 3#u64 8#u32 ⟨fun _ => rfl,fun _ m => nomatch m⟩ rfl (by decide)
  have fresh := origin.resolve_left fun m => nomatch m
  obtain ⟨j,last,_,again,-⟩ := output_step out (.from (word ".bss") (by simp [word]; scalar_tac)) 3#u64 8#u32 table mode (Nat.lt_of_le_of_lt (Nat.succ_le_succ few) (by decide))
  exact ⟨i,out,j,last,run,again,step,writable at_ (.inr fresh)⟩

#print axioms output_step
#print axioms writable
#print axioms example_output
end CommonOutput
