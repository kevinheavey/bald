import LayoutBinNames
import GnuNames

/-! In GNU mode without a linker script, an input section of an x86-64 link goes to the output section of the reference,
whatever its name. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_names
namespace OrphanNames
open OutputNames
open LinkReserved (ascii)
open LinkReference.Named (outputName)
variable {σ : Type} [Foreign σ]

/-- The functions of the crate that `OutputNames` and `GnuNames` are about. -/
structure Linked (σ : Type) [Foreign σ] : Prop where
  small : bald_layout_bin_names.bald_layout_default_names.small_name = _root_.bald_layout_default_names.small_name
  extra : bald_layout_bin_names.bald_layout_default_names.gnu_extra_output_name = _root_.bald_layout_default_names.gnu_extra_output_name
  output : bald_layout_bin_names.bald_layout_default_names.output_name = _root_.bald_layout_default_names.output_name

private theorem same_bytes (a b : Slice Std.U8) : a.val = b.val ↔ bytes a = bytes b :=
  ⟨fun h => by unfold bytes; rw [h],fun h => List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) h⟩

private theorem slices (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (bytes a == bytes b) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  rfl

private theorem prefix_exact (n p : Slice Std.U8) : section_prefix n p = ok (dotted (bytes p) (bytes n)) := by
  unfold section_prefix dotted
  rw [slices,bind_ok]
  cases same : bytes n == bytes p with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.false_or]
    have ln : (Slice.len n).val = (bytes n).length := by simp [bytes]
    have lp : (Slice.len p).val = (bytes p).length := by simp [bytes]
    have starts : core.slice.Slice.starts_with core.cmp.PartialEqU8 n p = ok ((bytes p).isPrefixOf (bytes n)) := core.slice.Slice.starts_with_u8 n p
    have no (h : (bytes p).isPrefixOf (bytes n) = false ∨ (bytes n).length ≤ (bytes p).length) : (bytes p ++ [46]).isPrefixOf (bytes n) = false := by
      rw [Bool.eq_false_iff]
      intro yes
      have yes := List.isPrefixOf_iff_prefix.mp yes
      rcases h with h | h
      · rw [List.isPrefixOf_iff_prefix.mpr ((List.prefix_append _ _).trans yes)] at h; cases h
      · have := yes.length_le; simp at this; omega
    split
    · rename_i more
      have lt : (bytes p).length < (bytes n).length := by rw [← ln,← lp]; exact more
      rw [starts,bind_ok]
      cases pre : (bytes p).isPrefixOf (bytes n) with
      | false => rw [no (.inl pre)]; rfl
      | true =>
        have lt' : (bytes p).length < n.val.length := by simpa [bytes] using lt
        have read : Slice.index_usize n (Slice.len p) = ok n.val[(bytes p).length] := by
          unfold Slice.index_usize
          simp only [Slice.getElem?_Usize_eq,lp,List.getElem?_eq_getElem lt']
        simp only [ite_true,read,bind_ok]
        congr 1
        obtain ⟨rest,eq⟩ := List.isPrefixOf_iff_prefix.mp pre
        have at_ : (bytes n)[(bytes p).length]? = some n.val[(bytes p).length].val := by
          unfold bytes at lt' ⊢
          rw [List.getElem?_map,List.getElem?_eq_getElem lt']; rfl
        rw [← eq] at at_ ⊢
        rw [Bool.eq_iff_iff,decide_eq_true_eq,List.isPrefixOf_iff_prefix,List.prefix_append_right_inj]
        rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at at_
        cases rest with
        | nil => simp at at_
        | cons c cs =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at at_
          rw [List.cons_prefix_cons,at_]
          constructor
          · intro h; rw [h]; exact ⟨rfl,List.nil_prefix⟩
          · intro h; exact UScalar.eq_of_val_eq h.1.symm
    · rename_i less
      rw [no (.inr (by rw [← ln,← lp]; exact Nat.le_of_not_lt less))]

private theorem second {n : List Nat} {p : List Nat} {a b : Nat} (h : dotted (a :: b :: p) n = true) : n[1]? = some b := by
  simp only [dotted,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl | h
  · rfl
  · obtain ⟨rest,rfl⟩ := List.isPrefixOf_iff_prefix.mp h
    rfl

private theorem c0 : ascii ".ctors" = [46,99,116,111,114,115] := by decide
private theorem d0 : ascii ".dtors" = [46,100,116,111,114,115] := by decide
private theorem i0 : ascii ".init_array" = [46,105,110,105,116,95,97,114,114,97,121] := by decide
private theorem f0 : ascii ".fini_array" = [46,102,105,110,105,95,97,114,114,97,121] := by decide

private def legacy : List Row := [⟨.dotted,".ctors",.InitArray⟩,⟨.dotted,".dtors",.FiniArray⟩]

private theorem byte_at (n : Slice Std.U8) {x : Std.U8} (h : n.val[1]? = some x) : Slice.index_usize n 1#usize = ok x := by
  unfold Slice.index_usize; simp only [Slice.getElem?_Usize_eq]; rw [show (1#usize).val = 1 from rfl,h]

private theorem first {n : Slice Std.U8} {p : List Nat} {a : Nat} {x : Std.U8} (h : dotted (a :: x.val :: p) (bytes n) = true) : n.val[1]? = some x := by
  have one := second h
  simp only [bytes,List.getElem?_map] at one
  obtain ⟨y,hy,e⟩ := Option.map_eq_some_iff.mp one
  rw [hy,UScalar.eq_of_val_eq e]

/-- Constructor lists go to the arrays, except for the ends of the list. -/
private theorem folded (obj : Str) (n : Slice Std.U8)
    (inside : (∃ t ∈ [".ctors",".dtors"], dotted (ascii t) (bytes n) = true) → is_crt_list_file obj = ok false) :
    ∃ r, folded_legacy_name obj n = ok r ∧ r.map bytes = (legacy.find? (·.hits (bytes n))).map fun r => ascii (spelled r.output) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) n 1#usize = ok n.val[1]? := rfl
  have cs (h) : bytes (Array.to_slice (Array.make 6#usize [46#u8,99#u8,116#u8,111#u8,114#u8,115#u8] h)) = ascii ".ctors" := by rw [c0]; rfl
  have ds (h) : bytes (Array.to_slice (Array.make 6#usize [46#u8,100#u8,116#u8,111#u8,114#u8,115#u8] h)) = ascii ".dtors" := by rw [d0]; rfl
  have is (h) : bytes (Array.to_slice (Array.make 11#usize [46#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8] h)) = ascii ".init_array" := by rw [i0]; rfl
  have fs (h) : bytes (Array.to_slice (Array.make 11#usize [46#u8,102#u8,105#u8,110#u8,105#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8] h)) = ascii ".fini_array" := by rw [f0]; rfl
  unfold folded_legacy_name
  simp only [get,bind_ok,lift,prefix_exact,cs,ds,legacy,List.find?_cons,List.find?_nil,Row.hits,hit]
  cases c : dotted (ascii ".ctors") (bytes n) with
  | true =>
    have run := inside ⟨_,by simp,c⟩
    rw [c0] at c
    have one : n.val[1]? = some 99#u8 := first (x := 99#u8) c
    simp only [byte_at n one,run,Option.map_some]
    refine ⟨some (Array.to_slice (Array.make 11#usize [46#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8])),?_,congrArg some (is (by rfl))⟩
    split
    · rename_i h; rw [one] at h; cases h
    · rename_i h
      rw [one] at h
      cases h
      split
      · simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false]
      · rename_i h; exact absurd h (by decide)
      · rename_i h _; exact absurd rfl h
  | false =>
    cases e : dotted (ascii ".dtors") (bytes n) with
    | true =>
      have run := inside ⟨_,by simp,e⟩
      rw [d0] at e
      have one : n.val[1]? = some 100#u8 := first (x := 100#u8) e
      have ne : ¬(100#u8 : Std.U8) = 99#u8 := by decide
      simp only [byte_at n one,run,Option.map_some]
      refine ⟨some (Array.to_slice (Array.make 11#usize [46#u8,102#u8,105#u8,110#u8,105#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8])),?_,congrArg some (fs (by rfl))⟩
      split
      · rename_i h; rw [one] at h; cases h
      · rename_i h
        rw [one] at h
        cases h
        split
        · rename_i h; exact absurd h (by decide)
        · simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false,ne]
        · rename_i _ h; exact absurd rfl h
    | false =>
      refine ⟨none,?_,rfl⟩
      split
      · simp only [bind_ok,Bool.false_eq_true,ite_false]
      · split <;> simp only [bind_ok,Bool.false_eq_true,ite_false]

private theorem found_first (n : List Nat) : ((gnuRows ++ rows).find? (·.hits n)) =
    (GnuNames.extra.find? (·.hits n)).or ((legacy.find? (·.hits n)).or (rows.find? (·.hits n))) := by
  have split_ : gnuRows ++ rows = GnuNames.extra ++ (legacy ++ rows) := rfl
  rw [split_,List.find?_append,List.find?_append]

/-- What is left once the caller has looked for the names without a dot. -/
private def later (n : List Nat) : List Nat := (((legacy.find? (·.hits n)).or (rows.find? (·.hits n))).map fun r => ascii (spelled r.output)).getD n

private theorem from_exact (linked : Linked σ) (obj : Str) (n : Slice Std.U8)
    (inside : (∃ t ∈ [".ctors",".dtors"], dotted (ascii t) (bytes n) = true) → is_crt_list_file obj = ok false) :
    ∃ s, output_name_from obj n = ok s ∧ bytes s = later (bytes n) := by
  obtain ⟨r,run,is⟩ := folded obj n inside
  unfold output_name_from later
  rw [run,bind_ok]
  cases l : legacy.find? (·.hits (bytes n)) with
  | none =>
    rw [l] at is
    cases r with
    | some s => cases is
    | none =>
      simp only [output_name,linked.output]
      exact output_name_rows n
  | some x =>
    rw [l] at is
    cases r with
    | none => cases is
    | some s => exact ⟨s,rfl,by simpa using is⟩

private theorem options (a b : Option Std.U8) :
    core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> first | rfl | simp [core.option.PartialEqOption.eq]

/-- **Each name leads to the output section of the reference.** The question about the object is whether it is `crtbegin.o` or `crtend.o`,
whose constructor lists GNU ld and Bald leave alone. -/
theorem orphan_exact (linked : Linked σ) (obj : Str) (n : Slice Std.U8) (naming : OrphanNaming) (gnu : naming.lld = false)
    (plain : naming.keep_text_prefix = false)
    (inside : (∃ t ∈ [".ctors",".dtors"], dotted (ascii t) (bytes n) = true) → is_crt_list_file obj = ok false) :
    ∃ s, default_orphan_name obj 62#u16 n naming = ok s ∧ bytes s = outputName (bytes n) := by
  have rest : ∃ s, orphan_output_name obj n false false = ok s ∧ bytes s = outputName (bytes n) := by
    unfold orphan_output_name
    simp only [Bool.false_eq_true,ite_false,linked.extra]
    obtain ⟨m,run,is⟩ := GnuNames.gnu_exact n
    rw [run,bind_ok]
    cases l : GnuNames.extra.find? (·.hits (bytes n)) with
    | none =>
      rw [l] at is
      obtain rfl : m = n := (Slice.eq_iff m n).mpr ((same_bytes m n).mpr is)
      obtain ⟨s,go,eq⟩ := from_exact linked obj m inside
      refine ⟨s,go,?_⟩
      rw [eq,← names_agree,found_first,l,Option.none_or]
      rfl
    | some r =>
      rw [l] at is
      have mr := List.mem_of_find?_eq_some l
      have facts : ∀ r ∈ GnuNames.extra, (∀ t ∈ [".ctors",".dtors"], dotted (ascii t) (ascii (spelled r.output)) = false) ∧
          later (ascii (spelled r.output)) = ascii (spelled r.output) := by decide +kernel
      obtain ⟨none_,itself⟩ := facts r mr
      simp only [Option.map_some,Option.getD_some] at is
      obtain ⟨s,go,eq⟩ := from_exact linked obj m fun ⟨t,mt,h⟩ => by rw [is,none_ t mt] at h; cases h
      refine ⟨s,go,?_⟩
      rw [eq,is,itself,← names_agree,found_first,l]
      rfl
  obtain ⟨s,run,is⟩ := rest
  refine ⟨s,?_,is⟩
  have starts (p : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 n p = ok ((bytes p).isPrefixOf (bytes n)) :=
    core.slice.Slice.starts_with_u8 n p
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) n 1#usize = ok n.val[1]? := rfl
  unfold default_orphan_name
  simp only [gnu,plain,linked.small,GnuNames.small_exact,Bool.false_eq_true,ite_false,bind_ok,starts,lift,get,options,run,ite_self]

/-- `called` is what `default_orphan_name` returns for this name in a GNU mode link without `-z keep-text-section-prefix`. -/
def Titled (called : Slice Std.U8) (name_ : List Nat) : Prop :=
  ∃ (σ : Type) (_ : Foreign σ) (obj : Str) (n : Slice Std.U8) (naming : OrphanNaming), Linked σ ∧ naming.lld = false ∧
    naming.keep_text_prefix = false ∧ ((∃ t ∈ [".ctors",".dtors"], dotted (ascii t) (bytes n) = true) → is_crt_list_file obj = ok false) ∧
    bytes n = name_ ∧ default_orphan_name obj 62#u16 n naming = ok called

theorem Titled.exact {called : Slice Std.U8} {name_ : List Nat} (h : Titled called name_) : bytes called = outputName name_ := by
  obtain ⟨_,_,obj,n,naming,linked,gnu,plain,inside,rfl,run⟩ := h
  obtain ⟨s,run',is⟩ := orphan_exact linked obj n naming gnu plain inside
  simp only [run,ok.injEq] at run'
  exact run' ▸ is

#print axioms orphan_exact
#print axioms Titled.exact
end OrphanNames
